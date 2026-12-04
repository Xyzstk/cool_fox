use super::{HostShader, container, shader::Shader};
use crate::{Container, FourCC, HwStage, ShaderError};
use std::{cell::RefCell, collections::HashSet};

type Semantics = HashSet<(String, u32)>;
thread_local! { static CONSUMER: RefCell<Option<Semantics>> = const { RefCell::new(None) }; }

fn footprint(dxil: &[u8]) -> Option<u64> {
    let container = Container::parse(dxil).ok()?;
    let info = container.part(FourCC::PSV0)?.data;
    let count = |offset| {
        Some(
            u64::from(u16::from_le_bytes(
                info.get(offset..offset + 2)?.try_into().ok()?,
            ))
            .next_multiple_of(32),
        )
    };
    let components = |tag| -> Option<u64> {
        let Some(part) = container.part(tag) else {
            return Some(0);
        };
        let elements = crate::dxbc::u32_at(part.data, 0).ok()? as usize;
        let start = crate::dxbc::u32_at(part.data, 4).ok()? as usize;
        let entries = part.data.get(start..)?.get(..elements.checked_mul(32)?)?;
        Some(
            entries
                .chunks_exact(32)
                .map(|entry| u64::from((entry[24] & 15).count_ones()))
                .sum(),
        )
    };
    Some(4 * (count(16)? * components(FourCC::OSG1)? + count(18)? * components(FourCC::PSG1)?))
}

pub(super) fn prune(shader: &mut Shader) -> Result<(), ShaderError> {
    CONSUMER.with_borrow(|consumer| {
        let Some(consumer) = consumer else {
            return Ok(());
        };
        let pixel = shader.pixel;
        let elements = if pixel {
            &mut shader.inputs
        } else if shader.mesh.is_some() {
            &mut shader.outputs
        } else {
            return Ok(());
        };
        let keep: Vec<_> = elements
            .iter()
            .map(|element| {
                element.kind != 0
                    || consumer.contains(&(element.name.to_ascii_lowercase(), element.index))
            })
            .collect();
        if !shader.m.prune_signature(&keep, pixel) {
            return Err(ShaderError::Unsupported {
                offset: 0,
                what: "a linked pixel input still read by the shader",
            });
        }
        let mut flags = keep.into_iter();
        elements.retain(|_| flags.next().unwrap());
        Ok(())
    })
}

pub type LinkedMeshStages = (Vec<u8>, Option<Vec<u8>>);

pub fn link_mesh_pipeline(
    mesh: (&[u8], &HostShader),
    pixel: Option<(&[u8], &HostShader)>,
) -> Result<Option<LinkedMeshStages>, ShaderError> {
    if mesh.1.stage != HwStage::Ms
        || footprint(&mesh.1.dxil).is_none_or(|bytes| bytes <= container::MESH_OUTPUT_LIMIT)
    {
        return Ok(None);
    }
    let mut consumer = Semantics::new();
    if let Some((_, shader)) = pixel {
        if shader.stage != HwStage::Ps {
            return Err(ShaderError::Malformed(
                "mesh consumer is not a pixel shader",
            ));
        }
        let container = Container::parse(&shader.dxil)?;
        let part = container
            .part(FourCC::ISG1)
            .ok_or(ShaderError::Malformed("no pixel input signature"))?;
        let start = crate::dxbc::u32_at(part.data, 4)? as usize;
        for (index, element) in super::signature(part.data)?.into_iter().enumerate() {
            if part.data[start + 32 * index + 25] != 0 {
                consumer.insert((element.name.to_ascii_lowercase(), element.index));
            }
        }
    }
    struct Restore(Option<Semantics>);
    impl Drop for Restore {
        fn drop(&mut self) {
            CONSUMER.replace(self.0.take());
        }
    }
    let _restore = Restore(CONSUMER.replace(Some(consumer)));
    let stage = |(source, original): (&[u8], &HostShader)| -> Result<Vec<u8>, ShaderError> {
        let mut linked = super::translate(source)?;
        let bytes = std::mem::take(&mut linked.dxil);
        linked.dxil.clone_from(&original.dxil);
        if &linked != original {
            return Err(ShaderError::Unsupported {
                offset: 0,
                what: "linked shader bindings changed",
            });
        }
        Ok(bytes)
    };
    let mesh = stage(mesh)?;
    if footprint(&mesh).is_none_or(|bytes| bytes > container::MESH_OUTPUT_LIMIT) {
        return Err(ShaderError::Unsupported {
            offset: 0,
            what: "mesh outputs consumed by this pipeline exceed 32 KiB",
        });
    }
    Ok(Some((mesh, pixel.map(stage).transpose()?)))
}

#[cfg(all(test, windows))]
#[test]
#[ignore = "requires VICTORY_TEST_MESH and VICTORY_TEST_PIXEL native containers and a mesh-capable GPU"]
fn linked_native_mesh_pipeline() {
    let read = |name| std::fs::read(std::env::var_os(name).expect("container path")).unwrap();
    let mesh = read("VICTORY_TEST_MESH");
    let pixel = read("VICTORY_TEST_PIXEL");
    let mut ms = super::translate(&mesh).unwrap();
    let mut ps = super::translate(&pixel).unwrap();
    let before = footprint(&ms.dxil).unwrap();
    let (linked, consumer) = link_mesh_pipeline((&mesh, &ms), Some((&pixel, &ps)))
        .unwrap()
        .unwrap();
    let after = footprint(&linked).unwrap();
    assert!(before > container::MESH_OUTPUT_LIMIT && after <= container::MESH_OUTPUT_LIMIT);
    ms.dxil = linked;
    ps.dxil = consumer.unwrap();
    let mut validator = super::validator::Validator::load(None).unwrap();
    validator.validate(&mut ms.dxil).unwrap();
    validator.validate(&mut ps.dxil).unwrap();
    eprintln!("linked pipeline: {before} -> {after} vertex and primitive bytes");
    use windows::Win32::Graphics::{Direct3D::*, Direct3D12::*, Dxgi::*};
    let host = unsafe {
        let factory: IDXGIFactory4 = CreateDXGIFactory2(Default::default()).unwrap();
        (0..)
            .map_while(|index| factory.EnumAdapters1(index).ok())
            .find_map(|adapter| {
                if adapter.GetDesc1().ok()?.Flags & 2 != 0 {
                    return None;
                }
                let mut device: Option<ID3D12Device> = None;
                D3D12CreateDevice(&adapter, D3D_FEATURE_LEVEL_12_0, &mut device).ok()?;
                let device = device?;
                let mut caps = D3D12_FEATURE_DATA_D3D12_OPTIONS7::default();
                device
                    .CheckFeatureSupport(
                        D3D12_FEATURE_D3D12_OPTIONS7,
                        (&raw mut caps).cast(),
                        size_of_val(&caps) as u32,
                    )
                    .ok()?;
                (caps.MeshShaderTier != D3D12_MESH_SHADER_TIER_NOT_SUPPORTED)
                    .then_some(super::host::Host { device })
            })
    }
    .expect("mesh-capable device");
    host.mesh_pipeline(&ms, &ps).expect("linked PSO");
}

#[cfg(test)]
mod tests {
    use super::super::{bitcode::Attr, shader::Shader};

    #[test]
    fn pixel_reads_are_remapped_not_discarded() {
        let mut shader = Shader::new(true);
        let id = shader.m.i32(2);
        let row = shader.m.i32(0);
        let column = shader.m.i8(0);
        for (operation, opcode) in [("loadInput.f32", 4), ("attributeAtVertex.f32", 137)] {
            shader.op(
                shader.entry,
                operation,
                Attr::ReadNone,
                shader.t.f32,
                opcode,
                &[id, row, column, row],
            );
        }
        assert!(!shader.m.prune_signature(&[true, true, false], true));
        assert!(shader.m.prune_signature(&[true, false, true], true));
        for operation in ["dx.op.loadInput.f32", "dx.op.attributeAtVertex.f32"] {
            let args = shader.m.call_args(operation).next().unwrap();
            assert_eq!(shader.m.int_value(args[1]), Some(1));
        }
    }
}
