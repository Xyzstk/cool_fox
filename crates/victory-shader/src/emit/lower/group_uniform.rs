use super::*;

fn fixed_cbv(parts: &Parts<'_>, site: Site) -> bool {
    let Some(desc) = parts
        .res
        .descriptors
        .iter()
        .find(|desc| desc.site == site && desc.role == Role::Resource)
    else {
        return false;
    };
    let Source::Loaded { load, first } = &desc.source else {
        return false;
    };
    let Some((_, address)) = parts.res.scalar.iter().find(|(origin, _)| origin == load) else {
        return false;
    };
    let Some(param) = parts.native.layout.get(address.param) else {
        return false;
    };
    if param.root != RootType::Table
        || address.dynamic.is_some()
        || address.dynamic2.is_some()
        || address.offset % 4 != 0
    {
        return false;
    }
    let slot = address.offset / 4 + u32::from(*first);
    parts.native.used.iter().any(|binding| {
        binding.root == RootType::Table
            && binding.user_data == param.user_data
            && binding.table_offset_dwords == slot
            && binding.kind == ResourceType::Cbv
    })
}

#[derive(Default)]
pub(super) struct GroupProof {
    pub barriers: HashSet<usize>,
    pub latches: HashSet<usize>,
    pub exits: HashMap<usize, (usize, usize)>,
}

fn reachable_without(program: &Program, start: usize, target: usize, excluded: usize) -> bool {
    let mut seen = HashSet::new();
    let mut work = vec![start];
    while let Some(block) = work.pop() {
        if block == excluded || !seen.insert(block) {
            continue;
        }
        if block == target {
            return true;
        }
        work.extend(program.blocks[block].exit.successors());
    }
    false
}

fn operand_requirements(inst: &Inst, operand: &Operand) -> Option<Vec<Value>> {
    let reg = match operand {
        Operand::Scalar {
            code: code @ 0..=101,
            dwords: 1,
        } => Reg::S(*code),
        Operand::Scalar {
            code: 106,
            dwords: 2,
        } => {
            let lo = inst.read(Reg::S(106))?;
            let hi = inst.read(Reg::S(107))?;
            return Some(vec![lo, hi]);
        }
        Operand::Vector { reg, dwords: 1 } => Reg::V(*reg),
        Operand::Const(_) | Operand::Literal(_) => return Some(Vec::new()),
        _ => return None,
    };
    inst.read(reg).map(|value| vec![value])
}

pub(super) fn barriers(parts: &Parts<'_>) -> GroupProof {
    let mut inputs: HashSet<Value> = parts
        .res
        .params
        .iter()
        .map(|&(value, _, _)| value)
        .collect();
    inputs.extend(
        parts
            .io
            .inputs
            .iter()
            .filter_map(|&(value, input)| matches!(input, Input::GroupId(_)).then_some(value)),
    );
    prove(parts.p, parts.st, inputs, |site| fixed_cbv(parts, site))
}

fn prove(
    program: &Program,
    structured: &Structured,
    mut uniform: HashSet<Value>,
    fixed_cbv: impl Fn(Site) -> bool,
) -> GroupProof {
    let Some(regions) = control_regions(structured, false) else {
        return GroupProof::default();
    };
    let order = crate::ir::reverse_postorder(&program.blocks);
    let group_fences: Vec<_> = order
        .iter()
        .copied()
        .filter(|&block| {
            program.blocks[block]
                .insts
                .iter()
                .any(|inst| inst.name() == "s_barrier")
                && regions.iter().all(|(_, region)| !region[block])
        })
        .collect();
    let fenced = |block: usize| {
        group_fences
            .iter()
            .any(|&barrier| barrier != block && !reachable_without(program, 0, block, barrier))
    };
    let mut rank = vec![usize::MAX; program.blocks.len()];
    for (index, &block) in order.iter().enumerate() {
        rank[block] = index;
    }
    let unconditional: Vec<_> = order.iter().copied().filter(|&block| matches!(structured.exits[block], LaneExit::Jump(to) if rank[to] <= rank[block])).collect();
    let mut proof = GroupProof::default();
    for latch in unconditional {
        let LaneExit::Jump(header) = structured.exits[latch] else {
            unreachable!()
        };
        if program.blocks[latch].preds.len() != 1 {
            continue;
        }
        let decision = program.blocks[latch].preds[0];
        let LaneExit::Branch {
            taken, not_taken, ..
        } = structured.exits[decision]
        else {
            continue;
        };
        let exit = if taken == latch {
            not_taken
        } else if not_taken == latch {
            taken
        } else {
            continue;
        };
        if rank[decision] < rank[header]
            || rank[latch] <= rank[decision]
            || rank[exit] <= rank[decision]
            || program.blocks[header]
                .preds
                .iter()
                .filter(|&&pred| rank[pred] != usize::MAX && rank[pred] >= rank[header])
                .count()
                != 1
            || reachable_without(program, 0, decision, header)
            || reachable_without(program, exit, header, usize::MAX)
            || proof.exits.insert(decision, (latch, header)).is_some()
        {
            continue;
        }
        proof.latches.insert(latch);
    }
    let mut rules = Vec::new();
    let mut vector_rules = Vec::new();
    let mut joins = Vec::new();
    for &block in &order {
        let code = &program.blocks[block];
        for (index, inst) in code.insts.iter().enumerate() {
            let fixed = matches!(
                inst.fields,
                Fields::Smem {
                    soffset: Operand::Scalar { code: NULL, .. },
                    ..
                }
            ) && inst.name().starts_with("s_buffer_load_dword")
                && fixed_cbv((block, index));
            let arithmetic = matches!(&inst.fields, Fields::Sop { src, .. } if src.iter().all(|operand| matches!(operand,
                Operand::Scalar { code: 0..=101, dwords: 1 } | Operand::Literal(_) | Operand::Const(128..=208 | 240..=248))))
                && (matches!(
                    inst.name(),
                    "s_mov_b32"
                        | "s_ff1_i32_b32"
                        | "s_add_i32"
                        | "s_sub_i32"
                        | "s_and_b32"
                        | "s_or_b32"
                        | "s_xor_b32"
                        | "s_lshl_b32"
                        | "s_lshr_b32"
                        | "s_ashr_i32"
                        | "s_mul_i32"
                        | "s_addk_i32"
                        | "s_subb_u32"
                ) || inst.name().starts_with("s_cmp_"));
            if !fixed && !arithmetic {
                let requirements = match &inst.fields {
                    Fields::Valu(valu) if inst.name() == "v_readfirstlane_b32" => valu
                        .src
                        .first()
                        .and_then(|operand| operand_requirements(inst, operand)),
                    Fields::Ds {
                        addr: Some(addr), ..
                    } if inst.name().starts_with("ds_read") && fenced(block) => {
                        operand_requirements(inst, addr)
                    }
                    Fields::Valu(valu)
                        if !matches!(
                            inst.name(),
                            "v_mbcnt_hi_u32_b32"
                                | "v_mbcnt_lo_u32_b32"
                                | "v_readlane_b32"
                                | "v_readfirstlane_b32"
                        ) =>
                    {
                        valu.src
                            .iter()
                            .map(|operand| operand_requirements(inst, operand))
                            .collect::<Option<Vec<_>>>()
                            .map(|requirements| requirements.into_iter().flatten().collect())
                    }
                    _ => None,
                };
                if let Some(requirements) = requirements {
                    for &(reg, value) in &inst.writes {
                        if matches!(reg, Reg::S(0..=107) | Reg::V(_)) {
                            uniform.insert(value);
                            vector_rules.push((block, value, requirements.clone()));
                        }
                    }
                }
                continue;
            }
            for &(reg, value) in &inst.writes {
                if !matches!(reg, Reg::S(0..=101) | Reg::Scc) {
                    continue;
                }
                uniform.insert(value);
                if !fixed {
                    rules.push((value, &inst.reads));
                }
            }
        }
        for phi in &code.phis {
            if matches!(phi.reg, Reg::S(0..=101) | Reg::Scc) && !phi.args.is_empty() {
                uniform.insert(phi.value);
                joins.push((block, phi));
            }
        }
    }
    let invariant = |branch: usize, values: &HashSet<Value>| {
        let LaneExit::Branch { when, .. } = structured.exits[branch] else {
            return false;
        };
        structured.bools.support(when).iter().all(|atom| {
            matches!(
                atom,
                Atom::Uniform(value) | Atom::Lane(value) | Atom::Phi(value)
                    if values.contains(value)
            )
        })
    };
    let block_uniform = |block: usize, values: &HashSet<Value>| {
        regions
            .iter()
            .all(|(branch, region)| !region[block] || invariant(*branch, values))
    };
    loop {
        let before = uniform.len();
        for &(result, operands) in &rules {
            if operands.iter().any(|(_, value)| !uniform.contains(value)) {
                uniform.remove(&result);
            }
        }
        for &(block, result, ref operands) in &vector_rules {
            if !block_uniform(block, &uniform)
                || operands.iter().any(|value| !uniform.contains(value))
            {
                uniform.remove(&result);
            }
        }
        for &(block, phi) in &joins {
            if !uniform.contains(&phi.value) {
                continue;
            }
            if phi.args.iter().any(|value| !uniform.contains(value))
                || regions.iter().any(|(branch, region)| {
                    !invariant(*branch, &uniform)
                        && (region[block]
                            || program.blocks[block]
                                .preds
                                .iter()
                                .any(|&pred| pred == *branch || region[pred]))
                })
            {
                uniform.remove(&phi.value);
            }
        }
        if uniform.len() == before {
            break;
        }
    }
    proof.barriers = order
        .into_iter()
        .filter(|&block| {
            program.blocks[block]
                .insts
                .iter()
                .any(|inst| inst.name() == "s_barrier")
                && regions
                    .iter()
                    .all(|(branch, region)| !region[block] || invariant(*branch, &uniform))
        })
        .collect();
    if proof
        .barriers
        .iter()
        .all(|&block| regions.iter().all(|(_, region)| !region[block]))
    {
        return GroupProof::default();
    }
    proof
}

#[cfg(test)]
mod tests {
    use super::*;

    fn countdown(prefix: &[u32], seed_register: Option<u8>) -> GroupProof {
        let mut words = prefix.to_vec();
        words.extend([
            0xbf06_8000,
            0xbf85_0004,
            0xbf8a_0000,
            0x8100_c100,
            0xbf06_8000,
            0xbf84_fffc,
            0xbf81_0000,
        ]);
        let bytes = words
            .iter()
            .flat_map(|word| word.to_le_bytes())
            .collect::<Vec<_>>();
        let program = crate::ir::build(&bytes, true, 32).unwrap();
        let structured = crate::structure::structure(&program).unwrap();
        let uniform = program
            .inputs
            .iter()
            .filter_map(|&(reg, value)| (Some(reg) == seed_register.map(Reg::S)).then_some(value))
            .collect();
        prove(&program, &structured, uniform, |_| false)
    }

    #[test]
    fn countdown_requires_a_group_uniform_seed() {
        assert_eq!(countdown(&[], Some(0)).barriers.len(), 1);
        assert!(countdown(&[], None).barriers.is_empty());
    }

    #[test]
    fn wave_local_readfirstlane_is_not_a_uniform_seed() {
        assert!(countdown(&[0x7e00_0500], None).barriers.is_empty());
    }

    #[test]
    fn divergent_choice_between_constants_is_not_uniform() {
        assert!(
            countdown(&[0xbe80_0381, 0xbf06_8001, 0xbf85_0001, 0xbe80_0382], None)
                .barriers
                .is_empty()
        );
    }
}
