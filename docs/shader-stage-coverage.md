# Geometry stages and the mesh output budget

`victory translate --validate` checks standalone programs. For oversized mesh shaders it also checks a **separate** depth-only link, without counting it as a standalone pass. To test a real pair, set `VICTORY_PAIRS` to `mesh-hash+pixel-hash` and run the survey on a mesh-capable device. Pipeline creation uses the actual consumer; a depth-only result does not predict every color pass.

## Mesh outputs

The 71 standalone refusals in `shaders.rpf` are hardware **mesh** shaders (although their names contain `VS`). They declare 128 vertices and 65–71 output components per vertex. The host charges four bytes per signature component per vertex, including values exported as packed halves on the guest. That requires 33,280–36,352 bytes for vertex attributes alone. The guest's vertex count can be data dependent; clipping it to 96 to pass validation could discard real triangles.

For an over-budget pipeline the runtime re-emits the producer and consumer with arbitrary semantics omitted only if the pixel shader does not read them. It retains rasterizer system values, physical signature rows, primitive exports, output maxima and host bindings. Pruning happens **after** native export decoding, so removing a semantic cannot change the mapping of packed guest half-registers. If the resulting interface still does not fit, the runtime warns and retains the old unlinked path rather than dropping live attributes. Depth-only links do not need user interpolants.

Three color pairs found in earlier gameplay logs validated and created hardware PSOs: `72da0ba1efaec1e0+52f3df4aa5649b6a` (34,816 → 31,232 bytes), `8a621a22094767f3+db07933e964ee6d6` and `60f9746372f4ad2d+db07933e964ee6d6` (33,792 → 30,720 bytes). The old logs show these pipelines were already accepted by at least one driver. A standalone validator failure alone is not evidence of a missing draw or a visible artifact.

## Native geometry stages (unsupported)

The 195 failures are `GS_VoxelizeGeneric` variants. All load a word at bytecode offset `0x44` from a pointer assembled from entry `s8` and the low eight bits of `s9`, at offset `0xb8`. This is not the title's descriptor-table load: in a representative program the latter is at `0x84` through `s[16:17]`. The former load feeds the base for the per-lane LDS output area. Treating `s8` as a root parameter would misbind memory rather than translate the shader.

All 195 records contain 1,024 native bytes and four distinct code sequences after the two leading no-ops. Real support requires mapping the three incoming vertices' LDS addresses to GS inputs and the output ring slots to the declared semantics, handling emit/cut, and binding a real geometry stage with its root visibility and PSO bytecode. The existing rectangle-list helper is not an implementation of the guest GS. Pipelines requiring the stage remain unsupported, which can omit voxelization work; no visual or lighting regression has been established by this survey.
