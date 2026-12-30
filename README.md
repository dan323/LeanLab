# TopologicalAlgebra

Topology and algebra in Lean 4 that Mathlib does not have yet, partly ported from
[IsarMathLib](https://github.com/dan323/IsarMathLib).

The audience is narrow, so results that others can reuse in Mathlib come first.

## Goals, in order

| # | Goal | File | IsarMathLib source |
|---|------|------|--------------------|
| 1 | Paratopological groups, up to Ellis's theorem | `Group/Paratopological.lean` | none (new) |
| 2 | Quasigroups and loops | `Loop/Basic.lean` | `Quasigroup_ZF`, `Loop_ZF` |
| 3 | Roelcke uniformity | `Group/Roelcke.lean` | `TopologicalGroup_Uniformity_ZF` |
| 4 | Ordered loops | `Loop/Ordered.lean` | `OrderedLoop_ZF` |
| 5 | Uniform covers | `Uniform/Cover.lean` | `UniformSpace_ZF_1` |

All five goals are proved, with no `sorry`.

## Already in Mathlib: do not redo

- Uniformities form a complete lattice (`UniformityLattice_ZF`): `Mathlib/Topology/UniformSpace/Basic.lean`.
- Metrization of countably generated uniform spaces (`MetricUniform_ZF_1`): `UniformSpace.metrizableSpace`.
- Left and right uniformities of a topological group: `IsTopologicalGroup.leftUniformSpace`, `rightUniformSpace`.

## Niche, to check later

Anti-properties and spectra of topological properties (`Topology_ZF_properties*`, `Topology_ZF_5`,
`Topology_ZF_7`). Not yet compared with Mathlib.

## How the gaps were checked

On 2026-12-30: text search of the Mathlib pinned in `lake-manifest.json` for goals 1 to 3, a search of
Mathlib pull requests for quasigroups, paratopological groups, Ellis and Roelcke, and a short web
search. `exact?` did not prove goals 1 or 2 of the Ellis ladder. Goals 4 and 5 were checked less.
None of this proves a result is absent elsewhere, so ask on the
[Lean Zulip](https://leanprover.zulipchat.com) before large work.

## Build

    lake exe cache get
    lake build
