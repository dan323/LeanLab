# TopologicalAlgebra

Topology and algebra in Lean 4 that Mathlib does not have yet.

The audience is narrow, so results that others can reuse in Mathlib come first.

## Goals, in order

Anti-properties of topological spaces. The *spectrum* of a property `P` is the class of sets on which
every topology has `P`. A space is *anti-`P`* if every subspace with `P` has its underlying set in the
spectrum of `P`.

| # | Goal | File |
|---|------|------|
| 1 | Spectrum and anti-property for homeomorphism-invariant properties; spectrum of compactness is the finite sets | `Topology/AntiProperty.lean` |
| 2 | Anti-compact spaces: discrete spaces and the cocountable topology on an uncountable set are examples | `Topology/AntiCompact.lean` |
| 3 | KC and US spaces: T2 ⇒ KC ⇒ US ⇒ T1; for anti-compact spaces, KC ⇔ T1 | `Topology/KC.lean` |
| 4 | Anti-hyperconnected ⇔ T1 and quasi-sober; T2 ⇒ locally T2 ⇒ anti-hyperconnected | `Topology/AntiHyperconnected.lean` |
| 5 | Anti-ultraconnected ⇔ T1; anti-sober ⇔ indiscrete | `Topology/AntiConnected.lean` |
| 6 | Counterexamples showing the implications in goals 3 and 4 do not reverse | `Topology/AntiExamples.lean` |

Not planned: the anti-Lindelöf results that depend on whether countable choice holds, since Mathlib
assumes choice.

## Done

Proved, with no `sorry`:

| Goal | File |
|------|------|
| Paratopological groups, up to Ellis's theorem | `Group/Paratopological.lean` |
| Quasigroups and loops | `Loop/Basic.lean` |
| Roelcke uniformity | `Group/Roelcke.lean` |
| Ordered loops | `Loop/Ordered.lean` |
| Uniform covers | `Uniform/Cover.lean` |

## Already in Mathlib: do not redo

- Uniformities form a complete lattice: `Mathlib/Topology/UniformSpace/Basic.lean`.
- Metrization of countably generated uniform spaces: `UniformSpace.metrizableSpace`.
- Left and right uniformities of a topological group: `IsTopologicalGroup.leftUniformSpace`, `rightUniformSpace`.

## How the gaps were checked

On 2026-12-30: text search of the Mathlib pinned in `lake-manifest.json` for paratopological groups,
quasigroups and Roelcke, a search of
Mathlib pull requests for quasigroups, paratopological groups, Ellis and Roelcke, and a short web
search. `exact?` did not prove goals 1 or 2 of the Ellis ladder. Ordered loops and uniform covers were
checked less.
For the anti-property goals, only a text search of the pinned Mathlib was done, on 2026-12-30. It has
`QuasiSober` and `CofiniteTopology`, and no match for anti-compact, KC, US or ultraconnected spaces.
None of this proves a result is absent elsewhere, so ask on the
[Lean Zulip](https://leanprover.zulipchat.com) before large work.

## Build

    lake exe cache get
    lake build
