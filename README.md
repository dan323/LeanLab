# LeanLab

My Lean 4 code, built on Mathlib. It is organised by subject:

| Folder | Contents |
|--------|----------|
| [LeanLab/Topology](LeanLab/Topology) | General topology and uniform spaces |
| [LeanLab/Algebra](LeanLab/Algebra) | Quasigroups, loops and Kleene algebras |
| [LeanLab/Computability](LeanLab/Computability) | Post’s correspondence problem |
| [LeanLab/Logic](LeanLab/Logic) | Propositional dynamic logic with recursive procedures; internal sets of ultraproducts |
| [LeanLab/TopologicalAlgebra](LeanLab/TopologicalAlgebra) | Topological groups and loop-valued pseudometrics |

## Kleene algebra and dynamic logic

Proved, with no `sorry`. Paths are relative to `LeanLab/`.

| Goal | File |
|------|------|
| Least solutions of right-linear systems; sliding and denesting | [Algebra/Kleene/Basic.lean](LeanLab/Algebra/Kleene/Basic.lean) |
| Binary relations form a Kleene algebra | [Algebra/Kleene/Relation.lean](LeanLab/Algebra/Kleene/Relation.lean) |
| Kleene algebra with tests: while programs, loop equivalences, Hoare logic, relational model | [Algebra/Kleene/Tests.lean](LeanLab/Algebra/Kleene/Tests.lean) |
| Guarded-string model | [Algebra/Kleene/GuardedString.lean](LeanLab/Algebra/Kleene/GuardedString.lean) |
| An equation holds in all relational models exactly when it holds for guarded strings | [Algebra/Kleene/Completeness.lean](LeanLab/Algebra/Kleene/Completeness.lean) |
| PDL with recursive procedures: semantics, axioms, recursion rule | [Logic/PDL/Basic.lean](LeanLab/Logic/PDL/Basic.lean) |
| A program’s relation is the union over the words of a context-free grammar | [Logic/PDL/Language.lean](LeanLab/Logic/PDL/Language.lean) |
| Tail recursion adds nothing to PDL | [Logic/PDL/Regular.lean](LeanLab/Logic/PDL/Regular.lean) |
| Every context-free language is a recursive program | [Logic/PDL/Expressive.lean](LeanLab/Logic/PDL/Expressive.lean) |
| Test-free programs are equivalent exactly when their languages are equal, so validity decides context-free inclusion | [Logic/PDL/Expressive.lean](LeanLab/Logic/PDL/Expressive.lean) |
| No finite model property: a satisfiable formula with no finite model | [Logic/PDL/FiniteModel.lean](LeanLab/Logic/PDL/FiniteModel.lean) |
| String rewriting as a correspondence problem with fixed tiles | [Computability/PostCorrespondence.lean](LeanLab/Computability/PostCorrespondence.lean) |
| Halting of Turing machines as string rewriting | [Computability/TuringRewriting.lean](LeanLab/Computability/TuringRewriting.lean) |
| The correspondence problem is undecidable | [Computability/Undecidable.lean](LeanLab/Computability/Undecidable.lean) |
| Disjointness of recursive programs, satisfiability and validity are undecidable; halting is validity of a formula, and satisfiability is not semi-decidable | [Logic/PDL/Undecidable.lean](LeanLab/Logic/PDL/Undecidable.lean) |

Not proved: that the axioms of Kleene algebra with tests are complete, and the exact degree of
undecidability of validity.

## Topology and topological algebra

The aim is to prove what Mathlib does not have yet. The audience is narrow, so results that others
can reuse in Mathlib come first.

### Goals, in order

Anti-properties of topological spaces. The *spectrum* of a property `P` is the class of sets on which
every topology has `P`. A space is *anti-`P`* if every subspace with `P` has its underlying set in the
spectrum of `P`.

All the goals for this topic are done; no new ones are set.

Not planned: the anti-Lindelöf results that depend on whether countable choice holds, since Mathlib
assumes choice.

### Done

Proved, with no `sorry`. Paths are relative to `LeanLab/`.

| Goal | File |
|------|------|
| Paratopological groups, up to Ellis's theorem | `TopologicalAlgebra/Group/Paratopological.lean` |
| Quasigroups and loops | `Algebra/Loop/Basic.lean` |
| Roelcke uniformity | `TopologicalAlgebra/Group/Roelcke.lean` |
| Ordered loops | `Algebra/Loop/Ordered.lean` |
| Uniform covers | `Topology/Uniform/Cover.lean` |
| Spectrum and anti-property; spectrum of compactness | `Topology/Anti/Property.lean` |
| Anti-compact spaces | `Topology/Anti/Compact.lean` |
| KC and US spaces | `Topology/Separation/KC.lean` |
| Anti-hyperconnected spaces | `Topology/Anti/Hyperconnected.lean` |
| Anti-ultraconnected and anti-sober spaces | `Topology/Anti/Connected.lean` |
| Anti-normal spaces: only one is outside the spectrum | `Topology/Anti/Normal.lean` |
| Local versions of properties (locally-`P`) | `Topology/Local/Property.lean` |
| Scattered spaces | `Topology/Density/Scattered.lean` |
| Resolvable, submaximal and anti-resolvable spaces | `Topology/Density/Resolvable.lean` |
| Luzin spaces | `Topology/Density/Luzin.lean` |
| Spectra and anti-properties of T₀ to T₄ | `Topology/Anti/Separation.lean` |
| Homeomorphisms of cofinite, cocountable, excluded set and included set topologies | `Topology/Examples/Homeomorphisms.lean` |
| Spectrum of preconnectedness; anti-preconnected means totally disconnected | `Topology/Anti/Preconnected.lean` |
| Excluded set, included set and partition topologies | `Topology/Examples/SetTopologies.lean`, `Partition.lean` |
| Compactness of cardinal κ | `Topology/Compactness/Cardinal.lean` |
| Cocardinal topology; κ-compactness of the example topologies | `Topology/Examples/Cocardinal.lean` |
| Spectra of submaximal, scattered, regular, completely regular and locally finite spaces | `Topology/Anti/Spectra.lean` |
| Local compactness, scatteredness and κ-compactness of the example topologies | `Topology/Examples/Properties.lean` |
| Door and nodec spaces | `Topology/Density/Door.lean` |
| Pseudocompact and feebly compact spaces | `Topology/Compactness/Pseudocompact.lean` |
| Semiregular spaces | `Topology/Separation/Semiregular.lean` |
| Kuratowski closure-complement theorem | `Topology/ClosureComplement.lean` |
| Spectra of extremally disconnected, totally separated and perfectly normal spaces | `Topology/Anti/Disconnected.lean` |
| Spectra of sequential and Fréchet-Urysohn spaces | `Topology/Anti/Sequential.lean` |
| The semiregularization of a topology | `Topology/Separation/Semiregularization.lean` |
| Examples showing that compactness-like and regularity implications are strict | `Topology/Examples/Strictness.lean` |
| Metacompact spaces; spectra of metacompactness and paracompactness | `Topology/Compactness/Metacompact.lean` |
| H-closed spaces | `Topology/Compactness/HClosed.lean` |
| Developable and Moore spaces | `Topology/Separation/Developable.lean` |
| Weight, density and cellularity | `Topology/CardinalFunctions.lean` |
| P-spaces: T₁ ones are anti-compact, first countable ones discrete; spectrum | [Topology/Countability/PSpace.lean](LeanLab/Topology/Countability/PSpace.lean) |
| Minimal Hausdorff spaces: Katětov’s theorem (H-closed and semiregular) | [Topology/Separation/MinimalHausdorff.lean](LeanLab/Topology/Separation/MinimalHausdorff.lean) |
| Network weight and character; compact Hausdorff spaces have weight equal to network weight | [Topology/CardinalNetwork.lean](LeanLab/Topology/CardinalNetwork.lean) |
| Lindelöf number, spread, extent and tightness; Pospíšil’s and Arhangel’skii’s bounds on the size of a Hausdorff space | [Topology/CardinalInequalities.lean](LeanLab/Topology/CardinalInequalities.lean) |
| Every loop-valued pseudometric space is paracompact | [TopologicalAlgebra/Loop/Paracompact.lean](LeanLab/TopologicalAlgebra/Loop/Paracompact.lean) |
| Internal sets of ultraproducts: countable saturation, hypernaturals, hyperfinite sets | [Logic/InternalSet.lean](LeanLab/Logic/InternalSet.lean) |
| Order topologies: preconnected exactly when dense and complete; density read from weakly order dense sets | [Topology/Order/Connected.lean](LeanLab/Topology/Order/Connected.lean) |
| Lower topology of a linear order: compact sets, anti-compactness, anti-hyperconnectedness | [Topology/Examples/LowerTopology.lean](LeanLab/Topology/Examples/LowerTopology.lean) |
| Pseudometrics valued in linearly ordered loops: uniformity, balls, T₀ criterion | [TopologicalAlgebra/Loop/Pseudometric.lean](LeanLab/TopologicalAlgebra/Loop/Pseudometric.lean) |
| A loop-valued pseudometric space is pseudometrizable or a P-space, as the loop has a countable scale or not; compact metric ones are always metrizable | [TopologicalAlgebra/Loop/Metrizability.lean](LeanLab/TopologicalAlgebra/Loop/Metrizability.lean) |
| Counterexamples: the KC and locally T₂ implications do not reverse | `Topology/Examples/` |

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
