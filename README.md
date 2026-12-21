# An exponential separation between two and three rounds of single-qubit measurements

**[Michael Reale, Ph.D.](https://orcid.org/0009-0003-7377-4541) · [Graviterra](https://www.graviterra.org/)**

[Hexagon preprint](https://hexagonmath.org/2612.04507v1) · [Statement](Challenge.lean) · [Proof](Solution.lean) · [Lean 4.28.0 archive](https://github.com/graviterra/mathematics/tree/3b516fcf89dd4256cd18ffbfb098e1f178f4e456/preprints/quantum-rounds/2026-12-19) · [Sources and disclosures](formalization.yaml)

How much can one more round of local measurements buy? Theorem 1 gives two orthogonal states for which a third round reduces the number of copies needed for success probability $2/3$ from exponentially many to one. Both tests face **the same pair**.

## Statement

Take a finite bipartite graph with $n\ge 1$ disjoint alternating six-cycles in a common perfect matching. Each cycle gives two ways to pair six spins. The construction in the paper combines the two products of singlets into orthogonal local vectors. The sign of a superposition of the resulting products encodes the two hypotheses. Matching edges outside the marked cycles are the same in both states.

There is one absolute constant $0<\eta<1$ for all such instances. The signs have equal prior probabilities.

| Protocol | Result |
| --- | --- |
| Two rounds of finite single-qubit POVMs on one copy | The total variation distance between the record distributions is at most $\eta^n$. |
| At most two rounds per copy, with earlier copies guiding later trials | To achieve success at least $2/3$, the copy cap and each conditional expected copy count must be at least $\eta^{-n}/3$. |
| Three rounds of single-qubit projective measurements | One copy suffices for success at least $(3+(3/5)^n)/4>3/4$. |

A round fixes all its local measurements before any outcomes of that round are reported. Each site is used at most once per copy. The decision tree is finite, allows classical randomization and can stop early. The test finishes each copy before starting the next. The cost bound also applies when the test accepts the first state with probability at least $2/3$ and its rival with probability at most $1/3$. A family of connected solid honeycomb patches realizes $n=7h$ on $50h$ spins for every positive integer $h$.

The upper bound uses the two known alternatives. The proof gives no practical estimate of the uniform rate. The result leaves open arbitrary interleaving of copies, joint measurements and repeated operations on a site.

## Reading the Lean statement

Compare `TetraStereo.Clar.Hidden.Paper.round_separation` in [Challenge.lean](Challenge.lean) and [Solution.lean](Solution.lean). The Challenge imports Mathlib alone and leaves the theorem for Comparator. The Solution imports the ported development and supplies the proof. The rate is quantified before the input graph and its measurement protocols.

| Mathematical object | Lean representation |
| --- | --- |
| Alternating cycles | [Sextets](TetraStereo/Combinatorics/UniversalMolClarBudget.lean) uses two perfect matchings and disjoint triples on one sublattice. [Layout](TetraStereo/Combinatorics/UniversalMolClarHiddenLayout.lean) labels both sides explicitly. |
| The pair | [Target](TetraStereo/Combinatorics/UniversalMolClarHiddenTheorem.lean) requires unit norm, real coefficients, invariance and membership in the span of allowed matching states. Orthogonality is a separate assertion. |
| Two rounds | [EffectPlan](TetraStereo/Combinatorics/UniversalMolClarHiddenBatchEffects.lean) describes two batches. [TwoTest](TetraStereo/Combinatorics/UniversalMolClarHiddenBatchTests.lean) tracks acceptance and conditional costs through the tree. |
| Third round | [Scheme](TetraStereo/Combinatorics/UniversalMolClarAffinityTripleScheme.lean) assigns each site to a layer. Its causality condition allows dependence only on earlier layers. |
| Conclusions | [The paper module](TetraStereo/Combinatorics/QuantumRoundSeparation.lean) assembles the two bounds, certification and the connected family. It also proves four auxiliary polynomial identities. |

## Origin and scope

This formalization accompanies [Hexagon 2612.04507v1](https://hexagonmath.org/2612.04507v1), a focused treatment of part of the [earlier Clar cover study](https://github.com/graviterra/mathematics/blob/5e1db69080b609241215581f1b8e5a8196c648fb/preprints/clar-readout/2026-12-18/manuscript.pdf). The [original verification guide](https://github.com/graviterra/mathematics/blob/3b516fcf89dd4256cd18ffbfb098e1f178f4e456/preprints/quantum-rounds/2026-12-19/VERIFICATION.md) describes a Lean 4.28.0 build that reused 450 cached modules and compiled one new module, followed by a kernel replay of all 451 modules. This branch adapts the proof to Lean 4.37.1 and supplies a standalone comparison target.

Michael Reale directed the research, maintains the formalization and reviewed the main ideas, literature and community relevance. ChatGPT Astra carried out the original mathematical search and Lean formalization. Codex drafted the focused manuscript, combined the bounds, formalized the certification consequence, checked the polynomial identities and prepared this port. These are internal checks. No independent human peer review or priority claim is implied.

Lean sources are licensed under [Apache 2.0](LICENSE). The manuscript is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## Verification of the Lean 4.37.1 port

The [Comparator report](verification/comparator.json) records a match between the independent statement and the proved theorem. The proof uses only `propext`, `Classical.choice` and `Quot.sound`. Lean, NanoDa and con-ron accepted the replay. Con-ron checked 38568 declarations.

The build used the pinned Mathlib cache and reused completed modules between edits. The 451 supporting modules contain 1,077 kernel-only assertions. The build and comparison ran under a 14 GiB aggregate memory limit with swap disabled. Challenge and Solution were elaborated and exported separately. Comparator checked [these two exports](verification/exports.sha256) using a local configuration naming the bundled checkers. This accounts for the skipped build and export stages in the report.

To check the project from its root, use [Palomar’s verification procedure](https://github.com/PalomarRegistry/PalomarTemplate/blob/main/scripts/verify-comparator.sh) and replace the input filename `comparator.json` with [comparator-quantum.json](comparator-quantum.json) in a local copy of the template script. The [GitHub workflow](.github/workflows/palomar-quantum.yml) requests a fresh check of the pushed commit using the pinned Palomar pipeline. Registration is a separate step.
