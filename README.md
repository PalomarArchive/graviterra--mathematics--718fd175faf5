# The maximum volume of maximal hollow lattice polytopes

**[Michael Reale](https://orcid.org/0009-0003-7377-4541) · Graviterra, California, USA**

[Hexagon preprint](https://hexagonmath.org/2612.05094v1) · [Manuscript](https://github.com/graviterra/mathematics/blob/64094b639793a23cb2729bcf1cbdc7b2079a63d1/preprints/averkov/2026-12-20/Averkov.pdf) · [Original Lean development](https://github.com/graviterra/mathematics/tree/64094b639793a23cb2729bcf1cbdc7b2079a63d1/preprints/averkov/2026-12-20/lean) · [Statement](Challenge.lean) · [Proof entry point](Solution.lean) · [Comparator configuration](comparator-averkov.json) · [Provenance and AI use](formalization.yaml)

A lattice polytope is **hollow** if its interior contains no lattice point. A box of height one can stretch arbitrarily far in the other directions and stay hollow. What happens if the polytope cannot be enlarged to any other hollow lattice polytope?

## The result

[Averkov’s Conjecture 8](https://arxiv.org/pdf/1803.04852#page=10) proposes a unique volume maximizer up to affine lattice equivalence. For every positive dimension $d$, let $s_1=2$ and $s_{i+1}=1+s_1\cdots s_i$. The resulting sequence begins $2,3,7,43,1807$.

Among full-dimensional hollow lattice polytopes in $\mathbb R^d$ that are maximal under inclusion among hollow lattice polytopes, the largest ordinary volume is

$$
\frac{(s_d-1)^2}{d!}.
$$

Take the convex hull of the origin and the points on successive coordinate axes with intercepts $s_1,\ldots,s_{d-1},s_d-1$. This simplex is itself maximal and hollow. It attains the stated volume. Every maximizer is the image of this simplex under an invertible affine map taking $\mathbb Z^d$ onto itself.

In dimension one the simplex is the unit interval. In dimension four its intercepts are $2,3,7,42$. Their product is the normalized volume $1764$, so the ordinary volume is $1764/24=73.5$.

## What to check in Lean

The single theorem is `AverkovLiteral.conjecture_eight`. Read the six definitions in [Challenge.lean](Challenge.lean) alongside [Averkov’s conventions](https://arxiv.org/pdf/1803.04852#page=2). The Challenge states the question independently of the proof. Its deliberate theorem placeholder is for [Comparator](https://github.com/leanprover/comparator). [Solution.lean](Solution.lean) imports [the implementation](TetraStereo/HollowLiteral.lean), which translates the [normalized-volume theorem](TetraStereo/HollowAverkov.lean) into the displayed statement.

| Lean | Mathematical meaning |
| --- | --- |
| `sylvester k` | The dimension is $d=k+1$ and the value is $s_d$. The interior lattice-point count is always zero. |
| `intercept k`, `simplex k` | A coordinate permutation moves the last intercept to the first axis. The hull includes the origin. |
| `grid d` | All points with integer coordinates, including negative coordinates. |
| `hollowPoly P` | A finite lattice hull with nonempty ambient interior disjoint from the grid. Lattice points on the boundary are allowed. |
| `maximalPoly P` | Every hollow lattice polytope containing $P$ equals $P$. There is no restriction to simplices or assumption about the Fine interior. |
| `conjecture_eight` | The simplex belongs to the class and has the asserted Lebesgue volume. Every competitor has at most that volume. Equality gives an affine equivalence preserving the entire grid. |

## Why the hollow case needs a different argument

[Liu, Tang, Tao and Zhang](https://tygerliu.github.io/pub/ZPW-Volume-Conjecture.pdf) study a prescribed **positive** number of interior lattice points. We adapt their chord, projection and determinant estimates. The difficulty is that the fibre over an interior lattice point of a projected hollow polytope is itself hollow in its fibre lattice. The positive-count induction cannot continue on that fibre.

1. At or above the proposed bound in dimension at least two, [a small proper projection](TetraStereo/HollowAverkovReduction.lean) exists. Maximality ensures its image has an interior lattice point. Mark such a point.
2. [Choose the largest admissible rank](TetraStereo/HollowMaximalMark.lean). The image must either have small normalized volume or satisfy strict bounds on integrals of nonnegative affine functions taking value one at the mark. These are the affine first moments used in the proof.
3. If two or more fibre dimensions remain, [the transfer argument](TetraStereo/HollowMarkedTransfer.lean) and [the rank step](TetraStereo/HollowAverkovBound.lean) produce an admissible projection of higher rank. Thus only a one-dimensional fibre remains.
4. [The last fibre](TetraStereo/HollowTerminal.lean) gives the bound. At equality, [rigidity of the weights](TetraStereo/HollowWeightEquality.lean) recovers the Sylvester data, and [the classification](TetraStereo/HollowClassification.lean) recovers the simplex up to a lattice automorphism.

The estimates used in these steps have proofs in the development. No external geometric theorem is assumed as an axiom. The [metadata](formalization.yaml) identifies the earlier simplex construction, planar width estimates and related work on weights. Averkov reported the cases in dimensions two and three. Historical priority for the general proof remains unestablished.

## Verification and scope

This project targets Theorem 1 of the companion Graviterra manuscript. The separate sharp projection theorem, the application to reverse Chvátal–Gomory rank and the full positive-count theorem of Liu and coauthors lie outside this comparison.

The earlier Lean 4.28.0 archive underwent a clean build from pinned package sources and a fresh kernel replay. The original run started from the installed Lean distribution and checked 140 local modules in the combined environment. The link to its pinned public edition is recorded under `related_formalizations` in [formalization.yaml](formalization.yaml).

This focused port uses [Lean 4.37.1](lean-toolchain) and [pinned Mathlib dependencies](lake-manifest.json). Its verification is separate. To reproduce the comparison, follow [Palomar’s verification procedure](https://github.com/PalomarRegistry/PalomarTemplate/blob/main/scripts/verify-comparator.sh) from the project root. In a local copy of the template script, replace the input filename `comparator.json` with [comparator-averkov.json](comparator-averkov.json). The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

Michael Reale reviewed the main ideas, literature and relevance to the mathematical community. He directed the research and maintains the project at [Graviterra](https://github.com/graviterra). ChatGPT Astra developed the mathematical argument, wrote the original Lean proofs and drafted the manuscript. Codex agents conducted internal reviews, prepared verification materials and worked on this port. No independent human peer review is claimed.

The project is licensed under [Apache 2.0](LICENSE).

## Local verification of the port

The [local Comparator report](verification/comparator.json) records successful statement comparison and axiom checks for `AverkovLiteral.conjecture_eight`. Lean, NanoDa and con-ron all accepted the replay. Con-ron checked 47,552 declarations.

A serial build of the 114 support modules used the pinned Mathlib cache and retained successful modules between edits. The sources contain 596 kernel-only assertions. The build and comparison ran under a 14 GiB aggregate memory limit with swap disabled. Challenge and Solution were elaborated and exported separately, which accounts for the skipped build and export stages in the report. Comparator received the [two exports identified by these checksums](verification/exports.sha256) and a local configuration naming the bundled kernels.

The [branch workflow](.github/workflows/palomar-averkov.yml) requests a fresh verification of the published commit using the pinned Palomar pipeline. Registration is a separate step.
