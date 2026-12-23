# The exact integer delay under pairwise exclusions

**Michael J Reale, Ph.D. · Graviterra · 23 December 2026**

[Mathematical statements](Challenge.lean) · [Proof entry point](Solution.lean) · [Eight targets](comparator-integer-delay.json) · [Provenance](formalization.yaml) · [Comparator report](verification/report.json) · [Kernel replay](verification/checker.log)

A probe assigns a real score to each row. A word is a multiset of probes, and each row's score is the sum over occurrences. Each probe scores at most one on each row and positively on at most one row. For distinct rows $i,j$, every word of length at most $q_{ij}+1$ must fail to score positively on both together. The weights are symmetric nonnegative integers with zero diagonal.

How short can a word be if it must win strictly on **all** rows? We may choose the finite probe alphabet and its real scores. Positive scores need not agree, losses have no lower bound, and tests include repeated probes.

For each vertex order compute

$$
a_i=1+\sum_{j\text{ earlier than }i}q_{ij}a_j.
$$

This counts increasing paths ending at $i$ by the product of their edge weights, including the singleton. The minimum winning length equals the least sum of these counts. To attain it, use one probe per row. Probe $j$ scores one on its own row and loses $q_{ij}$ on each later row $i$. Using it $a_j$ times gives every row total score one.

The difficult direction bounds every competing table. The induction keeps demands on the active rows. When two rows must be handled together, one endpoint may remain active with residual demand. Its resulting price determines which orientation of the pair the available budget can pay for. The [proof](TetraStereo/Replication/DelayEquality.lean) combines the source lemma, two-row estimate, price comparison and induction.

## What the comparison proves

All names below lie in `Replication.GraphMargin`. The independent [Challenge](Challenge.lean) imports only Mathlib. Each of its eight statement holes is intentional. The [Solution](Solution.lean) has no dependency on Challenge. All proof bodies and definitions are present, with no additional axioms.

| Declaration | Mathematical content | Source |
| --- | --- | --- |
| `integerDelay_eq_pathMinimum` | Theorem 1 equates the actual integer minima, including the empty row family where both are zero. | [DelayEquality](TetraStereo/Replication/DelayEquality.lean) |
| `unrestricted_delay` | A cheapest ordered table attains unit scores and competes against every finite probe type, even in a different universe. The order is chosen before the competitor. | [DelayEquality](TetraStereo/Replication/DelayEquality.lean) |
| `unrestricted_order_lower` | Every strictly winning word has length at least the cost of some injective order. | [DelayEquality](TetraStereo/Replication/DelayEquality.lean) |
| `unrestricted_priced_lower` | In Corollary 6 the demand is $1+r_i$. If all scores exceed their natural thresholds $r_i$, some order has priced demand cost at most the priced hit count, for the specified nonnegative integer prices. | [DelayEquality](TetraStereo/Replication/DelayEquality.lean) |
| `demand_order` | In Theorem 2 the full set beats every subset smaller than the row demand. An order of the active rows then costs at most the number of available positions. The rank extends to the inactive rows, whose prices are irrelevant. | [Demand](TetraStereo/Replication/Demand.lean) |
| `constant_delay` | For common weight $h-1$ with $h\ge1$, the delay on $n$ rows is the sum of the first $n$ powers of $h$, starting with exponent zero. | [Constant](TetraStereo/Replication/Constant.lean) |
| `constant_delay_three` | Three rows tested through length three give exactly $1+3+9=13$. | [Constant](TetraStereo/Replication/Constant.lean) |
| `empirical_delay` | For a nonempty row family the same optimum holds on empirical probability vectors of positive sample size. Only pairwise exclusions are assumed for arbitrary real coefficients. The attaining table scores the reciprocal of the optimum on every row. | [Empirical](TetraStereo/Replication/Empirical.lean) |

The literal minimum quantifies over finite probe types in the vertex universe. The attainment and comparison theorem removes any dependence on that convention. Recurrences define the path counts. The proof concerns additive scores and does not assert an unrestricted hypergraph coloring result.

## Origin and scope

The companion manuscript of the same title and these proofs were developed together. The [earlier preprint](https://github.com/graviterra/mathematics/blob/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/delay/article.pdf) established a continuous margin result, special cases and reductions, and posed the general integer question. We use its ordered construction and price reduction. The [earlier Lean project](https://github.com/graviterra/mathematics/tree/0f6ecbfe7dde8c6d9e5418bddc6a0913eb4c493d) supplies part of the graph and order infrastructure. The current proof resolves the unrestricted question. The historical comparisons in Section 7 are background. No outside result on games or matching is assumed in the proof.

The original Lean 4.28.0 archive contains 32 project modules. This Lean 4.37.1 port groups those sources in [Graph](TetraStereo/Replication/Graph.lean), [Bounds](TetraStereo/Replication/Bounds.lean) and [DelayEquality](TetraStereo/Replication/DelayEquality.lean). Three more files make the order on active rows, the constant-weight computation and the empirical form explicit. The original archive digest and the companion TeX digest are recorded in [formalization.yaml](formalization.yaml).

Michael J Reale directed the work and reports reviewing and understanding the full manuscript. ChatGPT Astra and OpenAI Codex agents contributed to mathematical exploration, proof development, formalization, writing and verification. Separate AI review compared the statements and manuscript. We claim neither independent human peer review nor historical priority.

## Verification

Use `sha256sum -c SHA256SUMS` at the project root. The [input hashes](verification/source.sha256) identify the local verification inputs. The [build record](verification/build.log) reports the final check with cached local objects after the bounded builds. A separate [leanchecker run](verification/checker.log) replayed each of the six proof modules and Solution. The permitted axioms are propositional extensionality, classical choice and quotient soundness.

For the full mechanical check use the pinned [workflow](.github/workflows/palomar-integer-delay.yml) with [comparator-integer-delay.json](comparator-integer-delay.json). The [local report](verification/report.json) records successful statement comparison, axiom validation and checks by Lean, NanoDa and con-ron. For local comparison the configuration used explicit paths to both external kernels in place of the legacy NanoDa flag. Tool paths in the public evidence are normalized to `/lean-4.37.1/bin/`. The build log identifies the pre-normalization report digest. The package manifest hashes the normalized files. Local checks establish no registry or editorial decision.

This proof project is licensed under [Apache 2.0](LICENSE).
