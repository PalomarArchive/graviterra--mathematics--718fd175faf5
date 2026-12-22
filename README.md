# Conditional Poisson switching at the extremes of Brownian motion

[Theorem 1.1 in the supplement](https://github.com/graviterra/mathematics/blob/aef44325ce8a29b6162d35a760e6f91f14638e82/preprints/split-langevin/2026-12-22/switch-proofs.pdf) · [Papers and proof coverage](https://github.com/graviterra/mathematics/tree/aef44325ce8a29b6162d35a760e6f91f14638e82/preprints/split-langevin/2026-12-22/) · [Original Lean development](https://github.com/graviterra/stereolib/blob/b07523e25eaaca5d3cca68673edb00c08d210e75/TetraStereo/Engine/RingRotorSplitSwitchBrownian.lean)

At the first instant the range of a Brownian path reaches $c>0$, record whether the path is at its running maximum or its running minimum. If the range doubles, the probability of finishing at the other end is **3/8**. This follows from the probability of an odd number of switches.

The theorem `BrownianRange.switching` conditions on the original filtration stopped at range $c$. For every $0<c<d$, the number of changes in $[c,d)$ has Poisson law with mean $\log(d/c)$, even after conditioning on this past. Both endpoint marks are fair at each fixed positive range. The incoming mark at a turn assigns that switch to the interval beginning there.

The proof constructs a count known at range $d$. On a single event of probability one it agrees simultaneously with the finite cardinality of the actual turns for all such intervals. This matters because the Lean function `Set.ncard` returns zero on infinite sets.

## Assumptions and proof

We assume continuous adapted paths starting at zero. For every pair of deterministic nonnegative times, the increment is centered Gaussian with variance equal to elapsed time and independent of the earlier information. The process and probability space are inputs. The clock in the molecular application is the limiting accumulated log timing ratio. The theorem here concerns that Brownian limit alone.

The [sampling argument](TetraStereo/Engine/RingRotorSplitWienerSampling.lean) and [conditional sign law](TetraStereo/Engine/RingRotorSplitSwitchLaw.lean) give the probability of a change across a cell. A [logarithmic grid](TetraStereo/Engine/RingRotorSplitSwitchGrid.lean) yields a binomial count. [Pathwise mesh convergence](TetraStereo/Engine/RingRotorSplitSwitchPath.lean) identifies the limiting count, and the [Brownian application](TetraStereo/Engine/RingRotorSplitSwitchBrownian.lean) derives the conditional law and doubling probability. The range-switching law has classical precedents listed in the metadata.

## Checking the proof

[Independent statement](Challenge.lean) · [Proved version](Solution.lean) · [Metadata](formalization.yaml) · [Registry configuration](brownian-switching.json) · [Local comparison](verification/comparator.json)

The project pins Lean and Mathlib 4.37.1. The Challenge has one deliberate proof hole. The Solution imports the development independently. The permitted axioms are propext, Quot.sound and Classical.choice.

We compiled the support modules serially under an enforced 8 GiB process-tree limit with swap disabled. We built the entry points separately and exported their declaration closures. Comparator accepted the statements, the axiom check and replays by Lean, NanoDa and con-ron. Build and export stages appear as skipped in the [report](verification/comparator.json) because we supplied the [previously generated exports](verification/exports.sha256). The [local configuration](verification/local-config.json) enables both external kernels.

For a fresh check, use the pinned dependencies and follow the [Palomar verification procedure](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61) from the root using brownian-switching.json. Check the [digests](verification/inputs.sha256) with `sha256sum --check verification/inputs.sha256`. These records describe local checks. Palomar performs its own verification and review.

## Credit

Michael J Reale directed the research at Graviterra. ChatGPT Astra and collaborating AI agents developed the arguments and Lean proofs. OpenAI Codex agents prepared this port, the independent statement and the verification records. No external human review is claimed.
