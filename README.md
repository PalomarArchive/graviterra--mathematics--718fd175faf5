# Optimal prediction of three Brownian times from the largest turns of the range

[Supplement, Theorem 6.1](https://github.com/graviterra/mathematics/blob/aef44325ce8a29b6162d35a760e6f91f14638e82/preprints/split-langevin/2026-12-22/switch-proofs.pdf) · [Brownian paper, Theorem 6.5](https://github.com/graviterra/mathematics/blob/aef44325ce8a29b6162d35a760e6f91f14638e82/preprints/split-langevin/2026-12-22/brownian-switching.pdf) · [Proof coverage](https://github.com/graviterra/mathematics/blob/aef44325ce8a29b6162d35a760e6f91f14638e82/preprints/split-langevin/2026-12-22/claims.md)

Stop a Brownian path when its range first reaches $C>0$. Suppose the time stamps have been lost. We know which endpoint the path reached last and the ranges where the growing endpoint changed. How well can we reconstruct the times?

Let $Q$ be the sum of the squares of the turn levels and $I$ the indicator for finishing at the maximum. The theorem `BrownianPrediction.forecasts` proves the following least-squares predictions and fractions of variance explained.

| Target | Predictor | Full list | Largest $n$ turns and final mark |
|---|---|---|---|
| Completion time | $(C^2+Q)/3$ | $1/3$ | $(1-5^{-n})/3$ |
| Earlier extremum time | $Q/3$ | $5/7$ | $5(1-5^{-n})/7$ |
| First time at the maximum | $(C^2 I+Q)/3$ | $5/8$ | $5/8-5/(16\cdot 5^n)$ |

For finite lists replace $Q$ by the sum of the retained squares plus half the smallest retained square. For $n=0$ use $C^2/2$. The final mark alone explains $5/16$ of the variance in the time of the maximum. Each additional turn removes four fifths of the remaining gap to the full-list gain.

## Assumptions and proof

The input is a continuous adapted process starting at zero with centered Gaussian increments of the correct variance, independent of the past at deterministic times. At each fixed positive range the proof gives a measurable decreasing enumeration whose values almost surely exhaust the actual switch set and whose squares are summable. It gives the three second moments, orthogonality of residuals and optimality against all square-integrable competitors measurable from the retained data.

The estimates concern completed paths of zero-drift Brownian motion. Application to finite molecular records would require a separate argument. The proof combines [complete observations](TetraStereo/Engine/RingRotorSplitSwitchForecast.lean), [finite observations](TetraStereo/Engine/RingRotorSplitExtremaRank.lean) and [exact risk reductions](TetraStereo/Engine/RingRotorSplitSwitchRank.lean).

## Checking the proof

[Independent statement](Challenge.lean) · [Proved version](Solution.lean) · [Metadata](formalization.yaml) · [Registry configuration](brownian-prediction.json) · [Local comparison](verification/comparator.json)

The project pins Lean and Mathlib 4.37.1. The Challenge has one deliberate proof hole. The Solution imports the development independently. The permitted axioms are propext, Quot.sound and Classical.choice.

We compiled the support modules serially under an enforced 8 GiB process-tree limit with swap disabled. We built the entry points separately and exported their declaration closures. Comparator accepted the statements, the axiom check and replays by Lean, NanoDa and con-ron. Build and export stages appear as skipped in the [report](verification/comparator.json) because we supplied the [previously generated exports](verification/exports.sha256). The [local configuration](verification/local-config.json) enables both external kernels.

For a fresh check, use the pinned dependencies and follow the [Palomar verification procedure](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61) from the root using brownian-prediction.json. Check the [digests](verification/inputs.sha256) with `sha256sum --check verification/inputs.sha256`. These records describe local checks. Palomar performs its own verification and review.

## Credit

Michael J Reale directed the research at Graviterra. ChatGPT Astra and collaborating AI agents developed the arguments and Lean proofs. OpenAI Codex agents prepared this port, the independent statement and the verification records. No external human review is claimed.
