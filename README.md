# Two noise levels in split Langevin dynamics and two stopped Brownian maxima

[Paper, Theorems 2.1, 3.3 and 3.4](https://github.com/graviterra/mathematics/blob/aef44325ce8a29b6162d35a760e6f91f14638e82/preprints/split-langevin/2026-12-22/launch-transition.pdf) · [Proof coverage](https://github.com/graviterra/mathematics/blob/aef44325ce8a29b6162d35a760e6f91f14638e82/preprints/split-langevin/2026-12-22/claims.md) · [Original Lean development](https://github.com/graviterra/stereolib/blob/b07523e25eaaca5d3cca68673edb00c08d210e75/TetraStereo/Engine/RingRotorSplitTransition.lean)

How much can a record of positions reveal about the starting velocity if the same splitting schedule is used at two noise levels? The limiting pair can be read off **one Brownian path**. Stop it when the running range first reaches 1, then again when it reaches $c>1$. Take the first running maximum and the second running maximum divided by $c$.

The theorem `LangevinScale.two_scale` compares displacement noise amplitudes $e^{-L}$ and $e^{-cL}$. Divide the respective log Fisher information values by $2L$ and $2cL$. For thresholds $x,y$ in the unit interval, the probability of exceeding both thresholds tends to the corresponding Brownian probability. This holds for the full record and for a shared deterministic horizon $n(L)$ with $n(L)/L^2$ tending to infinity.

## Assumptions and proof

The known initial position, normalized launch velocity, known Borel kicks and independent Gaussian innovations specify the scalar experiment. The log drift ratios are revealed, bounded, centered, independent and identically distributed with positive variance. The second drift length can depend on the schedule. This includes a fixed total drift length. The thermostat multiplier is nonnegative and common across schedules. The probability over schedules and the Brownian law can live on separate spaces.

The [information reduction](TetraStereo/Engine/RingRotorSplitTransition.lean) removes the nuisance parameters. A [random walk exit calculation](TetraStereo/Engine/RingRotorSplitExitMixture.lean) and the [joint Brownian law](TetraStereo/Engine/RingRotorSplitWienerJoint.lean) then give the same integral. The compared result covers the joint upper tails. Convergence of the whole process and convergence of stopping rules are separate questions.

## Checking the proof

[Independent statement](Challenge.lean) · [Proved version](Solution.lean) · [Metadata](formalization.yaml) · [Registry configuration](langevin-two-scale.json) · [Local comparison](verification/comparator.json)

The project pins Lean and Mathlib 4.37.1. The Challenge has one deliberate proof hole. The Solution imports the development independently. The permitted axioms are propext, Quot.sound and Classical.choice.

We compiled the support modules serially under an enforced 8 GiB process-tree limit with swap disabled. We built the entry points separately and exported their declaration closures. Comparator accepted the statements, the axiom check and replays by Lean, NanoDa and con-ron. Build and export stages appear as skipped in the [report](verification/comparator.json) because we supplied the [previously generated exports](verification/exports.sha256). The [local configuration](verification/local-config.json) enables both external kernels.

For a fresh check, use the pinned dependencies and follow the [Palomar verification procedure](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61) from the root using langevin-two-scale.json. Check the [digests](verification/inputs.sha256) with `sha256sum --check verification/inputs.sha256`. These records describe local checks. Palomar performs its own verification and review.

## Credit

Michael J Reale directed the research at Graviterra. ChatGPT Astra and collaborating AI agents developed the arguments and Lean proofs. OpenAI Codex agents prepared this port, the independent statement and the verification records. No external human review is claimed.
