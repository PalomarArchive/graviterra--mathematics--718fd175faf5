# How many readings identify a split Langevin clock?

This project formalizes Theorem 5.3 and the infinite-clock discussion in
[Brownian switching in split Langevin dynamics](https://github.com/graviterra/mathematics/blob/aef44325ce8a29b6162d35a760e6f91f14638e82/preprints/split-langevin/2026-12-22/brownian-switching.pdf)
by Michael J Reale and ChatGPT Astra, dated 22 December 2026.

A clock consists of positive pairs $(u_i,v_i)$. A reading at displacement
variance $x>0$ gives the exact information defined recursively by the
following update, where $W$ is the value for the remaining steps.

$$
K(x) = \frac{(u+v)^2+(u^2+xv^2)W(x)}{1+x+xW(x)}.
$$

The empty clock has value zero. The reading of an infinite clock is
the supremum over finite prefixes. The formalization starts from this
recursion. Its input is an exact property of the observation law.

## What the theorem gives

* At known finite length $N\ge 1$, every set of $2N-1$ distinct positive
  variances determines both entries in each earlier pair and the sum of the
  last pair. The derivative of this square map is bijective in log coordinates
  around every clock. The last pair is rescaled together to vary its sum.
* At any clock, fewer distinct readings leave a different parameter vector
  with the same answers. The alternative preserves any strict common upper
  bound on the second coefficients. The theorem covers arbitrary short
  panels and the entire transcript of well-founded adaptive decision trees.
* For infinite clocks a finite prefix can fix the entire transcript.
  Even when every second coefficient is prescribed, the result holds for
  any deterministic policy that stops on every realizable clock of this kind.

The last clause uses a new construction in [Solution.lean](Solution.lean).
At round $i$, set $u_i=xv_i$ for the next queried variance $x$.
The answer then ignores all subsequent coefficients. These successive
choices define one infinite clock. Its first $n$ pairs determine its
history through round $n$. The policy must stop on this particular clock,
so every extension of the stopping prefix yields the same stopped history.

## Verification

[Challenge.lean](Challenge.lean) defines the experiment using only Mathlib
and contains one deliberate theorem hole for comparison.
[Solution.lean](Solution.lean) proves `InverseReadings.sharp_count` from
the fourteen modules in [TetraStereo](TetraStereo). It does not import the
challenge. Lean and Mathlib are pinned to 4.37.1.

[formalization.yaml](formalization.yaml) records the earlier Lean sources,
scope and AI contributions. [inverse-readings.json](inverse-readings.json)
selects the theorem for comparison.

## Checking the proof

[Independent statement](Challenge.lean) · [Proved version](Solution.lean) · [Metadata](formalization.yaml) · [Registry configuration](inverse-readings.json) · [Local comparison](verification/comparator.json)

The project pins Lean and Mathlib 4.37.1. The Challenge has one deliberate proof hole. The Solution imports the development independently. The permitted axioms are propext, Quot.sound and Classical.choice.

We compiled the support modules serially under an enforced 8 GiB process-tree limit with swap disabled. We built the entry points separately and exported their declaration closures. Comparator accepted the statements, the axiom check and replays by Lean, NanoDa and con-ron. Build and export stages appear as skipped in the [report](verification/comparator.json) because we supplied the [previously generated exports](verification/exports.sha256). The [local configuration](verification/local-config.json) enables both external kernels.

For a fresh check, use the pinned dependencies and follow the [Palomar verification procedure](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61) from the root using inverse-readings.json. Check the [digests](verification/inputs.sha256) with `sha256sum --check verification/inputs.sha256`. These records describe local checks. Palomar performs its own verification and review.

## Credit

Michael J Reale directed the research at Graviterra. ChatGPT Astra and collaborating AI agents developed the arguments and Lean proofs. OpenAI Codex agents prepared this port, the independent statement and the verification records. No external human review is claimed.
