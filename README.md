# Information in one exact split Langevin record

This project formalizes Theorem 1.1 of [A statistical phase transition in
split Langevin molecular dynamics](https://github.com/graviterra/mathematics/blob/aef44325ce8a29b6162d35a760e6f91f14638e82/preprints/split-langevin/2026-12-22/launch-transition.pdf)
by Michael J Reale and ChatGPT Astra, dated 22 December 2026.

Observe all subsequent positions, starting at the first step. At launch,
retain the position just before the first thermostat in each coordinate
where the squared exposure series diverges. The result gives four claims
about that vector.

1. Two fixed launches give equivalent record laws exactly when their
   retained vectors agree. Otherwise the laws are mutually singular.
2. One measurable decoder recovers that vector for every launch on a
   common bath event of probability one.
3. A measurable function of the launch can be recovered almost surely for
   every launch exactly when it is constant on each fibre of this vector.
4. For two launch distributions independent of the bath, absolute
   continuity and mutual singularity of the record laws are exactly the
   corresponding relations between the two retained-vector laws.

## Statement and proof

[Challenge.lean](Challenge.lean) specifies the experiment from Mathlib
alone. Its one deliberate `sorry` marks the theorem for comparison.
[Solution.lean](Solution.lean) proves `ExactLaunch.classification` from the
seventeen source modules under [TetraStereo](TetraStereo). Neither the
solution nor its imports depend on the challenge. The pinned Lean and
Mathlib versions are both 4.37.1.

The Lean coefficient `exposure i n` equals the manuscript coefficient
at step `n + 1` multiplied by `(-1)^n * b 0`. Since the initial second
drift length is nonzero, the same coordinates are retained. The
formalization allows signed nonzero noise scales and second drift lengths,
arbitrary real first drift lengths and thermostat multipliers, general
measurable target spaces and s-finite launch measures.

[formalization.yaml](formalization.yaml) records the precise scope, the
earlier Lean sources and AI contributions. [exact-launch.json](exact-launch.json)
selects the single theorem for comparison.

## Checking the proof

[Independent statement](Challenge.lean) · [Proved version](Solution.lean) · [Metadata](formalization.yaml) · [Registry configuration](exact-launch.json) · [Local comparison](verification/comparator.json)

The project pins Lean and Mathlib 4.37.1. The Challenge has one deliberate proof hole. The Solution imports the development independently. The permitted axioms are propext, Quot.sound and Classical.choice.

We compiled the support modules serially under an enforced 8 GiB process-tree limit with swap disabled. We built the entry points separately and exported their declaration closures. Comparator accepted the statements, the axiom check and replays by Lean, NanoDa and con-ron. Build and export stages appear as skipped in the [report](verification/comparator.json) because we supplied the [previously generated exports](verification/exports.sha256). The [local configuration](verification/local-config.json) enables both external kernels.

For a fresh check, use the pinned dependencies and follow the [Palomar verification procedure](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61) from the root using exact-launch.json. Check the [digests](verification/inputs.sha256) with `sha256sum --check verification/inputs.sha256`. These records describe local checks. Palomar performs its own verification and review.

## Credit

Michael J Reale directed the research at Graviterra. ChatGPT Astra and collaborating AI agents developed the arguments and Lean proofs. OpenAI Codex agents prepared this port, the independent statement and the verification records. No external human review is claimed.
