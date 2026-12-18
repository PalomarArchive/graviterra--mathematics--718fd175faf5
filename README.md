# Universal reconstruction of finite systems of reversible moves

**Michael Reale, Ph.D.** · [Graviterra](https://www.graviterra.org/)

[Manuscript](https://github.com/graviterra/mathematics/tree/main/preprints/reversible-reconstruction/2026-12-18) · [Theorem 1](Challenge.lean) · [Proof](Solution.lean) · [Local verification](VERIFICATION.md) · [Project metadata](formalization.yaml)

When do counts of return journeys determine the moves of an entire system? With at most **8,597 states**, it suffices to compare every test of up to five words, each shorter than $2n^2$. Each test counts the starts from which **every** word returns. Each word starts afresh at that same state. The number of tests can be large.

## The two declarations

[Challenge.lean](Challenge.lean) defines signed moves as partial maps. A successful step in one direction has the opposite step as its inverse. Failure propagates through a walk. Names remain fixed under relabelling. The alphabet can be infinite.

* [`Graviterra.Reversible.reconstruction`](Solution.lean#L72) proves the equivalence between equal counts and the existence of one common permutation. For positive arity $k$, it suffices that $n < 2^{k+1}$, that $n < b!(1+T_r(2b+3))/2$ for some nonnegative $b+r=k$, or that $k=5$ and $n\le 8597$. Here $T_r$ is the Chebyshev polynomial of the first kind.
* [`Graviterra.Reversible.five_bounded`](Solution.lean#L92) isolates the five-word case. The theorem gives a sufficient bound. The largest possible state count for this guarantee remains a separate question.

Both populations are indexed by a common finite type. One can choose such indices for any two populations of equal size. The Lean statements also cover zero states. The manuscript starts at one.

## Follow the proof

1. [Paired transition matrices](TetraStereo/Combinatorics/UniversalMolPortRows.lean) and [finite-dimensional spans](TetraStereo/Combinatorics/UniversalMolPortFinite.lean) bound the word length.
2. [Compression](TetraStereo/Combinatorics/UniversalMolPortCompression.lean) gives the exponential bound. [Recovery](TetraStereo/Combinatorics/UniversalMolPortRecovery.lean) assembles a common permutation.
3. [The transfer argument](TetraStereo/Combinatorics/UniversalMolPortReduction.lean) reduces blocked transitions to tests on finite group actions. [The polynomial sieve](TetraStereo/Combinatorics/UniversalMolPortSieve.lean) gives the factorial–Chebyshev bound.
4. [Orbit populations](TetraStereo/Combinatorics/UniversalMolPortGap.lean), [subgroup parity](TetraStereo/Combinatorics/UniversalMolPortParity.lean) and [descent](TetraStereo/Combinatorics/UniversalMolPortDescent.lean) give the [8,597-state result](TetraStereo/Combinatorics/UniversalMolPortDoubling.lean).

## Provenance and scope

Michael Reale, Ph.D., directed the research at Graviterra and maintains it. ChatGPT Astra performed the mathematical search and original Lean formalization. Codex ported the relevant dependencies, prepared the standalone statements and proved their correspondence with the existing definitions. See [formalization.yaml](formalization.yaml) for the division of work.

This branch adapts the [16 December 2026 sources](https://github.com/graviterra/mathematics/tree/7dc112efbf8ace1cc6a43fca3253d71e97771c45/preprints/reversible-reconstruction/2026-12-16/lean) under [Apache 2.0](LICENSE). It isolates Theorem 1 for [Palomar](https://palomar-registry.org/about). The [original evidence package](https://github.com/graviterra/mathematics/tree/7dc112efbf8ace1cc6a43fca3253d71e97771c45/preprints/reversible-reconstruction/2026-12-16) retains the optimization, examples, network applications and cost analysis. The local checks do not establish independent peer review or registration.
