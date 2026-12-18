# Verification of Theorem 1

[Statement](Challenge.lean) · [Solution](Solution.lean) · [Local Comparator report](verification/comparator.json) · [Configuration](comparator.json) · [Proof sources](https://github.com/graviterra/mathematics/tree/8052f61f78aacc5f28bcac307b303a7254164be6)

On 18 December 2026, both `Graviterra.Reversible.reconstruction` and `Graviterra.Reversible.five_bounded` passed local statement comparison, axiom checks and replay by Lean, NanoDa and con-ron. The two targets share a proof development. The second specializes the first to five words. The [Palomar Registry](https://palomar-registry.org/) performs its own verification and review.

## What was checked

* **Statement.** The Challenge imports only Mathlib. It spells out the inverse law, left-to-right evaluation, shared-start return counts, the Chebyshev recurrence and the three bounds. Its two deliberate `sorry` declarations mark the questions for Comparator. There are no definition holes.
* **Proof.** The Solution imports the ported development without importing the Challenge. The bridge proves agreement of endpoint evaluation, counts and the polynomial recurrence with the internal definitions. There are no proof placeholders in the Solution or its local imports.
* **Assumptions.** Lean reports exactly `propext`, `Classical.choice` and `Quot.sound` for each target. The test bound is strict in the word length. Each list may contain up to $k$ words, tested from a common start. There is no restriction on the total number of lists.
* **Local replay.** The 36 supporting modules and both entry points were rebuilt from [commit 8052f61](https://github.com/graviterra/mathematics/commit/8052f61f78aacc5f28bcac307b303a7254164be6) in a separate checkout with an empty project build directory. Both builds reused the pinned external Mathlib cache. The serial helper ran under a 7 GiB aggregate cgroup limit with swap disabled. The two local builds produced byte-identical exports. The final commit adds documentation and the replay record.
* **Verifier inputs.** Lean [4.37.1](lean-toolchain), Mathlib [58f6e1a](lake-manifest.json), Comparator 0.1.0. The recorded result covers the full exported declaration closures, including 18,804 declarations in the solution replay accepted by con-ron.

## Reproduction

On a suitably provisioned Linux runner with a process-tree memory limit, use a clean checkout at the cited revision. Follow [Palomar’s verification procedure](https://github.com/PalomarRegistry/PalomarTemplate/blob/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6/scripts/verify-comparator.sh) with this project's configuration. The standard [submission](https://palomar-registry.org/how-to-submit) uses the project root, `Challenge`, `Solution`, `formalization.yaml` and `comparator.json`.

For the recorded run, the local build and export stages ran separately. Comparator received the exports through `--challenge-from-export` and `--solution-from-export` with the bundled NanoDa and con-ron executables registered in a temporary copy of the configuration. This explains the skipped build and export stages in the report. The [registry verifier's explanation](https://github.com/PalomarRegistry/PalomarSubmission/blob/caa497978142027688f3644be6a876fc0a797180/docs/comparator-declaration-closure.md) describes the targets included in each export.

| Export | SHA-256 |
|---|---|
| Challenge | `2d8860a4ce69a7e755215c10525d6ba941415a5eed1f0da4fcb7bddab2eb3f88` |
| Solution | `2a19194c61e7da87bbb4a9ace380ebe07901cc40af9726c18ac88e15646b2c66` |

## Changes from the 16 December proof package

The [original package](https://github.com/graviterra/mathematics/tree/7dc112efbf8ace1cc6a43fca3253d71e97771c45/preprints/reversible-reconstruction/2026-12-16/lean) retains the Lean 4.28.0 sources. This branch selects the modules needed for Theorem 1, ports their imports and visibility, and updates tactics and lemma names for Mathlib 4.37.1. It omits unrelated examples, special cases and network applications from the selected files. Comparator checks the axiom closure of the two advertised results in place of the original per-file verification command. No claim about other statements in the manuscript is inferred from this replay.
