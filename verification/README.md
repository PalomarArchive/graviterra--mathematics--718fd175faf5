# Local verification of the graph rank theorem

The port uses Lean 4.37.1 and Mathlib revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The [manifest](../lake-manifest.json) pins all dependencies. Only this declaration was exported as a research target.

```text
Graviterra.Refocusing.graph_power_rank
```

The TetraStereo bounded helper checked the [five-module plan](plan.txt) and compiled the modules serially with warnings treated as errors. The checks used an 8 GiB cgroup limit and zero swap. The build reused a local Mathlib cache. Challenge and Solution were built separately. The sole expected warning is the deliberate statement hole in Challenge.

The official [project configuration](../comparator-refocusing.json) names the theorem and three permitted axioms. The [local configuration](local.json) also requests NanoDa and con-ron. Local Comparator matched the statements, passed the axiom check and accepted the proof in all three kernel reports. The [report](report.json) shows skipped build and export stages because the inputs were prepared before invoking Comparator. The [export digests](exports.sha256) identify those inputs. The large exports are omitted.

## Reproducing the comparison

Use an isolated checkout with the pinned libraries available. In the parent TetraStereo workspace, follow its build limits, preflight the module selection with the bounded helper, and keep the entire build and comparison in an aggregate memory scope. Once the five proof modules have been compiled, the following commands run from the project root.

```bash
set -euo pipefail
lake build Challenge.lean
lake --wfail build Solution.lean
targets="Quot Quot.mk Quot.lift Quot.ind Graviterra.Refocusing.graph_power_rank propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam"
for module in Challenge Solution; do
  lake env leanexport "$module" -- $targets > "$module.export"
done
lake comparator --config verification/local.json \
  --challenge-from-export Challenge.export \
  --solution-from-export Solution.export --json > local-report.json
```

The kernel checks apply to the formal declaration. They do not decide whether the manuscript explains every assumption adequately, establish historical novelty, or constitute registry approval.
