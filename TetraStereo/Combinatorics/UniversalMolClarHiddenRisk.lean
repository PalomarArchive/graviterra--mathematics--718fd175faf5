module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenProtocol

@[expose] public section

/-! # Worst-case and expected costs of adaptive discrimination -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {b : Bool} {n k : ℕ} {x y : Result}

def Result.flip (x : Result) : Result := ⟨1-x.accept,x.copies⟩

theorem flip_mix {K : Type*} [Fintype K] {P : K → ℝ} (p : Distribution P)
    (A : K → Result) (c : ℕ) :
    (mix P A c).flip = mix P (fun z => (A z).flip) c := by
  simp only [Result.flip,mix,average,mul_sub,mul_one,sum_sub_distrib,p.2]

def success (x y : Result) := (x.accept + (1-y.accept)) / ((2 : ℕ) : ℝ)

theorem Test.complement {v w : Bits I → ℂ}
    (hv : Quantum.energy (Quantum.vector v) = 1) (hw : Quantum.energy (Quantum.vector w) = 1)
    (t : Test b v w k x y) : Test b v w k x.flip y.flip := by
  induction t with
  | stop k p lo hi => exact .stop k (1-p) (sub_nonneg.mpr hi) (sub_le_self _ lo)
  | random P p _ ih =>
    rw [flip_mix p,flip_mix p]
    exact .random P p ih
  | basis W h _ ih =>
    rw [flip_mix (seen_dist h hv),flip_mix (seen_dist h hw)]
    exact .basis W h ih
  | localEffects ok M h _ ih =>
    rw [flip_mix (record_dist h hv),flip_mix (record_dist h hw)]
    exact .localEffects ok M h ih

theorem event_bound {J : Type*} [Fintype J] (l : Layout I J n) (pos : 0 < n)
    (t : Test b (l.cat false) (l.cat true) k x y) :
    |x.accept - y.accept| ≤ 1 - (1 - base b ^ n)^k := by
  have a := (test_le l pos t).exact_cost
  have e := (test_le l pos (t.complement (l.energy pos false) (l.energy pos true))).exact_cost
  simp only [Result.flip] at e
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Budget.expected_cost (h : Budget (base b ^ n) k x y)
    (s : 2/3 ≤ success x y) :
    (base b)⁻¹ ^ n / 3 ≤ x.copies ∧ (base b)⁻¹ ^ n / 3 ≤ y.copies ∧
    (base b)⁻¹ ^ n / 3 ≤ (k:ℝ) := by
  have d := pow_pos (base_pos b) n
  unfold success at s
  have step (v : ℝ) (p : 1 - base b ^ n * v ≤ 1 - x.accept + y.accept) :
      (base b)⁻¹ ^ n / 3 ≤ v := by
    rw [inv_pow,←one_div,div_right_comm]
    apply (div_le_iff₀ d).mpr
    linarith
  have a := step _ h.expected_left
  exact ⟨a,step _ h.expected_right,a.trans h.left.budget⟩

assert_kernel_only event_bound
assert_kernel_only Budget.expected_cost

end
end TetraStereo.Clar.Hidden
