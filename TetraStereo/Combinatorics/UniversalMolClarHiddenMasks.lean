module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenModes

@[expose] public section

/-! # Randomized Pauli tests with adaptation between copies -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {m : Mode}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}

inductive Plan (E : I → I → Prop) (m : Mode) (v w : Bits I → ℂ) :
    ℕ → Result → Result → Prop
  | stop (k : ℕ) (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) :
      Plan E m v w k ⟨p,0⟩ ⟨p,0⟩
  | random {k : ℕ} {K : Type} [Fintype K] (P : K → ℝ) (p : Distribution P)
      {A B : K → Result} (next : ∀ z, Plan E m v w k (A z) (B z)) :
      Plan E m v w k (mix P A 0) (mix P B 0)
  | basis {k : ℕ} (W : Bits I → Product.Row (Sites I)) (p : Permit E m W)
      {A B : Bits I → Result} (next : ∀ z, Plan E m v w k (A z) (B z)) :
      Plan E m v w (k+1) (mix (seen W v) A 1) (mix (seen W w) B 1)

theorem Plan.test (t : Plan E m v w k x y) : Test true v w k x y := by
  induction t with
  | stop k p lo hi => exact .stop k p lo hi
  | random P p _ ih => exact .random P p ih
  | basis W p _ ih => exact .basis W p.basis ih

theorem Plan.reverse (hv : Quantum.energy (Quantum.vector v) = 1)
    (hw : Quantum.energy (Quantum.vector w) = 1) (t : Plan E m v w k x y) :
    Plan E m w v k y.flip x.flip := by
  induction t with
  | stop k p lo hi => exact .stop k (1-p) (sub_nonneg.mpr hi) (sub_le_self _ lo)
  | random P p _ ih =>
    rw [flip_mix p,flip_mix p]
    exact .random P p ih
  | basis W p _ ih =>
    rw [flip_mix (seen_dist p.basis hw),flip_mix (seen_dist p.basis hv)]
    exact .basis W p ih

theorem Plan.complement (hv : Quantum.energy (Quantum.vector v) = 1)
    (hw : Quantum.energy (Quantum.vector w) = 1) (t : Plan E m v w k x y) :
    Plan E m v w k x.flip y.flip := by
  induction t with
  | stop k p lo hi => exact .stop k (1-p) (sub_nonneg.mpr hi) (sub_le_self _ lo)
  | random P p _ ih =>
    rw [flip_mix p,flip_mix p]
    exact .random P p ih
  | basis W p _ ih =>
    rw [flip_mix (seen_dist p.basis hv),flip_mix (seen_dist p.basis hw)]
    exact .basis W p ih

variable {J : Type*} [Fintype J] {l : Layout I J n}

theorem Layout.plan (v : l.Valid E) (pos : 0 < n)
    (t : Plan E m (l.cat false) (l.cat true) k x y) : Budget (rate m ^ n) k x y := by
  have d := pow_nonneg (rate_pos m).le n
  have e := pow_le_one₀ (rate_pos m).le (rate_lt m).le (n := n)
  induction t with
  | stop k p lo hi =>
    have ok : Proper k ⟨p,0⟩ := ⟨lo,hi,le_rfl,Nat.cast_nonneg _⟩
    refine ⟨ok,ok,?_,?_,?_⟩
    · simpa using pow_le_one₀ (sub_nonneg.mpr e) (sub_le_self 1 d) (n := k)
    · simp
    simp
  | random P p _ ih => exact random_step p d e ih
  | basis W p _ ih =>
    exact observe_step (seen_dist p.basis (l.energy pos false)) (seen_dist p.basis (l.energy pos true))
      d e (Layout.mode_tv v p) ih

theorem Layout.plan_event (v : l.Valid E) (pos : 0 < n)
    (t : Plan E m (l.cat false) (l.cat true) k x y) :
    |x.accept - y.accept| ≤ 1 - (1 - rate m ^ n)^k := by
  have a := (Layout.plan v pos t).exact_cost
  have b := (Layout.plan v pos (t.complement (l.energy pos false) (l.energy pos true))).exact_cost
  simp only [Result.flip] at b
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Layout.plan_cost (v : l.Valid E) (pos : 0 < n)
    (t : Plan E m (l.cat false) (l.cat true) k x y) (s : 2/3 ≤ success x y) :
    (rate m)⁻¹ ^ n / 3 ≤ x.copies ∧ (rate m)⁻¹ ^ n / 3 ≤ y.copies ∧
    (rate m)⁻¹ ^ n / 3 ≤ (k:ℝ) := by
  have d := pow_pos (rate_pos m) n
  unfold success at s
  have step (z : ℝ) (p : 1 - rate m ^ n * z ≤ 1 - x.accept + y.accept) :
      (rate m)⁻¹ ^ n / 3 ≤ z := by
    rw [inv_pow,←one_div,div_right_comm]
    apply (div_le_iff₀ d).mpr
    linarith
  have h := Layout.plan v pos t
  have a := step _ h.expected_left
  exact ⟨a,step _ h.expected_right,a.trans h.left.budget⟩

assert_kernel_only Layout.plan_event
assert_kernel_only Layout.plan_cost

end
end TetraStereo.Clar.Hidden
