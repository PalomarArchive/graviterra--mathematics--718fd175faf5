module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenChannel

@[expose] public section

/-! # Blackwell comparison reduces to total variation for a common contrast -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {K L : Type*} [Fintype K] [Fintype L] {P Q : K → ℝ} {U V : L → ℝ} {r h g : ℝ}

/-- A stochastic postprocessing of a binary experiment, the same under both hypotheses. -/
def Garble (P Q : K → ℝ) (U V : L → ℝ) : Prop :=
  ∃ F : K → L → ℝ, (∀ x, Distribution (F x)) ∧
    (∀ y, U y = ∑ x, P x * F x y) ∧ (∀ y, V y = ∑ x, Q x * F x y)

theorem Garble.tv (e : Garble P Q U V) : variation U V ≤ variation P Q := by
  obtain ⟨F,f,a,b⟩ := e
  rw [variation,variation,←sum_div,←sum_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑ y, ∑ x, |P x - Q x| * F x y := by
      refine sum_le_sum fun y _ => ?_
      rw [a,b,←sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans_eq
      refine sum_congr rfl fun x _ => ?_
      rw [←sub_mul,abs_mul,abs_of_nonneg ((f x).1 y)]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [←mul_sum,(f x).2,mul_one]

theorem garble_positive (p : Distribution P) (q : Distribution Q)
    (u : Distribution U) (v : Distribution V) (c : Contrast r P Q) (t : Contrast r U V)
    (a : h = variation P Q) (b : g = variation U V) (pos : 0 < h)
    (top : h < r) (e : g ≤ h) : Garble P Q U V := by
  have rp := pos.trans top
  have gp := sub_pos.mpr (lt_of_le_of_lt e top)
  refine ⟨fun x y => channel r h g (P x - Q x) (U y) (V y),
    fun _ => channel_distribution _ pos e top b u v t,?_,?_⟩
  · intro y
    have m := c.masses rp p q
    rw [←a] at m
    rw [channel_total p m.1 m.2]
    unfold remainder
    field_simp
    ring
  intro y
  have m := c.opposite rp p q
  rw [←a] at m
  rw [channel_total q m.1 m.2]
  unfold remainder
  field_simp
  ring

theorem indistinguishable (e : variation P Q ≤ 0) : P = Q := by
  have d := le_antisymm e (variation_nonnegative P Q)
  have z := (sum_eq_zero_iff_of_nonneg (s := univ)
    (f := fun z => |P z-Q z|/2) (fun z _ => by positivity)).mp d
  funext x
  simpa [sub_eq_zero] using z x (mem_univ x)

theorem garble_iff (p : Distribution P) (q : Distribution Q)
    (u : Distribution U) (v : Distribution V) (c : Contrast r P Q) (t : Contrast r U V)
    (top : variation P Q < r) : Garble P Q U V ↔ variation U V ≤ variation P Q := by
  refine ⟨Garble.tv,fun e => ?_⟩
  rcases lt_or_ge 0 (variation P Q) with pos|z
  · exact garble_positive p q u v c t rfl rfl pos top e
  rw [←indistinguishable (e.trans z)]
  exact ⟨fun _ => U,fun _ => u,fun _ => by rw [←sum_mul,p.2,one_mul],
    fun _ => by rw [←sum_mul,q.2,one_mul]⟩

assert_kernel_only Garble.tv
assert_kernel_only garble_iff

end
end TetraStereo.Clar.Hidden
