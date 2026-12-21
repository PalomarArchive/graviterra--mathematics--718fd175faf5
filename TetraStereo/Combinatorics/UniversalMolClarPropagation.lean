module

public import TetraStereo.Combinatorics.UniversalMolClarParent

@[expose] public section

/-! # A five-round certificate for the common kernel on six sites

Remove the component of a vector fixed by entries 42 and 52. The
remaining entries vanish by equations of the form 3a = 0 or
a + b + c = 0 with both b and c already known to vanish.
Only the assignment of depths is supplied. The kernel checks a
justifying local equation for every one of the 64 indices.
-/
namespace TetraStereo.Clar.Quantum.Ring
open Finset
open scoped Classical ComplexConjugate
noncomputable section

def depth (x : State) : ℕ :=
  match number x with
  | 42 | 52 => 0
  | 9 | 18 | 27 | 36 | 44 | 45 | 50 | 54 => 2
  | 13 | 19 | 26 | 38 | 41 => 3
  | 11 | 22 | 25 | 37 => 4
  | 21 => 5
  | _ => 1

set_option maxHeartbeats 2000000 in
theorem schedule : ∀ x : State, number x = 42 ∨ number x = 52 ∨
    ∃ i : Site, (number (t i (s i x)) = number x ∧ number (u i (s i x)) = number x) ∨
      (depth (t i (s i x)) < depth x ∧ depth (u i (s i x)) < depth x) := by
  apply on_bits
  decide +kernel

theorem zero_kernel {v : State → ℂ} (h : Killed v)
    (a : v (bits 42) = 0) (b : v (bits 52) = 0) : ∀ x, v x = 0 := by
  suffices step : ∀ n : ℕ, ∀ x, depth x = n → v x = 0 from fun x => step _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx
    rcases schedule x with ha|hb|⟨i,hi⟩
    · rw [number_inj (show number x = number (bits 42) by rw [bits_ok,ha];rfl),a]
    · rw [number_inj (show number x = number (bits 52) by rw [bits_ok,hb];rfl),b]
    have e := h i (s i x)
    rw [act,show s i (s i x) = x from exchange_inv ..] at e
    rcases hi with ⟨ht,hu⟩|⟨ht,hu⟩
    · rw [number_inj ht,number_inj hu] at e
      linear_combination e / 3
    · rw [ih _ (ht.trans_eq hx) _ rfl,ih _ (hu.trans_eq hx) _ rfl,add_zero,add_zero] at e
      exact e

set_option maxHeartbeats 1500000 in
theorem annihilate : ∀ a : Bool, ∀ i x, raw a (s i x) + raw a (t i x) + raw a (u i x) = 0 := by
  intro a i
  apply on_bits
  revert a i
  decide +kernel

theorem in_kernel {v : State → ℂ} (h : InCode V v) : Killed v := by
  obtain ⟨d,rfl⟩ := h
  intro i x
  simp only [act,lift,← sum_add_distrib]
  apply sum_eq_zero
  intro a _
  rw [V,V,V,← mul_add,← mul_add,← mul_add,← mul_add,← Int.cast_add,← Int.cast_add,
    annihilate,Int.cast_zero,mul_zero,mul_zero]

def interpolate (v : State → ℂ) (a : Bool) :=
  if a then v (bits 52) / (4 * root) else v (bits 42) - 3/4 * v (bits 52)

theorem anchors (v : State → ℂ) :
    lift V (interpolate v) (bits 42) = v (bits 42) ∧
    lift V (interpolate v) (bits 52) = v (bits 52) := by
  have e : raw false (bits 42) = 1 ∧ raw true (bits 42) = 3 ∧
      raw false (bits 52) = 0 ∧ raw true (bits 52) = 4 := by decide +kernel
  simp [lift,V,adjust,interpolate,e.1,e.2.1,e.2.2.1,e.2.2.2]
  constructor <;> field_simp [root_ne]
  ring

theorem kernel_code (v : State → ℂ) : Killed v ↔ InCode V v := by
  refine ⟨fun hv => ?_,in_kernel⟩
  let w := lift V (interpolate v)
  have hw : Killed w := in_kernel ⟨_,rfl⟩
  have h : Killed (v-w) := by
    intro i x
    have e := hv i x
    have g := hw i x
    simp only [act,Pi.sub_apply] at *
    linear_combination e - g
  have z := zero_kernel h (sub_eq_zero.mpr (anchors v).1.symm)
    (sub_eq_zero.mpr (anchors v).2.symm)
  exact ⟨interpolate v,funext fun x => sub_eq_zero.mp (z x)⟩

theorem witness : HasWitness V :=
  ⟨parent,parent_span,parent_nonneg,fun v => (kernel_eq v).trans (kernel_code v)⟩

assert_kernel_only schedule
assert_kernel_only zero_kernel
assert_kernel_only kernel_code
assert_kernel_only witness
end
end TetraStereo.Clar.Quantum.Ring
