module

public import TetraStereo.Combinatorics.UniversalMolClarRanksPin

@[expose] public section

/-! # A sharp example on each individual Y support

For every prescribed nonempty support there is an obstructing pair
with no other differing Y support. When even the empty support is
unmeasured, two computational basis states suffice.
-/
namespace TetraStereo.Clar.Quantum.Ranks
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

variable {k : ℕ}

def rest (S : Finset (Fin (k+1))) := univ.filter fun i : Fin k => i.succ ∈ S

theorem rest_size (S : Finset (Fin (k+1))) :
    S.card = (if 0 ∈ S then 1 else 0) + (rest S).card := by
  have e : univ.filter (fun i => i ∈ S) = S := by ext i;simp
  calc
    _ = (univ.filter fun i => i ∈ S).card := congrArg Finset.card e.symm
    _ = _ := by simp only [rest,card_filter,Fin.sum_univ_succ]

theorem split_yset (w : Word (Fin (k+1))) (S : Finset (Fin (k+1))) :
    yset w = S ↔ (w 0 = Y ↔ 0 ∈ S) ∧ yset (Fin.tail w) = rest S := by
  constructor
  · intro h
    constructor
    · simpa [yset] using (show 0 ∈ yset w ↔ 0 ∈ S by rw [h])
    · ext i
      simpa only [rest,yset,mem_filter,mem_univ,true_and] using! (show i.succ ∈ yset w ↔ i.succ ∈ S by rw [h])
  rintro ⟨e,t⟩
  ext i
  cases i using Fin.cases with
  | zero => simpa [yset] using e
  | succ j =>
    simpa only [rest,yset,mem_filter,mem_univ,true_and] using!
      (show j ∈ yset (Fin.tail w) ↔ j ∈ rest S by rw [t])

theorem reflect_prefix (s : Bool) (T : Table (Fin k)) :
    reflect (prepend s T) = prepend (!s) (reflect T) := by
  funext w
  by_cases e : w 0 = Y
  · cases s <;> simp [reflect,ycount,e,pow_add,prepend,pol,sign,mul_comm]
  simp [reflect,ycount,e,prepend,pol]

theorem first_only (S : Finset (Fin (k+1))) (head : 0 ∈ S) (empty : rest S = ∅) :
    Pair 1 (fun w => yset w ≠ S) := by
  have h : RankBound (ground k) 1 := point_rank _
  refine ⟨prepend false (ground k),prepend true (ground k),?_,?_,?_,?_,?_,?_⟩
  · norm_num
    exact prepend_rank h _
  · norm_num
    exact prepend_rank h _
  · intro e
    have bad := congrFun e (Fin.cons Y (fun _ => one))
    norm_num [prepend,ground,point_eye,pol,sign] at bad
  · intro w n
    by_cases e : w 0 = Y
    · have ne : yset (Fin.tail w) ≠ ∅ := fun z =>
        n ((split_yset w S).mpr ⟨iff_of_true e head,z.trans empty.symm⟩)
      simp [prepend,ground,point_zero _ _ ne]
    simp [prepend,pol,e]
  · simp [reflect_prefix,ground,point_real]
  · simp [reflect_prefix,ground,point_real]

theorem missing_pair (S : Finset (Fin k)) (ne : S ≠ ∅) :
    Pair S.card (fun w => yset w ≠ S) := by
  induction k with
  | zero => exact (ne (by ext i;exact Fin.elim0 i)).elim
  | succ k ih =>
    have pos := card_pos.mpr (ne_empty_iff_nonempty.mp ne)
    have c := rest_size S
    by_cases h : 0 ∈ S
    · rw [ite_eq_left h] at c
      by_cases z : rest S = ∅
      · have one : S.card = 1 := by rw [c,z,card_empty,add_zero]
        rw [one]
        exact first_only S h z
      rw [c,add_comm 1]
      apply (ih (rest S) z).grow (card_pos.mpr (ne_empty_iff_nonempty.mp z))
      intro w n y e
      exact n ((split_yset w S).mpr ⟨iff_of_true y h,e⟩)
    rw [ite_eq_right h,zero_add] at c
    rw [c]
    apply (ih (rest S) (ne_empty_iff_nonempty.mpr (card_pos.mp (by omega)))).pin_zero
    intro w n y e
    exact n ((split_yset w S).mpr ⟨iff_of_false y h,e⟩)

theorem missing_empty (hk : 1 ≤ k) :
    Pair 0 (fun w : Word (Fin k) => yset w ≠ ∅ ∨ w = fun _ => one) := by
  let x : Spin (Fin k) := fun _ => false
  let y : Spin (Fin k) := fun _ => true
  have n : x ≠ y := fun e => Bool.false_ne_true (congrFun e ⟨0,hk⟩)
  refine ⟨pointTable x,pointTable y,?_,?_,?_,?_,?_,?_⟩
  · norm_num
    exact point_rank _
  · norm_num
    exact point_rank _
  · intro e
    have bad := congrFun (congrFun (tomography.mp e) x) x
    simp [pointKet,gram,vector,n] at bad
  · rintro w (ne|rfl)
    · rw [point_zero x w ne,point_zero y w ne]
    · rw [point_eye,point_eye]
  · simp [point_real]
  · simp [point_real]

assert_kernel_only first_only
assert_kernel_only missing_pair
assert_kernel_only missing_empty
end
end TetraStereo.Clar.Quantum.Ranks
