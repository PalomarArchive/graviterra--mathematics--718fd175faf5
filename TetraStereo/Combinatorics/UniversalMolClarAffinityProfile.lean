module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityPalette

@[expose] public section

/-! # The number of matching edges carrying the same Pauli axis -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {F : Site → Bool → Bra} {C : Site → Tri}

def agree (a b : Tri) : ℕ := if a = b then 1 else 0

def hits (C : Site → Tri) (s : Bool) : ℕ :=
  ∑ i, agree (C (.inr i)) (C (.inl (step s i)))

def level (C : Site → Tri) (s : Bool) : ℝ := 2 ^ hits C s / 8

theorem hits_le (C : Site → Tri) (s : Bool) : hits C s ≤ 3 := by
  have le (a b : Tri) : agree a b ≤ 1 := by unfold agree;split <;> decide
  apply le_trans (sum_le_sum (s := (univ : Finset Tri)) fun i _ =>
    le (C (.inr i)) (C (.inl (step s i))))
  simp [Tri]

def fixedColor (C : Site → Tri) : Prop := ∀ i, C (.inr i) = C (.inr 0)

theorem hits_fixed (h : fixedColor C) (s t : Bool) : hits C s = hits C t := by
  have e (a : Bool) : hits C a = ∑ j : Tri, agree (C (.inr 0)) (C (.inl j)) := by
    conv_rhs => rw [←Equiv.sum_comp (step a)]
    exact sum_congr rfl fun i _ => by rw [h i]
  exact (e s).trans (e t).symm

theorem level_nonzero (h : Palette F C) (s : Bool) (z : Site → Bool)
    (n : term F s z ≠ 0) : Complex.normSq (term F s z) = level C s := by
  let W (i : Tri) := link (F (.inr i) (z (.inr i)))
    (F (.inl (step s i)) (z (.inl (step s i))))
  have t : term F s z = ∏ i, W i := term_links F s z
  have one (i : Tri) : Complex.normSq (W i) =
      (2:ℝ) ^ agree (C (.inr i)) (C (.inl (step s i))) / 2 := by
    have a := h.pin (.inr i) (z (.inr i))
    have b := h.pin (.inl (step s i)) (z (.inl (step s i)))
    by_cases e : C (.inr i) = C (.inl (step s i))
    · rw [e] at a
      have m : Complex.normSq (W i) ≠ 0 := by
        intro d
        apply n
        rw [t]
        exact prod_eq_zero (mem_univ i) (Complex.normSq_eq_zero.mp d)
      rw [(link_same a b).resolve_left m]
      norm_num [agree,e]
    simpa [W,agree,e] using link_other a b e
  rw [t,map_prod,level,hits]
  simp only [one,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum]
  norm_num [Tri]

assert_kernel_only level_nonzero

end
end TetraStereo.Clar.Affinity
