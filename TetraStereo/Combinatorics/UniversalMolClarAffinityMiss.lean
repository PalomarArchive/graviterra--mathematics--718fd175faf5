module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityColors

@[expose] public section

/-! # A binary event for the three adjacent monochromatic pairs -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {F : Site → Bool → Bra} {C : Site → Tri}

theorem scale_norm (b : Bool) : Complex.normSq (scale b) = (den b)⁻¹ := by
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self,scale_real,scale_sq]

theorem term_total (f : ∀ i, Frame (F i)) (s : Bool) :
    ∑ z, Complex.normSq (term F s z) = 8 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,total_self f]
  norm_num

def misses (F : Site → Bool → Bra) (s : Bool) :=
  univ.filter (fun z => term F s z = 0)

theorem missed (p : Palette F C) (s : Bool) (a : hits C s = 3)
    (b : hits C (!s) = 0) (r : Bool) :
    ∑ z ∈ misses F s, law F r z = 7 / den r := by
  have e (z : Site → Bool) : (if term F s z = 0 then law F r z else 0) =
      (1 - Complex.normSq (term F s z)) * (1/8 * (den r)⁻¹) := by
    by_cases n : term F s z = 0
    · have g := flat p b z
      rw [ite_eq_left n,n,map_zero,sub_zero,one_mul,law,block,Complex.normSq_mul,scale_norm]
      cases s <;> cases r <;> simp [n] at g ⊢ <;> rw [g] <;> ring
    rw [ite_eq_right n,level_nonzero p _ _ n,level,a]
    norm_num
  rw [misses,sum_filter]
  simp only [e,←sum_mul,sum_sub_distrib,term_total p.frame,sum_const,card_univ,nsmul_eq_mul]
  rw [show Fintype.card (Site → Bool) = 64 by rw [Fintype.card_fun,site_card];norm_num]
  ring

theorem hit (p : Palette F C) (s : Bool) (a : hits C s = 3)
    (b : hits C (!s) = 0) (r : Bool) :
    ∑ z ∈ (misses F s)ᶜ, law F r z = 1 - 7 / den r := by
  have e := sum_add_sum_compl (misses F s) (law F r)
  rw [missed p s a b,law_total p.frame] at e
  linarith

assert_kernel_only missed

end
end TetraStereo.Clar.Affinity
