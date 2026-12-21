module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityMiss

@[expose] public section

/-! # Factoring real Bell amplitudes into a difference of squares -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {F : Site → Bool → Bra} {C : Site → Tri}

def RealRows (F : Site → Bool → Bra) : Prop := ∀ i z b, conj (F i z b) = F i z b

theorem real_term (r : RealRows F) (s : Bool) (z : Site → Bool) :
    conj (term F s z) = term F s z := by
  simp only [term_links,link,map_prod,map_sum,map_mul,r _ _ _]

theorem scale_both :
    Real.sqrt 240 * ‖scale false‖ * ‖scale true‖ = 1 := by
  have e : (Real.sqrt 240 * ‖scale false‖ * ‖scale true‖)^2 = 1 := by
    rw [mul_pow,mul_pow,←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq,
      Real.sq_sqrt (by norm_num),scale_norm,scale_norm]
    norm_num [den]
  exact le_antisymm (le_of_sq_le_sq (by rw [e,one_pow]) (by norm_num))
    (le_of_sq_le_sq (by rw [e,one_pow]) (by positivity))

theorem real_difference (r : RealRows F) (z : Site → Bool) :
    Real.sqrt 240 * (‖block F false z‖ * ‖block F true z‖) =
      |Complex.normSq (term F false z) - Complex.normSq (term F true z)| := by
  let P := term F false z
  let Q := term F true z
  have e : (P + Q) * (P - Q) = ((Complex.normSq P - Complex.normSq Q : ℝ) : ℂ) := by
    unfold P Q
    rw [Complex.ofReal_sub,Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_conj_mul_self,
      real_term r,real_term r]
    ring
  calc
    _ = (Real.sqrt 240 * ‖scale false‖ * ‖scale true‖) * (‖P+Q‖ * ‖P-Q‖) := by
      simp [P,Q,block]
      ring
    _ = _ := by rw [scale_both,one_mul,←norm_mul,e,Complex.norm_real,Real.norm_eq_abs]

assert_kernel_only real_difference

end
end TetraStereo.Clar.Affinity
