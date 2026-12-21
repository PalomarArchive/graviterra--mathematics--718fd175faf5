module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchResponse

@[expose] public section

/-! # Cyclic contractions of rank-one effects -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

def rank (a b : Bra) : Mat := Matrix.of fun i j => a i * conj (b j)
def ket (a : Bra) := rank a a
def ip (a b : Bra) := ∑ i, conj (a i)*b i

theorem rank_mul (a b c d : Bra) :
    rank a b * rank c d = ip b c • rank a d := by
  ext i j
  simp only [rank,Matrix.mul_apply,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
    ip,Fintype.sum_bool]
  ring

theorem rank_trace (a b : Bra) : (rank a b).trace = ip b a := by
  simp [rank,ip,Matrix.trace,mul_comm]

theorem two_trace (a b : Bra) :
    half (ket a * ket b) = (ip a b * ip b a).re / 2 := by
  simp only [half,ket,rank_mul,Matrix.trace_smul,rank_trace,smul_eq_mul]

theorem six_trace (a b c d e f : Bra) :
    2 * half (ket a * (ket b * (ket c * (ket d * (ket e * ket f))))) =
      (ip a b * ip b c * ip c d * ip d e * ip e f * ip f a).re := by
  simp only [half,ket,rank_mul,mul_smul_comm,Matrix.trace_smul,rank_trace,smul_eq_mul]
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact congrArg Complex.re (by ring)

def mirror (a : Bra) (i : Bool) := conj (a i)

theorem ip_forward (a b : Bra) : ip (mirror a) b = link b a := by
  simp [ip,mirror,link,mul_comm]

theorem ip_backward (a b : Bra) : ip a (mirror b) = conj (link a b) := by
  simp [ip,mirror,link]

theorem half_forward (a b : Bra) :
    half (ket (mirror a) * ket b) = Complex.normSq (link b a) / 2 := by
  rw [two_trace,ip_forward,ip_backward,mul_comm,←Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re]

theorem half_backward (a b : Bra) :
    half (ket a * ket (mirror b)) = Complex.normSq (link a b) / 2 := by
  rw [half_mul_comm,half_forward]

theorem evaluate (a b c d e f : Bra) :
    value (ket (mirror a)) (ket b) (ket (mirror c)) (ket d) (ket (mirror e)) (ket f) =
      ((link b a * link d c * link f e) * conj (link b c * link d e * link f a)).re -
      (Complex.normSq (link b a * link d c * link f e) +
        Complex.normSq (link b c * link d e * link f a))/8 := by
  simp only [value,six_trace,ip_forward,ip_backward,half_forward,half_backward,
    map_mul]
  rw [show link b a * conj (link b c) * link d c * conj (link d e) * link f e * conj (link f a) =
      (link b a * link d c * link f e) * (conj (link b c) * conj (link d e) * conj (link f a))
      from by ring]
  ring

assert_kernel_only evaluate

end
end TetraStereo.Clar.Affinity.Batch
