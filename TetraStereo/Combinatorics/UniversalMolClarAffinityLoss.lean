module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityMarginal

@[expose] public section

/-! # Classical affinity can only increase upon marginalizing -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra}

def overlap (F : Site → Z → Bra) : ℝ :=
  ∑ z, ‖block F false z‖ * ‖block F true z‖

def loss (p q : ℝ) : ℝ := (p+q)/2 - Real.sqrt p * Real.sqrt q

theorem loss_ge {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 ≤ loss p q := by
  unfold loss
  nlinarith [Real.sq_sqrt hp,Real.sq_sqrt hq,sq_nonneg (Real.sqrt p - Real.sqrt q)]

theorem contrast {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p-q)^2 ≤ 4 * (p+q) * loss p q := by
  have e : (Real.sqrt p * Real.sqrt q)^2 = p*q := by
    rw [mul_pow,Real.sq_sqrt hp,Real.sq_sqrt hq]
  unfold loss
  nlinarith only [e,sq_nonneg (p+q-2*(Real.sqrt p * Real.sqrt q))]

theorem coarse {K : Type*} (S : Finset K) (P Q : K → ℝ) (p : ∀ z, 0 ≤ P z)
    (q : ∀ z, 0 ≤ Q z) :
    loss (∑ z ∈ S, P z) (∑ z ∈ S, Q z) ≤ ∑ z ∈ S, loss (P z) (Q z) := by
  have a : 0 ≤ ∑ z ∈ S, P z := sum_nonneg (fun z _ => p z)
  have b : 0 ≤ ∑ z ∈ S, Q z := sum_nonneg (fun z _ => q z)
  have h := sum_mul_sq_le_sq_mul_sq S (fun z => Real.sqrt (P z)) (fun z => Real.sqrt (Q z))
  simp only [fun z => Real.sq_sqrt (p z),fun z => Real.sq_sqrt (q z)] at h
  have v : (∑ z ∈ S, Real.sqrt (P z) * Real.sqrt (Q z)) ≤
      Real.sqrt (∑ z ∈ S, P z) * Real.sqrt (∑ z ∈ S, Q z) := by
    apply le_of_sq_le_sq
    · rw [mul_pow,Real.sq_sqrt a,Real.sq_sqrt b]
      exact h
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  simp only [loss,sum_sub_distrib,←sum_div,sum_add_distrib]
  exact sub_le_sub_left v _

theorem all_loss (f : ∀ k, Frame (F k)) :
    (∑ z, loss (law F false z) (law F true z)) = 1 - overlap F := by
  simp only [loss,sum_sub_distrib,←sum_div,sum_add_distrib,law_total f]
  simp only [law,Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _),overlap]
  norm_num

theorem marginal_loss (f : ∀ k, Frame (F k)) (i j : Site) :
    (∑ u, ∑ v, loss (pairMass F false i j u v) (pairMass F true i j u v)) ≤ 1 - overlap F := by
  rw [←all_loss f]
  let L := fun z => loss (law F false z) (law F true z)
  have e : (∑ u, ∑ v, ∑ z ∈ event i j u v, L z) = ∑ z, L z := by
    simp only [event,sum_filter]
    have flip (u : Z) : (∑ v, ∑ z, if z i = u ∧ z j = v then L z else 0) =
        ∑ z, ∑ v, if z i = u ∧ z j = v then L z else 0 := sum_comm
    simp_rw [flip]
    rw [sum_comm]
    simp [ite_and]
  apply le_trans _ e.le
  exact sum_le_sum fun u _ => sum_le_sum fun v _ => coarse (event i j u v)
    (law F false) (law F true) (fun _ => Complex.normSq_nonneg _) (fun _ => Complex.normSq_nonneg _)

assert_kernel_only marginal_loss

end
end TetraStereo.Clar.Affinity
