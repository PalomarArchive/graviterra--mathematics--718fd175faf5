module

public import TetraStereo.Replication.DelayEquality

public section
noncomputable section
namespace Replication.GraphMargin
open Finset
universe u v

/-- Theorem 2. The order is given on all rows, with only its restriction to
the active set entering the recurrence. Prices count paths starting at a row. -/
theorem demand_order {I : Type u} {W : Type v} [Fintype I] [Fintype W]
    (G : Graph I) (g : I → W → ℝ) (X : Finset W) (S : Finset I) (D : I → ℕ)
    (hg : Legal G g) (pos : ∀ i ∈ S, 0 < D i)
    (room : ∀ i ∈ S, ∀ T ⊆ X, T.card < D i → ∑ w ∈ T, g i w < ∑ w ∈ X, g i w) :
    ∃ (f p : I → ℕ), Function.Injective f ∧
      (∀ i ∈ S, p i = 1 + ∑ k ∈ S, if f i < f k then G.q i k * p k else 0) ∧
      ∑ i ∈ S, D i * p i ≤ X.card := by
  obtain ⟨p,hp,hcost⟩ := Minimal.room_price G g X S D hg pos room
  let e := Fintype.equivFin I
  let t := fun i => p i * Fintype.card I + (e i).val
  let n := univ.sup t
  let f := fun i => n - t i
  have bound (i : I) : t i ≤ n := le_sup (f := t) (mem_univ i)
  have dec (i j : I) (lt : p i < p j) : f j < f i := by
    have a := Nat.mul_le_mul_right (Fintype.card I) lt
    rw [Nat.succ_mul] at a
    have b := (e i).isLt
    have c := bound j
    unfold f t at *
    omega
  refine ⟨f,p,?_,?_,hcost⟩
  · intro i j eq
    rcases lt_trichotomy (p i) (p j) with lt|same|gt
    · exact ((dec i j lt).ne eq.symm).elim
    · have hi := bound i
      have hj := bound j
      unfold f at eq
      have h : t i = t j := by omega
      unfold t at h
      rw [same] at h
      exact e.injective (Fin.ext (Nat.add_left_cancel h))
    exact ((dec j i gt).ne eq).elim
  · intro i hi
    rw [hp i hi]
    congr 1
    apply sum_congr rfl
    intro k hk
    by_cases q : 0 < G.q i k
    · by_cases le : p k ≤ p i
      · rw [ite_eq_left le, ite_eq_left (dec k i (hp.lower hi hk q le))]
      · rw [ite_eq_right le, ite_eq_right (dec i k (lt_of_not_ge le)).not_gt]
    simp [Nat.eq_zero_of_not_pos q]

#print axioms demand_order
end Replication.GraphMargin
end
