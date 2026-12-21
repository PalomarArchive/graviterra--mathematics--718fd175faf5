module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityUniform
public import TetraStereo.Combinatorics.UniversalMolClarHiddenTheorem

@[expose] public section

/-! # Uniform exponential rates for arbitrary laboratory spin bases and local POVMs -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I J Z : Type*} [Fintype I] [Fintype J] [Fintype Z] {n : ℕ} (l : Layout I J n)
  {F : Sites I → Z → Bra}

theorem Layout.frame_loss (f : ∀ k, Frame (F k)) (b : Bool)
    (bal : b = true → ∀ i, Balanced (F i)) :
    variation (table (gauge F) (l.cat false)) (table (gauge F) (l.cat true)) ≤ improved b ^ n := by
  apply (sum_le_sum fun z _ => l.bound z).trans
  rw [l.overlap_product f]
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod₀ (s := (univ : Finset (Fin n)))
      (fun k _ => overlap_ge ((l.groups F).1 k)) fun k _ =>
        improved_gap (l.head_frame f k) b fun t i => bal t (l.sites (.inl (k,i)))

theorem Layout.basis_loss {W : Bits I → Product.Row (Sites I)} (h : Product.Basis W) :
    variation (seen W (l.cat false)) (seen W (l.cat true)) ≤ (114/115:ℝ)^n := by
  have u := rows_unit h.lab
  have m := l.frame_loss (fun i => (u i).1) true (fun _ i => (u i).2)
  simpa only [seen_eq h,gauge_rows,gauge_gauge,improved,ite_true] using m

theorem Layout.povm_loss {M : Sites I → Z → Quantum.Obs Bool} (h : ∀ i, POVM (M i)) :
    variation (record M (l.cat false)) (record M (l.cat true)) ≤ (139/140:ℝ)^n := by
  obtain ⟨A,f,e⟩ := refined h
  apply (coarse_le finer (e _) (e _)).trans
  simpa only [gauge_gauge,improved,Bool.false_eq_true,ite_false] using
    l.frame_loss (gauge_frame f) false (by simp)

theorem Layout.protocol (pos : 0 < n) {k x y b}
    (t : Test b (l.cat false) (l.cat true) k x y) :
    Budget (improved b ^ n) k x y := by
  have d := pow_nonneg (improved_pos b).le n
  have e := pow_le_one₀ (improved_pos b).le (improved_lt b).le (n := n)
  induction t with
  | stop k p lo hi =>
    have ok : Proper k ⟨p,0⟩ := ⟨lo,hi,le_rfl,Nat.cast_nonneg _⟩
    refine ⟨ok,ok,?_,?_,?_⟩
    · simpa using pow_le_one₀ (sub_nonneg.mpr e) (sub_le_self 1 d) (n := k)
    · simp
    simp
  | random P p _ ih => exact random_step p d e ih
  | basis W h _ ih =>
    apply observe_step (seen_dist h (l.energy pos false)) (seen_dist h (l.energy pos true)) d e _ ih
    apply (l.basis_loss h).trans
    exact pow_le_pow_left₀ (by norm_num) (by cases b <;> norm_num [improved]) n
  | localEffects ok M h _ ih =>
    apply observe_step (record_dist h (l.energy pos false)) (record_dist h (l.energy pos true)) d e _ ih
    rw [ok]
    exact l.povm_loss h

assert_kernel_only Layout.basis_loss
assert_kernel_only Layout.povm_loss
assert_kernel_only Layout.protocol

end
end TetraStereo.Clar.Hidden
