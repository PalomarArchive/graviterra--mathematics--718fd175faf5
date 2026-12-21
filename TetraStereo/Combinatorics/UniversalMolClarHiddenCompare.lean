module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenField

@[expose] public section

/-! # Pointwise branch comparison for the actual fixed readout settings -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] {n : ℕ} (l : Layout I J n)
  {F : Sites I → Bool → Bra} {C : Sites I → Tri}

variable {E : I → I → Prop}

omit [Fintype I] [Fintype J] in
theorem Layout.xyz_dom (v : l.Valid E) (p : Potential E C) (k : Fin n) :
    Dominates ((l.groups (gauge fun x => XYZ.gate (C x))).1 k) :=
  dominates (l.head_palette (palette_xyz C) k) (Layout.balance v p k)
    ((l.indexed C k).cross (Layout.balance v p k))

omit [Fintype I] [Fintype J] in
theorem Layout.xz_dom (v : l.Valid E) {a : Bits I}
    (p : Potential E fun i => colorOf (a i)) (k : Fin n) :
    Dominates ((l.groups (gauge fun x => Physical.bra (a x))).1 k) := by
  have r : RealRows ((l.groups (gauge fun x => Physical.bra (a x))).1 k) :=
    fun i => physical_real a (l.sites (.inl (k,i)))
  refine dominates (l.head_palette (palette_physical a) k) (Layout.balance v p k)
    (fun z => Or.inr ?_)
  apply Complex.conj_eq_iff_im.mp
  rw [map_mul,real_term r true z,real_term r,real_term r]

theorem Layout.dom (h : ∀ k, Dominates ((l.groups (gauge F)).1 k)) (z : Bits I)
    (u : observed F (l.branch true) z ≠ 0) :
    ‖observed F (l.branch false) z‖ ≤ binaryBase true ^ n * ‖observed F (l.branch true) z‖ := by
  have d (b) := l.factor (gauge F) z b
  simp only [gauge_gauge] at d
  rw [d] at u
  have m := prod_ne_zero_iff.mp (left_ne_zero_of_mul u)
  have e := prod_le_prod₀ (s := univ)
    (fun k _ => norm_nonneg (block ((l.groups (gauge F)).1 k) false ((l.groups z).1 k)))
    (fun k x => h k _ (m k x))
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at e
  simp only [d,norm_mul,norm_prod]
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right e (prod_nonneg fun _ _ => norm_nonneg _)

theorem Layout.branch_dist (f : ∀ i, Frame (F i)) (b : Bool) :
    ∑ z, ‖observed F (l.branch b) z‖^2 = 1 := by
  apply Complex.ofReal_injective
  simp only [←Complex.normSq_eq_norm_sq,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,
    parseval f,l.branch_norm,Complex.ofReal_one]

assert_kernel_only Layout.dom
assert_kernel_only Layout.xyz_dom
assert_kernel_only Layout.xz_dom

end
end TetraStereo.Clar.Hidden
