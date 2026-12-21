module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenSectors

@[expose] public section

/-! # Garbling branch outcomes to an independent sequence of binary trials -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] {n : ℕ} (l : Layout I J n)
  {F : Sites I → Bool → Bra} {C : Sites I → Tri} {r : Bool}

abbrev Projection (n : ℕ) := Fin n → (Site → Bool) → Bool → ℝ

def Layout.project (A : Projection n) (z : Bits I) (c : Fin n → Bool) :=
  ∏ k, A k ((l.groups z).1 k) (c k)

def Layout.front (F : Sites I → Bool → Bra) (k : Fin n) := (l.groups (gauge F)).1 k

def Layout.residual (F : Sites I → Bool → Bra) (j : J) (z : Bool → Bool) :=
  Complex.normSq (residue ((l.groups (gauge F)).2 j) z)

omit [Fintype I] [Fintype J] in
theorem Layout.project_dist {A : Projection n} (p : ∀ k z, Distribution (A k z))
    (z : Bits I) : Distribution (l.project A z) := by
  refine ⟨fun c => prod_nonneg fun k _ => (p k _).1 _,?_⟩
  simpa only [fun k z => (p k z).2,prod_const_one] using!
    (Fintype.prod_sum (fun k => A k ((l.groups z).1 k))).symm

omit [Fintype I] [Fintype J] in
theorem Layout.residual_sum (f : ∀ i, Frame (F i)) (j : J) :
    ∑ z, l.residual F j z = 1 := by
  simpa only [Layout.residual,Complex.normSq_eq_norm_sq,sq] using
    residue_total (l.tail_frame (gauge_frame f) j)

theorem Layout.factor_law (b : Bool) (z : Bits I) :
    table F (l.branch b) z =
      (∏ k, law (l.front F k) b ((l.groups z).1 k)) *
      (∏ j, l.residual F j ((l.groups z).2 j)) := by
  have h := l.factor (gauge F) z b
  rw [gauge_gauge] at h
  simp only [table,h,Complex.normSq_mul,map_prod,Layout.front,law,Layout.residual]

theorem Layout.trials (f : ∀ i, Frame (F i)) {A : Projection n} {b : Bool}
    (h : ∀ k c, flipLaw r b c = ∑ z, law (l.front F k) b z * A k z c) (c : Fin n → Bool) :
    Hidden.trials r b c = ∑ z, table F (l.branch b) z * l.project A z c := by
  let M (k) (z) := law (l.front F k) b z * A k z (c k)
  have d (k) : (∑ z, M k z) = flipLaw r b (c k) := (h k (c k)).symm
  have u := l.total M (l.residual F)
  simp only [d,l.residual_sum f,prod_const_one,mul_one] at u
  apply Eq.trans u.symm
  refine sum_congr rfl fun z _ => ?_
  rw [l.factor_law,Layout.project]
  simp only [M,prod_mul_distrib]
  ring

theorem Layout.compress (f : ∀ i, Frame (F i))
    (s : ∀ k, Separated r (law (l.front F k) false) (law (l.front F k) true)) :
    Garble (table F (l.branch false)) (table F (l.branch true))
      (fun c : Fin n → Bool => Hidden.trials r false c) (fun c => Hidden.trials r true c) := by
  have p (k b) := law_dist (l.head_frame (gauge_frame f) k) b
  choose A q a b using fun k => (s k).channel (p k false) (p k true)
  exact ⟨l.project A,l.project_dist q,l.trials f a,l.trials f b⟩

assert_kernel_only Layout.compress

end
end TetraStereo.Clar.Hidden
