module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenCensus
public import TetraStereo.Combinatorics.UniversalMolClarAffinityImaginary

@[expose] public section

/-! # Restoring the common physical normalizations in the sign test -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} {n : ℕ} {E : I → I → Prop} {l : Layout I J n}

def XYZRows (C : Sites I → Tri) := gauge fun i => XYZ.gate (C i)

theorem xyz_bond (C : Sites I → Tri) (i j : I) (x y : Bool) :
    link (XYZRows C (.inr i) x) (XYZRows C (.inl j) y) =
      (XYZ.uniform (C (.inr i)) * XYZ.uniform (C (.inl j))) *
        Four.embed (XYZ.bond (C (.inr i)) (C (.inl j)) x y) := by
  simp [XYZRows,gauge,XYZ.gate,XYZ.raw,link,XYZ.bond,Four.sub,Four.mul]
  ring

theorem xyz_bright (C : Sites I → Tri) (i j : I) (x y : Bool) :
    link (XYZRows C (.inr i) x) (XYZRows C (.inl j) y) ≠ 0 ↔
      (C (.inr i) = C (.inl j) → x ≠ y) := by
  rw [xyz_bond]
  constructor
  · intro h d e
    rw [(XYZ.zeros _ _ _ _).mpr ⟨d,e⟩,show Four.embed 0 = 0 by apply Complex.ext <;> simp [Four.embed],mul_zero] at h
    contradiction
  intro h
  apply mul_ne_zero (mul_ne_zero (Four.scale_ne _ _) (Four.scale_ne _ _))
  exact Four.nz fun e => h ((XYZ.zeros _ _ _ _).mp e).1 ((XYZ.zeros _ _ _ _).mp e).2

def normalization (C : Site → Tri) :=
  (∏ i : Tri, XYZ.uniform (C (.inr i))) * (∏ i : Tri, XYZ.uniform (C (.inl i)))

def Canonical (G : Site → Bool → Bra) (C : Site → Tri) : Prop :=
  ∀ i j x y, link (G (.inr i) x) (G (.inl j) y) =
    (XYZ.uniform (C (.inr i)) * XYZ.uniform (C (.inl j))) *
      Four.embed (XYZ.bond (C (.inr i)) (C (.inl j)) x y)

theorem raw_xyz {G : Site → Bool → Bra} {C : Site → Tri} (g : Canonical G C)
    (s : Bool) (z : Site → Bool) :
    term G s z = normalization C * Four.embed (scalar C s z) := by
  rw [term_links]
  simp only [g _ _ _ _,prod_mul_distrib,normalization,
    Equiv.prod_comp (step s) (fun j => XYZ.uniform (C (.inl j)))]
  congr 1
  rw [Fin.prod_univ_three,scalar,triple,Four.mul,Four.mul]

theorem coherent {G : Site → Bool → Bra} {C : Site → Tri}
    (g : Canonical G C) (d : Distinct C) (e : hits C false = hits C true)
    (p : 0 < hits C false) : Coherent G := by
  intro z
  let t := Four.gm (Four.gs (scalar C false z)) (scalar C true z)
  have m : 0 ≤ t.1 := (census d e p).2 z
  have x : (conj (term G false z) * term G true z) =
      (Complex.normSq (normalization C) : ℂ) * Four.embed t := by
    rw [raw_xyz g,raw_xyz g,map_mul,mul_mul_mul_comm,Complex.normSq_eq_conj_mul_self]
    simp only [t,Four.mul,Four.adj]
  rw [x,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg (Complex.normSq_nonneg _) (show (0:ℝ) ≤ (t.1:ℝ) by exact_mod_cast m)

theorem Layout.bright (l : Layout I J n) (C : Sites I → Tri) (k) :
    Bright ((l.groups (XYZRows C)).1 k) ((l.groups C).1 k) :=
  fun i j => xyz_bright C (l.R (.inl (k,i))) (l.L (.inl (k,j)))

theorem Layout.canonical (l : Layout I J n) (C : Sites I → Tri) (k) :
    Canonical ((l.groups (XYZRows C)).1 k) ((l.groups C).1 k) :=
  fun i j => xyz_bond C (l.R (.inl (k,i))) (l.L (.inl (k,j)))

assert_kernel_only coherent

end
end TetraStereo.Clar.Hidden
