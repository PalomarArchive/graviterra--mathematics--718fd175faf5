module

public import TetraStereo.Engine.RingRotorSplitAnalyticCountPoly
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-!
# Reality of all poles

The imaginary-part certificate is written without division. In particular
its strict positivity rules out nonreal poles before cancellation.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Inverse.Count
open Bridge Polynomial

def valC (f : ℝ[X]) (z : ℂ) := (f.map Complex.ofRealHom).eval z

def flux (F : Fraction) (z : ℂ) :=
  z.im * ((valC F.P z).re * (valC F.Q z).im - (valC F.P z).im * (valC F.Q z).re)

theorem flux_update (p : Pair) (F : Fraction) (z : ℂ) :
    flux (extend p F) z =
      ((p.u - p.v*z.re)^2 + (p.v*z.im)^2) * flux F z + z.im^2 *
      (((p.u+p.v)*(valC F.Q z).re + p.u*(valC F.P z).re)^2 +
       ((p.u+p.v)*(valC F.Q z).im + p.u*(valC F.P z).im)^2) := by
  simp only [flux,extend,valC,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_X,eval_add,eval_mul,eval_X,eval_C,Complex.ofRealHom_eq_coe,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im]
  ring

theorem flux_pos {l : List Pair} (hl : l ≠ []) {z : ℂ} (hz : z.im ≠ 0) :
    0 < flux (frac l) z := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    rw [frac,flux_update]
    have hu := p.hu
    have hv := p.hv
    by_cases h : l = []
    · subst l
      simp [frac,flux,valC]
      positivity
    have hh := ih h
    positivity

theorem splits {l : List Pair} (hl : l ≠ []) : (frac l).Q.Splits := by
  apply Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _)
  intro z hz
  have he : valC (frac l).Q z = 0 := (mem_roots'.mp hz).2
  have h : z.im = 0 := by
    by_contra hn
    have hpos := flux_pos hl hn
    simp [flux,he] at hpos
  exact ⟨z.re, Complex.ext rfl (by simp [h])⟩

def nodes (l : List Pair) := (frac l).Q.roots.toFinset

theorem nodes_card {l : List Pair} (hl : l ≠ []) : (nodes l).card = l.length := by
  rw [nodes,Multiset.toFinset_card_of_nodup (distinct_roots hl),
    ← (splits hl).natDegree_eq_card_roots]
  exact natDegree_eq_of_degree_eq_some (degrees l).2.1

theorem nodes_poly {l : List Pair} (hl : l ≠ []) :
    Lagrange.nodal (nodes l) id = (frac l).Q := by
  refine Eq.trans ?_ ((splits hl).eq_prod_roots_of_monic (degrees l).2.2).symm
  simp [Lagrange.nodal,nodes,Finset.prod,(distinct_roots hl).dedup]

theorem node_eq {l : List Pair} {t : ℝ} (ht : t ∈ nodes l) :
    (frac l).Q.eval t = 0 :=
  (mem_roots'.mp (Multiset.mem_toFinset.mp ht)).2

assert_kernel_only flux_update
assert_kernel_only flux_pos
assert_kernel_only splits
assert_kernel_only nodes_card
assert_kernel_only nodes_poly
assert_kernel_only node_eq
end TetraStereo.Engine.RingSaddle.Inverse.Count
end
