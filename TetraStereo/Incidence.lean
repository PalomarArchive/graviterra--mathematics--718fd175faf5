module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! # Weighted graph incidence, stiffness and polynomial rank tests -/
set_option autoImplicit false
noncomputable section
namespace Graviterra.Spring
open Matrix Set Filter
open scoped Topology

variable {Ω ι : Type}

/-- The coordinate scale c at a vertex is the reciprocal square root of its mass. -/
structure Network (Ω ι : Type) where
  l : ι → Ω
  r : ι → Ω
  apart : ∀ i, l i ≠ r i
  simple : ∀ i j, ((l i = l j ∧ r i = r j) ∨ (l i = r j ∧ r i = l j)) → i = j
  c : Ω → ℝ
  pos : ∀ v, 0 < c v

namespace Network

variable [DecidableEq Ω] (B : Network Ω ι)

def s (v : Ω) (i : ι) := if v = B.l i then (1:ℝ) else if v = B.r i then -1 else 0

theorem left (i : ι) : B.s (B.l i) i = 1 := by simp [s]
theorem right (i : ι) : B.s (B.r i) i = -1 := by simp [s,(B.apart i).symm]

theorem ends {v : Ω} {i : ι} : B.s v i ≠ 0 ↔ v = B.l i ∨ v = B.r i := by
  unfold s
  split_ifs <;> simp_all

theorem only (i j : ι) (hj : j ≠ i) : B.s (B.l i) j = 0 ∨ B.s (B.r i) j = 0 := by
  by_contra! h
  apply hj
  symm
  rcases B.ends.mp h.1 with a|a <;> rcases B.ends.mp h.2 with b|b
  · exact (B.apart i (a.trans b.symm)).elim
  · exact B.simple i j (.inl ⟨a,b⟩)
  · exact B.simple i j (.inr ⟨a,b⟩)
  · exact (B.apart i (a.trans b.symm)).elim

end Network

variable {σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]
  {R S : Type} [CommRing R] [CommRing S] {w : ι → ℝ}

/-- The vectors may be the mass-weighted incidence vectors of any graph. -/
def stiffness (u : ι → σ → R) (w : ι → R) : Matrix σ σ R :=
  Matrix.of fun x y => ∑ e, w e * u e x * u e y

omit [Fintype σ] [DecidableEq σ] in
theorem map_stiffness (g : R →+* S) (u : ι → σ → R) (w : ι → R) :
    (stiffness u w).map g =
      stiffness (fun e i => g (u e i)) (fun e => g (w e)) := by
  ext i j
  simp [stiffness]

omit [DecidableEq σ] in
theorem stiffness_apply (u : ι → σ → ℝ) (w : ι → ℝ) (x : σ → ℝ) :
    stiffness u w *ᵥ x = ∑ i, (w i * (u i ⬝ᵥ x)) • u i := by
  funext j
  simp only [mulVec,stiffness,of_apply,dotProduct,Finset.sum_mul,Finset.mul_sum,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  ring

omit [Fintype σ] [DecidableEq σ] in
theorem stiffness_selfadjoint (u : ι → σ → ℝ) (w : ι → ℝ) :
    (stiffness u w).IsHermitian := by
  unfold IsHermitian
  ext i j
  simp only [stiffness,conjTranspose_apply,of_apply,star_trivial]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

omit [Fintype ι] in
theorem dense_poly {p : MvPolynomial ι ℝ} (hy : MvPolynomial.eval w p ≠ 0) :
    Dense {y | MvPolynomial.eval y p ≠ 0} := by
  intro x
  let a : ℝ → ι → ℝ := fun s e => x e + s*(w e-x e)
  let f : ι → Polynomial ℝ := fun e =>
    Polynomial.C (x e) + Polynomial.X * Polynomial.C (w e-x e)
  let g := MvPolynomial.eval₂Hom Polynomial.C f
  have h (t : ℝ) : (g p).eval t = MvPolynomial.eval (a t) p := by
    have e : (Polynomial.evalRingHom t).comp g = MvPolynomial.eval (a t) := by
      ext i <;> simp [g,a,f]
    exact DFunLike.congr_fun e p
  have hn : g p ≠ 0 := by
    intro hz
    have e := h 1
    simp [hz,a] at e
    exact hy e.symm
  have hr : ∀ᶠ s in (𝓝[≠] (0:ℝ)), a s ∈ {y | MvPolynomial.eval y p ≠ 0} := by
    refine Eventually.filter_mono (nhdsNE_le_cofinite _) ?_
    rw [eventually_cofinite]
    simp only [mem_ofPred_eq,ne_eq,not_not,← h]
    exact Polynomial.finite_setOfPred_isRoot hn
  apply mem_closure_of_tendsto _ hr
  have ht : Continuous a := by unfold a; fun_prop
  have e : a 0 = x := by funext i; simp [a]
  exact e ▸ (ht.tendsto 0).mono_left nhdsWithin_le_nhds

omit [Fintype ι] in
theorem generic_poly {p : MvPolynomial ι ℝ} (h : p ≠ 0) :
    Dense {w | MvPolynomial.eval w p ≠ 0} := by
  have he : ∃ w, MvPolynomial.eval w p ≠ 0 := by
    by_contra! hs
    exact h (MvPolynomial.funext fun w => (hs w).trans (map_zero _).symm)
  obtain ⟨w,hw⟩ := he
  exact dense_poly hw

end Graviterra.Spring
end
