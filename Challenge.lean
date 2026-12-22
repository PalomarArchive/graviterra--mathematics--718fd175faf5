module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.MvPolynomial.Funext

public section

/-!
# Squared edge extensions in every connected simple graph

The endpoints give an orientation to each edge, with no loops or repeated
unordered pairs. The connectivity test says every real potential constant
along edges is constant. Vertex scales are inverse square roots of masses.

The same polynomial controls independence of the outer products of the
power columns and of the squared extension columns. The second assertion
works for any finite eigenfamily reconstructing the edges, in particular
an orthonormal basis of the internal modes. The first has no spectral
hypothesis. The positive witness excludes an identically zero test.
-/

open Matrix
namespace Graviterra.Refocusing

theorem graph_power_rank
    (V E : Type) [Fintype V] [Fintype E] [DecidableEq V]
    (l r : E → V) (c : V → ℝ)
    (pos : ∀ i, 0 < c i)
    (apart : ∀ e, l e ≠ r e)
    (simple : ∀ e f,
      ((l e = l f ∧ r e = r f) ∨ (l e = r f ∧ r e = l f)) → e = f)
    (connected : ∀ x : V → ℝ, (∀ e, x (l e) = x (r e)) → ∀ i j, x i = x j) :
    let v (e : E) : V → ℝ := Pi.single (l e) (c (l e)) - Pi.single (r e) (c (r e))
    let K (w : E → ℝ) : Matrix V V ℝ := Matrix.of fun i j => ∑ e, w e * v e i * v e j
    let z (w : E → ℝ) (p : Fin (Fintype.card V + 1)) (e : E) :=
      v e ⬝ᵥ (K w ^ p.val) *ᵥ v e
    ∃ P : MvPolynomial E ℝ,
      (∃ w : E → ℝ, (∀ e, 0 < w e) ∧ MvPolynomial.eval w P ≠ 0) ∧
      ∀ w : E → ℝ, MvPolynomial.eval w P ≠ 0 →
        (∀ a : E → ℝ, (∀ p q, ∑ e, a e * z w p e * z w q e = 0) → ∀ e, a e = 0) ∧
        ∀ (d : ℕ) (f : Fin d → V → ℝ) (μ : Fin d → ℝ),
          (∀ i, K w *ᵥ f i = μ i • f i) →
          (∀ e, v e = ∑ i, (v e ⬝ᵥ f i) • f i) →
          ∀ a : E → ℝ,
            (∀ i j, ∑ e, a e * (v e ⬝ᵥ f i)^2 * (v e ⬝ᵥ f j)^2 = 0) →
            ∀ e, a e = 0 := by
  sorry

end Graviterra.Refocusing
