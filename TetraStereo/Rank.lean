module

public import TetraStereo.Clique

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
  classical
  intro v K z
  let B : Graviterra.Spring.Network V E := ⟨l,r,apart,simple,c,pos⟩
  have whole : B.edges Finset.univ = Finset.univ := by ext; simp
  have join : B.Joined Finset.univ := by
    intro x h i _ j _
    exact connected x (fun e => h e (by simp)) i j
  obtain ⟨P,hn,h⟩ := B.all_pairs join
  have pick : Graviterra.Spring.Network.Often (fun w => MvPolynomial.eval w P ≠ 0) :=
    ⟨P,hn,fun _ he => he⟩
  refine ⟨P,pick.pick,?_⟩
  intro w hw
  have mat : B.block Finset.univ w = K w := by
    rw [Graviterra.Spring.Network.block,show B.part Finset.univ w = w by
      funext i; simp [Graviterra.Spring.Network.part]]
    rfl
  have rank : ∀ a : E → ℝ, (∀ p q, ∑ e, a e * z w p e * z w q e = 0) → ∀ e, a e = 0 := by
    intro a ha e
    apply h w hw a _ e (by simp)
    intro p q
    unfold Graviterra.Spring.Network.row Graviterra.Spring.Network.reading
    rw [whole, mat]
    exact ha p q
  refine ⟨rank,?_⟩
  intro d f μ eigen spanF a kill
  have power (i : Fin d) (n : ℕ) : K w ^ n *ᵥ f i = μ i ^ n • f i := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,eigen,smul_smul,pow_succ]
  have expand (p : Fin (Fintype.card V + 1)) (e : E) :
      z w p e = ∑ i, (v e ⬝ᵥ f i)^2 * μ i ^ p.val := by
    have he : K w ^ p.val *ᵥ v e =
        ∑ i, (v e ⬝ᵥ f i) • (μ i ^ p.val • f i) := by
      refine (congrArg (fun x => K w ^ p.val *ᵥ x) (spanF e)).trans ?_
      simp only [mulVec_sum,mulVec_smul,power]
    unfold z
    rw [he,dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [dotProduct_smul,smul_eq_mul]
    ring
  apply rank
  intro p q
  have step (u : E → ℝ) (k : Fin (Fintype.card V + 1))
      (hz : ∀ i, ∑ e, a e * u e * (v e ⬝ᵥ f i)^2 = 0) :
      ∑ e, a e * u e * z w k e = 0 := by
    calc
      _ = ∑ i, (∑ e, a e * u e * (v e ⬝ᵥ f i)^2) * μ i ^ k.val := by
        simp only [expand,Finset.mul_sum,Finset.sum_mul,mul_assoc]
        exact Finset.sum_comm
      _ = 0 := by simp [hz]
  apply step (z w p) q
  intro i
  simp_rw [mul_right_comm (a _) (z w p _)]
  exact step (fun e => (v e ⬝ᵥ f i)^2) p (kill i)

end Graviterra.Refocusing
