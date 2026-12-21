module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchEven

@[expose] public section

/-! # The interference calculation as a multilinear six-site contraction -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

def value (a b c d e f : Mat) :=
  2*half (a * (b * (c * (d * (e * f))))) -
    half (a*b)*half (c*d)*half (e*f) - half (b*c)*half (d*e)*half (f*a)

def D (w : Site → Mat) := value (w s₀) (w s₁) (w s₂) (w s₃) (w s₄) (w s₅)

theorem value_turn (a b c d e f : Mat) : value b c d e f a = value a b c d e f := by
  have h := half_mul_comm a (b * (c * (d * (e * f))))
  simp only [mul_assoc] at h
  unfold value
  rw [h]
  ring

theorem value_left (a a' b c d e f : Mat) (s t : ℝ) :
    value (s • a + t • a') b c d e f =
      s * value a b c d e f + t * value a' b c d e f := by
  simp only [value,mul_add,add_mul,smul_mul_assoc,mul_smul_comm,half_add,half_smul]
  ring

def move : Equiv.Perm Site where
  toFun := Sum.elim Sum.inr (Sum.inl ∘ turn)
  invFun := Sum.elim (Sum.inr ∘ turn.symm) Sum.inl
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem D_turn (w : Site → Mat) : D (w ∘ move) = D w :=
  value_turn _ _ _ _ _ _

theorem D_linear (w : Site → Mat) (i : Site) (a b : Mat) (s t : ℝ) :
    D (Function.update w i (s • a + t • b)) =
      s*D (Function.update w i a) + t*D (Function.update w i b) := by
  have h (w : Site → Mat) (i : Site) (v : Mat) :
      Function.update w i v ∘ move = Function.update (w ∘ move) (move.symm i) v := by
    funext j
    simp only [Function.comp_apply,Function.update_apply,move.eq_symm_apply]
  have u (w : Site → Mat) : D (Function.update w s₀ (s • a + t • b)) =
      s*D (Function.update w s₀ a) + t*D (Function.update w s₀ b) := by
    simp [D,s₀,s₁,s₂,s₃,s₄,s₅,value_left]
  have step (j : Site) (k : ∀ w : Site → Mat, D (Function.update w j (s • a + t • b)) =
      s*D (Function.update w j a) + t*D (Function.update w j b)) (m : Site → Mat) :
      D (Function.update m (move j) (s • a + t • b)) =
      s*D (Function.update m (move j) a) + t*D (Function.update m (move j) b) := by
    rw [←D_turn,←D_turn (Function.update m (move j) a),←D_turn (Function.update m (move j) b)]
    simp only [h,Equiv.symm_apply_apply,k]
  have u₁ := step s₀ u
  have u₂ := step s₁ u₁
  have u₃ := step s₂ u₂
  have u₄ := step s₃ u₃
  have u₅ := step s₄ u₄
  cases i with
  | inl i => fin_cases i
             · exact u w
             · exact u₂ w
             exact u₄ w
  | inr i => fin_cases i
             · exact u₁ w
             · exact u₃ w
             exact u₅ w

assert_kernel_only D_linear

end
end TetraStereo.Clar.Affinity.Batch
