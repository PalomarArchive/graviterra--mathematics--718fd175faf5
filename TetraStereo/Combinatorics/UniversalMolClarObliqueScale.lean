module

public import TetraStereo.Combinatorics.UniversalMolClarObliqueCorner

@[expose] public section

/-! # Row and column scaling of edge monomials

For a family with fixed margins, multiplying a row or a column
does not affect relative weights. At a corner this leaves one ratio.
-/
namespace TetraStereo.Clar.Oblique
open Finset
open scoped Classical
noncomputable section

variable {I D : Type*} [Fintype I] {E : I → I → Prop}
  {m : D → I → I → ℕ} {S : Finset D} {v u a b : I} {W W' : I → I → ℂ}

def term (W : I → I → ℂ) (M : I → I → ℕ) := ∏ i, ∏ j, W i j ^ M i j

theorem term_ne (h : ∀ i j, W i j ≠ 0) (M : I → I → ℕ) : term W M ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (h i j)

theorem term_mul (A B : I → I → ℂ) (M : I → I → ℕ) :
    term (fun i j => A i j * B i j) M = term A M * term B M := by
  simp only [term,mul_pow,prod_mul_distrib]

theorem term_outer (A B : I → ℂ) (M : I → I → ℕ) :
    term (fun i j => A i * B j) M = (∏ i, A i ^ ∑ j, M i j) * (∏ j, B j ^ ∑ i, M i j) := by
  rw [term_mul (fun i _ => A i) (fun _ j => B j)]
  simp only [term,←prod_pow_eq_pow_sum]
  rw [prod_comm (f := fun i j => B j ^ M i j)]

theorem common (r : Margins E m) (W : I → I → ℂ) (A B : I → ℂ)
    (nz : ∀ i j, A i * B j ≠ 0)
    (law : ∀ i j, Varies m S i j → W i j = A i * B j)
    {d e : D} (hd : d ∈ S) (he : e ∈ S) : term W (m d) = term W (m e) := by
  have eq : term (fun i j => A i * B j) (m d) = term (fun i j => A i * B j) (m e) := by
    simp only [term_outer,r.row d e,r.col d e]
  have mix : term W (m d) * term (fun i j => A i * B j) (m e) =
      term W (m e) * term (fun i j => A i * B j) (m d) := by
    simp only [term,←prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    apply prod_congr rfl
    intro j _
    by_cases h : m d i j = m e i j
    · rw [h]
    rw [law i j ⟨d,hd,e,he,h⟩,mul_comm]
  rw [eq] at mix
  exact mul_right_cancel₀ (term_ne nz _) mix


def single (v b : I) (z : ℂ) : I → I → ℂ :=
  fun i j => if i = v ∧ j = b then z else 1

theorem single_term (v b : I) (z : ℂ) (M : I → I → ℕ) :
    term (single v b z) M = z ^ M v b := by
  rw [term,prod_eq_single_of_mem v (mem_univ _)]
  · rw [prod_eq_single_of_mem b (mem_univ _)]
    · simp [single]
    intro j _ ne
    simp [single,ne]
  intro i _ ne
  simp [single,ne]

def value (W : I → I → ℂ) (v u a b : I) : ℂ :=
  W v b / (W v a * W u b)

omit [Fintype I] in
theorem value_ne (nz : ∀ i j, W i j ≠ 0) (v u a b : I) : value W v u a b ≠ 0 :=
  div_ne_zero (nz _ _) (mul_ne_zero (nz _ _) (nz _ _))

theorem scale (r : Margins E m) (k : Corner (Varies m S) v u a b)
    (ne : S.Nonempty) (h : ∀ i j, W i j ≠ 0) (g : ∀ i j, W' i j ≠ 0)
    (off : ∀ i j, i ≠ v → j ≠ b → W' i j = W i j) :
    ∃ mult : ℂ, mult ≠ 0 ∧ ∀ d ∈ S, term W' (m d) =
      mult * (value W' v u a b / value W v u a b) ^ m d v b * term W (m d) := by
  let t := value W' v u a b / value W v u a b
  have tn : t ≠ 0 := div_ne_zero (value_ne g _ _ _ _) (value_ne h _ _ _ _)
  let P := single v b t
  have pn (i j) : P i j ≠ 0 := by
    unfold P single
    split
    · exact tn
    exact one_ne_zero
  let R := fun i j => W' i j / (P i j * W i j)
  have nz (i j) : R i j ≠ 0 := div_ne_zero (g i j) (mul_ne_zero (pn i j) (h i j))
  let A := fun i => if i = v then R v a else 1
  let B := fun j => if j = b then R u b else 1
  have pos (i j) : A i * B j ≠ 0 := by
    apply mul_ne_zero
    · unfold A;split
      · apply nz
      exact one_ne_zero
    unfold B;split
    · apply nz
    exact one_ne_zero
  have law (i j) (ij : Varies m S i j) : R i j = A i * B j := by
    by_cases vi : i = v
    · subst i
      rcases k.row j ij with rfl|rfl
      · simp [A,B,k.ab]
      simp [A,B,R,P,single,k.ab,Ne.symm k.vu,t,value]
      field_simp [h,g]
    by_cases bj : j = b
    · subst j
      have io := (k.col i ij).resolve_left vi
      subst i
      simp [A,B,Ne.symm k.vu]
    simp [A,B,R,P,single,vi,bj,off i j vi bj,h]
  obtain ⟨e,he⟩ := ne
  refine ⟨term R (m e),term_ne nz _,fun d hd => ?_⟩
  rw [←common r R A B pos law hd he,←single_term v b _ (m d),←term_mul,←term_mul]
  have eq : W' = fun i j => R i j * P i j * W i j := by
    funext i j
    rw [mul_assoc]
    exact (div_mul_cancel₀ _ (mul_ne_zero (pn i j) (h i j))).symm
  exact congrArg (fun Q => term Q (m d)) eq

assert_kernel_only scale

end
end TetraStereo.Clar.Oblique
