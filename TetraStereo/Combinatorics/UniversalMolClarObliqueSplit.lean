module

public import TetraStereo.Combinatorics.UniversalMolClarObliqueScale

@[expose] public section

/-! # Separating a family by interpolation at one edge -/
namespace TetraStereo.Clar.Oblique
open Finset
open scoped Classical
noncomputable section
variable {I D Z : Type*} [Fintype I] {E : I → I → Prop}
  {m : D → I → I → ℕ} {S : Finset D} {v u a b : I} {W : Z → I → I → ℂ}
  {N : ℕ} {A : D → ℂ}

open Polynomial in
theorem coefficients (f : D → ℂ) (p : D → ℕ) (q : Fin (N+1) → ℂ)
    (deg : ∀ d ∈ S, p d ≤ N) (inj : Function.Injective q)
    (zero : ∀ i, ∑ d ∈ S, f d * q i ^ p d = 0) (k : ℕ) :
    ∑ d ∈ S with k = p d, f d = 0 := by
  let T := fun d => C (f d) * X ^ p d
  have low : (∑ d ∈ S, T d).natDegree ≤ N :=
    natDegree_sum_le_of_forall_le S T fun d hd =>
      (natDegree_C_mul_X_pow_le _ _).trans (deg _ hd)
  have van : ∑ d ∈ S, T d = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj _ (by simpa using Nat.lt_succ_of_le low)
    intro i
    simpa only [T,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] using
      (show ∑ d ∈ S, f d * q i ^ p d = 0 from zero i)
  rw [sum_filter]
  have eq := congrArg (fun P : ℂ[X] => P.coeff k) van
  simpa only [finsetSum_coeff,T,coeff_C_mul_X_pow,coeff_zero] using eq

def Points (W : Z → I → I → ℂ) (v u a b : I) (N : ℕ) :=
  ∀ z, ∃ y : Fin (N+1) → Z,
    (∀ l i j, i ≠ v → j ≠ b → W (y l) i j = W z i j) ∧
    Function.Injective (fun l => value (W (y l)) v u a b)

theorem split (r : Margins E m) (k : Corner (Varies m S) v u a b)
    (ne : S.Nonempty) (h : ∀ z i j, W z i j ≠ 0)
    (pts : Points W v u a b N) (deg : ∀ d ∈ S, m d v b ≤ N)
    (zero : ∀ z, ∑ d ∈ S, A d * term (W z) (m d) = 0) (t : ℕ) (z : Z) :
    ∑ d ∈ S with t = m d v b, A d * term (W z) (m d) = 0 := by
  obtain ⟨y,off,inj⟩ := pts z
  let q := fun l => value (W (y l)) v u a b / value (W z) v u a b
  have qinj : Function.Injective q := fun _ _ he =>
    inj ((div_left_inj₀ (value_ne (h z) _ _ _ _)).mp he)
  refine coefficients (fun d => A d * term (W z) (m d)) (fun d => m d v b) q deg qinj ?_ t
  intro l
  obtain ⟨s,ns,eq⟩ := scale r k ne (h z) (h (y l)) (off l)
  apply mul_left_cancel₀ ns
  rw [mul_zero,mul_sum,←zero (y l)]
  refine sum_congr rfl fun d hd => ?_
  rw [eq d hd]
  unfold q
  ring

theorem independent [Nonempty Z] (r : Margins E m) (h : ∀ z i j, W z i j ≠ 0)
    (choose : ∀ S : Finset D, 1 < S.card → ∃ v u a b N, Corner (Varies m S) v u a b ∧
      Varies m S v b ∧ Points W v u a b N ∧ ∀ d ∈ S, m d v b ≤ N)
    (zero : ∀ z, ∑ d ∈ S, A d * term (W z) (m d) = 0) : ∀ d ∈ S, A d = 0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro d hd
    by_cases big : 1 < S.card
    · obtain ⟨v,u,a,b,n,k,varies,pts,deg⟩ := choose _ big
      let T := S.filter fun x => m d v b = m x v b
      have ss : T ⊂ S := by
        obtain ⟨p,hp,q,hq,diff⟩ := varies
        by_cases l : m d v b = m p v b
        · exact filter_ssubset.mpr ⟨q,hq,fun g => diff (l.symm.trans g)⟩
        exact filter_ssubset.mpr ⟨p,hp,l⟩
      exact ih T ss (split r k ⟨_,hd⟩ h pts deg zero _) d (mem_filter.mpr ⟨hd,rfl⟩)
    obtain ⟨z⟩ := ‹Nonempty Z›
    have eq := zero z
    rw [sum_eq_single_of_mem d hd] at eq
    · exact (mul_eq_zero.mp eq).resolve_right (term_ne (h z) _)
    intro e he ne
    exact (big (one_lt_card.mpr ⟨e,he,d,hd,ne⟩)).elim

assert_kernel_only split
assert_kernel_only independent
end
end TetraStereo.Clar.Oblique
