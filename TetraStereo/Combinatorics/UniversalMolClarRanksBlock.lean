module

public import TetraStereo.Combinatorics.UniversalMolClarRanksSpace

@[expose] public section

/-! # Both parity sectors of the minimal compression

Once the real parts agree, retain the entire nondegenerate diagonal
block at minimum Y weight. Positivity and the shared real Gram
bound now control the sum of the two sign dimensions.
-/
namespace TetraStereo.Clar.Quantum.Ranks
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

universe u
variable {J : Type u} [Fintype J] [DecidableEq J] {T U : Table J} {r s i j m : ℕ}

theorem full_block (ne : T ≠ 0) (miss : ∀ w, T w ≠ 0 → m ≤ (yset w).card) :
    ∃ (a : Word J) (t : Spin J) (H : Type u) (_ : Fintype H) (f : H → Spin J),
      2^m ≤ Fintype.card H ∧ (∀ x y, x ≠ y → kernel T a t (f x) (f y) = 0) ∧
      ∀ x, kernel T a t (f x) (f x) ≠ 0 := by
  obtain ⟨w,hw⟩ := Function.ne_iff.mp ne
  obtain ⟨a,ha,least⟩ := (univ.filter (fun w => T w ≠ 0)).exists_min_image
    (fun w => (yset w).card) ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  have h := (mem_filter.mp ha).2
  obtain ⟨t,ht⟩ := witness h
  let H := ↥(yset a) → Bool
  let f (x : H) (k : J) := if hk : k ∈ yset a then x ⟨k,hk⟩ else false
  have minimal : ∀ w, T w ≠ 0 → (yset a).card ≤ (yset w).card :=
    fun w e => least w (mem_filter.mpr ⟨mem_univ _,e⟩)
  refine ⟨a,t,H,inferInstance,f,?_,?_,?_⟩
  · simp only [H,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
    exact Nat.pow_le_pow_right (by decide) (miss a h)
  · intro x y n
    rw [compressed minimal,ite_eq_right]
    intro e
    exact n (funext fun ⟨k,hk⟩ => by simpa [f,hk] using e k hk)
  · intro x
    rw [compressed minimal,ite_eq_left (fun _ _ => rfl)]
    apply Complex.ofReal_ne_zero.mpr
    refine mul_ne_zero (prod_ne_zero_iff.mpr fun k _ => ?_) ht
    cases f x k <;> cases t k <;> norm_num [sign]

theorem kernel_add (T U : Table J) (a : Word J) (t x y : Spin J) :
    kernel (T+U) a t x y = kernel T a t x y + kernel U a t x y := by
  simp [kernel,add_mul,sum_add_distrib]

theorem kernel_even (T : Table J) (a : Word J) (t x y : Spin J) :
    kernel (evenTable T) a t x y + kernel (evenTable T) a t x y =
      kernel T a t x y + kernel (reflect T) a t x y := by
  rw [← kernel_add,even_sum,kernel_add]

theorem shared_rank (dt : RankBound T i) (du : RankBound U j)
    (bound : RankBound (evenTable T) s) (eq : evenTable T = evenTable U)
    (miss : ∀ w, T w ≠ U w → m ≤ (yset w).card) (ne : T ≠ U) : 2^m ≤ s := by
  obtain ⟨a,t,H,fh,f,le,off,diag⟩ := full_block (sub_ne_zero.mpr ne)
    (fun w n => miss w (sub_ne_zero.mp n))
  obtain ⟨u,hu⟩ := bound a t
  obtain ⟨v,hv⟩ := dt a t
  obtain ⟨v',hv'⟩ := reflect_rank dt a t
  obtain ⟨w,hw⟩ := du a t
  obtain ⟨w',hw'⟩ := reflect_rank du a t
  refine le.trans (common_bound (u ∘ f) (v ∘ f) (v' ∘ f) (w ∘ f) (w' ∘ f) ?_ ?_ ?_ ?_)
  · intro x y
    have e := kernel_even T a t (f x) (f y)
    rw [hu,hv,hv'] at e
    exact e
  · intro x y
    have e := kernel_even U a t (f x) (f y)
    rw [← eq,hu,hw,hw'] at e
    exact e
  · intro x y n
    have e := off x y n
    rw [kernel_sub,hv,hw] at e
    exact e
  · intro x
    have e := diag x
    rw [kernel_sub,hv,hw] at e
    exact e

theorem shared_strict (dt : RankBound T i) (du : RankBound U j)
    (bound : RankBound (evenTable T) s) (eq : evenTable T = evenTable U)
    (agree : ∀ w, (yset w).card ≤ m → T w = U w) (small : s < 2^(m+1)) : T = U := by
  by_contra ne
  exact small.not_ge (shared_rank dt du bound eq
    (fun w n => by_contra fun h => n (agree w (by omega))) ne)

assert_kernel_only full_block
assert_kernel_only shared_rank
assert_kernel_only shared_strict
end
end TetraStereo.Clar.Quantum.Ranks
