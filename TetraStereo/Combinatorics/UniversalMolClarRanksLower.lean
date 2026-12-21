module

public import TetraStereo.Combinatorics.UniversalMolClarRanksPairs

@[expose] public section

/-! # Real and complex obstructions at the exact cutoff

The same example handles the cost and Y-count filtrations. If the
chosen weight is odd and a real target is required, use the midpoint
of the conjugate pair as the target. Its larger rank is affordable
precisely because of the even cutoff.
-/
namespace TetraStereo.Clar.Quantum.Ranks
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {k d r s : ℕ} {p : Word J → Prop}

def Quiet (k d : ℕ) (w : Word (Fin k)) :=
  cost w < 2*k+d ∨ (yset w).card < d

theorem ghz_pair (k : ℕ) : Pair 0 (Quiet k 0) := by
  refine ⟨table (vector (ghz 1)),table (vector (ghz (-1))),?_,?_,?_,?_,?_,?_⟩
  · norm_num
    exact ensemble_rank _
  · norm_num
    exact ensemble_rank _
  · exact fun h => ghz_diff (tomography.mp h)
  · intro w hw
    apply ghz_same
    rw [Fintype.card_fin]
    unfold Quiet at hw
    omega
  · simp [reflect_ghz]
  · simp [reflect_ghz]

theorem imaginary_pair (k : ℕ) : Pair 1 (Quiet (k+1) 1) := by
  refine ⟨Inertia.pair false,Inertia.pair true,?_,?_,pair_diff,?_,?_,?_⟩
  · norm_num
    exact pair_rank _
  · norm_num
    exact pair_rank _
  · intro w hw
    by_contra n
    have e := pair_cost w n
    have c := card_le_univ (univ.filter fun i => w i ≠ one)
    rw [Fintype.card_fin] at e c
    unfold Quiet cost at hw
    unfold cost at e
    omega
  · simp [reflect_pair]
  · simp [reflect_pair]

theorem quiet_pair (le : d ≤ k) : Pair d (Quiet k d) := by
  induction d generalizing k with
  | zero => exact ghz_pair k
  | succ d ih =>
    cases k with
    | zero => omega
    | succ k =>
      by_cases z : d = 0
      · subst d
        exact imaginary_pair k
      apply (ih (by omega : d ≤ k)).grow (by omega)
      intro w hw e
      unfold Quiet at hw ⊢
      rw [extend_cost w e,ycount,ite_eq_left e] at hw
      omega

def Failure (limit : Table J → Prop) (p : Word J → Prop) :=
  ∃ (T U : Table J) (i j : ℕ), RankBound T i ∧ RankBound U j ∧ limit T ∧
    T ≠ U ∧ ∀ w, p w → T w = U w

theorem Pair.two (h : Pair d p) (hr : 1 ≤ r) (hs : r ≤ s) (le : d ≤ width k r s) :
    Failure (fun T => Limits T r s) p := by
  obtain ⟨T,U,a,b,n,e,u,_⟩ := h
  have hi := lower_rank hr le
  refine ⟨T,U,_,_,a,b,⟨⟨_,hi,a⟩,?_⟩,n,e⟩
  rcases Nat.even_or_odd d with g|g
  · rw [ite_eq_left g] at u
    rw [(reflect_fixed _).mp u]
    exact ⟨_,hi.trans hs,a⟩
  refine ⟨_,?_,even_rank a⟩
  have pos : 0 < d := by obtain ⟨_,rfl⟩ := g;omega
  rw [← mul_two,← pow_succ,Nat.sub_add_cancel pos]
  exact odd_real_rank (hr.trans hs) le g

theorem Pair.real (h : Pair d p) (hr : 1 ≤ r) (le : d ≤ width k r r) :
    Failure (fun T => RealLimit T r) p := by
  obtain ⟨T,U,a,b,n,e,u,_⟩ := h
  rcases Nat.even_or_odd d with g|g
  · rw [ite_eq_left g] at u
    exact ⟨T,U,_,_,a,b,⟨⟨_,lower_rank hr le,a⟩,u⟩,n,e⟩
  rw [ite_eq_right (Nat.not_even_iff_odd.mpr g)] at u
  have m := even_sum T
  rw [u] at m
  refine ⟨evenTable T,U,_,_,even_rank a,b,⟨⟨_,?_,even_rank a⟩,even_table_fixed T⟩,?_,?_⟩
  · have pos : 0 < d := by obtain ⟨_,rfl⟩ := g;omega
    rw [← mul_two,← pow_succ,Nat.sub_add_cancel pos]
    exact odd_real_rank hr le g
  · intro eq
    rw [eq] at m
    exact n (add_right_cancel m.symm)
  · intro w hw
    have t := congrFun m w
    simp only [Pi.add_apply,e w hw] at t
    linarith

theorem lower (k : ℕ) (hr : 1 ≤ r) (hs : r ≤ s) :
    Failure (fun T => Limits T r s) (Quiet k (width k r s)) :=
  (quiet_pair (show width k r s ≤ k from min_le_left _ _)).two hr hs le_rfl

theorem real_lower (k : ℕ) (hr : 1 ≤ r) :
    Failure (fun T => RealLimit T r) (Quiet k (realWidth k r)) :=
  (quiet_pair (show realWidth k r ≤ k from min_le_left _ _)).real hr (k := k)
    (by rw [width_real])

assert_kernel_only quiet_pair
assert_kernel_only Pair.two
assert_kernel_only Pair.real
assert_kernel_only lower
assert_kernel_only real_lower
end
end TetraStereo.Clar.Quantum.Ranks
