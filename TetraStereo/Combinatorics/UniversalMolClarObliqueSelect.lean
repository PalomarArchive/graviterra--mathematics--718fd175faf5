module

public import TetraStereo.Combinatorics.UniversalMolClarObliqueBasis
public import TetraStereo.Combinatorics.UniversalMolClarStripeMinimum

@[expose] public section

/-! # Selecting scalar entries in a single measurement setting -/
namespace TetraStereo.Clar.Oblique
open Finset Columns Module MvPolynomial Stripe
open scoped Classical
noncomputable section
variable {I V T : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem select (L : T → V →ₗ[ℂ] ℂ) (separates : ∀ x, (∀ j, L j x = 0) → x = 0)
    (K : Submodule ℂ V) :
    ∃ S : Finset T, S.card ≤ finrank ℂ K ∧ ∀ x ∈ K, (∀ j ∈ S, L j x = 0) → x = 0 := by
  suffices ∀ n : ℕ, ∀ H : Submodule ℂ V, finrank ℂ H ≤ n →
      ∃ S : Finset T, S.card ≤ finrank ℂ H ∧ ∀ x ∈ H, (∀ j ∈ S, L j x = 0) → x = 0 from
    this _ K le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H kn
    by_cases e : H = ⊥
    · exact ⟨∅,by simp,fun x hx _ => (H.eq_bot_iff.mp e) x hx⟩
    obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot e
    obtain ⟨j,hit⟩ := not_forall.mp (fun h => nz (separates x h))
    let B := H ⊓ LinearMap.ker (L j)
    have lt : B < H := lt_of_le_not_ge inf_le_left fun le => hit (le hx).2
    have gap := Submodule.finrank_lt_finrank_of_lt lt
    obtain ⟨S,len,test⟩ := ih _ (gap.trans_le kn) B le_rfl
    refine ⟨insert j S,(card_insert_le j S).trans (by omega),fun y hy h => ?_⟩
    exact test y ⟨hy,h j (mem_insert_self j _)⟩ (fun i hi => h i (mem_insert_of_mem hi))

variable {D : Type*} [Fintype D]

def pairing (p : D → ℂ) : (D → ℂ) →ₗ[ℂ] ℂ where
  toFun x := ∑ d, x d * p d
  map_add' x y := by simp [add_mul,sum_add_distrib]
  map_smul' c x := by simp [mul_sum,mul_assoc]

theorem sliced (p : D → ℂ) (nz : ∀ d, p d ≠ 0) :
    finrank ℂ (LinearMap.ker (pairing p)) ≤ Fintype.card D - 1 := by
  by_cases h : Nonempty D
  · obtain ⟨d⟩ := h
    have t : LinearMap.ker (pairing p) ≠ ⊤ := by
      intro k
      let b : D → ℂ := fun i => if i = d then 1 else 0
      have e : b ∈ LinearMap.ker (pairing p) := by rw [k];exact Submodule.mem_top
      rw [LinearMap.mem_ker] at e
      simp [pairing,b,ite_mul,nz d] at e
    have u := Submodule.finrank_lt t
    rw [Module.finrank_pi] at u
    omega
  have l := Submodule.finrank_le (LinearMap.ker (pairing p))
  have := not_nonempty_iff.mp h
  simpa [Module.finrank_pi] using l

assert_kernel_only select
assert_kernel_only sliced
end
end TetraStereo.Clar.Oblique
