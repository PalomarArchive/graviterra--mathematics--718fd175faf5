module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityChannel

@[expose] public section

/-! # Compression of a matching pair into the two-spin kernel -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra} {i j : Site}

/-- Unnormalized amplitudes of one matching. -/
def term (F : Site → Z → Bra) (s : Bool) (z : Site → Z) :=
  ∑ x, channel F (pattern s x) z

def compress (a b : Bra) (M : Quad → ℕ) : ℂ :=
  ∑ r, (M r : ℂ) * entry a b r

theorem term_pair (f : ∀ k, Frame (F k)) (h : i ≠ j) (u v : Z) (s t : Bool) :
    part i j u v (term F s) (term F t) =
      compress (F i u) (F j v) (expected s t i j) := by
  have e (x y : Seed) :
      part i j u v (channel F (pattern s x)) (channel F (pattern t y)) =
      ∑ r : Quad, (↑(if key i j (pattern s x) (pattern t y) = r ∧
        complete i j (pattern s x) (pattern t y) = true then 1 else 0 : ℕ) : ℂ) *
          entry (F i u) (F j v) r := by
    rw [part_channel f h]
    by_cases c : complete i j (pattern s x) (pattern t y) = true <;> simp [c]
  have l : part i j u v (term F s) (term F t) =
      ∑ x, ∑ y, part i j u v (channel F (pattern s x)) (channel F (pattern t y)) := by
    simp only [part,term,map_sum,sum_mul,mul_sum]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_comm
  rw [l,compress]
  simp only [e,←count_eq _ _ _ _ h,count,Nat.cast_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_comm

/-- Link factors for the tensor-product proof on the original graph. -/
def link (a b : Bra) := ∑ x, a x * b x

omit [Fintype Z] in
theorem term_links (F : Site → Z → Bra) (s : Bool) (z : Site → Z) :
    term F s z = ∏ i, link (F (.inr i) (z (.inr i)))
      (F (.inl (step s i)) (z (.inl (step s i)))) := by
  unfold term link
  rw [Fintype.prod_sum,←Equiv.sum_comp seeds]
  refine sum_congr rfl fun p _ => ?_
  rw [channel,prod_mul_distrib,Fintype.prod_sum_type,mul_comm]
  congr 1
  rw [←Equiv.prod_comp (step s)]
  simp [pattern,seeds]
  rfl

assert_kernel_only term_pair
assert_kernel_only term_links

end
end TetraStereo.Clar.Affinity
