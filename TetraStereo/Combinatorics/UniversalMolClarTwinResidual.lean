module

public import TetraStereo.Combinatorics.UniversalMolClarTwinRatio

@[expose] public section

/-! # The residual two-point inversion -/
namespace TetraStereo.Clar.Twin
open Finset Oblique Columns Hex
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E}
  {S : Finset (Double E)} {v u a b : I} {d e : Double E} {g : Gate} {A : Double E → ℂ}

theorem Front.linear (k : Front c S v u a b) (cross : Stripe.tag c b = false)
    (h : Vanishes g c A S) (small : ∀ d ∈ S, count d v b ≤ 1)
    (x : Bits I) (diff : x (.inr v) ≠ x (.inr u)) :
    ∑ d ∈ S with count d v b = 0, A d * raw g c x d = 0 := by
  obtain ⟨y,t,q,nz,ne,eq⟩ := k.ratio g cross x diff
  have hy : ∑ d ∈ S, q ^ count d v b * (A d * raw g c x d) = 0 := by
    apply mul_left_cancel₀ nz
    rw [mul_zero,←h y,mul_sum]
    exact sum_congr rfl fun d hd => by rw [eq _ hd];ring
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  rw [mul_zero]
  calc
    _ = q * (∑ d ∈ S, A d * raw g c x d) -
         ∑ d ∈ S, q ^ count d v b * (A d * raw g c x d) := by
      rw [sum_filter,mul_sum,mul_sum,←sum_sub_distrib]
      apply sum_congr rfl
      intro d hd
      have := small d hd
      rcases (show count d v b = 0 ∨ count d v b = 1 by omega) with e|e <;> simp [e,sub_mul]
    _ = 0 := by rw [h x,hy,mul_zero,sub_self]

/-- If no doubled drawing in this relation omits va, then vb
has multiplicity at most one. When it is zero, va is doubled. -/
theorem Front.residual (k : Front c S v u a b) (cross : Stripe.tag c b = false)
    (h : Vanishes g c A S) (present : ∀ d ∈ S, count d v a ≠ 0) :
    Vanishes g c A (S.filter fun d => count d v b = 0) := by
  have low (d) (hd : d ∈ S) : count d v b ≤ 1 := by
    have := two_le (row_sum d v) k.ab
    have := present d hd
    omega
  have pair (d) (hd : d ∈ S.filter fun d => count d v b = 0) : count d v a = 2 := by
    obtain ⟨p,hp,q,hq,n⟩ := k.moves
    obtain ⟨m,r⟩ := mem_filter.mp hd
    have l := k.row_join m hp
    have g := k.row_join m hq
    have fp := present p hp
    have fq := present q hq
    have bound := Oblique.low d v a
    omega
  apply (pair_toggle pair).extend (fun x => x (.inr v) ≠ x (.inr u))
  · intro x
    by_cases e : x (.inr v) = x (.inr u)
    · exact .inr (by simp [toggle,Ne.symm k.vu,e])
    exact .inl e
  exact k.linear cross h low

assert_kernel_only Front.linear
assert_kernel_only Front.residual
end
end TetraStereo.Clar.Twin
