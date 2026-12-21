module

public import TetraStereo.Combinatorics.UniversalMolClarTwinSlice

@[expose] public section

/-! # Two-axis readout with zero edge weights -/
namespace TetraStereo.Clar.Twin
open Finset Oblique Columns Hex
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E}
  {S : Finset (Double E)} {v u a b : I} {d e : Double E}

/-- Rows of the second measurement basis before normalization.
Every entry must be nonzero and the two columns must be independent. -/
structure Gate where
  W : Bool → Bool → ℂ
  nz : ∀ s t, W s t ≠ 0
  apart : ∀ s t, s ≠ t → W true s / W false s ≠ W true t / W false t

/-- In stored coordinates the right endpoint is always computational.
A left endpoint with tag true is computational too. -/
def links (g : Gate) (c : Chart E) (z : Bits I) (i j : I) : ℂ :=
  if Stripe.tag c j then
    if z (.inr i) = z (.inl j) then 1 else 0
  else g.W (z (.inl j)) (z (.inr i))

def raw (g : Gate) (c : Chart E) (z : Bits I) (d : Double E) :=
  term (links g c z) (count d)

def Vanishes (g : Gate) (c : Chart E) (A : Double E → ℂ) (S : Finset (Double E)) :=
  ∀ z, ∑ d ∈ S, A d * raw g c z d = 0

theorem raw_zero (g : Gate) (z : Bits I) (t : Stripe.tag c a = true)
    (h : z (.inr v) ≠ z (.inl a)) (p : count d v a ≠ 0) : raw g c z d = 0 := by
  apply prod_eq_zero (mem_univ v)
  apply prod_eq_zero (mem_univ a)
  simp [links,t,h,p]

theorem raw_ne (g : Gate) (c : Chart E) (d : Double E) :
    raw g c (fun _ => false) d ≠ 0 := by
  apply term_ne
  intro i j
  simp [links]
  split
  · exact one_ne_zero
  exact g.nz _ _

/-- Relative weights on present edges suffice. Entries of either
weight array may be zero, provided the zeros there are preserved. -/
theorem transport (W Y : I → I → ℂ)
    (valid : ∀ d ∈ S, ∀ i j, count d i j ≠ 0 → (Y i j = 0 ↔ W i j = 0))
    (same : ∀ i j, Changes S i j → Y i j = W i j) :
    ∃ t : ℂ, t ≠ 0 ∧ ∀ d ∈ S, term Y (count d) = t * term W (count d) := by
  by_cases ne : S.Nonempty
  · obtain ⟨e,he⟩ := ne
    let R := fun i j => if W i j = 0 ∨ Y i j = 0 then 1 else Y i j / W i j
    have nz (i j) : R i j ≠ 0 := by
      unfold R
      split
      · exact one_ne_zero
      rename_i no
      exact div_ne_zero (not_or.mp no).2 (not_or.mp no).1
    have fixed (i j) (t : Changes S i j) : R i j = 1 * 1 := by
      simp only [R,same i j t,mul_one]
      by_cases h : W i j = 0 <;> simp [h]
    refine ⟨term R (count e),term_ne nz _,fun d hd => ?_⟩
    have com := common balanced R (fun _ => 1) (fun _ => 1) (fun _ _ => by simp) fixed hd he
    rw [←com,←term_mul]
    apply prod_congr rfl
    intro i _
    apply prod_congr rfl
    intro j _
    by_cases p : count d i j = 0
    · simp [p]
    have ok := valid d hd i j p
    by_cases h : W i j = 0
    · simp [h,ok.mpr h]
    have q : Y i j ≠ 0 := mt ok.mp h
    simp [R,h,q,div_mul_cancel₀ _ h]
  exact ⟨1,one_ne_zero,fun d hd => (ne ⟨d,hd⟩).elim⟩

assert_kernel_only transport
end
end TetraStereo.Clar.Twin
