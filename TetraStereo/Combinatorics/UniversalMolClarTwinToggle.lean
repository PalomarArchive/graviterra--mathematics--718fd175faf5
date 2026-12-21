module

public import TetraStereo.Combinatorics.UniversalMolClarTwinGates

@[expose] public section

/-! # Transferring a vanishing slice by toggling outcomes -/
namespace TetraStereo.Clar.Twin
open Finset Oblique Columns Hex
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E}
  {S : Finset (Double E)} {v u a b : I} {d e : Double E} {g : Gate} {A : Double E → ℂ}

/-- Outcome relabeling at the indicated right and left sites. -/
def toggle (P Q : I → Prop) (z : Bits I) : Bits I :=
  Sum.elim (fun j => if Q j then !z (.inl j) else z (.inl j))
    (fun i => if P i then !z (.inr i) else z (.inr i))

/-- Every changing edge avoids the toggled sites. On computational
links of positive multiplicity, either both endpoints toggle or neither. -/
structure Legal (c : Chart E) (S : Finset (Double E)) (P Q : I → Prop) : Prop where
  clear : ∀ i j, Changes S i j → ¬ P i ∧ ¬ Q j
  closed : ∀ d ∈ S, ∀ i j, count d i j ≠ 0 → Stripe.tag c j = true → (P i ↔ Q j)

variable {P Q : I → Prop}

theorem Legal.switch (h : Legal c S P Q) (g : Gate) (z : Bits I) :
    ∃ t : ℂ, t ≠ 0 ∧ ∀ d ∈ S, raw g c (toggle P Q z) d = t * raw g c z d := by
  apply transport
  · intro d hd i j p
    cases e : Stripe.tag c j with
    | false => simp [links,e,g.nz]
    | true =>
      have eq := h.closed d hd i j p e
      by_cases a : P i
      · simp [links,toggle,e,a,eq.mp a]
      simp [links,toggle,e,a,mt eq.mpr a]
  intro i j t
  obtain ⟨hp,hq⟩ := h.clear i j t
  simp [links,toggle,hp,hq]

theorem Legal.transfer (h : Legal c S P Q) (z : Bits I)
    (zero : ∑ d ∈ S, A d * raw g c (toggle P Q z) d = 0) :
    ∑ d ∈ S, A d * raw g c z d = 0 := by
  obtain ⟨t,nt,eq⟩ := h.switch g z
  apply mul_left_cancel₀ nt
  rw [mul_sum,mul_zero,←zero]
  exact sum_congr rfl fun d hd => by rw [eq _ hd,mul_left_comm]

theorem Legal.extend (h : Legal c S P Q) (test : Bits I → Prop)
    (attain : ∀ z, test z ∨ test (toggle P Q z))
    (zero : ∀ z, test z → ∑ d ∈ S, A d * raw g c z d = 0) :
    Vanishes g c A S := by
  intro z
  rcases attain z with a|a
  · exact zero z a
  exact h.transfer z (zero _ a)

theorem Vanishes.restrict (h : Vanishes g c A S) {p : Double E → Prop} [DecidablePred p]
    {z : Bits I} (kill : ∀ d ∈ S, ¬ p d → raw g c z d = 0) :
    ∑ d ∈ S with p d, A d * raw g c z d = 0 := by
  rw [←h z]
  exact sum_subset (filter_subset _ _) fun d hd nd => by
    rw [kill d hd (fun k => nd (mem_filter.mpr ⟨hd,k⟩)),mul_zero]

assert_kernel_only Legal.extend
assert_kernel_only Vanishes.restrict
end
end TetraStereo.Clar.Twin
