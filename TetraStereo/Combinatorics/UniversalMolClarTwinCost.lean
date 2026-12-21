module

public import TetraStereo.Combinatorics.UniversalMolClarTwinSharp

@[expose] public section

/-! # At most one quarter of the physical spins need X -/
namespace TetraStereo.Clar.Twin
open Finset Columns Product Quantum Support
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → I → Prop} {c : Chart E} {t : ℝ}

def shift (c : Chart E) : Chart E where
  L i := Hex.north (c.L i)
  R i := Hex.north (c.R i)
  li := by
    intro i j e
    exact c.li (by simpa using congrArg Hex.south e)
  ri := by
    intro i j e
    exact c.ri (by simpa using congrArg Hex.south e)
  near := by
    intro i j h
    have := c.near i j h
    unfold Neighbor Hex.north at *
    omega

theorem shift_mask (c : Chart E) (j : I) :
    mask (shift c) (.inl j) = !mask c (.inl j) := by
  rw [Bool.eq_iff_iff]
  simp [mask,shift,Stripe.tag,Hex.north]
  omega

variable [Fintype I]

theorem complementary (c : Chart E) :
    Physical.flips (mask c) + Physical.flips (mask (shift c)) = Fintype.card I := by
  have one (j : I) :
      ((if mask c (.inl j) then 1 else 0 : ℕ) +
        (if mask (shift c) (.inl j) then 1 else 0)) = 1 := by
    rw [shift_mask]
    cases mask c (.inl j) <;> simp
  have zero (d : Chart E) (j : I) : mask d (.inr j) = false := rfl
  have eq (a : Bits I) : Physical.flips a = ∑ i, (if a i then 1 else 0 : ℕ) := by
    simp [Physical.flips]
  simp only [eq,Fintype.sum_sum_type,zero,Bool.false_eq_true,ite_false,sum_const_zero,add_zero]
  rw [←sum_add_distrib]
  simp [one]

theorem cheaper (c : Chart E) :
    ∃ d : Chart E, Physical.flips (mask d) ≤ Fintype.card I / 2 := by
  have eq := complementary c
  by_cases h : Physical.flips (mask c) ≤ Fintype.card I / 2
  · exact ⟨c,h⟩
  exact ⟨shift c,by omega⟩

theorem quarter [DecidableEq I] (c : Chart E) :
    ∃ (a : Bits I) (T : Finset (Bits I)),
      (∀ i, a (.inr i) = false) ∧ Physical.flips a ≤ Fintype.card I / 2 ∧
      T.card = Fintype.card (Double E) - 1 ∧
      ∀ {r s} {A : Ens (Bits I) r} {B : Ens (Bits I) s}, Drawn E A → Drawn E B →
        Quantum.read A eye = Quantum.read B eye →
          ((∀ z ∈ T, Quantum.read A (effect (Physical.setting a z)) =
            Quantum.read B (effect (Physical.setting a z))) ↔ Physical.MarginalTables A B) := by
  obtain ⟨d,cost⟩ := cheaper c
  obtain ⟨T,len,ok⟩ := optimal_entries d
  exact ⟨mask d,T,fun _ => rfl,cost,len,ok⟩

assert_kernel_only complementary
assert_kernel_only quarter
end
end TetraStereo.Clar.Twin
