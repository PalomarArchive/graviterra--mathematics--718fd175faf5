module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityFrame

@[expose] public section

/-! # The two alternating matchings on six spins -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section

abbrev Tri := Fin 3
abbrev Site := Sites Tri
abbrev Seed := Bool × Bool × Bool

def turn : Equiv.Perm Tri where
  toFun := ![1,2,0]
  invFun := ![2,0,1]
  left_inv := by decide
  right_inv := by decide

def step (s : Bool) : Equiv.Perm Tri := if s then turn else Equiv.refl _

def atBit (x : Seed) : Tri → Bool := ![x.1,x.2.1,x.2.2]

def seeds : Seed ≃ (Tri → Bool) where
  toFun := atBit
  invFun := fun f => (f 0,f 1,f 2)
  left_inv _ := rfl
  right_inv f := by funext i; fin_cases i <;> rfl

/-- In the Bell convention a seed is read at each end of its matched edge. -/
def pattern (s : Bool) (x : Seed) : Site → Bool :=
  Sum.elim (atBit x ∘ (step s).symm) (atBit x)

def isLeft : Site → Bool := Sum.elim (fun _ => true) (fun _ => false)

def joined (s : Bool) : Site → Site → Bool
  | .inl l,.inr r | .inr r,.inl l => l == step s r
  | _,_ => false

def adjacent (i j : Site) : Bool := joined false i j || joined true i j

theorem no_both (i j : Site) : joined false i j = true → joined true i j = false := by
  revert i j
  decide +kernel

theorem across (s : Bool) (i j : Site) : joined s i j = true → isLeft i ≠ isLeft j := by
  revert s i j
  decide +kernel

theorem valence (i : Site) : ∑ j, (if adjacent i j then (1:ℕ) else 0) = 2 := by
  revert i
  decide +kernel

theorem no_loop (i : Site) : adjacent i i = false := by
  revert i
  decide +kernel

theorem site_card : Fintype.card Site = 6 := by decide +kernel

def complete (i j : Site) (a b : Site → Bool) : Bool :=
  let ok k := decide (k = i) || decide (k = j) || (a k == b k)
  ok (.inl 0) && ok (.inl 1) && ok (.inl 2) &&
    ok (.inr 0) && ok (.inr 1) && ok (.inr 2)

theorem complete_iff (i j : Site) (a b : Site → Bool) : complete i j a b = true ↔
    ∀ k, k ≠ i → k ≠ j → a k = b k := by
  simp only [complete,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro h k a' b'
    have p : (k = i ∨ k = j) ∨ a k = b k := by
      cases k with
      | inl l =>
        fin_cases l
        · exact h.1.1.1.1.1
        · exact h.1.1.1.1.2
        exact h.1.1.1.2
      | inr r =>
        fin_cases r
        · exact h.1.1.2
        · exact h.1.2
        exact h.2
    exact p.resolve_left (fun t => t.elim a' b')
  intro h
  have p (k : Site) : (k = i ∨ k = j) ∨ a k = b k := by specialize h k; tauto
  exact ⟨⟨⟨⟨⟨p _,p _⟩,p _⟩,p _⟩,p _⟩,p _⟩

assert_kernel_only complete_iff

end
end TetraStereo.Clar.Affinity
