module

public import TetraStereo.Combinatorics.UniversalMolClarEarKey

@[expose] public section

/-! # Extending an old coloring to the four new sites -/
namespace TetraStereo.Clar.Ear
open Equiv Sum Columns Matching
open scoped Classical
noncomputable section
variable {I : Type*} {E : I → I → Prop} {u v : I} {A : Perm (More I)}

def shade (z : Bits I) (a b c d : Bool) : Bits (More I) :=
  Sum.elim (Sum.elim (fun j => z (.inl j)) (fun t => if t then c else a))
    (Sum.elim (fun i => z (.inr i)) (fun t => if t then d else b))

def zero (z : Bits I) (u : I) :=
  let x := z (.inr u)
  shade z (!x) (!x) x x
def two (z : Bits I) (u : I) :=
  let x := z (.inr u)
  shade z x (!x) (!x) x
def all (z : Bits I) (u : I) :=
  let x := z (.inr u)
  shade z x x x x

variable [Fintype I] (uv : E u v) (h : Allowed (extend E u v) A) (z : Bits I)

theorem same (t : changed A u = false) (a b c d : Bool) :
    fits A (shade z a b c d) ↔ fits (old uv h).val z ∧ a = b ∧ c = d := by
  have p (i) : A (.inl i) = .inl ((old uv h).val i) := by
    rw [local_rule h,t];simp; rfl
  obtain ⟨f,g⟩ := path h
  rw [t] at f g
  simp only [Bool.false_eq_true,ite_false] at g
  constructor
  · intro r
    exact ⟨fun i => by simpa [p,shade] using r (.inl i),
      by simpa [f,shade] using r (.inr false),by simpa [g,shade] using r (.inr true)⟩
  · rintro ⟨m,h₁,h₂⟩ (i|b')
    · simpa [p,shade] using m i
    cases b' <;> simp [f,g,shade,h₁,h₂]

theorem other (t : changed A u = true) (eq : z (.inr u) = z (.inl v)) (a b c d : Bool) :
    fits A (shade z a b c d) ↔ fits (old uv h).val z ∧
      a = z (.inr u) ∧ c = b ∧ z (.inl v) = d := by
  have p (i) (n : i ≠ u) : A (.inl i) = .inl ((old uv h).val i) := by
    rw [local_rule h,ite_eq_right (fun e => n e.2)]; rfl
  obtain ⟨f,g⟩ := path h
  rw [t] at f g
  rw [ite_eq_left rfl] at g
  have k := of_decide_eq_true t
  have w : (old uv h).val u = v := used t
  constructor
  · intro r
    refine ⟨?_,by simpa [k,shade] using r (.inl u),
      by simpa [f,shade] using r (.inr false),by simpa [g,shade] using r (.inr true)⟩
    intro i
    by_cases n : i = u
    · rw [n,w,eq]
    have s := r (.inl i)
    rw [p i n] at s
    exact s
  · rintro ⟨m,h₁,h₂,h₃⟩ (i|b')
    · by_cases n : i = u
      · rw [n,k];exact h₁
      rw [p _ n];exact m i
    cases b' <;> simp [f,g,shade,h₂,h₃]

theorem zero_spec : fits A (zero z u) ↔ fits (old uv h).val z ∧ changed A u = false := by
  cases t : changed A u with
  | false => simp [zero,same uv h z t]
  | true =>
    have k := of_decide_eq_true t
    refine ⟨fun e => ?_,by simp⟩
    have x := e (.inl u)
    simp [k,zero,shade] at x

theorem two_spec (eq : z (.inr u) = z (.inl v)) :
    fits A (two z u) ↔ fits (old uv h).val z ∧ changed A u = true := by
  cases t : changed A u with
  | false => simp [two,same uv h z t]
  | true => simp [two,other uv h z t eq,eq]

theorem all_spec (eq : z (.inr u) = z (.inl v)) :
    fits A (all z u) ↔ fits (old uv h).val z := by
  cases t : changed A u with
  | false => simp [all,same uv h z t]
  | true => simp [all,other uv h z t eq,eq]

assert_kernel_only zero_spec
assert_kernel_only two_spec
assert_kernel_only all_spec
end
end TetraStereo.Clar.Ear
