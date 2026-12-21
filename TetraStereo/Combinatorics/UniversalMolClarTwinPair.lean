module

public import TetraStereo.Combinatorics.UniversalMolClarTwinToggle

@[expose] public section

/-! # Separating a computational northern edge -/
namespace TetraStereo.Clar.Twin
open Finset Oblique Columns Hex
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E}
  {S : Finset (Double E)} {v u a b : I} {d e : Double E} {g : Gate} {A : Double E → ℂ}

/-- A doubled edge occupies both its endpoints. -/
theorem pair_toggle (h : ∀ d ∈ S, count d v a = 2) :
    Legal c S (· = v) (· = a) := by
  have lev (d) (hd : d ∈ S) (i j) (key : i = v ∨ j = a) :
      count d i j = if i = v ∧ j = a then 2 else 0 := by
    rcases key with rfl|rfl
    · by_cases f : j = a
      · subst j; simpa using h d hd
      simp [row_sat (h d hd) j f,f]
    by_cases f : i = v
    · subst i; simpa using h d hd
    simp [col_sat (h d hd) i f,f]
  constructor
  · rintro i j ⟨d,hd,e,he,n⟩
    exact not_or.mp fun key => n ((lev _ hd _ _ key).trans (lev _ he _ _ key).symm)
  intro d hd i j p _
  constructor
  · rintro rfl
    exact by_contra fun ne => p (row_sat (h d hd) j ne)
  rintro rfl
  exact by_contra fun ne => p (col_sat (h d hd) i ne)

theorem Front.still (k : Front c S v u a b) {T : Finset (Double E)}
    (sub : T ⊆ S) (fixed : ∀ d ∈ T, ∀ e ∈ T, count d v b = count e v b)
    {i j} (move : Changes T i j) : i ≠ v ∧ j ≠ b := by
  obtain ⟨d,hd,e,he,ne⟩ := move
  have eq := fixed d hd e he
  constructor
  · rintro rfl
    exact ne (k.fixed_row (sub hd) (sub he) eq j)
  rintro rfl
  exact ne (k.fixed_col (sub hd) (sub he) eq i)

theorem Front.no_north (k : Front c S v u a b) (z : Stripe.tag c b = true)
    (h : Vanishes g c A S) :
    Vanishes g c A (S.filter fun d => count d v b = 0) := by
  have law : Legal c (S.filter fun d => count d v b = 0) (· = v) (fun _ => False) := by
    constructor
    · intro i j t
      refine ⟨(k.still (filter_subset _ S) ?_ t).1,not_false⟩
      exact fun d hd e he => (mem_filter.mp hd).2.trans (mem_filter.mp he).2.symm
    intro d hd i j pos eq
    refine iff_false_intro fun f => ?_
    subst i
    have vb : E v b := k.moves.edge balanced.valid
    have pb : (c.L b).2 = (c.R v).2 + 1 := by rw [k.top];rfl
    have same := Stripe.unique_north c v vb (balanced.valid _ _ _ pos) pb (z.trans eq.symm)
    subst j
    exact pos (mem_filter.mp hd).2
  apply law.extend (fun z => z (.inr v) ≠ z (.inl b))
  · intro x
    by_cases e : x (.inr v) = x (.inl b)
    · exact .inr (by simp [toggle,e])
    exact .inl e
  intro x ne
  exact h.restrict fun d _ pos => raw_zero g x z ne pos

theorem Front.two_north (k : Front c S v u a b) (z : Stripe.tag c b = true)
    (h : Vanishes g c A S) (two : ∃ d ∈ S, count d v b = 2) :
    Vanishes g c A (S.filter fun d => count d v b = 2) := by
  obtain ⟨e,he,tw⟩ := two
  apply (pair_toggle (fun d hd => (mem_filter.mp hd).2 : ∀ d ∈
    S.filter (fun d => count d v b = 2), count d v b = 2)).extend
      (fun z => z (.inr u) ≠ z (.inl b))
  · intro x
    by_cases l : x (.inr u) = x (.inl b)
    · exact .inr (by simp [toggle,Ne.symm k.vu,l])
    exact .inl l
  intro x ne
  apply h.restrict
  intro d hd bad
  apply raw_zero g x z ne
  have add := k.col_join hd he
  have := low d v b
  omega

assert_kernel_only Front.no_north
assert_kernel_only Front.two_north
end
end TetraStereo.Clar.Twin
