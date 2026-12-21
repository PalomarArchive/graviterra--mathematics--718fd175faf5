module

public import TetraStereo.Combinatorics.UniversalMolClarSupportAxes
public import TetraStereo.Combinatorics.UniversalMolClarSignals

@[expose] public section

/-! # The support theorem applies to every honeycomb chart

The chart need not be solid. A supporting line of slope minus one in
the integer coordinates, with different offsets for the two sublattices,
finds a site of degree at most two in every induced subgraph.
-/
namespace TetraStereo.Clar.Support
open Finset Equiv Matching
open scoped Classical
noncomputable section
variable {I : Type*} {E : I → I → Prop}

def graph (E : I → I → Prop) : Sites I → Sites I → Prop
  | .inl l, .inr r => E r l
  | .inr r, .inl l => E r l
  | _, _ => False

def height (c : Chart E) : Sites I → ℤ
  | .inl l => 3*((c.L l).1+(c.L l).2)
  | .inr r => 3*((c.R r).1+(c.R r).2)+1

def options (c : Chart E) : Sites I → Finset Point
  | .inl l => {((c.L l).1-1,(c.L l).2),((c.L l).1,(c.L l).2-1)}
  | .inr r => {c.R r}

theorem choices (c : Chart E) (i : Sites I) : (options c i).card ≤ 2 := by
  cases i with
  | inl => exact card_le_two
  | inr => simp [options]

theorem among (c : Chart E) {i j : Sites I} (e : graph E i j) (m : height c j ≤ height c i) :
    Sum.elim c.L c.R j ∈ options c i := by
  cases i <;> cases j <;> simp [graph] at e
  · have n := c.near _ _ e
    simp [options,Prod.ext_iff]
    simp only [height] at m
    unfold Neighbor at n
    omega
  · have n := c.near _ _ e
    simp [options,Prod.ext_iff]
    simp only [height] at m
    unfold Neighbor at n
    omega

theorem chart_two (c : Chart E) : TwoDegenerate (graph E) := by
  intro S ne
  obtain ⟨i,hi,m⟩ := S.exists_max_image (height c) ne
  refine ⟨i,hi,(card_le_card_of_injOn (Sum.elim c.L c.R) ?_ ?_).trans (choices c i)⟩
  · intro j hj
    obtain ⟨t,e⟩ := mem_neighbours.mp hj
    exact among c e.2.1 (m j t)
  · intro j hj k hk eq
    have ej := (mem_neighbours.mp hj).2.2.1
    have ek := (mem_neighbours.mp hk).2.2.1
    cases i <;> cases j <;> cases k <;> simp [graph] at ej ek eq ⊢
    all_goals first | exact c.li eq | exact c.ri eq

def partners (P : Perm I) : Sites I → Sites I
  | .inr r => .inl (P r)
  | .inl l => .inr (P.symm l)

variable [Fintype I]

theorem partners_cover (P : Drawing E) : Covers (graph E) univ (partners P.val) := by
  intro i _
  cases i with
  | inl l =>
    have t := P.property (P.val.symm l)
    rw [apply_symm_apply] at t
    simp [partners,Link,graph,t]
  | inr r => simp [partners,Link,graph,P.property r]

theorem as_drawing {p : Sites I → Sites I} (h : Covers (graph E) univ p) :
    ∃ P : Drawing E, p = partners P.val := by
  have left (r) : ∃ l, p (.inr r) = .inl l ∧ E r l := by
    have t := (h (.inr r) (mem_univ _)).2.1.2.1
    cases e : p (.inr r) with
    | inl l => exact ⟨l,rfl,by rw [e] at t;exact t⟩
    | inr => simp [e,graph] at t
  have right (l) : ∃ r, p (.inl l) = .inr r := by
    have t := (h (.inl l) (mem_univ _)).2.1.2.1
    cases e : p (.inl l) with
    | inr r => exact ⟨r,rfl⟩
    | inl => simp [e,graph] at t
  choose l hl el using left
  choose r hr using right
  have rl : Function.LeftInverse r l := by
    intro j
    have t := (h (.inr j) (mem_univ _)).2.2
    rw [hl,hr] at t
    exact Sum.inr.inj t
  have lr : Function.RightInverse r l := by
    intro j
    have t := (h (.inl j) (mem_univ _)).2.2
    rw [hr,hl] at t
    exact Sum.inl.inj t
  refine ⟨⟨⟨l,r,rl,lr⟩,el⟩,?_⟩
  funext j
  cases j with
  | inl k => exact hr k
  | inr k => exact hl k

variable [DecidableEq I]

theorem chart_support (c : Chart E) (f : Bits I → ℂ) :
    f ∈ span (graph E) univ ↔ Invariant f ∧ Supported (graph E) univ f :=
  singlet_support (chart_two c)

assert_kernel_only chart_two
assert_kernel_only as_drawing
assert_kernel_only chart_support
end
end TetraStereo.Clar.Support
