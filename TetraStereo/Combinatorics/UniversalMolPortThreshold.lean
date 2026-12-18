module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import TetraStereo.Combinatorics.UniversalMolPortSharp
public import TetraStereo.Combinatorics.UniversalMolPortReduction

@[expose] public section

/-!
# Exact transfer of positive arity thresholds

The state type is fixed and the alphabet is arbitrary. For each family
of partial words, their paired extensions act on the surviving starts.
Replacing the action outside those starts by the identity adds the
same fixed population on the two sides. Thus any positive arity bound
for permutation systems also works for reversible partial systems.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

variable {A I G : Type}

/-- Surviving every generated word is invariant under each extension:
first follow its representing word, then any other generated word. -/
theorem Alive.invariant {xs : List (Word A)} {p : System A I} {i : I}
    (live : Alive xs p i) {w : Word A} (b : Built xs w) {σ : Equiv.Perm I}
    (e : Extends p w σ) : Alive xs p (σ i) := by
  intro v bv
  obtain ⟨j,h⟩ := live w b
  obtain ⟨k,hk⟩ := live (w++v) (.append b bv)
  rw [run_append,h] at hk
  rw [e i j h]
  exact ⟨k,hk⟩

section Padding

variable [Group G] [DecidableEq I] (a : G →* Equiv.Perm I)
    (s : Finset I) (sa : ∀ g i, i ∈ s → a g i ∈ s)

private def pad (preserve : ∀ g i, i ∈ s → a g i ∈ s) (g : G) : Equiv.Perm I where
  toFun i := if i ∈ s then a g i else i
  invFun i := if i ∈ s then a g⁻¹ i else i
  left_inv i := by
    dsimp only
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi,ite_eq_left (preserve g i hi),map_inv]
      exact (a g).symm_apply_apply i
    rw [ite_eq_right hi,ite_eq_right hi]
  right_inv i := by
    dsimp only
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi,ite_eq_left (preserve g⁻¹ i hi),map_inv]
      exact (a g).apply_symm_apply i
    rw [ite_eq_right hi,ite_eq_right hi]

private def factor (g : G × Bool) := if g.2 then g.1⁻¹ else g.1

private def evaluate : Word G → G
  | [] => 1
  | g::w => evaluate w * factor g

private theorem run_pad (w : Word G) (i : I) :
    Joint.run (pad a s sa) w i = if i ∈ s then a (evaluate w) i else i := by
  induction w generalizing i with
  | nil => simp [Joint.run,evaluate]
  | cons g w ih =>
    have step : Joint.step (pad a s sa) g i = if i ∈ s then a (factor g) i else i := by
      rcases g with ⟨g,_|_⟩ <;> rfl
    rw [Joint.run,Equiv.trans_apply,step,ih]
    by_cases hi : i ∈ s
    · simp only [ite_eq_left hi,ite_eq_left (sa _ i hi),evaluate,map_mul,Equiv.Perm.mul_apply]
    simp [hi]

variable [Fintype I]

private theorem pad_count (P Q : I → Prop) [DecidablePred P] [DecidablePred Q]
    (agree : ∀ i, P i ↔ (i ∈ s → Q i)) :
    (Finset.univ.filter P).card = (s.filter Q).card + (Fintype.card I - s.card) := by
  let t := Finset.univ.filter P
  have left : t.filter (fun i => i ∈ s) = s.filter Q := by
    ext i
    by_cases hi : i ∈ s <;> simp [t,agree,hi]
  have right : t.filter (fun i => i ∉ s) = sᶜ := by
    ext i
    by_cases hi : i ∈ s <;> simp [t,agree,hi]
  have c := Finset.card_filter_add_card_filter_not (s:=t) (fun i => i ∈ s)
  rw [left,right,Finset.card_compl] at c
  exact c.symm

private theorem trace_pad (ws : List (Word G)) :
    Joint.trace (pad a s sa) ws =
      Joint.hits s (Joint.fixes a) (ws.map evaluate) + (Fintype.card I - s.card) := by
  apply pad_count
  intro i
  by_cases hi : i ∈ s <;> simp [List.all_eq_true,Joint.fixes,run_pad,hi]

open scoped Classical in
private noncomputable def globalFixed (f : G → Equiv.Perm I) :=
  (Finset.univ.filter (fun i => ∀ g, f g i = i)).card

private theorem fixed_pad :
    globalFixed (pad a s sa) = fixedCount a s + (Fintype.card I - s.card) := by
  classical
  apply pad_count
  intro i
  by_cases hi : i ∈ s <;> simp [pad,hi]

end Padding

/-- Universal sufficiency for the chosen population, over all alphabets. -/
def PartialSufficient (I : Type) [Fintype I] [DecidableEq I] (k : ℕ) : Prop :=
  ∀ (A : Type) (p q : System A I),
    (∀ ws : List (Word A), ws.length ≤ k → trace p ws = trace q ws) →
    ∃ u : Equiv.Perm I, ∀ a i, (p.step a i).map u = q.step a (u i)

def TotalSufficient (I : Type) [Fintype I] [DecidableEq I] (k : ℕ) : Prop :=
  ∀ (A : Type) (f g : A → Equiv.Perm I),
    (∀ ws : List (Word A), ws.length ≤ k → Joint.trace f ws = Joint.trace g ws) →
    ∃ u : Equiv.Perm I, ∀ a i, u (f a i) = g a (u i)

variable [Fintype I] [DecidableEq I] {k : ℕ}

/-- Only invariant samples are needed. Their complements become fixed
points, and the empty test measures their common size. -/
theorem TotalSufficient.on_invariant (bound : TotalSufficient I k)
    [Group G] (a c : G →* Equiv.Perm I) (s t : Finset I)
    (sa : ∀ g i, i ∈ s → a g i ∈ s) (tc : ∀ g i, i ∈ t → c g i ∈ t)
    (h : ∀ gs : List G, gs.length ≤ k →
      Joint.hits s (Joint.fixes a) gs = Joint.hits t (Joint.fixes c) gs) :
    fixedCount a s = fixedCount c t := by
  classical
  have sizes : s.card = t.card := by simpa using h [] (Nat.zero_le _)
  have tests (ws : List (Word G)) (n : ws.length ≤ k) :
      Joint.trace (pad a s sa) ws = Joint.trace (pad c t tc) ws := by
    rw [trace_pad,trace_pad,sizes,h _ (by simpa using n)]
  obtain ⟨u,e⟩ := bound G (pad a s sa) (pad c t tc) tests
  have fixed : globalFixed (pad a s sa) = globalFixed (pad c t tc) := by
    apply Finset.card_bijective u u.bijective
    intro i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,← e,Equiv.apply_eq_iff_eq]
  rw [fixed_pad,fixed_pad,sizes] at fixed
  exact Nat.add_right_cancel fixed

theorem TotalSufficient.to_partial (bound : TotalSufficient I k) (pos : 0 < k) :
    PartialSufficient I k := by
  classical
  intro A p q h
  apply recover
  intro xs
  let H := paired p q xs
  let a : H →* Equiv.Perm I := (MonoidHom.fst _ _).comp H.subtype
  let c : H →* Equiv.Perm I := (MonoidHom.snd _ _).comp H.subtype
  have get (g : H) : ∃ w, Built xs w ∧ Extends p w (a g) ∧ Extends q w (c g) := g.property
  choose f b left right using get
  have base (w : Word A) (hw : w ∈ xs) : ∃ g, Extends p w (a g) ∧ Extends q w (c g) := by
    obtain ⟨σ,e⟩ := extend_word p w
    obtain ⟨τ,z⟩ := extend_word q w
    exact ⟨⟨(σ,τ),w,.base w hw,e,z⟩,e,z⟩
  choose lift lp lq using base
  rw [trace_fixed p xs a (fun g => ⟨f g,b g,left g⟩) (fun w m => ⟨_,lp w m⟩),
      trace_fixed q xs c (fun g => ⟨f g,b g,right g⟩) (fun w m => ⟨_,lq w m⟩)]
  apply bound.on_invariant
  · intro g i hi
    rw [living_mem] at hi ⊢
    exact hi.invariant (b g) (left g)
  · intro g i hi
    rw [living_mem] at hi ⊢
    exact hi.invariant (b g) (right g)
  intro gs short
  obtain ⟨d,u,v⟩ := domain_word xs p q
  rw [← encode_hits p xs d u a f b left gs,← encode_hits q xs d v c f b right gs]
  exact h _ (encode_length d f k pos gs short)

theorem PartialSufficient.to_total (bound : PartialSufficient I k) :
    TotalSufficient I k := by
  intro A f g h
  obtain ⟨u,e⟩ := bound A (total f) (total g) (fun ws n => by
    rw [trace_total,trace_total]; exact h ws n)
  refine ⟨u,fun a i => ?_⟩
  exact Option.some.inj (e (a,false) i)

/-- Corollary 4. Allowing blocked moves preserves every positive
universal arity threshold at exactly the same state count. -/
theorem threshold (I : Type) [Fintype I] [DecidableEq I] (k : ℕ) (pos : 0 < k) :
    PartialSufficient I k ↔ TotalSufficient I k :=
  ⟨PartialSufficient.to_total,fun h => h.to_partial pos⟩

/-- The same transfer holds with the finite word length bound imposed
on both sides. Long domain tests are used only after length extension. -/
theorem threshold_short (I : Type) [Fintype I] [DecidableEq I] (k : ℕ) (pos : 0 < k) :
    (∀ (A : Type) (p q : System A I),
      (∀ ws, Joint.Short (Fintype.card I) k ws → trace p ws = trace q ws) →
      ∃ u : Equiv.Perm I, ∀ a i, (p.step a i).map u = q.step a (u i)) ↔
    (∀ (A : Type) (f g : A → Equiv.Perm I),
      (∀ ws, Joint.Short (Fintype.card I) k ws → Joint.trace f ws = Joint.trace g ws) →
      ∃ u : Equiv.Perm I, ∀ a i, u (f a i) = g a (u i)) := by
  constructor
  · intro h A f g agree
    obtain ⟨u,e⟩ := h A (total f) (total g) (fun ws n => by
      rw [trace_total,trace_total]; exact agree ws n)
    exact ⟨u,fun a i => Option.some.inj (e (a,false) i)⟩
  intro h A p q agree
  have bound : TotalSufficient I k := fun B f g obs => h B f g fun ws n => obs ws n.1
  exact (bound.to_partial pos) A p q (shorten p q k agree)

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
