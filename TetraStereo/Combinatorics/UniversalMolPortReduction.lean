module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import TetraStereo.Combinatorics.UniversalMolPortTransfer

@[expose] public section

/-!
# Transfer a finite action bound to arbitrary reversible partial systems

The hypothesis only concerns two actions of a finite group on a fixed
population and counts on two samples. No alphabet or word length enters
the action bound. The transfer preserves the positive arity exactly.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

variable {A I : Type} [Fintype I] [DecidableEq I]

def Determines (I : Type) [DecidableEq I] (k : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (a c : G →* Equiv.Perm I) (s t : Finset I),
    (∀ gs : List G, gs.length ≤ k →
      Joint.hits s (Joint.fixes a) gs = Joint.hits t (Joint.fixes c) gs) →
    fixedCount a s = fixedCount c t

theorem reduce_on (p q : System A I) (k : ℕ) (pos : 0 < k) (s t : Finset I)
    (bound : ∀ (G : Type) [Group G] [Fintype G] (a c : G →* Equiv.Perm I),
      (∀ gs : List G, gs.length ≤ k →
        Joint.hits s (Joint.fixes a) gs = Joint.hits t (Joint.fixes c) gs) →
      fixedCount a s = fixedCount c t)
    (h : ∀ ws : List (Word A), ws.length ≤ k → trace p ws = trace q ws)
    (xs : List (Word A)) (l : living xs p = s) (r : living xs q = t) : trace p xs = trace q xs := by
  subst s t
  classical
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
  apply bound H
  intro gs short
  obtain ⟨d,u,v⟩ := domain_word xs p q
  rw [← encode_hits p xs d u a f b left gs,← encode_hits q xs d v c f b right gs]
  exact h _ (encode_length d f k pos gs short)

theorem reduce (p q : System A I) (k : ℕ) (pos : 0 < k) (bound : Determines I k)
    (h : ∀ ws : List (Word A), ws.length ≤ k → trace p ws = trace q ws)
    (xs : List (Word A)) : trace p xs = trace q xs :=
  reduce_on p q k pos _ _ (fun G _ _ a c => bound G a c _ _) h xs rfl rfl

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
