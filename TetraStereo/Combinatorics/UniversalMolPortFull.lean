module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import TetraStereo.Combinatorics.UniversalMolPortThreshold

@[expose] public section

/-!
# Transferring an all-state fixed-point criterion through total systems

Parity of the number of fixed states can depend on sampling an entire
orbit. We therefore give a route from agreement on the whole population
to reconstruction of partial systems. It avoids a parity assumption for
arbitrary samples.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

variable {I G A : Type} [Fintype I] [DecidableEq I]

def MatchThrough [Group G] (p q : G →* Equiv.Perm I) (k : ℕ) :=
  ∀ ws : List G, ws.length ≤ k →
    Joint.hits Finset.univ (Joint.fixes p) ws = Joint.hits Finset.univ (Joint.fixes q) ws

def SameMark [Group G] (p q : G →* Equiv.Perm I) :=
  fixedCount p Finset.univ = fixedCount q Finset.univ

def FullCriterion (I : Type) [Fintype I] [DecidableEq I] (k : ℕ) :=
  ∀ (G : Type) [Group G] [Fintype G] (p q : G →* Equiv.Perm I),
    MatchThrough p q k → SameMark p q

theorem MatchThrough.restrict [Group G] {p q : G →* Equiv.Perm I} {k : ℕ}
    (h : MatchThrough p q k) (K : Subgroup G) :
    MatchThrough (p.comp K.subtype) (q.comp K.subtype) k := by
  intro ws n
  have eq := h (ws.map K.subtype) (by simpa using n)
  simp only [Joint.hits,List.all_map] at eq
  exact eq

omit [DecidableEq I] in
theorem all_total (xs : List (Word A)) (f : A → Equiv.Perm I) :
    living xs (total f) = Finset.univ := by
  ext i
  rw [living_mem]
  exact ⟨fun _ => Finset.mem_univ i,fun _ w _ => ⟨_,run_total f w i⟩⟩

theorem FullCriterion.sufficient {k : ℕ} (bound : FullCriterion I k) (pos : 0 < k) :
    PartialSufficient I k := by
  apply TotalSufficient.to_partial _ pos
  intro B f g obs
  have ok (ws : List (Word B)) (n : ws.length ≤ k) :
      trace (total f) ws = trace (total g) ws := by
    rw [trace_total,trace_total,obs ws n]
  have allObs (ws : List (Word B)) : trace (total f) ws = trace (total g) ws :=
    reduce_on (total f) (total g) k pos Finset.univ Finset.univ bound ok ws
      (all_total ws f) (all_total ws g)
  obtain ⟨u,e⟩ := recover _ _ allObs
  exact ⟨u,fun a i => Option.some.inj (e (a,false) i)⟩

theorem PartialSufficient.bounded {k : ℕ} (bound : PartialSufficient I k)
    (p q : System A I) :
    (∀ ws, Joint.Short (Fintype.card I) k ws → trace p ws = trace q ws) ↔
      ∃ u : Equiv.Perm I, ∀ a i, (p.step a i).map u = q.step a (u i) := by
  refine ⟨fun h => bound A p q (shorten p q k h),?_⟩
  rintro ⟨u,e⟩ ws _
  exact trace_conjugate p q u e ws

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
