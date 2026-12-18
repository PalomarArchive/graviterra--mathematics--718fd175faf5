module

public import TetraStereo.Combinatorics.UniversalMolPortDoubling

@[expose] public section

/-!
# Universal reconstruction of finite systems of reversible moves

Theorem 1 of the Graviterra manuscript, 16 December 2026. Both systems
use one finite state type I, as obtained by labelling each population
by the same n indices. No finiteness assumption is made on the names A.
-/

namespace Graviterra.Reversible

variable {A I : Type}

/-- A name and direction act by a partial map. Flipping the direction
reverses exactly the defined transitions. -/
def HasInverses (f : A × Bool → I → Option I) : Prop :=
  ∀ a i j, f a i = some j ↔ f (a.1, !a.2) j = some i

/-- Read a signed word from left to right, propagating any failed step. -/
def endpoint (f : A × Bool → I → Option I) : List (A × Bool) → I → Option I
  | [], i => some i
  | a :: w, i => (f a i).bind (endpoint f w)

/-- Count starts for which every listed word returns. Each word starts
afresh at the same state. The empty list counts the entire population. -/
def returns [Fintype I] [DecidableEq I] (f : A × Bool → I → Option I)
    (ws : List (List (A × Bool))) : ℕ :=
  (Finset.univ.filter fun i => ws.all fun w => decide (endpoint f w i = some i)).card

/-- Chebyshev polynomial of the first kind, evaluated at x. -/
def chebyshev (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => x
  | n + 2 => 2 * x * chebyshev x (n + 1) - chebyshev x n

/-- The manuscript's sufficient bound B(b,r), evaluated over the rationals. -/
def capacity (b r : ℕ) : ℚ :=
  (b.factorial : ℚ) * ((1 + chebyshev (2 * (b : ℚ) + 3) r) / 2)

variable [Fintype I] [DecidableEq I]

open TetraStereo.Combinatorics.UniversalStereo.MolMirror

omit [Fintype I] [DecidableEq I] in
private theorem endpoint_eq (p : Port.System A I) (w : List (A × Bool)) (i : I) :
    endpoint p.step w i = Port.run p w i := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    rw [endpoint, Port.run, funext ih]

private theorem returns_eq (f : A × Bool → I → Option I) (hf : HasInverses f)
    (ws : List (List (A × Bool))) : returns f ws = Port.trace ⟨f,hf⟩ ws := by
  let p : Port.System A I := ⟨f,hf⟩
  change returns p.step ws = Port.trace p ws
  simp only [returns, Port.trace, Joint.hits, endpoint_eq]

private theorem recurrence_eq (x : ℚ) (r : ℕ) : chebyshev x r = Port.cheb r x := by
  induction r using Nat.twoStepInduction with
  | zero => rfl
  | one => exact (Port.cheb_one x).symm
  | more n h h' => rw [chebyshev, Port.cheb_step, h, h']

/-- Theorem 1. Under any of the three bounds, equality of the short
common-return counts is equivalent to one permutation intertwining every
signed move, including its domain of definition. -/
theorem reconstruction (f g : A × Bool → I → Option I)
    (hf : HasInverses f) (hg : HasInverses g) (k : ℕ) (hk : 0 < k)
    (bound : Fintype.card I < 2^(k+1) ∨
      (∃ b r : ℕ, b + r = k ∧ (Fintype.card I : ℚ) < capacity b r) ∨
      (k = 5 ∧ Fintype.card I ≤ 8597)) :
    (∀ ws : List (List (A × Bool)),
      (ws.length ≤ k ∧ ∀ w ∈ ws, w.length < 2 * (Fintype.card I)^2) →
        returns f ws = returns g ws) ↔
      ∃ u : Equiv.Perm I, ∀ a i, (f a i).map u = g a (u i) := by
  simp only [returns_eq f hf, returns_eq g hg]
  let p : Port.System A I := ⟨f, hf⟩
  let q : Port.System A I := ⟨g, hg⟩
  rcases bound with small | ⟨b, r, rfl, small⟩ | ⟨rfl, small⟩
  · exact Port.logarithmic_iff p q k hk small
  · rw [capacity, recurrence_eq] at small
    exact Port.hybrid_iff p q b r hk small
  · exact Port.five_bounded p q small

/-- The five-word case. The bound is on the number of words per test.
Agreement is required for all such tests. -/
theorem five_bounded (f g : A × Bool → I → Option I)
    (hf : HasInverses f) (hg : HasInverses g) (small : Fintype.card I ≤ 8597) :
    (∀ ws : List (List (A × Bool)),
      (ws.length ≤ 5 ∧ ∀ w ∈ ws, w.length < 2 * (Fintype.card I)^2) →
        returns f ws = returns g ws) ↔
      ∃ u : Equiv.Perm I, ∀ a i, (f a i).map u = g a (u i) := by
  exact reconstruction f g hf hg 5 (by decide) (.inr (.inr ⟨rfl, small⟩))

end Graviterra.Reversible
