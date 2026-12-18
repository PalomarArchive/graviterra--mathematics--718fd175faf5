module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# A finite order bound for arbitrary tests with two outcomes

Count the samples passing all tests in a list. Agreement of those counts
through order k forces agreement at every order when the sample size is
less than 2^k. No finite enumeration of the set of tests is needed.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Joint

variable {I J W : Type*}

def hits (s : Finset I) (a : W → I → Bool) (ws : List W) : ℕ :=
  (s.filter fun i => ws.all fun w => a w i).card

@[simp] theorem hits_nil (s : Finset I) (a : W → I → Bool) :
    hits s a [] = s.card := by simp [hits]

theorem hits_cons (s : Finset I) (a : W → I → Bool) (w : W) (ws : List W) :
    hits s a (w :: ws) = hits (s.filter (a w ·)) a ws := by
  simp [hits,Finset.filter_filter]

theorem hits_split (s : Finset I) (a : W → I → Bool) (w : W) (ws : List W) :
    hits s a (w :: ws) + hits (s.filter fun i => ¬ a w i = true) a ws = hits s a ws := by
  rw [hits_cons]
  unfold hits
  rw [Finset.filter_comm (fun i => a w i = true),
    Finset.filter_comm (fun i => ¬ a w i = true),Finset.card_filter_add_card_filter_not]

/-- The two populations may even use different index types. In the
negative branch we extend the count of failures, then subtract from
the already extended count on the shorter list. -/
theorem extend (s : Finset I) (t : Finset J) (a : W → I → Bool) (b : W → J → Bool)
    (k : ℕ) (small : s.card < 2^k)
    (h : ∀ ws : List W, ws.length ≤ k → hits s a ws = hits t b ws) :
    ∀ ws, hits s a ws = hits t b ws := by
  induction k generalizing s t with
  | zero =>
    have e := h [] (by simp)
    rw [hits_nil,hits_nil] at e
    rw [Nat.pow_zero] at small
    have es := Finset.card_eq_zero.mp (show s.card = 0 by omega)
    have et := Finset.card_eq_zero.mp (show t.card = 0 by omega)
    simp [es,et,hits]
  | succ k ih =>
    intro ws
    induction ws with
    | nil => exact h [] (by simp)
    | cons w ws shorter =>
      by_cases pos : (s.filter fun i => a w i = true).card < 2^k
      · rw [hits_cons,hits_cons]
        apply ih _ _ pos _ ws
        intro xs hx
        rw [← hits_cons,← hits_cons]
        exact h (w :: xs) (Nat.succ_le_succ hx)
      have neg : (s.filter fun i => ¬ a w i = true).card < 2^k := by
        have sum := Finset.card_filter_add_card_filter_not (s := s) (fun i => a w i = true)
        rw [Nat.pow_succ] at small
        omega
      have fail : ∀ xs : List W, xs.length ≤ k →
          hits (s.filter fun i => ¬ a w i = true) a xs =
          hits (t.filter fun i => ¬ b w i = true) b xs := by
        intro xs hx
        have e := hits_split s a w xs
        rw [h (w :: xs) (Nat.succ_le_succ hx),h xs (Nat.le_succ_of_le hx)] at e
        exact Nat.add_left_cancel (e.trans (hits_split t b w xs).symm)
      have e := hits_split s a w ws
      rw [ih _ _ neg fail ws,shorter] at e
      exact Nat.add_right_cancel (e.trans (hits_split t b w ws).symm)

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Joint
