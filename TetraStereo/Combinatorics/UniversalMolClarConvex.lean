module

public import TetraStereo.Combinatorics.UniversalMolClarLattice
public import Mathlib.Data.Int.Init

@[expose] public section

/-! # Finite no-hole certificates for row-convex patches -/
namespace TetraStereo.Clar.Hex
open Finset
variable {B : Finset Point}

theorem along (u : ℤ → ℤ) (free : ℤ → Prop)
    (step : ∀ k, free k → free (k+1) → u k = u (k+1)) (a b : ℤ)
    (clear : ∀ k, min a b ≤ k → k ≤ max a b → free k) : u a = u b := by
  have go (x y : ℤ) (le : x ≤ y) (c : ∀ k, x ≤ k → k ≤ y → free k) : u x = u y := by
    induction y, le using Int.leInduction with
    | base => rfl
    | succ y le ih =>
      exact (ih (fun k hk hy => c k hk (by omega))).trans
        (step _ (c y le (by omega)) (c (y+1) (by omega) le_rfl))
  rcases le_total a b with h|h
  · exact go a b h (by simpa [min_eq_left h,max_eq_right h] using clear)
  · exact (go b a h (by simpa [min_eq_right h,max_eq_left h] using clear)).symm

def ConvexRows (B : Finset Point) :=
  ∀ p ∈ B, ∀ q ∈ B, p.2 = q.2 → p.1 < q.1 → east p ∈ B

theorem fill (h : ConvexRows B) {l x r y : ℤ} (a : (l,y) ∈ B) (b : (r,y) ∈ B)
    (m : l ≤ x) (n : x ≤ r) : (x,y) ∈ B := by
  induction x, m using Int.leInduction with
  | base => exact a
  | succ x le ih => exact h _ (ih (by omega)) _ b rfl (show x < r by omega)

/-- An empty site in a row can reach one side of a bounding rectangle.
Both sides connect to a single empty top row. -/
theorem outside_rows (h : ConvexRows B) (N : ℤ)
    (box : ∀ p ∈ B, -N < p.1 ∧ p.1 < N ∧ p.2 < N)
    (u : Point → ℤ) (same : ∀ r l, Neighbor l r → start r l ∉ B → finish r l ∉ B →
      u (start r l) = u (finish r l)) :
    ∀ p q, p ∉ B → q ∉ B → u p = u q := by
  have row (a b y : ℤ) (clear : ∀ k, min a b ≤ k → k ≤ max a b → (k,y) ∉ B) :
      u (a,y) = u (b,y) := by
    refine along (fun k => u (k,y)) (fun k => (k,y) ∉ B) ?_ a b clear
    intro k h₁ h₂
    have e := same (k+1,y) (north (k+1,y)) (.inr (.inr ⟨rfl,rfl⟩))
    simpa [west,h₁,h₂] using (show u (k+1,y) = u (k,y) by
      simpa [west] using e (by simpa using h₂) (by simpa [west] using h₁)).symm
  have col (x y : ℤ) (c : ∀ k, (x,k) ∉ B) : u (x,y) = u (x,N) := by
    refine along (fun k => u (x,k)) (fun k => (x,k) ∉ B) ?_ y N (fun k _ _ => c k)
    intro k h₁ h₂
    have e := same (x,k+1) (east (x,k+1)) (.inr (.inl ⟨rfl,rfl⟩))
    simpa [south] using e (by simpa [south] using h₁) (by simpa using h₂)
  have reach (x y : ℤ) (he : (x,y) ∉ B) : u (x,y) = u (N,N) := by
    by_cases left : ∃ l, (l,y) ∈ B ∧ l ≤ x
    · obtain ⟨l,h₁,h₂⟩ := left
      refine (row x N y ?_).trans (col _ _ ?_)
      · intro k lo hi hk
        have kn : k < N := (box _ hk).2.1
        exact he (fill h h₁ hk h₂ (by omega))
      · intro k hk
        exact lt_irrefl N (box _ hk).2.1
    · refine (row x (-N) y ?_).trans ((col _ _ ?_).trans (row (-N) N N ?_))
      · intro k lo hi hk
        have kn : -N < k := (box _ hk).1
        exact left ⟨k,hk,by omega⟩
      · intro k hk
        exact lt_irrefl (-N) (box _ hk).1
      · intro k _ _ hk
        exact lt_irrefl N (box _ hk).2.2
  exact fun p q hp hq => (reach p.1 p.2 hp).trans (reach q.1 q.2 hq).symm

assert_kernel_only outside_rows
end TetraStereo.Clar.Hex
