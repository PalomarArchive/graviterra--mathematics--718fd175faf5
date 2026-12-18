module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import TetraStereo.Combinatorics.UniversalMolPortCheb
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Separating points fixed by the entire group from proper stabilizers

The first b factors vanish at indices 2 through b+1. For the remaining
indices the Chebyshev argument lies in the closed unit interval. At index
one the absolute value grows by both a factorial and a Chebyshev factor.
All estimates and evaluations are rational.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

def factors (b : ℕ) (x : ℚ) :=
  ∏ i ∈ Finset.range b, (1 - ((i : ℚ)+2)*x)

def sieve (b r : ℕ) (x : ℚ) : ℚ :=
  factors b x * ((1 + cheb r (2*((b : ℚ)+2)*x-1))/2)

def capacity (b r : ℕ) : ℚ :=
  (b.factorial : ℚ) * ((1 + cheb r (2*(b : ℚ)+3))/2)

private theorem factors_succ (b : ℕ) (x : ℚ) :
    factors (b+1) x = factors b x * (1 - ((b : ℚ)+2)*x) := by
  rw [factors,Finset.prod_range_succ]
  rfl

theorem sieve_zero (b r d : ℕ) (hd : 1 < d) (small : d ≤ b+1) :
    sieve b r (d : ℚ)⁻¹ = 0 := by
  have pos : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
  have sub : ((d-2 : ℕ) : ℚ) + 2 = d := by exact_mod_cast (show d-2+2 = d by omega)
  unfold sieve factors
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr (show d-2 < b by omega))
    (by rw [sub, mul_inv_cancel₀ pos.ne', sub_self]), zero_mul]

theorem sieve_bounds (b r d : ℕ) (hd : 1 < d) :
    0 ≤ sieve b r (d : ℚ)⁻¹ ∧ sieve b r (d : ℚ)⁻¹ ≤ 1 := by
  by_cases small : d ≤ b+1
  · rw [sieve_zero b r d hd small]
    exact ⟨le_rfl,zero_le_one⟩
  have pos : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
  have place (i : ℕ) (h : i ≤ b) : ((i : ℚ)+2)*(d : ℚ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one pos]
    exact_mod_cast (show i+2 ≤ d by omega)
  have low (i : ℕ) (hi : i ∈ Finset.range b) :
      0 ≤ 1 - ((i : ℚ)+2)*(d : ℚ)⁻¹ :=
    sub_nonneg.mpr (place i (Finset.mem_range.mp hi).le)
  have base : 0 ≤ factors b (d : ℚ)⁻¹ := Finset.prod_nonneg low
  have inverse : 0 ≤ (d : ℚ)⁻¹ := inv_nonneg.mpr pos.le
  have top : factors b (d : ℚ)⁻¹ ≤ 1 :=
    Finset.prod_le_one₀ low (fun i _ => sub_le_self _ (by positivity))
  have y := cheb_bounds r (2*((b : ℚ)+2)*(d : ℚ)⁻¹-1)
    (by have a : 0 ≤ 2*((b : ℚ)+2)*(d : ℚ)⁻¹ := by positivity
        linarith only [a]) (by linarith only [place b le_rfl])
  have nn : 0 ≤ (1 + cheb r (2*((b : ℚ)+2)*(d : ℚ)⁻¹-1))/2 := by linarith only [y.1]
  exact ⟨mul_nonneg base nn, (mul_le_of_le_one_left nn top).trans (by linarith only [y.2])⟩

private theorem factors_one (b : ℕ) : |factors b 1| = (b.factorial : ℚ) := by
  induction b with
  | zero => simp [factors]
  | succ b ih =>
    have h : (0:ℚ) ≤ b := by positivity
    rw [factors_succ,abs_mul,ih,abs_of_nonpos (by linarith only [h]),Nat.factorial_succ]
    push_cast
    ring

theorem sieve_one (b r : ℕ) : |sieve b r 1| = capacity b r := by
  have x : 2*((b : ℚ)+2)*1-1 = 2*(b:ℚ)+3 := by ring
  have n : (0:ℚ) ≤ b := by positivity
  have h := cheb_large r (2*(b:ℚ)+3) (by linarith only [n])
  rw [sieve,x,abs_mul,factors_one,abs_of_nonneg (by linarith only [h])]
  rfl

section
variable {I : Type} {s t : Finset I} {f g : I → ℚ} {P Q : ℚ → ℚ} {n : ℕ}

/-- Moment orders still available after multiplying by a common function. -/
private def Match (s t : Finset I) (f g : I → ℚ) (n : ℕ) (P : ℚ → ℚ) : Prop :=
  ∀ j, j ≤ n →
    ∑ i ∈ s, (f i)^j * P (f i) = ∑ i ∈ t, (g i)^j * P (g i)

private theorem Match.affine (h : Match s t f g (n+1) P) (a c : ℚ) :
    Match s t f g n (fun x => P x * (a*x+c)) := by
  intro j hj
  have expand (u : Finset I) (z : I → ℚ) :
      ∑ i ∈ u, (z i)^j * (P (z i) * (a*z i+c)) =
        a * (∑ i ∈ u, (z i)^(j+1) * P (z i)) + c * ∑ i ∈ u, (z i)^j * P (z i) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [expand,expand,h (j+1) (by omega),h j (by omega)]

private theorem Match.sub (h : Match s t f g n P) (k : Match s t f g n Q) :
    Match s t f g n (fun x => P x - Q x) := by
  intro j hj
  simp only [mul_sub, Finset.sum_sub_distrib, h j hj, k j hj]

private theorem Match.roots (b : ℕ)
    (h : ∀ j, j ≤ b+n → ∑ i ∈ s, (f i)^j = ∑ i ∈ t, (g i)^j) :
    Match s t f g n (factors b) := by
  induction b generalizing n with
  | zero =>
    intro j hj
    simpa [factors] using h j (by omega)
  | succ b ih =>
    have a := ih (n := n+1) (fun j hj => h j (by omega))
    have eq : factors (b+1) = fun x => factors b x * (-((b : ℚ)+2)*x+1) := by
      funext x
      rw [factors_succ]
      ring
    rw [eq]
    exact a.affine _ _

private theorem Match.boost (r : ℕ) (a : ℚ) (h : Match s t f g (r+n) P) :
    Match s t f g n (fun x => P x * cheb r (a*x-1)) := by
  induction r using Nat.twoStepInduction generalizing n with
  | zero => simpa using h
  | one =>
    have m : Match s t f g (n+1) P := by rwa [add_comm]
    simpa only [cheb_one, sub_eq_add_neg] using m.affine a (-1)
  | more r ih₀ ih₁ =>
    have prev := ih₀ (n := n) (fun j hj => h j (by omega))
    have curr := ih₁ (n := n+1) (fun j hj => h j (by omega))
    have eq : (fun x => P x * cheb (r+2) (a*x-1)) =
        (fun x => P x * cheb (r+1) (a*x-1) * (2*a*x + (-2)) - P x * cheb r (a*x-1)) := by
      funext x
      rw [cheb_step]
      ring
    rw [eq]
    exact (curr.affine (2*a) (-2)).sub prev

theorem sieve_sum (s t : Finset I) (f g : I → ℚ) (b r : ℕ)
    (h : ∀ j : ℕ, j ≤ b+r → ∑ i ∈ s, (f i)^j = ∑ i ∈ t, (g i)^j) :
    ∑ i ∈ s, sieve b r (f i) = ∑ i ∈ t, sieve b r (g i) := by
  have m := Match.roots (s := s) (t := t) (f := f) (g := g) (n := r) b h
  have x := m 0 (Nat.zero_le _)
  have y := Match.boost (n := 0) r (2*((b:ℚ)+2)) m 0 le_rfl
  simp only [pow_zero, one_mul] at x y
  have part (u : ℚ) : sieve b r u =
      (factors b u + factors b u * cheb r (2*((b:ℚ)+2)*u-1)) * 2⁻¹ := by
    unfold sieve
    ring
  simp only [part, ← Finset.sum_mul, Finset.sum_add_distrib, x, y]

end
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
