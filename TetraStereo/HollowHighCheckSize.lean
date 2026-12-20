module

public import TetraStereo.HollowIntegralTail

@[expose] public section

/-! Numerical consequences of the marked moment bound. The symbol D denotes
the effective denominator max(G,W), with G the current Sylvester product. -/
namespace Hollow.HighCheck

def Floor (G : ℕ) (D : ℝ) (j : ℕ) (v : ℝ) : Prop :=
  (f G (j-1) : ℝ)^2 * D^(j-1) ≤ (j.factorial : ℝ)*v*((G : ℝ)^2)^j

variable {G : ℕ} {D V : ℝ}

theorem growth (G n : ℕ) : G^(2^n) ≤ f G n := by
  induction n with
  | zero => simp [f]
  | succ n ih =>
    rw [pow_succ 2, pow_mul, f, pow_two]
    exact Nat.mul_le_mul ih (by omega)

theorem pair (g : 6 ≤ G) (gd : (G:ℝ) ≤ D) (q : Floor G D 2 V) :
    (D+1)^2 ≤ 2*D*V := by
  have gl : (6:ℝ) ≤ G := by exact_mod_cast g
  have gp : (0:ℝ) < G := by linarith
  have dp : 0 < D := by linarith
  have a : (D+1)*(G:ℝ)^2 ≤ D*(G*(G+1:ℝ)) := by
    linarith only [mul_le_mul_of_nonneg_right gd gp.le]
  unfold Floor at q
  norm_num [f,Nat.factorial] at q
  apply (mul_le_mul_iff_left₀ (pow_pos gp 4)).mp
  linarith only [mul_le_mul_of_nonneg_right q dp.le,
    pow_le_pow_left₀ (by positivity) a 2]

theorem triple (g : 6 ≤ G) (gd : (G:ℝ) ≤ D) (dg : 3*D ≤ (G:ℝ)^2)
    (q : Floor G D 3 V) : 11*D^2 ≤ V ∧ D^3 ≤ 2*V := by
  have gl : (6:ℝ) ≤ G := by exact_mod_cast g
  have gp : (0:ℝ) < G := by linarith
  have dp : 0 < D := by linarith
  have a : 49/6*(G:ℝ)^3 ≤ (f G 2 : ℝ) := by
    norm_num [f]
    linarith only [gp,sq_nonneg (G:ℝ),
      mul_nonneg (sq_nonneg (G:ℝ))
        (mul_nonneg (sub_nonneg.mpr gl) (show 0 ≤ (G:ℝ)-1/6 by linarith))]
  have b : (G:ℝ)^4 ≤ f G 2 := by exact_mod_cast growth G 2
  change (f G 2 : ℝ)^2 * D^2 ≤ ((3:ℕ).factorial : ℝ)*V*((G:ℝ)^2)^3 at q
  norm_num [Nat.factorial] at q
  constructor
  · apply (mul_le_mul_iff_left₀ (pow_pos gp 6)).mp
    linarith only [q,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) a 2)
      (sq_nonneg D),mul_nonneg (sq_nonneg D) (pow_nonneg gp.le 6)]
  apply (mul_le_mul_iff_left₀ (pow_pos gp 6)).mp
  linarith only [q,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) b 2)
    (sq_nonneg D),mul_le_mul_of_nonneg_right dg (by positivity : 0 ≤ D^2*(G:ℝ)^6)]

def budget (n : ℕ) : ℕ := 400 * 2^n

theorem budget_succ (n : ℕ) : budget (n+1) = 2*budget n := by
  unfold budget
  rw [pow_succ]
  ring

theorem long_size (g : 6 ≤ G) (n : ℕ) :
    G^2 * (n+5).factorial * (G^2*budget n)^(n+5) ≤ (f G (n+4))^2 := by
  have gp : 1 ≤ G^2 := by nlinarith
  induction n with
  | zero =>
    refine le_trans ?_ (Nat.pow_le_pow_left (growth G 4) 2)
    have b : 120*400^5 ≤ G^20 := (by decide : 120*400^5 ≤ 6^20).trans
      (Nat.pow_le_pow_left g 20)
    calc
      _ = G^12 * (120*400^5) := by norm_num [Nat.factorial,budget]; ring
      _ ≤ G^12 * G^20 := Nat.mul_le_mul_left _ b
      _ = _ := by norm_num; ring
  | succ n ih =>
    have t : 4 ≤ G^2*budget n := by
      have p : 0 < 2^n := by positivity
      have q : 4 ≤ budget n := by unfold budget; omega
      exact q.trans (Nat.le_mul_of_pos_left _ gp)
    rw [show n+1+5=n+5+1 by omega,show n+1+4=n+4+1 by omega,
      budget_succ,mul_left_comm (G^2) 2]
    have r := Nat.mul_le_mul (Nat.mul_le_mul
      (show G^2 ≤ (G^2)^2 by rw [pow_two (G^2)]; exact Nat.le_mul_of_pos_left _ gp)
      (Integral.factorial_step (show 3 ≤ n+5 by omega)))
      (Integral.power_next (show 3 ≤ n+5 by omega) t)
    rw [← mul_pow,← mul_pow] at r
    refine r.trans (Nat.pow_le_pow_left (ih.trans ?_) 2)
    rw [pow_two,f.eq_2 G (n+4)]
    exact Nat.mul_le_mul_left _ (by omega)

theorem diameter {j : ℕ} {a L : ℝ} (g : 6 ≤ G) (gd : (G:ℝ) ≤ D) (hj : 1 ≤ j)
    (lp : 0 < L) (diam : V ≤ L^j) (q : Floor G D j V)
    (size : D * (j.factorial:ℝ) * ((G:ℝ)^2*a)^j ≤ (f G (j-1) : ℝ)^2) :
    a*D ≤ L := by
  have gl : (6:ℝ) ≤ G := by exact_mod_cast g
  have gp : (0:ℝ) < G := by linarith
  have dp : 0 < D := by linarith
  have m := (mul_le_mul_of_nonneg_right size (pow_nonneg dp.le (j-1))).trans q
  rw [mul_pow] at m
  have u : D*D^(j-1) = D^j := by rw [← pow_succ',Nat.sub_add_cancel hj]
  have b : (a*D)^j ≤ V := by
    apply (mul_le_mul_iff_left₀ (by positivity :
      0 < (j.factorial:ℝ) * ((G:ℝ)^2)^j)).mp
    rw [mul_pow,← u]
    linarith only [m]
  by_contra! lt
  exact (b.trans diam).not_gt (pow_lt_pow_left₀ lt lp.le (by omega))

theorem fourth_size (g : 6 ≤ G) (dg : 3*D ≤ (G:ℝ)^2) :
    D*((4:ℕ).factorial:ℝ)*((G:ℝ)^2*(17/2))^4 ≤ (f G (4-1) : ℝ)^2 := by
  have gl : (6:ℝ) ≤ G := by exact_mod_cast g
  have gp : (0:ℝ) < G := by linarith
  have b : (G:ℝ)^8 ≤ f G 3 := by exact_mod_cast growth G 3
  norm_num [Nat.factorial]
  linarith only [pow_le_pow_left₀ (by positivity) b 2,
    mul_le_mul_of_nonneg_right dg (pow_nonneg gp.le 8),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) gl 6) (pow_nonneg gp.le 10),
    pow_nonneg gp.le 10]

theorem later_size (g : 6 ≤ G) (dg : 3*D ≤ (G:ℝ)^2) (n : ℕ) :
    D*((n+5).factorial:ℝ)*((G:ℝ)^2*(budget n:ℝ))^(n+5) ≤
      (f G (n+5-1) : ℝ)^2 := by
  have x : D ≤ (G:ℝ)^2 := by linarith only [dg,sq_nonneg (G:ℝ)]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right x (Nat.cast_nonneg _)) (by positivity)) ?_
  exact_mod_cast long_size g n

end Hollow.HighCheck
assert_kernel_only Hollow.HighCheck.growth
#print axioms Hollow.HighCheck.growth
assert_kernel_only Hollow.HighCheck.pair
#print axioms Hollow.HighCheck.pair
assert_kernel_only Hollow.HighCheck.triple
#print axioms Hollow.HighCheck.triple
assert_kernel_only Hollow.HighCheck.budget_succ
#print axioms Hollow.HighCheck.budget_succ
assert_kernel_only Hollow.HighCheck.long_size
#print axioms Hollow.HighCheck.long_size
assert_kernel_only Hollow.HighCheck.diameter
#print axioms Hollow.HighCheck.diameter
assert_kernel_only Hollow.HighCheck.fourth_size
#print axioms Hollow.HighCheck.fourth_size
assert_kernel_only Hollow.HighCheck.later_size
#print axioms Hollow.HighCheck.later_size
