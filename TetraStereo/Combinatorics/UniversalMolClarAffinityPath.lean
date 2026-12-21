module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityDiagonalPair

@[expose] public section

/-! # A local second-moment bound for an unmatched path -/
namespace TetraStereo.Clar.Affinity.Cyclic
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra}

theorem root_young {c d u v : ℝ} (hc : 0 < c) (w : 8*c*d = 3) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt (u*v) ≤ c*u + 2/3*d*v := by
  rw [Real.sqrt_mul hu]
  apply le_of_mul_le_mul_left _ (show 0 < 4*c by positivity)
  have h := sq_nonneg (2*c*Real.sqrt u - Real.sqrt v)
  rw [sub_sq,mul_pow,Real.sq_sqrt hu,Real.sq_sqrt hv] at h
  linarith only [h,congrArg (fun a => a * v) w]

theorem three_roots {c d a b x u v w : ℝ} (hc : 0 < c) (hd : 0 ≤ d) (q : 8*c*d = 3)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (a1 : a ≤ 1) (b1 : b ≤ 1) :
    Real.sqrt a * (Real.sqrt u * Real.sqrt x) +
    Real.sqrt b * (Real.sqrt x * Real.sqrt v) +
    Real.sqrt a * (Real.sqrt b * (Real.sqrt w * Real.sqrt x)) ≤
    c * (u+v+w) + d * ((a+b)*x) := by
  have f := root_young hc q hu (mul_nonneg ha hx)
  have g := root_young hc q hv (mul_nonneg hb hx)
  have h := root_young hc q hw (mul_nonneg ha (mul_nonneg hb hx))
  simp only [Real.sqrt_mul hu,Real.sqrt_mul hv,Real.sqrt_mul hw,
    Real.sqrt_mul ha,Real.sqrt_mul hb] at f g h
  have t := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_of_le_one_right ha b1) (mul_le_of_le_one_left hb a1))
    (mul_nonneg hd hx)
  linarith only [f,g,h,t]

def strip (F : Site → Z → Bra) (i j k l : Site) (x y : Twin Z) :=
  dot F j k x.2 y.1 +
    (dot F i k x.1 y.1 + dot F j l x.2 y.2 + dot F i l x.1 y.2)/2

def stripCost (F : Site → Z → Bra) (c d : ℝ) (i j k l : Site) :=
  moment F j k + (3/4+c)*(moment F i k + moment F j l + moment F i l) +
    d*((moment F i j + moment F k l)*moment F j k)

theorem strip_bound (f : ∀ i, Frame (F i)) {c d : ℝ}
    (hc : 0 < c) (hd : 0 ≤ d) (q : 8*c*d = 3) (i j k l : Site) :
    grid F i j k l (fun x y => strip F i j k l x y ^ 2) ≤ stripCost F c d i j k l := by
  have u := grid_mono F i j k l fun x y => score_decompose (dot F j k x.2 y.1)
    (dot F i k x.1 y.1) (dot F j l x.2 y.2) (dot F i l x.1 y.2)
  simp only [grid_add,grid_left_mul,square_bc f,square_ac f,square_bd f,square_ad f] at u
  apply u.trans
  have w := three_roots hc hd q (moment_ge F i j) (moment_ge F k l) (moment_ge F j k)
    (moment_ge F i k) (moment_ge F j l) (moment_ge F i l) (moment_le f _ _) (moment_le f _ _)
  unfold stripCost
  linarith only [w,ac_bc f i j k l,bc_bd f i j k l,ad_bc f i j k l]

assert_kernel_only strip_bound

end
end TetraStereo.Clar.Affinity.Cyclic
