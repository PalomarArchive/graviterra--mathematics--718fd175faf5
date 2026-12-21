module

public import TetraStereo.Combinatorics.UniversalMolClarExamples
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # From the product chart to every joint X/Z outcome

The two Z outcomes evaluate at -1 and 1. X+ evaluates at zero,
X− takes the half difference. A known factor of two per X site
returns these squared amplitudes to the unit-probe convention.
-/
namespace TetraStereo.Clar
open Finset MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section
variable {ι : Type*}

def AffineAt (F : (ι → ℂ) → ℂ) (i : ι) :=
  ∀ x, F (Function.update x i 1) + F (Function.update x i (-1)) =
    2 * F (Function.update x i 0)

theorem affine {f : Poly ι} (h : Thin f) (i : ι) :
    AffineAt (fun x => eval x f) i := by
  intro x
  rw [MvPolynomial.as_sum f]
  simp only [map_sum,← sum_add_distrib,Finset.mul_sum]
  apply sum_congr rfl
  intro d hd
  simp only [eval_monomial,Finsupp.prod]
  have rest (a : ℂ) :
      (∏ j ∈ d.support.erase i, Function.update x i a j ^ d j) =
      ∏ j ∈ d.support.erase i, x j ^ d j := by
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  by_cases hi : i ∈ d.support
  · have hlo := Finsupp.mem_support_iff.mp hi
    have hhi := (monomial_le_degreeOf i hd).trans (h i)
    have he : d i = 1 := by omega
    rw [← mul_prod_erase _ _ hi, ← mul_prod_erase _ (fun j => Function.update x i (-1) j ^ d j) hi,
      ← mul_prod_erase _ (fun j => Function.update x i 0 j ^ d j) hi]
    simp only [rest,Function.update_self,he,pow_one]
    ring
  · simp only [Finset.erase_eq_of_notMem hi] at rest
    rw [rest,rest,rest]
    ring

def minus : List ι → ((ι → ℂ) → ℂ) → (ι → ℂ) → ℂ
  | [], F, x => F x
  | i::l, F, x =>
      (minus l F (Function.update x i 1) - minus l F (Function.update x i (-1))) / 2

theorem minus_affine {F : (ι → ℂ) → ℂ} {i : ι} (h : AffineAt F i)
    (l : List ι) (hi : i ∉ l) : AffineAt (minus l F) i := by
  induction l with
  | nil => exact h
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at hi
    intro x
    simp only [minus, Function.update_comm hi.1]
    have a := ih hi.2 (Function.update x j 1)
    have b := ih hi.2 (Function.update x j (-1))
    rw [← mul_div_assoc, mul_sub, ← a, ← b]
    ring

def square (a : ℂ) := a * conj a

theorem parallelogram (a b m : ℂ) (hm : a + b = 2*m) :
    square ((a-b)/2) = (square a + square b)/2 - square m := by
  have h : m = (a+b)/2 := by rw [hm]; ring
  have two : conj (2 : ℂ) = 2 := by rw [← one_add_one_eq_two, map_add,map_one]
  rw [h]
  simp only [square,map_div₀,map_sub,map_add,two]
  ring

theorem all_minus {f g : Poly ι} (hf : Thin f) (hg : Thin g) (same : Same f g)
    (l : List ι) (hl : l.Nodup) (x : ι → ℂ) (hx : ∀ i, x i ∈ grid) :
    square (minus l (fun y => eval y f) x) = square (minus l (fun y => eval y g) x) := by
  induction l generalizing x with
  | nil => exact same x hx
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    have up (a : ℂ) (ha : a ∈ grid) (j : ι) : Function.update x i a j ∈ grid := by
      by_cases he : j = i
      · rw [he, Function.update_self]; exact ha
      · rw [Function.update_of_ne he]
        exact hx j
    rw [minus,minus,parallelogram _ _ _ (minus_affine (affine hf i) l hl.1 x),
      parallelogram _ _ _ (minus_affine (affine hg i) l hl.1 x),
      ih hl.2 _ (up 1 (by simp [grid])),ih hl.2 _ (up (-1) (by simp [grid])),
      ih hl.2 _ (up 0 (by simp [grid]))]

variable {I : Type*} [Fintype I] {p q : Poly (Sites I)} {x : Bits I}

def total (p : Poly (Sites I)) := ∑ z : Bits I, Complex.normSq (eval (pt z) p)

def prob (p : Poly (Sites I)) (l : List (Sites I)) (y : Sites I → ℂ) : ℝ :=
  2 ^ (univ.filter fun i => y i = 0).card *
    Complex.normSq (minus l (fun z => eval z p) y) / total p

/-- Zero sites are X, nonzero sites are Z. The list selects the negative
X outcomes. The empty list includes the entire three-point grid. -/
def BornEq (p q : Poly (Sites I)) :=
  ∀ l : List (Sites I), l.Nodup → ∀ y : Sites I → ℂ, (∀ i, y i ∈ grid) →
    (∀ i ∈ l, y i = 0) → prob p l y = prob q l y

theorem anchor_exists (tp : Thin p) (np : p ≠ 0) :
    ∃ z : Bits I, eval (pt z) p ≠ 0 := by
  by_contra! e
  exact np (corners_ext tp (q := 0) (by intro i; simp) fun z => by simp [e])

theorem total_pos (tp : Thin p) (np : p ≠ 0) : 0 < total p := by
  obtain ⟨z,hz⟩ := anchor_exists tp np
  exact sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨z,mem_univ _,Complex.normSq_pos.mpr hz⟩

theorem square_eq {a b : ℂ} : square a = square b ↔ Complex.normSq a = Complex.normSq b := by
  rw [← Complex.ofReal_inj,Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_conj_mul_self,mul_comm _ a,mul_comm _ b]
  rfl

theorem Same.born (e : Same p q) (tp : Thin p) (tq : Thin q) : BornEq p q := by
  have mass : total p = total q :=
    sum_congr rfl fun z _ => square_eq.mp (e _ (point_grid z))
  intro l hl y hy _
  rw [prob,prob,mass,square_eq.mp (all_minus tp tq e l hl y hy)]

theorem BornEq.grid_ratio (e : BornEq p q) (y : Sites I → ℂ) (hy : ∀ i, y i ∈ grid) :
    Complex.normSq (eval y p) / total p = Complex.normSq (eval y q) / total q := by
  have h := e [] (by simp) y hy (by simp)
  simp only [prob,minus,mul_div_assoc] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)) h


def scaleAt (x : Bits I) (p : Poly (Sites I)) :=
  C (eval (pt x) p)⁻¹ * p

omit [Fintype I] in
theorem scaleThin (tp : Thin p) : Thin (scaleAt x p) :=
  fun i => (degreeOf_C_mul_le _ _ _).trans (tp i)

omit [Fintype I] in
theorem scaleBased (e : eval (pt x) p ≠ 0) : Based (pt x) (scaleAt x p) := by
  simp [scaleAt, Based, e]

omit [Fintype I] in
theorem scaleExpansion {E : I → I → Prop} (a : Expansion E p)
    (e : eval (pt x) p ≠ 0) : Nonempty (Expansion E (scaleAt x p)) := by
  refine ⟨a.s, fun Q => (eval (pt x) p)⁻¹ * a.a Q, a.ok,
    fun Q h => mul_ne_zero (inv_ne_zero e) (a.active Q h), ?_⟩
  intro z
  rw [scaleAt,map_mul,eval_C,a.value z,Finset.mul_sum]
  apply sum_congr rfl
  intro Q _
  split <;> simp

theorem scalar_born (tp : Thin p) (np : p ≠ 0) (u : ℂ) (nu : u ≠ 0) :
    BornEq (C u * p) p := by
  have mass : total (C u * p) = Complex.normSq u * total p := by
    simp [total,Finset.mul_sum]
  have lin (l : List (Sites I)) (y : Sites I → ℂ) :
      minus l (fun z => eval z (C u * p)) y = u * minus l (fun z => eval z p) y := by
    induction l generalizing y with
    | nil => simp [minus]
    | cons j l ih => simp only [minus,ih]; ring
  intro l _ y _ _
  rw [prob,prob,mass,lin,map_mul]
  have hn := (Complex.normSq_pos.mpr nu).ne'
  have hd := (total_pos tp np).ne'
  field_simp

omit [Fintype I] in
theorem based_injective (bp : Based (pt x) p) (bq : Based (pt x) q) (u : ℂ)
    (e : p = C u * q) : p = q := by
  have t : eval (pt x) p = 1 := bp
  rw [e,map_mul,eval_C,show eval (pt x) q = 1 from bq,mul_one] at t
  simpa [t] using e

theorem born_scale (tp : Thin p) (tq : Thin q) (nq : q ≠ 0)
    (bp : Based (pt x) p) (e : BornEq q p) :
    eval (pt x) q ≠ 0 ∧ Same (scaleAt x q) p := by
  have atx := e.grid_ratio _ (point_grid x)
  rw [show eval (pt x) p = 1 from bp, map_one] at atx
  have dp := total_pos tp bp.ne
  have dq := total_pos tq nq
  have ne : eval (pt x) q ≠ 0 := by
    intro h
    rw [h,map_zero,zero_div] at atx
    exact (one_div_pos.mpr dp).ne atx
  refine ⟨ne,fun y hy => ?_⟩
  apply square_eq.mpr
  have ratio := congrArg (fun z => z / (Complex.normSq (eval (pt x) q) / total q))
    (e.grid_ratio y hy)
  simp only [scaleAt,map_mul,eval_C,map_inv₀]
  rw [atx] at ratio
  have dn := (Complex.normSq_pos.mpr ne).ne'
  have ax := (div_eq_div_iff dq.ne' dp.ne').mp atx
  rw [one_mul] at ax
  rw [← ax] at ratio
  have a0 := dp.ne'
  field_simp at ratio ⊢
  exact ratio

def Distinct (s : Finset (Poly (Sites I))) :=
  ∀ p ∈ s, ∀ q ∈ s, ∀ u : ℂ, p = C u * q → p = q

/-- No initial chart normalization is assumed. The first clause enumerates
one representative of every ambient ray. The second supplies a family in
the matching span, distinguished even up to arbitrary complex scalars. -/
def Physical (E : I → I → Prop) (n : ℕ) : Prop :=
  (∀ f : Poly (Sites I), Expansion E f → Thin f → f ≠ 0 →
    ∃ s : Finset (Poly (Sites I)), s.card ≤ 2^n ∧ Distinct s ∧
    (∀ p ∈ s, Thin p ∧ p ≠ 0 ∧ BornEq p f) ∧
    ∀ q : Poly (Sites I), Thin q → q ≠ 0 → BornEq q f →
      ∃ p ∈ s, ∃ u : ℂ, u ≠ 0 ∧ q = C u * p) ∧
  ∃ s : Finset (Poly (Sites I)), s.card = 2^n ∧ Distinct s ∧
    (∀ p ∈ s, p ≠ 0 ∧ Thin p ∧ Nonempty (Expansion E p)) ∧
    ∀ p ∈ s, ∀ q ∈ s, BornEq p q

theorem Capacity.physical {E : I → I → Prop} {n : ℕ} (cap : Capacity E n) :
    Physical E n := by
  constructor
  · intro f a tf nf
    obtain ⟨z,hz⟩ := anchor_exists tf nf
    obtain ⟨a'⟩ := scaleExpansion a hz
    have t : Thin (scaleAt z f) := scaleThin tf
    obtain ⟨s,card,spec⟩ := cap.1 _ z a' t (scaleBased hz)
    have eq : BornEq (scaleAt z f) f := scalar_born tf nf _ (inv_ne_zero hz)
    refine ⟨s,card,?_,?_,?_⟩
    · intro p hp q hq
      exact based_injective ((spec p).mp hp).1 ((spec q).mp hq).1
    · intro p hp
      obtain ⟨bp,tp,sp⟩ := (spec p).mp hp
      exact ⟨tp,bp.ne,fun l hl y hy he =>
        (sp.born tp t l hl y hy he).trans (eq l hl y hy he)⟩
    · intro q tq nq e
      have h : BornEq q (scaleAt z f) := fun l hl y hy he =>
        (e l hl y hy he).trans (eq l hl y hy he).symm
      obtain ⟨nz,sz⟩ := born_scale t tq nq (scaleBased hz) h
      refine ⟨scaleAt z q,(spec _).mpr ⟨scaleBased nz,scaleThin tq,sz⟩,eval (pt z) q,nz,?_⟩
      rw [scaleAt,← mul_assoc,← map_mul,mul_inv_cancel₀ nz,map_one,one_mul]
  · obtain ⟨z,s,card,mem,pair⟩ := cap.2
    exact ⟨s,card,fun p hp q hq => based_injective (mem p hp).1 (mem q hq).1,
      fun p hp => ⟨(mem p hp).1.ne,(mem p hp).2⟩,
      fun p hp q hq => (pair p hp q hq).born (mem p hp).2.1 (mem q hq).2.1⟩

theorem sixteen : Physical Patch28.G.edge 4 := Patch28.sharp.physical
theorem one_twenty_eight : Physical Patch50.G.edge 7 := Patch50.sharp.physical

assert_kernel_only all_minus
assert_kernel_only Capacity.physical
assert_kernel_only sixteen
assert_kernel_only one_twenty_eight
end
end TetraStereo.Clar
