module

public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Ring
public import TetraStereo.KernelOnly

@[expose] public section

/-! # Pure-state intensity fibers in a product chart -/
namespace TetraStereo.Clar
noncomputable section
open MvPolynomial Finset
open scoped ComplexConjugate
variable {ι : Type*}
abbrev Poly (ι : Type*) := MvPolynomial ι ℂ
def bar : Poly ι →+* Poly ι := MvPolynomial.map (starRingEnd ℂ)
def Thin (p : Poly ι) := ∀ i, p.degreeOf i ≤ 1
def normSq (p : Poly ι) := p * bar p

@[simp] theorem twice (p : Poly ι) : bar (bar p) = p := by
  unfold bar
  rw [MvPolynomial.map_map, show (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ by
    ext z
    simp, MvPolynomial.map_id]

@[simp] theorem degBar (p : Poly ι) (i : ι) : degreeOf i (bar p) = degreeOf i p := by
  classical
  simp only [bar, degreeOf_def, degrees_map_of_injective p (starRingEnd ℂ).injective]

theorem evalBar {x : ι → ℂ} (hx : ∀ i, conj (x i) = x i) (p : Poly ι) :
    eval x (bar p) = conj (eval x p) := by
  have eq : (eval x).comp (bar (ι := ι)) = (starRingEnd ℂ).comp (eval x) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [bar]
    · intro i
      simp [bar, hx i]
  exact DFunLike.congr_fun eq p

@[simp] theorem normBar (p : Poly ι) : normSq (bar p) = normSq p := by
  simp [normSq, mul_comm]

theorem normProd (p q : Poly ι) : normSq (p * q) = normSq p * normSq q := by
  simp only [normSq, map_mul]
  ring

theorem normNe {p : Poly ι} (h : p ≠ 0) : normSq p ≠ 0 :=
  mul_ne_zero h fun he => h (by simpa using congrArg bar he)

/-- Z outcomes use ±1, the positive X outcome uses 0. Their known probe
norm factors are common to both sides of a comparison. -/
def grid : Finset ℂ := {-1,0,1}
def Same (p q : Poly ι) := ∀ x : ι → ℂ, (∀ i, x i ∈ grid) →
  eval x p * conj (eval x p) = eval x q * conj (eval x q)

theorem three : grid.card = 3 := by
  have h : (-1 : ℂ) ≠ 1 := by norm_num
  simp [grid, h]

theorem realGrid {x : ι → ℂ} (hx : ∀ i, x i ∈ grid) : ∀ i, conj (x i) = x i := by
  intro i
  have h := hx i
  simp only [grid, mem_insert, mem_singleton] at h
  rcases h with h|h|h <;> simp [h]

theorem readout [Finite ι] {p q : Poly ι} (hp : Thin p) (hq : Thin q) :
    Same p q ↔ normSq p = normSq q := by
  have e (x : ι → ℂ) (hx : ∀ i, x i ∈ grid) (t : Poly ι) :
      eval x (normSq t) = eval x t * conj (eval x t) := by
    rw [normSq, map_mul, evalBar (realGrid hx)]
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ => grid)
    · intro i
      rw [three]
      have bound (a : Poly ι) (ha : Thin a) : degreeOf i (normSq a) < 3 := by
        apply lt_of_le_of_lt (degreeOf_mul_le i a (bar a))
        rw [degBar]
        have := ha i
        omega
      exact lt_of_le_of_lt (degreeOf_sub_le _ _ _) (max_lt (bound p hp) (bound q hq))
    · intro x hx
      rw [map_sub, e x hx, e x hx, h x hx, sub_self]
  · intro h x hx
    rw [← e x hx, ← e x hx, h]

def Based (x : ι → ℂ) (p : Poly ι) := eval x p = 1

theorem Based.ne {x : ι → ℂ} {p : Poly ι} (h : Based x p) : p ≠ 0 := by
  rintro rfl
  simp [Based] at h

theorem unit_unique {x : ι → ℂ} {p : Poly ι} (h : Based x p) (u : IsUnit p) :
    p = 1 := by
  obtain ⟨c, _, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp u
  simp [Based] at h
  simp [h]

/-- An ordered prime factorization, with each factor scaled to one at x.
The index counts precisely the non-self-conjugate factors. -/
inductive Split (x : ι → ℂ) : Poly ι → ℕ → Prop
  | one : Split x 1 0
  | real {p q n} (hp : Prime p) (bp : Based x p) (ep : bar p = p)
      (tail : Split x q n) : Split x (p * q) n
  | pair {p q n} (hp : Prime p) (bp : Based x p) (ep : bar p ≠ p)
      (tail : Split x q n) : Split x (p * q) (n+1)

theorem split_exists {x : ι → ℂ} {p : Poly ι} (h : Based x p) :
    ∃ n, Split x p n := by
  suffices aux : ∀ c : ℂ, Based x (C c * p) → ∃ n, Split x (C c * p) n by
    simpa using aux 1 (by simpa using h)
  clear h
  induction p using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp [Based]
  | h₂ a ha =>
    intro c hc
    have ec : c ≠ 0 := by
      rintro rfl
      simp [Based] at hc
    rw [unit_unique hc (((isUnit_iff_ne_zero.mpr ec).map C).mul ha)]
    exact ⟨0, .one⟩
  | h₃ a p _ hp ih =>
    intro c hc
    simp only [Based, map_mul, eval_C] at hc
    have e : eval x p ≠ 0 := by
      intro d
      simp [d] at hc
    let t : Poly ι := C (eval x p)⁻¹ * p
    have ht : Prime t := prime_mul_iff.mpr (.inr
      ⟨(isUnit_iff_ne_zero.mpr (inv_ne_zero e)).map C, hp⟩)
    have bt : Based x t := by simp [t, Based, e]
    obtain ⟨k, hk⟩ := ih (c * eval x p) (by simpa [Based, mul_assoc] using hc)
    have eq : C c * (p * a) = t * (C (c * eval x p) * a) := by
      have h1 : (C (eval x p)⁻¹ * C (eval x p) : Poly ι) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ e, map_one]
      unfold t
      rw [map_mul]
      calc
        _ = C (eval x p)⁻¹ * C (eval x p) * (C c * (p * a)) := by rw [h1, one_mul]
        _ = _ := by ring
    rw [eq]
    by_cases he : bar t = t
    · exact ⟨k, .real ht bt he hk⟩
    · exact ⟨k+1, .pair ht bt he hk⟩


variable {x : ι → ℂ} {p q r : Poly ι} {n : ℕ}

theorem Split.base (h : Split x p n) : Based x p := by
  induction h with
  | one => simp [Based]
  | real _ hp _ _ ih | pair _ hp _ _ ih =>
    change eval x _ = 1
    rw [map_mul, show eval x _ = 1 from hp, show eval x _ = 1 from ih, one_mul]

theorem memDeg (i : ι) (p : Poly ι) : i ∈ p.vars ↔ 0 < p.degreeOf i := by
  classical
  rw [vars_def, Multiset.mem_toFinset, degreeOf_def, Multiset.count_pos]

theorem disjointThin (bp : Based x p) (bq : Based x q) (h : Thin (p*q)) :
    Disjoint p.vars q.vars := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  rw [memDeg] at hi hj
  have ht := h i
  rw [degreeOf_mul_eq bp.ne bq.ne] at ht
  omega

theorem same_degree (bp : Based x p) (bq : Based x q) (e : normSq p = normSq q)
    (i : ι) : p.degreeOf i = q.degreeOf i := by
  have ne (t : Poly ι) (h : Based x t) : bar t ≠ 0 :=
    fun he => h.ne (by simpa using congrArg bar he)
  have hd := congrArg (degreeOf i) e
  rw [normSq, normSq, degreeOf_mul_eq bp.ne (ne p bp),
    degreeOf_mul_eq bq.ne (ne q bq), degBar, degBar] at hd
  omega

theorem onVars {g h : ι → ℂ} (e : ∀ i ∈ p.vars, g i = h i) :
    eval g p = eval h p := by
  apply hom_congr_vars _ _ rfl
  · ext1
    simp
  · intro i hi _
    simp [e i hi]

theorem spliced (_bp : Based x p) (bq : Based x q) (sep : Disjoint p.vars q.vars)
    [DecidableEq ι] (y : ι → ℂ) :
    eval (fun i => if i ∈ p.vars then y i else x i) (p*q) = eval y p := by
  rw [map_mul, onVars (p := p) (h := y) (by intro i hi; simp [hi]),
    onVars (p := q) (h := x) (by
      intro i hi
      simp [show i ∉ p.vars from fun a => disjoint_left.mp sep a hi]),
    show eval x q = 1 from bq, mul_one]

def Sol (x : ι → ℂ) (p q : Poly ι) := Based x q ∧ normSq q = normSq p

theorem peel (hx : ∀ i, conj (x i) = x i) (hp : Prime p) (bp : Based x p)
    (g : Poly ι) : Sol x (p*q) g ↔
    (∃ t, Sol x q t ∧ p*t = g) ∨ (∃ t, Sol x q t ∧ bar p*t = g) := by
  have bb : Based x (bar p) := by
    unfold Based
    rw [evalBar hx, show eval x p = 1 from bp, map_one]
  have aux (a : Poly ι) (ha : Based x a) (ea : normSq a = normSq p) (b : Poly ι) :
      Sol x (p*q) (a*b) ↔ Sol x q b := by
    unfold Sol Based
    rw [map_mul, show eval x a = 1 from ha, one_mul, normProd, normProd p,
      ea, mul_right_inj' (normNe bp.ne)]
  constructor
  · intro h
    have dv : p ∣ g * bar g := by
      rw [← show normSq g = g * bar g from rfl, h.2, normProd]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    rcases hp.dvd_or_dvd dv with ⟨b, rfl⟩ | ⟨b, hb⟩
    · exact .inl ⟨b, (aux _ bp rfl b).mp h, rfl⟩
    · have he : g = bar p * bar b := by simpa using congrArg bar hb
      rw [he] at h
      exact .inr ⟨bar b, (aux _ bb (normBar p) _).mp h, he.symm⟩
  · rintro (⟨t, ht, rfl⟩|⟨t, ht, rfl⟩)
    · exact (aux _ bp rfl _).mpr ht
    · exact (aux _ bb (normBar p) _).mpr ht

theorem separate (hx : ∀ i, conj (x i) = x i) (bp : Based x p) (bq : Based x q)
    (h : Thin (p*q)) (ne : bar p ≠ p) {t u : Poly ι}
    (ht : Sol x q t) (hu : Sol x q u) : p*t ≠ bar p*u := by
  classical
  intro e
  have bb : Based x (bar p) := by
    unfold Based
    rw [evalBar hx, show eval x p = 1 from bp, map_one]
  have sep (a b : Poly ι) (da : ∀ i, a.degreeOf i = p.degreeOf i)
      (hb : Sol x q b) : Disjoint a.vars b.vars := by
    apply disjoint_left.mpr
    intro i ha hi
    rw [memDeg, da] at ha
    rw [memDeg, same_degree hb.1 bq hb.2] at hi
    exact disjoint_left.mp (disjointThin bp bq h) ((memDeg _ _).mpr ha) ((memDeg _ _).mpr hi)
  apply ne
  apply MvPolynomial.funext
  intro y
  rw [← spliced bb hu.1 (sep _ _ (degBar _) hu) y,
    ← spliced bp ht.1 (sep _ _ (fun _ => rfl) ht) y, e]
  have hv : (bar p).vars = p.vars := by ext i; rw [memDeg, memDeg, degBar]
  rw [hv]


theorem Thin.right (h : Thin (p*q)) (bp : Based x p) (bq : Based x q) : Thin q := by
  intro i
  have ht := h i
  rw [degreeOf_mul_eq bp.ne bq.ne] at ht
  omega

/-- Count all solutions, including competitors outside the original subspace. -/
theorem Split.count (hx : ∀ i, conj (x i) = x i) (hs : Split x p n) (hp : Thin p) :
    ∃ s : Finset (Poly ι), s.card = 2^n ∧ ∀ g, g ∈ s ↔ Sol x p g := by
  classical
  induction hs with
  | one =>
    refine ⟨{1}, by simp, fun g => ?_⟩
    rw [mem_singleton]
    constructor
    · rintro rfl
      exact ⟨by simp [Based], rfl⟩
    · intro h
      exact unit_unique h.1 (IsUnit.of_mul_eq_one (bar g)
        (by simpa [normSq] using h.2))
  | @real p q n prime bp h tail ih =>
    obtain ⟨s, card, spec⟩ := ih (hp.right bp tail.base)
    refine ⟨s.image (p * ·), (card_image_of_injective s (mul_right_injective₀ bp.ne)).trans card, ?_⟩
    intro g
    simp only [mem_image, spec, peel hx prime bp g, h, or_self]
  | @pair p q n prime bp h tail ih =>
    obtain ⟨s, card, spec⟩ := ih (hp.right bp tail.base)
    refine ⟨s.image (p * ·) ∪ s.image (bar p * ·), ?_, ?_⟩
    · have d : Disjoint (s.image (p * ·)) (s.image (bar p * ·)) := by
        apply disjoint_left.mpr
        intro g hg hk
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hg
        obtain ⟨u, hu, he⟩ := mem_image.mp hk
        exact separate hx bp tail.base hp h ((spec _).mp ht) ((spec _).mp hu) he.symm
      have bb : bar p ≠ 0 := fun he => bp.ne (by simpa using congrArg bar he)
      rw [card_union_of_disjoint d, card_image_of_injective _ (mul_right_injective₀ bp.ne),
        card_image_of_injective _ (mul_right_injective₀ bb), card, pow_succ, mul_two]
    · intro g
      simp only [mem_union, mem_image, spec, peel hx prime bp g]

theorem xz_fiber [Finite ι] (hx : ∀ i, x i ∈ grid) (hp : Thin p) (hs : Split x p n) :
    ∃ s : Finset (Poly ι), s.card = 2^n ∧ ∀ g, g ∈ s ↔
      Based x g ∧ Thin g ∧ Same g p := by
  obtain ⟨s, card, spec⟩ := hs.count (realGrid hx) hp
  refine ⟨s, card, fun g => ?_⟩
  rw [spec]
  constructor
  · rintro ⟨bg, eq⟩
    have hg : Thin g := fun i => (same_degree bg hs.base eq i).trans_le (hp i)
    exact ⟨bg, hg, (readout hg hp).mpr eq⟩
  · rintro ⟨bg, hg, h⟩
    exact ⟨bg, (readout hg hp).mp h⟩

assert_kernel_only readout
assert_kernel_only split_exists
assert_kernel_only peel
assert_kernel_only xz_fiber
end
end TetraStereo.Clar
