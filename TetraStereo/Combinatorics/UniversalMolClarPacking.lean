module

public import TetraStereo.Combinatorics.UniversalMolClarFiber
public import TetraStereo.Combinatorics.UniversalMolClarStripes
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-! # Every nonreal factor consumes a separate alternating region

Use the real signed bit swap on each right qubit. The transformed singlet
is the equality tensor. At spinor (1+t,1-t) the Z corners are t=±1.
Common scales are removed by setting one nonzero corner to one.
-/
namespace TetraStereo.Clar
open Finset Equiv MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*}
abbrev Sites (I : Type*) := I ⊕ I
abbrev Bits (I : Type*) := Sites I → Bool
def pt (z : Bits I) (i : Sites I) : ℂ := if z i then 1 else -1
def fits (P : Perm I) (z : Bits I) := ∀ i, z (.inl (P i)) = z (.inr i)
def internal (P : Perm I) (S : Finset (Sites I)) :=
  ∀ i, Sum.inl (P i) ∈ S ↔ Sum.inr i ∈ S

/-- Disjoint regions with alternative internal perfect matchings relative
to the *same* P. Each switch can be restricted to one of its cycles. -/
def Pack (E : I → I → Prop) (n : ℕ) :=
  ∃ (P : Perm I) (S : Fin n → Finset (Sites I)), Allowed E P ∧
    (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
    ∀ i, internal P (S i) ∧ ∃ Q, Allowed E Q ∧ internal Q (S i) ∧
      ∃ j, Sum.inr j ∈ S i ∧ Q j ≠ P j

structure Expansion (E : I → I → Prop) (f : Poly (Sites I)) where
  s : Finset (Perm I)
  a : Perm I → ℂ
  ok : ∀ Q ∈ s, Allowed E Q
  active : ∀ Q ∈ s, a Q ≠ 0
  value : ∀ z, eval (pt z) f = ∑ Q ∈ s, if fits Q z then a Q else 0

variable {E : I → I → Prop} {f p q : Poly (Sites I)} {P : Perm I} {x : Bits I}

theorem point_grid (z : Bits I) : ∀ i, pt z i ∈ grid := by
  intro i
  unfold pt
  split <;> simp [grid]

def make (P : Perm I) (z : I → Bool) : Bits I := Sum.elim z (z ∘ P)
def mix (S : Finset (Sites I)) (z w : Bits I) : Bits I :=
  fun i => if i ∈ S then z i else w i

theorem Expansion.isolated (a : Expansion E f) (h : P ∈ a.s) (z : I → Bool)
    (uniq : ∀ Q, Allowed E Q → (∀ i, z (Q i) = z (P i)) → Q = P) :
    eval (pt (make P z)) f ≠ 0 := by
  rw [a.value, sum_eq_single_of_mem P h]
  · rw [ite_eq_left (show fits P (make P z) from fun _ => rfl)]
    exact a.active P h
  · intro Q hq ne
    exact ite_eq_right (fun e => ne (uniq Q (a.ok Q hq) e))

theorem Expansion.compatible (a : Expansion E f) (z : Bits I)
    (h : eval (pt z) f ≠ 0) : ∃ P ∈ a.s, fits P z := by
  by_contra! ne
  apply h
  rw [a.value]
  exact sum_eq_zero fun P hp => ite_eq_right (ne P hp)

theorem mix_ne (bp : Based (pt x) p) (bq : Based (pt x) q) (h : Thin (p*q))
    {z w : Bits I} (hz : eval (pt z) (p*q) ≠ 0) (hw : eval (pt w) (p*q) ≠ 0) :
    eval (pt (mix p.vars z w)) (p*q) ≠ 0 := by
  have d := disjointThin bp bq h
  rw [map_mul] at hz hw ⊢
  rw [onVars (p := p) (h := pt z) (by intro i hi; simp [pt, mix, hi]),
      onVars (p := q) (h := pt w) (by
        intro i hi
        simp [pt, mix, show i ∉ p.vars from fun e => disjoint_left.mp d e hi])]
  exact mul_ne_zero (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hw)

variable [Fintype I]
theorem balance {z : Bits I} (h : fits P z) :
    (∑ i, (z (.inl i)).toNat) = ∑ i, (z (.inr i)).toNat := by
  rw [← Equiv.sum_comp P (fun i => (z (.inl i)).toNat)]
  exact sum_congr rfl fun i _ => congrArg Bool.toNat (h i)

theorem Expansion.cut (c : Chart E) (a : Expansion E (p*q)) (bp : Based (pt x) p)
    (bq : Based (pt x) q) (h : Thin (p*q)) (mem : P ∈ a.s) :
    internal P p.vars := by
  intro v
  obtain ⟨z,w,sw,uz,uw⟩ := stripes c (a.ok P mem) v
  let y := mix p.vars (make P z) (make P w)
  have hy : eval (pt y) (p*q) ≠ 0 :=
    mix_ne bp bq h (a.isolated mem z uz) (a.isolated mem w uw)
  obtain ⟨T,_,ht⟩ := a.compatible y hy
  have eq := balance ht
  rw [← Equiv.sum_comp P (fun i => (y (.inl i)).toNat)] at eq
  have other : ∀ i ∈ univ.erase v, (y (.inl (P i))).toNat = (y (.inr i)).toNat := by
    intro i hi
    have e := P.injective.ne (mem_erase.mp hi).1
    have hw : z (P i) = w (P i) := by_contra (fun he => e ((sw _).mp he))
    simp [y,mix,make,hw]
  have eq' := Finset.sum_congr rfl other
  rw [← add_sum_erase _ _ (mem_univ v), ← add_sum_erase _ (fun i => (y (.inr i)).toNat)
    (mem_univ v), eq'] at eq
  have ev := Nat.add_right_cancel eq
  have ne := (sw (P v)).mpr rfl
  by_cases l : Sum.inl (P v) ∈ p.vars <;> by_cases r : Sum.inr v ∈ p.vars <;>
    simp [y, mix, make, l, r] at ev ⊢ <;>
    cases he : z (P v) <;> cases hf : w (P v) <;> simp_all


theorem corners_ext (hp : Thin p) (hq : Thin q)
    (eq : ∀ z : Bits I, eval (pt z) p = eval (pt z) q) : p = q := by
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ => {-1,1})
  · intro i
    have h : (-1 : ℂ) ≠ 1 := by norm_num
    have hc : ({-1,1} : Finset ℂ).card = 2 := by simp [h]
    rw [hc]
    exact lt_of_le_of_lt (degreeOf_sub_le _ _ _) (Nat.lt_succ_of_le (max_le (hp i) (hq i)))
  · intro y hy
    let z : Bits I := fun i => decide (y i = 1)
    have e : y = pt z := by
      funext i
      have hi := hy i
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with hi | hi <;> norm_num [pt, z, hi]
    rw [e, map_sub, eq, sub_self]

omit [Fintype I] in
theorem mix_fits {S : Finset (Sites I)} {Q : Perm I} (hp : internal P S)
    (hq : internal Q S) (same : ∀ i, Sum.inr i ∈ S → Q i = P i)
    (hx : fits P x) (z : Bits I) : fits Q (mix S z x) ↔
    (∀ i, Sum.inr i ∈ S → z (.inl (P i)) = z (.inr i)) ∧ fits Q x := by
  constructor
  · intro h
    constructor
    · intro i hi
      have t := h i
      simp only [mix, ite_eq_left hi, ite_eq_left ((hp i).mpr hi), same i hi] at t
      exact t
    · intro i
      by_cases hi : Sum.inr i ∈ S
      · rw [same i hi, hx i]
      · simpa only [mix, ite_eq_right hi, ite_eq_right (mt (hq i).mp hi)] using h i
  · rintro ⟨hz, he⟩ i
    by_cases hi : Sum.inr i ∈ S
    · simp only [mix, ite_eq_left hi, ite_eq_left ((hp i).mpr hi), same i hi, hz i hi]
    · simp only [mix, ite_eq_right hi, ite_eq_right (mt (hq i).mp hi), he i]

theorem Expansion.switch (c : Chart E) (a : Expansion E (p*q)) (bp : Based (pt x) p)
    (bq : Based (pt x) q) (h : Thin (p*q)) (ne : bar p ≠ p) (hp : P ∈ a.s)
    (hx : fits P x) : ∃ Q ∈ a.s, ∃ j, Sum.inr j ∈ p.vars ∧ Q j ≠ P j := by
  by_contra! no
  have tp : Thin p := Thin.right (by rwa [mul_comm]) bq bp
  have ht : Thin (bar p) := fun i => by rw [degBar]; exact tp i
  apply ne
  apply corners_ext ht tp
  intro z
  have eq : eval (pt z) p = eval (pt (mix p.vars z x)) (p*q) := by
    rw [← spliced bp bq (disjointThin bp bq h) (pt z)]
    have eh : (fun i => if i ∈ p.vars then pt z i else pt x i) = pt (mix p.vars z x) := by
      funext i
      by_cases hi : i ∈ p.vars <;> simp [pt, mix, hi]
    rw [eh]
  rw [evalBar (realGrid (point_grid z)), eq]
  let good := ∀ i, Sum.inr i ∈ p.vars → z (.inl (P i)) = z (.inr i)
  have form : eval (pt (mix p.vars z x)) (p*q) = if good then (1 : ℂ) else 0 := by
    have h1 : eval (pt x) (p*q) = 1 := by
      rw [map_mul, show eval (pt x) p = 1 from bp, show eval (pt x) q = 1 from bq, one_mul]
    rw [a.value, ← h1, a.value]
    by_cases e : good
    · rw [ite_eq_left e]
      apply sum_congr rfl
      intro Q hQ
      have t : fits Q (mix p.vars z x) ↔ good ∧ fits Q x :=
        mix_fits (a.cut c bp bq h hp) (a.cut c bp bq h hQ) (no Q hQ) hx z
      simp only [t, e, true_and]
    · rw [ite_eq_right e]
      apply sum_eq_zero
      intro Q hQ
      exact ite_eq_right fun he => e ((mix_fits (a.cut c bp bq h hp)
        (a.cut c bp bq h hQ) (no Q hQ) hx z).mp he).1
  rw [form]
  split <;> simp


section Divisors
variable {ι : Type*} {y : ι → ℂ} {u v w : Poly ι} {n : ℕ}

def Part (y : ι → ℂ) (u v : Poly ι) := Based y v ∧ bar v ≠ v ∧ v ∣ u

omit [Fintype I] in
theorem Part.sub (b : Based y u) (h : Part y u v) : v.vars ⊆ u.vars := by
  obtain ⟨t,e⟩ := h.2.2
  have ht : t ≠ 0 := fun ht => b.ne (by rw [e,ht,mul_zero])
  intro i hi
  rw [memDeg] at hi
  rw [memDeg,e,degreeOf_mul_eq h.1.ne ht]
  omega

omit [Fintype I] in
theorem Split.parts (s : Split y u n) (t : Thin u) :
    ∃ f : Fin n → Poly ι, (∀ i, Part y u (f i)) ∧
      ∀ i j, i ≠ j → Disjoint (f i).vars (f j).vars := by
  induction s with
  | one => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | @real p q n _ bp _ tail ih =>
    obtain ⟨f,hf,d⟩ := ih (t.right bp tail.base)
    exact ⟨f, fun i => ⟨(hf i).1,(hf i).2.1, dvd_mul_of_dvd_right (hf i).2.2 _⟩, d⟩
  | @pair p q n _ bp ne tail ih =>
    obtain ⟨f,hf,d⟩ := ih (t.right bp tail.base)
    have sep (i : Fin n) : Disjoint p.vars (f i).vars :=
      (disjointThin bp tail.base t).mono_right ((hf i).sub tail.base)
    refine ⟨Fin.cons p f, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨bp,ne,dvd_mul_right _ _⟩
      | succ j =>
        simpa only [Fin.cons_succ] using (show Part y (p*q) (f j) from
          ⟨(hf j).1, (hf j).2.1, dvd_mul_of_dvd_right (hf j).2.2 _⟩)
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [Fin.cons_zero, Fin.cons_succ, ne_eq, Fin.succ_inj]
      · exact fun e => (e trivial).elim
      · exact fun _ => sep _
      · exact fun _ => (sep _).symm
      · exact d _ _
end Divisors

theorem Expansion.packing (c : Chart E) (a : Expansion E f) (t : Thin f)
    {n : ℕ} (h : Split (pt x) f n) : Pack E n := by
  obtain ⟨P,hP,hx⟩ := a.compatible x (by rw [show eval (pt x) f = 1 from h.base]; exact one_ne_zero)
  obtain ⟨g,hg,d⟩ := h.parts t
  refine ⟨P,fun i => (g i).vars,a.ok _ hP,d,?_⟩
  intro i
  obtain ⟨bp,ne,q,e⟩ := hg i
  have bq : Based (pt x) q := by
    have b := h.base
    unfold Based at *
    rwa [e,map_mul,bp,one_mul] at b
  subst f
  obtain ⟨Q,hQ,sw⟩ := a.switch c bp bq t ne hP hx
  exact ⟨a.cut c bp bq t hP,Q,a.ok _ hQ,a.cut c bp bq t hQ,sw⟩

/-- The exact ambient fiber exponent is realized by simultaneous switches. -/
theorem honeycomb_upper (c : Chart E) (a : Expansion E f) (t : Thin f)
    (b : Based (pt x) f) : ∃ n, Pack E n ∧
    ∃ s : Finset (Poly (Sites I)), s.card = 2^n ∧
      ∀ g, g ∈ s ↔ Based (pt x) g ∧ Thin g ∧ Same g f := by
  obtain ⟨n,h⟩ := split_exists b
  exact ⟨n,a.packing c t h,xz_fiber (point_grid x) t h⟩

assert_kernel_only Expansion.cut
assert_kernel_only Expansion.switch
assert_kernel_only honeycomb_upper
end
end TetraStereo.Clar
