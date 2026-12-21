module

public import TetraStereo.Combinatorics.UniversalMolClarReal
public import TetraStereo.Combinatorics.UniversalMolClarSpan
public import Mathlib.Data.Finset.Sym

@[expose] public section

/-! # Incidence columns recover all real product-probe data

A column is indexed by the multiset of the two left neighbours of
each right site. Its extension to arbitrary probe variables is a
product of bond factors, independent of how the two drawings are
recovered from the multiset. This linear argument works for mixed
states and does not require factoring their amplitude polynomials.
-/
namespace TetraStereo.Clar.Columns
open Finset Equiv MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → I → Prop}

def code (P Q : Perm I) (i : I) : Sym2 I := s(P i,Q i)
abbrev Double (E : I → I → Prop) := {d : I → Sym2 I //
  ∃ w : Perm I × Perm I, Allowed E w.1 ∧ Allowed E w.2 ∧ code w.1 w.2 = d}

def pair (d : Double E) : Perm I × Perm I := d.property.choose

def compatible (d : Double E) (z : Bits I) :=
  fits (pair d).1 z ∧ fits (pair d).2 z

def entry (d : Double E) (z : Bits I) : ℂ := if compatible d z then 1 else 0

variable [Fintype I] {f g : Poly (Sites I)}

def column (d : Double E) : Poly (Sites I) := dimer (pair d).1 * dimer (pair d).2

theorem corner (d : Double E) (z : Bits I) : eval (pt z) (column d) = entry d z := by
  simp only [column,map_mul,eval_dimer,entry,compatible]
  split_ifs <;> simp_all

theorem factor (P Q : Perm I) (d : Double E) (h : code P Q = d.val) :
    dimer P * dimer Q = column d := by
  have e : code P Q = code (pair d).1 (pair d).2 :=
    h.trans d.property.choose_spec.2.2.symm
  simp only [column,dimer,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rcases Sym2.eq_iff.mp (congrFun e i) with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  · rw [a,b,mul_comm]

def Generated (E : I → I → Prop) :=
  Hull (fun p => ∃ d : Double E, p = column d)

theorem product (hf : BondSpace E f) (hg : BondSpace E g) :
    Generated E (f * bar g) := by
  unfold BondSpace at hf hg
  unfold Generated
  induction hf with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ ha hb => rw [add_mul]; exact .add ha hb
  | scale c _ h => rw [mul_assoc]; exact .scale c h
  | atom a =>
    obtain ⟨P,hp,rfl⟩ := a
    induction hg with
    | zero => rw [map_zero,mul_zero]; exact .zero
    | add _ _ ha hb => rw [map_add,mul_add]; exact .add ha hb
    | scale c _ h =>
      rw [map_mul,show bar (C c : Poly (Sites I)) = C (conj c) by simp [bar],mul_left_comm]
      exact .scale _ h
    | atom a =>
      obtain ⟨Q,hq,rfl⟩ := a
      let d : Double E := ⟨code P Q,⟨(P,Q),hp,hq,rfl⟩⟩
      rw [bar_dimer]
      exact .atom ⟨d,factor P Q d rfl⟩

theorem coefficients (h : Generated E f) :
    ∃ a : Double E → ℂ, f = ∑ d, C (a d) * column d := by
  unfold Generated at h
  induction h with
  | zero => exact ⟨fun _ => 0,by simp⟩
  | atom h =>
    obtain ⟨d,rfl⟩ := h
    refine ⟨fun t => if t = d then 1 else 0,?_⟩
    rw [sum_eq_single_of_mem d (mem_univ _)]
    · simp
    · intro i _ ne
      simp [ne]
  | add _ _ ha hb =>
    obtain ⟨a,rfl⟩ := ha
    obtain ⟨b,rfl⟩ := hb
    exact ⟨fun d => a d + b d,by simp only [map_add,add_mul,sum_add_distrib]⟩
  | scale c _ h =>
    obtain ⟨a,rfl⟩ := h
    exact ⟨fun d => c * a d,by simp only [map_mul,Finset.mul_sum,mul_assoc]⟩

/-- The ordinary full-column-rank condition on a 0/1 matrix. -/
def Independent (E : I → I → Prop) :=
  ∀ a : Double E → ℂ, (∀ z, ∑ d, a d * entry d z = 0) → ∀ d, a d = 0

theorem inversion (rank : Independent E) (hf : Generated E f) (hg : Generated E g)
    (eq : ∀ z, eval (pt z) f = eval (pt z) g) : f = g := by
  obtain ⟨a,rfl⟩ := coefficients hf
  obtain ⟨b,rfl⟩ := coefficients hg
  have he (z : Bits I) : ∑ d, (a d - b d) * entry d z = 0 := by
    simp only [sub_mul,sum_sub_distrib,sub_eq_zero]
    simpa only [map_sum,map_mul,eval_C,corner] using eq z
  have h : a = b := funext fun d => sub_eq_zero.mp (rank _ he d)
  rw [h]

assert_kernel_only factor
assert_kernel_only inversion


variable {J K : Type*} [Fintype J] [Fintype K]

def response (w : J → ℂ) (A : J → Poly (Sites I)) (l : List (Sites I))
    (x : Sites I → ℂ) :=
  ∑ j, w j * square (minus l (fun y => eval y (A j)) x)

def intensity (w : J → ℂ) (A : J → Poly (Sites I)) :=
  ∑ j, C (w j) * normSq (A j)

theorem in_span (w : J → ℂ) {A : J → Poly (Sites I)} (h : ∀ j, BondSpace E (A j)) :
    Generated E (intensity w A) :=
  Hull.sum _ _ fun j _ => .scale _ (product (h j) (h j))

omit [Fintype I] in
theorem real_eval (w : J → ℂ) (A : J → Poly (Sites I)) {x : Sites I → ℂ}
    (hx : ∀ i, conj (x i) = x i) :
    eval x (intensity w A) = response w A [] x := by
  simp only [intensity,response,map_sum,map_mul,eval_C,normSq,evalBar hx,minus,square]

omit [Fintype I] in
theorem response_step (w : J → ℂ) {A : J → Poly (Sites I)} (t : ∀ j, Thin (A j))
    (i : Sites I) (l : List (Sites I)) (hi : i ∉ l) (x : Sites I → ℂ) :
    response w A (i::l) x = (response w A l (Function.update x i 1) +
      response w A l (Function.update x i (-1))) / 2 -
      response w A l (Function.update x i 0) := by
  simp only [response,← sum_add_distrib,div_eq_mul_inv,Finset.sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [minus,parallelogram _ _ _ (minus_affine (affine (t j) i) l hi x)]
  rw [mul_sub,div_eq_mul_inv,← mul_assoc,mul_add]
  congr 12 <;> apply Subsingleton.elim

theorem thin (hf : BondSpace E f) : Thin f := by
  unfold BondSpace at hf
  induction hf with
  | atom a =>
    obtain ⟨P,_,rfl⟩ := a
    exact thin_dimer _
  | zero => intro i; simp
  | add _ _ ha hb => exact fun i => (degreeOf_add_le ..).trans (max_le (ha i) (hb i))
  | scale _ _ h => exact fun i => (degreeOf_C_mul_le ..).trans (h i)

/-- Arbitrary weights include signed differences, statistical mixtures
and unnormalized raw intensities. The tested probe variables can be
any real numbers. The list records half-differences at X-minus sites. -/
theorem transfer (rank : Independent E)
    (w : J → ℂ) (v : K → ℂ) {A : J → Poly (Sites I)} {B : K → Poly (Sites I)}
    (ha : ∀ j, BondSpace E (A j)) (hb : ∀ k, BondSpace E (B k))
    (e : ∀ z, response w A [] (pt z) = response v B [] (pt z))
    (l : List (Sites I)) (hl : l.Nodup) (x : Sites I → ℂ) (hx : ∀ i, conj (x i) = x i) :
    response w A l x = response v B l x := by
  induction l generalizing x with
  | nil =>
    have h := inversion rank (in_span w ha) (in_span v hb) (fun z => by
      rw [real_eval _ _ (realGrid (point_grid z)),real_eval _ _ (realGrid (point_grid z)),e])
    rw [← real_eval w A hx,← real_eval v B hx,h]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    have up (u : ℂ) (hu : conj u = u) (k : Sites I) :
        conj (Function.update x i u k) = Function.update x i u k := by
      by_cases h : k = i
      · rwa [h,Function.update_self]
      · rw [Function.update_of_ne h,hx]
    rw [response_step w (fun j => thin (ha j)) i l hl.1,
        response_step v (fun j => thin (hb j)) i l hl.1,
        ih hl.2 _ (up 1 (by simp)),ih hl.2 _ (up (-1) (by simp)),ih hl.2 _ (up 0 (by simp))]

def weight (p : Poly (Sites I)) : Unit → ℂ := fun _ => (total p : ℂ)⁻¹

theorem prob_response (p : Poly (Sites I)) (l : List (Sites I)) (x : Sites I → ℂ) :
    (prob p l x : ℂ) = ((2 : ℂ) ^ (univ.filter fun i => x i = 0).card) *
      response (weight p) (fun _ => p) l x := by
  simp [prob,response,weight,square,Complex.normSq_eq_conj_mul_self]
  ring

/-- The two pure-state experiments have exactly the same fibers in
the matching span, including when inputs are not normalized. -/
theorem pure_iff (rank : Independent E) (hf : BondSpace E f) (hg : BondSpace E g) :
    BornEq f g ↔ ∀ z, prob f [] (pt z) = prob g [] (pt z) := by
  constructor
  · exact fun e z => e [] (by simp) _ (point_grid z) (by simp)
  · intro e l hl y hy _
    have h (z : Bits I) := congrArg Complex.ofReal (e z)
    simp only [prob_response] at h
    have eq := transfer rank (weight f) (weight g) (fun _ => hf) (fun _ => hg)
      (fun z => mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (2:ℂ) ≠ 0)) (h z))
      l hl y (realGrid hy)
    apply Complex.ofReal_injective
    rw [prob_response,prob_response,eq]

theorem real_mixture (rank : Independent E) (hf : BondSpace E f)
    (rf : bar f = f) (nf : f ≠ 0)
    {A : J → Poly (Sites I)} (ha : ∀ j, BondSpace E (A j))
    (e : ∀ z, ∑ j, square (eval (pt z) (A j)) = square (eval (pt z) f)) :
    ∃ c : J → ℂ, (∀ j, A j = C (c j) * f) ∧ ∑ j, Complex.normSq (c j) = 1 := by
  obtain ⟨z,nz⟩ := anchor_exists (thin hf) nf
  refine RealTarget.recovery A (thin hf) (fun j => thin (ha j)) rf ?_ (point_grid z) nz
  intro y hy
  have sol := transfer rank (fun _ : J => 1) (fun _ : Unit => 1) ha (fun _ => hf)
    (fun w => by simpa [response,minus] using e w) [] (by simp) y (realGrid hy)
  simpa [response,minus] using sol

assert_kernel_only transfer
assert_kernel_only pure_iff
assert_kernel_only real_mixture

end
end TetraStereo.Clar.Columns
