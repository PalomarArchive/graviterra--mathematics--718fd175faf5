module

public import TetraStereo.Combinatorics.UniversalMolClarSpan
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-! # Orthogonal extremizers by an isotropic vector in each complex factor -/
namespace TetraStereo.Clar
open Finset Equiv MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {x : Bits I} {p q : Poly (Sites I)}

def traceZ (p : Poly (Sites I)) : ℂ := ∑ z : Bits I, eval (pt z) p

theorem traceBar (p : Poly (Sites I)) : traceZ (bar p) = conj (traceZ p) := by
  unfold traceZ
  rw [map_sum]
  exact sum_congr rfl fun z _ => evalBar (realGrid (point_grid z)) p

theorem trace_pos (tp : Thin p) (np : p ≠ 0) : traceZ (p * bar p) ≠ 0 := by
  have e : traceZ (p * bar p) = (total p : ℂ) := by
    unfold traceZ total
    rw [Complex.ofReal_sum]
    apply sum_congr rfl
    intro z _
    rw [map_mul,evalBar (realGrid (point_grid z)),Complex.normSq_eq_conj_mul_self,mul_comm]
  rw [e]
  exact Complex.ofReal_ne_zero.mpr (total_pos tp np).ne'

omit [Fintype I] in
theorem quadratic_root (a b c : ℂ) (hb : b ≠ 0) :
    ∃ z : ℂ, a + 2*z*b + z^2*c = 0 := by
  by_cases hc : c = 0
  · refine ⟨-a / (2*b),?_⟩
    rw [hc]
    field_simp
    ring
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (b^2-a*c) (n := 2) (by decide)
  refine ⟨(t-b)/c,?_⟩
  field_simp
  linear_combination ht

theorem isotropic (bp : Based (pt x) p) (tp : Thin p) (ne : bar p ≠ p) :
    ∃ r, r ≠ 0 ∧ Hull (Sol (pt x) p) r ∧ Hull (Sol (pt x) p) (bar r) ∧
    traceZ (r*r) = 0 := by
  have bb : Based (pt x) (bar p) := by
    unfold Based
    rw [evalBar (realGrid (point_grid x)),show eval (pt x) p = 1 from bp,map_one]
  obtain ⟨z,hz⟩ := quadratic_root (traceZ (p*p)) (traceZ (p*bar p))
    (traceZ (bar p*bar p)) (trace_pos tp bp.ne)
  have hp : Hull (Sol (pt x) p) p := .atom ⟨bp,rfl⟩
  have hq : Hull (Sol (pt x) p) (bar p) := .atom ⟨bb,normBar p⟩
  refine ⟨p+C z*bar p,?_,.add hp (.scale z hq),?_,?_⟩
  · intro e
    have h := congrArg (eval (pt x)) e
    rw [map_add,map_mul,eval_C,show eval (pt x) p = 1 from bp,
      show eval (pt x) (bar p) = 1 from bb,mul_one,map_zero] at h
    have he : z = -1 := eq_neg_of_add_eq_zero_right h
    rw [he,map_neg,map_one,neg_mul,one_mul,← sub_eq_add_neg] at e
    exact ne (sub_eq_zero.mp e).symm
  · rw [map_add,map_mul,twice,show bar (C z : Poly (Sites I)) = C (conj z) by simp [bar]]
    exact .add hq (.scale _ hp)
  · rw [← hz]
    simp only [traceZ, map_add,map_mul,eval_C,Finset.mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring

def reshuffle (S : Finset (Sites I)) : Bits I × Bits I ≃ Bits I × Bits I where
  toFun z := (mix S z.1 z.2,mix S z.2 z.1)
  invFun z := (mix S z.1 z.2,mix S z.2 z.1)
  left_inv z := by apply Prod.ext <;> funext i <;> by_cases h : i ∈ S <;> simp [mix,h]
  right_inv z := by apply Prod.ext <;> funext i <;> by_cases h : i ∈ S <;> simp [mix,h]

theorem trace_zero (d : Disjoint p.vars q.vars) (h : traceZ p = 0 ∨ traceZ q = 0) :
    traceZ (p*q) = 0 := by
  let F (w : Bits I × Bits I) := eval (pt w.1) p * eval (pt w.2) q
  let G (w : Bits I × Bits I) := eval (pt w.1) (p*q)
  have e : ∑ w, G w = ∑ w, F w := by
    apply Fintype.sum_equiv (reshuffle p.vars)
    rintro ⟨z,y⟩
    change eval (pt z) (p*q) =
      eval (pt (mix p.vars z y)) p * eval (pt (mix p.vars y z)) q
    rw [map_mul,onVars (p := p) (g := pt (mix p.vars z y)) (h := pt z)
      (by intro i hi; simp [pt,mix,hi]),
      onVars (p := q) (g := pt (mix p.vars y z)) (h := pt z)
      (by intro i hi; simp [pt,mix,show i ∉ p.vars from fun e => disjoint_left.mp d e hi])]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  have ee : (Fintype.card (Bits I) : ℂ) * traceZ (p*q) = traceZ p * traceZ q := by
    simpa only [G,F,sum_const,card_univ,nsmul_eq_mul,traceZ,← Finset.mul_sum,
      ← Finset.sum_mul] using e
  have nz : (Fintype.card (Bits I) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact (mul_eq_zero.mp (ee.trans (mul_eq_zero.mpr h))).resolve_left nz


structure Family {α : Type} (x : Bits I) (p : Poly (Sites I)) (f : α → Poly (Sites I)) : Prop where
  member : ∀ i, Hull (Sol (pt x) p) (f i)
  nz : ∀ i, f i ≠ 0
  same : ∀ i j, normSq (f i) = normSq (f j)
  ortho : ∀ i j, i ≠ j → traceZ (f i * bar (f j)) = 0

variable {α β : Type} {u : α → Poly (Sites I)} {v : β → Poly (Sites I)}

omit [Fintype I] in
theorem Hull.product {a b : Poly (Sites I)}
    (ha : Hull (Sol (pt x) p) a) (hb : Hull (Sol (pt x) q) b) :
    Hull (Sol (pt x) (p*q)) (a*b) := by
  have pair (r s : Poly (Sites I)) (hr : Sol (pt x) p r) (hs : Sol (pt x) q s) :
      Sol (pt x) (p*q) (r*s) := by
    refine ⟨?_,by rw [normProd,hr.2,hs.2,← normProd]⟩
    unfold Based
    rw [map_mul,show eval (pt x) r = 1 from hr.1,show eval (pt x) s = 1 from hs.1,one_mul]
  induction ha with
  | atom h => exact hb.times _ fun _ hs => pair _ _ h hs
  | zero => rw [zero_mul]; exact .zero
  | add _ _ ih ih' => rw [add_mul]; exact .add ih ih'
  | scale c _ ih => rw [mul_assoc]; exact .scale c ih

theorem Family.vars (h : Family x p u) (bp : Based (pt x) p) (i j : α) :
    (u i*bar (u j)).vars ⊆ p.vars := by
  intro k hk
  rw [memDeg] at hk ⊢
  have b := degreeOf_mul_le k (u i) (bar (u j))
  rw [degBar] at b
  have l := (h.member i).bound bp k
  have r := (h.member j).bound bp k
  omega

theorem Family.tensor (hu : Family x p u) (hv : Family x q v)
    (bp : Based (pt x) p) (bq : Based (pt x) q) (t : Thin (p*q)) :
    Family x (p*q) (fun z : α × β => u z.1 * v z.2) := by
  refine ⟨fun i => (hu.member _).product (hv.member _),
    fun i => mul_ne_zero (hu.nz _) (hv.nz _),?_,?_⟩
  · intro i j
    rw [normProd,normProd,hu.same i.1 j.1,hv.same i.2 j.2]
  · intro i j ne
    rw [map_mul,mul_mul_mul_comm]
    apply trace_zero ((disjointThin bp bq t).mono (hu.vars bp _ _) (hv.vars bq _ _))
    by_cases e : i.1 = j.1
    · exact .inr (hv.ortho _ _ fun f => ne (Prod.ext e f))
    · exact .inl (hu.ortho _ _ e)

theorem singleton_family (bp : Based (pt x) p) : Family x p (fun _ : Unit => p) :=
  ⟨fun _ => .atom ⟨bp,rfl⟩,fun _ => bp.ne,fun _ _ => rfl,
    fun i j h => (h (Subsingleton.elim i j)).elim⟩

theorem two_family (bp : Based (pt x) p) (tp : Thin p) (ne : bar p ≠ p) :
    ∃ u : Bool → Poly (Sites I), Family x p u := by
  obtain ⟨r,hr,a,b,e⟩ := isotropic bp tp ne
  have he : traceZ (bar r * bar r) = 0 := by rw [← map_mul,traceBar,e,map_zero]
  have hn : bar r ≠ 0 := fun h => hr (by simpa using congrArg bar h)
  refine ⟨fun j => if j then bar r else r, ?_, ?_, ?_, ?_⟩
  · intro i; cases i <;> simp [a,b]
  · intro i; cases i <;> simp [hr,hn]
  · intro i j; cases i <;> cases j <;> simp
  · intro i j h; cases i <;> cases j <;> simp_all

theorem Split.orthogonal {n : ℕ} (s : Split (pt x) p n) (tp : Thin p) :
    ∃ (A : Type) (_ : Fintype A) (f : A → Poly (Sites I)),
      Family x p f ∧ Fintype.card A = 2^n := by
  induction s with
  | one => exact ⟨Unit,inferInstance,_,singleton_family (by simp [Based]),by simp⟩
  | @real p q n prime bp e tail ih =>
    obtain ⟨A,hA,f,hf,card⟩ := ih (tp.right bp tail.base)
    exact ⟨Unit × A,inferInstance,_,(singleton_family bp).tensor hf bp tail.base tp,
      by simp [card]⟩
  | @pair p q n prime bp e tail ih =>
    obtain ⟨A,hA,f,hf,card⟩ := ih (tp.right bp tail.base)
    obtain ⟨g,hg⟩ := two_family bp (Thin.right (by rwa [mul_comm]) tail.base bp) e
    exact ⟨Bool × A,inferInstance,_,hg.tensor hf bp tail.base tp,
      by simp [card,pow_succ,mul_comm]⟩

theorem Family.distinct (h : Family x p u) (bp : Based (pt x) p) (tp : Thin p) :
    Function.Injective u := by
  intro i j e
  by_contra ne
  have he := h.ortho i j ne
  rw [e] at he
  exact trace_pos (fun k => ((h.member j).bound bp k).trans (tp k)) (h.nz j) he

/-- One can realize the size of *each* fiber by an orthogonal family.
The family's common data can differ from the starting state's data. -/
theorem orthogonal_realization {n : ℕ} {E : I → I → Prop} (c : Chart E)
    (a : Expansion E p) (tp : Thin p) (s : Split (pt x) p n) :
    ∃ S : Finset (Poly (Sites I)), S.card = 2^n ∧
    (∀ r ∈ S, Thin r ∧ r ≠ 0 ∧ Nonempty (Expansion E r)) ∧
    ∀ r ∈ S, ∀ t ∈ S, BornEq r t ∧ (r ≠ t → traceZ (r * bar t) = 0) := by
  obtain ⟨A,hA,f,hf,card⟩ := s.orthogonal tp
  have thin (i : A) : Thin (f i) := fun k => ((hf.member i).bound s.base k).trans (tp k)
  refine ⟨univ.image f,?_,?_,?_⟩
  · rw [card_image_of_injective _ (hf.distinct s.base tp),card_univ,card]
  · intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    refine ⟨thin i,hf.nz i,BondSpace.expansion (Hull.bind (hf.member i) ?_)⟩
    intro u hu
    obtain ⟨v,w,bv,bw,he,rfl⟩ := s.two (realGrid (point_grid x)) hu
    subst p
    exact a.flipped c bv bw tp
  · intro r hr t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    have eq := (readout (thin i) (thin j)).mpr (hf.same i j)
    exact ⟨eq.born (thin i) (thin j),fun ne => hf.ortho i j (fun e => ne (congrArg f e))⟩

assert_kernel_only isotropic
assert_kernel_only trace_zero
assert_kernel_only orthogonal_realization
end
end TetraStereo.Clar
