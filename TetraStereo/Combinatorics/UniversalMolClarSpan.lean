module

public import TetraStereo.Combinatorics.UniversalMolClarReadout
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-! # Conjugation choices stay in the original valence-bond space -/
namespace TetraStereo.Clar
open Equiv Finset MvPolynomial
open scoped ComplexConjugate Classical
noncomputable section

variable {ι : Type*}

inductive Hull (S : Poly ι → Prop) : Poly ι → Prop
  | atom {p} : S p → Hull S p
  | zero : Hull S 0
  | add {p q} : Hull S p → Hull S q → Hull S (p+q)
  | scale {p} (c : ℂ) : Hull S p → Hull S (C c * p)

theorem Hull.sum {S : Poly ι → Prop} {α : Type*} (s : Finset α) (F : α → Poly ι)
    (h : ∀ a ∈ s, Hull S (F a)) : Hull S (∑ a ∈ s, F a) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Hull.zero (S := S))
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact .add (h _ (mem_insert_self _ _)) (ih fun b hb => h b (mem_insert_of_mem hb))

theorem Hull.bind {S T : Poly ι → Prop} {p : Poly ι}
    (h : Hull S p) (k : ∀ u, S u → Hull T u) : Hull T p := by
  induction h with
  | atom a => exact k _ a
  | zero => exact .zero
  | add _ _ ih ih' => exact .add ih ih'
  | scale c _ ih => exact .scale c ih

theorem Hull.times {S T : Poly ι → Prop} {p : Poly ι} (h : Hull S p)
    (v : Poly ι) (k : ∀ u, S u → T (v*u)) : Hull T (v*p) := by
  induction h with
  | atom a => exact .atom (k _ a)
  | zero => rw [mul_zero]; exact .zero
  | add _ _ ih ih' => rw [mul_add]; exact .add ih ih'
  | scale c _ ih => rw [mul_left_comm]; exact .scale c ih

theorem Hull.bound {x : ι → ℂ} {p q : Poly ι} (bp : Based x p)
    (h : Hull (Sol x p) q) (i : ι) : q.degreeOf i ≤ p.degreeOf i := by
  induction h with
  | atom a => exact (same_degree a.1 bp a.2 i).le
  | zero => simp
  | add _ _ ih ih' => exact (degreeOf_add_le ..).trans (max_le ih ih')
  | scale c _ ih => exact (degreeOf_C_mul_le ..).trans ih

theorem Split.two {x : ι → ℂ} {p g : Poly ι} {n : ℕ}
    (h : Split x p n) (hx : ∀ i, conj (x i) = x i) (sg : Sol x p g) :
    ∃ a b, Based x a ∧ Based x b ∧ p = a*b ∧ g = bar a*b := by
  induction h generalizing g with
  | one =>
    have he := unit_unique sg.1 (IsUnit.of_mul_eq_one (bar g) (by simpa [normSq] using sg.2))
    exact ⟨1,1,by simp [Based],by simp [Based],by simp,by simp [he]⟩
  | @real p q n prime bp eq tail ih | @pair p q n prime bp eq tail ih =>
    rcases (peel hx prime bp g).mp sg with ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩
    · obtain ⟨a,b,ha,hb,rfl,rfl⟩ := ih ht
      exact ⟨a,p*b,ha,by unfold Based at *; rw [map_mul,bp,hb,one_mul],
        by ring,by ring⟩
    · obtain ⟨a,b,ha,hb,rfl,rfl⟩ := ih ht
      exact ⟨p*a,b,by unfold Based at *; rw [map_mul,bp,ha,one_mul],hb,
        by ring,by rw [map_mul,mul_assoc]⟩

variable {I : Type*} [Fintype I] {E : I → I → Prop} {x : Bits I} {p q : Poly (Sites I)}

def BondSpace (E : I → I → Prop) := Hull (fun f => ∃ P, Allowed E P ∧ f = dimer P)

theorem BondSpace.expansion (h : BondSpace E p) : Nonempty (Expansion E p) := by
  suffices h' : ∃ a : Perm I → ℂ, (∀ P, a P ≠ 0 → Allowed E P) ∧
      ∀ z, eval (pt z) p = ∑ P, if fits P z then a P else 0 by
    obtain ⟨a,ok,val⟩ := h'
    refine ⟨univ.filter (fun P => a P ≠ 0),a,fun P hP => ok P (mem_filter.mp hP).2,
      fun P hP => (mem_filter.mp hP).2,?_⟩
    intro z
    rw [val, sum_filter]
    exact sum_congr rfl fun P _ => by by_cases e : a P = 0 <;> simp [e]
  unfold BondSpace at h
  induction h with
  | atom a =>
    obtain ⟨P,hp,rfl⟩ := a
    refine ⟨fun Q => if Q = P then 1 else 0,?_,?_⟩
    · intro Q h
      by_cases e : Q = P
      · exact e.symm ▸ hp
      · simp [e] at h
    · intro z
      rw [eval_dimer,sum_eq_single_of_mem P (mem_univ _)]
      · simp
      · intro Q _ ne
        simp [ne]
  | zero => exact ⟨fun _ => 0,by simp, by simp⟩
  | add _ _ ih ih' =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := ih'
    refine ⟨fun P => a P + b P,?_,?_⟩
    · intro P h
      by_cases e : a P = 0
      · exact hb _ (by simpa [e] using h)
      · exact ha _ e
    · intro z
      rw [map_add,ea,eb,← sum_add_distrib]
      exact sum_congr rfl fun P _ => by split <;> simp
  | scale c _ ih =>
    obtain ⟨a,ha,ea⟩ := ih
    refine ⟨fun P => c * a P,fun P h => ha P (right_ne_zero_of_mul h),?_⟩
    intro z
    rw [map_mul,eval_C,ea,mul_sum]
    exact sum_congr rfl fun P _ => by split <;> simp

theorem glued {P Q : Perm I} {S : Finset (Sites I)}
    (hp : Allowed E P) (hq : Allowed E Q) (ip : internal P S) (iq : internal Q S) :
    ∃ T : Perm I, Allowed E T ∧ ∀ z,
    (fits P (mix S z x) ∧ fits Q (mix S x z)) ↔
      fits T z ∧
      (∀ j, Sum.inr j ∉ S → x (.inl (P j)) = x (.inr j)) ∧
      (∀ j, Sum.inr j ∈ S → x (.inl (Q j)) = x (.inr j)) := by
  let T (j : I) := if Sum.inr j ∈ S then P j else Q j
  have inside (j : I) : Sum.inl (T j) ∈ S ↔ Sum.inr j ∈ S := by
    unfold T
    split
    · exact ip j
    · exact iq j
  have inj : Function.Injective T := by
    intro i j e
    have mem : Sum.inr i ∈ S ↔ Sum.inr j ∈ S := by rw [← inside, e, inside]
    by_cases hi : Sum.inr i ∈ S
    · exact P.injective (by simpa [T,hi,mem.mp hi] using e)
    · exact Q.injective (by simpa [T,hi,mt mem.mpr hi] using e)
  refine ⟨Equiv.ofBijective T (Finite.injective_iff_bijective.mp inj),?_,?_⟩
  · intro j
    change E j (T j)
    unfold T
    split
    · exact hp j
    · exact hq j
  intro z
  simp only [fits,mix,ip _,iq _,Equiv.ofBijective_apply,T]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨fun i => ?_,fun i hi => ?_,fun i hi => ?_⟩
    · by_cases h : Sum.inr i ∈ S
      · simpa [h] using a i
      · simpa [h] using b i
    · simpa [hi] using a i
    · simpa [hi] using b i
  · rintro ⟨a,b,c⟩
    constructor <;> intro i <;> by_cases h : Sum.inr i ∈ S
    · simpa [h] using a i
    · simpa [h] using b i h
    · simpa [h] using c i h
    · simpa [h] using a i


theorem glue_term {P Q : Perm I} {S : Finset (Sites I)}
    (hp : Allowed E P) (hq : Allowed E Q) (ip : internal P S) (iq : internal Q S)
    (x : Bits I) (u v : ℂ) :
    ∃ f : Poly (Sites I), BondSpace E f ∧ Thin f ∧ ∀ z,
      eval (pt z) f = conj (if fits P (mix S z x) then u else 0) *
        (if fits Q (mix S x z) then v else 0) := by
  obtain ⟨T,ht,e⟩ := glued (x := x) hp hq ip iq
  let good := (∀ j, Sum.inr j ∉ S → x (.inl (P j)) = x (.inr j)) ∧
    (∀ j, Sum.inr j ∈ S → x (.inl (Q j)) = x (.inr j))
  let c := if good then conj u * v else 0
  refine ⟨C c * dimer T,.scale c (.atom ⟨T,ht,rfl⟩),
    fun i => (degreeOf_C_mul_le _ _ _).trans (thin_dimer T i),?_⟩
  intro z
  rw [map_mul,eval_C,eval_dimer]
  have h : (fits P (mix S z x) ∧ fits Q (mix S x z)) ↔ fits T z ∧ good := e z
  change (if good then _ else _) * _ = _
  split_ifs <;> simp_all

theorem Expansion.flipped (c : Chart E) (a : Expansion E (p*q))
    (bp : Based (pt x) p) (bq : Based (pt x) q) (h : Thin (p*q)) :
    BondSpace E (bar p * q) := by
  have sep := disjointThin bp bq h
  have eq (z : Bits I) : eval (pt z) (bar p*q) =
      conj (eval (pt (mix p.vars z x)) (p*q)) * eval (pt (mix p.vars x z)) (p*q) := by
    have v (t w : Bits I) : eval (pt (mix p.vars t w)) (p*q) =
        eval (pt t) p * eval (pt w) q := by
      rw [map_mul,onVars (p := p) (h := pt t) (by intro i hi; simp [pt,mix,hi]),
        onVars (p := q) (h := pt w) (by
          intro i hi
          simp [pt,mix,show i ∉ p.vars from fun e => disjoint_left.mp sep e hi])]
    rw [v,v,map_mul,evalBar (realGrid (point_grid z)), show eval (pt x) p = 1 from bp,
      show eval (pt x) q = 1 from bq, mul_one,one_mul]
  choose F k using fun (P Q : ↥a.s) =>
    glue_term (a.ok _ P.2) (a.ok _ Q.2) (a.cut c bp bq h P.2)
      (a.cut c bp bq h Q.2) x (a.a P.1) (a.a Q.1)
  have he : bar p*q = ∑ P, ∑ Q, F P Q := by
    apply corners_ext
    · intro i
      have ht := h i
      rw [degreeOf_mul_eq bp.ne bq.ne] at ht
      exact (degreeOf_mul_le ..).trans (by rw [degBar]; exact ht)
    · intro i
      apply (degreeOf_sum_le ..).trans
      apply Finset.sup_le
      intro P _
      apply (degreeOf_sum_le ..).trans
      exact Finset.sup_le fun Q _ => (k P Q).2.1 i
    · intro z
      rw [eq, a.value, a.value, ← sum_attach, ← sum_attach a.s]
      simp only [attach_eq_univ, map_sum, Finset.sum_mul,Finset.mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro P _
      apply sum_congr rfl
      exact fun Q _ => ((k P Q).2.2 z).symm
  rw [he]
  exact .sum _ _ fun P _ => .sum _ _ fun Q _ => (k P Q).1

/-- Pointwise count in the matching span, simultaneously exhaustive among
all pure ambient competitors, in the chart anchored at x. -/
theorem exact_fiber (c : Chart E) (a : Expansion E p) (tp : Thin p)
    {n : ℕ} (h : Split (pt x) p n) :
    Pack E n ∧ ∃ s : Finset (Poly (Sites I)), s.card = 2^n ∧
    (∀ g, g ∈ s ↔ Based (pt x) g ∧ Thin g ∧ BornEq g p) ∧
    ∀ g ∈ s, Nonempty (Expansion E g) := by
  obtain ⟨s,card,spec⟩ := h.count (realGrid (point_grid x)) tp
  refine ⟨a.packing c tp h,s,card,?_,?_⟩
  · intro g
    rw [spec]
    constructor
    · rintro ⟨bg,e⟩
      have tg : Thin g := fun i => (same_degree bg h.base e i).trans_le (tp i)
      exact ⟨bg,tg,((readout tg tp).mpr e).born tg tp⟩
    · rintro ⟨bg,tg,eq⟩
      have hs := (born_scale tp tg bg.ne h.base eq).2
      have bs : scaleAt x g = g := by simp [scaleAt,show eval (pt x) g = 1 from bg]
      rw [bs] at hs
      exact ⟨bg,(readout tg tp).mp hs⟩
  · intro g hg
    obtain ⟨u,v,bu,bv,rfl,rfl⟩ := h.two (realGrid (point_grid x)) ((spec g).mp hg)
    exact (a.flipped c bu bv tp).expansion

assert_kernel_only Split.two
assert_kernel_only Expansion.flipped
assert_kernel_only exact_fiber
end
end TetraStereo.Clar
