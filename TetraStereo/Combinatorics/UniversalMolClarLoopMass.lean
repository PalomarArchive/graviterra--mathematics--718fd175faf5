module

public import TetraStereo.Combinatorics.UniversalMolClarReadings

@[expose] public section

/-! # Counting the overlap in the fifty-spin example

The two changed hexagons identify two triples of left bits. The
remaining labels, with one representative per triple, are free.
All counts are via bijections, without an enumeration of spin words.
-/
namespace TetraStereo.Clar.Circle
open Finset MvPolynomial
open scoped Classical ComplexConjugate
set_option maxRecDepth 4096
set_option maxHeartbeats 300000
noncomputable section

def group : Site → Fin 21 :=
  ![0,1,2,3,4,5,6,7,8,9,9,10,11,12,13,9,14,14,15,16,17,14,18,19,20]
def pick : Fin 21 → Site :=
  ![0,1,2,3,4,5,6,7,8,9,11,12,13,14,16,18,19,20,22,23,24]

theorem folded : (∀ j, group (pick j) = j) ∧ (∀ i, group (Q i) = group (R i)) ∧
    ∀ j, pick (group j) = j ∨ ∃ i, (Q i = j ∧ R i = pick (group j)) ∨
      (R i = j ∧ Q i = pick (group j)) := by
  decide +kernel

private theorem tally {A B : Type} [Fintype A] [Fintype B] (f : A → B) (p : B → Prop) [DecidablePred p]
    (ok : ∀ a, p (f a)) (inj : Function.Injective f)
    (onto : ∀ b, p b → ∃ a, f a = b) :
    ∑ b, (if p b then (1:ℝ) else 0) = Fintype.card A := by
  have h : (univ.filter p).card = Fintype.card A := by
    rw [← card_univ]
    symm
    refine card_bij (fun a _ => f a) (fun a _ => mem_filter.mpr ⟨mem_univ _,ok a⟩)
      (fun _ _ _ _ e => inj e) ?_
    intro b h
    obtain ⟨a,e⟩ := onto b (mem_filter.mp h).2
    exact ⟨a,mem_univ _,e⟩
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,h]

def flag (p : Row) (x : Bits × Bits) : ℝ := if Fits x.1 x.2 p then 1 else 0

theorem flag_sum (p : Row) : ∑ x, flag p x = (2 : ℝ)^25 := by
  have e (z w) : Fits z w p ↔ z ∘ p = w := ⟨fun h => funext h,fun h i => congrFun h i⟩
  rw [Fintype.sum_prod_type]
  norm_num [flag,e,Bits,Site]

private theorem both (p q : Prop) :
    (if p then (1:ℝ) else 0) * (if q then 1 else 0) = if p ∧ q then 1 else 0 := by
  split_ifs <;> simp_all

theorem pair_sum : ∑ x, flag Q x * flag R x = (2 : ℝ)^21 := by
  let lift (a : Fin 21 → Bool) : Bits × Bits := (a ∘ group, a ∘ group ∘ Q)
  simp only [flag,both]
  have card : (Fintype.card (Fin 21 → Bool) : ℝ) = 2^21 := by norm_num
  refine (tally lift (fun x => Fits x.1 x.2 Q ∧ Fits x.1 x.2 R) ?_ ?_ ?_).trans card
  · intro a
    exact ⟨fun _ => rfl,fun i => congrArg a (folded.2.1 i).symm⟩
  · intro a b e
    funext j
    have h : a (group (pick j)) = b (group (pick j)) :=
      congrFun (congrArg Prod.fst e) (pick j)
    rwa [folded.1] at h
  · rintro ⟨z,w⟩ ⟨hq,hr⟩
    have same (i) : z (Q i) = z (R i) := (hq i).trans (hr i).symm
    have e (j) : z (pick (group j)) = z j := by
      rcases folded.2.2 j with h | ⟨i,⟨p,q⟩|⟨p,q⟩⟩
      · rw [h]
      · exact (congrArg z q.symm).trans ((same i).symm.trans (congrArg z p))
      · exact (congrArg z q.symm).trans ((same i).trans (congrArg z p))
    exact ⟨z ∘ pick,Prod.ext (funext e) (funext fun i => (e _).trans (hq i))⟩

private theorem formula {p q r : Prop} (h : p → (q ↔ r)) :
    Complex.normSq ((if p then 1 else 0) + 1 *
      ((if q then 1 else 0) - (if r then 1 else 0))) =
      (if p then 1 else 0) + (if q then 1 else 0) + (if r then 1 else 0) -
        2 * ((if q then 1 else 0) * (if r then 1 else 0)) := by
  split_ifs <;> norm_num [Complex.normSq_apply] <;> tauto

theorem weight_expand (u : ℂ) (hu : u * conj u = 1) (x : Bits × Bits) :
    weight u x = flag P x + flag Q x + flag R x - 2 * (flag Q x * flag R x) := by
  rw [weight,show Complex.normSq (amp u x.1 x.2) = Complex.normSq (amp 1 x.1 x.2)
    from square_eq.mp (same_data hu _ _)]
  exact formula (@coincident x.1 x.2)

theorem mass_exact (u : ℂ) (hu : u * conj u = 1) :
    mass u = (2:ℝ)^25 * (23/8) := by
  simp only [mass,weight_expand u hu,sum_sub_distrib,sum_add_distrib,← mul_sum,flag_sum,pair_sum]
  norm_num

def split : Clar.Bits Site ≃ Bits × Bits where
  toFun x := (x ∘ Sum.inl,x ∘ Sum.inr)
  invFun x := Sum.elim x.1 x.2
  left_inv x := by funext j; cases j <;> rfl
  right_inv x := rfl

theorem transport {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (f : A → ℝ) (g : B → ℝ)
    (h : ∀ a, f a = g (e a)) : ∑ a, f a = ∑ b, g b := by
  rw [← Equiv.sum_comp e g]
  exact sum_congr rfl fun a _ => h a

theorem total_sum {I : Type*} [Fintype I] [DecidableEq I] (p : Poly (Sites I)) :
    total p = ∑ z : Clar.Bits I, Complex.normSq (eval (pt z) p) := by
  unfold total
  congr 4; apply Subsingleton.elim

theorem line_mass (u : ℂ) (hu : u * conj u = 1) :
    total (line u) = (2:ℝ)^25 * (23/8) := by
  rw [total_sum]
  exact (transport split (fun z => Complex.normSq (eval (pt z) (line u))) (weight u)
    (fun z => congrArg Complex.normSq (line_eval u z))).trans (mass_exact u hu)

assert_kernel_only pair_sum
assert_kernel_only mass_exact
assert_kernel_only line_mass
end
end TetraStereo.Clar.Circle
