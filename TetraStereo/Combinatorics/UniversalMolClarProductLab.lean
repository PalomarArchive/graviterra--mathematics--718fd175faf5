module

public import TetraStereo.Combinatorics.UniversalMolClarContractBorn
public import TetraStereo.Combinatorics.UniversalMolClarSupportConfinement

@[expose] public section

/-! # Product bras in the original spin convention

Weights are bra entries. Negate the second entry on the left and
interchange the two entries on the right. In particular a stored
positive X outcome means physical X− on the left and X+ on the right.
-/
namespace TetraStereo.Clar.Product
open Finset Quantum Support Bonds
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {r : ℕ}

def lab (W : Row (Sites I)) : Row (Sites I) :=
  Sum.elim (fun j b => (if b then -1 else 1) * W (.inl j) b)
    (fun i b => W (.inr i) (!b))

theorem lab_lab (W : Row (Sites I)) : lab (lab W) = W := by
  funext i b
  cases i <;> cases b <;> simp [lab]

def Basis (W : Bits I → Row (Sites I)) :=
  (∀ z i, W z i = W (fun _ => z i) i) ∧
    ∀ (i : Sites I) (x y : Bool), ∑ b, conj (W (fun _ => x) i b) * W (fun _ => y) i b =
      if x = y then 1 else 0

theorem Basis.lab {W : Bits I → Row (Sites I)} (h : Basis W) :
    Basis (fun z => Product.lab (W z)) := by
  constructor
  · intro z i
    cases i with
    | inl j =>
      funext b
      simp only [Product.lab,Sum.elim_inl,h.1 z (.inl j)]
    | inr i =>
      funext b
      simp only [Product.lab,Sum.elim_inr,h.1 z (.inr i)]
  intro i x y
  rw [←h.2 i x y]
  cases i <;> simp [Product.lab,add_comm]

variable [Fintype I]

def effect (W : Row (Sites I)) : Obs (Bits I) :=
  fun x y => conj (∏ i, W i (x i)) * (∏ i, W i (y i))

theorem form_effect (W : Row (Sites I)) (f g : Bits I → ℂ) :
    form f g (effect W) = conj (dot W f) * dot W g := by
  simp only [form,effect,dot,map_sum,map_mul,sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

theorem read_effect (W : Row (Sites I)) (A : Ens (Bits I) r) :
    read A (effect W) = ((∑ j, Complex.normSq (dot W (ket A j)) : ℝ) : ℂ) := by
  simp only [read_sum,form_effect,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self]

theorem lab_word (W : Row (Sites I)) (x : Bits I) :
    (∏ i, lab W i (x i)) = signed x * (∏ i, W i (flipped x i)) := by
  simp only [Fintype.prod_sum_type,lab,signed,flipped,Sum.elim_inl,Sum.elim_inr,
    prod_mul_distrib,Function.comp_apply,mul_assoc]

theorem lab_dot (W : Row (Sites I)) (f : Bits I → ℂ) :
    dot (lab W) f = dot W (convert f) := by
  unfold dot
  conv_rhs => rw [←Equiv.sum_comp (flipBits (I := I))]
  refine sum_congr rfl fun x _ => ?_
  change _ = (∏ i, W i (flipped x i)) * convert f (flipped x)
  rw [lab_word,convert_apply,sign_flip,flipped_twice]
  ring

theorem lab_born {W : Row (Sites I)} {A : Ens (Bits I) r}
    {f : Fin r → Poly (Sites I)} (h : IsReal W) (t : ∀ j, Thin (f j))
    (eq : ∀ j, convert (ket A j) = Matching.outcomes (f j)) :
    read A (effect (lab W)) = (probability W (Stripe.raw f) : ℂ) := by
  rw [read_effect,born h t]
  simp only [lab_dot,eq]
  rfl

assert_kernel_only Basis.lab
assert_kernel_only lab_dot
assert_kernel_only read_effect
assert_kernel_only lab_born
end
end TetraStereo.Clar.Product
