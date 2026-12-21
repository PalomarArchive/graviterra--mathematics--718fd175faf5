module

public import TetraStereo.Combinatorics.UniversalMolClarStripeFlow
public import TetraStereo.Combinatorics.UniversalMolClarOrthogonal

@[expose] public section

/-! # Triangular readout with a fixed left outcome

Keep the same left Z string in every event. On each right spin
use the shared Z bit of two drawings, or a positive X outcome
if the drawings ask for different bits. These are genuine labelled
events, one per doubled drawing.
-/
namespace TetraStereo.Clar.Stripe
open Finset Equiv Columns MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → I → Prop}

def spin (b : Bool) : ℂ := if b then 1 else -1
def test (a b : Bool) : ℂ := if a = b then spin a else 0

def probe (c : Chart E) (d : Double E) : Sites I → ℂ :=
  Sum.elim (fun j => spin (tag c j))
    (fun i => test (tag c ((pair d).1 i)) (tag c ((pair d).2 i)))

theorem is_grid (c : Chart E) (d : Double E) (j : Sites I) : probe c d j ∈ grid := by
  cases j <;> simp only [probe,Sum.elim_inl,Sum.elim_inr,test,spin] <;>
    split_ifs <;> simp [grid]

theorem local_ok (a b v : Bool) :
    (2⁻¹ : ℂ) * (1 + spin v * test a b) ≠ 0 ↔ v = a ∨ v = b := by
  cases a <;> cases b <;> cases v <;> norm_num [spin,test]

variable [Fintype I]
theorem dimer_ok (c : Chart E) (d : Double E) (P : Perm I) :
    eval (probe c d) (dimer P) ≠ 0 ↔ ∀ i, tag c (P i) ∈ palette c d i := by
  simp only [dimer,map_prod,prod_ne_zero_iff,mem_univ,true_implies,bond,map_mul,
    map_add,map_one,eval_C,eval_X,probe,Sum.elim_inl,Sum.elim_inr,local_ok,palette_mem]

theorem accepts (c : Chart E) (d e : Double E) :
    eval (probe c d) (column e) ≠ 0 ↔ ∀ i, palette c e i ⊆ palette c d i := by
  simp only [column,map_mul,mul_ne_zero_iff,dimer_ok,←forall_and]
  apply forall_congr'
  intro i
  simp only [palette,insert_subset_iff,singleton_subset_iff]

def size (c : Chart E) (d : Double E) := ∑ i, (palette c d i).card

theorem triangular (c : Chart E) {d e : Double E} (h : eval (probe c d) (column e) ≠ 0)
    (ne : e ≠ d) : size c e < size c d := by
  have sub := (accepts c d e).mp h
  obtain ⟨i,k⟩ := Function.ne_iff.mp ((palette_inj c).ne ne)
  exact sum_lt_sum (fun j _ => card_le_card (sub j))
    ⟨i,mem_univ _,card_lt_card ⟨sub i,fun e => k (Subset.antisymm (sub i) e)⟩⟩

theorem diagonal (c : Chart E) (d : Double E) : eval (probe c d) (column d) ≠ 0 :=
  (accepts c d d).mpr fun _ => Subset.refl _

theorem distinct (c : Chart E) : Function.Injective (probe c) := by
  intro d e k
  by_contra ne
  have a := triangular c (d := d) (e := e) (by rw [k];exact diagonal c e) (Ne.symm ne)
  exact (triangular c (d := e) (e := d) (by rw [←k];exact diagonal c d) ne).not_ge a.le

def combination (a : Double E → ℂ) := ∑ d, C (a d) * column d

theorem solve (c : Chart E) {a : Double E → ℂ} {S : Finset (Double E)}
    (down : ∀ d ∈ S, ∀ e, size c e < size c d → e ∈ S)
    (zero : ∀ d ∈ S, eval (probe c d) (combination a) = 0) : ∀ d ∈ S, a d = 0 := by
  by_contra! bad
  obtain ⟨v,hv,ev⟩ := bad
  obtain ⟨d,hd,k⟩ := (S.filter fun e => a e ≠ 0).exists_min_image
    (size c) ⟨v,mem_filter.mpr ⟨hv,ev⟩⟩
  obtain ⟨m,n⟩ := mem_filter.mp hd
  have g := zero d m
  rw [combination,map_sum,sum_eq_single_of_mem d (mem_univ _),map_mul,eval_C] at g
  · exact mul_ne_zero n (diagonal c d) g
  intro e _ ne
  rw [map_mul,eval_C]
  by_cases z : a e = 0
  · rw [z,zero_mul]
  by_cases h : eval (probe c d) (column e) = 0
  · rw [h,mul_zero]
  have s := triangular c h ne
  exact (s.not_ge (k e (mem_filter.mpr ⟨down d m e s,z⟩))).elim

theorem independent (c : Chart E) {a : Double E → ℂ}
    (zero : combination a = 0) : ∀ d, a d = 0 :=
  fun d => solve c (S := univ) (fun _ _ _ _ => mem_univ _)
    (fun _ _ => by rw [zero,map_zero]) d (mem_univ _)

assert_kernel_only triangular
assert_kernel_only independent
end
end TetraStereo.Clar.Stripe
