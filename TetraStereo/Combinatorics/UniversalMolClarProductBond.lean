module

public import TetraStereo.Combinatorics.UniversalMolClarProductLab

@[expose] public section

/-! # Contraction of a matching against an arbitrary product bra -/
namespace TetraStereo.Clar.Product
open Finset Equiv Quantum Support Matching Bonds
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {r : ℕ}

def amplitude (W : Row (Sites I)) (P : Perm I) :=
  ∏ i, ∑ b, W (.inr i) b * W (.inl (P i)) b

theorem fit_dot (W : Row (Sites I)) (P : Perm I) :
    dot W (fun z => if fits P z then 1 else 0) = amplitude W P := by
  simp only [dot,mul_ite,mul_one,mul_zero,←sum_filter,amplitude,Fintype.prod_sum]
  symm
  let f := fun s : I → Bool => Sum.elim (s ∘ P.symm) s
  refine sum_bij (fun s _ => f s) ?_ ?_ ?_ ?_
  · intro s _
    exact mem_filter.mpr ⟨mem_univ _,fun i => by simp [f]⟩
  · intro s _ t _ eq
    exact funext fun i => congrFun eq (.inr i)
  · intro z hz
    refine ⟨fun i => z (.inr i),mem_univ _,?_⟩
    funext j
    cases j with
    | inr i => rfl
    | inl l =>
      have e := (mem_filter.mp hz).2 (P.symm l)
      rw [P.apply_symm_apply] at e
      exact e.symm
  intro s _
  rw [prod_mul_distrib,Fintype.prod_sum_type,mul_comm,←Equiv.prod_comp P
    (fun j => W (.inl j) (f s (.inl j)))]
  simp [f]

theorem lab_bond (W : Row (Sites I)) (P : Perm I) :
    dot (lab W) (Bonds.bond P) = Dimer.d ^ Fintype.card I * amplitude W P := by
  rw [lab_dot,←fit_dot]
  have eq (x : Bits I) : convert (Bonds.bond P) x =
      Dimer.d ^ Fintype.card I * (if fits P x then 1 else 0) := by
    rw [convert_apply,encoded,flipped_twice,sign_flip]
    linear_combination (Dimer.d ^ Fintype.card I * (if fits P x then 1 else 0)) * sign_cancel x
  simp only [dot,eq,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

def code (E : I → I → Prop) : Code (Drawing E) (Bits I) := fun P => Bonds.bond P.val

theorem encode_iff {A : Ens (Bits I) r} :
    Drawn E A ↔ ∃ B : Ens (Drawing E) r, encode (code E) B = A := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨fun i j => b j i,funext fun x => funext fun j => congrFun (h j) x⟩
  rintro ⟨b,rfl⟩
  exact ⟨fun j => ket b j,fun _ => rfl⟩

assert_kernel_only lab_bond
assert_kernel_only encode_iff
end
end TetraStereo.Clar.Product
