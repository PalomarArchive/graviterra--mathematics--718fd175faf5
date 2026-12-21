module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityGap

@[expose] public section

/-! # Bloch coordinates of arbitrary Pauli measurements -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section

/-- The three Pauli directions, in the order Z, X, Y. -/
def pole (c : Tri) : Dir :=
  if c = 0 then ⟨0,0,1⟩ else if c = 1 then ⟨1,0,0⟩ else ⟨0,1,0⟩

/-- One of the two directions on the chosen Pauli axis, up to row phase. -/
def OnAxis (a : Bra) (c : Tri) : Prop :=
  weight a = 1/2 ∧ (direction a = pole c ∨ direction a = flip (pole c))

structure Palette {V : Type*} (F : V → Bool → Bra) (C : V → Tri) : Prop where
  frame : ∀ i, Frame (F i)
  pin : ∀ i z, OnAxis (F i z) (C i)

theorem Palette.balanced {V : Type*} {F : V → Bool → Bra} {C : V → Tri}
    (h : Palette F C) (i) : Balanced (F i) :=
  (h.frame i).balanced fun z => (h.pin i z).1

@[simp] theorem flip_twice (u : Dir) : flip (flip u) = u := by simp [flip]
@[simp] theorem reflected_flip (u : Dir) : reflect (flip u) = flip (reflect u) := rfl

theorem pole_reflect (c : Tri) :
    reflect (pole c) = pole c ∨ reflect (pole c) = flip (pole c) := by
  fin_cases c <;> norm_num [pole,reflect,flip]

theorem OnAxis.sign {a : Bra} {c : Tri} (h : OnAxis a c) (i : Site) :
    axis i a = pole c ∨ axis i a = flip (pole c) := by
  change (if isLeft i then reflect (direction a) else direction a) = _ ∨
    (if isLeft i then reflect (direction a) else direction a) = _
  cases e : isLeft i
  · exact h.2
  rcases h.2 with p|p
  · simpa [p] using pole_reflect c
  rcases pole_reflect c with q|q
  · simp [p,q]
  simp [p,q]

theorem poles (c d : Tri) : inner (pole c) (pole d) ^ 2 = if c = d then 1 else 0 := by
  fin_cases c <;> fin_cases d <;> norm_num [pole,inner]

theorem inner_color {a b : Bra} {c d : Tri} (x : OnAxis a c) (y : OnAxis b d) (i j : Site) :
    inner (axis i a) (axis j b) ^ 2 = if c = d then 1 else 0 := by
  rcases x.sign i with u|u <;> rcases y.sign j with v|v <;> simp [u,v,poles]

theorem moment_color {F : Site → Bool → Bra} {C : Site → Tri} (h : Palette F C)
    {i j : Site} (same : C i = C j) : moment F i j = 1 := by
  have m (u v) : inner (axis i (F i u)) (axis j (F j v)) ^ 2 = 1 := by
    rw [inner_color (h.pin i u) (h.pin j v),ite_eq_left same]
  simp only [moment,m,mul_one,←mul_sum,(h.frame _).mass]

theorem link_norm (a b : Bra) :
    Complex.normSq (link a b) =
      2 * (weight a * weight b + inner (reflect (raw a)) (raw b)) := by
  simp [link,weight,raw,inner,reflect,Complex.normSq_apply]
  ring

theorem link_same {a b : Bra} {c : Tri} (x : OnAxis a c) (y : OnAxis b c) :
    Complex.normSq (link a b) = 0 ∨ Complex.normSq (link a b) = 1 := by
  have e := inner_color x y (.inr 0) (.inl 0)
  rw [ite_eq_left rfl] at e
  have u := mixed_inner (.inr 0) (.inl 0) a b
  simp only [isLeft,Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,ite_false] at u
  rw [link_norm,←u,x.1,y.1]
  rcases sq_eq_one_iff.mp e with q|q <;> norm_num [q]

theorem link_other {a b : Bra} {c d : Tri} (x : OnAxis a c) (y : OnAxis b d) (n : c ≠ d) :
    Complex.normSq (link a b) = 1/2 := by
  have e := inner_color x y (.inr 0) (.inl 0)
  rw [ite_eq_right n,sq_eq_zero_iff] at e
  have u := mixed_inner (.inr 0) (.inl 0) a b
  simp only [isLeft,Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,ite_false] at u
  rw [link_norm,←u,x.1,y.1,e]
  norm_num

assert_kernel_only link_same
assert_kernel_only link_other

end
end TetraStereo.Clar.Affinity
