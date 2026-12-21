module

public import TetraStereo.Combinatorics.UniversalMolClarXYZBelow

@[expose] public section

/-! # Propagation from equal spectator bits -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {S : Finset (Pair E)}
  {v u t a b : I} {s : Bool} {z y : Bits I} {A : Pair E → ℂ} {m : ℂ}

theorem Oppose.isolate (o : Oppose c S v b y z m) (n : m ≠ 0)
    (h : single c S A v b false z + single c S A v b true z = 0)
    (q : single c S A v b false y + single c S A v b true y = 0)
    (s : Bool) : single c S A v b s z = 0 := by
  have l : m * (single c S A v b false z - single c S A v b true z) = 0 := by
    unfold single at q ⊢
    rw [(o false).eq A,(o true).eq A] at q
    rw [mul_sub,sub_eq_add_neg]; simpa using q
  have e := (mul_eq_zero.mp l).resolve_left n
  cases s
  · linear_combination (h+e)/2
  linear_combination (h-e)/2

theorem Top.propagate (k : Top c S v u a b) (g : Covered c S)
    (s : Bool) (h : ∀ z : Bits I, z (.inl a) = z (.inr u) → single c S A v b s z = 0)
    (z : Bits I) : single c S A v b s z = 0 := by
  by_cases e : z (.inl a) = z (.inr u)
  · exact h z e
  have n := (show ∀ x y : Bool, x ≠ y → x = !y by decide) _ _ e
  obtain ⟨w,l⟩|⟨t,l⟩ := k.toRim.alternative g
  · obtain ⟨q,nq,p⟩ := l.opposite k.toRim g z
    have a' := h (turn z (.inl a)) (by simp [turn,n])
    have f := ((p s).eq A).symm.trans a'
    exact (mul_eq_zero.mp f).resolve_left (by split <;> simp [nq])
  obtain ⟨q,nq,p⟩ := l.move k.toRim g z s
  have ne : u ≠ t := by
    intro eq
    have d := k.west.symm.trans ((congrArg _ eq).trans l.pos)
    simp [Hex.west,north,south] at d
  have a' := h (toggle z t a) (by simp [toggle,turn,n,ne])
  exact (mul_eq_zero.mp ((p.eq A).symm.trans a')).resolve_left nq

theorem Top.second (k : Top c S v u a b) (g : Covered c S) (h : Below c S v a t)
    (both : Both S v b) (z : Bits I) :
    ∃ y : Bits I, y (.inl a) = z (.inl a) ∧ y (.inr u) = z (.inr u) ∧
    ∃ q ≠ 0, Oppose c S v b y z q := by
  obtain ⟨⟨f,r⟩,bs⟩ := h.active k.toRim g both
  have copy (y : Bits I) (q : ℂ) (p : Oppose c S t a y z q) : Oppose c S v b y z q :=
    fun s d hd l => p s d hd (h.single k.toRim g hd l)
  obtain ⟨w,l⟩|⟨j,l⟩ := r.alternative g
  · obtain ⟨q,nq,p⟩ := l.opposite r g z
    refine ⟨turn z (.inl f),?_,?_,q,nq,copy _ _ p⟩ <;> simp [turn,Ne.symm r.ne]
  obtain ⟨⟨i,x⟩,_⟩ := l.active r g bs
  obtain ⟨q,nq,p⟩ := l.opposite r g x z
  have ne : u ≠ j := by
    intro eq
    have d := k.west.symm.trans ((congrArg _ eq).trans l.pos)
    rw [h.pos] at d
    simp [Hex.west,north,south] at d
  refine ⟨toggle z j f,?_,?_,q,nq,copy _ _ p⟩ <;> simp [toggle,turn,Ne.symm r.ne,ne]

assert_kernel_only Oppose.isolate
assert_kernel_only Top.propagate
assert_kernel_only Top.second
end
end TetraStereo.Clar.XYZ
