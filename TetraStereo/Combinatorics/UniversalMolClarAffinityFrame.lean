module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityDirection

@[expose] public section

/-! # Local frames and antipodality -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {f : Z → Bra}

/-- The two columns are orthonormal, but any finite number of outcomes
is permitted. Each outcome acts by one bra, allowing zero rows. -/
def Frame (f : Z → Bra) : Prop :=
  ∀ a b : Bool, ∑ z, conj (f z a) * f z b = if a = b then 1 else 0

theorem Frame.prob (h : Frame f) (a : Bool) : ∑ z, Complex.normSq (f z a) = 1 := by
  unfold Frame at h
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,h,ite_true,Complex.ofReal_one]

theorem Frame.mass (h : Frame f) : ∑ z, weight (f z) = 1 := by
  simp only [weight,←sum_div,sum_add_distrib,h.prob]
  norm_num

theorem Frame.sign (h : Frame f) : Frame (fun z b => if b then -(f z b) else f z b) := by
  unfold Frame at h
  intro a b
  cases a <;> cases b <;> simp [sum_neg_distrib,h]

theorem Frame.swap (h : Frame f) : Frame (fun z b => f z (!b)) := by
  unfold Frame at h
  intro a b
  cases a <;> cases b <;> simp [h]

/-- Vanishing weighted third moments. Every two-outcome orthonormal basis
has this property by antipodality. -/
def Balanced (f : Z → Bra) : Prop :=
  ∀ u : Dir, ∑ z, weight (f z) * inner (direction (f z)) u ^ 3 = 0

def mirrored (a : Bra) : Dir :=
  ⟨(direction a).x,-(direction a).y,(direction a).z⟩

def reflect (u : Dir) : Dir := ⟨u.x,-u.y,u.z⟩

theorem normal_le (a : Bra) : inner (mirrored a) (mirrored a) ≤ 1 := by
  simpa [mirrored,inner] using direction_le a

theorem normal_weighted (a : Bra) : weight a * inner (mirrored a) (mirrored a) = weight a := by
  simpa [mirrored,inner] using weighted a

theorem Balanced.reflected (h : Balanced f) (u : Dir) :
    ∑ z, weight (f z) * inner (mirrored (f z)) u ^ 3 = 0 := by
  simpa [mirrored,inner,reflect] using h (reflect u)

theorem Frame.antipodal {b : Bool → Bra} (h : Frame b)
    (p : ∀ i, weight (b i) = 1/2) : direction (b true) = flip (direction (b false)) := by
  have x := h false true
  simp only [Fintype.sum_bool,Bool.false_eq_true,↓reduceIte] at x
  have r := congrArg Complex.re x
  have s := congrArg Complex.im x
  have c := h.prob false
  have d := h.prob true
  simp only [Fintype.sum_bool] at c d
  simp only [Complex.add_re,Complex.add_im,Complex.zero_re,Complex.zero_im] at r s
  unfold direction flip
  simp only [p,raw]
  congr 1 <;> linarith

theorem Frame.balanced {b : Bool → Bra} (h : Frame b)
    (p : ∀ i, weight (b i) = 1/2) : Balanced b := by
  intro u
  rw [Fintype.sum_bool,h.antipodal p,inner_flip_left,p,p]
  ring

assert_kernel_only Frame.balanced

end
end TetraStereo.Clar.Affinity
