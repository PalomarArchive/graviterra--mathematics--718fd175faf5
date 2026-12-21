module

public import TetraStereo.Combinatorics.UniversalMolClarLaw
public import TetraStereo.Combinatorics.UniversalMolClarThreshold
public import TetraStereo.Combinatorics.UniversalMolResonancePhase

@[expose] public section

/-! # Public entry point and the two-site interference example

Condition on the other 48 stored bits all being zero. In the original
spin basis, changing the left bit changes the singlet sign. The right
bit is stored complemented. Both X+ overlaps are positive.
-/
namespace TetraStereo.Clar.Circle
open scoped ComplexConjugate
noncomputable section

def bitAt (j : Site) (b : Bool) : Bits := fun i => if i = j then b else false

def signedPair (u : ℂ) (l r : Bool) :=
  (if l then (-1 : ℂ) else 1) * amp u (bitAt 10 l) (bitAt 8 r)

theorem four (u : ℂ) :
    signedPair u false false = 1 ∧ signedPair u false true = 0 ∧
    signedPair u true false = 0 ∧ signedPair u true true = -u := by
  have ones : Fits (bitAt 10 true) (bitAt 8 true) Q := by unfold Fits; decide +kernel
  have np : ¬ Fits (bitAt 10 true) (bitAt 8 true) P := by unfold Fits; decide +kernel
  have nr : ¬ Fits (bitAt 10 true) (bitAt 8 true) R := by unfold Fits; decide +kernel
  have e (p : Row) (h : Valid p) : ¬ Fits (bitAt 10 true) (bitAt 8 false) p := by
    obtain ⟨j,hj⟩ := h.1.2 10
    intro eq
    have bad := eq j
    simp [bitAt,hj] at bad
  have f (p : Row) : ¬ Fits (bitAt 10 false) (bitAt 8 true) p := by
    intro eq
    have bad := eq 8
    simp [bitAt] at bad
  refine ⟨?_,?_,?_,?_⟩
  · simp [signedPair,amp,term,Fits,bitAt]
  · simp [signedPair,amp,term,f]
  · simp [signedPair,amp,term,e P valid.1,e Q valid.2.1,e R valid.2.2]
  · simp [signedPair,amp,term,np,nr,ones]

def postMass (u : ℂ) : ℝ := ∑ l : Bool, ∑ r : Bool, Complex.normSq (signedPair u l r)

def plusPlus (u : ℂ) :=
  Complex.normSq ((∑ l : Bool, ∑ r : Bool, signedPair u l r) / 2) / postMass u

theorem interference (u : ℂ) (hu : u * conj u = 1) :
    postMass u = 2 ∧
    Complex.normSq (signedPair u false false) / postMass u = 1/2 ∧
    plusPlus u = (1 - u.re)/4 := by
  obtain ⟨a,b,c,d⟩ := four u
  have h : Complex.normSq u = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.normSq_eq_conj_mul_self,mul_comm,hu,Complex.ofReal_one]
  have e : postMass u = 2 := by norm_num [postMass,a,b,c,d,h]
  refine ⟨e,by rw [e,a,map_one],?_⟩
  have t := congrArg Complex.re hu
  simp [Complex.mul_re] at t
  rw [plusPlus,e]
  simp [a,b,c,d,Complex.normSq_apply]
  nlinarith

assert_kernel_only four
assert_kernel_only interference
end
end TetraStereo.Clar.Circle
