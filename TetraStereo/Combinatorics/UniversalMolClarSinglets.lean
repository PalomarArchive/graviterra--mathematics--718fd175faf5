module

public import TetraStereo.Combinatorics.UniversalMolClarSingleAxis

@[expose] public section

/-! # Invariance under a common spin rotation

The two alternating drawings are products of three copies of the
alternating form. Their invariance is proved for every determinant-one
matrix, hence in particular for every common SU(2) rotation. We use
the convention that a code's first index is its input.
-/
namespace TetraStereo.Clar.Quantum
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {J D : Type*} [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D] {r : ℕ}

def det (U : Obs Bool) := U false false * U true true - U false true * U true false
def rotate (J D : Type*) [Fintype J] [Fintype D] (U : Obs Bool) :=
  tensor (power J (power Ring.Site U)) (power D (power Bool U))

/-- Every column belongs to the invariant subspace. -/
def Singlet (A : Ens (Lab J D) r) :=
  ∀ U : Obs Bool, det U = 1 → Ortho U 1 → encode (rotate J D U) A = A

def wedge (x : Dimer.State) : ℂ := (Ring.singlet (x false) (x true) : ℂ)

theorem wedge_det {U : Obs Bool} (h : det U = 1) :
    lift (power Bool U) wedge = wedge := by
  unfold det at h
  funext x
  rw [lift,Dimer.sum_four]
  cases e : x false <;> cases f : x true <;>
    simp [wedge,power,tens,Ring.singlet,Ring.sgn,Dimer.spin,e,f]
  all_goals first | ring1 | linear_combination h | linear_combination -h

theorem dimer_det {U : Obs Bool} (h : det U = 1) :
    compose Dimer.V (power Bool U) = Dimer.V := by
  have e (a : Unit) (x : Dimer.State) : Dimer.V a x = Dimer.d * wedge x := by
    cases i : x false <;> cases j : x true <;> simp [Dimer.V,wedge,Ring.singlet,Ring.sgn,i,j]
  funext a y
  have eq := congrArg (Dimer.d * ·) (congrFun (wedge_det h) y)
  simp only [compose,lift,e,mul_sum,mul_assoc] at *
  exact eq

namespace Ring
abbrev Triples := Dimer.State × Dimer.State × Dimer.State
def collect (b : Bool) (x : State) : Triples :=
  (Dimer.spin (x 0) (if b then x 5 else x 1),
   Dimer.spin (x 2) (if b then x 1 else x 3),
   Dimer.spin (x 4) (if b then x 3 else x 5))
def expand (b : Bool) (p : Triples) : State :=
  ![p.1 false, if b then p.2.1 true else p.1 true,
    p.2.1 false, if b then p.2.2 true else p.2.1 true,
    p.2.2 false, if b then p.1 true else p.2.2 true]

def groups (b : Bool) : State ≃ Triples where
  toFun := collect b
  invFun := expand b
  left_inv x := by funext i; cases b <;> fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨a,d,e⟩
    cases b <;> simp [collect,expand] <;>
      refine ⟨?_,?_,?_⟩ <;> funext i <;> cases i <;> rfl

def drawing (b : Bool) (x : State) : ℂ := if b then B x else A x

theorem rotate_term (b : Bool) (U : Obs Bool) (p : Triples) (y : State) :
    drawing b ((groups b).symm p) * power Site U ((groups b).symm p) y =
      (wedge p.1 * power Bool U p.1 (collect b y).1) *
      ((wedge p.2.1 * power Bool U p.2.1 (collect b y).2.1) *
       (wedge p.2.2 * power Bool U p.2.2 (collect b y).2.2)) := by
  change drawing b (expand b p) * power Site U (expand b p) y = _
  cases b <;> simp [drawing,wedge,expand,power,tens,Fin.prod_univ_six,
    collect,Dimer.spin,A,B] <;> ring

theorem drawing_det (b : Bool) {U : Obs Bool} (h : det U = 1) :
    lift (power Site U) (drawing b) = drawing b := by
  funext y
  rw [lift,← Equiv.sum_comp (groups b).symm,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,rotate_term,← mul_sum,← sum_mul]
  have e (x : Dimer.State) :
      ∑ a, wedge a * power Bool U a x = wedge x := congrFun (wedge_det h) x
  rw [e,e,e]
  cases b <;> simp [wedge,drawing,A,B,collect,Dimer.spin,mul_assoc]

theorem code_det {U : Obs Bool} (h : det U = 1) :
    compose V (power Site U) = V := by
  have sumA (y) : (∑ x, (A x : ℂ) * power Site U x y) = A y :=
    congrFun (drawing_det false h) y
  have sumB (y) : (∑ x, (B x : ℂ) * power Site U x y) = B y :=
    congrFun (drawing_det true h) y
  funext a y
  cases a <;> simp [compose,lift,V,raw,adjust,sub_mul,mul_assoc,sum_sub_distrib,
    ← mul_sum,sumA,sumB]

end Ring

theorem singlet_rotation (A : Ens (Spin J) r) {U : Obs Bool} (h : det U = 1) :
    encode (rotate J D U) (prepare D A) = prepare D A := by
  have main : encode (power J (power Ring.Site U)) (encode (power J Ring.V) A) =
      encode (power J Ring.V) A := by
    rw [encode_twice,power,power,compose_tens]
    simp only [Ring.code_det h]
  have tail : lift (power D (power Bool U)) (tailKet D) = tailKet D := by
    have e : compose (power D Dimer.V) (power D (power Bool U)) = power D Dimer.V := by
      rw [power,power,compose_tens]
      simp only [dimer_det h]
    exact congrFun e (fun _ => ())
  funext ⟨x,y⟩ j
  let X := encode (power J Ring.V) A
  have a : ∑ z, X z j * power J (power Ring.Site U) z x = X x j :=
    congrFun (congrFun main x) j
  have b : ∑ z, tailKet D z * power D (power Bool U) z y = tailKet D y := congrFun tail y
  change (∑ z : Lab J D, X z.1 j * tailKet D z.2 *
    (power J (power Ring.Site U) z.1 x * power D (power Bool U) z.2 y)) = X x j * tailKet D y
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [← a,← b,sum_mul]
  apply sum_congr rfl
  intro z _
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem singlet (A : Ens (Spin J) r) : Singlet (prepare D A) :=
  fun _ h _ => singlet_rotation A h

assert_kernel_only Ring.code_det
assert_kernel_only singlet
end
end TetraStereo.Clar.Quantum
