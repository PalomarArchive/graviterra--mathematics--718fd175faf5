module

public import TetraStereo.Combinatorics.UniversalMolClarRanksPhysical

@[expose] public section

/-! # Keeping a spectator qubit in the zero state

This operation increases the number of labels without increasing
the Gram column budget or introducing any extra Y support.
-/
namespace TetraStereo.Clar.Quantum.Ranks
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {k i d : ℕ}

def pointKet (x : Spin J) : Ens (Spin J) 1 := vector fun y => if y = x then 1 else 0
def pointTable (x : Spin J) := table (pointKet x)

theorem point_rank (x : Spin J) : RankBound (pointTable x) 1 := ensemble_rank _

theorem point_formula (x : Spin J) (w : Word J) :
    (pointTable x w : ℂ) = matrix w x x := by
  rw [pointTable,moments,pointKet,read_vector]
  simp [form,apply_ite (starRingEnd ℂ)]

theorem point_zero (x : Spin J) (w : Word J) (h : yset w ≠ ∅) : pointTable x w = 0 := by
  obtain ⟨i,e⟩ := ne_empty_iff_nonempty.mp h
  apply Complex.ofReal_injective
  rw [point_formula,Complex.ofReal_zero]
  exact prod_eq_zero (mem_univ i) (by simp [pauli,entry,(mem_filter.mp e).2])

theorem point_eye (x : Spin J) : pointTable x (fun _ => one) = 1 := by
  apply Complex.ofReal_injective
  rw [point_formula,matrix_one]
  simp [eye]

theorem point_real (x : Spin J) : reflect (pointTable x) = pointTable x := by
  funext w
  by_cases e : yset w = ∅
  · simp [reflect,e]
  simp [reflect,point_zero x w e]

def ground (k : ℕ) := pointTable (fun _ : Fin k => false)
def pin (T : Table (Fin k)) : Table (Fin (k+1)) :=
  fun w => (entry false false (w 0)).re * T (Fin.tail w)

theorem pin_rank {T : Table (Fin k)} (h : RankBound T i) : RankBound (pin T) i := by
  intro a t
  obtain ⟨f,hf⟩ := h (Fin.tail a) (Fin.tail t)
  refine ⟨fun u m => Inertia.ket false (a 0) (t 0) (u 0) * f (Fin.tail u) m,?_⟩
  intro u v
  have l (w : Letter) : ((entry false false w).re : ℂ) = entry false false w := by
    cases w <;> simp [entry,sign]
  have e : kernel (pin T) a t u v =
      (conj (Inertia.ket false (a 0) (t 0) (u 0)) * Inertia.ket false (a 0) (t 0) (v 0)) *
      kernel T (Fin.tail a) (Fin.tail t) (Fin.tail u) (Fin.tail v) := by
    rw [kernel,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Letter)),
      Fintype.sum_prod_type,← local_transform,Finset.sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [kernel,Finset.mul_sum]
    refine sum_congr rfl fun w _ => ?_
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,pin,Fin.cons_zero,
      Fin.tail_cons, Fin.prod_univ_succ, Fin.cons_succ,Complex.ofReal_mul,l]
    simp only [Fin.tail]
    ring
  rw [e,hf,gram,gram,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [map_mul];ring

theorem reflect_pin (T : Table (Fin k)) : reflect (pin T) = pin (reflect T) := by
  funext w
  by_cases h : w 0 = Y
  · simp [reflect,pin,h,entry]
  simp [reflect,pin,ycount,h,mul_left_comm]

theorem Pair.pin_zero {p : Word (Fin k) → Prop} {q : Word (Fin (k+1)) → Prop}
    (h : Pair d p) (step : ∀ w, q w → w 0 ≠ Y → p (Fin.tail w)) :
    Pair d q := by
  obtain ⟨T,U,a,b,n,e,u,v⟩ := h
  refine ⟨pin T,pin U,pin_rank a,pin_rank b,?_,?_,?_,?_⟩
  · intro g
    apply n
    funext w
    simpa [pin,entry] using congrFun g (Fin.cons one w)
  · intro w hw
    by_cases f : w 0 = Y
    · simp [pin,f,entry]
    simp [pin,e _ (step _ hw f)]
  · rw [reflect_pin,u]
    split <;> rfl
  · rw [reflect_pin,v]
    split <;> rfl

assert_kernel_only point_formula
assert_kernel_only pin_rank
assert_kernel_only Pair.pin_zero
end
end TetraStereo.Clar.Quantum.Ranks
