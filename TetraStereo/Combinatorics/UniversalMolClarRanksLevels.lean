module

public import TetraStereo.Combinatorics.UniversalMolClarRanksSupports

@[expose] public section

/-! # Finite local levels of possibly different dimensions

The measurement alphabet consists of Hermitian matrices symmetric
or skew under transpose. These are exactly the real symmetric and
purely imaginary skew-symmetric observables. Real rectangular maps
preserve the two classes of probes and both rank bounds.
-/
namespace TetraStereo.Clar.Quantum.Ranks
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

variable {H L : Type*} {i j r s : ℕ}

def RealCode (V : Code L H) := ∀ x y, conj (V x y) = V x y

def Local (skew : Prop) (M : Obs H) :=
  (∀ x y, conj (M x y) = M y x) ∧ ∀ x y, M y x = if skew then -M x y else M x y

theorem local_pauli (a : Letter) : Local (a = Y) (pauli a) := by
  constructor <;> intro x y <;> cases a <;> cases x <;> cases y <;>
    simp [pauli,entry,sign]

theorem Local.pull {V : Code L H} [Fintype H] (real : RealCode V)
    {skew : Prop} {M : Obs H} (h : Local skew M) : Local skew (Quantum.pull V M) := by
  unfold RealCode at real
  constructor
  · intro x y
    simp only [Quantum.pull,form,map_sum,map_mul,real,h.1]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  intro x y
  simp only [Quantum.pull,form,real]
  conv_lhs => rw [sum_comm]
  split
  · rename_i a
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [h.2 j k,ite_eq_left a]
    ring
  · rename_i a
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [h.2 j k,ite_eq_right a]
    ring

variable [Fintype L] {V : Code L H}

theorem rank_encode (V : Code L H) {A : Ens L i} (h : RankAtMost A r) :
    RankAtMost (encode V A) r := by
  obtain ⟨m,le,B,e⟩ := h
  exact ⟨m,le,encode V B,by rw [state_encode,state_encode,e]⟩

theorem RealCode.conjugate (h : RealCode V) (A : Ens L i) :
    encode V (Quantum.conjugate A) = Quantum.conjugate (encode V A) := by
  funext x a
  unfold RealCode at h
  simp only [encode,lift,Quantum.ket,Quantum.conjugate,map_sum,map_mul,h]

theorem encode_joined (A : Ens L i) (B : Ens L j) :
    encode V (joined A B) = joined (encode V A) (encode V B) := by
  funext x a
  simp only [joined,encode,lift,Quantum.ket]
  cases finSumFinEquiv.symm a <;> rfl

theorem RealCode.part (h : RealCode V) (A : Ens L i) :
    encode V (realPart A) = realPart (encode V A) := by
  rw [realPart,encode_scale,encode_joined,h.conjugate,realPart]

theorem Budget.encoded {A : Ens L i} (b : Budget A r s) (h : RealCode V) :
    Budget (encode V A) r s :=
  ⟨rank_encode V b.1,by rw [← h.part];exact rank_encode V b.2⟩

theorem RealBudget.encoded {A : Ens L i} (b : RealBudget A r) (h : RealCode V) :
    RealBudget (encode V A) r := by
  refine ⟨rank_encode V b.1,real_iff_part.mpr ?_⟩
  rw [← h.part,state_encode,state_encode,real_iff_part.mp b.2]

theorem local_span (skew : Prop) (M : Obs Bool) (h : Local skew M) :
    Span (fun O => ∃ a, (a = Y ↔ skew) ∧ O = pauli a) M := by
  by_cases e : skew
  · have d (i) : M i i = 0 := by
      have k := h.2 i i
      rw [ite_eq_left e] at k
      linear_combination k / 2
    have k := h.2 false true
    rw [ite_eq_left e] at k
    have m : M = scaled (Complex.I * M false true) (pauli Y) := by
      funext i j
      cases i <;> cases j <;> simp [d,k,scaled,pauli,entry,sign,mul_right_comm,
        Complex.I_mul_I]
    rw [m]
    exact .smul _ (.atom ⟨Y,iff_of_true rfl e,rfl⟩)
  have t : Sym M := (show M true false = M false true by rw [h.2,ite_eq_right e]).symm
  exact (sym_span t).mono fun _ ⟨a,ne,g⟩ => ⟨a,iff_of_false ne e,g⟩

assert_kernel_only Local.pull
assert_kernel_only Budget.encoded
assert_kernel_only RealBudget.encoded
assert_kernel_only local_span
end
end TetraStereo.Clar.Quantum.Ranks
