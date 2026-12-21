module

public import TetraStereo.Combinatorics.UniversalMolClarRanksUpper

@[expose] public section

/-! # Obstructing pairs with controlled conjugation

The two tables have compressed Gram rank at most 2^(d−1).
Conjugation fixes both when d is even and interchanges them when d
is odd. Correlating a new Y spin with the two signs reverses this
parity, with a corresponding doubling of the rank bound.
-/
namespace TetraStereo.Clar.Quantum.Ranks
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {k d : ℕ}

def Pair (d : ℕ) (quiet : Word J → Prop) :=
  ∃ T U : Table J, RankBound T (2^(d-1)) ∧ RankBound U (2^(d-1)) ∧
    T ≠ U ∧ (∀ w, quiet w → T w = U w) ∧
    reflect T = (if Even d then T else U) ∧ reflect U = (if Even d then U else T)

theorem Pair.restrict {p q : Word J → Prop} (h : Pair d p)
    (g : ∀ w, q w → p w) : Pair d q := by
  obtain ⟨T,U,a,b,n,e,u,v⟩ := h
  exact ⟨T,U,a,b,n,fun w hw => e w (g w hw),u,v⟩

theorem ycount (w : Word (Fin (k+1))) :
    (yset w).card = (if w 0 = Y then 1 else 0) + (yset (Fin.tail w)).card := by
  simp only [yset,card_filter,Fin.sum_univ_succ]
  rfl

theorem reflect_extend (T U : Table (Fin k)) :
    reflect (extendPair T U) = extendPair (reflect U) (reflect T) := by
  funext w
  simp only [reflect,ycount,pow_add,extendPair,Pi.add_apply,prepend,pol,sign]
  by_cases h : w 0 = Y
  · simp [h]
    ring
  by_cases t : w 0 = one
  · simp [t]
    ring
  simp [t,h]

theorem Pair.grow {p : Word (Fin k) → Prop} {q : Word (Fin (k+1)) → Prop}
    (h : Pair d p) (pos : 1 ≤ d) (step : ∀ w, q w → w 0 = Y → p (Fin.tail w)) :
    Pair (d+1) q := by
  obtain ⟨T,U,a,b,n,e,u,v⟩ := h
  have size : 2^(d+1-1) = 2^(d-1) + 2^(d-1) := by
    rw [show d+1-1 = (d-1)+1 by omega,pow_succ,mul_two]
  refine ⟨extendPair T U,extendPair U T,?_,?_,?_,?_,?_,?_⟩
  · rw [size]
    exact rank_add (prepend_rank a _) (prepend_rank b _)
  · rw [size]
    exact rank_add (prepend_rank b _) (prepend_rank a _)
  · intro t
    apply n
    funext w
    have k := congrFun t (Fin.cons Y w)
    simp [extendPair,prepend,pol,sign] at k
    linarith
  · intro w hw
    by_cases t : w 0 = Y
    · simp [extendPair,prepend,e _ (step _ hw t)]
    simp [extendPair,prepend,pol,t,add_comm]
  all_goals
    rw [reflect_extend,u,v]
    rcases Nat.even_or_odd d with he|ho
    · rw [ite_eq_left he,ite_eq_left he,ite_eq_right (Nat.not_even_iff_odd.mpr he.add_one)]
    rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho),ite_eq_right (Nat.not_even_iff_odd.mpr ho),ite_eq_left ho.add_one]

theorem table_ghz (J : Type*) [Fintype J] [DecidableEq J] (z : ℂ) (h : conj z * z = 1) :
    table (vector (ghz (J := J) z)) = cat z := by
  funext w
  apply Complex.ofReal_injective
  rw [moments,read_vector,ghz_form,h,one_mul,cat_real]
  simp only [matrix,tens,Function.comp_apply,pauli,catC,basis]
  ring

theorem reflect_ghz (J : Type*) [Fintype J] [DecidableEq J] (z : ℂ) :
    reflect (table (vector (ghz (J := J) z))) = table (vector (ghz (conj z))) := by
  rw [← table_conjugate]
  congr 1
  funext x i
  simp [conjugate,vector,ghz,apply_ite (starRingEnd ℂ)]

theorem reflect_pair (J : Type*) [Fintype J] [DecidableEq J] (s : Bool) :
    reflect (Inertia.pair (J := J) s) = Inertia.pair (!s) := by
  have e (a : Bool) : Inertia.pair (J := J) a =
      table (vector (ghz (Complex.I * sign a))) :=
    (table_ghz J _ (by cases a <;> simp [sign])).symm
  rw [e,e,reflect_ghz]
  cases s <;> simp [sign]

assert_kernel_only reflect_extend
assert_kernel_only Pair.grow
assert_kernel_only reflect_pair
end
end TetraStereo.Clar.Quantum.Ranks
