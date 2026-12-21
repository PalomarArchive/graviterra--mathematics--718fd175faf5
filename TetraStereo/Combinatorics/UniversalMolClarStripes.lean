module

public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Equiv.Defs
public import TetraStereo.KernelOnly

@[expose] public section

/-! # Isolating a matching twice, at an arbitrarily prescribed bond -/
namespace TetraStereo.Clar
open Finset Equiv
abbrev Point := ℤ × ℤ

def Neighbor (a b : Point) : Prop :=
  (a.1 = b.1 ∧ a.2 = b.2) ∨ (a.1 = b.1 + 1 ∧ a.2 = b.2) ∨
  (a.1 = b.1 ∧ a.2 = b.2 + 1)

variable {I : Type*} {E : I → I → Prop}

/-- Matching P sends a right site to a left site. Missing bonds are permitted. -/
def Allowed (E : I → I → Prop) (P : Perm I) := ∀ i, E i (P i)

structure Chart (E : I → I → Prop) where
  L : I → Point
  R : I → Point
  li : Function.Injective L
  ri : Function.Injective R
  near : ∀ i j, E i j → Neighbor (L j) (R i)

def Chart.rotate (c : Chart E) : Chart E where
  L i := (1 - (c.L i).1 - (c.L i).2, (c.L i).1)
  R i := (-(c.R i).1 - (c.R i).2, (c.R i).1)
  li := by
    intro i j eq
    simp only [Prod.mk.injEq] at eq
    exact c.li (Prod.ext eq.2 (by omega))
  ri := by
    intro i j eq
    simp only [Prod.mk.injEq] at eq
    exact c.ri (Prod.ext eq.2 (by omega))
  near := by
    intro i j h
    have := c.near i j h
    simp only [Neighbor] at *
    omega

theorem apex (c : Chart E) (P : Perm I) (hp : Allowed E P) (v : I) :
    ∃ a : Chart E, (a.L (P v)).2 = (a.R v).2 + 1 := by
  rcases c.near v (P v) (hp v) with h|h|h
  · refine ⟨c.rotate.rotate, ?_⟩
    simp only [Chart.rotate]
    omega
  · exact ⟨c.rotate, h.1⟩
  · exact ⟨c, h.2⟩

variable [Fintype I] {P Q : Perm I}

theorem row_rigidity (c : Chart E) (hp : Allowed E P) (hq : Allowed E Q)
    (row : ∀ i, (c.L (P i)).2 = (c.L (Q i)).2) : Q = P := by
  classical
  by_contra ne
  obtain ⟨v, hv⟩ : ∃ i, Q i ≠ P i := by
    by_contra! e
    exact ne (Equiv.ext e)
  obtain ⟨i,hi,m⟩ := (univ.filter fun j => Q j ≠ P j).exists_max_image
    (fun j => (c.L (P j)).1) ⟨v, mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  have hn := (mem_filter.mp hi).2
  let j := P.symm (Q i)
  let k := Q.symm (P i)
  have hj : P j = Q i := P.apply_symm_apply _
  have hk : Q k = P i := Q.apply_symm_apply _
  have je : j ≠ i := fun e => hn (hj.symm.trans (congrArg P e))
  have ke : k ≠ i := fun e => hn ((congrArg Q e.symm).trans hk)
  have mj := m j (mem_filter.mpr ⟨mem_univ _, fun e => je (Q.injective (e.trans hj))⟩)
  have mk := m k (mem_filter.mpr ⟨mem_univ _, fun e => ke (P.injective (e.symm.trans hk))⟩)
  rw [hj] at mj
  have lo : (c.L (Q i)).1 ≠ (c.L (P i)).1 :=
    fun e => hn (c.li (Prod.ext e (row i).symm))
  have lo' : (c.L (P k)).1 ≠ (c.L (P i)).1 :=
    fun e => ke (P.injective (c.li (Prod.ext e ((row k).trans (congrArg (fun a => (c.L a).2) hk)))))
  have a := c.near i _ (hp i)
  have b := c.near i _ (hq i)
  have d := c.near k _ (hp k)
  have f := c.near k _ (hq k)
  rw [hk] at f
  have r := row i
  have s := row k
  rw [hk] at s
  unfold Neighbor at a b d f
  exact ke (c.ri (Prod.ext (by omega) (by omega)))

theorem stripes (c : Chart E) (hp : Allowed E P) (v : I) :
    ∃ z z' : I → Bool, (∀ j, z j ≠ z' j ↔ j = P v) ∧
      (∀ Q, Allowed E Q → (∀ i, z (Q i) = z (P i)) → Q = P) ∧
      (∀ Q, Allowed E Q → (∀ i, z' (Q i) = z' (P i)) → Q = P) := by
  classical
  obtain ⟨a, ha⟩ := apex c P hp v
  let z (j : I) := decide ((a.L j).2 % 2 = 0)
  let z' (j : I) := if j = P v then !(z j) else z j
  have same (Q : Perm I) (hq : Allowed E Q) (i : I) (e : z (Q i) = z (P i)) :
      (a.L (P i)).2 = (a.L (Q i)).2 := by
    have b := a.near i _ (hp i)
    have d := a.near i _ (hq i)
    simp [z] at e
    unfold Neighbor at b d
    omega
  refine ⟨z, z', fun j => ?_, fun Q hq h =>
    row_rigidity a hp hq (fun i => same Q hq i (h i)), ?_⟩
  · by_cases e : j = P v <;> simp [z', e]
  intro Q hq h
  have le (i : I) : (a.L (Q i)).2 ≤ (a.L (P i)).2 := by
    have b := a.near i _ (hp i)
    have d := a.near i _ (hq i)
    unfold Neighbor at b d
    by_cases e : i = v
    · subst i
      omega
    by_cases eq : Q i = P v
    · rw [eq] at d ⊢
      have ne : (a.R i).1 ≠ (a.R v).1 ∨ (a.R i).2 ≠ (a.R v).2 := by
        by_contra! hh
        exact e (a.ri (Prod.ext hh.1 hh.2))
      have f := a.near v _ (hp v)
      unfold Neighbor at f
      omega
    · exact (same Q hq i (by simpa [z',eq,P.injective.ne e] using h i)).symm.le
  apply row_rigidity a hp hq
  intro i
  by_contra neq
  have lt := sum_lt_sum (s := univ) (fun j _ => le j)
    ⟨i,mem_univ _,lt_of_le_of_ne (le i) (Ne.symm neq)⟩
  have a1 := Equiv.sum_comp Q (fun j => (a.L j).2)
  have a2 := Equiv.sum_comp P (fun j => (a.L j).2)
  exact (ne_of_lt lt) (a1.trans a2.symm)

assert_kernel_only row_rigidity
assert_kernel_only stripes
end TetraStereo.Clar
