module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import TetraStereo.Combinatorics.UniversalMolPortRows
public import TetraStereo.Combinatorics.UniversalMolMirrorJointFinite
public import TetraStereo.Combinatorics.UniversalMolMirrorJointBasis

@[expose] public section

/-!
# Finite return tests in the presence of dead ends

The two systems use the same expansion coefficients for each return
indicator. Products of these indicators select exactly the starting
sites where every requested walk succeeds and returns. This lets each
word in a joint test be shortened independently, without changing how
many words are tested together.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
open Joint (Words Mask Balanced Short)

variable {A I : Type} [DecidableEq I] (p q : System A I)

def joint (ws : Words A) : Mask I := (ws.map (row p q)).prod

theorem joint_value (ws : Words A) (d : Bool) (i : I) :
    joint p q ws (d,i) =
      if ws.all (fun w => decide (run (if d then q else p) w i = some i)) then 1 else 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change row p q w (d,i) * joint p q ws (d,i) = _
    rw [ih]
    by_cases e : run (if d then q else p) w i = some i <;> simp [row,e]

variable [Fintype I]

theorem balanced_iff (ws : Words A) :
    Balanced (joint p q ws) ↔ trace p ws = trace q ws := by
  unfold Balanced trace Joint.hits
  simp only [joint_value,Bool.false_eq_true,↓reduceIte,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_inj]

theorem spans (k : ℕ) (ws : Words A) (h : ws.length ≤ k) :
    joint p q ws ∈ Submodule.span ℚ (joint p q '' {v | Short (Fintype.card I) k v}) := by
  let S := Submodule.span ℚ (joint p q '' {v | Short (Fintype.card I) k v})
  have extend (xs : Words A) (ys : Words A) (n : xs.length + ys.length ≤ k)
      (ok : ∀ w ∈ ys, w.length < 2*(Fintype.card I)^2) :
      joint p q (xs ++ ys) ∈ S := by
    induction xs generalizing ys with
    | nil => exact Submodule.subset_span ⟨ys,⟨by simpa using n,ok⟩,rfl⟩
    | cons w xs ih =>
      have m := row_short p q w
      change row p q w * joint p q (xs ++ ys) ∈ S
      generalize row p q w = z at m ⊢
      induction m using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨v,l,rfl⟩ := hz
        have len : xs.length + (v::ys).length ≤ k := by
          simp only [List.length_cons] at n ⊢
          omega
        have eq : row p q v * joint p q (xs ++ ys) = joint p q (xs ++ v::ys) := by
          simp only [joint,List.map_append,List.map_cons,List.prod_append,List.prod_cons]
          rw [mul_left_comm]
        rw [eq]
        exact ih (v::ys) len (List.forall_mem_cons.mpr ⟨l,ok⟩)
      | zero => rw [zero_mul]; exact S.zero_mem
      | add x y _ _ a b => rw [add_mul]; exact S.add_mem a b
      | smul t x _ a => rw [smul_mul_assoc]; exact S.smul_mem t a
  simpa using extend ws [] h (by simp)

theorem shorten (k : ℕ)
    (h : ∀ ws, Joint.Short (Fintype.card I) k ws → trace p ws = trace q ws) :
    ∀ ws : List (List (A × Bool)), ws.length ≤ k → trace p ws = trace q ws := by
  intro ws n
  rw [← balanced_iff]
  apply Joint.balanced_span _ _ (spans p q k ws n)
  rintro _ ⟨v,hv,rfl⟩
  exact (balanced_iff p q v).mpr (h v hv)

/-- For a given pair of systems, at most twice the population size
many admissible tests span all the joint masks of a given arity bound.
This asserts existence and does not enumerate the tests. -/
theorem select_tests (k : ℕ) :
    ∃ xs : List (Words A), xs.length ≤ 2 * Fintype.card I ∧
      (∀ ws ∈ xs, Short (Fintype.card I) k ws) ∧
      (∀ ws : Words A, ws.length ≤ k →
        joint p q ws ∈ Submodule.span ℚ (joint p q '' {v | v ∈ xs})) ∧
      ((∀ ws ∈ xs, trace p ws = trace q ws) ↔
        ∀ ws : Words A, ws.length ≤ k → trace p ws = trace q ws) := by
  obtain ⟨xs,len,short,gen⟩ := Joint.select_basis (joint p q) (Short (Fintype.card I) k)
  rw [Module.finrank_pi,Fintype.card_prod,Fintype.card_bool] at len
  have incl : Submodule.span ℚ (joint p q '' {v | Short (Fintype.card I) k v}) ≤
      Submodule.span ℚ (joint p q '' {v | v ∈ xs}) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    exact gen v hv
  refine ⟨xs,len,short,fun ws n => incl (spans p q k ws n),?_,?_⟩
  · intro h ws n
    rw [← balanced_iff]
    apply Joint.balanced_span _ _ (incl (spans p q k ws n))
    rintro _ ⟨v,hv,rfl⟩
    exact (balanced_iff p q v).mpr (h v hv)
  exact fun h ws hw => h ws (short ws hw).1

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
