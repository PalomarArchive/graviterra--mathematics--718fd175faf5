module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import TetraStereo.Combinatorics.UniversalMolMirrorJointRows

@[expose] public section

/-!
# A finite length bound for joint measurements

A word of less than 2 n² letters suffices in each slot. Multiplying
the paired masks coordinatewise retains exactly the common returners.
The difference of the two observed counts is a linear functional on
this product. Thus one can shorten one slot at a time.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Joint

variable {A I : Type} [DecidableEq I] (f g : A → Equiv.Perm I)

abbrev Words (A : Type) := List (List (A × Bool))
abbrev Mask (I : Type) := Bool × I → ℚ

def joint (ws : Words A) : Mask I := (ws.map (row f g)).prod

theorem joint_value (ws : Words A) (d : Bool) (i : I) :
    joint f g ws (d,i) =
      if ws.all (fun w => decide (run (if d then g else f) w i = i)) then 1 else 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change row f g w (d,i) * joint f g ws (d,i) = _
    rw [ih]
    by_cases e : run (if d then g else f) w i = i <;> simp [row,e]

variable [Fintype I]

def Balanced (x : Mask I) : Prop := (∑ i, x (false,i)) = ∑ i, x (true,i)

theorem balanced_iff (ws : Words A) :
    Balanced (joint f g ws) ↔ trace f ws = trace g ws := by
  unfold Balanced trace hits
  simp only [joint_value,Bool.false_eq_true,↓reduceIte,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_inj]

omit [DecidableEq I] in
theorem balanced_span (S : Set (Mask I)) (h : ∀ x ∈ S, Balanced x)
    {x : Mask I} (e : x ∈ Submodule.span ℚ S) : Balanced x := by
  induction e using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp [Balanced]
  | add y z _ _ a b =>
    unfold Balanced at *
    simp only [Pi.add_apply,Finset.sum_add_distrib,a,b]
  | smul t y _ a =>
    unfold Balanced at *
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,a]

def Short (n k : ℕ) (ws : Words A) : Prop :=
  ws.length ≤ k ∧ ∀ w ∈ ws, w.length < 2*n^2

theorem spans (k : ℕ) (ws : Words A) (h : ws.length ≤ k) :
    joint f g ws ∈ Submodule.span ℚ (joint f g '' {v | Short (Fintype.card I) k v}) := by
  let S := Submodule.span ℚ (joint f g '' {v | Short (Fintype.card I) k v})
  have step (xs : Words A) (ys : Words A) (n : xs.length + ys.length ≤ k)
      (ok : ∀ w ∈ ys, w.length < 2*(Fintype.card I)^2) :
      joint f g (xs ++ ys) ∈ S := by
    induction xs generalizing ys with
    | nil => exact Submodule.subset_span ⟨ys,⟨by simpa using n,ok⟩,rfl⟩
    | cons w xs ih =>
      have m := row_short f g w
      change row f g w * joint f g (xs ++ ys) ∈ S
      generalize row f g w = z at m ⊢
      induction m using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨v,l,rfl⟩ := hz
        have len : xs.length + (v::ys).length ≤ k := by
          simp only [List.length_cons] at n ⊢
          omega
        have m' := ih (v::ys) len (List.forall_mem_cons.mpr ⟨l,ok⟩)
        have eq : row f g v * joint f g (xs ++ ys) = joint f g (xs ++ v::ys) := by
          simp only [joint,List.map_append,List.map_cons,List.prod_append,List.prod_cons]
          rw [mul_left_comm]
        rwa [eq]
      | zero => rw [zero_mul]; exact S.zero_mem
      | add x y _ _ a b => rw [add_mul]; exact S.add_mem a b
      | smul t x _ a => rw [smul_mul_assoc]; exact S.smul_mem t a
  simpa using step ws [] h (by simp)

theorem finite_iff (k : ℕ) (small : Fintype.card I < 2^(k+1)) :
    (∀ ws, Short (Fintype.card I) k ws → trace f ws = trace g ws) ↔
      ∃ u : Equiv.Perm I, ∀ a i, u (f a i) = g a (u i) := by
  rw [← words_iff f g k small]
  refine ⟨?_,fun h ws hw => h ws hw.1⟩
  intro h ws n
  rw [← balanced_iff]
  apply balanced_span _ _ (spans f g k ws n)
  rintro _ ⟨v,hv,rfl⟩
  exact (balanced_iff f g v).mpr (h v hv)

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Joint
