module

public import TetraStereo.Engine.RingRotorSplitInverse

@[expose] public section

/-!
# Finite inverse clock: exactly the last sum is retained
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Inverse
open Bridge

def record : List Pair → Curve
  | [] => fun _ => 0
  | p :: l => add p (record l)

/-- Retain every pair, replacing just the last by (sum,0). -/
def code : List Pair → List (ℝ × ℝ)
  | [] => []
  | [p] => [(total p,0)]
  | p :: q :: l => (p.u,p.v) :: code (q :: l)

theorem code_length (l : List Pair) : (code l).length = l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    cases l with
    | nil => rfl
    | cons q l => exact congrArg Nat.succ ih

theorem record_regular (l : List Pair) : Regular (record l) := by
  induction l with
  | nil => exact ⟨fun _ _ => le_rfl, fun _ _ _ _ => by simp [record]⟩
  | cons p l ih => exact add_regular p ih

theorem record_pos (p : Pair) (l : List Pair) : Pos (record (p :: l)) :=
  add_pos p (record_regular l)

private theorem not_empty (p : Pair) (l : List Pair) :
    ¬ Agree (record []) (record (p::l)) :=
  fun h => (record_pos p l 1 one_pos).ne (h _ one_pos)

private theorem not_last (p q r : Pair) (l : List Pair) :
    ¬ Agree (record [p]) (record (q::r::l)) := by
  intro h
  have hpq : p = q := identify (record_regular []) (record_pos r l) h
  subst q
  exact not_empty r l (strip p (record_regular []) (record_regular _) h)

theorem finite_iff (l m : List Pair) :
    Agree (record l) (record m) ↔ code l = code m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩
    | cons q m =>
      exact ⟨fun h => (not_empty q m h).elim,
        fun h => by have := congrArg List.length h; simp [code_length] at this⟩
  | cons p l ih =>
    cases m with
    | nil =>
      exact ⟨fun h => (not_empty p l (fun x hx => (h x hx).symm)).elim,
        fun h => by have := congrArg List.length h; simp [code_length] at this⟩
    | cons q m =>
      cases l with
      | nil =>
        cases m with
        | nil =>
          have hu := p.hu
          have hv := p.hv
          have hu' := q.hu
          have hv' := q.hv
          simp only [Agree, record, add, step, mul_zero, add_zero, code, total,
            List.cons.injEq, Prod.mk.injEq, and_true]
          constructor
          · intro h
            have := h 1 one_pos
            norm_num at this
            nlinarith
          · intro h x hx
            rw [h]
        | cons r m =>
          exact ⟨fun h => (not_last p q r m h).elim,
            fun h => by have := congrArg List.length h; simp [code_length] at this⟩
      | cons r l =>
        cases m with
        | nil =>
          exact ⟨fun h => (not_last q p r l (fun x hx => (h x hx).symm)).elim,
            fun h => by have := congrArg List.length h; simp [code_length] at this⟩
        | cons s m =>
          rw [code,code,List.cons.injEq]
          constructor
          · intro h
            have hpq : p = q := identify (record_regular (r :: l)) (record_pos s m) h
            subst q
            exact ⟨rfl,(ih _).mp (strip p (record_regular _) (record_regular _) h)⟩
          · rintro ⟨h₁,h₂⟩
            have hpq := Pair.ext (Prod.mk.inj h₁).1 (Prod.mk.inj h₁).2
            subst q
            intro x hx
            change step p.v x p.u (record (r::l) x) = step p.v x p.u (record (s::m) x)
            rw [(ih _).mpr h₂ _ hx]

theorem length_recovered {l m : List Pair} (h : Agree (record l) (record m)) :
    l.length = m.length := by
  simpa only [code_length] using congrArg List.length ((finite_iff l m).mp h)

assert_kernel_only code_length
assert_kernel_only record_regular
assert_kernel_only record_pos
assert_kernel_only finite_iff
assert_kernel_only length_recovered
end TetraStereo.Engine.RingSaddle.Inverse
end
