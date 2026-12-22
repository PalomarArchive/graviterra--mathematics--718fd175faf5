module

public import TetraStereo.Engine.RingRotorSplitInverseLimit

@[expose] public section

/-!
# A single variance separates binary clocks

Every variance strictly between the two critical variances works. The
bound on the first-symbol margin is independent of both tails.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Inverse
open Bridge

structure Channel (p q : Pair) (x : ℝ) : Prop where
  equal_scale : p.v = q.v
  lower : critical p < x
  upper : x < critical q

def symbol (p q r : Pair) := r = p ∨ r = q

namespace Channel
variable {p q : Pair} {x : ℝ} (I : Channel p q x)
include I

theorem pos : 0 < x := (critical_pos p).trans I.lower

theorem margin {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < p.v * (q.u-p.u) ∧
    p.v * (q.u-p.u) < step q.v x q.u b - step p.v x p.u a := by
  have hx := I.pos
  have hl := (div_lt_iff₀ p.hv).mp I.lower
  have hh := (lt_div_iff₀ q.hv).mp I.upper
  rw [← I.equal_scale] at hh
  have hlow : step p.v x p.u a < p.v * (p.u+p.v) := by
    have hu := (step_minimum p.v p.u 1 hx ha).2 (Set.mem_range_self 0)
    simp [cost] at hu
    apply lt_of_le_of_lt hu
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ hx]
    nlinarith only [mul_lt_mul_of_pos_left hl p.hu]
  have hhigh : p.v * (q.u+p.v) < step q.v x q.u b := by
    have hk : (q.u+q.v)^2 ≤ (1+x)*step q.v x q.u b := by
      rw [weighted q hx hb,total]
      exact le_add_of_nonneg_right (by positivity)
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+x by positivity)
    apply lt_of_lt_of_le _ hk
    rw [← I.equal_scale]
    nlinarith only [mul_lt_mul_of_pos_left hh (_root_.add_pos q.hu p.hv)]
  exact ⟨mul_pos p.hv (sub_pos.mpr (hl.trans hh)),by linarith⟩

theorem decode {r s : Pair} {a b : ℝ} (hr : symbol p q r) (hs : symbol p q s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : step r.v x r.u a = step s.v x s.u b) :
    r = s ∧ a = b := by
  have he : r = s := by
    rcases hr with rfl|rfl <;> rcases hs with rfl|rfl
    · rfl
    · obtain ⟨hc,hc'⟩ := I.margin ha hb
      linarith
    · obtain ⟨hc,hc'⟩ := I.margin hb ha
      linarith
    · rfl
  subst s
  refine ⟨rfl,?_⟩
  have hn : r.u-r.v*x ≠ 0 := by
    intro hc
    have hx : x = critical r := by
      rw [critical,eq_div_iff r.hv.ne',mul_comm]
      exact (sub_eq_zero.mp hc).symm
    rcases hr with rfl|rfl
    · exact I.lower.ne' hx
    · exact I.upper.ne hx
  have hx := I.pos
  have hd := sub_eq_zero.mpr h
  rw [difference r hx ha hb] at hd
  have hk := (div_eq_zero_iff.mp hd).resolve_right (by positivity)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hk).resolve_left (pow_ne_zero _ hn))

theorem single_finite {l m : List Pair} (hl : ∀ r ∈ l, symbol p q r)
    (hm : ∀ r ∈ m, symbol p q r) (h : record l x = record m x) : l = m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => rfl
    | cons r m => exact ((record_pos r m x I.pos).ne h).elim
  | cons r l ih =>
    cases m with
    | nil => exact ((record_pos r l x I.pos).ne' h).elim
    | cons s m =>
      obtain ⟨e,d⟩ := I.decode (hl r (by simp)) (hm s (by simp))
        ((record_regular l).1 x I.pos) ((record_regular m).1 x I.pos) h
      rw [e,ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
        (fun t ht => hm t (List.mem_cons_of_mem _ ht)) d]

theorem single_infinite {S T : ℕ → Pair} (hS : ∀ i, symbol p q (S i))
    (hT : ∀ i, symbol p q (T i)) (h : infoAt S 0 x = infoAt T 0 x) : S = T := by
  have hp (i : ℕ) (hi : infoAt S i x = infoAt T i x) :
      S i = T i ∧ infoAt S (i+1) x = infoAt T (i+1) x := by
    rw [unfold_infoAt S i x I.pos,unfold_infoAt T i x I.pos] at hi
    exact I.decode (hS i) (hT i) (info_pos S _ x I.pos).le (info_pos T _ x I.pos).le hi
  have he (i : ℕ) : infoAt S i x = infoAt T i x := by
    induction i with
    | zero => exact h
    | succ i ih => exact (hp i ih).2
  exact funext (fun i => (hp i (he i)).1)

theorem single_distinct {l : List Pair} {S : ℕ → Pair} (hl : ∀ r ∈ l, symbol p q r)
    (hS : ∀ i, symbol p q (S i)) (i : ℕ) : record l x ≠ infoAt S i x := by
  induction l generalizing i with
  | nil => exact (info_pos S i x I.pos).ne
  | cons r l ih =>
    intro h
    rw [unfold_infoAt S i x I.pos] at h
    have d := I.decode (hl r (by simp)) (hS i)
      ((record_regular l).1 x I.pos) (info_pos S _ x I.pos).le h
    exact ih (fun t ht => hl t (List.mem_cons_of_mem _ ht)) (i+1) d.2
end Channel

/-- Once the critical variance of the common last symbol is used,
nothing after that symbol affects the scalar reading. -/
theorem invisible_tail {S T : ℕ → Pair} (i n : ℕ)
    (h : ∀ j ≤ n, S (i+j) = T (i+j)) :
    infoAt S i (critical (S (i+n))) = infoAt T i (critical (S (i+n))) := by
  induction n generalizing i with
  | zero =>
    have he : S i = T i := h 0 le_rfl
    simp only [Nat.add_zero]
    have hx := critical_pos (S i)
    rw [unfold_infoAt S i _ hx,unfold_infoAt T i _ hx,← he]
    exact mul_left_cancel₀ (show 1+critical (S i) ≠ 0 by positivity)
      ((loss _ (info_pos S (i+1) _ hx).le).trans
        (loss _ (info_pos T (i+1) _ hx).le).symm)
  | succ n ih =>
    have he : S i = T i := h 0 (Nat.zero_le _)
    have hx := critical_pos (S (i+n.succ))
    have htail := ih (i+1) (by
      intro j hj
      rw [Nat.add_assoc,Nat.add_comm 1 j]
      exact h (j+1) (Nat.succ_le_succ hj))
    rw [Nat.add_assoc,Nat.add_comm 1 n] at htail
    rw [unfold_infoAt S i _ hx,unfold_infoAt T i _ hx,← he]
    unfold add
    rw [htail]

/-- Two distinct critical variances in a four-to-one ratio can erase
an entire suffix of the halving experiment. -/
theorem halving_loss {S T : ℕ → Pair} (l h : ℕ) {x : ℝ}
    (hl : critical (S l) = x/4) (hh : critical (S h) = x)
    (hs : ∀ j ≤ max l h, S j = T j) :
    infoAt S 0 (x/4) / infoAt S 0 x = infoAt T 0 (x/4) / infoAt T 0 x := by
  have hl' := invisible_tail (S := S) (T := T) 0 l
    (by intro j hj; simpa using hs j (hj.trans (le_max_left _ _)))
  have hh' := invisible_tail (S := S) (T := T) 0 h
    (by intro j hj; simpa using hs j (hj.trans (le_max_right _ _)))
  rw [Nat.zero_add,hl] at hl'
  rw [Nat.zero_add,hh] at hh'
  rw [hl',hh']

assert_kernel_only invisible_tail
assert_kernel_only halving_loss
assert_kernel_only Channel.margin
assert_kernel_only Channel.decode
assert_kernel_only Channel.single_finite
assert_kernel_only Channel.single_infinite
assert_kernel_only Channel.single_distinct

end TetraStereo.Engine.RingSaddle.Inverse
end
