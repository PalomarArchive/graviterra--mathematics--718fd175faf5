module

public import TetraStereo.Engine.RingRotorSplitExit
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Reading a stopped walk through the actual information recursion

An optional horizon represents either a finite record or the supremum over
all finite lengths. The bounds charge only the frozen prefix in either case.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Real

namespace TetraStereo.Engine.RingSaddle.SplitExit
open SplitTime

variable {L h K a : ℝ} {x : ℕ → ℝ} {n : ℕ} {N : Option ℕ}

def word (x : ℕ → ℝ) (n : ℕ) := (List.range n).map x
def walk (x : ℕ → ℝ) (n : ℕ) := (word x n).sum

theorem walk_step (x : ℕ → ℝ) (n : ℕ) : walk x (n+1) = walk x n + x n := by
  simp [walk, word, List.range_succ]

theorem walk_prefix (x : ℕ → ℝ) {i m : ℕ} (hi : i ≤ m) :
    partialSum (word x m) i = walk x i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  unfold partialSum walk word
  rw [List.range_add, List.map_append, List.take_left' (by simp)]

/-- A certificate of first attainment or survival at a finite horizon. -/
theorem first (x : ℕ → ℝ) (L h : ℝ) (n : ℕ) :
    ∃ k ≤ n, frozen L h x n = walk x k ∧
      (∀ j < k, walk x j ∈ Ico (h-L) h) ∧ (k = n ∨ walk x k ∉ Ico (h-L) h) := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simp [frozen, walk, word],by simp,Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨k,hk,he,hpre,hlast⟩ := ih
    rcases live_cases L h (walk x k) with ⟨hy,hy'⟩ | ⟨hy,hy'⟩
    · obtain rfl := hlast.resolve_right (not_not.mpr hy)
      refine ⟨k+1,le_rfl,?_,?_,Or.inl rfl⟩
      · simp only [frozen, he, hy', one_mul, walk_step]
      · intro i hi
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
        · exact hy
        · exact hpre i hlt
    · exact ⟨k,by omega,by simp only [frozen, he, hy', zero_mul, add_zero],hpre,Or.inr hy⟩

/-- Exact finite information in the normalized launch units of the bridge. -/
def finiteJ (a L : ℝ) (x : ℕ → ℝ) (m : ℕ) :=
  Bridge.info a (exp (-(2*L))) ((word x m).map exp)

/-- The choice none gives the infinite record. -/
def record (a L : ℝ) (x : ℕ → ℝ) : Option ℕ → ℝ
  | none => ⨆ m, finiteJ a L x m
  | some m => finiteJ a L x m

def beyond (n : ℕ) : Option ℕ → Prop
  | none => True
  | some m => n < m

theorem finite_mono (a L : ℝ) (x : ℕ → ℝ) : Monotone (finiteJ a L x) := by
  intro i m hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  unfold finiteJ word
  rw [List.range_add, List.map_append, List.map_append]
  exact info_append_mono a (exp_pos _) _ _

theorem finite_bounded (a L : ℝ) (x : ℕ → ℝ) : BddAbove (range (finiteJ a L x)) := by
  refine ⟨a^2 + (exp (x 0))^2 / exp (-(2*L)), ?_⟩
  rintro _ ⟨m,rfl⟩
  cases m with
  | zero => simp only [finiteJ, word, List.range_zero, List.map_nil, Bridge.info]; positivity
  | succ m =>
    unfold finiteJ word
    rw [List.range_succ_eq_map, List.map_cons, List.map_cons, Bridge.info]
    let xs := (((List.range m).map Nat.succ).map x).map exp
    have hz := (Bridge.step_minimum a (exp (x 0)) 1 (exp_pos (-(2*L)))
      (Bridge.info_nonneg a (exp_pos (-(2*L))).le xs)).2 (mem_range_self 0)
    simpa only [Bridge.cost, mul_one, one_pow, zero_add, zero_sub, neg_sq,
      zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using hz

theorem finite_le_record (a L : ℝ) (x : ℕ → ℝ) (hb : beyond n N) :
    finiteJ a L x (n+1) ≤ record a L x N := by
  cases N with
  | none => exact le_ciSup (finite_bounded a L x) _
  | some m => exact finite_mono a L x (show n+1 ≤ m from hb)

theorem record_pos (ha : 0 ≤ a) (L : ℝ) (x : ℕ → ℝ) (hb : beyond n N) :
    0 < record a L x N := by
  have hp : 0 < finiteJ a L x 1 := by
    simp only [finiteJ, word, List.range_succ, List.range_zero, List.nil_append,
      List.map_cons, List.map_nil, Bridge.info, Bridge.step]
    positivity
  exact hp.trans_le ((finite_mono a L x (Nat.succ_le_succ (Nat.zero_le n))).trans
    (finite_le_record a L x hb))

def envelope (a K : ℝ) := 1 + (exp K+a)^2 + 2/(exp (-K)+a)^2

theorem envelope_one (a K : ℝ) : 1 ≤ envelope a K := by
  unfold envelope
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (by positivity))

theorem step_control (ha : 0 ≤ a) (hL : 0 < L) (hb : ∀ i, |x i| ≤ K)
    (m j : ℕ) (z : ℝ) (hz : z ∈ (word x m).take j) :
    (exp z + a)^2 ≤ envelope a K ∧
      1 + exp (-(2*L)) ≤ envelope a K * (exp z + a)^2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hz)
  obtain ⟨hl,hu⟩ := abs_le.mp (hb i)
  have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ exp (x i)+a)
    (add_le_add_left (exp_le_exp.mpr hu) a) 2
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ exp (-K)+a)
    (add_le_add_left (exp_le_exp.mpr hl) a) 2
  have he : 2 ≤ envelope a K * (exp (-K)+a)^2 := by
    rw [← div_le_iff₀ (by positivity : 0 < (exp (-K)+a)^2)]
    exact le_add_of_nonneg_left (by positivity)
  have hn : 0 ≤ envelope a K := zero_le_one.trans (envelope_one _ _)
  constructor
  · exact h₁.trans ((le_add_of_nonneg_left zero_le_one).trans
      (le_add_of_nonneg_right (by positivity)))
  · exact (show 1 + exp (-(2*L)) ≤ 2 by
      linarith only [exp_le_one_iff.mpr (by linarith : -(2*L) ≤ 0)]).trans
        (he.trans (mul_le_mul_of_nonneg_left h₂ hn))

def charge (a K : ℝ) (n : ℕ) := ((n:ℝ)+1)*envelope a K + 1

theorem charge_gt (a K : ℝ) (n : ℕ) : 1 < charge a K n := by
  have hc : 0 < envelope a K := zero_lt_one.trans_le (envelope_one _ _)
  unfold charge
  exact lt_add_of_pos_left _ (by positivity)

theorem upper_info (ha : 0 ≤ a) (hL : 0 < L) (hb : ∀ i, |x i| ≤ K)
    (hn : beyond n N) (ht : h ≤ frozen L h x n) :
    exp (2*h) ≤ charge a K n * record a L x N := by
  obtain ⟨k,hk,he,hpre,_⟩ := first x L h n
  rw [he] at ht
  have hk' : k < (word x (n+1)).length := by simpa [word] using Nat.lt_succ_of_le hk
  have hs := upper_exit_cost ha (envelope_one a K) (word x (n+1)) k hk'
    (step_control ha hL hb _ _) (h := h)
    (by rwa [walk_prefix x (by omega : k ≤ n+1)]) (by
      intro j hj
      rw [walk_prefix x (by omega : j ≤ n+1)]
      rcases Nat.eq_or_lt_of_le hj with rfl | hj'
      · linarith
      · exact (hpre _ hj').1)
  have hc := envelope_one a K
  have he' : ((k:ℝ)+1)*envelope a K ≤ charge a K n := by
    have : (k:ℝ) ≤ n := by exact_mod_cast hk
    unfold charge
    nlinarith
  exact hs.trans (mul_le_mul he' (finite_le_record a L x hn)
    (Bridge.info_nonneg _ (exp_pos _).le _) (zero_le_one.trans (charge_gt _ _ _).le))

theorem lower_info (ha : 0 ≤ a) (hL : 0 < L) (hh : h ≤ L) (hb : ∀ i, |x i| ≤ K)
    (ht : frozen L h x n < h-L) (N : Option ℕ) :
    record a L x N ≤ charge a K n * exp (2*h) := by
  obtain ⟨k,hk,he,hpre,_⟩ := first x L h n
  rw [he] at ht
  cases k with
  | zero =>
    simp [walk, word] at ht
    linarith
  | succ k =>
    have hc := envelope_one a K
    have hi (m : ℕ) : finiteJ a L x m ≤ charge a K n * exp (2*h) := by
      let j := max m (k+1)
      have hk' : k < j := le_max_right m (k+1)
      refine (finite_mono a L x (le_max_left m (k+1))).trans ?_
      have hs := lower_exit_cost ha hc (word x j) k (by simpa [word] using hk')
        (fun z hz => (step_control ha hL hb _ _ _ hz).1) (h := h)
        (fun i hi => by
          rw [walk_prefix x (by omega : i ≤ j)]
          exact (hpre i (Nat.lt_succ_of_le hi)).2.le)
        (by rw [walk_prefix x hk']; exact ht.le)
      refine hs.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
      have : (k:ℝ)+1 ≤ n := by exact_mod_cast hk
      unfold charge
      nlinarith
    cases N with
    | some m => exact hi m
    | none => exact ciSup_le hi

def exponent (a L : ℝ) (x : ℕ → ℝ) (N : Option ℕ) := log (record a L x N) / (2*L)

theorem record_measurable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (H : ∀ i, Measurable (X i)) (a L : ℝ) (N : Option ℕ) :
    Measurable (fun ω => record a L (fun i => X i ω) N) := by
  have hl (l : List ℕ) : Measurable (fun ω => Bridge.info a (exp (-(2*L)))
      ((l.map (fun i => X i ω)).map exp)) := by
    induction l with
    | nil => exact measurable_const
    | cons i l ih =>
      simp only [List.map_cons, Bridge.info, Bridge.step]
      have hm := (H i).exp
      fun_prop
  cases N with
  | some m => exact hl (List.range m)
  | none => exact Measurable.iSup (fun m => hl (List.range m))

theorem exponent_measurable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (H : ∀ i, Measurable (X i)) (a L : ℝ) (N : Option ℕ) :
    Measurable (fun ω => exponent a L (fun i => X i ω) N) :=
  (record_measurable H a L N).log.div_const _

assert_kernel_only record_measurable
assert_kernel_only upper_info
assert_kernel_only lower_info

end TetraStereo.Engine.RingSaddle.SplitExit
