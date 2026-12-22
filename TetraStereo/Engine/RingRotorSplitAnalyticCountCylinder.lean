module

public import TetraStereo.Engine.RingRotorSplitAnalyticCountAdaptive
public import TetraStereo.Engine.RingRotorSplitInverseBinary

@[expose] public section

/-!
# Adaptive erasure in an infinite clock

At each query make the next unused pair critical at the chosen
variance. The full transcript is then constant on a cylinder of
infinite clocks, even when every damping parameter is fixed in advance.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Inverse.Count.Strategy

theorem cylinder (A : Strategy) {v : ℕ → ℝ} (hv : ∀ i, 0 < v i)
    (n : ℕ) (S : ℕ → Pair) (hS : ∀ i, (S i).v = v i) :
    ∃ (m : ℕ) (T : ℕ → Pair), n ≤ m ∧ (∀ i, (T i).v = v i) ∧
      (∀ i < n, T i = S i) ∧
      ∀ U : ℕ → Pair, (∀ i < m, U i = T i) →
        trace (infoAt U 0) A = trace (infoAt T 0) A := by
  induction A generalizing S n with
  | stop => exact ⟨n,S,le_rfl,hS,fun _ _ => rfl,fun _ _ => rfl⟩
  | query x hx _ ih =>
    let p : Pair := ⟨x*v n,v n,mul_pos hx (hv n),hv n⟩
    let R := Function.update S n p
    have hR : ∀ i, (R i).v = v i := by
      intro i
      by_cases he : i = n
      · subst i; simp [R,p]
      · simpa [R,he] using hS i
    have he : ∀ U : ℕ → Pair, (∀ i < n+1, U i = R i) →
        infoAt U 0 x = infoAt R 0 x := by
      intro U hU
      have hc : critical (R (0+n)) = x := by
        simp [R,p,critical,(hv n).ne']
      have hh := invisible_tail (S := R) (T := U) 0 n (by
        intro j hj
        simpa using (hU j (Nat.lt_succ_of_le hj)).symm)
      rw [hc] at hh
      exact hh.symm
    obtain ⟨m,T,hm,hT,hpre,ht⟩ := ih (infoAt R 0 x) (n+1) R hR
    refine ⟨m,T,by omega,hT,?_,?_⟩
    · intro i hi
      rw [hpre i (by omega)]
      simp [R,hi.ne]
    · intro U hU
      have hu : ∀ i < n+1, U i = R i := fun i hi => (hU i (hi.trans_le hm)).trans (hpre i hi)
      rw [trace,trace,he U hu,he T hpre,ht U hU]

/-- No terminating deterministic strategy distinguishes all infinite
clocks. The alternatives can share all the v's and differ at one index. -/
theorem infinite_adaptive (A : Strategy) {v : ℕ → ℝ} (hv : ∀ i, 0 < v i) :
    ∃ (S T : ℕ → Pair) (m : ℕ), (∀ i, (S i).v = v i ∧ (T i).v = v i) ∧
      (∀ i, S i ≠ T i ↔ i = m) ∧ trace (infoAt T 0) A = trace (infoAt S 0) A := by
  obtain ⟨m,S,_,hS,_,ht⟩ := cylinder A hv 0 (fun i => ⟨1,v i,one_pos,hv i⟩) (fun _ => rfl)
  let p : Pair := ⟨(S m).u+1,v m,_root_.add_pos (S m).hu one_pos,hv m⟩
  refine ⟨S,Function.update S m p,m,?_,?_,ht _ (fun i hi => by simp [hi.ne])⟩
  · intro i
    by_cases he : i = m
    · subst i; simp [hS,p]
    · simp [hS,he]
  · intro i
    by_cases he : i = m
    · subst i
      simp only [Function.update_self,iff_true]
      intro hh
      have hh' : (S m).u = (S m).u + 1 := congrArg Pair.u hh
      linarith
    · simp [he]

assert_kernel_only cylinder
assert_kernel_only infinite_adaptive
end TetraStereo.Engine.RingSaddle.Inverse.Count.Strategy
end
