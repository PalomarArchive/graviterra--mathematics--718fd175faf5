module

public import TetraStereo.Engine.RingRotorSplitAnalyticCountLayout

@[expose] public section

/-!
# Sharpness against arbitrary deterministic adaptive readings

The lower bound holds at every clock, for the distinct variances on
its own transcript. No regularity is required of the branch rules.
The common strict upper bound on v can be chosen as one.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Inverse.Count
open Finset Filter
open scoped Topology

private theorem extend_panel {t : Finset ℝ} (ht : ∀ x ∈ t, 0 < x) {n : ℕ} (hn : t.card ≤ n) :
    ∃ s : Finset ℝ, (∀ x ∈ s, 0 < x) ∧ s.card = n ∧ t ⊆ s := by
  induction n,hn using Nat.le_induction with
  | base => exact ⟨t,ht,rfl,Subset.rfl⟩
  | succ n _ ih =>
    obtain ⟨s,hs,hc,he⟩ := ih
    obtain ⟨x,hx,hh⟩ := (Set.Ioi_infinite (0:ℝ)).exists_notMem_finset s
    refine ⟨insert x s,?_,by rw [card_insert_of_notMem hh,hc],he.trans (subset_insert _ _)⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact hx
    · exact hs y hy

theorem fewer {m : List Pair} {c : ℝ} (hv : ∀ p ∈ m, p.v < c)
    {t : Finset ℝ} (ht : ∀ x ∈ t, 0 < x) (hn : t.card < 2*m.length - 1) :
    ∃ n : List Pair, n.length = m.length ∧ (∀ p ∈ n, p.v < c) ∧
      (∀ x ∈ t, record n x = record m x) ∧ code n ≠ code m := by
  have hm : m ≠ [] := by rintro rfl; simp at hn
  obtain ⟨s,hs,hc,he⟩ := extend_panel ht hn.le
  obtain ⟨x,hx,hxt⟩ := exists_mem_notMem_of_card_lt_card (hn.trans_eq hc.symm)
  let f : ℝ → (s → ℝ) := fun a i => values s m i + if i.val = x then a else 0
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    by_cases hi : i.val = x <;> simp [f,hi] <;> fun_prop
  have hf0 : f 0 = values s m := by ext; simp [f]
  have hf' : Tendsto f (𝓝[>] 0) (𝓝 (values s m)) := by
    rw [← hf0]
    exact hf.continuousAt.continuousWithinAt
  obtain ⟨a,⟨n,hlen,hr,hv'⟩,ha⟩ :=
    ((hf'.eventually (attainable hm hs hc hv)).and self_mem_nhdsWithin).exists
  refine ⟨n,hlen,hv',?_,?_⟩
  · intro y hy
    have hne : y ≠ x := by rintro rfl; contradiction
    simpa [values,f,hne] using congrFun hr (⟨y,he hy⟩ : s)
  · intro hcode
    have h := (finite_iff n m).mpr hcode x (hs x hx)
    have hh := congrFun hr (⟨x,hx⟩ : s)
    simp [values,f,h] at hh
    exact (show 0 < a from ha).ne' hh

inductive Strategy where
  | stop
  | query (x : ℝ) (hx : 0 < x) (next : ℝ → Strategy)

namespace Strategy
def trace (K : Curve) : Strategy → List (ℝ × ℝ)
  | stop => []
  | query x _ next => (x,K x) :: trace K (next (K x))

def panel (K : Curve) (S : Strategy) := ((trace K S).map Prod.fst).toFinset

theorem positive (K : Curve) (S : Strategy) : ∀ x ∈ panel K S, 0 < x := by
  induction S with
  | stop => simp [panel,trace]
  | query x hx next ih =>
    simpa [panel,trace,hx] using ih (K x)

theorem same_trace (K L : Curve) (S : Strategy) (he : ∀ x ∈ panel K S, L x = K x) :
    trace L S = trace K S := by
  induction S with
  | stop => rfl
  | query x hx next ih =>
    have hh := he x (by simp [panel,trace])
    rw [trace,trace,hh,ih (K x)]
    intro y hy
    exact he y (by simp [panel,trace] at hy ⊢; exact Or.inr hy)

/-- Every short branch leaves an alternative clock with the same transcript. -/
theorem adaptive (S : Strategy) {m : List Pair} {c : ℝ} (hv : ∀ p ∈ m, p.v < c)
    (hn : (panel (record m) S).card < 2*m.length - 1) :
    ∃ n : List Pair, n.length = m.length ∧ (∀ p ∈ n, p.v < c) ∧
      trace (record n) S = trace (record m) S ∧ code n ≠ code m := by
  obtain ⟨n,h₁,h₂,h₃,h₄⟩ := fewer hv (positive _ _) hn
  exact ⟨n,h₁,h₂,same_trace _ _ _ h₃,h₄⟩

end Strategy
assert_kernel_only fewer
assert_kernel_only Strategy.positive
assert_kernel_only Strategy.same_trace
assert_kernel_only Strategy.adaptive
end TetraStereo.Engine.RingSaddle.Inverse.Count
end
