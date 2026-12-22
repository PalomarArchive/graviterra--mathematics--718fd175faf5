module

public import TetraStereo.Engine.RingRotorSplitPoissonLaw

@[expose] public section

/-!
# The inverted sequence lists exactly the actual turn levels

Local finiteness away from zero suffices. Deterministic cutoffs are
counted at the left endpoint of each interval. Rational suprema forget
this convention without losing or inserting any point.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace TetraStereo.Engine.RingSaddle.Clock.Turns

variable {C : ℝ} {z : Level C → ℕ} {B : Set ℝ}

/-- A point is recovered at the index counting its strict predecessors
when the levels are read downwards from the terminal range. -/
theorem recover_index (hc : 0 < C)
    (ha : ∀ q, z q = (Ico (val q) C ∩ B).ncard)
    (hf : ∀ q, 0 < q → q < C → (Ico q C ∩ B).Finite)
    {y : ℝ} (hy : y ∈ Ioo 0 C ∩ B) :
    recover C z (Ioo y C ∩ B).ncard = y := by
  refine eq_recover hc hy.1.1 hy.1.2.le ?_ ?_
  · intro q hq
    rw [ha q] at hq
    by_contra! he
    apply hq.not_ge
    apply ncard_le_ncard _ ((hf y hy.1.1 hy.1.2).subset ?_)
    · exact fun _ hx => ⟨⟨he.trans_le hx.1.1,hx.1.2⟩,hx.2⟩
    · exact fun _ hx => ⟨⟨hx.1.1.le,hx.1.2⟩,hx.2⟩
  · intro q hq
    rw [ha q]
    apply ncard_lt_ncard _ (hf _ q.property.1 q.property.2)
    refine ⟨fun _ hx => ⟨⟨(hq.trans hx.1.1).le,hx.1.2⟩,hx.2⟩,fun he => ?_⟩
    exact (lt_irrefl y) (he (show y ∈ Ico (val q) C ∩ B from
      ⟨⟨hq.le,hy.1.2⟩,hy.2⟩)).1.1

theorem recover_mem (hc : 0 < C)
    (ha : ∀ q, z q = (Ico (val q) C ∩ B).ncard)
    (hf : ∀ q, 0 < q → q < C → (Ico q C ∩ B).Finite)
    (n : ℕ) (hy : 0 < recover C z n) (hy' : recover C z n < C) :
    recover C z n ∈ B := by
  let y := recover C z n
  change 0 < y at hy
  change y < C at hy'
  change y ∈ B
  by_contra h
  have hp := half_pos hy
  have hq := half_lt_self hy
  have hk := hf (y/2) hp (hq.trans hy')
  obtain ⟨l,u,⟨hl,hu⟩,he⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hk.isClosed.isOpen_compl.mem_nhds (show y ∈ (Ico (y/2) C ∩ B)ᶜ from fun hy => h hy.2))
  obtain ⟨q,hqa,hqb⟩ := exists_rat_btwn (lt_min hu hy')
  let a : Level C := ⟨q,hy.trans hqa,(lt_min_iff.mp hqb).2⟩
  have hna : z a ≤ n := le_of_not_gt fun hg => hqa.not_ge (le_recover hc hg)
  apply (max_lt hl hq).not_ge
  apply recover_le hc (hp.le.trans (le_max_right _ _))
  intro b hb
  by_contra! hbl
  have hba : z b ≤ z a := by
    rw [ha b,ha a]
    apply ncard_le_ncard _ (hf _ a.property.1 a.property.2)
    intro x hx
    refine ⟨⟨le_of_not_gt fun hx' => ?_,hx.1.2⟩,hx.2⟩
    have hh := hbl.trans_le hx.1.1
    exact he (show x ∈ Ioo l u from ⟨(max_lt_iff.mp hh).1,
      hx'.trans (lt_min_iff.mp hqb).1⟩)
      ⟨⟨(max_lt_iff.mp hh).2.le,hx.1.2⟩,hx.2⟩
  exact hb.not_ge (hba.trans hna)

theorem recover_range (hc : 0 < C)
    (ha : ∀ q, z q = (Ico (val q) C ∩ B).ncard)
    (hf : ∀ q, 0 < q → q < C → (Ico q C ∩ B).Finite)
    (hv : Valid C (recover C z)) :
    range (recover C z) = Ioo 0 C ∩ B := by
  ext y
  constructor
  · rintro ⟨n,rfl⟩
    have h := (hv.ordered.antitone (Nat.zero_le n)).trans_lt hv.below
    exact ⟨⟨hv.positive n,h⟩,recover_mem hc ha hf n (hv.positive n) h⟩
  · intro hy
    exact ⟨_,recover_index hc ha hf hy⟩

namespace Process

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} {H : ℝ → MeasurableSpace Ω}
  {N : ℝ → ℝ → Ω → ℕ} {B : Ω → Set ℝ} [IsProbabilityMeasure μ]

/-- If the count versions count actual turns at each deterministic
interval, the recovered path enumerates *all* turns strictly below C
simultaneously on one event of probability one. -/
theorem enumerates (h : Process μ H N) (hc : 0 < C)
    (ha : ∀ q, 0 < q → q < C → ∀ᵐ ω ∂μ, N q C ω = (Ico q C ∩ B ω).ncard)
    (hf : ∀ᵐ ω ∂μ, ∀ q, 0 < q → q < C → (Ico q C ∩ B ω).Finite) :
    ∀ᵐ ω ∂μ, range (sequence N C ω) = Ioo 0 C ∩ B ω := by
  have hm : ∀ᵐ ω ∂μ, ∀ q : Level C,
      observation N C ω q = (Ico (val q) C ∩ B ω).ncard :=
    ae_all_iff.mpr fun q => ha _ q.property.1 q.property.2
  filter_upwards [hm,hf,(h.restart hc).valid hc] with ω hω hfω hv
  exact recover_range hc hω hfω hv

end Process
assert_kernel_only recover_index
assert_kernel_only recover_mem
assert_kernel_only recover_range
assert_kernel_only Process.enumerates
end TetraStereo.Engine.RingSaddle.Clock.Turns
end
