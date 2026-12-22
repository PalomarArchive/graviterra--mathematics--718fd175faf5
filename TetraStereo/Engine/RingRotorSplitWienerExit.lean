module

public import TetraStereo.Engine.RingRotorSplitWienerTiming

@[expose] public section

/-!
# First exit of a fixed open interval

The interval (l,h) contains the origin in its closure. The stop is
defined even on paths that never leave. Its event of finiteness and the
choice of boundary are observed at the stop.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {l h t : ℝ} {ω : Ω}

def exits (B : ℝ → Ω → ℝ) (l h : ℝ) (ω : Ω) :=
  {t | 0 ≤ t ∧ (B t ω ≤ l ∨ h ≤ B t ω)}

def leaves (B : ℝ → Ω → ℝ) (l h : ℝ) := {ω | (exits B l h ω).Nonempty}

def first (B : ℝ → Ω → ℝ) (l h : ℝ) (ω : Ω) := sInf (exits B l h ω)

def exitValue (B : ℝ → Ω → ℝ) (l h : ℝ) (ω : Ω) := B (first B l h ω) ω

def upper (B : ℝ → Ω → ℝ) (l h : ℝ) := {ω | exitValue B l h ω = h}

theorem Process.first_exit (H : Process μ ℱ B) (hw : ω ∈ leaves B l h) :
    IsLeast (exits B l h ω) (first B l h ω) := by
  have he : IsClosed (exits B l h ω) := isClosed_Ici.inter
    ((isClosed_le (H.continuous ω) continuous_const).union
      (isClosed_le continuous_const (H.continuous ω)))
  exact he.isLeast_csInf hw ⟨0,fun _ hv => hv.1⟩

theorem Process.left_iff (H : Process μ ℱ B) (l h t : ℝ) (ω : Ω) :
    ω ∈ reached (first B l h) (leaves B l h) t ↔
      ∃ s ∈ Icc 0 t, B s ω ≤ l ∨ h ≤ B s ω := by
  constructor
  · exact fun hw => ⟨_,⟨(H.first_exit hw.1).1.1,hw.2⟩,(H.first_exit hw.1).1.2⟩
  · rintro ⟨s,hs,he⟩
    have hw : ω ∈ leaves B l h := ⟨s,hs.1,he⟩
    exact ⟨hw,le_trans ((H.first_exit hw).2 ⟨hs.1,he⟩) hs.2⟩

theorem Process.exit_stop (H : Process μ ℱ B) (l h : ℝ) :
    Stop ℱ (first B l h) (leaves B l h) := by
  refine ⟨fun _ hw => (H.first_exit hw).1.1,?_⟩
  intro t ht
  have he : reached (first B l h) (leaves B l h) t =
      {ω | -l ≤ peak (-B) t ω} ∪ {ω | h ≤ peak B t ω} := by
    ext ω
    rw [H.left_iff]
    have hp : Continuous (track B ω) := H.continuous ω
    have hn : Continuous (track (-B) ω) := hp.neg
    have h₁ := (isCompact_Icc : IsCompact (Icc (0:ℝ) t)).image hp
    have h₂ := (isCompact_Icc : IsCompact (Icc (0:ℝ) t)).image hn
    constructor
    · rintro ⟨s,hs,hx|hx⟩
      · exact Or.inl ((neg_le_neg hx).trans (le_csSup h₂.bddAbove ⟨s,hs,rfl⟩))
      · exact Or.inr (hx.trans (le_csSup h₁.bddAbove ⟨s,hs,rfl⟩))
    · rintro (hx|hx)
      · obtain ⟨s,hs,he⟩ := h₂.sSup_mem ⟨_,0,⟨le_rfl,ht⟩,rfl⟩
        exact ⟨s,hs,Or.inl (neg_le_neg_iff.mp (le_trans hx he.ge))⟩
      · obtain ⟨s,hs,he⟩ := h₁.sSup_mem ⟨_,0,⟨le_rfl,ht⟩,rfl⟩
        exact ⟨s,hs,Or.inr (le_trans hx he.ge)⟩
  have ha (s : ℝ) (hs : s ∈ Icc 0 t) : Measurable[ℱ t] (B s) :=
    (H.adapted _ hs.1).mono (ℱ.mono hs.2) le_rfl
  rw [he]
  have hcont : ∀ ω, Continuous (track B ω) := H.continuous
  let : MeasurableSpace Ω := ℱ t
  have hp := peak_measurable ht ha hcont
  have hn := peak_measurable (B := -B) ht (fun s hs => (ha s hs).neg)
    (fun ω => (hcont ω).neg)
  exact (measurableSet_le measurable_const hn).union (measurableSet_le measurable_const hp)

theorem Process.exit_before_range (H : Process μ ℱ B) (l h : ℝ) :
    Before (first B l h) (leaves B l h) (time B (h-l)) (arrived B (h-l)) := by
  intro t _ ω hw
  obtain ⟨u,hu,s,hs,he⟩ := (H.reached_iff _ _ _).mp hw
  apply (H.left_iff _ _ _ _).mpr
  by_contra! hn
  have hv := hn s ⟨hs.1,hs.2.trans hu.2⟩
  have hx := hn u hu
  exact he.not_gt (abs_lt.mpr ⟨by linarith [hx.1,hv.2],by linarith [hx.2,hv.1]⟩)


theorem Process.inside (H : Process μ ℱ B) (hl : l ≤ 0) (hh : 0 ≤ h) (ht : 0 ≤ t)
    (hbefore : ∀ s ∈ Ico 0 t, B s ω ∈ Ioo l h) : B t ω ∈ Icc l h := by
  constructor
  · by_contra! hx
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc' ht (H.continuous ω).continuousOn
      (show l ∈ Icc (B t ω) (B 0 ω) from ⟨hx.le,by rwa [H.start]⟩)
    have hs' : s < t := lt_of_le_of_ne hs.2 (by intro h; subst s; exact hx.ne he)
    exact (hbefore _ ⟨hs.1,hs'⟩).1.ne' he
  · by_contra! hx
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht (H.continuous ω).continuousOn
      (show h ∈ Icc (B 0 ω) (B t ω) from ⟨by rwa [H.start],hx.le⟩)
    have hs' : s < t := lt_of_le_of_ne hs.2 (by intro h; subst s; exact hx.ne' he)
    exact (hbefore _ ⟨hs.1,hs'⟩).2.ne he

theorem Process.at_boundary (H : Process μ ℱ B) (hl : l ≤ 0) (hh : 0 ≤ h)
    (hw : ω ∈ leaves B l h) : exitValue B l h ω = l ∨ exitValue B l h ω = h := by
  have hs := H.first_exit hw
  have hi := H.inside (ω := ω) hl hh hs.1.1 (fun s hst => by
    by_contra hn
    exact hst.2.not_ge (hs.2 (show s ∈ exits B l h ω from ⟨hst.1,by
      simp only [mem_Ioo,not_and,not_lt] at hn
      exact or_iff_not_imp_left.mpr (fun h => hn (lt_of_not_ge h))⟩)))
  exact hs.1.2.imp (fun he => le_antisymm he hi.1) (fun he => le_antisymm hi.2 he)

theorem Process.exit_known (H : Process μ ℱ B) (l h : ℝ) :
    Known ℱ (first B l h) (leaves B l h) (upper B l h) :=
  (H.seen_value (H.exit_stop l h)).known (H.exit_stop l h) (measurableSet_singleton h)

theorem Process.exit_meas (H : Process μ ℱ B) (l h : ℝ) : Measurable (exitValue B l h) := by
  refine (H.seen_value (H.exit_stop l h)).meas (H.exit_stop l h) (x := 0) ?_
  intro ω hw
  have he : exits B l h ω = ∅ := not_nonempty_iff_eq_empty.mp hw
  rw [first,he,Real.sInf_empty,H.start]

theorem Process.upper_meas (H : Process μ ℱ B) (l h : ℝ) : MeasurableSet (upper B l h) :=
  measurableSet_eq_fun (H.exit_meas l h) measurable_const

assert_kernel_only Process.exit_stop
assert_kernel_only Process.at_boundary
end TetraStereo.Engine.RingSaddle.Wiener
