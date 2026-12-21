module

public import TetraStereo.Combinatorics.UniversalMolClarRanksCover

@[expose] public section

/-! # Exact marginal order with complex and real-part rank constraints

Each competitor is an arbitrary trace-one ensemble on the full set of
spins. The support assumption and both rank constraints concern only
the target. The lower examples are normalized in the physical space.
-/
namespace TetraStereo.Clar.Quantum.Ranks
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

variable {D : Type*} [Fintype D] [DecidableEq D] {k i j d r s : ℕ}

theorem Failure.prepared (D : Type*) [Fintype D] [DecidableEq D]
    {L : Table (Fin k) → Prop} (h : Failure L (Quiet k d)) (hk : 1 ≤ k) :
    ∃ (i j : ℕ) (A : Ens (Spin (Fin k)) i) (B : Ens (Spin (Fin k)) j) (c : ℂ),
      L (table A) ∧ Hidden (2*k+d) (scale c (prepare D A)) (scale c (prepare D B)) := by
  obtain ⟨i,j,A,B,lim,_,ne,e⟩ := h.witness (quiet_identity hk d)
  have n : gram (prepare D A) ≠ gram (prepare D B) := mt (prepare_inj ..).mp ne
  have g : Physical (2*k+d-1) (prepare D A) (prepare D B) := by
    apply tagged_iff.mpr
    apply (through_iff Ring.reach Ring.cheap).mpr
    exact fun w l => e w (.inl (by omega))
  obtain ⟨c,_,a,b,m⟩ := normalize_two _ _ g.mass n
  refine ⟨i,j,A,B,c,lim,a,b,m,?_⟩
  intro w z l
  rw [read_scale,read_scale,g w z l]

theorem physical_lower (D : Type*) [Fintype D] [DecidableEq D]
    (hk : 1 ≤ k) (hr : 1 ≤ r) (hs : r ≤ s) :
    ∃ (i j : ℕ) (A : Ens (Lab (Fin k) D) i) (B : Ens (Lab (Fin k) D) j),
      (OnCover A ∧ Budget A r s) ∧ Hidden (threshold k r s) A B := by
  obtain ⟨i,j,A,B,c,lim,h⟩ := (lower k hr hs).prepared D hk
  exact ⟨i,j,_,_,⟨on_cover_scale A c,
    ((budget_prepare A r s).mpr ((table_limits _).mp lim)).scale c⟩,h⟩

theorem physical_real_lower (D : Type*) [Fintype D] [DecidableEq D]
    (hk : 1 ≤ k) (hr : 1 ≤ r) :
    ∃ (i j : ℕ) (A : Ens (Lab (Fin k) D) i) (B : Ens (Lab (Fin k) D) j),
      (OnCover A ∧ RealBudget A r) ∧ Hidden (realOrder k r) A B := by
  obtain ⟨i,j,A,B,c,lim,h⟩ := (real_lower k hr).prepared D hk
  exact ⟨i,j,_,_,⟨on_cover_scale A c,
    ((real_budget_prepare A r).mpr ((table_real _).mp lim)).scale c⟩,h⟩

theorem physical_upper (hk : 1 ≤ k)
    {A : Ens (Lab (Fin k) D) i} {B : Ens (Lab (Fin k) D) j}
    (h : OnCover A) (lim : Budget A r s) (e : Marginals (threshold k r s) A B) :
    gram A = gram B := by
  obtain ⟨a,X,f⟩ := h
  have g := e.replace f
  obtain ⟨Y,rfl⟩ := full_capture (by unfold threshold;omega) g
  refine f.trans ((prepare_inj ..).mpr ?_)
  apply logical_upper ((budget_prepare X r s).mp ((budget_eq f r s).mp lim))
  exact (through_iff Ring.reach Ring.cheap).mp (tagged_iff.mp g)

theorem exact_order (D : Type*) [Fintype D] [DecidableEq D]
    (hk : 1 ≤ k) (hr : 1 ≤ r) (hs : r ≤ s) (t : ℕ) :
    Determines D k t (fun A => OnCover A ∧ Budget A r s) ↔ threshold k r s ≤ t := by
  constructor
  · intro h
    by_contra! l
    obtain ⟨_,_,A,B,lim,a,b,n,g⟩ := physical_lower D hk hr hs
    exact n (h A B a b lim ((partial_trace.mpr g).mono (by omega)))
  · rintro le _ _ A B _ _ ⟨h,lim⟩ e
    exact physical_upper hk h lim (e.mono le)

theorem exact_real_order (D : Type*) [Fintype D] [DecidableEq D]
    (hk : 1 ≤ k) (hr : 1 ≤ r) (t : ℕ) :
    Determines D k t (fun A => OnCover A ∧ RealBudget A r) ↔ realOrder k r ≤ t := by
  constructor
  · intro h
    by_contra! l
    obtain ⟨_,_,A,B,lim,a,b,n,g⟩ := physical_real_lower D hk hr
    exact n (h A B a b lim ((partial_trace.mpr g).mono (by omega)))
  · rintro le _ _ A B _ _ ⟨h,lim⟩ e
    exact physical_upper hk h lim.both (e.mono (by rw [threshold_real];exact le))

assert_kernel_only physical_lower
assert_kernel_only physical_real_lower
assert_kernel_only physical_upper
assert_kernel_only exact_order
assert_kernel_only exact_real_order
end
end TetraStereo.Clar.Quantum.Ranks
