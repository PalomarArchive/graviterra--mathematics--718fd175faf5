module

public import TetraStereo.Combinatorics.UniversalMolClarRanksLower

@[expose] public section

/-! # Exact logical measurement thresholds

The lower witnesses are positive, trace-one density matrices. The
rival may have arbitrarily many components and need not be real.
For a cost budget, X and Z cost two each and Y costs three.
-/
namespace TetraStereo.Clar.Quantum.Ranks
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {k t i j r s : ℕ}

def Logical (p : Word J → Prop) (P : ∀ {i}, Ens (Spin J) i → Prop) :=
  ∀ {i j : ℕ} (A : Ens (Spin J) i) (B : Ens (Spin J) j),
    read A eye = 1 → read B eye = 1 → P A →
    (∀ w, p w → table A w = table B w) → gram A = gram B

theorem Failure.witness {L : Table J → Prop} {p : Word J → Prop}
    (h : Failure L p) (z : p (fun _ => one)) :
    ∃ (i j : ℕ) (A : Ens (Spin J) i) (B : Ens (Spin J) j),
      L (table A) ∧ read A eye = read B eye ∧ gram A ≠ gram B ∧
      ∀ w, p w → table A w = table B w := by
  obtain ⟨T,U,i,j,a,b,lim,n,e⟩ := h
  obtain ⟨A,rfl⟩ := (rank_iff _).mp a
  obtain ⟨B,rfl⟩ := (rank_iff _).mp b
  refine ⟨i,j,A,B,lim,?_,mt tomography.mpr n,e⟩
  have m := congrArg Complex.ofReal (e _ z)
  rwa [moments,moments,matrix_one] at m

theorem Failure.refutes {L : Table J → Prop} {p q : Word J → Prop}
    {P : ∀ {i}, Ens (Spin J) i → Prop} (h : Failure L p) (z : p (fun _ => one))
    (keep : ∀ {i} (A : Ens (Spin J) i), L (table A) → ∀ c, P (scale c A))
    (sub : ∀ w, q w → p w) : ¬Logical q P := by
  obtain ⟨i,j,A,B,lim,m,n,e⟩ := h.witness z
  obtain ⟨c,_,a,b,ne⟩ := normalize_two _ _ m n
  intro good
  apply ne (good _ _ a b (keep A lim c) ?_)
  intro w hw
  apply Complex.ofReal_injective
  rw [moments,moments,read_scale,read_scale,← moments,← moments,e w (sub w hw)]

theorem keep_budget (A : Ens (Spin J) i) (h : Limits (table A) r s) (c : ℂ) :
    Budget (scale c A) r s := ((table_limits A).mp h).scale c

theorem keep_real (A : Ens (Spin J) i) (h : RealLimit (table A) r) (c : ℂ) :
    RealBudget (scale c A) r := ((table_real A).mp h).scale c

theorem quiet_identity (hk : 1 ≤ k) (d : ℕ) : Quiet k d (fun _ => one) := by
  left
  simp only [local_cost,price,sum_const_zero]
  omega

theorem exact_cost (hk : 1 ≤ k) (hr : 1 ≤ r) (hs : r ≤ s) (t : ℕ) :
    Logical (fun w : Word (Fin k) => cost w ≤ t) (fun A => Budget A r s) ↔
      threshold k r s ≤ t := by
  constructor
  · intro h
    by_contra! l
    exact (lower k hr hs).refutes (quiet_identity hk _) keep_budget
      (fun _ hw => .inl (lt_of_le_of_lt hw l)) h
  · intro le i j A B _ _ lim e
    exact logical_upper lim (fun _ hw => e _ (hw.trans le))

theorem exact_real_cost (hk : 1 ≤ k) (hr : 1 ≤ r) (t : ℕ) :
    Logical (fun w : Word (Fin k) => cost w ≤ t) (fun A => RealBudget A r) ↔
      realOrder k r ≤ t := by
  constructor
  · intro h
    by_contra! l
    exact (real_lower k hr).refutes (quiet_identity hk _) keep_real
      (fun _ hw => .inl (lt_of_le_of_lt hw l)) h
  · intro le i j A B _ _ lim e
    exact logical_real_upper lim (fun _ hw => e _ (hw.trans le))

theorem exact_y (hk : 1 ≤ k) (hr : 1 ≤ r) (hs : r ≤ s) (t : ℕ) :
    Logical (fun w : Word (Fin k) => (yset w).card ≤ t) (fun A => Budget A r s) ↔
      width k r s ≤ t := by
  constructor
  · intro h
    by_contra! l
    exact (lower k hr hs).refutes (quiet_identity hk _) keep_budget
      (fun _ hw => .inr (lt_of_le_of_lt hw l)) h
  · intro le i j A B _ _ lim e
    exact tomography.mp (y_upper ((table_limits A).mpr lim) (ensemble_rank B)
      (by rw [Fintype.card_fin];exact fun _ hw => e _ (hw.trans le)))

theorem exact_real_y (hk : 1 ≤ k) (hr : 1 ≤ r) (t : ℕ) :
    Logical (fun w : Word (Fin k) => (yset w).card ≤ t) (fun A => RealBudget A r) ↔
      realWidth k r ≤ t := by
  constructor
  · intro h
    by_contra! l
    exact (real_lower k hr).refutes (quiet_identity hk _) keep_real
      (fun _ hw => .inr (lt_of_le_of_lt hw l)) h
  · intro le i j A B _ _ lim e
    exact tomography.mp (y_upper ((table_limits A).mpr lim.both) (ensemble_rank B)
      (by rw [Fintype.card_fin,width_real];exact fun _ hw => e _ (hw.trans le)))

assert_kernel_only exact_cost
assert_kernel_only exact_real_cost
assert_kernel_only exact_y
assert_kernel_only exact_real_y
end
end TetraStereo.Clar.Quantum.Ranks
