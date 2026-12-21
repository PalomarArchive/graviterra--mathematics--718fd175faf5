module

public import TetraStereo.Combinatorics.UniversalMolClarCosts
public import TetraStereo.Combinatorics.UniversalMolClarPropagation
public import TetraStereo.Combinatorics.UniversalMolClarFrozen
public import TetraStereo.Combinatorics.UniversalMolClarRealOrder

@[expose] public section

/-! # Sharp physical Pauli order on a fixed cover

The target occupies k disjoint six-spin blocks and any number of
fixed singlets. The rival is any ensemble on all their spins.
The two normalization equalities in each obstruction are in the
physical space. The sharp order also holds for rank budgets above
the logical dimension, where the expression saturates.
-/
namespace TetraStereo.Clar.Quantum
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

abbrev Lab (J D : Type*) := Blocks J Ring.Site × Frozen D

variable {D J H G : Type*} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]
  {r s t k : ℕ}

def prepare (D : Type*) [Fintype D] (A : Ens (Spin J) r) : Ens (Lab J D) r :=
  attach D (encode (power J Ring.V) A)

def Physical (t : ℕ) (A : Ens (Lab J D) r) (B : Ens (Lab J D) s) :=
  ∀ (w : Tests J Ring.Site) (u : Tests D Bool), total w + total u ≤ t →
    read A (tensor (measure w) (measure u)) = read B (tensor (measure w) (measure u))

theorem tensor_add (M : Obs H) (N P : Obs G) :
    tensor M (N+P) = tensor M N + tensor M P := by funext x y;simp [tensor,mul_add]
theorem tensor_scale (M : Obs H) (N : Obs G) (c : ℂ) :
    tensor M (scaled c N) = scaled c (tensor M N) := by funext x y;exact mul_left_comm _ _ _

variable {A : Ens (Lab J D) r} {B : Ens (Lab J D) s}

theorem Physical.mass (h : Physical t A B) : read A eye = read B eye := by
  simpa only [zero_measure,tensor_eye] using
    h (fun _ => fun _ => one) (fun _ => fun _ => one) (by simp)

theorem Physical.frozen (h : Physical t A B) (ht : 2 ≤ t) : TailAgree A B := by
  intro j O ho
  rcases ho with rfl|⟨i,k,ne,rfl⟩
  · rw [insert_eye,tensor_eye,h.mass]
  have same (a : Letter) : read A (tensor eye (insertAt j (matrix (both i k a)))) =
      read B (tensor eye (insertAt j (matrix (both i k a)))) := by
    have e := h (fun _ => fun _ => one) (atWord j (both i k a))
      (by rw [zero_total,zero_add,total_at];exact (weight_both ..).trans ht)
    rwa [zero_measure,measured_at] at e
  rw [swap_pauli ne,insert_scale,tensor_scale]
  simp only [insert_add,insert_eye,tensor_add,tensor_eye,read,pair_scaled,pair_add]
  unfold read at same
  have mass := h.mass
  unfold read at mass
  rw [same,same,same,mass]

theorem tagged_iff {X : Ens (Blocks J Ring.Site) r} {Y : Ens (Blocks J Ring.Site) s} :
    Physical t (attach D X) (attach D Y) ↔ Through t X Y := by
  constructor
  · intro h w hw
    have e := h w (fun _ => fun _ => one) (by simpa)
    rwa [zero_measure,read_core,read_core] at e
  · intro h w u le
    rw [read_attach,read_attach,h w (by omega)]

theorem full_capture {X : Ens (Spin J) r} (ht : 2 ≤ t)
    (h : Physical t (prepare D X) B) : ∃ Y, B = prepare D Y := by
  obtain ⟨C,rfl⟩ := force_tail (h.frozen ht)
  have pairEq := (tagged_iff.mp h).exchanges ht
  obtain ⟨Y,rfl⟩ := capture Ring.ortho Ring.witness X pairEq
  exact ⟨Y,rfl⟩

theorem prepare_inj (X : Ens (Spin J) r) (Y : Ens (Spin J) s) :
    gram (prepare D X) = gram (prepare D Y) ↔ gram X = gram Y :=
  (attach_inj ..).trans (faithful (ortho_power Ring.ortho) X Y)

theorem upper (hk : 1 ≤ k) (hr : 1 ≤ r)
    {i : ℕ} (hi : i ≤ r) (X : Ens (Spin (Fin k)) i) (B : Ens (Lab (Fin k) D) s)
    (h : Physical (order k r) (prepare D X) B) : gram (prepare D X) = gram B := by
  obtain ⟨Y,rfl⟩ := full_capture (by unfold order;omega) h
  exact (prepare_inj ..).mpr (support_upper hk hr hi Ring.reach Ring.cheap X Y (tagged_iff.mp h))

theorem upper_real (hk : 1 ≤ k) (x : Spin (Fin k) → ℂ) (hx : RealVec x)
    (B : Ens (Lab (Fin k) D) s) (h : Physical (2*k) (prepare D (vector x)) B) :
    gram (prepare D (vector x)) = gram B := by
  obtain ⟨Y,rfl⟩ := full_capture (by omega) h
  apply (prepare_inj ..).mpr
  exact real_upper hx Ring.reach Ring.cheap Y (by rw [Fintype.card_fin];exact tagged_iff.mp h)

def Hidden (t : ℕ) (A : Ens (Lab J D) r) (B : Ens (Lab J D) s) :=
  read A eye = 1 ∧ read B eye = 1 ∧ gram A ≠ gram B ∧ Physical (t-1) A B

theorem lower (D : Type*) [Fintype D] [DecidableEq D] (hk : 1 ≤ k) (hr : 1 ≤ r) :
    ∃ i ≤ r, ∃ X Y : Ens (Spin (Fin k)) i,
      Hidden (order k r) (prepare D X) (prepare D Y) := by
  obtain ⟨i,hi,X,Y,u,v,ne,eq⟩ := support_lower hk hr Ring.ortho Ring.reach Ring.cheap
  refine ⟨i,hi,X,Y,?_⟩
  unfold Hidden prepare
  rw [mass_attach,mass_attach,Ne,attach_inj,tagged_iff]
  exact ⟨u,v,ne,eq⟩

theorem lower_real (D : Type*) [Fintype D] [DecidableEq D] (hk : 1 ≤ k) :
    ∃ x y : Spin (Fin k) → ℂ, RealVec x ∧ RealVec y ∧
      Hidden (2*k) (prepare D (vector x)) (prepare D (vector y)) := by
  obtain ⟨x,y,hx,hy,u,v,ne,eq⟩ := real_lower (J := Fin k) (by simpa using hk)
    Ring.ortho Ring.reach Ring.cheap
  rw [Fintype.card_fin] at eq
  refine ⟨x,y,hx,hy,?_⟩
  unfold Hidden prepare
  rw [mass_attach,mass_attach,Ne,attach_inj,tagged_iff]
  exact ⟨u,v,ne,eq⟩

assert_kernel_only full_capture
assert_kernel_only prepare_inj
assert_kernel_only upper
assert_kernel_only upper_real
assert_kernel_only lower
assert_kernel_only lower_real
end
end TetraStereo.Clar.Quantum
