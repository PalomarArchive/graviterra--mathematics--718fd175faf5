module

public import TetraStereo.Combinatorics.UniversalMolClarPartialTrace

@[expose] public section

/-! # The least order of sufficient reduced density matrices

Rank is measured in the ambient space by the minimum number of
columns in any Gram factorization. The support condition and the
rank bound may initially have unrelated witnesses. The competitor
has neither restriction. All density operators have trace one.
-/
namespace TetraStereo.Clar.Quantum
open Inertia
open scoped Classical
noncomputable section
variable {H D : Type*} [Fintype D] [DecidableEq D] {k r s i t n : ℕ}

def RankAtMost (A : Ens H s) (r : ℕ) :=
  ∃ i ≤ r, ∃ X : Ens H i, gram A = gram X

def OnCover (A : Ens (Lab (Fin k) D) s) :=
  ∃ i, ∃ X : Ens (Spin (Fin k)) i, gram A = gram (prepare D X)

def RealPure (A : Ens (Lab (Fin k) D) s) :=
  ∃ x : Spin (Fin k) → ℂ, RealVec x ∧ gram A = gram (prepare D (vector x))

def Determines (D : Type*) [Fintype D] [DecidableEq D] (k t : ℕ)
    (P : ∀ {s}, Ens (Lab (Fin k) D) s → Prop) :=
  ∀ {i j : ℕ} (A : Ens (Lab (Fin k) D) i) (B : Ens (Lab (Fin k) D) j),
    read A eye = 1 → read B eye = 1 → P A → Marginals t A B → gram A = gram B

theorem combine {A : Ens (Lab (Fin k) D) s} (hs : OnCover A) (hr : RankAtMost A r) :
    ∃ i ≤ r, ∃ X : Ens (Spin (Fin k)) i, gram A = gram (prepare D X) := by
  obtain ⟨_,X,h⟩ := hs
  obtain ⟨j,hj,B,e⟩ := hr
  have eq : Physical 2 (prepare D X) B := fun _ _ _ => by rw [read,read,← h,e]
  obtain ⟨Y,rfl⟩ := full_capture (le_refl 2) eq
  exact ⟨j,hj,Y,e⟩

theorem Marginals.mono {A : Ens (Lab (Fin k) D) s} {B : Ens (Lab (Fin k) D) i}
    (h : Marginals t A B) (le : n ≤ t) : Marginals n A B :=
  fun S T l => h S T (l.trans le)

theorem Marginals.replace {A : Ens (Lab (Fin k) D) s} {B : Ens (Lab (Fin k) D) i}
    {C : Ens (Lab (Fin k) D) n} (h : Marginals t A B) (e : gram A = gram C) : Physical t C B := by
  intro w u le
  rw [read,← e]
  exact partial_trace.mp h w u le

theorem exact_order (D : Type*) [Fintype D] [DecidableEq D]
    (hk : 1 ≤ k) (hr : 1 ≤ r) (t : ℕ) :
    Determines D k t (fun A => OnCover A ∧ RankAtMost A r) ↔ order k r ≤ t := by
  constructor
  · intro h
    by_contra! l
    obtain ⟨j,hj,X,Y,a,b,ne,same⟩ := lower D hk hr
    exact ne (h _ _ a b ⟨⟨j,X,rfl⟩,⟨j,hj,_,rfl⟩⟩ ((partial_trace.mpr same).mono (by omega)))
  · rintro le i j A B _ _ ⟨hs,hp⟩ h
    obtain ⟨m,hm,X,e⟩ := combine hs hp
    exact e.trans (upper hk hr hm X B ((h.mono le).replace e))

theorem exact_real_order (D : Type*) [Fintype D] [DecidableEq D] (hk : 1 ≤ k) (t : ℕ) :
    Determines D k t RealPure ↔ 2*k ≤ t := by
  constructor
  · intro h
    by_contra! l
    obtain ⟨x,y,hx,_,a,b,ne,same⟩ := lower_real D hk
    exact ne (h _ _ a b ⟨x,hx,rfl⟩ ((partial_trace.mpr same).mono (by omega)))
  · rintro le i j A B _ _ ⟨x,hx,e⟩ h
    exact e.trans (upper_real hk x hx B ((h.mono le).replace e))

theorem four_rings : order 4 1 = 9 ∧ order 4 2 = 10 ∧ order 4 3 = 10 ∧
    order 4 4 = 11 ∧ order 4 7 = 11 ∧ order 4 8 = 12 ∧ order 4 16 = 12 := by decide +kernel

assert_kernel_only combine
assert_kernel_only exact_order
assert_kernel_only exact_real_order
assert_kernel_only four_rings
end
end TetraStereo.Clar.Quantum
