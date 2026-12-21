module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenBatchSegments

@[expose] public section

/-! # Every second-batch choice has identical residual dimer mass -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {I J Z : Type*} [Fintype I] [Fintype J] [Fintype Z] {n : ℕ} (l : Layout I J n)
  {r : Plan (Sites I) Z}

def rear (pad : Z) (A : Bool → Bool) (F : Bool → Z → Bra) (y : Bool → Z) :=
  ∑ z ∈ Batch.segment pad A y, ‖residue F z‖ * ‖residue F z‖

theorem rear_ge (pad : Z) (A : Bool → Bool) (F : Bool → Z → Bra) (y) :
    0 ≤ rear pad A F y :=
  sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem rear_total (pad : Z) (A : Bool → Bool) {F : Bool → Z → Bra} (f : ∀ i, Frame (F i)) :
    ∑ y, rear pad A F y = 1 := by
  let s : Plan Bool Z := ⟨pad,A,F,fun _ => F⟩
  exact (s.partition (fun z => ‖residue F z‖ * ‖residue F z‖)).symm.trans (residue_total f)

theorem rear_eq {s : Plan Bool Z} (h : s.Valid) (y : Bool → Z) :
    rear s.pad s.early (s.next y) y = rear s.pad s.early s.initial y := by
  have e (F : Bool → Z → Bra) (z : Bool → Z) :
      synthesis F (fun b _ => b) (fun _ => Quantum.Dimer.d) z = residue F z := by
    simp [synthesis,pulse,residue,link]
    ring
  simpa only [e,Complex.normSq_eq_norm_sq,sq] using!
    h.synthesis_mass y (fun b _ => b) (fun _ => Quantum.Dimer.d)

omit [Fintype I] [Fintype J] in
theorem Layout.tail_eq (h : r.Valid) (j : J) (y : Sites I → Z) :
    rear r.pad ((l.groups r.early).2 j) ((l.groups (r.next y)).2 j) ((l.groups y).2 j) =
    rear r.pad ((l.groups r.early).2 j) ((l.groups r.initial).2 j) ((l.groups y).2 j) := by
  let s : Plan Bool Z :=
    ⟨r.pad,(l.groups r.early).2 j,(l.groups r.initial).2 j,fun _ => (l.groups (r.next y)).2 j⟩
  have v : s.Valid := ⟨l.tail_frame h.base j,fun _ => l.tail_frame (h.frame y) j,
    fun _ i a => h.keep y (l.sites (.inr (j,i))) a⟩
  exact rear_eq v ((l.groups y).2 j)

assert_kernel_only Layout.tail_eq

end
end TetraStereo.Clar.Hidden
