module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenTile
public import TetraStereo.Combinatorics.UniversalMolClarAffinityDominance

@[expose] public section

/-! # Parity of physical Pauli links in the stored gauge -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section

private def gauss (j : ℕ) (g : Four.G) : Prop :=
  if j % 2 = 0 then g.1 = 0 ∨ g.2 = 0 else g.1 = g.2 ∨ g.1 = -g.2

private instance decGauss (j : ℕ) (g : Four.G) : Decidable (gauss j g) := by
  unfold gauss
  infer_instance

private theorem census : ∀ c d u v,
    gauss (Affinity.index c d) (XYZ.bond c d u v) := by decide +kernel

private theorem bond_phase (c d : Tri) (u v : Bool) :
    Phase (Affinity.index c d) (Four.embed (XYZ.bond c d u v)) := by
  have e := census c d u v
  unfold gauss at e
  simpa only [Phase,Four.embed,Int.cast_eq_zero,←Int.cast_neg,Int.cast_inj] using e

private theorem real_scale (c d : Tri) : Phase 0 (XYZ.uniform c * XYZ.uniform d) := by
  simp [Phase,XYZ.uniform,Four.scaleAt]

variable {I J : Type*} {n : ℕ} (l : Layout I J n)

theorem link_phase (C : Sites I → Tri) (i j : I) (u v : Bool) :
    Phase (Affinity.index (C (.inr i)) (C (.inl j)))
      (link (gauge (fun x => XYZ.gate (C x)) (.inr i) u)
        (gauge (fun x => XYZ.gate (C x)) (.inl j) v)) := by
  let c := C (.inr i)
  let d := C (.inl j)
  have a := (real_scale c d).mul (bond_phase c d u v)
  rw [zero_add] at a
  convert a using 1
  simp [link,gauge,XYZ.gate,XYZ.raw,XYZ.bond,Four.sub,Four.mul,c,d]
  ring

theorem Layout.indexed (C : Sites I → Tri) (k : Fin n) :
    Indexed ((l.groups (gauge fun x => XYZ.gate (C x))).1 k) ((l.groups C).1 k) :=
  fun i j => link_phase C (l.R (.inl (k,i))) (l.L (.inl (k,j)))

assert_kernel_only Layout.indexed

end
end TetraStereo.Clar.Hidden
