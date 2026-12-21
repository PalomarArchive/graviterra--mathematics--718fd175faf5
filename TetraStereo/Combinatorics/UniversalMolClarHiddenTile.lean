module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenPalette
public import TetraStereo.Combinatorics.UniversalMolClarHiddenLaboratory
public import TetraStereo.Combinatorics.UniversalMolClarAffinityBinary
public import TetraStereo.Combinatorics.UniversalMolClarAffinityXYZ

@[expose] public section

/-! # Tensorizing stronger bounds for one Pauli measurement -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] {n : ℕ} (l : Layout I J n)
  {F : Sites I → Bool → Bra} {C : Sites I → Tri}

theorem seen_row (F : Sites I → Bool → Bra) (v : Bits I → ℂ) :
    seen (row F) v = table F v := by
  funext z
  simp [seen,Product.read_effect,table,observed_dot]
  rfl

theorem Layout.per_tile (f : ∀ i, Frame (gauge F i)) {lim : ℝ}
    (p : ∀ k, overlap ((l.groups (gauge F)).1 k) ≤ lim) :
    variation (seen (row F) (l.cat false)) (seen (row F) (l.cat true)) ≤ lim^n := by
  rw [seen_row,seen_row]
  refine (sum_le_sum fun z _ => l.bound z).trans ?_
  have u := l.overlap_product f
  rw [gauge_gauge] at u
  rw [u]
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod₀ (s := (univ : Finset (Fin n)))
      (fun k _ => overlap_ge ((l.groups (gauge F)).1 k)) (fun k _ => p k)

omit [Fintype I] [Fintype J] in
theorem Layout.head_palette (p : Palette F C) (k : Fin n) :
    Palette ((l.groups F).1 k) ((l.groups C).1 k) :=
  ⟨l.head_frame p.frame k,fun i => p.pin (l.sites (.inl (k,i)))⟩

theorem Layout.xyz (C : Sites I → Tri) :
    variation (seen (row fun i => XYZ.gate (C i)) (l.cat false))
      (seen (row fun i => XYZ.gate (C i)) (l.cat true)) ≤ xyzBase ^ n :=
  l.per_tile (palette_xyz C).frame fun k => Affinity.xyz (l.head_palette (palette_xyz C) k)

/-- Same basis on all right sites. The basis can be either X or Z. -/
def sameRight (a : Bits I) : Prop := ∀ i j, a (.inr i) = a (.inr j)

theorem Layout.binary (a : Bits I) (b : Bool) (fixed : b = true → sameRight a) :
    variation (seen (Physical.setting a) (l.cat false))
      (seen (Physical.setting a) (l.cat true)) ≤ binaryBase b ^ n := by
  let F : Sites I → Bool → Bra := fun i => Physical.bra (a i)
  change variation (seen (row F) _) (seen (row F) _) ≤ _
  apply l.per_tile (palette_physical a).frame
  intro k
  apply Affinity.binary (l.head_palette (palette_physical a) k) _ _ b
  · intro t i
    change colorOf (a (.inr (l.R (.inl (k,i))))) = colorOf (a (.inr (l.R (.inl (k,0)))))
    rw [fixed t]
  · intro i z d
    exact physical_real a (l.sites (.inl (k,i))) z d
  intro i
  rw [l.head_eq]
  unfold colorOf
  split <;> decide

assert_kernel_only Layout.xyz
assert_kernel_only Layout.binary

end
end TetraStereo.Clar.Hidden
