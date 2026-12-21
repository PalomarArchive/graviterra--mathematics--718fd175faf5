module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenEfficiency

@[expose] public section

/-! # Explicit two- and three-axis masks attaining the two branch experiments -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] {n : ℕ} (l : Layout I J n)
  {F : Sites I → Bool → Bra} {C : Sites I → Tri} {r : Bool}

def Layout.twoPaint : Bits I :=
  l.groups.symm (fun _ => black,fun _ _ => false)

def Layout.threePaint : Sites I → Tri :=
  l.groups.symm (fun _ => band false,fun _ _ => 0)

def Layout.paired (r : Bool) : Bits I → Product.Row (Sites I) :=
  if r then Physical.setting l.twoPaint else shell l.threePaint

omit [Fintype I] [Fintype J] in
theorem Layout.paired_permit (E : I → I → Prop) (r : Bool) : Permit E (paletteMode r) (l.paired r) := by
  cases r
  · exact .xyz _
  exact .binary _

omit [Fintype I] [Fintype J] in
theorem Layout.two_hinges :
    l.hinges true (fun i => Physical.bra (l.twoPaint i)) := by
  intro k
  have e : (l.groups (fun i => colorOf (l.twoPaint i))).1 k = band true := by
    funext i
    rw [l.head_eq,←l.head_eq l.twoPaint,Layout.twoPaint,Equiv.apply_symm_apply]
    rfl
  have p := l.head_palette (palette_physical l.twoPaint) k
  have w := l.physical_bright l.twoPaint k
  rw [e] at p w
  exact ⟨p,w,fun _ i => physical_real _ (l.sites (.inl (k,i))),by simp⟩

omit [Fintype I] [Fintype J] in
theorem Layout.three_hinges :
    l.hinges false (fun i => XYZ.gate (l.threePaint i)) := by
  intro k
  have e : (l.groups l.threePaint).1 k = band false := by
    rw [Layout.threePaint,Equiv.apply_symm_apply]
  have p := l.head_palette (palette_xyz l.threePaint) k
  have w := l.bright l.threePaint k
  have t := l.indexed l.threePaint k
  rw [e] at p w t
  exact ⟨p,w,by simp,fun _ => t⟩

def capture (r : Bool) : ℝ := if r then 1 else 1/4

theorem Layout.paired_loss (r : Bool) :
    2 * (capture r * branchMass r n) ≤
      rootLoss (seen (l.paired r) (l.cat false)) (seen (l.paired r) (l.cat true)) := by
  cases r
  · have a := l.efficiency (F:=fun i => XYZ.gate (l.threePaint i))
      (fun i => (rows_unit (shell_basis l.threePaint) i).1) l.three_hinges
    change 2*(1/4 * branchMass false n) ≤ rootLoss
      (seen (row fun i => XYZ.gate (l.threePaint i)) (l.cat false))
      (seen (row fun i => XYZ.gate (l.threePaint i)) (l.cat true))
    linarith only [a]
  rw [capture,ite_eq_left rfl,one_mul]
  exact (l.exact_binary (fun i => (rows_unit (Physical.basis l.twoPaint) i).1) l.two_hinges).symm.le

assert_kernel_only Layout.paired_permit
assert_kernel_only Layout.paired_loss

end
end TetraStereo.Clar.Hidden
