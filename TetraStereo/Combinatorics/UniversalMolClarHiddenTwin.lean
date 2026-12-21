module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenAllZ
public import TetraStereo.Combinatorics.UniversalMolClarHiddenRise
public import TetraStereo.Combinatorics.UniversalMolClarTwinCost

@[expose] public section

/-! # The exact fixed X/Z penalty counts the sextets with two X sites -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} {n : ℕ} {E : I → I → Prop} {l : Layout I J n}

def Layout.leftBit (l : Layout I J n) (c : Chart E) (k : Fin n) (i : Tri) :=
  Twin.mask c (.inl (l.L (.inl (k,i))))

def Layout.active (l : Layout I J n) (c : Chart E) (k : Fin n) : ℕ :=
  ∑ i, (l.leftBit c k i).toNat

def Layout.doubles (l : Layout I J n) (c : Chart E) :=
  (univ.filter fun k => l.active c k = 2).card

theorem Layout.bits (v : l.Valid E) (c : Chart E) (k : Fin n) :
    ∃ i, l.leftBit c k i ≠ l.leftBit c k (turn i) := by
  obtain ⟨i,q⟩ := Layout.rise v c k
  have y := Stripe.tag_eq c _ (Layout.opposite v k i false) (Layout.opposite v k i true)
  refine ⟨i,fun e => q (y.mp ?_)⟩
  simpa [leftBit,Twin.mask,step] using e

private theorem range3 (a b d : Bool) :
    (a ≠ b ∨ b ≠ d ∨ d ≠ a) →
      (a.toNat + b.toNat + d.toNat = 1 ∨ a.toNat + b.toNat + d.toNat = 2) := by
  revert a b d
  decide +kernel

theorem Layout.range (v : l.Valid E) (c : Chart E) (k : Fin n) :
    l.active c k = 1 ∨ l.active c k = 2 := by
  rw [active,Fin.sum_univ_three]
  apply range3
  obtain ⟨i,h⟩ := Layout.bits v c k
  fin_cases i
  · exact .inl h
  · exact .inr (.inl h)
  exact .inr (.inr h)

theorem Layout.reversed (l : Layout I J n) (c : Chart E) (k : Fin n) :
    l.active c k + l.active (Twin.shift c) k = 3 := by
  have m (b : Bool) : b.toNat + (!b).toNat = 1 := by cases b <;> rfl
  simp only [active,←sum_add_distrib,leftBit,Twin.shift_mask,m]
  simp [Tri]

theorem Layout.both_masks (v : l.Valid E) (c : Chart E) :
    l.doubles c + l.doubles (Twin.shift c) = n := by
  have id (d : Chart E) : l.doubles d = ∑ k, (if l.active d k = 2 then 1 else 0 : ℕ) := by
    simp [doubles]
  have m (k : Fin n) : ((if l.active c k = 2 then 1 else 0 : ℕ) +
      (if l.active (Twin.shift c) k = 2 then 1 else 0)) = 1 := by
    have d := Layout.range v c k
    have a := l.reversed c k
    split_ifs <;> omega
  rw [id,id,←sum_add_distrib]
  simp [m]

theorem Layout.row_count (l : Layout I J n) (c : Chart E) (k : Fin n) :
    hits ((l.groups (fun i => colorOf (Twin.mask c i))).1 k) false + l.active c k = 3 := by
  have m (b : Bool) : agree (colorOf false) (colorOf b) + b.toNat = 1 := by cases b <;> rfl
  change (∑ i, agree (colorOf false) (colorOf (l.leftBit c k i))) + l.active c k = 3
  rw [active,←sum_add_distrib]
  simp [m,Tri]

theorem Layout.twin_fraction (v : l.Valid E) (c : Chart E) :
    l.visible (Twin.mask c) = (2/3:ℝ)^(l.doubles c) := by
  have m (k : Fin n) : fraction (hits ((l.groups (fun i => colorOf (Twin.mask c i))).1 k) false) =
      if l.active c k = 2 then 2/3 else 1 := by
    have a := Layout.range v c k
    have d := l.row_count c k
    split
    · rw [show hits ((l.groups (fun i => colorOf (Twin.mask c i))).1 k) false = 1 by omega]
      exact fractions.2.1
    rw [show hits ((l.groups (fun i => colorOf (Twin.mask c i))).1 k) false = 2 by omega]
    exact fractions.2.2.1
  simp only [visible,m,←prod_filter,prod_const,doubles]

theorem Layout.twin_exposure [Fintype I] [Fintype J] (v : l.Valid E) (pos : 0 < n) (c : Chart E) :
    Exposure n ((2/3:ℝ)^(l.doubles c)) (Physical.setting (Twin.mask c)) (l.cat false) (l.cat true) := by
  rw [←Layout.twin_fraction v c]
  exact l.xz_exposure v pos _ (right_potential _ (fun _ _ => rfl))

assert_kernel_only Layout.both_masks
assert_kernel_only Layout.twin_exposure

end
end TetraStereo.Clar.Hidden
