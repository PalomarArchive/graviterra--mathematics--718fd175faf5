module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenResult
public import TetraStereo.Combinatorics.UniversalMolClarHiddenCoins

@[expose] public section

/-! # Potential Pauli readouts are totally ordered on the hard pair -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {m : Mode}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}
  {W D : Bits I → Product.Row (Sites I)}

def bias (n : ℕ) : ℝ := binaryBase true ^ n

theorem bias_pos (n : ℕ) : 0 < bias n := pow_pos (binary_pos true) n

theorem bias_lt (pos : 0 < n) : bias n < 1 :=
  pow_lt_one₀ (binary_pos true).le (binary_lt true) pos.ne'

/-- A hard pair on which every potential Pauli readout has the same contrast. -/
structure Optimal (E : I → I → Prop) (n : ℕ) (v w : Bits I → ℂ)
    : Prop extends Obstruction E n v w where
  positive : 0 < n
  contrast : ∀ {W}, Permit E .potential W →
    Contrast (intensity (bias n)) (seen W v) (seen W w)

theorem optimal_layout {J : Type*} [Fintype J] {l : Layout I J n}
    (h : l.Valid E) (pos : 0 < n) : Optimal E n (l.cat false) (l.cat true) :=
  ⟨obstruction_layout h pos,pos,fun p => l.mode_contrast h p⟩

theorem optimal (pos : 0 < n) (h : Sextets E n) : ∃ v w, Optimal E n v w := by
  obtain ⟨J,⟨fj⟩,l,e⟩ := arrange h
  let := fj
  exact ⟨_,_,optimal_layout e pos⟩

theorem optimal_clar (pos : 0 < n) (h : ClarNumber E n) : ∃ v w, Optimal E n v w :=
  optimal pos h.1

theorem Optimal.blackwell (e : Optimal E n v w)
    (p : Permit E .potential W) (q : Permit E .potential D) :
    Garble (seen W v) (seen W w) (seen D v) (seen D w) ↔
      variation (seen D v) (seen D w) ≤ variation (seen W v) (seen W w) :=
  garble_iff (seen_dist p.basis e.first.2.2.1) (seen_dist p.basis e.second.2.2.1)
    (seen_dist q.basis e.first.2.2.1) (seen_dist q.basis e.second.2.2.1)
    (e.contrast p) (e.contrast q) (lt_of_le_of_lt (e.total p)
      (intensity_lt (bias_pos n) (bias_lt e.positive)))

theorem Optimal.ordinary_tv (e : Optimal E n v w) :
    variation (seen (commonZ I) v) (seen (commonZ I) w) = bias n :=
  e.ordinary.tv.trans (mul_one _)

theorem Optimal.dominates (e : Optimal E n v w) (p : Permit E .potential W) :
    Garble (seen (commonZ I) v) (seen (commonZ I) w) (seen W v) (seen W w) := by
  apply (e.blackwell all_z_allowed p).mpr
  rw [e.ordinary_tv]
  exact e.total p

theorem Optimal.equivalence (e : Optimal E n v w) :
    Garble (seen (commonZ I) v) (seen (commonZ I) w) (coins (bias n)) (coins (-bias n)) ∧
    Garble (coins (bias n)) (coins (-bias n)) (seen (commonZ I) v) (seen (commonZ I) w) := by
  have a := bias_pos n
  have b := bias_lt e.positive
  have c := coins_contrast a.le
  have t := intensity_lt a b
  have u := coins_dist (t := bias n) (by linarith) b.le
  have z := coins_dist (t := -bias n) (by linarith) (by linarith)
  have p := seen_dist all_z_basis e.first.2.2.1
  have q := seen_dist all_z_basis e.second.2.2.1
  have m := e.contrast all_z_allowed
  refine ⟨(garble_iff p q u z m c (e.ordinary_tv.trans_lt t)).mpr ?_,
    (garble_iff u z p q c m ((coins_tv a.le).trans_lt t)).mpr ?_⟩ <;>
    rw [coins_tv a.le,e.ordinary_tv]

assert_kernel_only optimal
assert_kernel_only optimal_clar
assert_kernel_only Optimal.blackwell
assert_kernel_only Optimal.dominates
assert_kernel_only Optimal.equivalence

end
end TetraStereo.Clar.Hidden
