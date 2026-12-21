module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenBlackwell

@[expose] public section

/-! # Exact equivalence of stopped adaptive reads and paired tosses -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {m : Mode}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}
  {W D : Bits I → Product.Row (Sites I)}

theorem Policy.plan (p : Permit E m W)
    (t : Policy (seen W v) (seen W w) k x y) : Plan E m v w k x y := by
  induction t with
  | stop k r lo hi => exact .stop k r lo hi
  | random D d _ ih => exact .random D d ih
  | read _ ih => exact .basis W p ih

theorem Plan.policy (e : ∀ {W}, Permit E m W →
    Garble (seen D v) (seen D w) (seen W v) (seen W w))
    (t : Plan E m v w k x y) : Policy (seen D v) (seen D w) k x y := by
  induction t with
  | stop k r lo hi => exact .stop k r lo hi
  | random A a _ ih => exact .random A a ih
  | basis W p _ ih => exact .simulate (e p) ih

/-- All attainable pairs of error probabilities and both expected sample counts
are preserved, for every cap k, when reads are restricted to ordinary Z. -/
theorem Optimal.all_z (e : Optimal E n v w) :
    Plan E .potential v w k x y ↔ Policy (seen (commonZ I) v) (seen (commonZ I) w) k x y :=
  ⟨Plan.policy (fun p => e.dominates p),Policy.plan all_z_allowed⟩

/-- An alternative classical representation of the full experiment, including
sequential tests. Both tosses must be paid for as a single unit. -/
theorem Optimal.tosses (e : Optimal E n v w) :
    Plan E .potential v w k x y ↔ Policy (coins (bias n)) (coins (-bias n)) k x y := by
  rw [e.all_z]
  exact ⟨Policy.transfer e.equivalence.2,Policy.transfer e.equivalence.1⟩

theorem solid_optimal (h : ℕ) (pos : 0 < h) :
    Hex.Solid (Torus.chart h) (Torus.cells h) ∧
    Fintype.card (Sites (Torus.Idx h)) = 50*h ∧
    ClarNumber (Torus.edge h) (7*h) ∧
    ∃ v w, Optimal (Torus.edge h) (7*h) v w :=
  ⟨Torus.solid h,Torus.sites h,Torus.clar h,
    optimal_clar (Nat.mul_pos (by decide) pos) (Torus.clar h)⟩

assert_kernel_only Optimal.all_z
assert_kernel_only Optimal.tosses
assert_kernel_only solid_optimal

end
end TetraStereo.Clar.Hidden
