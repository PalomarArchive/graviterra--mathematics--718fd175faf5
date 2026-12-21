module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenLabels
public import TetraStereo.Combinatorics.UniversalMolClarAffinityBlock
public import TetraStereo.Combinatorics.UniversalMolClarTorusBasis

@[expose] public section

/-! # Two orthogonal candidates in physical singlet coordinates -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} {n : ℕ} {E : I → I → Prop} [Fintype I]

/-- Remove the three singlet normalizers already present in each marked
hexagon of a global matching. -/
def multiplier (b : Bool) (s : Fin n → Bool) :=
  ∏ k, coefficient b (s k) / Dimer.d ^ 3

def Layout.branch (l : Layout I J n) (b : Bool) : Bits I → ℂ :=
  ∑ s, multiplier b s • Bonds.bond (l.drawing s)

def Layout.cat (l : Layout I J n) (b : Bool) : Bits I → ℂ :=
  Dimer.d • (if b then l.branch false - l.branch true else l.branch false + l.branch true)

theorem Layout.branch_mem [DecidableEq I] {l : Layout I J n} (e : l.Valid E) (b : Bool) :
    l.branch b ∈ Support.span (Support.graph E) univ := by
  exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Torus.bond_mem (e s))

theorem Layout.cat_mem [DecidableEq I] {l : Layout I J n} (e : l.Valid E) (b : Bool) :
    l.cat b ∈ Support.span (Support.graph E) univ := by
  apply Submodule.smul_mem
  cases b
  · exact Submodule.add_mem _ (branch_mem e false) (branch_mem e true)
  exact Submodule.sub_mem _ (branch_mem e false) (branch_mem e true)

theorem Layout.drawn [DecidableEq I] {l : Layout I J n} (e : l.Valid E) (b : Bool) :
    Support.Drawn E (vector (l.cat b)) :=
  Support.drawn_iff.mpr fun _ => cat_mem e b

theorem Layout.branch_real (l : Layout I J n) (b : Bool) (x : Bits I) :
    conj (l.branch b x) = l.branch b x := by
  have re (p : Equiv.Perm I) : conj (Bonds.bond p x) = Bonds.bond p x := by
    simp only [Bonds.encoded,map_mul,map_pow,Dimer.d_real,Bonds.sign_real]
    split <;> simp
  simp [branch,Finset.sum_apply,multiplier,map_sum,map_prod,re]

theorem Layout.cat_real (l : Layout I J n) (b : Bool) (x : Bits I) :
    conj (l.cat b x) = l.cat b x := by
  cases b <;> simp [cat,branch_real]

assert_kernel_only Layout.cat_mem
assert_kernel_only Layout.drawn
assert_kernel_only Layout.cat_real

end
end TetraStereo.Clar.Hidden
