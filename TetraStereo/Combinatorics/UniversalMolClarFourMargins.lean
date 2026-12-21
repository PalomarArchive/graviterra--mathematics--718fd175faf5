module

public import TetraStereo.Combinatorics.UniversalMolClarFourLocal
public import TetraStereo.Combinatorics.UniversalMolClarSignals

@[expose] public section

/-! # Margins of a ket-bra pair

A single base-four digit at an edge records both ordered incidences.
The combined margins equal three. A corner for the combined code is
also a corner for either projected family, allowing constant edges.
-/
namespace TetraStereo.Clar.Four
open Finset Equiv Matching Oblique
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} {E : I → I → Prop}
  {S : Finset (Drawing E × Drawing E)} {i j v u a b : I}
abbrev Pair (E : I → I → Prop) := Drawing E × Drawing E

def uses (P : Drawing E) (i j : I) := decide (j = P.val i)
def mult (P : Drawing E) (i j : I) : ℕ := if j = P.val i then 1 else 0
def tag (d : Pair E) (i j : I) := index (uses d.1 i j) (uses d.2 i j)
def combined (d : Pair E) (i j : I) := mult d.1 i j + 2 * mult d.2 i j

theorem combined_eq (d : Pair E) (i j : I) : combined d i j = (tag d i j).val := by
  simp only [combined,mult,tag,uses,index,decide_eq_true_eq]
  split_ifs <;> rfl

theorem project {d e : Pair E} (h : combined d i j = combined e i j) :
    mult d.1 i j = mult e.1 i j ∧ mult d.2 i j = mult e.2 i j := by
  unfold combined mult at h
  unfold mult
  split_ifs at * <;> first | exact ⟨rfl,rfl⟩ | omega

theorem mult_inj : Function.Injective (mult (E := E)) := by
  intro P Q eq
  apply Subtype.ext
  ext i
  have k := congrFun (congrFun eq i) (P.val i)
  by_contra ne
  simp [mult,ne] at k

variable [Fintype I]

theorem rows (P : Drawing E) (i : I) : ∑ j, mult P i j = 1 := by simp [mult]
theorem cols (P : Drawing E) (j : I) : ∑ i, mult P i j = 1 := by
  unfold mult
  rw [Equiv.sum_comp P.val (fun k => if j = k then 1 else 0)]
  simp

omit [Fintype I] in
theorem allowed {P : Drawing E} (h : ¬ E i j) : mult P i j = 0 := by
  have e : j ≠ P.val i := fun f => h (f.symm ▸ P.property i)
  exact ite_eq_right e

theorem mono : Margins E (mult (E := E)) where
  row _ _ _ := (rows _ _).trans (rows _ _).symm
  col _ _ _ := (cols _ _).trans (cols _ _).symm
  valid _ _ _ h := of_not_not fun ne => h (allowed ne)
  distinct := mult_inj

theorem both : Margins E (combined (E := E)) where
  row _ _ _ := by simp [combined,sum_add_distrib,←mul_sum,rows]
  col _ _ _ := by simp [combined,sum_add_distrib,←mul_sum,cols]
  valid d i j h := by
    by_contra ne
    simp [combined,allowed ne] at h
  distinct := by
    intro d e eq
    refine Prod.ext (mult_inj ?_) (mult_inj ?_)
    · exact funext fun i => funext fun j => (project (congrFun (congrFun eq i) j)).1
    exact funext fun i => funext fun j => (project (congrFun (congrFun eq i) j)).2

theorem projected (k : Corner (Varies combined S) v u a b) (p : Pair E → Drawing E)
    (h : ∀ (d e : Pair E) i j, combined d i j = combined e i j → mult (p d) i j = mult (p e) i j) :
    Corner (Varies mult (S.image p)) v u a b := by
  have sub (i j) (var : Varies mult (S.image p) i j) : Varies combined S i j := by
    obtain ⟨d,hd,e,he,ne⟩ := var
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
    obtain ⟨r,hr,rfl⟩ := mem_image.mp he
    exact ⟨q,hq,r,hr,fun g => ne (h _ _ _ _ g)⟩
  exact ⟨k.vu,k.ab,fun j t => k.row j (sub _ _ t),fun i t => k.col i (sub _ _ t)⟩

theorem mono_term (W : I → I → ℂ) (P : Drawing E) :
    term W (mult P) = pattern W P.val := by simp [term,mult,pattern]

assert_kernel_only mono
assert_kernel_only both
assert_kernel_only projected
end
end TetraStereo.Clar.Four
