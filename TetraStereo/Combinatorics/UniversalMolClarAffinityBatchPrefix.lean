module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchUnit

@[expose] public section

/-! # Prefix laws and their invariance under orthogonal coordinate changes -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

abbrev Rays := Site → Dir
abbrev Mask := Finset Site

def probe (u : Rays) (T : Mask) := D fun i => if i ∈ T then mark (u i) else 1

def Ordered (A T : Mask) := T ⊆ A ∨ A ⊆ T

structure Equal (A : Mask) (u : Rays) : Prop where
  unit : ∀ i, inner (u i) (u i) = 1
  zero : ∀ T, Ordered A T → probe u T = 0

def Same (u v : Rays) : Prop := ∀ i j, inner (u i) (u j) = inner (v i) (v j)

set_option maxHeartbeats 800000 in
theorem D_same {u v : Rays} (h : Same u v) : D (mark ∘ u) = D (mark ∘ v) := by
  unfold Same at h
  simp only [D,value,Function.comp_apply,mark,add_mul,mul_add,one_mul,mul_one,mul_assoc,
    half_add,half_pair,half_triple,half_four,half_five,half_six,sextic,quartic,h,
    half_single]

def restrict (u : Rays) (T : Mask) (i : Site) := if i ∈ T then u i else nil

theorem restrict_mark (u : Rays) (T : Mask) :
    probe u T = D (mark ∘ restrict u T) := by
  apply congrArg D
  funext i
  simp only [Function.comp_apply,restrict]
  split <;> simp only [mark_nil]

theorem probe_same {u v : Rays} (h : Same u v) (T : Mask) :
    probe u T = probe v T := by
  rw [restrict_mark,restrict_mark]
  apply D_same
  intro i j
  simp only [restrict]
  split_ifs
  · exact h _ _
  all_goals simp [inner,nil]

theorem Equal.same {A : Mask} {u v : Rays} (e : Equal A u) (h : Same u v) : Equal A v :=
  ⟨fun i => (h i i).symm.trans (e.unit i),fun T t => (probe_same h T).symm.trans (e.zero T t)⟩

assert_kernel_only D_same
assert_kernel_only Equal.same

end
end TetraStereo.Clar.Affinity.Batch
