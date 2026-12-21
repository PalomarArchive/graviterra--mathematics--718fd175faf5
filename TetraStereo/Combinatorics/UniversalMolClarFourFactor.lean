module

public import TetraStereo.Combinatorics.UniversalMolClarFourMargins

@[expose] public section

/-! # Relative changes of ordered products at a corner -/
namespace TetraStereo.Clar.Four
open Finset Matching Oblique
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} {E : I → I → Prop} {S : Finset (Pair E)}
  {W W' : I → I → ℂ} {v u a b : I}

theorem tag_eq (t : ℂ) (d : Pair E) (v b : I) :
    feature t (tag d v b) = t ^ mult d.1 v b * conj (t ^ mult d.2 v b) := by
  simp only [feature,tag,fst,snd,uses,decide_eq_true_eq,mult]
  split_ifs <;> simp

variable [Fintype I]
def ordered (W : I → I → ℂ) (d : Pair E) :=
  term W (mult d.1) * conj (term W (mult d.2))

theorem ordered_ne (h : ∀ i j, W i j ≠ 0) (d : Pair E) : ordered W d ≠ 0 :=
  mul_ne_zero (term_ne h _) (by simp [term_ne h])

theorem rescale (k : Corner (Varies combined S) v u a b) (ne : S.Nonempty)
    (h : ∀ i j, W i j ≠ 0) (g : ∀ i j, W' i j ≠ 0)
    (off : ∀ i j, i ≠ v → j ≠ b → W' i j = W i j) :
    ∃ t : ℂ, t ≠ 0 ∧ ∀ d ∈ S, ordered W' d =
      t * (feature (value W' v u a b) (tag d v b) /
        feature (value W v u a b) (tag d v b)) * ordered W d := by
  have left := projected k Prod.fst (fun _ _ _ _ e => (project e).1)
  have right := projected k Prod.snd (fun _ _ _ _ e => (project e).2)
  obtain ⟨x,hx,mx⟩ := Oblique.scale mono left (ne.image _) h g off
  obtain ⟨y,hy,my⟩ := Oblique.scale mono right (ne.image _) h g off
  refine ⟨x * conj y,mul_ne_zero hx (by simp [hy]),fun d hd => ?_⟩
  rw [ordered,ordered,mx _ (mem_image_of_mem Prod.fst hd),my _ (mem_image_of_mem Prod.snd hd),
    ←feature_div,tag_eq]
  simp only [map_mul]
  ring

assert_kernel_only rescale
end
end TetraStereo.Clar.Four
