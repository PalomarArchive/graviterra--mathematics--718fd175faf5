module

public import TetraStereo.Combinatorics.UniversalMolClarSupportReal

@[expose] public section

/-! # Two nonnegative aggregate tests suffice for span membership

The tests add the total probabilities of events forbidden by a perfect
matching in the Z setting and by spin balance in the X setting. A global
phase on a real pure target is immaterial. No normalization assumption
is required for a subnormalized physical ensemble.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum Matching Inertia
open scoped Classical ComplexConjugate
noncomputable section
variable {r : ℕ}

section
variable {H : Type*} [Fintype H] {P : H → Prop} {A : Ens H r}

/-- Total weight outside P, for an ensemble of subnormalized kets. -/
def leak (P : H → Prop) (A : Ens H r) : ℝ :=
  ∑ x, if P x then 0 else ∑ j, Complex.normSq (A x j)

theorem leak_nonneg (P : H → Prop) (A : Ens H r) : 0 ≤ leak P A := by
  apply sum_nonneg
  intro x _
  split
  · exact le_rfl
  · exact sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem leak_zero : leak P A = 0 ↔ Only P A := by
  unfold leak
  have h (x : H) (_ : x ∈ univ) :
      0 ≤ if P x then 0 else ∑ j, Complex.normSq (A x j) := by
    split
    · exact le_rfl
    · exact sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rw [sum_eq_zero_iff_of_nonneg h]
  simp only [Only,row_mass,Ne,Complex.ofReal_eq_zero,mem_univ,forall_true_left]
  exact forall_congr' fun x => by by_cases e : P x <;> simp [e]

end

variable {V : Type*} [Fintype V] [DecidableEq V] {E : V → V → Prop} {A : Ens (Spin V) r}

def imbalance (A : Ens (Spin V) r) := leak (fun x => magnet x = 0) (xSetting A)

theorem sum_test (d : TwoDegenerate E) :
    InSpan E A ↔ leak (Admissible E univ) A + imbalance A = 0 := by
  rw [common_iff d,imbalance,add_eq_zero_iff_of_nonneg (leak_nonneg _ _) (leak_nonneg _ _),
    leak_zero,leak_zero]

theorem singlet_test (d : TwoDegenerate E) (h : TotalSinglet A) :
    InSpan E A ↔ leak (Admissible E univ) A = 0 := by
  rw [singles_iff d,leak_zero,and_iff_right h]

section
variable {I : Type*} [Fintype I] [DecidableEq I] {G : I → I → Prop}
  {B : Ens (Bits I) r} {f : Bits I → ℂ}

def RealRay (f : Bits I → ℂ) := ∃ u : ℂ, Complex.normSq u = 1 ∧
  ∀ x, conj (u * f x) = u * f x

theorem chart_test (c : Chart G) :
    Drawn G B ↔ leak (Admissible (graph G) univ) B + imbalance B = 0 := by
  rw [drawn_iff,sum_test (chart_two c)]

theorem ray_gram (rank : Columns.Independent G)
    (t : Drawn G (vector f)) (w : Drawn G B) (h : RealRay f)
    (e : SameZ (vector f) B) : gram B = gram (vector f) := by
  obtain ⟨u,hu,re⟩ := h
  have p : Drawn G (vector (u • f)) := by
    rw [drawn_iff,inSpan_vector] at t ⊢
    exact Submodule.smul_mem _ _ t
  have z : SameZ (vector (u • f)) B := fun x => by rw [phase_gram f hu,e]
  exact (real_gram rank p w re z).trans (phase_gram f hu)

/-- A real ray and independent columns permit arbitrary rank in
the competing ensemble. Only *one number* from the common X table
is needed, namely the probability of nonzero magnetization. -/
theorem ray_recovery (c : Chart G) (rank : Columns.Independent G)
    (t : Drawn G (vector f)) (h : RealRay f) (e : SameZ (vector f) B)
    (x : imbalance B = 0) : gram B = gram (vector f) := by
  have z := ((drawn_iff.mp t).words.transport e)
  exact ray_gram rank t
    (drawn_iff.mpr ((common_iff (chart_two c)).mpr ⟨z,leak_zero.mp x⟩)) h e

theorem ray_singlet (c : Chart G) (rank : Columns.Independent G)
    (t : Drawn G (vector f)) (h : RealRay f)
    (s : TotalSinglet B) (e : SameZ (vector f) B) : gram B = gram (vector f) :=
  ray_gram rank t (t.confine c s e) h e

end

assert_kernel_only sum_test
assert_kernel_only singlet_test
assert_kernel_only chart_test
assert_kernel_only ray_recovery
assert_kernel_only ray_singlet
end
end TetraStereo.Clar.Support
