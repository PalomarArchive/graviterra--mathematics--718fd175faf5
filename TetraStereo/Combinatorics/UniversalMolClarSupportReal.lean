module

public import TetraStereo.Combinatorics.UniversalMolClarSupportConfinement

@[expose] public section

/-! # A real pure target against unrestricted-rank competition

The full physical Z table determines a real matching ray among all
total-singlet ensembles when the double-drawing columns are independent.
The common X setting removes the singlet promise. Both conclusions
identify the entire physical Gram matrix, including off-diagonal entries.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum Matching Bonds Inertia MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section
variable {r : ℕ}

section
variable {H : Type*} {v : H → ℂ} {B : Ens H r}

theorem rays_gram {c : Fin r → ℂ} (a : ∀ j, ket B j = c j • v)
    (t : ∑ j, Complex.normSq (c j) = 1) : gram B = gram (vector v) := by
  funext x y
  have p (j : Fin r) (z : H) : B z j = c j * v z := congrFun (a j) z
  calc
    _ = ∑ j, (Complex.normSq (c j) : ℂ) * (conj (v x) * v y) := by
      apply sum_congr rfl
      intro j _
      rw [p,p,map_mul,Complex.normSq_eq_conj_mul_self]
      ring
    _ = _ := by
      rw [← sum_mul,← Complex.ofReal_sum,t]
      simp [gram,vector]

theorem zero_gram (e : SameZ (vector (0 : H → ℂ)) B) :
    gram B = gram (vector (0 : H → ℂ)) := by
  have z (x : H) : ∀ j, B x j = 0 := (row_zero _ _).mp (by rw [← e];simp [gram,vector])
  funext x y
  simp [gram,vector,z]

theorem phase_gram (v : H → ℂ) {u : ℂ} (h : Complex.normSq u = 1) :
    gram (vector (u • v)) = gram (vector v) :=
  rays_gram (c := fun _ => u) (fun _ => rfl) (by simp [h])

end

variable {I : Type*} [Fintype I] {E : I → I → Prop}
  {A : Ens (Bits I) r} {f : Bits I → ℂ}

/-- Convert the stored polynomial samples to physical squared amplitudes. -/
theorem stored_square {a : Coeff E} (e : signal E a = convert f) (z : Bits I) :
    square (eval (pt z) (wave a)) = (Complex.normSq (f (flipped z)) : ℂ) := by
  change square (outcomes (wave a) z) = _
  rw [wave_eval,e,← convert_norm f z,Complex.normSq_eq_conj_mul_self,square,mul_comm]

theorem stored_real {a : Coeff E} (e : signal E a = convert f)
    (h : ∀ x, conj (f x) = f x) : bar (wave a) = wave a := by
  have t := Columns.thin (wave_in a)
  apply corners_ext (fun i => by rw [degBar];exact t i) t
  intro z
  rw [evalBar (realGrid (point_grid z))]
  change conj (outcomes (wave a) z) = outcomes (wave a) z
  rw [wave_eval,e,convert_apply,map_mul,sign_real,h]

theorem stored_ne {a : Coeff E} (e : signal E a = convert f) (n : f ≠ 0) : wave a ≠ 0 := by
  intro z
  apply n
  apply convert_inj
  rw [map_zero,← e,← wave_eval,z]
  funext x
  simp [outcomes]

theorem stored_table {a : Coeff E} {b : Fin r → Coeff E} (p : signal E a = convert f)
    (q : ∀ j, signal E (b j) = convert (ket A j)) (e : SameZ (vector f) A) :
    ∀ z, ∑ j, square (eval (pt z) (wave (b j))) = square (eval (pt z) (wave a)) := by
  intro z
  simp only [stored_square p,stored_square (q _),Quantum.ket,← Complex.ofReal_sum]
  rw [← row_mass,← e,row_mass]
  simp [vector]

theorem stored_rays (rank : Columns.Independent E)
    {a : Coeff E} {b : Fin r → Coeff E} (p : signal E a = convert f)
    (q : ∀ j, signal E (b j) = convert (ket A j))
    (h : ∀ x, conj (f x) = f x) (n : f ≠ 0) (e : SameZ (vector f) A) :
    ∃ c : Fin r → ℂ, (∀ j, ket A j = c j • f) ∧ ∑ j, Complex.normSq (c j) = 1 := by
  obtain ⟨c,t,w⟩ := Columns.real_mixture rank (wave_in a) (stored_real p h) (stored_ne p n)
    (fun j => wave_in (b j)) (stored_table p q e)
  refine ⟨c,fun j => convert_inj ?_,w⟩
  rw [map_smul,← p,← q,← wave_eval,← wave_eval,t]
  funext x
  simp [outcomes]

variable [DecidableEq I]

theorem real_gram (rank : Columns.Independent E)
    (t : Drawn E (vector f)) (w : Drawn E A)
    (h : ∀ x, conj (f x) = f x) (e : SameZ (vector f) A) :
    gram A = gram (vector f) := by
  by_cases n : f = 0
  · subst f
    exact zero_gram e
  obtain ⟨a,p⟩ := stored_iff.mp (inSpan_vector.mp (drawn_iff.mp t))
  obtain ⟨b,q⟩ := w.stored
  obtain ⟨_,u,v⟩ := stored_rays rank p q h n e
  exact rays_gram u v

theorem real_singlet (c : Chart E) (rank : Columns.Independent E)
    (t : Drawn E (vector f)) (h : ∀ x, conj (f x) = f x)
    (s : TotalSinglet A) (e : SameZ (vector f) A) :
    gram A = gram (vector f) :=
  real_gram rank t (t.confine c s e) h e

theorem real_unrestricted (c : Chart E) (rank : Columns.Independent E)
    (t : Drawn E (vector f)) (h : ∀ x, conj (f x) = f x)
    (e : SameZ (vector f) A) (x : SameX (vector f) A) :
    gram A = gram (vector f) :=
  real_gram rank t (t.confine_x c e x) h e

assert_kernel_only stored_rays
assert_kernel_only real_gram
assert_kernel_only real_singlet
assert_kernel_only real_unrestricted
end
end TetraStereo.Clar.Support
