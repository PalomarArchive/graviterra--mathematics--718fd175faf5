module

public import TetraStereo.Combinatorics.UniversalMolClarSwaps
public import TetraStereo.Combinatorics.UniversalMolClarProjectors

@[expose] public section

/-! # Pair agreement forces support, without a rank bound on the rival -/
namespace TetraStereo.Clar.Quantum
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

variable {H L U J : Type*} [Fintype H] [Fintype L] [Fintype U] [DecidableEq U]
  [Fintype J] [DecidableEq J] {r s t : ℕ}

omit [Fintype H] in
theorem inserted_entry (j : J) (M : Obs H) (x y : J → H) :
    insertAt j M x y = M (x j) (y j) * ∏ i ∈ univ.erase j, eye (x i) (y i) := by
  rw [insertAt,tens,← mul_prod_erase _ _ (mem_univ j),ite_eq_left rfl]
  congr 1
  exact prod_congr rfl fun i hi => by rw [ite_eq_right (mem_erase.mp hi).1]

omit [Fintype H] in
theorem insert_eye (j : J) : insertAt j (eye : Obs H) = eye := by simp [insertAt,tens_eye]

omit [Fintype H] in
theorem insert_add (j : J) (M N : Obs H) :
    insertAt j (M+N) = insertAt j M + insertAt j N := by
  funext x y
  simp [inserted_entry,add_mul]

omit [Fintype H] in
theorem insert_scale (j : J) (c : ℂ) (M : Obs H) :
    insertAt j (scaled c M) = scaled c (insertAt j M) := by
  funext x y
  simp [inserted_entry,scaled,mul_assoc]

omit [Fintype H] in
theorem Span.insert {P : Obs H → Prop} {M : Obs H} (j : J) (h : Span P M)
    {R : Obs (J → H) → Prop} (inc : ∀ O, P O → Span R (insertAt j O)) :
    Span R (insertAt j M) := by
  induction h with
  | atom a => exact inc _ a
  | zero => rw [show insertAt j (0 : Obs H) = 0 by funext x y;simp [inserted_entry]];exact .zero
  | add _ _ e g => rw [insert_add];exact .add e g
  | smul _ _ e => rw [insert_scale];exact .smul _ e

def LocalAgree (A : Ens (Blocks J U) r) (B : Ens (Blocks J U) s) :=
  ∀ j : J, ∀ O, Exchanges O → read A (insertAt j O) = read B (insertAt j O)

def atWord (j : J) (w : Word U) : Tests J U := fun i => if i = j then w else fun _ => one

omit [DecidableEq U] in
theorem measured_at (j : J) (w : Word U) : measure (atWord j w) = insertAt j (matrix w) := by
  rw [measure,insertAt]
  congr 1
  funext i
  by_cases h : i = j <;> simp [atWord,h]

omit [DecidableEq U] in
theorem total_at (j : J) (w : Word U) : total (atWord j w) = weight w := by
  rw [total,sum_eq_single_of_mem j (mem_univ _)]
  · simp [atWord]
  · intro i _ hi
    simp [atWord,hi]

variable {A : Ens (Blocks J U) r} {B : Ens (Blocks J U) s}
  {V : Code L (Spin U)} {c : ℂ}

theorem Through.mass (h : Through t A B) : read A eye = read B eye := by
  simpa only [zero_measure] using h (fun _ => fun _ => one) (by simp)

theorem Through.exchanges (h : Through t A B) (ht : 2 ≤ t) : LocalAgree A B := by
  intro j O ho
  rcases ho with rfl|⟨i,k,ne,rfl⟩
  · rw [insert_eye,h.mass]
  have same (a : Letter) :
      read A (insertAt j (matrix (both i k a))) = read B (insertAt j (matrix (both i k a))) := by
    rw [← measured_at]
    exact h _ (by rw [total_at];exact (weight_both ..).trans ht)
  rw [swap_pauli ne,insert_scale]
  simp only [insert_add,insert_eye,read,pair_scaled,pair_add]
  unfold read at same
  have mass := h.mass
  unfold read at mass
  rw [same,same,same,mass]

theorem exchange_span (h : LocalAgree A B) (j : J) {M : Obs (Spin U)}
    (hm : Span Exchanges M) : read A (insertAt j M) = read B (insertAt j M) := by
  apply Span.equal (Span.insert j hm (R := fun O => ∃ N, Exchanges N ∧ O = insertAt j N)
    (fun O e => Span.atom ⟨O,e,rfl⟩))
  rintro _ ⟨N,e,rfl⟩
  exact h j N e

theorem support_local (o : Ortho V c) (M : Obs (Spin U))
    (pos : ∀ v, 0 ≤ (form v v M).re) (ker : ∀ v, (form v v M).re = 0 ↔ InCode V v) :
    Supported (power J V) A ↔ ∀ j, (read A (insertAt j M)).re = 0 := by
  have iff (j : J) : (read A (insertAt j M)).re = 0 ↔
      ∀ k z, InCode V (slice (Quantum.ket A k) j z) := by
    simp only [read_sum,form_insert,Complex.re_sum]
    rw [sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg (fun _ _ => pos _))]
    simp only [sum_eq_zero_iff_of_nonneg (fun _ _ => pos _),mem_univ,forall_true_left,ker]
  simp only [Supported,tensor_slices o,iff]
  exact forall_comm

theorem no_leakage (o : Ortho V c) (p : HasWitness V)
    (ha : Supported (power J V) A) (h : LocalAgree A B) : Supported (power J V) B := by
  obtain ⟨M,hm,pos,ker⟩ := p
  apply (support_local o M pos ker).mpr
  intro j
  rw [← exchange_span h j hm]
  exact (support_local o M pos ker).mp ha j

theorem capture (o : Ortho V c) (p : HasWitness V)
    (D : Ens (J → L) r) (h : LocalAgree (encode (power J V) D) B) :
    ∃ E, B = encode (power J V) E :=
  (supported_iff B).mp (no_leakage o p ((supported_iff _).mpr ⟨D,rfl⟩) h)

assert_kernel_only Through.exchanges
assert_kernel_only no_leakage
assert_kernel_only capture
end
end TetraStereo.Clar.Quantum
