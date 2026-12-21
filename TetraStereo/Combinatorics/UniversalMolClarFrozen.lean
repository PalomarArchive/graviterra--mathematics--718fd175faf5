module

public import TetraStereo.Combinatorics.UniversalMolClarDimer

@[expose] public section

/-! # Adding an arbitrary number of fixed dimers

The auxiliary spins may be entangled with the rings in a competing
ensemble. Agreement on their individual pair tests suffices to
factor them all off as the same normalized ket.
-/
namespace TetraStereo.Clar.Quantum
open Finset Inertia
open scoped Classical ComplexConjugate
noncomputable section

variable {H G D : Type*} [Fintype H] [Fintype G] [Fintype D] [DecidableEq D]
  {r s : ℕ}

def tensor (M : Obs H) (N : Obs G) : Obs (H × G) :=
  fun x y => M x.1 y.1 * N x.2 y.2

omit [Fintype H] [Fintype G] in
theorem tensor_eye : tensor (eye : Obs H) (eye : Obs G) = eye := by
  funext ⟨x,y⟩ ⟨z,w⟩
  by_cases a : x = z <;> by_cases b : y = w <;> simp [tensor,eye,a,b]

def sectionAt (A : Ens (H × G) r) (x : H) : Ens G r := fun y i => A (x,y) i

theorem read_right (A : Ens (H × G) r) (M : Obs G) :
    read A (tensor eye M) = ∑ x, read (sectionAt A x) M := by
  simp [read,pair,Fintype.sum_prod_type,tensor,eye,gram,sectionAt]

abbrev Frozen (D : Type*) := Blocks D Bool
def tailKet (D : Type*) [Fintype D] := power D Dimer.V (fun _ => ())
def attach (D : Type*) [Fintype D] (A : Ens H r) : Ens (H × Frozen D) r :=
  fun x j => A x.1 j * tailKet D x.2

theorem tail_norm : form (tailKet D) (tailKet D) eye = 1 := by
  have e := congrFun (congrFun (ortho_power (J := D) Dimer.ortho).2 (fun _ => ())) (fun _ => ())
  simpa only [pull,scaled,one_pow,one_mul,eye,ite_true,tailKet] using e

omit [Fintype H] [DecidableEq D] in
theorem attached_gram (A : Ens H r) (x y : H × Frozen D) :
    gram (attach D A) x y =
      gram A x.1 y.1 * (conj (tailKet D x.2) * tailKet D y.2) := by
  simp only [attach,gram,map_mul,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem read_attach (A : Ens H r) (M : Obs H) (N : Obs (Frozen D)) :
    read (attach D A) (tensor M N) = read A M * form (tailKet D) (tailKet D) N := by
  simp only [read,pair,Fintype.sum_prod_type,tensor,attached_gram,form]
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro x _
  rw [sum_comm,Finset.sum_mul]
  apply sum_congr rfl
  intro y _
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem read_core (A : Ens H r) (M : Obs H) :
    read (attach D A) (tensor M eye) = read A M := by rw [read_attach,tail_norm,mul_one]

theorem mass_attach (A : Ens H r) : read (attach D A) eye = read A eye := by
  rw [← tensor_eye,read_core]

theorem attach_inj (A : Ens H r) (B : Ens H s) :
    gram (attach D A) = gram (attach D B) ↔ gram A = gram B := by
  constructor
  · intro h
    funext x y
    have e := congrArg (fun T => pair T (tensor (single x y) eye)) h
    change read (attach D A) _ = read (attach D B) _ at e
    rw [read_core,read_core,read,read,pair_single,pair_single] at e
    exact e
  · intro h
    funext x y
    rw [attached_gram,attached_gram,h]

variable {A : Ens H r} {B : Ens (H × Frozen D) s}

omit [Fintype H] in
theorem attach_iff :
    (∀ x, Supported (power D Dimer.V) (sectionAt B x)) ↔ ∃ E, B = attach D E := by
  constructor
  · intro h
    choose a ha using fun x => (supported_iff _).mp (h x)
    refine ⟨fun x j => a x (fun _ => ()) j,?_⟩
    funext ⟨x,y⟩ j
    change sectionAt B x y j = _
    rw [ha]
    simp only [encode,lift,ket,attach,tailKet]
    rw [Fintype.sum_unique]
  · rintro ⟨E,rfl⟩ x
    apply (supported_iff _).mpr
    refine ⟨fun _ j => E x j,?_⟩
    funext y j
    simp only [encode,lift,ket,sectionAt,attach,tailKet]
    rw [Fintype.sum_unique]

theorem attach_support {M : Obs (Spin Bool)}
    (pos : ∀ v, 0 ≤ (form v v M).re)
    (ker : ∀ v, (form v v M).re = 0 ↔ InCode Dimer.V v) :
    (∃ E, B = attach D E) ↔ ∀ j : D, (read B (tensor eye (insertAt j M))).re = 0 := by
  have ge (x : H) (j : D) : 0 ≤ (read (sectionAt B x) (insertAt j M)).re := by
    simp only [read_sum,Complex.re_sum,form_insert]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => pos _
  rw [← attach_iff]
  simp only [support_local Dimer.ortho M pos ker,read_right,Complex.re_sum]
  constructor
  · intro h j
    exact sum_eq_zero fun x _ => h x j
  · intro h x j
    exact (sum_eq_zero_iff_of_nonneg (fun _ _ => ge _ j)).mp (h j) x (mem_univ _)

def TailAgree (B : Ens (H × Frozen D) r) (E : Ens (H × Frozen D) s) :=
  ∀ j : D, ∀ N, Exchanges N →
    read B (tensor eye (insertAt j N)) = read E (tensor eye (insertAt j N))

theorem force_tail (eq : TailAgree (attach D A) B) : ∃ E, B = attach D E := by
  obtain ⟨M,hm,pos,ker⟩ := Dimer.witness
  apply (attach_support pos ker).mpr
  intro j
  have e : read (attach D A) (tensor eye (insertAt j M)) =
      read B (tensor eye (insertAt j M)) := by
    have a := Span.insert j hm (R := fun O => ∃ N, Exchanges N ∧ O = insertAt j N)
      (fun O h => Span.atom ⟨O,h,rfl⟩)
    suffices ext : ∀ P, Span (fun O => ∃ N, Exchanges N ∧ O = insertAt j N) P →
        read (attach D A) (tensor eye P) = read B (tensor eye P) from ext _ a
    intro P hp
    induction hp with
    | atom h =>
      obtain ⟨N,n,rfl⟩ := h
      exact eq _ N n
    | zero => simp [read,pair,tensor]
    | add _ _ x y =>
      simp only [read,pair,tensor,Pi.add_apply,mul_add,sum_add_distrib] at *
      rw [x,y]
    | smul c _ x =>
      have e (P : Obs (Frozen D)) : tensor (eye : Obs H) (scaled c P) = scaled c (tensor eye P) := by
        funext u v
        exact mul_left_comm _ _ _
      rw [e,read,read,pair_scaled,pair_scaled]
      exact congrArg (c * ·) x
  rw [← e]
  exact (attach_support pos ker).mp ⟨A,rfl⟩ j

assert_kernel_only attach_inj
assert_kernel_only read_attach
assert_kernel_only force_tail
end
end TetraStereo.Clar.Quantum
