module

public import TetraStereo.Combinatorics.UniversalMolClarTensor

@[expose] public section

/-! # Pauli moments and finite ensemble rank

Both directions are needed. The compression assumption of the logical
threshold holds for a physical ensemble of the indicated length.
Conversely, its all-Y compression realizes the whole moment table,
including the lower-bound examples, by a genuine amplitude array.
-/
namespace TetraStereo.Clar.Quantum
open Finset Inertia Letter
open scoped ComplexConjugate Classical
noncomputable section
variable {J : Type*} [Fintype J] {r s : ℕ}
abbrev Spin (J : Type*) := J → Bool
abbrev Word (J : Type*) := J → Letter
def pauli (w : Letter) : Obs Bool := fun x y => entry x y w
def matrix (w : Word J) := tens (pauli ∘ w)
def weight (w : Word J) := (univ.filter fun i => w i ≠ one).card
def price : Letter → ℕ
  | one => 0
  | X | Z => 2
  | Y => 3

theorem local_cost (w : Word J) : cost w = ∑ i, price (w i) := by
  simp only [cost,yset,Finset.card_filter,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases w i <;> decide

@[simp] theorem pauli_one : pauli one = eye := by
  funext i j
  simp [pauli,entry,eye]
@[simp] theorem matrix_one : matrix (fun _ : J => one) = eye := by
  simp [matrix,Function.comp_def,tens_eye]

theorem reconstruct (M : Obs Bool) :
    M = ∑ a : Letter, scaled ((∑ i, ∑ j, M i j * entry j i a)/2) (pauli a) := by
  funext x y
  simp only [Finset.sum_apply,letter_sum,scaled,pauli]
  cases x <;> cases y <;> simp [entry,sign] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem all_local (M : Obs Bool) : Span (fun O => ∃ w, O = pauli w) M := by
  rw [reconstruct M]
  exact Span.sum _ fun w => .smul _ (.atom ⟨w,rfl⟩)

theorem hermitian (w : Word J) (x y : Spin J) :
    conj (matrix w x y) = matrix w y x := by
  simp only [matrix,tens,map_prod,Function.comp_apply,pauli]
  apply prod_congr rfl
  intro i _
  cases x i <;> cases y i <;> cases w i <;> simp [entry,sign]

variable [DecidableEq J]
def table (A : Ens (Spin J) r) : Table J := fun w => (read A (matrix w)).re

theorem moments (A : Ens (Spin J) r) (w : Word J) :
    (table A w : ℂ) = read A (matrix w) := by
  have g (x y : Spin J) : conj (gram A x y) = gram A y x := by
    simp only [gram,map_sum,map_mul,starRingEnd_apply,star_star]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have re : conj (read A (matrix w)) = read A (matrix w) := by
    simp only [read,pair,map_sum,map_mul,g,hermitian]
    rw [sum_comm]
  exact (Complex.conj_eq_iff_re.mp re)

theorem tomography {A : Ens (Spin J) r} {B : Ens (Spin J) s} :
    table A = table B ↔ gram A = gram B := by
  constructor
  · intro eq
    funext x y
    rw [← pair_single (gram A),← pair_single (gram B),← tens_single]
    apply Span.equal (tens_span (fun i => single (x i) (y i))
      (P := fun _ O => ∃ w, O = pauli w) (fun _ => all_local _))
    rintro _ ⟨v,hv,rfl⟩
    choose w hw using hv
    have same : v = pauli ∘ w := funext hw
    rw [same]
    exact (moments A w).symm.trans ((congrArg Complex.ofReal (congrFun eq w)).trans (moments B w))
  · intro eq
    funext w
    simp [table,read,eq]

def K (a : Word J) (t : Spin J) : Code (Spin J) (Spin J) :=
  fun x u => ∏ j, Inertia.ket (x j) (a j) (t j) (u j)

omit [DecidableEq J] in
theorem transform_word' (x y : Spin J) (a : Word J) (t u v : Spin J) :
    (∏ j, ∑ w, entry (x j) (y j) w * localEntry (a j) (t j) (u j) (v j) w) =
      conj (K a t y u) * K a t x v := by
  simp only [local_transform,K,map_prod,prod_mul_distrib]

theorem transform_word (x y : Spin J) (a : Word J) (t u v : Spin J) :
    (∑ w, matrix w x y * ∏ j, localEntry (a j) (t j) (u j) (v j) (w j)) =
      conj (K a t y u) * K a t x v := by
  rw [← transform_word',Fintype.prod_sum]
  simp only [matrix,tens,Function.comp_apply,pauli,prod_mul_distrib]

def conjugate {H : Type*} (A : Ens H r) : Ens H r := fun x i => conj (A x i)
@[simp] theorem conjugate_twice {H : Type*} (A : Ens H r) :
    conjugate (conjugate A) = A := by funext x i; simp [conjugate]

theorem gram_conj {H : Type*} (A : Ens H r) (x y : H) :
    gram (conjugate A) x y = gram A y x := by
  simp only [gram,conjugate,starRingEnd_apply,star_star]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem compressions (A : Ens (Spin J) r) (a : Word J) (t u v : Spin J) :
    kernel (table A) a t u v = gram (encode (K a t) (conjugate A)) u v := by
  rw [kernel,state_encode,push]
  let G := fun w : Word J => ∏ j, localEntry (a j) (t j) (u j) (v j) (w j)
  have e (w : Word J) : (table A w : ℂ) * G w =
      ∑ x, ∑ y, gram A x y * (matrix w x y * G w) := by
    simp only [moments,read,pair,sum_mul,mul_assoc]
  have f : (∑ w, (table A w : ℂ) * G w) =
      ∑ x, ∑ y, gram A x y * (conj (K a t y u) * K a t x v) := by
    simp_rw [e]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [← mul_sum]
    exact congrArg _ (transform_word x y a t u v)
  refine f.trans ?_
  simp only [gram_conj]
  rw [sum_comm]

theorem ensemble_rank (A : Ens (Spin J) r) : RankBound (table A) r :=
  fun a t => ⟨_,compressions A a t⟩

assert_kernel_only tomography
assert_kernel_only ensemble_rank

def yLetter (w : Letter) : Obs Bool := fun u v => localEntry Y false u v w
def yBasis : Code Bool Bool := fun x u => Inertia.ket x Y false u
def yInverse : Code Bool Bool := fun u x => conj (yBasis x u) / 2

theorem y_right : compose yInverse yBasis = eye := by
  funext u v
  cases u <;> cases v <;>
    simp [compose,lift,yInverse,yBasis,Inertia.ket,sign,eye] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem y_orthogonal (w z : Letter) :
    (∑ u, ∑ v, yLetter w u v * yLetter z v u) = if w = z then 2 else 0 := by
  cases w <;> cases z <;> simp [yLetter,localEntry,Inertia.diag,sign,axis,Complex.I_mul_I] <;> ring

theorem y_expand (D : Table J) (w : Word J) :
    (∑ u : Spin J, ∑ v : Spin J,
      kernel D (fun _ => Y) (fun _ => false) u v * tens (yLetter ∘ w) v u) =
      (D w : ℂ) * 2 ^ Fintype.card J := by
  let F (u v : Spin J) (z : Word J) :=
    (D z : ℂ) * ∏ j, (yLetter (z j) (u j) (v j) * yLetter (w j) (v j) (u j))
  have localPair (z : Word J) : (∑ u, ∑ v, F u v z) =
      if z = w then (D z : ℂ) * 2 ^ Fintype.card J else 0 := by
    simp only [F,← Finset.mul_sum]
    rw [sum_prod (fun j u v => yLetter (z j) u v * yLetter (w j) v u)]
    simp only [y_orthogonal]
    by_cases h : z = w
    · simp [h]
    · obtain ⟨j,nj⟩ := Function.ne_iff.mp h
      rw [ite_eq_right h,prod_eq_zero (mem_univ j) (ite_eq_right nj),mul_zero]
  have step (u v : Spin J) :
      kernel D (fun _ => Y) (fun _ => false) u v * tens (yLetter ∘ w) v u =
        ∑ z, F u v z := by
    simp only [F,kernel,tens,yLetter,Function.comp_apply,prod_mul_distrib,sum_mul,mul_assoc]
  simp_rw [step]
  have aux (u) : (∑ v, ∑ z, F u v z) = ∑ z, ∑ v, F u v z := sum_comm
  simp_rw [aux]
  rw [sum_comm]
  simp [localPair]

theorem y_injective (D B : Table J)
    (h : ∀ u v, kernel D (fun _ => Y) (fun _ => false) u v =
      kernel B (fun _ => Y) (fun _ => false) u v) : D = B := by
  funext w
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ (pow_ne_zero (Fintype.card J) (by norm_num : (2:ℂ) ≠ 0))
  simp_rw [← y_expand,h]

/-- The all-Y compression alone suffices to synthesize an ensemble.
In particular no spurious nonpositive tables are used by the lower bound. -/
theorem rank_iff (D : Table J) : RankBound D r ↔ ∃ A : Ens (Spin J) r, table A = D := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := h (fun _ => Y) (fun _ => false)
    let A := conjugate (encode (power J yInverse) v)
    refine ⟨A,y_injective _ _ ?_⟩
    intro u w
    have e : K (J := J) (fun _ => Y) (fun _ => false) = power J yBasis := rfl
    rw [compressions,hv,e]
    unfold A
    rw [conjugate_twice,encode_twice,power,power,compose_tens]
    simp only [y_right,tens_eye,encode_eye]
  · rintro ⟨A,rfl⟩
    exact ensemble_rank A

assert_kernel_only y_injective
assert_kernel_only rank_iff

end
end TetraStereo.Clar.Quantum
