module

public import TetraStereo.Combinatorics.UniversalMolClarThreshold

@[expose] public section

/-! # Finite ensembles, observables and compression

An ensemble is an amplitude array, with one column per subnormalized
pure component. Matrix entries use the Gram convention
D(x,y) = sum_j conj(A(x,j)) A(y,j). The expectation is consequently
the entrywise pairing with O(x,y). No conjugation is implicit in
this pairing. Dimensions are finite and zero columns are permitted.
-/
namespace TetraStereo.Clar.Quantum
open Finset Inertia
open scoped ComplexConjugate Classical
noncomputable section
abbrev Obs (H : Type*) := H → H → ℂ
abbrev Ens (H : Type*) (r : ℕ) := H → Fin r → ℂ
abbrev Code (L H : Type*) := L → H → ℂ

variable {H L T : Type*} {r s : ℕ}
def eye : Obs H := fun x y => if x = y then 1 else 0
def single (x y : H) : Obs H := fun i j => if i = x ∧ j = y then 1 else 0
def ket (A : Ens H r) (j : Fin r) (x : H) := A x j
def vector (a : H → ℂ) : Ens H 1 := fun x _ => a x

def form [Fintype H] (a b : H → ℂ) (O : Obs H) :=
  ∑ x, ∑ y, conj (a x) * b y * O x y
def pair [Fintype H] (D O : Obs H) := ∑ x, ∑ y, D x y * O x y
def read [Fintype H] (A : Ens H r) (O : Obs H) := pair (gram A) O

def pull [Fintype H] (V : Code L H) (O : Obs H) : Obs L :=
  fun i j => form (V i) (V j) O
def push [Fintype L] (V : Code L H) (D : Obs L) : Obs H :=
  fun x y => ∑ i, ∑ j, D i j * (conj (V i x) * V j y)
def lift [Fintype L] (V : Code L H) (v : L → ℂ) (x : H) := ∑ i, v i * V i x
def encode [Fintype L] (V : Code L H) (A : Ens L r) : Ens H r :=
  fun x j => lift V (ket A j) x

def scaled (c : ℂ) (O : Obs H) : Obs H := fun x y => c * O x y
def scale (c : ℂ) (A : Ens H r) : Ens H r := fun x j => c * A x j
def energy [Fintype H] (A : Ens H r) := ∑ x, ∑ j, Complex.normSq (A x j)

theorem state_scale (c : ℂ) (A : Ens H r) :
    gram (scale c A) = scaled (Complex.normSq c) (gram A) := by
  funext x y
  rw [scaled,gram,gram,Complex.normSq_eq_conj_mul_self,mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [scale,map_mul]
  ring

theorem lift_eye [Fintype L] (a : L → ℂ) : lift eye a = a := by
  funext x
  simp [lift,eye]

theorem duality {U V : Type*} [Fintype U] [Fintype V] (f : U → U → V → V → ℂ) :
    (∑ x, ∑ y, ∑ i, ∑ j, f x y i j) = ∑ i, ∑ j, ∑ x, ∑ y, f x y i j := by
  have inner (x : U) : (∑ y, ∑ i, ∑ j, f x y i j) = ∑ i, ∑ y, ∑ j, f x y i j := sum_comm
  simp_rw [inner]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have next (x : U) : (∑ y, ∑ j, f x y i j) = ∑ j, ∑ y, f x y i j := sum_comm
  simp_rw [next]
  rw [sum_comm]

section Local
variable [Fintype H]

theorem pair_add (D O P : Obs H) : pair D (O+P) = pair D O + pair D P := by
  simp [pair,mul_add,sum_add_distrib]
theorem pair_scaled (D O : Obs H) (c : ℂ) : pair D (scaled c O) = c * pair D O := by
  simp only [pair,scaled,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
theorem pair_single (D : Obs H) (x y : H) : pair D (single x y) = D x y := by
  simp [pair,single,ite_and]
theorem form_eye (a b : H → ℂ) : form a b eye = ∑ x, conj (a x) * b x := by
  simp [form,eye]
theorem read_vector (a : H → ℂ) (O : Obs H) : read (vector a) O = form a a O := by
  simp [read,pair,form,gram,vector]
theorem read_energy (A : Ens H r) : read A eye = (energy A : ℂ) := by
  simp [read,pair,eye,gram,energy,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self]

theorem read_sum (A : Ens H r) (O : Obs H) :
    read A O = ∑ j, form (ket A j) (ket A j) O := by
  simp only [read,pair,form,ket,gram,sum_mul]
  have e (x : H) :
      (∑ y, ∑ j, conj (A x j) * A y j * O x y) =
      ∑ j, ∑ y, conj (A x j) * A y j * O x y := sum_comm
  simp_rw [e]
  rw [sum_comm]

theorem energy_nonneg (A : Ens H r) : 0 ≤ energy A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem energy_zero {A : Ens H r} (h : energy A = 0) : gram A = 0 := by
  have e (x : H) := (sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ univ) => sum_nonneg (fun j (_ : j ∈ univ) =>
      Complex.normSq_nonneg (A i j)))).mp h x (mem_univ _)
  have zero (x : H) (j : Fin r) : A x j = 0 := Complex.normSq_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg _)).mp (e x) j (mem_univ _))
  funext x y
  simp [gram,zero]

theorem read_scale (c : ℂ) (A : Ens H r) (O : Obs H) :
    read (scale c A) O = (Complex.normSq c : ℂ) * read A O := by
  simp only [read,state_scale,pair,scaled,mul_sum,mul_assoc]

theorem normalize_two (A : Ens H r) (B : Ens H s) (eq : read A eye = read B eye)
    (ne : gram A ≠ gram B) : ∃ c : ℂ, conj c = c ∧
    read (scale c A) eye = 1 ∧ read (scale c B) eye = 1 ∧ gram (scale c A) ≠ gram (scale c B) := by
  have e := Complex.ofReal_injective ((read_energy A).symm.trans (eq.trans (read_energy B)))
  have pos : 0 < energy A := (energy_nonneg A).lt_of_ne (fun h =>
    ne ((energy_zero h.symm).trans (energy_zero (e.symm.trans h.symm)).symm))
  let c : ℂ := (Real.sqrt (energy A) : ℂ)⁻¹
  have idc : (Complex.normSq c : ℂ) * read A eye = 1 := by
    rw [read_energy]
    simp only [c,map_inv₀,Complex.normSq_ofReal,
      Real.mul_self_sqrt pos.le,Complex.ofReal_inv]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr pos.ne')
  refine ⟨c,by simp [c],by rw [read_scale,idc],by rw [read_scale,← eq,idc],?_⟩
  intro bad
  apply ne
  funext x y
  rw [state_scale,state_scale] at bad
  exact mul_left_cancel₀ (left_ne_zero_of_mul (idc ▸ one_ne_zero : (Complex.normSq c : ℂ) *
    read A eye ≠ 0)) (congrFun (congrFun bad x) y)

end Local

section Inclusion
variable [Fintype L] [Fintype H]

omit [Fintype H] in
theorem state_encode (V : Code L H) (A : Ens L r) :
    gram (encode V A) = push V (gram A) := by
  funext x y
  simp only [gram,encode,lift,ket,map_sum,map_mul,push,sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

theorem push_pull (V : Code L H) (D : Obs L) (O : Obs H) :
    pair (push V D) O = pair D (pull V O) := by
  simp only [pair,push,pull,form,sum_mul,mul_sum,mul_assoc]
  exact duality (fun x y i j => D i j * (conj (V i x) * (V j y * O x y)))

theorem compress (V : Code L H) (A : Ens L r) (O : Obs H) :
    read (encode V A) O = read A (pull V O) := by
  rw [read,state_encode,push_pull,read]

omit [Fintype H] in
theorem encode_scale (V : Code L H) (c : ℂ) (A : Ens L r) :
    encode V (scale c A) = scale c (encode V A) := by
  funext x j
  simp only [encode,lift,ket,scale,mul_sum,mul_assoc]

omit [Fintype L] in
theorem pull_add (V : Code L H) (O P : Obs H) : pull V (O+P) = pull V O + pull V P := by
  funext i j
  simp [pull,form,mul_add,sum_add_distrib]

omit [Fintype L] in
theorem pull_scaled (V : Code L H) (c : ℂ) (O : Obs H) :
    pull V (scaled c O) = scaled c (pull V O) := by
  funext i j
  simp only [pull,form,scaled,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

def compose (V : Code L H) (W : Code H T) : Code L T := fun i => lift W (V i)
theorem encode_twice (V : Code L H) (W : Code H T) (A : Ens L r) :
    encode W (encode V A) = encode (compose V W) A := by
  funext x k
  simp only [encode,lift,ket,compose,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

def decode (V : Code L H) (c : ℂ) : Code H L := fun x i => conj (V i x) / c
def Ortho (V : Code L H) (c : ℂ) := c ≠ 0 ∧ pull V eye = scaled c eye

omit [Fintype L] in
theorem inverse {V : Code L H} {c : ℂ} (h : Ortho V c) :
    compose V (decode V c) = eye := by
  funext i j
  have eq := congrFun (congrFun h.2 j) i
  rw [pull,form_eye,scaled] at eq
  simp only [compose,lift,decode,div_eq_mul_inv,← mul_assoc,← sum_mul]
  simp_rw [mul_comm (V i _) (conj _)]
  rw [eq]
  by_cases same : i = j
  · simp [eye,same,h.1]
  · simp [eye,same,Ne.symm same]

theorem encode_eye (A : Ens L r) : encode eye A = A := by
  funext x k
  exact congrFun (lift_eye (ket A k)) x

theorem faithful {V : Code L H} {c : ℂ} (h : Ortho V c)
    (A : Ens L r) (B : Ens L s) : gram (encode V A) = gram (encode V B) ↔ gram A = gram B := by
  constructor
  · intro e
    have t := congrArg (push (decode V c)) e
    rwa [← state_encode,← state_encode,encode_twice,encode_twice,inverse h,encode_eye,encode_eye] at t
  · intro e
    rw [state_encode,state_encode,e]

def InCode (V : Code L H) (v : H → ℂ) := ∃ a, v = lift V a

theorem rebuild {V : Code L H} {c : ℂ} (h : Ortho V c)
    {v : H → ℂ} (hv : InCode V v) : lift V (lift (decode V c) v) = v := by
  obtain ⟨a,rfl⟩ := hv
  have eq := encode_twice V (decode V c) (vector a)
  rw [inverse h,encode_eye] at eq
  have r : lift (decode V c) (lift V a) = a := funext fun x => congrFun (congrFun eq x) 0
  rw [r]

end Inclusion
assert_kernel_only normalize_two
assert_kernel_only compress
assert_kernel_only faithful

end
end TetraStereo.Clar.Quantum
