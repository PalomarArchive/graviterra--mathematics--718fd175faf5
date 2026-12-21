module

public import TetraStereo.Combinatorics.UniversalMolClarXYZAlternative
public import TetraStereo.Combinatorics.UniversalMolClarXYZUpdate

@[expose] public section

/-! # The single and double contributions to a linear relation -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {S : Finset (Pair E)}
  {v u t a b : I} {d : Pair E} {s : Bool} {z y : Bits I}

def contribution (c : Chart E) (S : Finset (Pair E)) (A : Pair E → ℂ)
    (p : Pair E → Prop) (z : Bits I) := ∑ d ∈ S with p d, A d * ordered (edge c z) d

def single (c : Chart E) (S : Finset (Pair E)) (A : Pair E → ℂ) (v b : I) (s : Bool) :=
  contribution c S A (fun d => Single s d v b)

def double (c : Chart E) (S : Finset (Pair E)) (A : Pair E → ℂ) (v b : I) :=
  contribution c S A (fun d => Full d v b)

def Scales (c : Chart E) (S : Finset (Pair E)) (p : Pair E → Prop)
    (y z : Bits I) (m : ℂ) :=
  ∀ d ∈ S, p d → ordered (edge c y) d = m * ordered (edge c z) d

theorem Scales.eq {p : Pair E → Prop} {m : ℂ} (h : Scales c S p y z m) (A : Pair E → ℂ) :
    contribution c S A p y = m * contribution c S A p z := by
  rw [contribution,contribution,mul_sum]
  exact sum_congr rfl fun d hd => by
    obtain ⟨a,b⟩ := mem_filter.mp hd
    rw [h d a b,mul_left_comm]

def coeff (s : Bool) (x y : ℂ) := if s then y * conj x else x * conj y

theorem coeff_ne {x y : ℂ} (a : x ≠ 0) (b : y ≠ 0) (s : Bool) : coeff s x y ≠ 0 := by
  cases s <;> simp [coeff,a,b]

theorem factor {h k : ℂ}
    (a : response c y (layer s d) = h * response c z (layer s d))
    (b : response c y (layer (!s) d) = k * response c z (layer (!s) d)) :
    ordered (edge c y) d = coeff s h k * ordered (edge c z) d := by
  rw [value,value]
  cases s <;> simp [layer] at a b <;> simp only [a,b,map_mul,coeff] <;> simp <;> ring

def Relation (c : Chart E) (S : Finset (Pair E)) (A : Pair E → ℂ) :=
  ∀ z, ∑ d ∈ S, A d * ordered (edge c z) d = 0

variable {A : Pair E → ℂ}
theorem decompose (k : Rim c S v a b) (g : Covered c S) (r : Relation c S A) (z : Bits I) :
    single c S A v b false z + single c S A v b true z + double c S A v b z = 0 := by
  rw [←r z]
  simp only [single,double,contribution,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  have n := g _ _ k.last k.high k.varies _ hd
  by_cases m : d.1.val v = b <;> by_cases l : d.2.val v = b <;>
    simp [Single,Full,Empty,layer,m,l] at n ⊢

theorem split_off (r : Relation c S A) (p : Pair E → Prop)
    (sub : ∀ z, contribution c S A p z = 0) :
    Relation c (S.filter (fun d => ¬p d)) A := by
  intro z
  have s := sum_filter_add_sum_filter_not S p (fun d => A d * ordered (edge c z) d)
  rw [r z,show (∑ d ∈ S with p d, A d * ordered (edge c z) d) = 0 from sub z,zero_add] at s
  exact s

theorem blank {P : Drawing E} (p : P.val v = b)
    (eq : z (.inr v) = z (.inl b)) (n : right c v = left c b) :
    response c z P = 0 := by
  refine prod_eq_zero (mem_univ v) ?_
  rw [p,zero_same n eq]

assert_kernel_only factor
assert_kernel_only decompose
assert_kernel_only split_off
end
end TetraStereo.Clar.XYZ
