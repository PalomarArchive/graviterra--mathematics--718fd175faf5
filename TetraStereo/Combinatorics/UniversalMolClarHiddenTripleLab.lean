module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityTripleMass
public import TetraStereo.Combinatorics.UniversalMolClarHiddenLaboratory

@[expose] public section

/-! # Projective experiments under causal local feedback -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Triple Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {m : ℕ} {s : Scheme (Sites I) m} {v : Bits I → ℂ}

omit [Fintype I] in
theorem scheme_basis (h : s.Valid) (z) : Product.Basis (row (s.setting z)) := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro i x y
  have e : compose (Mirror.adj (s.setting z i)) (s.setting z i) = eye := by
    funext a b
    by_cases p : a = b <;>
      simpa only [compose,lift,Mirror.star,eye,p,↓reduceIte] using h.frame z i a b
  by_cases t : x = y <;>
    simpa only [row,compose,lift,Mirror.star,eye,t,mul_comm,eq_comm,↓reduceIte] using
      congrFun (congrFun (Mirror.reverse e) y) x

def schemeTable (s : Scheme (Sites I) m) (v : Bits I → ℂ) (z : Bits I) :=
  table (s.setting z) v z

theorem scheme_seen (h : s.Valid) (v : Bits I → ℂ) (z : Bits I) :
    schemeTable s v z = seen (row (s.setting z)) v z := by
  rw [seen_eq (scheme_basis h z)]
  rfl

theorem scheme_dist (h : s.Valid) (u : energy (vector v) = 1) :
    Distribution (schemeTable s v) := by
  refine ⟨fun _ => Complex.normSq_nonneg _,?_⟩
  have e (F : Sites I → Bool → Bra) (z) :
      Batch.synthesis F id v z = observed F v z :=
    sum_congr rfl fun _ _ => mul_comm _ _
  refine Eq.trans ?_ (table_dist (h.frame (fun _ => false)) u).2
  simpa only [e] using! h.total id v

def changeGauge (s : Scheme (Sites I) m) : Scheme (Sites I) m :=
  ⟨s.layer,fun z => gauge (s.setting z)⟩

omit [Fintype I] in
theorem changeGauge_valid (h : s.Valid) : (changeGauge s).Valid := by
  refine ⟨fun z => gauge_frame (h.frame z),?_⟩
  rintro z w (i|i) a <;> simp only [changeGauge,gauge,Sum.elim_inl,Sum.elim_inr,
    h.causal z w _ a]

assert_kernel_only scheme_basis
assert_kernel_only scheme_seen
assert_kernel_only scheme_dist
assert_kernel_only changeGauge_valid

end
end TetraStereo.Clar.Hidden
