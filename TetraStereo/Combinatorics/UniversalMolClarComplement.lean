module

public import TetraStereo.Combinatorics.UniversalMolClarBinomial

@[expose] public section

/-! # Real phase retrieval on a conjugation-stable signal space

Over a real measurement system any disjoint pair of complex signals
yields a disjoint real pair. No spanning assumption is needed beyond
the use of the signal's actual coordinate functions.
-/
namespace TetraStereo.Clar.Frame
open Module Submodule Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {W : Submodule ℂ (I → ℂ)}

def coordinates (W : Submodule ℂ (I → ℂ)) (i : I) : Dual ℂ W where
  toFun x := x.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def RealSpace (W : Submodule ℂ (I → ℂ)) :=
  ∀ v ∈ W, (fun i => conj (v i)) ∈ W
def RealSignal (x : I → ℂ) := ∀ i, conj (x i) = x i
def IdentifiesReal (W : Submodule ℂ (I → ℂ)) :=
  ∀ x ∈ W, ∀ y ∈ W, RealSignal x → RealSignal y →
    (∀ i, Complex.normSq (x i) = Complex.normSq (y i)) → x = y ∨ x = -y

theorem real_part (h : RealSpace W) {v : I → ℂ} (hv : v ∈ W) (ne : v ≠ 0) :
    ∃ u ∈ W, RealSignal u ∧ u ≠ 0 ∧ ∀ i, v i = 0 → u i = 0 := by
  let w := fun i => conj (v i)
  have hw : w ∈ W := h _ hv
  by_cases e : v + w = 0
  · refine ⟨Complex.I • v,smul_mem _ _ hv,?_,smul_ne_zero Complex.I_ne_zero ne,?_⟩
    · intro i
      have a : v i + conj (v i) = 0 := congrFun e i
      simp [eq_neg_of_add_eq_zero_left (show conj (v i) + v i = 0 by rw [add_comm,a])]
    · intro i hi; simp [hi]
  · refine ⟨v+w,add_mem hv hw,?_,e,?_⟩
    · intro i;simp [w,add_comm]
    · intro i hi;simp [w,hi]

theorem disjoint_real (h : RealSpace W) (no : ¬Intersecting (coordinates W)) :
    ∃ u ∈ W, ∃ v ∈ W, RealSignal u ∧ RealSignal v ∧ u ≠ 0 ∧ v ≠ 0 ∧
      ∀ i, u i = 0 ∨ v i = 0 := by
  unfold Intersecting at no
  push Not at no
  obtain ⟨a,b,na,nb,bad⟩ := no
  obtain ⟨u,hu,ru,nu,su⟩ := real_part h a.property (fun z => na (Subtype.ext z))
  obtain ⟨v,hv,rv,nv,sv⟩ := real_part h b.property (fun z => nb (Subtype.ext z))
  refine ⟨u,hu,v,hv,ru,rv,nu,nv,fun i => ?_⟩
  by_cases ha : a.val i = 0
  · exact .inl (su i ha)
  · exact .inr (sv i (bad i ha))

theorem abs_real {a b : ℂ} (ha : conj a = a) (hb : conj b = b) :
    Complex.normSq a = Complex.normSq b ↔ (a+b) * (a-b) = 0 := by
  rw [← Complex.ofReal_inj,Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_conj_mul_self,
    ha,hb,← sub_eq_zero]
  rw [show a * a - b * b = (a+b) * (a-b) by ring]

theorem real_iff (h : RealSpace W) :
    IdentifiesReal W ↔ Intersecting (coordinates W) := by
  constructor
  · intro unique
    by_contra no
    obtain ⟨u,hu,v,hv,ru,rv,nu,nv,s⟩ := disjoint_real h no
    have e := unique (u+v) (add_mem hu hv) (u-v) (sub_mem hu hv)
      (fun i => by simp [ru i,rv i]) (fun i => by simp [ru i,rv i])
      (fun i => by rcases s i with e|e <;> simp [e])
    rcases e with e|e
    · apply nv
      funext i
      have a := congrFun e i
      simp only [Pi.add_apply,Pi.sub_apply,Pi.zero_apply] at a ⊢
      linear_combination a / 2
    · apply nu
      funext i
      have a := congrFun e i
      simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.zero_apply] at a ⊢
      linear_combination a / 2
  · intro cp x hx y hy rx ry eq
    by_contra! bad
    have a : (⟨x+y,add_mem hx hy⟩ : W) ≠ 0 :=
      fun e => bad.2 (eq_neg_of_add_eq_zero_left (congrArg Subtype.val e))
    have b : (⟨x-y,sub_mem hx hy⟩ : W) ≠ 0 :=
      fun e => bad.1 (sub_eq_zero.mp (congrArg Subtype.val e))
    obtain ⟨i,p,q⟩ := cp _ _ a b
    exact mul_ne_zero p q ((abs_real (rx i) (ry i)).mp (eq i))

assert_kernel_only disjoint_real
assert_kernel_only real_iff
end
end TetraStereo.Clar.Frame
