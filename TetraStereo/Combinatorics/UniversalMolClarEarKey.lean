module

public import TetraStereo.Combinatorics.UniversalMolClarEar

@[expose] public section

/-! # Doubled drawings after a single hexagon extension

For any decomposition of a column, project both drawings and
record the number that used the new path. The old multiset and
this number recover the extended column uniquely.
-/
namespace TetraStereo.Clar.Ear
open Equiv Sum Columns Matching
open scoped Classical
noncomputable section

theorem same_flags {a b c d : Bool} (h : a.toNat+b.toNat = c.toNat+d.toNat) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

variable {I : Type*} {E : I → I → Prop} {u v : I}

theorem new_eq {J : Type*} {a b c d : Bool} (h : a.toNat+b.toNat = c.toNat+d.toNat)
    (f : Bool → J) : s(f a,f b) = s(f c,f d) := by
  apply Sym2.eq_iff.mpr
  rcases same_flags h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

def add_left (p : I) (a : Bool) : More I := if a then .inr false else .inl p

theorem split_eq {p q r s' : I} {a b c d : Bool} (h : a.toNat+b.toNat = c.toNat+d.toNat)
    (hp : a → p = v) (hq : b → q = v) (hr : c → r = v) (hs : d → s' = v)
    (e : s(p,q) = s(r,s')) :
    s(add_left p a,add_left q b) = s(add_left r c,add_left s' d) := by
  have k := Sym2.eq_iff.mp e
  apply Sym2.eq_iff.mpr
  rcases same_flags h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    cases a <;> cases b <;> simp [add_left] at * <;> grind

variable [Fintype I] (uv : E u v) (d : Double (extend E u v))

def left : Drawing (extend E u v) := ⟨(pair d).1,d.property.choose_spec.1⟩
def right : Drawing (extend E u v) := ⟨(pair d).2,d.property.choose_spec.2.1⟩

def project : Double E :=
  let p := old uv (left d).property
  let q := old uv (right d).property
  ⟨code p.val q.val,⟨(p.val,q.val),p.property,q.property,rfl⟩⟩

def label : ℕ := (changed (left d).val u).toNat + (changed (right d).val u).toNat

omit [Fintype I] in
theorem label_le : label d ≤ 2 := by
  unfold label
  cases changed (left d).val u <;> cases changed (right d).val u <;> decide

theorem recover {x y : Double (extend E u v)} (e : project uv x = project uv y)
    (h : label x = label y) : x = y := by
  apply Subtype.ext
  rw [← x.property.choose_spec.2.2,← y.property.choose_spec.2.2]
  change code (left x).val (right x).val = code (left y).val (right y).val
  have same (i) :
      s(collapse (left x).val v i,collapse (right x).val v i) =
      s(collapse (left y).val v i,collapse (right y).val v i) :=
    congrFun (congrArg Subtype.val e) i
  unfold label at h
  funext i
  simp only [Columns.code]
  cases i with
  | inl i =>
    rw [local_rule (left x).property,local_rule (right x).property,
      local_rule (left y).property,local_rule (right y).property]
    by_cases b : i = u
    · subst i
      simp only [and_true]
      exact split_eq (v := v) h (fun k => used k) (fun k => used k)
        (fun k => used k) (fun k => used k) (same u)
    · simp only [b,and_false,ite_false,Sym2.eq_iff,Sum.inl.injEq]
      exact Sym2.eq_iff.mp (same i)
  | inr b =>
    cases b
    · rw [(path (left x).property).1,(path (right x).property).1,
        (path (left y).property).1,(path (right y).property).1]
      exact new_eq h Sum.inr
    · rw [(path (left x).property).2,(path (right x).property).2,
        (path (left y).property).2,(path (right y).property).2]
      exact new_eq h (fun b => if b then Sum.inl v else Sum.inr true)

assert_kernel_only recover
end
end TetraStereo.Clar.Ear
