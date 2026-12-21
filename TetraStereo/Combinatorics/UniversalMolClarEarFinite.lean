module

public import TetraStereo.Combinatorics.UniversalMolClarEarProbes

@[expose] public section

/-! # A fused hexagon cannot create or destroy a continuous ambiguity

Each nonzero signal on the extension has at least two nonzero
restrictions among p, q, and p+q. Thus two nonzero signals have
a common nonzero restriction. This uses no linear rank assumption
on the columns and no geometric condition on the old graph.
-/
namespace TetraStereo.Clar.Ear
open Equiv Sum Columns Matching MvPolynomial Finset _root_.TetraStereo.Clar.Frame
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {u v : I}

def Exclusive (x y : ℂ) := x = 0 ∨ y = 0

def Overlap (E : I → I → Prop) :=
  ∀ p q, BondSpace E p → BondSpace E q → Test Exclusive p q → p = 0 ∨ q = 0

theorem overlap_iff : Overlap E ↔ Intersecting (Frame.coordinates (space E)) := by
  constructor
  · intro h x y hx hy
    by_contra! n
    obtain ⟨a,ha⟩ := x.property
    obtain ⟨b,hb⟩ := y.property
    have e := (wave_eval a).trans ha
    have g := (wave_eval b).trans hb
    have r : Test Exclusive (wave a) (wave b) := by
      intro z
      change outcomes (wave a) z = 0 ∨ outcomes (wave b) z = 0
      rw [e,g]
      exact or_iff_not_imp_left.mpr (n z)
    rcases h _ _ (wave_in _) (wave_in _) r with k|k
    · rw [k] at e
      exact hx (Subtype.ext (by rw [← e];funext;simp [outcomes]))
    · rw [k] at g
      exact hy (Subtype.ext (by rw [← g];funext;simp [outcomes]))
  · intro h p q hp hq bad
    have active (p) (m : BondSpace E p) (np : p ≠ 0) : outcomes p ≠ 0 := by
      obtain ⟨z,nz⟩ := anchor_exists (Columns.thin m) np
      exact fun e => nz (congrFun e z)
    by_contra! n
    let x : space E := ⟨_,(outcomes_iff p (Columns.thin hp)).mpr hp⟩
    let y : space E := ⟨_,(outcomes_iff q (Columns.thin hq)).mpr hq⟩
    obtain ⟨i,k,l⟩ := h x y (fun e => active _ hp n.1 (congrArg Subtype.val e))
      (fun e => active _ hq n.2 (congrArg Subtype.val e))
    exact (bad i).elim k l

theorem overlap_fusion (uv : E u v) : Overlap (extend E u v) ↔ Overlap E := by
  constructor
  · intro h p q hp hq d
    have t := graft_test d (fun c x y m => m.elim
      (fun e => .inl (by rw [e,mul_zero])) (fun e => .inr (by rw [e,mul_zero])))
    by_contra! n
    exact (h _ _ (graft_mem u v hp) (graft_mem u v hq) t).elim
      (graft_ne n.1) (graft_ne n.2)
  · intro h f g hf hg d
    obtain ⟨p,q,a⟩ := decompose uv hf
    obtain ⟨r,s,b⟩ := decompose uv hg
    obtain ⟨dp,dq,ds⟩ := a.seen b d (.inl rfl)
    have e := h _ _ a.p_mem b.p_mem dp
    have k := h _ _ a.q_mem b.q_mem dq
    have l := h _ _ (.add a.p_mem a.q_mem) (.add b.p_mem b.q_mem) ds
    by_contra! n
    have t := a.nonzero n.1
    have w := b.nonzero n.2
    rcases e with rfl|rfl <;> rcases k with rfl|rfl <;> simp_all

def FiniteFibers (E : I → I → Prop) := ∀ j p, (fiber (space E) j p).Finite

theorem finite_iff : FiniteFibers E ↔ Overlap E :=
  ((finite_or_circle E).1.trans (real_iff (stable E))).trans overlap_iff.symm

theorem finite_fusion (uv : E u v) : FiniteFibers (extend E u v) ↔ FiniteFibers E := by
  rw [finite_iff,finite_iff,overlap_fusion uv]

def CircleFamily (E : I → I → Prop) := HasCircle (space E)

theorem circle_iff : CircleFamily E ↔ ¬ FiniteFibers E := by
  constructor
  · intro h k
    obtain ⟨j,p,ne⟩ := circle_infinite h
    exact ne (k j p)
  · intro n
    exact (finite_or_circle E).2.resolve_left (mt (finite_or_circle E).1.mpr n)

theorem circle_fusion (uv : E u v) :
    CircleFamily (extend E u v) ↔ CircleFamily E := by
  exact (circle_iff (E := extend E u v)).trans ((not_congr (finite_fusion uv)).trans circle_iff.symm)

assert_kernel_only overlap_fusion
assert_kernel_only finite_fusion
assert_kernel_only circle_fusion
end
end TetraStereo.Clar.Ear
