module

public import TetraStereo.Combinatorics.UniversalMolClarXYZLayers

@[expose] public section

/-! # Two ways a varying edge can continue down the boundary -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → I → Prop} {c : Chart E} {S : Finset (Pair E)}
  {v w t a b : I} {d : Pair E} {s : Bool}

structure West (c : Chart E) (S : Finset (Pair E)) (v a w : I) : Prop where
  pos : c.R w = west (c.R v)
  other : ∀ d ∈ S, ∀ s, (layer s d).val v ≠ a → (layer s d).val w = a

structure Below (c : Chart E) (S : Finset (Pair E)) (v a t : I) : Prop where
  pos : c.R t = south (c.R v)
  hit : ∀ d ∈ S, ¬Empty d t a

theorem Below.ne (h : Below c S v a t) : t ≠ v := by
  intro e
  have r := congrArg Prod.snd h.pos
  rw [e] at r
  simp [south] at r
  omega

theorem Below.north (h : Below c S v a t) (k : Rim c S v a b) : c.L a = Hex.north (c.R t) := by
  rw [k.base,h.pos,ns]

theorem Below.last (h : Below c S v a t) (k : Rim c S v a b) : Last c S t := by
  intro i j m
  rw [h.pos]
  exact k.last _ _ m

theorem Rim.alternative (k : Rim c S v a b) (g : Covered c S) :
    (∃ w, West c S v a w) ∨ (∃ t, Below c S v a t) := by
  by_cases ht : ∃ t, c.R t = south (c.R v) ∧ ∃ d ∈ S, ∃ s, (layer s d).val t = a
  · obtain ⟨t,p,d,hd,s,use⟩ := ht
    refine .inr ⟨t,p,fun e he n => ?_⟩
    have last : Last c S t := by intro i j m;rw [p];exact k.last _ _ m
    have high : c.L a = north (c.R t) := by rw [k.base,p,ns]
    have ne : (layer s e).val t ≠ a := by cases s; exact n.1;exact n.2
    exact g t a last high (diff hd he use ne) e he n
  have rule (d : Pair E) (hd : d ∈ S) (s : Bool) (n : (layer s d).val v ≠ a) :
      ∃ w, c.R w = west (c.R v) ∧ (layer s d).val w = a := by
    let P := layer s d
    let w := P.val.symm a
    have eq : P.val w = a := P.val.apply_symm_apply _
    have h := behind (c.near _ _ (P.property w))
    rw [eq,k.base] at h
    refine ⟨w,?_,eq⟩
    rcases h with h|h|h
    · exact (n ((congrArg P.val (c.ri h).symm).trans eq)).elim
    · exact h
    exact (ht ⟨w,h,d,hd,s,eq⟩).elim
  obtain ⟨d,hd,s,single⟩ := some_single k.varies (g _ _ k.last k.high k.varies)
  obtain ⟨w,hw,_⟩ := rule d hd s (fun e => k.ne (e.symm.trans single.1))
  refine .inl ⟨w,hw,fun e he p n => ?_⟩
  obtain ⟨w',hw',eq⟩ := rule e he p n
  rw [c.ri (hw.trans hw'.symm),eq]

variable [Fintype I]
theorem Below.single (h : Below c S v a t) (k : Rim c S v a b) (g : Covered c S)
    (hd : d ∈ S) (p : Single s d v b) : Single s d t a := by
  have n : (layer (!s) d).val t ≠ a := fun e =>
    h.ne ((layer (!s) d).val.injective (e.trans (k.occupy g hd p).symm))
  exact ⟨by simpa using used (h.hit _ hd) n,n⟩

def Both (S : Finset (Pair E)) (v b : I) := ∀ s, ∃ d ∈ S, Single s d v b

theorem Below.active (h : Below c S v a t) (k : Rim c S v a b) (g : Covered c S)
    (m : Both S v b) : (∃ f, Rim c S t f a) ∧ Both S t a := by
  have all : Both S t a := by
    intro s
    obtain ⟨d,hd,p⟩ := m s
    exact ⟨d,hd,h.single k g hd p⟩
  obtain ⟨d,hd,p⟩ := all false
  obtain ⟨e,he,q⟩ := all true
  exact ⟨locate (h.last k) (h.north k) (diff hd he (s := false) p.1 q.2),all⟩

assert_kernel_only Rim.alternative
assert_kernel_only Below.single
assert_kernel_only Below.active
end
end TetraStereo.Clar.XYZ
