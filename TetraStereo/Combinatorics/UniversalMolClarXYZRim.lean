module

public import TetraStereo.Combinatorics.UniversalMolClarXYZColor

@[expose] public section

/-! # The varying north edges on the rightmost variable line -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
open Oblique
variable {I : Type*} {E : I → I → Prop} {c : Chart E} {S : Finset (Pair E)}
  {v u t a b : I} {d e : Pair E}

abbrev changes (S : Finset (Pair E)) := Varies combined S
def Last (c : Chart E) (S : Finset (Pair E)) (v : I) :=
  ∀ i j, changes S i j → (c.R i).1 ≤ (c.R v).1

structure Rim (c : Chart E) (S : Finset (Pair E)) (v a b : I) : Prop where
  last : Last c S v
  base : c.L a = c.R v
  high : c.L b = north (c.R v)
  varies : changes S v b

structure Top (c : Chart E) (S : Finset (Pair E)) (v u a b : I) : Prop extends Rim c S v a b where
  west : c.R u = Hex.west (north (c.R v))
  corner : Corner (changes S) v u a b

def Empty (d : Pair E) (v b : I) := d.1.val v ≠ b ∧ d.2.val v ≠ b
def Full (d : Pair E) (v b : I) := d.1.val v = b ∧ d.2.val v = b
def layer (s : Bool) (d : Pair E) := if s then d.2 else d.1
def Single (s : Bool) (d : Pair E) (v b : I) :=
  (layer s d).val v = b ∧ (layer (!s) d).val v ≠ b

def Covered (c : Chart E) (S : Finset (Pair E)) :=
  ∀ v b, Last c S v → c.L b = north (c.R v) → changes S v b →
    ∀ d ∈ S, ¬Empty d v b

theorem use_eq {s : Bool} (h : ¬changes S v b) (hd : d ∈ S) (he : e ∈ S) :
    (layer s d).val v = b ↔ (layer s e).val v = b := by
  have k := project (show combined d v b = combined e v b from
    of_not_not (fun n => h ⟨d,hd,e,he,n⟩))
  have l : mult (layer s d) v b = mult (layer s e) v b := by
    cases s; exact k.1; exact k.2
  unfold mult at l
  split_ifs at l <;> simp_all [eq_comm]

theorem used {s : Bool} (h : ¬Empty d v b) (n : (layer s d).val v ≠ b) :
    (layer (!s) d).val v = b := by
  cases s
  · exact by_contra fun t => h ⟨n,t⟩
  exact by_contra fun t => h ⟨t,n⟩

theorem Rim.colored (k : Rim c S v a b) :
    left c a = Trio.tip (right c v) ∧ left c b = right c v := by
  simp [left,k.base,k.high,sn,paint_s,right]

theorem Rim.cross (k : Rim c S v a b) : right c v ≠ left c a := by
  rw [k.colored.1]
  exact (show ∀ q, q ≠ Trio.tip q by decide +kernel) _

theorem Rim.ne (k : Rim c S v a b) : a ≠ b := fun e =>
  k.cross (k.colored.2.symm.trans (congrArg _ e.symm))

theorem Top.match (k : Top c S v u a b) : right c u = left c a := by
  have aux : ∀ q, Trio.next (Trio.next q) = Trio.tip q := by decide +kernel
  rw [right,k.west,paint_w,paint_n,aux,k.colored.1,right]

variable [Fintype I]

theorem top (c : Chart E) (big : 1 < S.card) : ∃ v u a b, Top c S v u a b := by
  obtain ⟨v,u,a,b,k,x,_,y,l,h,m⟩ := boundary c both big
  exact ⟨v,u,a,b,⟨⟨m,l,h,x⟩,y,k⟩⟩

theorem Last.pos (m : Last c S v) (h : changes S v a) :
    c.L a = c.R v ∨ c.L a = north (c.R v) := by
  rcases around (c.near v a (h.edge both.valid)) with e|e|e
  · exact .inl e
  · obtain ⟨p,f,g⟩ := h.col both
    have m₁ := m _ _ g
    have m₂ := c.near p a (g.edge both.valid)
    rw [e] at m₂
    unfold Neighbor east at m₂
    exact (f (c.ri (Prod.ext (by omega) (by omega)))).elim
  exact .inr e

theorem locate (m : Last c S v) (h : c.L b = north (c.R v))
    (x : changes S v b) : ∃ a, Rim c S v a b := by
  obtain ⟨a,n,t⟩ := x.row both
  refine ⟨a,m,?_,h,x⟩
  exact (m.pos t).resolve_right (fun f => n (c.li (f.trans h.symm)))

theorem Rim.row (k : Rim c S v a b) (g : changes S v t) : t = a ∨ t = b :=
  (k.last.pos g).imp (fun e => c.li (e.trans k.base.symm)) (fun e => c.li (e.trans k.high.symm))

assert_kernel_only top
assert_kernel_only locate
assert_kernel_only Rim.row
end
end TetraStereo.Clar.XYZ
