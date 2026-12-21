module

public import TetraStereo.Combinatorics.UniversalMolClarOrthogonal

@[expose] public section

/-! # The Clar readout law

The general corollary states the graph hypothesis explicitly.
The two numerical theorems prove their own graph bounds.
-/
namespace TetraStereo.Clar
open Finset Equiv MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {n : ℕ}

/-- The first condition fixes the observable upper bound, the second
attains it with mutually orthogonal rays of the allowed span. -/
def Sharp (E : I → I → Prop) (n : ℕ) :=
  Physical E n ∧ ∃ S : Finset (Poly (Sites I)), S.card = 2^n ∧
    (∀ r ∈ S, Thin r ∧ r ≠ 0 ∧ Nonempty (Expansion E r)) ∧
    ∀ r ∈ S, ∀ t ∈ S, BornEq r t ∧ (r ≠ t → traceZ (r * bar t) = 0)

theorem sharp [Nonempty I] (c : Chart E) (lo : Pack E n) (hi : ∀ m, Pack E m → m ≤ n) :
    Sharp E n := by
  have cap := capacity c lo hi
  refine ⟨cap.physical,?_⟩
  obtain ⟨x,s,h,mem,eq⟩ := cap.2
  have hpos : 0 < s.card := h.symm ▸ pow_pos (by decide : (0:ℕ) < 2) n
  obtain ⟨p,hp⟩ := card_pos.mp hpos
  obtain ⟨bp,tp,⟨a⟩⟩ := mem p hp
  obtain ⟨k,split⟩ := split_exists bp
  obtain ⟨t,card,spec⟩ := xz_fiber (point_grid x) tp split
  have le : s ⊆ t := fun g hg => (spec g).mpr
    ⟨(mem _ hg).1,(mem _ hg).2.1,eq _ hg _ hp⟩
  have kn := hi k (a.packing c tp split)
  have ke : 2^k = (2:ℕ)^n :=
    Nat.le_antisymm (Nat.pow_le_pow_right (by decide) kn)
      (by rw [← h,← card]; exact card_le_card le)
  obtain ⟨S,size,rest⟩ := orthogonal_realization c a tp split
  exact ⟨S,size.trans ke,rest⟩

def ClarNumber (E : I → I → Prop) (n : ℕ) :=
  Sextets E n ∧ ∀ k, Sextets E k → k ≤ n

/-- Graph input for solid hexagonal systems. The two concrete patches
use independent upper certificates. -/
def SextetBound (E : I → I → Prop) :=
  ∀ m, Pack E m → ∃ k, Sextets E k ∧ m ≤ k

theorem clar_law [Nonempty I] (c : Chart E) (g : SextetBound E)
    (cl : ClarNumber E n) : Sharp E n := by
  refine sharp c cl.1.pack ?_
  intro m h
  obtain ⟨k,s,le⟩ := g m h
  exact le.trans (cl.2 k s)

theorem benzo : ClarNumber Patch28.G.edge 4 ∧ Sharp Patch28.G.edge 4 :=
  ⟨Patch28.clar,sharp Patch28.chart Patch28.lower.pack Patch28.upper⟩

theorem fifty : ClarNumber Patch50.G.edge 7 ∧ Sharp Patch50.G.edge 7 :=
  ⟨Patch50.clar,sharp Patch50.chart Patch50.lower.pack Patch50.upper⟩

namespace Circle
def asPerm (p : Row) (h : Valid p) : Perm Site := Equiv.ofBijective p h.1
def line (u : ℂ) : Poly (Sites Site) :=
  dimer (asPerm P valid.1) + C u *
    (dimer (asPerm Q valid.2.1) + C (-1) * dimer (asPerm R valid.2.2))

theorem line_thin (u : ℂ) : Thin (line u) := by
  intro i
  apply (degreeOf_add_le ..).trans
  refine max_le (thin_dimer _ i) ((degreeOf_C_mul_le ..).trans ?_)
  exact (degreeOf_add_le ..).trans (max_le (thin_dimer _ i)
    ((degreeOf_C_mul_le ..).trans (thin_dimer _ i)))

theorem line_space (u : ℂ) : Nonempty (Expansion Patch50.G.edge (line u)) := by
  have v (p : Row) (h : Valid p) : BondSpace Patch50.G.edge (dimer (asPerm p h)) :=
    .atom ⟨asPerm p h,h.2,rfl⟩
  exact BondSpace.expansion (.add (v P valid.1) (.scale u
    (.add (v Q valid.2.1) (.scale _ (v R valid.2.2)))))

theorem line_eval (u : ℂ) (z : Clar.Bits Site) :
    eval (pt z) (line u) = amp u (z ∘ Sum.inl) (z ∘ Sum.inr) := by
  have e (p : Row) (h : Valid p) : eval (pt z) (dimer (asPerm p h)) =
      term (z ∘ Sum.inl) (z ∘ Sum.inr) p := by
    rw [eval_dimer,term]
    have he : fits (asPerm p h) z ↔ Fits (z ∘ Sum.inl) (z ∘ Sum.inr) p := Iff.rfl
    split_ifs <;> simp_all
  simp only [line,map_add,map_mul,eval_C,e,amp,neg_mul,one_mul,sub_eq_add_neg]

theorem line_anchor (u : ℂ) : Based (pt (fun _ => false)) (line u) := by
  unfold Based
  rw [line_eval]
  exact anchor u

theorem line_unique (u v c : ℂ) (h : line u = C c * line v) : u = v := by
  apply distinct_rays u v c
  intro z w
  have e := congrArg (eval (pt (Sum.elim z w))) h
  rw [map_mul,eval_C,line_eval,line_eval] at e
  exact e

theorem one_axis (u : ℂ) (hu : u * conj u = 1) (z : Clar.Bits Site) :
    prob (line u) [] (pt z) = prob (line 1) [] (pt z) := by
  have e (w : Clar.Bits Site) : Complex.normSq (eval (pt w) (line u)) =
      Complex.normSq (eval (pt w) (line 1)) := by
    rw [line_eval,line_eval]
    exact square_eq.mp (same_data hu _ _)
  have he : total (line u) = total (line 1) := sum_congr rfl fun w _ => e w
  simp only [prob,minus,he,e]

end Circle

/-- A single graph, two protocols. The first bound includes all ambient
pure rivals. The circle is inside the span of just three matchings. -/
theorem contrast :
    (ClarNumber Patch50.G.edge 7 ∧ Sharp Patch50.G.edge 7) ∧
    (∀ u : ℂ, Thin (Circle.line u) ∧ Circle.line u ≠ 0 ∧
      Nonempty (Expansion Patch50.G.edge (Circle.line u))) ∧
    (∀ u : ℂ, u * conj u = 1 → ∀ z : Bits Circle.Site,
      prob (Circle.line u) [] (pt z) = prob (Circle.line 1) [] (pt z)) ∧
    (∀ u v c : ℂ, Circle.line u = C c * Circle.line v → u = v) :=
  ⟨fifty,fun u => ⟨Circle.line_thin u,(Circle.line_anchor u).ne,Circle.line_space u⟩,
    Circle.one_axis,Circle.line_unique⟩

assert_kernel_only sharp
assert_kernel_only clar_law
assert_kernel_only benzo
assert_kernel_only fifty
assert_kernel_only contrast
end
end TetraStereo.Clar
