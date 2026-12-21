module

public import TetraStereo.Combinatorics.UniversalMolClarXYZRim

@[expose] public section

/-! # On every single tag the other layer takes the neighboring edge -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → I → Prop} {c : Chart E} {S : Finset (Pair E)}
  {v u a b : I} {d e : Pair E} {s : Bool}

theorem diff {i j : I} (hd : d ∈ S) (he : e ∈ S)
    (h : (layer s d).val i = j) (k : (layer s e).val i ≠ j) : changes S i j :=
  by_contra fun n => k ((use_eq n hd he).mp h)

theorem exists_other (k : changes S v b) (w : ∀ e ∈ S, ¬Empty e v b)
    (p : Single s d v b) : ∃ e ∈ S, (layer (!s) e).val v = b := by
  by_contra! h
  have r (e) (he : e ∈ S) : (layer s e).val v = b := by
    simpa using used (w _ he) (h e he)
  have eq (e) (he : e ∈ S) : combined e v b = combined d v b := by
    rw [combined_eq,combined_eq]
    have l := r e he
    have m := h e he
    have a := p.1
    have g := p.2
    cases s <;> simp [layer] at l m a g <;> simp [tag,uses,l,a,Ne.symm m,Ne.symm g]
  obtain ⟨f,hf,g,hg,n⟩ := k
  exact n ((eq f hf).trans (eq g hg).symm)

theorem some_single (k : changes S v b) (w : ∀ e ∈ S, ¬Empty e v b) :
    ∃ d ∈ S, ∃ s, Single s d v b := by
  by_contra! n
  have eq (e) (he : e ∈ S) : combined e v b = 3 := by
    have z := w e he
    have l := n e he true
    have r := n e he false
    unfold Empty at z
    unfold Single layer at l r
    simp at z l r
    have a : e.1.val v = b := by_contra fun h => h (l (z h))
    simp [combined,mult,a,r a]
  obtain ⟨f,hf,g,hg,t⟩ := k
  exact t ((eq f hf).trans (eq g hg).symm)

theorem Single.ne (h : Single s d v b) : ¬Full d v b := by
  rintro ⟨f,g⟩
  cases s
  · exact h.2 g
  exact h.2 f

variable [Fintype I]

theorem Rim.occupy (k : Rim c S v a b) (g : Covered c S) (hd : d ∈ S)
    (p : Single s d v b) : (layer (!s) d).val v = a := by
  obtain ⟨e,he,q⟩ := exists_other k.varies (g v b k.last k.high k.varies) p
  exact (k.row (diff hd he rfl (fun t => p.2 (t.symm.trans q)))).resolve_right p.2

omit [Fintype I] in
theorem Top.occupy_b (k : Top c S v u a b) (g : Covered c S) (hd : d ∈ S)
    (p : Single s d v b) : (layer (!s) d).val u = b := by
  obtain ⟨e,he,q⟩ := exists_other k.varies (g v b k.last k.high k.varies) p
  let R := (layer (!s) d).val
  have h : R (R.symm b) = b := R.apply_symm_apply b
  have n : R.symm b ≠ v := by intro t; exact p.2 (t ▸ h)
  have r := k.corner.col _ (diff hd he (s := !s) h (fun m =>
    n ((layer (!s) e).val.injective (m.trans q.symm))))
  rw [←r.resolve_left n]
  exact h

theorem fixed_at (m : Last c S v) (h : c.L b = north (c.R v)) (hd : d ∈ S) (he : e ∈ S)
    (nd : (layer s d).val v ≠ b) (ne : (layer s e).val v ≠ b) :
    (layer s d).val v = (layer s e).val v := by
  by_contra f
  have x := (m.pos (diff hd he (s := s) rfl (Ne.symm f))).resolve_right
    (fun q => nd (c.li (q.trans h.symm)))
  have y := (m.pos (diff he hd (s := s) rfl f)).resolve_right (fun q => ne (c.li (q.trans h.symm)))
  exact f (c.li (x.trans y.symm))

assert_kernel_only some_single
assert_kernel_only Rim.occupy
assert_kernel_only Top.occupy_b
assert_kernel_only fixed_at
end
end TetraStereo.Clar.XYZ
