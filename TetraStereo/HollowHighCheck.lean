module

public import TetraStereo.HollowHighCheckPlanar
public import TetraStereo.HollowHighCheckSize

@[expose] public section

/-!
# Wide sections for every marked quotient of rank at least two

This geometric theorem constructs a flag of actual images and uses
a single scale at rank three. The hypotheses for lower-dimensional
images are exactly the squared thresholds from the marked volume lift.
-/

open Set MeasureTheory
namespace Hollow.HighCheck
open Diameter Hollow.Integral.Descent

variable {d G : ℕ} {D : ℝ} {P : Set (Space d)}
    {K : ∀ i, Set (Space i)} {J : ℕ → ℝ}

theorem tail (c : Hollow.Integral.Descent.Chain P K J) (hol : Disjoint (Lattice d) (interior P))
    (g : 6 ≤ G) (gd : (G:ℝ) ≤ D) (dg : 3*D ≤ (G:ℝ)^2)
    (size : ∀ i, 3 ≤ i → i ≤ d → Floor G D i (volume.real (K i)))
    (n : ℕ) (le : n+4 ≤ d) :
    ∃ t : ℝ, Available (Lattice (n+4)) (K (n+4)) t ∧ 1-t < 2/((budget n:ℝ)*D) := by
  have gl : (6:ℝ) ≤ G := by exact_mod_cast g
  have dl : 6 ≤ D := gl.trans gd
  have dp : 0 < D := by linarith
  have bp : (400:ℝ) ≤ budget n := by
    have p : 0 < 2^n := by positivity
    exact_mod_cast (show 400 ≤ budget n by unfold budget; omega)
  have p : 1 ≤ (budget n:ℝ)*D := by
    linarith only [mul_le_mul bp dl (by norm_num) (by linarith)]
  have pr : 0 < (budget n:ℝ)*D := by linarith
  rcases eq_or_lt_of_le le with e | l
  · rw [e,c.top]
    exact ⟨1,Available.unit hol,by rw [sub_self]; positivity⟩
  obtain ⟨t,ht,bt⟩ := tail c hol g gd dg size (n+1) (by omega)
  rw [show n+1+4=n+5 by omega] at ht
  rw [budget_succ,Nat.cast_mul,Nat.cast_ofNat,
    show 2/(2*(budget n:ℝ)*D) = 1/((budget n:ℝ)*D) by field_simp] at bt
  have h := (c.charts hol).projections
  have lo := diameter g gd (show 1 ≤ n+5 by omega) (h.pos _ (by omega) l)
    (h.diameter _ (by omega) l) (size _ (by omega) l) (later_size g dg n)
  have inv := one_div_le_one_div_of_le pr lo
  have a : 0 < t-1/J (n+5) := by
    have q : 3 ≤ (budget n:ℝ)*D := by
      linarith only [mul_le_mul bp dl (by norm_num) (by linarith)]
    linarith only [bt,inv,one_div_le_one_div_of_le (by norm_num) q]
  refine ⟨_,h.contract (n+5) (by omega) l t ht _ a le_rfl,?_⟩
  rw [show 2/((budget n:ℝ)*D) = 2*(1/((budget n:ℝ)*D)) by ring]
  linarith only [bt,inv]
termination_by d-(n+4)
decreasing_by omega

theorem at_three (c : Hollow.Integral.Descent.Chain P K J) (hol : Disjoint (Lattice d) (interior P))
    (g : 6 ≤ G) (gd : (G:ℝ) ≤ D) (dg : 3*D ≤ (G:ℝ)^2)
    (size : ∀ i, 3 ≤ i → i ≤ d → Floor G D i (volume.real (K i)))
    (hd : 3 ≤ d) :
    Available (Lattice 3) (K 3) (1-1/(8*D)) := by
  have gl : (6:ℝ) ≤ G := by exact_mod_cast g
  have dp : 0 < D := by linarith
  have sp : 0 < 1-1/(8*D) := by field_simp; linarith
  rcases eq_or_lt_of_le hd with e | l
  · subst d
    rw [c.top]
    have b := c.body 3 le_rfl le_rfl
    rw [c.top] at b
    exact (Available.unit hol).shrink b.convex b.full sp
      (sub_le_self _ (by positivity))
  obtain ⟨t,ht,bt⟩ := tail c hol g gd dg size 0 l
  have h := (c.charts hol).projections
  have lo := diameter g gd (show 1 ≤ 4 by decide) (h.pos 4 le_rfl l)
    (h.diameter 4 le_rfl l) (size 4 (by decide) l) (fourth_size g dg)
  apply h.contract 4 le_rfl l t ht _ sp
  have inv := one_div_le_one_div_of_le (by positivity) lo
  have q : 2/((budget 0:ℝ)*D)+1/(17/2*D) ≤ 1/(8*D) := by
    norm_num [budget]
    field_simp
    norm_num
  linarith only [bt,inv,q]

theorem wide (hd : 2 ≤ d) (hk : IsCompact P) (cv : Convex ℝ P)
    (full : (interior P).Nonempty) (hol : Disjoint (Lattice d) (interior P))
    (g : 6 ≤ G) (gd : (G:ℝ) ≤ D) (dg : 3*D ≤ (G:ℝ)^2)
    (w : WidthAt P (1+2/D))
    (lower : ∀ i, 2 ≤ i → i < d → ∀ Q : Set (Space i),
      Image P Q → Floor G D i (volume.real Q)) :
    (d.factorial : ℝ) * volume.real P * ((G:ℝ)^2)^d <
      (f G (d-1) : ℝ)^2 * D^(d-1) := by
  have gl : (6:ℝ) ≤ G := by exact_mod_cast g
  have dl : 6 ≤ D := gl.trans gd
  by_contra! e
  have top : Floor G D d (volume.real P) := e
  rcases eq_or_lt_of_le hd with de | l
  · subst d
    exact rank_two hk cv full hol dl w (pair g gd top)
  obtain ⟨K,J,c⟩ := Hollow.Integral.Descent.chain l hk cv full
  have size : ∀ i, 3 ≤ i → i ≤ d → Floor G D i (volume.real (K i)) := by
    intro i hi li
    rcases eq_or_lt_of_le li with eq | lt
    · subst i
      rw [c.top]
      exact top
    exact lower _ (by omega) lt _ (c.image _ hi li)
  have i3 := c.image 3 le_rfl l
  have b : ∀ S : Set (Space 2), Image (K 3) S → (D+1)^2 ≤ 2*D*volume.real S :=
    fun S hs => pair g gd (lower 2 le_rfl l S (i3.trans hs))
  obtain ⟨f,hf,fl⟩ := i3
  have ws := w.project f fl
  rw [hf] at ws
  obtain ⟨a,v⟩ := triple g gd dg (size 3 le_rfl l)
  exact rank_three (c.body 3 le_rfl l) dl ws a v b (at_three c hol g gd dg size l)

end Hollow.HighCheck
assert_kernel_only Hollow.HighCheck.tail
#print axioms Hollow.HighCheck.tail
assert_kernel_only Hollow.HighCheck.at_three
#print axioms Hollow.HighCheck.at_three
assert_kernel_only Hollow.HighCheck.wide
#print axioms Hollow.HighCheck.wide
