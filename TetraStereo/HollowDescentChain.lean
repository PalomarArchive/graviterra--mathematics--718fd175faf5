module

public import TetraStereo.HollowDescentGeometry
public import TetraStereo.HollowDiameterSplit

@[expose] public section

/-!
# Constructing an entire longest-chord flag from a convex body

Crucially the projected bodies are never assumed hollow. Adapted coordinates
exist at each step by compactness, the primitive-vector reduction and the
change-of-variables formula for a unimodular transformation.
-/

open Set MeasureTheory
open scoped Pointwise

namespace Hollow.Integral.Descent
open Diameter

variable {d n m : ℕ} {P : Set (Space d)} {Q : Set (Space n)} {R : Set (Space m)}

/-- An image by a linear map taking the full lattice onto the target lattice. -/
def Image (P : Set (Space d)) (Q : Set (Space n)) : Prop :=
  ∃ g : Space d →ₗ[ℝ] Space n, g '' P = Q ∧ g '' Lattice d = Lattice n

theorem Image.self (P : Set (Space d)) : Image P P :=
  ⟨LinearMap.id,image_id _,image_id _⟩

theorem Image.trans (a : Image P Q) (b : Image Q R) : Image P R := by
  obtain ⟨f,hf,fl⟩ := a
  obtain ⟨g,hg,gl⟩ := b
  refine ⟨g.comp f,?_,?_⟩
  · rw [← hg,← hf,image_image]
    rfl
  rw [← gl,← fl,image_image]
  rfl

theorem Chart.image {L : ℝ} (c : Chart P Q L) : Image P Q := by
  refine ⟨(LinearMap.fst ℝ (Space n) ℝ).comp c.e.toLinearEquiv.toLinearMap,?_,?_⟩
  · have a := c.base
    rw [image_image] at a
    exact a
  have b : Prod.fst '' (c.e '' Lattice d) = Lattice n := by
    rw [c.grid]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact hx.1
    exact fun x hx => ⟨(x,0),⟨hx,0,by simp⟩,rfl⟩
  rw [image_image] at b
  exact b

/-- Full-dimensional body with an attained positive longest chord. -/
structure Body (P : Set (Space d)) (L : ℝ) : Prop where
  compact : IsCompact P
  convex : Convex ℝ P
  full : (interior P).Nonempty
  positive : 0 < L
  bound : Bound P L
  chord : ∃ v ∈ Lattice d, v ≠ 0 ∧ L • v ∈ P - P

theorem Body.exists_length (hd : 0 < d) (hk : IsCompact P) (cv : Convex ℝ P)
    (full : (interior P).Nonempty) : ∃ L : ℝ, Body P L := by
  obtain ⟨l,hl,b,v,hv,ch⟩ := peak hd hk full
  exact ⟨l,hk,cv,full,hl,b,v,hv.1,hv.2.1,ch⟩

theorem Body.step {P : Set (Space (n+1))} {L : ℝ} (h : Body P L) (hn : 0 < n) :
    ∃ Q : Set (Space n), Nonempty (Chart P Q L) ∧ ∃ l : ℝ, Body Q l := by
  obtain ⟨v,hv,nz,ch⟩ := h.chord
  obtain ⟨f,hf,hz⟩ := adapt (primitive h.bound h.positive hv nz ch) 0
  let a := adapted f
  have av : a v = (0,1) := by
    apply (join n).injective
    rw [show join n (a v) = f v by simp [a,adapted],hz]
    ext i
    cases i using Fin.cases <;> simp [join_zero,join_succ]
  let Q := Prod.fst '' (a '' P)
  have cv : Convex ℝ Q :=
    (h.convex.linear_image a.toLinearMap).linear_image (LinearMap.fst ℝ _ _)
  have hk : IsCompact Q :=
    (h.compact.image a.toContinuousLinearEquiv.continuous).image continuous_fst
  have hi : (interior Q).Nonempty := by
    have x : (interior (a '' P)).Nonempty := by
      rw [← adapted_interior]
      exact h.full.image _
    exact (x.image Prod.fst).mono (isOpenMap_fst.image_interior_subset _)
  refine ⟨Q,⟨a.toContinuousLinearEquiv,adapted_lattice hf,rfl,
    congrArg ENNReal.toReal (adapted_mass hf P),?_⟩,Body.exists_length hn hk cv hi⟩
  obtain ⟨x,hx,y,hy,eq⟩ := ch
  change x-y = L • v at eq
  have ez : a x - a y = (0,L) := by rw [← map_sub,eq,map_smul,av];simp
  change (Chord.level (a '' P) L).Nonempty
  refine ⟨(a y).1,(a y).2,mem_image_of_mem _ hy,x,hx,?_⟩
  rw [sub_eq_iff_eq_add.mp ez]
  exact Prod.ext (zero_add _) (add_comm _ _)

structure Chain (P : Set (Space d)) (K : ∀ i, Set (Space i)) (J : ℕ → ℝ) : Prop where
  top : K d = P
  image : ∀ i, 3 ≤ i → i ≤ d → Image P (K i)
  body : ∀ i, 3 ≤ i → i ≤ d → Body (K i) (J i)
  split : ∀ i, 4 ≤ i → i ≤ d → Nonempty (Chart (K i) (K (i-1)) (J i))

theorem chain (hd : 3 ≤ d) (hk : IsCompact P) (cv : Convex ℝ P)
    (full : (interior P).Nonempty) :
    ∃ (K : ∀ i, Set (Space i)) (J : ℕ → ℝ), Chain P K J := by
  induction d,hd using Nat.le_induction with
  | base =>
    obtain ⟨l,b⟩ := Body.exists_length (by decide) hk cv full
    let K := Function.update (fun i : ℕ => (∅ : Set (Space i))) 3 P
    have e : K 3 = P := Function.update_self _ _ _
    refine ⟨K,fun _ => l,e,?_,?_,?_⟩
    · intro i hi li
      rw [show i = 3 by omega,e]
      exact Image.self _
    · intro i hi li
      rw [show i = 3 by omega,e]
      exact b
    intro i hi li
    omega
  | succ n hn ih =>
    obtain ⟨l,b⟩ := Body.exists_length (by omega) hk cv full
    obtain ⟨Q,⟨c⟩,u,g⟩ := b.step (by omega)
    obtain ⟨K,J,t⟩ := ih g.compact g.convex g.full
    refine ⟨Function.update K (n+1) P,Function.update J (n+1) l,Function.update_self _ _ _,
      ?_,?_,?_⟩
    · intro i hi li
      rcases eq_or_lt_of_le li with e | lt
      · rw [e,Function.update_self]
        exact Image.self _
      rw [Function.update_of_ne lt.ne]
      exact c.image.trans (t.image i hi (by omega))
    · intro i hi li
      rcases eq_or_lt_of_le li with e | lt
      · rw [e,Function.update_self,Function.update_self]
        exact b
      rw [Function.update_of_ne lt.ne,Function.update_of_ne lt.ne]
      exact t.body i hi (by omega)
    intro i hi li
    rw [Function.update_of_ne (show i-1 ≠ n+1 by omega)]
    rcases eq_or_lt_of_le li with e | lt
    · rw [e,Nat.add_sub_cancel,Function.update_self,Function.update_self,t.top]
      exact ⟨c⟩
    rw [Function.update_of_ne lt.ne,Function.update_of_ne lt.ne]
    exact t.split i hi (by omega)

theorem Chain.charts {K : ∀ i, Set (Space i)} {J : ℕ → ℝ} (h : Chain P K J)
    (hol : Disjoint (Lattice d) (interior P)) : Charts d K J :=
  ⟨by rw [h.top]; exact hol,fun i hi l => (h.body i (by omega) l).positive,
    fun i hi l => (h.body i (by omega) l).compact,
    fun i hi l => (h.body i (by omega) l).convex,
    fun i hi l => (h.body i (by omega) l).full,
    fun i hi l => (h.body i (by omega) l).bound,h.split,
    fun i hi l => (h.body i hi l.le).chord⟩

end Hollow.Integral.Descent
assert_kernel_only Hollow.Integral.Descent.Image.self
#print axioms Hollow.Integral.Descent.Image.self
assert_kernel_only Hollow.Integral.Descent.Image.trans
#print axioms Hollow.Integral.Descent.Image.trans
assert_kernel_only Hollow.Integral.Descent.Chart.image
#print axioms Hollow.Integral.Descent.Chart.image
assert_kernel_only Hollow.Integral.Descent.Body.exists_length
#print axioms Hollow.Integral.Descent.Body.exists_length
assert_kernel_only Hollow.Integral.Descent.Body.step
#print axioms Hollow.Integral.Descent.Body.step
assert_kernel_only Hollow.Integral.Descent.chain
#print axioms Hollow.Integral.Descent.chain
assert_kernel_only Hollow.Integral.Descent.Chain.charts
#print axioms Hollow.Integral.Descent.Chain.charts
