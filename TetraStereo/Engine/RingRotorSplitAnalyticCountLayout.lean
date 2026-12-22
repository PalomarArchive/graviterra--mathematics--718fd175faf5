module

public import TetraStereo.Engine.RingRotorSplitAnalyticCountJacobian

@[expose] public section

/-!
# The nonsingular square reading map

A layout assigns two independent coordinates to all but the final pair
and a common log multiplier to the two components of the final pair.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Inverse.Count
open Finset
open scoped Topology

variable {ι : Type*} [DecidableEq ι]

inductive Layout : List (Label ι) → Finset ι → Prop
  | last (p : Pair) (i : ι) : Layout [⟨p,i,i⟩] {i}
  | more (a : Label ι) {l : List (Label ι)} {s : Finset ι}
      (hi : a.i ∈ s) (hj : a.j ∈ s.erase a.i)
      (tail : Layout l ((s.erase a.i).erase a.j)) : Layout (a::l) s

theorem Layout.nonempty {l : List (Label ι)} {s : Finset ι} (h : Layout l s) : l ≠ [] := by
  cases h <;> simp

theorem Layout.card {l : List (Label ι)} {s : Finset ι} (h : Layout l s) :
    s.card = 2*(base l).length - 1 := by
  induction h with
  | last p i => simp [base]
  | more a hi hj tail ih =>
    rw [card_erase_of_mem hj,card_erase_of_mem hi] at ih
    have hp := List.length_pos_iff.mpr tail.nonempty
    simp only [base,List.length_map,List.length_cons] at ih ⊢
    omega

theorem Layout.kernel {l : List (Label ι)} {s : Finset ι} (h : Layout l s)
    (d : ι → ℝ) (hz : cross l d = 0) : ∀ i ∈ s, d i = 0 := by
  induction h with
  | last p i =>
    intro j hj
    rw [mem_singleton.mp hj]
    have hsum := sum_zero ⟨p,i,i⟩ [] d hz
    exact (mul_eq_zero.mp (show (p.u+p.v)*d i = 0 by rw [add_mul]; exact hsum)).resolve_left
      (_root_.add_pos p.hu p.hv).ne'
  | more a hi hj tail ih =>
    obtain ⟨h₁,h₂,h₃⟩ := head_zero a _ d tail.nonempty hz
    intro i hh
    by_cases he : i = a.i
    · exact he.symm ▸ h₁
    by_cases hf : i = a.j
    · exact hf.symm ▸ h₂
    exact ih h₃ i (mem_erase.mpr ⟨hf,mem_erase.mpr ⟨he,hh⟩⟩)

theorem layout_exists {m : List Pair} (hm : m ≠ []) {s : Finset ι}
    (hs : s.card = 2*m.length - 1) : ∃ l, base l = m ∧ Layout l s := by
  induction m generalizing s with
  | nil => contradiction
  | cons p m ih =>
    by_cases he : m = []
    · subst m
      obtain ⟨i,rfl⟩ := card_eq_one.mp (by simpa using hs : s.card = 1)
      exact ⟨[⟨p,i,i⟩],rfl,.last _ _⟩
    have hp := List.length_pos_iff.mpr he
    rw [List.length_cons] at hs
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (s.erase i).card by
      rw [card_erase_of_mem hi]; omega)
    obtain ⟨l,rfl,hl⟩ := ih he (s := (s.erase i).erase j) (by
      rw [card_erase_of_mem hj,card_erase_of_mem hi]; omega)
    exact ⟨⟨p,i,j⟩::l,rfl,.more _ hi hj hl⟩

variable {s : Finset ℝ}

def values (s : Finset ℝ) (l : List Pair) : s → ℝ := fun i => record l i.val

theorem Layout.nonsingular {l : List (Label s)} (h : Layout l univ)
    (hs : ∀ x ∈ s, 0 < x) :
    Function.Bijective (fderiv ℝ (readings l Subtype.val) 0) := by
  have hf : Function.Injective (fderiv ℝ (readings l Subtype.val) 0) := by
    apply jacobian (s := s) (l := l) (X := Subtype.val) (fun i => hs i.val i.property)
      (by simpa [base] using h.nonempty)
      (fun x hx => ⟨⟨x,hx⟩,rfl⟩) (by simpa using h.card)
    intro d hd
    funext i
    exact h.kernel d hd _ (mem_univ _)
  exact ⟨hf, LinearMap.surjective_of_injective
    (f := (fderiv ℝ (readings l Subtype.val) 0).toLinearMap) hf⟩

omit [DecidableEq ι] in
private theorem near_zero {l : List (Label ι)} [Fintype ι] {c : ℝ}
    (hc : ∀ p ∈ base l, p.v < c) : ∀ᶠ y in 𝓝 0, ∀ p ∈ move l y, p.v < c := by
  induction l with
  | nil => simp [move]
  | cons a l ih =>
    have ht := ih (fun p hp => hc p (List.mem_cons_of_mem _ hp))
    have hv : a.p.v < c := hc _ (List.mem_cons_self)
    have hcont : Continuous (fun y : ι → ℝ => (Label.move y a).v) := by
      unfold Label.move
      fun_prop
    have hu : (Label.move 0 a).v < c := by simpa [Label.move] using hv
    filter_upwards [ht,hcont.continuousAt.eventually (gt_mem_nhds hu)] with y hy hh
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact hh
    · exact hy p hp

/-- Every sufficiently small change of the full reading vector is realizable. -/
theorem attainable {m : List Pair} (hm : m ≠ []) (hs : ∀ x ∈ s, 0 < x)
    (hc : s.card = 2*m.length - 1) {c : ℝ} (hv : ∀ p ∈ m, p.v < c) :
    ∀ᶠ r in 𝓝 (values s m), ∃ n : List Pair, n.length = m.length ∧ values s n = r ∧ (∀ p ∈ n, p.v < c) := by
  obtain ⟨l,rfl,hl⟩ := layout_exists hm (s := (univ : Finset s)) (by simpa using hc)
  have he : values s (base l) = readings l Subtype.val 0 := by
    funext i
    simp [values,readings]
  rw [he]
  filter_upwards [locally_onto (fun i : s => hs i.val i.property) (hl.nonsingular hs).1
    _ (near_zero hv)] with r hr
  obtain ⟨y,hy⟩ := hr
  exact ⟨move l y,by simp [move,base],hy⟩

assert_kernel_only Layout.nonempty
assert_kernel_only Layout.card
assert_kernel_only Layout.kernel
assert_kernel_only layout_exists
assert_kernel_only Layout.nonsingular
assert_kernel_only attainable
end TetraStereo.Engine.RingSaddle.Inverse.Count
end
