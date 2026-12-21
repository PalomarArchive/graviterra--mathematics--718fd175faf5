module

public import TetraStereo.Combinatorics.UniversalMolClarWeights

@[expose] public section

/-! # Integrating an integer circulation on the honeycomb

Extend the edge values to the whole lattice by zero. Horizontal
prefix sums integrate one difference equation. The row and column
identities make the error in the second equation constant on rows,
where it vanishes far to the left. The no-hole condition enters
only when the other cells are collapsed to a single exterior face.
-/
namespace TetraStereo.Clar.Hex
open Finset _root_.TetraStereo.Clar.Dual
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {a : Chart E}
    {B : Finset Point} {v : Edge E → ℤ}

def height (a : Chart E) (v : Edge E → ℤ) (p : Point) :=
  ∑ e, if (a.R (R e)).1 ≤ p.1 ∧ (a.R (R e)).2 = p.2 ∧
    a.L (L e) = north (a.R (R e)) then v e else 0

theorem horizontal (a : Chart E) (v : Edge E → ℤ) (p : Point) :
    height a v p - height a v (west p) = entry a v p (north p) := by
  simp only [height,entry,← sum_sub_distrib,west]
  apply sum_congr rfl
  intro e _
  by_cases h : a.R (R e) = p
  · simp [h,show ¬p.1 ≤ p.1 - 1 by omega]
  · rw [ite_eq_right (show ¬(a.R (R e) = p ∧ a.L (L e) = north p) from fun t => h t.1)]
    apply sub_eq_zero.mpr
    have eq : (a.R (R e)).1 ≤ p.1 ∧ (a.R (R e)).2 = p.2 ∧ a.L (L e) = north (a.R (R e)) ↔
        (a.R (R e)).1 ≤ p.1 - 1 ∧ (a.R (R e)).2 = p.2 ∧
          a.L (L e) = north (a.R (R e)) := by
      constructor
      · rintro ⟨lt,hh,ne⟩
        have neq : (a.R (R e)).1 ≠ p.1 := fun x => h (Prod.ext x hh)
        exact ⟨by omega,hh,ne⟩
      · rintro ⟨lt,hh,ne⟩
        exact ⟨by omega,hh,ne⟩
    exact if_congr eq rfl rfl

omit [Fintype I] in
theorem vanishing (f : Point → ℤ) (same : ∀ p, f p = f (west p))
    (N : ℤ) (low : ∀ p, p.1 ≤ N → f p = 0) (p : Point) : f p = 0 := by
  have steps (n : ℕ) : f p = f (p.1 - (n : ℤ),p.2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih,same (p.1 - (n : ℤ),p.2)]
      simp [west,sub_add_eq_sub_sub]
  rw [steps (p.1 - N).toNat]
  apply low
  dsimp
  omega

theorem vertical (a : Chart E) (h : Regular v 0) (p : Point) :
    height a v (south p) - height a v p = entry a v p (east p) := by
  let f (r : Point) := height a v (south r) - height a v r - entry a v r (east r)
  have step (r : Point) : f r = f (west r) := by
    have t := horizontal a v r
    have u := horizontal a v (south r)
    have y := zero_row a h r
    have z := zero_col a h r
    rw [ws,ns] at u
    simp only [f,ew]
    omega
  obtain ⟨N,hN⟩ : ∃ N : ℤ, ∀ i, N < (a.R i).1 := by
    by_cases g : (univ : Finset I).Nonempty
    · obtain ⟨i,_,mi⟩ := univ.exists_min_image (fun j => (a.R j).1) g
      exact ⟨(a.R i).1 - 1,fun j => by have := mi j (mem_univ _); omega⟩
    · exact ⟨0,fun i => (g ⟨i,mem_univ _⟩).elim⟩
  have base (r : Point) (hr : r.1 ≤ N) : height a v r = 0 := by
    apply sum_eq_zero
    intro e _
    exact ite_eq_right (fun t => (hN (R e)).not_ge (t.1.trans hr))
  have far (r : Point) (hr : r.1 ≤ N) : f r = 0 := by
    have z : entry a v r (east r) = 0 := by
      apply sum_eq_zero
      intro e _
      exact ite_eq_right (fun t => (hN (R e)).not_ge (by rwa [t.1]))
    simp only [f,base r hr,base (south r) hr,z,sub_self]
  exact sub_eq_zero.mp (vanishing f step N far p)

theorem increments (a : Chart E) (h : Regular v 0) {r l : Point} (n : Neighbor l r) :
    height a v (start r l) - height a v (finish r l) = entry a v r l := by
  rcases around n with rfl|rfl|rfl
  · rw [start₀,finish₀]
    have := vertical a h l
    have z := zero_row a h l
    have y := horizontal a v l
    omega
  · rw [start₁,finish₁,vertical _ h]
  · rw [start₂,finish₂,horizontal]

omit [Fintype I] in
theorem outside (B : Finset Point) : ∃ p : Point, p ∉ B := by
  by_cases h : B.Nonempty
  · obtain ⟨r,_,m⟩ := B.exists_min_image Prod.fst h
    exact ⟨west r,fun t => by have e := m _ t; simp [west] at e⟩
  · exact ⟨(0,0),fun t => h ⟨_,t⟩⟩

theorem integrate (G : Solid a B) (h : Regular v 0) :
    ∃ u : Face B → ℤ, u none = 0 ∧ ∀ e, drop (net a B) u e = v e := by
  obtain ⟨w,hw⟩ := outside B
  have constant := G.exterior (height a v) fun r l n s t =>
    sub_eq_zero.mp ((increments a h n).trans (absent G _ n s t))
  let u : Face B → ℤ := fun f => f.elim 0 (fun p => height a v p - height a v w)
  have read (p : Point) : u (face B p) = height a v p - height a v w := by
    by_cases hp : p ∈ B
    · simp [face,u,hp]
    · simp [face,u,hp,constant p w hp hw]
  refine ⟨u,rfl,fun e => ?_⟩
  simp only [drop,net,read,sub_sub_sub_cancel_right]
  rw [increments a h (a.near (R e) (L e) e.property),edge_value]

assert_kernel_only horizontal
assert_kernel_only vertical
assert_kernel_only integrate
end
end TetraStereo.Clar.Hex
