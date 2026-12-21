module

public import TetraStereo.Combinatorics.UniversalMolClarLattice

@[expose] public section

/-! # Integral edge arrays and their image on the coordinate grid -/
namespace TetraStereo.Clar.Hex
open Finset Equiv _root_.TetraStereo.Clar.Dual
open scoped Classical
noncomputable section
variable {I : Type*} {E : I → I → Prop} {a : Chart E} {B : Finset Point}

def price (P : Perm I) (e : Edge E) : ℤ := if P (R e) = L e then 1 else 0
def chosen {P : Perm I} (hp : Allowed E P) (r : I) := edge r (P r) (hp r)
@[simp] theorem chosen_R {P : Perm I} (hp : Allowed E P) (r : I) : R (chosen hp r) = r := rfl
@[simp] theorem chosen_L {P : Perm I} (hp : Allowed E P) (r : I) : L (chosen hp r) = P r := rfl
theorem nonneg (P : Perm I) (e : Edge E) : 0 ≤ price P e := by
  unfold price; split <;> decide

variable [Fintype I]
def line (side : Edge E → I) (v : Edge E → ℤ) (r : I) :=
  ∑ e, if side e = r then v e else 0

def Regular (v : Edge E → ℤ) (w : ℤ) :=
  (∀ i, line R v i = w) ∧ ∀ j, line L v j = w

theorem priced {P : Perm I} (hp : Allowed E P) : Regular (price (E := E) P) 1 := by
  constructor
  · intro r
    rw [line,sum_eq_single_of_mem (chosen hp r) (mem_univ _)]
    · simp [price]
    · intro e _ ne
      by_cases h : R e = r
      · rw [ite_eq_left h,price,ite_eq_right]
        exact fun eq => ne (ext_edge h (by rw [← eq,h,chosen_L]))
      · exact ite_eq_right h
  · intro l
    rw [line,sum_eq_single_of_mem (chosen hp (P.symm l)) (mem_univ _)]
    · simp [price]
    · intro e _ ne
      by_cases h : L e = l
      · rw [ite_eq_left h,price,ite_eq_right]
        intro eq
        apply ne
        apply ext_edge
        · rw [chosen_R,← h,← eq,P.symm_apply_apply]
        · rw [h,chosen_L,P.apply_symm_apply]
      · exact ite_eq_right h

theorem line_sub (side : Edge E → I) (v w : Edge E → ℤ) (r : I) :
    line side (fun e => v e - w e) r = line side v r - line side w r := by
  simp only [line,← sum_sub_distrib]
  exact sum_congr rfl fun e _ => by split <;> simp

theorem Regular.sub {v w : Edge E → ℤ} {b d : ℤ}
    (p : Regular v b) (q : Regular w d) : Regular (fun e => v e - w e) (b-d) := by
  constructor
  · intro i; rw [line_sub,p.1,q.1]
  · intro i; rw [line_sub,p.2,q.2]

theorem unit_mass {A : Type*} [Fintype A] (v : A → ℤ) (nn : ∀ e, 0 ≤ v e)
    (one : ∑ e, v e = 1) :
    ∃ d, v d = 1 ∧ ∀ e, v e ≠ 0 → e = d := by
  obtain ⟨d,hd,vd⟩ := (sum_pos_iff_of_nonneg (fun i (_ : i ∈ univ) => nn i)).mp
    (show 0 < ∑ e, v e by omega)
  rw [← add_sum_erase _ _ hd] at one
  have n : 0 ≤ ∑ e ∈ univ.erase d, v e := sum_nonneg fun e _ => nn e
  have vr : ∑ e ∈ univ.erase d, v e = 0 := by omega
  refine ⟨d,by omega,?_⟩
  intro e ne
  by_contra h
  exact ne ((sum_eq_zero_iff_of_nonneg fun i _ => nn i).mp vr e (mem_erase.mpr ⟨h,mem_univ _⟩))

theorem realize {v : Edge E → ℤ} (nn : ∀ e, 0 ≤ v e) (reg : Regular v 1) :
    ∃ P : Perm I, Allowed E P ∧ ∀ e, v e = price P e := by
  have unique (i : I) : ∃ d : Edge E, R d = i ∧ v d = 1 ∧
      ∀ e, R e = i → v e ≠ 0 → e = d := by
    obtain ⟨d,h,uni⟩ := unit_mass (fun e => if R e = i then v e else 0)
      (fun e => by split;exact nn _; exact le_rfl) (reg.1 i)
    by_cases hi : R d = i
    · exact ⟨d,hi,by simpa [hi] using h,fun e he ne => uni e (by simpa [he] using ne)⟩
    · simp [hi] at h
  choose d dr dv uniq using unique
  let f (i : I) := L (d i)
  have sur : Function.Surjective f := by
    intro l
    obtain ⟨e,he,_⟩ := unit_mass (fun e => if L e = l then v e else 0)
      (fun e => by split;exact nn _; exact le_rfl) (reg.2 l)
    by_cases hl : L e = l
    · rw [ite_eq_left hl] at he
      exact ⟨R e,by unfold f; rw [← uniq (R e) e rfl (by omega),hl]⟩
    · simp [hl] at he
  let P := Equiv.ofBijective _ (Finite.surjective_iff_bijective.mp sur)
  refine ⟨P,?_,?_⟩
  · intro i
    change E i (L (d i))
    have e : E (R (d i)) (L (d i)) := (d i).property
    rwa [dr i] at e
  · intro e
    unfold price
    change v e = if L (d (R e)) = L e then 1 else 0
    split
    · next he => exact (congrArg v (ext_edge (dr (R e)) he).symm).trans (dv _)
    · next he => exact by_contra fun nz => he (congrArg L (uniq (R e) e rfl nz).symm)

def entry (a : Chart E) (v : Edge E → ℤ) (r l : Point) :=
  ∑ e, if a.R (R e) = r ∧ a.L (L e) = l then v e else 0

theorem edge_value (a : Chart E) (v : Edge E → ℤ) (e : Edge E) :
    entry a v (a.R (R e)) (a.L (L e)) = v e := by
  rw [entry,sum_eq_single_of_mem e (mem_univ _)]
  · simp
  · intro d _ ne
    exact ite_eq_right fun h => ne (ext_edge (a.ri h.1) (a.li h.2))

theorem absent (G : Solid a B) (v : Edge E → ℤ) {r l : Point} (n : Neighbor l r)
    (s : start r l ∉ B) (t : finish r l ∉ B) :
    entry a v r l = 0 := by
  apply sum_eq_zero
  intro e _
  exact ite_eq_right fun h => ((G.cells _ _ n).mpr ⟨e,h⟩).elim s t

theorem drop_entry (G : Solid a B) (u : Face B → ℤ) {r l : Point} (n : Neighbor l r) :
    entry a (drop (net a B) u) r l =
      u (face B (start r l)) - u (face B (finish r l)) := by
  by_cases ok : start r l ∈ B ∨ finish r l ∈ B
  · obtain ⟨e,rfl,rfl⟩ := (G.cells _ _ n).mp ok
    rw [edge_value]
    rfl
  · push Not at ok
    rw [absent G _ n ok.1 ok.2]
    simp [face,ok.1,ok.2]

assert_kernel_only priced
assert_kernel_only realize

theorem row (a : Chart E) (v : Edge E → ℤ) (p : Point) :
    entry a v p p + entry a v p (east p) + entry a v p (north p) =
      ∑ e, if a.R (R e) = p then v e else 0 := by
  simp only [entry,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases h : a.R (R e) = p
  · have n := around (a.near (R e) (L e) e.property)
    rw [h] at n
    rcases n with n|n|n <;> cases p <;> simp [h,n,north,east]
  · simp [h]

theorem col (a : Chart E) (v : Edge E → ℤ) (p : Point) :
    entry a v p p + entry a v (west p) p + entry a v (south p) p =
      ∑ e, if a.L (L e) = p then v e else 0 := by
  simp only [entry,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases h : a.L (L e) = p
  · have n := behind (a.near (R e) (L e) e.property)
    rw [h] at n
    have ne (n : ℤ) : n ≠ n-1 := by omega
    rcases n with n|n|n <;> cases p <;> simp [h,n,south,west,ne]
  · simp [h]

theorem row_at (a : Chart E) (v : Edge E → ℤ) (i : I) :
    (∑ e, if a.R (R e) = a.R i then v e else 0) = line R v i := by
  simp only [line,a.ri.eq_iff]

theorem col_at (a : Chart E) (v : Edge E → ℤ) (i : I) :
    (∑ e, if a.L (L e) = a.L i then v e else 0) = line L v i := by
  simp only [line,a.li.eq_iff]

theorem zero_row (a : Chart E) {v : Edge E → ℤ} (h : Regular v 0) (p : Point) :
    entry a v p p + entry a v p (east p) + entry a v p (north p) = 0 := by
  rw [row]
  by_cases ex : ∃ i, a.R i = p
  · obtain ⟨i,rfl⟩ := ex
    rw [row_at,h.1]
  · exact sum_eq_zero fun e _ => ite_eq_right (fun eq => ex ⟨R e,eq⟩)

theorem zero_col (a : Chart E) {v : Edge E → ℤ} (h : Regular v 0) (p : Point) :
    entry a v p p + entry a v (west p) p + entry a v (south p) p = 0 := by
  rw [col]
  by_cases ex : ∃ i, a.L i = p
  · obtain ⟨i,rfl⟩ := ex
    rw [col_at,h.2]
  · exact sum_eq_zero fun e _ => ite_eq_right (fun eq => ex ⟨L e,eq⟩)

theorem conserving (G : Solid a B) (u : Face B → ℤ) :
    Regular (drop (net a B) u) 0 := by
  have zero (p : Point) : Neighbor p p := .inl ⟨rfl,rfl⟩
  have one (p : Point) : Neighbor (east p) p := .inr (.inl ⟨rfl,rfl⟩)
  have two (p : Point) : Neighbor (north p) p := .inr (.inr ⟨rfl,rfl⟩)
  constructor
  · intro i
    rw [← row_at a,← row,drop_entry G _ (zero _),drop_entry G _ (one _),
      drop_entry G _ (two _),start₀,finish₀,start₁,finish₁,start₂,finish₂]
    ring
  · intro i
    rw [← col_at a,← col,drop_entry G _ (zero _)]
    have h₁ := drop_entry G u (one (west (a.L i)))
    have h₂ := drop_entry G u (two (south (a.L i)))
    rw [start₁,finish₁,ew] at h₁
    rw [start₂,finish₂,ns] at h₂
    rw [h₁,h₂,start₀,finish₀,ws]
    ring

assert_kernel_only conserving

end
end TetraStereo.Clar.Hex
