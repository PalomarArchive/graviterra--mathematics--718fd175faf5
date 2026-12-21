module

public import TetraStereo.Combinatorics.UniversalMolClarStripes
public import TetraStereo.Combinatorics.UniversalMolClarZones
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-! # Coordinates of a hexagonal disk

A cell at p has right sites p, p+e₁, p+e₂ and left sites
p+e₁, p+e₂, p+e₁+e₂. The complementary cells are identified with
one exterior face. All incidence tests below use these coordinates.
-/
namespace TetraStereo.Clar.Hex
open Finset Dual
open scoped Classical
noncomputable section

def west (p : Point) : Point := (p.1 - 1,p.2)
def south (p : Point) : Point := (p.1,p.2 - 1)
def east (p : Point) : Point := (p.1 + 1,p.2)
def north (p : Point) : Point := (p.1,p.2 + 1)

@[simp] theorem we (p : Point) : west (east p) = p := by simp [west,east]
@[simp] theorem ew (p : Point) : east (west p) = p := by simp [west,east]
@[simp] theorem sn (p : Point) : south (north p) = p := by simp [south,north]
@[simp] theorem ns (p : Point) : north (south p) = p := by simp [south,north]
theorem ws (p : Point) : west (south p) = south (west p) := rfl
theorem around {l r : Point} (h : Neighbor l r) :
    l = r ∨ l = east r ∨ l = north r := by
  rcases h with h|h|h
  · exact .inl (Prod.ext h.1 h.2)
  · exact .inr (.inl (Prod.ext h.1 h.2))
  · exact .inr (.inr (Prod.ext h.1 h.2))

theorem behind {l r : Point} (h : Neighbor l r) :
    r = l ∨ r = west l ∨ r = south l := by
  rcases around h with rfl|rfl|rfl <;> simp

theorem no_square {a b u v : Point} (au : Neighbor u a) (av : Neighbor v a)
    (bu : Neighbor u b) (bv : Neighbor v b) (ne : u ≠ v) : a = b := by
  have nv : u.1 ≠ v.1 ∨ u.2 ≠ v.2 := by
    by_contra! eq
    exact ne (Prod.ext eq.1 eq.2)
  unfold Neighbor at au av bu bv
  exact Prod.ext (by omega) (by omega)

def start (r l : Point) := if l = r then west r else if l = east r then south r else r
def finish (r l : Point) := if l = r then south r else if l = east r then r else west r

@[simp] theorem start₀ (r : Point) : start r r = west r := by cases r; simp [start]
@[simp] theorem start₁ (r : Point) : start r (east r) = south r := by cases r; simp [start,east]
@[simp] theorem start₂ (r : Point) : start r (north r) = r := by cases r; simp [start,east,north]
@[simp] theorem finish₀ (r : Point) : finish r r = south r := by cases r; simp [finish]
@[simp] theorem finish₁ (r : Point) : finish r (east r) = r := by cases r; simp [finish,east]
@[simp] theorem finish₂ (r : Point) : finish r (north r) = west r := by cases r; simp [finish,east,north]

abbrev Face (B : Finset Point) := Option (↥B)
def face (B : Finset Point) (p : Point) : Face B := if h : p ∈ B then some ⟨p,h⟩ else none

@[simp] theorem face_mem {B : Finset Point} (p : B) : face B p = some p := by simp [face]
@[simp] theorem face_eq {B : Finset Point} (p : Point) (q : B) :
    face B p = some q ↔ p = q.val := by
  constructor
  · unfold face
    split
    · exact fun e => congrArg Subtype.val (Option.some.inj e)
    · simp
  · rintro rfl
    exact face_mem _
@[simp] theorem face_none {B : Finset Point} (p : Point) :
    face B p = none ↔ p ∉ B := by simp [face]
theorem inj_face {B : Finset Point} {p q : Point} (h : face B p = face B q)
    (hn : face B q ≠ none) : p = q := by
  obtain ⟨f,hf⟩ := Option.ne_none_iff_exists'.mp hn
  exact ((face_eq _ f).mp (h.trans hf)).trans ((face_eq _ f).mp hf).symm

variable {I : Type*} {E : I → I → Prop} {B : Finset Point}
abbrev Edge (E : I → I → Prop) := {e : I × I // E e.1 e.2}
def edge (r l : I) (h : E r l) : Edge E := ⟨(r,l),h⟩
def R (e : Edge E) := e.val.1
def L (e : Edge E) := e.val.2
@[simp] theorem edge_R (r l : I) (h : E r l) : R (edge r l h) = r := rfl
@[simp] theorem edge_L (r l : I) (h : E r l) : L (edge r l h) = l := rfl

theorem ext_edge {a b : Edge E} (er : R a = R b) (el : L a = L b) : a = b :=
  Subtype.ext (Prod.ext er el)

def net (a : Chart E) (B : Finset Point) : Net (Edge E) (Face B) where
  s e := face B (start (a.R (R e)) (a.L (L e)))
  t e := face B (finish (a.R (R e)) (a.L (L e)))
  root := none

def Rim (D : Net (Edge E) (Face B)) (v w : I ⊕ I) :=
  ∃ e, (D.s e = none ∨ D.t e = none) ∧ v = .inl (L e) ∧ w = .inr (R e)

def star (v : I ⊕ I) (e : Edge E) := v = .inl (L e) ∨ v = .inr (R e)
def deg [Fintype I] (E : I → I → Prop) (v : I ⊕ I) :=
  (univ.filter fun e : Edge E => star v e).card

/-- A coordinate presentation of a solid patch. Edges are exactly
the union of the cell boundaries. Empty cells communicate with the
exterior. All vertices of degree other than three lie on a common
boundary walk. These conditions use no matching or optimization data. -/
structure Solid [Fintype I] (a : Chart E) (B : Finset Point) : Prop where
  cells : ∀ r l, Neighbor l r →
    ((start r l ∈ B ∨ finish r l ∈ B) ↔
       ∃ e : Edge E, a.R (R e) = r ∧ a.L (L e) = l)
  exterior : ∀ u : Point → ℤ,
    (∀ r l, Neighbor l r → start r l ∉ B → finish r l ∉ B →
      u (start r l) = u (finish r l)) →
    ∀ p q, p ∉ B → q ∉ B → u p = u q
  boundary : ∀ v w, deg E v ≠ 3 → deg E w ≠ 3 →
    Relation.EqvGen (Rim (net a B)) v w

variable [Fintype I] {a : Chart E}

theorem escape (G : Solid a B) : Escape (net a B) := by
  intro p root nonempty
  let S := univ.filter fun f : B => p (some f)
  have ns : S.Nonempty := by
    obtain ⟨_|f,hf⟩ := nonempty
    · exact (root hf).elim
    · exact ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩⟩
  obtain ⟨f,hf,minf⟩ := S.exists_min_image (fun x => x.val.1) ns
  obtain ⟨e,er,el⟩ := (G.cells f (north f)
    (by right;right;exact ⟨rfl,rfl⟩)).mp (.inl (by rw [start₂];exact f.property))
  refine ⟨e,?_,?_⟩
  · simpa [net,er,el] using (mem_filter.mp hf).2
  · simp only [net,er,el,finish₂]
    intro h
    cases eq : face B (west f) with
    | none => rw [eq] at h;exact root h
    | some g =>
      rw [eq] at h
      have ge := minf g (mem_filter.mpr ⟨mem_univ _,h⟩)
      rw [← (face_eq _ g).mp eq] at ge
      simp [west] at ge

assert_kernel_only no_square
assert_kernel_only escape
end
end TetraStereo.Clar.Hex
