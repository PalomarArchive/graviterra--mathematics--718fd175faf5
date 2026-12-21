module

public import TetraStereo.Combinatorics.UniversalMolClarVeto

@[expose] public section

/-! # A checkable unit triangular minor

Each pair of integers specifies a column and the disagreement
set for one outcome. The current column survives this outcome
and all later columns vanish. Two coverage tests certify that
the list of columns is exactly the set of doubled drawings.
-/
namespace TetraStereo.Clar.Masks
open Finset Columns
open scoped Classical
section
variable {n : ℕ} {E : Fin n → Fin n → Prop} {g : Patch (Fin n)}
abbrev Row := ℕ × ℕ

def triangular (n : ℕ) : List Row → Bool
  | [] => true
  | r::L => isRow n r.2 && (r.1 &&& r.2 == 0) &&
      (L.all fun s => s.1 &&& r.2 != 0) && triangular n L

def complete (A : List ℕ) (L : List Row) : Bool :=
  A.all fun p => A.all fun q => L.any fun s => s.1 == (p ||| q)

def genuine (A : List ℕ) (L : List Row) : Bool :=
  L.all fun s => A.any fun p => A.any fun q => (p ||| q) == s.1

variable {L : List Row} {r : Row}

theorem first (ok : triangular n (r::L) = true) :
    isRow n r.2 = true ∧ (r.1 &&& r.2) = 0 ∧
      (∀ c ∈ L.map Prod.fst, (c &&& r.2) ≠ 0) ∧ triangular n L = true := by
  simp only [triangular,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,bne_iff_ne] at ok
  obtain ⟨⟨⟨h,e⟩,k⟩,t⟩ := ok
  refine ⟨h,e,?_,t⟩
  intro c hc
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hc
  exact k s hs

theorem distinct (ok : triangular n L = true) : (L.map Prod.fst).Nodup := by
  induction L with
  | nil => simp
  | cons r L ih =>
    obtain ⟨_,e,k,t⟩ := first ok
    exact List.nodup_cons.mpr ⟨fun u => k _ u e,ih t⟩

theorem contains (h : complete (atoms g) L = true) (d : Double g.edge) :
    key d ∈ L.map Prod.fst := by
  obtain ⟨p,hp,q,hq,e⟩ := (exists_key (g := g)).mp ⟨d,rfl⟩
  simp only [complete,List.all_eq_true,List.any_eq_true,beq_iff_eq] at h
  rw [← e]
  exact List.mem_map.mpr (h p hp q hq)

theorem cardinal (ok : triangular n L = true) (h : complete (atoms g) L = true)
    (v : genuine (atoms g) L = true) : Fintype.card (Double g.edge) = L.length := by
  have eq : univ.image (key (E := g.edge)) = (L.map Prod.fst).toFinset := by
    ext c
    rw [mem_image,List.mem_toFinset]
    constructor
    · rintro ⟨d,_,rfl⟩
      exact contains h _
    · intro e
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp e
      simp only [genuine,List.all_eq_true,List.any_eq_true,beq_iff_eq] at v
      obtain ⟨d,hd⟩ := exists_key.mpr (v _ hr)
      exact ⟨d,mem_univ _,hd⟩
  have c := congrArg Finset.card eq
  rwa [card_image_of_injective _ key_inj,card_univ,
    List.toFinset_card_of_nodup (distinct ok),List.length_map] at c

theorem eliminate (a : Double E → ℂ) (rel : ∀ z, ∑ d, a d * entry d z = 0)
    (ok : triangular n L = true) (rem : ∀ d, a d ≠ 0 → key d ∈ L.map Prod.fst) :
    ∀ d, a d = 0 := by
  induction L with
  | nil => exact fun d => by_contra fun ne => List.not_mem_nil (rem d ne)
  | cons r L ih =>
    obtain ⟨v,e,k,t⟩ := first ok
    have head (d) (eq : key d = r.1) : a d = 0 := by
      have h := rel (colors n r.2)
      have good : compatible d (colors n r.2) := (pass v d).mpr (by rw [eq,e])
      rw [sum_eq_single_of_mem d (mem_univ _)] at h
      · simpa [entry,good] using h
      intro x _ ne
      by_cases zero : a x = 0
      · simp [zero]
      have u := rem x zero
      rw [List.map_cons,List.mem_cons] at u
      have b := u.resolve_left fun f => ne (key_inj (f.trans eq.symm))
      have bad := mt (pass v x).mp (k _ b)
      simp [entry,bad]
    refine ih t fun d nd => ?_
    have u := rem d nd
    rw [List.map_cons,List.mem_cons] at u
    exact u.resolve_left fun f => nd (head d f)

/-- Use a finite sum with an explicit domain when specializing
the graph, avoiding any dependency on a choice of enumeration. -/
theorem by_domain {I : Type*} [Fintype I] {F : I → I → Prop}
    (e : ∀ a : Double F → ℂ, (∀ z (U : Finset (Double F)), (∀ d, d ∈ U) →
      ∑ d ∈ U, a d * entry d z = 0) → ∀ d, a d = 0) : Independent F := by
  intro a h
  exact e a fun z U u => by rw [eq_univ_of_forall u];exact h z

theorem rank (ok : triangular n L = true) (h : complete (atoms g) L = true) :
    Independent g.edge := by
  apply by_domain
  intro a rel
  exact eliminate a (fun z => rel z univ mem_univ) ok (fun d _ => contains h d)

assert_kernel_only cardinal
assert_kernel_only rank
end
end TetraStereo.Clar.Masks
