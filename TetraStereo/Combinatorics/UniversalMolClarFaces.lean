module

public import TetraStereo.Combinatorics.UniversalMolClarWeights
public import TetraStereo.Combinatorics.UniversalMolClarBudget

@[expose] public section

/-! # From integer intervals to real sextets in the input graph -/
namespace TetraStereo.Clar.Hex
open Finset Equiv _root_.TetraStereo.Clar.Dual
open scoped Classical
noncomputable section

variable {I : Type*} {E : I → I → Prop} {a : Chart E}
    {B : Finset Point} {P : Perm I}

theorem different (a : Chart E) (e : Edge E) (h : (net a B).s e ≠ none) :
    (net a B).s e ≠ (net a B).t e := by
  intro eq
  have p := inj_face eq.symm h
  rcases around (a.near (R e) (L e) e.property) with n|n|n <;>
    simp only [n,start₀,finish₀,start₁,finish₁,start₂,finish₂] at p <;>
    have x := congrArg Prod.fst p <;> have y := congrArg Prod.snd p <;>
    simp only [west,south] at x y <;> omega

variable [Fintype I]

def incident (a : Chart E) (f : Face B) : Finset I :=
  univ.filter fun r => ∃ e : Edge E, R e = r ∧ (net a B).s e = f

theorem three_right (G : Solid a B) (f : Face B) (hf : f ≠ none) :
    (incident a f).card = 3 := by
  obtain ⟨p,rfl⟩ := Option.ne_none_iff_exists'.mp hf
  have eq : (incident a (some p)).image a.R = {p.val,east p,north p} := by
    ext r
    constructor
    · intro mem
      obtain ⟨j,hj,rfl⟩ := mem_image.mp mem
      obtain ⟨e,rfl,s⟩ := (mem_filter.mp hj).2
      change face B (start _ _) = some p at s
      have hs := (face_eq _ _).mp s
      rcases around (a.near (R e) (L e) e.property) with n|n|n
      · rw [n,start₀] at hs
        have x := congrArg east hs
        rw [ew] at x
        simp [x]
      · rw [n,start₁] at hs
        have x := congrArg north hs
        rw [ns] at x
        simp [x]
      · rw [n,start₂] at hs
        simp [hs]
    · have put (l : Point) (n : Neighbor l r) (s : start r l = p.val) :
          r ∈ (incident a (some p)).image a.R := by
        obtain ⟨e,er,el⟩ := (G.cells r l n).mp (.inl (by rw [s]; exact p.property))
        exact mem_image.mpr ⟨R e,mem_filter.mpr ⟨mem_univ _,e,rfl,by
          simp only [net,er,el,s,face_mem]⟩,er⟩
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl|rfl)
      · exact put (north p) (.inr (.inr ⟨rfl,rfl⟩)) (by simp)
      · exact put (east p) (.inl ⟨rfl,rfl⟩) (by simp)
      · exact put (east (north p)) (.inr (.inl ⟨rfl,rfl⟩)) (by simp)
  rw [← card_image_of_injective _ a.ri,eq]
  have ne₁ : (p.val : Point) ≠ east p :=
    fun h => by have := congrArg Prod.fst h; simp [east] at this
  have ne₂ : (p.val : Point) ≠ north p :=
    fun h => by have := congrArg Prod.snd h; simp [north] at this
  have ne₃ : east p ≠ north p :=
    fun h => by have := congrArg Prod.fst h; simp [east,north] at this
  simp [ne₁,ne₂,ne₃]

theorem line_side (G : Solid a B) (side : Edge E → I) (hs : side = R ∨ side = L)
    (r : I) (f : Face B) :
    (∃ e, side e = r ∧ (net a B).s e = f) ↔
      ∃ e, side e = r ∧ (net a B).t e = f := by
  let D := net a B
  let S (d : Edge E → Face B) := univ.filter fun e => side e = r ∧ d e = f
  let u (g : Face B) : ℤ := if g = f then 1 else 0
  have b := conserving G u
  have l : line side (drop D u) r = 0 := by
    rcases hs with rfl|rfl
    · exact b.1 _
    · exact b.2 _
  have eq : ((S D.s).card : ℤ) - (S D.t).card = 0 := by
    rw [← l]
    simp only [S,← sum_boole,← sum_sub_distrib,line,drop,u]
    apply sum_congr rfl
    intro e _
    by_cases h : side e = r <;> simp [h]
  have pos : 0 < (S D.s).card ↔ 0 < (S D.t).card := by omega
  simpa [S,card_pos,Finset.Nonempty,D] using pos

variable {z : Heights (Face B)}

theorem endpoints (G : Solid a B) (hp : Allowed E P)
    (v : Valid (net a B) (price P) z) :
    ∃ p q, Allowed E p ∧ Allowed E q ∧
      ∀ e, width z ((net a B).s e) ≤ price p e ∧
           width z ((net a B).t e) ≤ price q e := by
  let D := net a B
  let r (b : Bool) (e : Edge E) := price P e - drop D (fun f => z (b,f)) e
  have le (e : Edge E) : width z (D.s e) ≤ r false e ∧ width z (D.t e) ≤ r true e := by
    have he : z (true,D.s e) ≤ z (false,D.t e) + price P e := v.edge e
    simp only [width,r,drop]
    omega
  have reg (b : Bool) : Regular (r b) 1 := (priced hp).sub (conserving G _)
  obtain ⟨p,hp,ep⟩ := realize (fun e => (sub_nonneg.mpr (v.ordered _)).trans (le e).1) (reg false)
  obtain ⟨q,hq,eq⟩ := realize (fun e => (sub_nonneg.mpr (v.ordered _)).trans (le e).2) (reg true)
  exact ⟨p,q,hp,hq,fun e => ⟨(le e).1.trans_eq (ep e),(le e).2.trans_eq (eq e)⟩⟩

theorem bounded (G : Solid a B) (hp : Allowed E P)
    (v : Valid (net a B) (price P) z) (f : Face B) : width z f ≤ 1 := by
  by_cases hf : f = none
  · subst f
    exact (sub_nonpos.mpr v.fixed).trans (by decide : (0:ℤ) ≤ 1)
  obtain ⟨p,q,_,_,le⟩ := endpoints G hp v
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (incident a f).card by rw [three_right G f hf]; decide)
  obtain ⟨e,_,rfl⟩ := (mem_filter.mp hi).2
  exact (le e).1.trans (by unfold price;split <;> decide)

assert_kernel_only three_right
assert_kernel_only endpoints
assert_kernel_only bounded

omit [Fintype I] in
theorem forces {p : Perm I} {e : Edge E} (h : 0 < price p e) :
    p (R e) = L e := by
  unfold price at h
  split at h
  · assumption
  · omega

theorem sextets (G : Solid a B) (hp : Allowed E P)
    (v : Valid (net a B) (price P) z) :
    ∃ k, Sextets E k ∧ score z = (k : ℤ) := by
  let D := net a B
  let U := univ.filter fun f => 0 < width z f
  have onF {f} (h : f ∈ U) : 0 < width z f := (mem_filter.mp h).2
  have realF {f} (h : f ∈ U) : f ≠ none := by
    rintro rfl
    exact (onF h).not_ge (sub_nonpos.mpr v.fixed)
  have tally : score z = (U.card : ℤ) := by
    unfold score U
    rw [← sum_boole]
    apply sum_congr rfl
    intro f _
    have hi := bounded G hp v f
    have lo : 0 ≤ width z f := sub_nonneg.mpr (v.ordered f)
    split <;> omega
  obtain ⟨p,q,ap,aq,le⟩ := endpoints G hp v
  let sf (r : I) := D.s (chosen ap r)
  let tf (r : I) := D.t (chosen aq r)
  have start_eq {f : Face B} (h : f ∈ U) (e : Edge E) (he : D.s e = f) :
      chosen ap (R e) = e := by
    have high : 0 < width z (D.s e) := he.symm ▸ onF h
    exact ext_edge rfl (forces (high.trans_le (le e).1))
  have end_eq {f : Face B} (h : f ∈ U) (e : Edge E) (he : D.t e = f) :
      chosen aq (R e) = e := by
    have high : 0 < width z (D.t e) := he.symm ▸ onF h
    exact ext_edge rfl (forces (high.trans_le (le e).2))
  have star_r {f : Face B} (h : f ∈ U) (r : I) : sf r = f ↔ tf r = f := by
    constructor
    · intro s
      obtain ⟨e,er,et⟩ := (line_side G R (.inl rfl) r f).mp ⟨chosen ap r,rfl,s⟩
      unfold tf
      rw [← er,end_eq h e et]
      exact et
    · intro t
      obtain ⟨e,er,es⟩ := (line_side G R (.inl rfl) r f).mpr ⟨chosen aq r,rfl,t⟩
      unfold sf
      rw [← er,start_eq h e es]
      exact es
  have star_l {f : Face B} (h : f ∈ U) (r : I) : sf (p.symm (q r)) = f ↔ tf r = f := by
    constructor
    · intro s
      obtain ⟨e,el,et⟩ := (line_side G L (.inr rfl) (q r) f).mp
        ⟨chosen ap (p.symm (q r)),p.apply_symm_apply _,s⟩
      have eq : R e = r := q.injective ((congrArg L (end_eq h e et)).trans el)
      unfold tf
      rw [← eq,end_eq h e et]
      exact et
    · intro t
      obtain ⟨e,el,es⟩ := (line_side G L (.inr rfl) (q r) f).mpr ⟨chosen aq r,rfl,t⟩
      have eq : R e = p.symm (q r) := p.injective
        (((congrArg L (start_eq h e es)).trans el).trans (p.apply_symm_apply _).symm)
      unfold sf
      rw [← eq,start_eq h e es]
      exact es
  let tag (i : I) : Option (Fin U.card) :=
    if h : sf i ∈ U then some (U.equivFin ⟨sf i,h⟩) else none
  have spec (i : I) (k : Fin U.card) : tag i = some k ↔ sf i = (U.equivFin.symm k).val := by
    unfold tag
    split
    · next hm =>
      rw [Option.some.injEq,← Equiv.eq_symm_apply]
      exact Subtype.ext_iff
    · next hn =>
      exact iff_of_false (by simp) fun eq => hn (eq.symm ▸ (U.equivFin.symm k).property)
  refine ⟨U.card,⟨p,q,tag,ap,aq,?_,?_,?_⟩,tally⟩
  · intro i
    have eq (k : Fin U.card) : tag (p.symm (q i)) = some k ↔ tag i = some k := by
      rw [spec,spec,star_l (U.equivFin.symm k).property,star_r (U.equivFin.symm k).property]
    cases l : tag (p.symm (q i)) with
    | some k => exact ((eq k).mp l).symm
    | none =>
      cases r : tag i with
      | none => rfl
      | some k => rw [← (eq k).mpr r,l]
  · intro i hi same
    have h : sf i ∈ U := by_contra fun he => hi (dite_eq_right he)
    have he : chosen aq i = chosen ap i := ext_edge rfl same
    have t := (star_r h i).mp rfl
    unfold tf at t
    rw [he] at t
    exact different a (chosen ap i) (realF h) t.symm
  · intro k
    let f := U.equivFin.symm k
    suffices val : univ.filter (fun i => tag i = some k) = incident a f.val by
      rw [val,three_right G _ (realF f.property)]
    ext r
    simp only [incident,mem_filter,mem_univ,true_and,spec]
    constructor
    · exact fun e => ⟨chosen ap r,rfl,e⟩
    · rintro ⟨e,rfl,hs⟩
      unfold sf
      rw [start_eq f.property e hs]
      exact hs

assert_kernel_only sextets

end
end TetraStereo.Clar.Hex
