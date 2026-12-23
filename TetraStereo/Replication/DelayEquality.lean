module

public import TetraStereo.Replication.Bounds

@[expose] public section

/- From DelayMinimal.lean -/

/-!
# A minimal win has at most one partially covered neighbor per bundle

A nonempty set of positions that is nonpositive on all rows can be
deleted. In its absence, two partially covered neighbors would each
supply half the loss needed to delete the same bundle of hits.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
open scoped Classical
namespace Minimal
variable {I J W : Type*} [Fintype W] {G : Graph I} {g : I → W → ℝ}
variable {X U : Finset W} {i j k : I}

/-- Every nonempty subset wins on at least one row. -/
def Reduced (g : I → W → ℝ) (X : Finset W) : Prop :=
  ∀ V ⊆ X, V.Nonempty → ∃ i, 0 < ∑ w ∈ V, g i w

/-- A strict win contains a reduced strict win. -/
theorem reduce (g : I → W → ℝ) (win : ∀ i, 0 < ∑ w, g i w) :
    ∃ X, (∀ i, 0 < ∑ w ∈ X, g i w) ∧ Reduced g X := by
  classical
  let F := (univ : Finset W).powerset.filter (fun V => ∀ i, 0 < ∑ w ∈ V, g i w)
  have h : F.Nonempty := ⟨univ,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,win⟩⟩
  obtain ⟨X,hx,m⟩ := exists_min_image F card h
  have good := (mem_filter.mp hx).2
  refine ⟨X,good,fun V hv ne => ?_⟩
  by_contra! bad
  have short : X \ V ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),fun i => ?_⟩
    linarith [sum_sdiff (f := g i) hv,bad i,good i]
  have bound := m _ short
  have := card_le_card hv
  have := card_pos.mpr ne
  rw [card_sdiff_of_subset hv] at bound
  omega

private lemma separate (hg : Legal G g) (ne : i ≠ j) {V : Finset W}
    (a : ∀ w ∈ U, 0 < g i w) (b : ∀ w ∈ V, 0 < g j w) : Disjoint U V :=
  disjoint_left.mpr fun w hw hv => ne (hg.single _ _ _ (a w hw) (b w hv))

private lemma negative (hg : Legal G g) (ne : i ≠ j)
    (a : ∀ w ∈ U, 0 < g i w) : ∑ w ∈ U, g j w ≤ 0 :=
  sum_nonpos fun w h => le_of_not_gt fun z => ne (hg.single _ _ _ (a w h) z)

/-- U defeats each member of V individually on row j, but V together
beats U, still within the pair's prohibited length. -/
def Partial (G : Graph I) (g : I → W → ℝ) (X : Finset W) (i : I)
    (U : Finset W) (j : I) : Prop :=
  i ≠ j ∧ ∃ V ⊆ X, U.card + V.card ≤ G.q i j + 1 ∧
    (∀ w ∈ V, 0 < g j w) ∧ (∀ w ∈ V, (∑ t ∈ U, g j t) + g j w ≤ 0) ∧
    0 < (∑ t ∈ U, g j t) + ∑ w ∈ V, g j w

lemma half (hg : Legal G g) (a : ∀ w ∈ U, 0 < g i w)
    (h : Partial G g X i U j) :
    ∃ V ⊆ X, (∀ w ∈ V, 0 < g j w) ∧
      (∑ w ∈ U, g j w) + (∑ w ∈ V, g j w) ≤ 0 ∧
      (∑ w ∈ U, g i w) + 2 * (∑ w ∈ V, g i w) ≤ 0 := by
  classical
  obtain ⟨ne,V,sub,c,b,one,all⟩ := h
  let F := V.powerset.filter (fun T => 0 < (∑ w ∈ U, g j w) + ∑ w ∈ T, g j w)
  have hV : F.Nonempty := ⟨V,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,all⟩⟩
  obtain ⟨T,ht,m⟩ := exists_min_image F card hV
  obtain ⟨tv,t⟩ := mem_filter.mp ht
  have s := mem_powerset.mp tv
  have nt : T.Nonempty := by
    by_contra! e
    rw [e,sum_empty,add_zero] at t
    exact t.not_ge (negative hg ne a)
  obtain ⟨w,hw⟩ := nt
  have pay : (∑ w ∈ U, g i w) + ∑ w ∈ T, g i w ≤ 0 := by
    have dis := separate (V := T) hg ne a (fun w hw => b w (s hw))
    have z := prefix_block G g hg i j ne (U ∪ T)
      ((card_union_le _ _).trans ((Nat.add_le_add_left (card_le_card s) _).trans c))
    rw [sum_union dis,sum_union dis] at z
    exact z.resolve_right t.not_ge
  rw [← add_sum_erase _ _ hw] at pay
  by_cases u : (∑ w ∈ U, g i w) + 2 * g i w ≤ 0
  · refine ⟨{w},singleton_subset_iff.mpr (sub (s hw)),?_,?_,?_⟩
    · simpa using b w (s hw)
    · simpa using one w (s hw)
    · simpa using u
  · have small := (erase_subset w T).trans s
    refine ⟨T.erase w,small.trans sub,fun t ht => b t (small ht),?_,by linarith⟩
    exact le_of_not_gt fun z => (card_erase_lt_of_mem hw).not_ge
      (m _ (mem_filter.mpr ⟨mem_powerset.mpr small,z⟩))

/-- A set on j that U defeats but which pays half the gain of U. -/
def Return (g : I → W → ℝ) (X : Finset W) (i : I) (U : Finset W) (j : I) : Prop :=
  i ≠ j ∧ ∃ V ⊆ X, (∀ w ∈ V, 0 < g j w) ∧
    (∑ w ∈ U, g j w) + (∑ w ∈ V, g j w) ≤ 0 ∧
    (∑ w ∈ U, g i w) + 2 * (∑ w ∈ V, g i w) ≤ 0

theorem return_unique (hg : Legal G g) (red : Reduced g X)
    (sub : U ⊆ X) (ne : U.Nonempty) (a : ∀ w ∈ U, 0 < g i w)
    (hj : Return g X i U j) (hk : Return g X i U k) : j = k := by
  classical
  by_contra diff
  obtain ⟨V,v,b,bj,bi⟩ := hj.2
  obtain ⟨Z,z,c,ck,ci⟩ := hk.2
  have uv := separate hg hj.1 a b
  have uz := separate hg hk.1 a c
  have vz := separate hg diff b c
  obtain ⟨r,h⟩ := red (U ∪ (V ∪ Z)) (union_subset sub (union_subset v z))
    (ne.mono subset_union_left)
  rw [sum_union (disjoint_union_right.mpr ⟨uv,uz⟩),sum_union vz] at h
  by_cases ei : i = r
  · subst r; linarith
  by_cases ej : j = r
  · subst r; linarith [negative hg (Ne.symm diff) c]
  by_cases ek : k = r
  · subst r; linarith [negative hg diff b]
  linarith [negative hg ei a,negative hg ej b,negative hg ek c]

/-- No sorting, uniformity or assumptions on other edges are needed. -/
theorem unique (hg : Legal G g) (red : Reduced g X)
    (sub : U ⊆ X) (ne : U.Nonempty) (a : ∀ w ∈ U, 0 < g i w)
    (hj : Partial G g X i U j) (hk : Partial G g X i U k) : j = k := by
  classical
  exact return_unique hg red sub ne a ⟨hj.1,half hg a hj⟩ ⟨hk.1,half hg a hk⟩

#print axioms half
#print axioms return_unique
#print axioms reduce
#print axioms unique
end Minimal
end Replication.GraphMargin
end

/- From DelaySource.lean -/

/-!
# A source of one or two rows in a reduced set of positions

A hit pays for an edge if its loss covers every allowed set of hits
on the other row. In a reduced set, a singleton or a pair of rows
can always pay all their external edges at their largest hits.
-/
noncomputable section
namespace Replication.GraphMargin.Minimal
open Finset
open scoped Classical
variable {I W : Type*} [Fintype W] {G : Graph I} {g : I → W → ℝ}
variable {X : Finset W}

/-- A single position pays the entire allowance on each edge into S. -/
def Full (G : Graph I) (g : I → W → ℝ) (X : Finset W) (S : Finset I) (i : I) (u : W) : Prop :=
  ∀ k ∈ S, ∀ V ⊆ X, (∀ v ∈ V, 0 < g k v) → V.card ≤ G.q i k →
    g k u + ∑ v ∈ V, g k v ≤ 0

/-- A sole winning margin can transfer the full payments of one of
its positions to any hit at least as large as the margin. -/
theorem transfer_full (hg : Legal G g) (red : Reduced g X) {S : Finset I} {i : I}
    {U : Finset W} {u v : W} (sub : U ⊆ X) (hu : u ∈ U) (_hu' : 0 < g i u)
    (full : Full G g X S i u) (out : i ∉ S) (outside : ∀ k ∈ S, ∀ w ∈ U, g k w ≤ 0)
    (sole : ∀ k, k ≠ i → ∑ w ∈ U, g k w ≤ 0) (hv : 0 < g i v)
    (small : ∑ w ∈ U, g i w ≤ g i v) : Full G g X S i v := by
  classical
  intro k hk V subV pos c
  have ne : i ≠ k := fun e => out (e.symm ▸ hk)
  by_contra! win
  have nv : v ∉ V := fun h => ne (hg.single _ _ _ hv (pos v h))
  have z := prefix_block G g hg i k ne (insert v V) (by rw [card_insert_of_notMem nv]; omega)
  rw [sum_insert nv,sum_insert nv] at z
  have loss := z.resolve_right win.not_ge
  have dis : Disjoint U V := disjoint_left.mpr fun w h h' => (pos w h').not_ge (outside k hk w h)
  obtain ⟨r,wr⟩ := red _ (union_subset sub subV) ⟨u,mem_union_left _ hu⟩
  rw [sum_union dis] at wr
  by_cases ri : r = i
  · subst r; linarith
  by_cases rk : r = k
  · subst r
    have rem : ∑ w ∈ U.erase u, g k w ≤ 0 :=
      sum_nonpos fun w hw => outside k hk w (mem_erase.mp hw).2
    rw [← add_sum_erase _ _ hu] at wr
    linarith [full k hk V subV pos c]
  have neg : ∑ w ∈ V, g r w ≤ 0 := sum_nonpos fun w h =>
    le_of_not_gt fun p => rk (hg.single _ _ _ p (pos w h))
  linarith [sole r ri]

namespace Source
variable {S : Finset I} {a : I → W} {i j k : I}

/-- Bundle at j paired with a single, larger-priority hit on i. -/
structure Bundle (G : Graph I) (g : I → W → ℝ) (X : Finset W)
    (a : I → W) (i j : I) (T : Finset W) : Prop where
  diff : i ≠ j
  sub : T ⊆ X
  mem : a j ∈ T
  pos : ∀ w ∈ T, 0 < g j w
  own : g i (a i) + ∑ w ∈ T, g i w ≤ 0
  other : ∃ v ∈ T, v ≠ a j ∧ g j (a i) + ∑ w ∈ T, g j w ≤ g j v

private lemma paid (hg : Legal G g) (red : Reduced g X) {T V : Finset W}
    (b : Bundle G g X a i j T) (mem : a i ∈ X) (pos : 0 < g i (a i))
    (ik : i ≠ k) (jk : j ≠ k) (vs : V ⊆ X) (vp : ∀ w ∈ V, 0 < g k w)
    (kill : g j (a i) + (∑ w ∈ T, g j w) + ∑ w ∈ V, g j w ≤ 0) :
    0 < g k (a i) + (∑ w ∈ T, g k w) + ∑ w ∈ V, g k w := by
  classical
  have nt : a i ∉ T := fun h => b.diff (hg.single _ _ _ pos (b.pos _ h))
  have nv : a i ∉ V := fun h => ik (hg.single _ _ _ pos (vp _ h))
  have dis : Disjoint T V := disjoint_left.mpr fun w h h' => jk (hg.single _ _ _ (b.pos w h) (vp w h'))
  obtain ⟨r,win⟩ := red (insert (a i) (T ∪ V))
    (insert_subset mem (union_subset b.sub vs)) (insert_nonempty _ _)
  rw [sum_insert (by simp [nt,nv]),sum_union dis] at win
  by_cases rk : r = k
  · subst r; linarith
  have neg : ∑ w ∈ V, g r w ≤ 0 := sum_nonpos fun w h =>
    le_of_not_gt fun p => rk (hg.single _ _ _ p (vp w h))
  by_cases ri : r = i
  · subst r; linarith [b.own]
  by_cases rj : r = j
  · subst r; linarith
  have l : g r (a i) ≤ 0 := le_of_not_gt fun p => ri (hg.single _ _ _ p pos)
  have t : ∑ w ∈ T, g r w ≤ 0 := sum_nonpos fun w h =>
    le_of_not_gt fun p => rj (hg.single _ _ _ p (b.pos w h))
  linarith

/-- A positive margin supported by two hits cannot have a second
partially paid neighbor. -/
lemma external (hg : Legal G g) (red : Reduced g X) {T : Finset W}
    (b : Bundle G g X a i j T) (mem : a i ∈ X) (pos : 0 < g i (a i))
    (ik : i ≠ k) (jk : j ≠ k) (hi : ∀ w ∈ X, g j w ≤ g j (a j))
    (one : ∀ w ∈ X, 0 < g k w → g k (a j) + g k w ≤ 0)
    (V : Finset W) (vs : V ⊆ X) (vp : ∀ w ∈ V, 0 < g k w)
    (vc : V.card ≤ G.q j k) : g k (a j) + ∑ w ∈ V, g k w ≤ 0 := by
  classical
  induction V using (measure (@card W)).wf.induction with
  | h V ih =>
    by_contra! win
    obtain ⟨v,hv,diff,margin⟩ := b.other
    have nv : a j ∉ V := fun h => jk (hg.single _ _ _ (b.pos _ b.mem) (vp _ h))
    have z := prefix_block G g hg j k jk (insert (a j) V)
      (by rw [card_insert_of_notMem nv]; omega)
    rw [sum_insert nv,sum_insert nv] at z
    have loss := z.resolve_right win.not_ge
    have h := paid hg red b mem pos ik jk vs vp (by linarith [hi v (b.sub hv)])
    have k0 : g k (a i) ≤ 0 := le_of_not_gt fun p => ik (hg.single _ _ _ pos p)
    have notempty : V.Nonempty := by
      by_contra! e
      rw [e,sum_empty] at win
      exact jk (hg.single _ _ _ (b.pos _ b.mem) (by linarith))
    obtain ⟨w,hw⟩ := notempty
    have hj := one w (vs hw) (vp w hw)
    have rem : ∑ w ∈ (T.erase (a j)).erase v, g k w ≤ 0 :=
      sum_nonpos fun u hu => le_of_not_gt fun p =>
        jk (hg.single _ _ _ (b.pos u (mem_erase.mp (mem_erase.mp hu).2).2) p)
    have ev : v ∈ T.erase (a j) := mem_erase.mpr ⟨diff,hv⟩
    rw [← add_sum_erase _ _ b.mem,← add_sum_erase _ _ ev,← add_sum_erase V _ hw] at h
    have nv' : v ∉ V.erase w := fun e => jk
      (hg.single _ _ _ (b.pos _ hv) (vp _ (mem_erase.mp e).2))
    have z' := prefix_block G g hg j k jk (insert v (V.erase w))
      (by rw [card_insert_of_notMem nv']; have := card_erase_lt_of_mem hw; omega)
    rw [sum_insert nv',sum_insert nv'] at z'
    have loss' := z'.resolve_right (by linarith)
    have h' := paid hg red b mem pos ik jk ((erase_subset w V).trans vs)
      (fun a h => vp a (mem_erase.mp h).2) (by linarith)
    rw [← add_sum_erase _ _ b.mem,← add_sum_erase _ _ ev] at h'
    have hh := ih (V.erase w) (card_erase_lt_of_mem hw) ((erase_subset w V).trans vs)
      (fun a h => vp a (mem_erase.mp h).2) ((card_erase_lt_of_mem hw).le.trans vc)
    have kv : g k v ≤ 0 := le_of_not_gt fun p => jk (hg.single _ _ _ (b.pos _ hv) p)
    linarith

structure Tops (g : I → W → ℝ) (X : Finset W) (S : Finset I) (a : I → W) : Prop where
  mem : ∀ i ∈ S, a i ∈ X
  pos : ∀ i ∈ S, 0 < g i (a i)
  high : ∀ i ∈ S, ∀ w ∈ X, g i w ≤ g i (a i)

/-- A singleton beats each opposing hit individually. -/
def Strong (G : Graph I) (g : I → W → ℝ) (S : Finset I) (a : I → W) (i : I) : Prop :=
  ∀ k ∈ S, i ≠ k → 0 < G.q i k → g k (a i) + g k (a k) ≤ 0

def Arrow (G : Graph I) (g : I → W → ℝ) (X : Finset W)
    (S : Finset I) (a : I → W) (i j : I) : Prop :=
  Strong G g S a i ∧ Partial G g X i {a i} j

lemma bundle (hg : Legal G g) (t : Tops g X S a) (hi : i ∈ S) (hj : j ∈ S)
    (ar : Arrow G g X S a i j) :
    ∃ T, Bundle G g X a i j T ∧ T.card ≤ G.q i j ∧ (0 < g j (a i) + ∑ w ∈ T, g j w) ∧
      ∀ u ∈ T, ∀ w ∈ X, 0 < g j w → w ∉ T → g j w ≤ g j u := by
  classical
  obtain ⟨strong,ne,V,sv,c,p,one,win⟩ := ar
  rw [card_singleton] at c
  simp only [sum_singleton] at one win
  have nv : V.Nonempty := by
    by_contra! he
    rw [he,sum_empty,add_zero] at win
    exact ne (hg.single _ _ _ (t.pos i hi) win)
  have q : 0 < G.q i j := by have := card_pos.mpr nv; omega
  let F := X.powerset.filter fun T =>
    a j ∈ T ∧ (∀ w ∈ T, 0 < g j w) ∧ T.card ≤ G.q i j ∧
      0 < g j (a i) + ∑ w ∈ T, g j w
  have f : F.Nonempty := by
    by_cases h : a j ∈ V
    · exact ⟨V,mem_filter.mpr ⟨mem_powerset.mpr sv,h,p,by omega,win⟩⟩
    obtain ⟨w,hw⟩ := nv
    have z : a j ∉ V.erase w := fun e => h (mem_erase.mp e).2
    refine ⟨insert (a j) (V.erase w),mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset (t.mem j hj) ((erase_subset _ _).trans sv)),mem_insert_self _ _,?_,?_,?_⟩⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | e
      · exact t.pos j hj
      · exact p u (mem_erase.mp e).2
    · rw [card_insert_of_notMem z]
      have := card_erase_lt_of_mem hw
      omega
    · rw [sum_insert z]
      rw [← add_sum_erase _ _ hw] at win
      linarith [t.high j hj w (sv hw)]
  obtain ⟨L,hL,low⟩ := exists_min_image F card f
  obtain ⟨T,ht,best⟩ := exists_max_image (F.filter fun T => T.card = L.card)
    (fun T => ∑ w ∈ T, g j w) ⟨L,mem_filter.mpr ⟨hL,rfl⟩⟩
  obtain ⟨hT,eq⟩ := mem_filter.mp ht
  have least (U) (hu : U ∈ F) : T.card ≤ U.card := eq.trans_le (low U hu)
  obtain ⟨s,m,h,r,b⟩ := mem_filter.mp hT
  have sub := mem_powerset.mp s
  have loss : g i (a i) + ∑ w ∈ T, g i w ≤ 0 := by
    have nt : a i ∉ T := fun e => ne (hg.single _ _ _ (t.pos i hi) (h _ e))
    have z := prefix_block G g hg i j ne (insert (a i) T) (by rw [card_insert_of_notMem nt]; omega)
    rw [sum_insert nt,sum_insert nt] at z
    exact z.resolve_right b.not_ge
  have left : (T.erase (a j)).Nonempty := by
    by_contra! e
    rw [← add_sum_erase _ _ m,e,sum_empty,add_zero] at b
    exact b.not_ge (strong j hj ne q)
  obtain ⟨v,hv⟩ := left
  obtain ⟨diff,vT⟩ := mem_erase.mp hv
  refine ⟨T,⟨ne,sub,m,h,loss,v,vT,diff,?_⟩,r,b,?_⟩
  rotate_left
  · intro u hu w hw wp nw
    by_cases e : u = a j
    · subst u; exact t.high _ hj _ hw
    by_contra! less
    have oo : w ∉ T.erase u := fun z => nw (erase_subset _ _ z)
    have num : (insert w (T.erase u)).card = T.card := by
      rw [card_insert_of_notMem oo,card_erase_add_one hu]
    have gain : (∑ z ∈ T, g j z) < ∑ z ∈ insert w (T.erase u), g j z := by
      rw [sum_insert oo,← add_sum_erase T _ hu]; linarith
    refine gain.not_ge (best _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset hw ((erase_subset _ _).trans sub)),mem_insert_of_mem
        (mem_erase.mpr ⟨Ne.symm e,m⟩),?_,num.trans_le r,by linarith⟩,num.trans eq⟩))
    intro z hz
    rcases mem_insert.mp hz with rfl | et
    · exact wp
    · exact h z (mem_erase.mp et).2
  have small := (erase_subset v T).trans sub
  have lt := card_erase_lt_of_mem vT
  have non : g j (a i) + ∑ w ∈ T.erase v, g j w ≤ 0 := le_of_not_gt fun z =>
    lt.not_ge (least _ (mem_filter.mpr ⟨mem_powerset.mpr small,mem_erase.mpr ⟨diff.symm,m⟩,
      fun u hu => h _ (mem_erase.mp hu).2,by omega,z⟩))
  rw [← add_sum_erase _ _ vT]
  linarith

/-- For each target take the bundle that beats the largest loss among
the incoming arrows. It defeats every such source. -/
lemma choose_group (hg : Legal G g) (t : Tops g X S a) (hj : j ∈ S) :
    ∃ T : Finset W, T ⊆ X ∧ a j ∈ T ∧ (∀ w ∈ T, 0 < g j w) ∧
      (T = {a j} ∨ ∃ i ∈ S, Arrow G g X S a i j ∧ Bundle G g X a i j T) ∧
      ∀ i ∈ S, Arrow G g X S a i j → g i (a i) + ∑ w ∈ T, g i w ≤ 0 := by
  classical
  let A := S.filter fun i => Arrow G g X S a i j
  by_cases h : A.Nonempty
  · obtain ⟨i,hi,least⟩ := exists_min_image A (fun i => g j (a i)) h
    obtain ⟨si,ar⟩ := mem_filter.mp hi
    obtain ⟨T,b,c,win,top⟩ := bundle hg t si hj ar
    refine ⟨T,b.sub,b.mem,b.pos,Or.inr ⟨i,si,ar,b⟩,?_⟩
    intro k sk ak
    by_cases e : k = i
    · subst k; exact b.own
    have d : k ≠ j := ak.2.1
    have pick : ∃ V ⊆ T, V.card ≤ G.q k j ∧ 0 < g j (a k) + ∑ w ∈ V, g j w := by
      by_cases qk : T.card ≤ G.q k j
      · have lo := least k (mem_filter.mpr ⟨sk,ak⟩)
        exact ⟨T,Subset.rfl,qk,by linarith⟩
      obtain ⟨_,ne,V,sv,vc,vp,vone,vwin⟩ := ak
      rw [card_singleton] at vc
      rw [sum_singleton] at vwin
      have eq := card_sdiff_add_card_inter V T
      have er := card_sdiff_add_card_inter T V
      rw [inter_comm T V] at er
      obtain ⟨Z,sz,num⟩ := exists_subset_card_eq (show (V \ T).card ≤ (T \ V).card by omega)
      have dis : Disjoint Z (V ∩ T) := disjoint_left.mpr fun w hw e =>
        (mem_sdiff.mp (sz hw)).2 (mem_inter.mp e).1
      have ct : (Z ∪ (V ∩ T)).card ≤ G.q k j := by rw [card_union_of_disjoint dis]; omega
      refine ⟨_,union_subset (sz.trans sdiff_subset) inter_subset_right,ct,?_⟩
      rw [sum_union dis]
      have ge : (∑ w ∈ V \ T, g j w) ≤ ∑ z ∈ Z, g j z := by
        by_cases hn : (V \ T).Nonempty
        · obtain ⟨w,hw,mx⟩ := exists_max_image _ (g j) hn
          obtain ⟨v,n⟩ := mem_sdiff.mp hw
          calc
            _ ≤ ∑ _u ∈ V \ T, g j w := sum_le_sum mx
            _ = ∑ _z ∈ Z, g j w := by simp [num]
            _ ≤ _ := sum_le_sum fun z hz => top z (mem_sdiff.mp (sz hz)).1 w (sv v) (vp _ v) n
        · rw [not_nonempty_iff_eq_empty.mp hn] at num ⊢
          simp at num
          simp [num]
      have rev := sum_sdiff (f := g j) (show V ∩ T ⊆ V from inter_subset_left)
      rw [show V \ (V ∩ T) = V \ T by ext; simp] at rev
      linarith
    obtain ⟨V,sv,vc,vwin⟩ := pick
    have nv : a k ∉ V := fun h => d (hg.single _ _ _ (t.pos k sk) (b.pos _ (sv h)))
    have z := prefix_block G g hg k j d (insert (a k) V) (by rw [card_insert_of_notMem nv]; omega)
    rw [sum_insert nv,sum_insert nv] at z
    have neg : ∑ w ∈ T \ V, g k w ≤ 0 := sum_nonpos fun w h =>
      le_of_not_gt fun p => d (hg.single _ _ _ p (b.pos _ (mem_sdiff.mp h).1))
    linarith [sum_sdiff (f := g k) sv,z.resolve_right vwin.not_ge]
  refine ⟨{a j}, singleton_subset_iff.mpr (t.mem j hj),mem_singleton_self _,
    by simpa using t.pos j hj, Or.inl rfl,fun i hi ar => ?_⟩
  exact (h ⟨i,mem_filter.mpr ⟨hi,ar⟩⟩).elim

lemma arrow_of_short (hg : Legal G g) (t : Tops g X S a) (hi : i ∈ S) (hj : j ∈ S)
    (strong : Strong G g S a i) (ne : i ≠ j)
    {V : Finset W} (sv : V ⊆ X) (vp : ∀ w ∈ V, 0 < g j w)
    (vc : V.card ≤ G.q i j) (win : 0 < g j (a i) + ∑ w ∈ V, g j w) :
    Arrow G g X S a i j := by
  have nv : V.Nonempty := by
    by_contra! e
    rw [e,sum_empty,add_zero] at win
    exact ne (hg.single _ _ _ (t.pos i hi) win)
  have q := (card_pos.mpr nv).trans_le vc
  refine ⟨strong,ne,V,sv,by rw [card_singleton]; omega,vp,?_,by simpa using win⟩
  intro w hw
  rw [sum_singleton]
  linarith [strong j hj ne q,t.high j hj w (sv hw)]

lemma top_loss (hg : Legal G g) (t : Tops g X S a)
    (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) (q : 0 < G.q i j)
    (h : 0 < g i (a i) + g i (a j)) : g j (a i) + g j (a j) ≤ 0 := by
  classical
  have d : a i ≠ a j := by
    intro e
    exact ne (hg.single _ _ _ (t.pos i hi) (by rw [e]; exact t.pos j hj))
  have z := prefix_block G g hg i j ne {a i,a j} (by rw [card_pair d]; omega)
  rw [sum_pair d,sum_pair d] at z
  exact z.resolve_left h.not_ge

end Source
open Source

/-- In every nonempty family of represented rows a singleton or a pair
of top hits pays all neighboring rows outside the chosen group. -/
theorem source [DecidableEq I] (hg : Legal G g) (red : Reduced g X)
    (S : Finset I) (hs : S.Nonempty) (hits : ∀ i ∈ S, ∃ w ∈ X, 0 < g i w) :
    (∃ i ∈ S, ∃ u ∈ X, 0 < g i u ∧ (∀ v ∈ X, g i v ≤ g i u) ∧
      Full G g X (S.erase i) i u) ∨
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ∃ u ∈ X, ∃ v ∈ X, 0 < g i u ∧ 0 < g j v ∧
      (∀ w ∈ X, g i w ≤ g i u) ∧ (∀ w ∈ X, g j w ≤ g j v) ∧
      Full G g X ((S.erase i).erase j) i u ∧ Full G g X ((S.erase i).erase j) j v := by
  classical
  have nx : X.Nonempty := by
    obtain ⟨i,h⟩ := hs
    obtain ⟨w,hw,_⟩ := hits i h
    exact ⟨w,hw⟩
  choose a mem top using fun i => exists_max_image X (g i) nx
  have t : Tops g X S a := by
    refine ⟨fun i _ => mem i,?_,fun i _ => top i⟩
    intro i hi
    obtain ⟨w,hw,wp⟩ := hits i hi
    exact wp.trans_le (top _ _ hw)
  choose! Y sub own pos kind kill using fun j hj => choose_group hg t (j := j) hj
  let U := S.biUnion Y
  have inU (i) (hi : i ∈ S) : Y i ⊆ U := fun w hw => mem_biUnion.mpr ⟨i,hi,hw⟩
  have core (i) (hi : i ∈ S) : a i ∈ U := inU i hi (own i hi)
  have inside : U ⊆ X := by
    intro w hw
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hw
    exact sub j hj h
  obtain ⟨z,hz⟩ := hs
  obtain ⟨j,win⟩ := red U inside ⟨a z,core z hz⟩
  have positive (w) (hw : w ∈ U) (hp : 0 < g j w) : j ∈ S ∧ w ∈ Y j := by
    obtain ⟨i,hi,m⟩ := mem_biUnion.mp hw
    obtain rfl := hg.single _ _ _ hp (pos i hi w m)
    exact ⟨hi,m⟩
  have hj : j ∈ S := by
    by_contra e
    exact win.not_ge (sum_nonpos fun w hw => le_of_not_gt fun p => e (positive w hw p).1)
  have pair (k) (hk : k ∈ S) (d : j ≠ k) :
      0 < g j (a k) + ∑ w ∈ Y j, g j w := by
    have nv : a k ∉ Y j := fun h => d (hg.single _ _ _ (pos j hj _ h) (t.pos k hk))
    have su := insert_subset (core k hk) (inU j hj)
    have neg : ∑ w ∈ U \ insert (a k) (Y j), g j w ≤ 0 := by
      refine sum_nonpos fun w h => le_of_not_gt fun p => ?_
      exact (mem_sdiff.mp h).2 (mem_insert_of_mem (positive w (mem_sdiff.mp h).1 p).2)
    have e := sum_sdiff (f := g j) su
    rw [sum_insert nv] at e
    linarith
  rcases kind j hj with eq | ⟨i,hi,ar,b⟩
  · have strong : Strong G g S a j := by
      intro k hk d q
      exact top_loss hg t hj hk d q (by simpa [eq,add_comm] using pair k hk d)
    left
    refine ⟨j,hj,a j,mem j,t.pos j hj,top j,?_⟩
    intro k hk V sv vp vc
    obtain ⟨d,sk⟩ := mem_erase.mp hk
    by_contra! p
    have ar := arrow_of_short hg t hj sk strong d.symm sv vp vc p
    have loss := kill k sk j hj ar
    have nv : a j ∉ Y k := fun h => d (hg.single _ _ _ (pos _ sk _ h) (t.pos _ hj))
    have su := insert_subset (core j hj) (inU k sk)
    have neg : ∑ w ∈ U \ insert (a j) (Y k), g j w ≤ 0 := by
      refine sum_nonpos fun w h => le_of_not_gt fun u => ?_
      have s := (positive w (mem_sdiff.mp h).1 u).2
      rw [eq,mem_singleton] at s
      exact (mem_sdiff.mp h).2 (mem_insert.mpr (Or.inl s))
    have e := sum_sdiff (f := g j) su
    rw [sum_insert nv] at e
    linarith
  right
  refine ⟨i,hi,j,hj,b.diff,a i,mem i,a j,mem j,t.pos i hi,t.pos j hj,top i,top j,?_,?_⟩
  · intro k hk V sv vp vc
    obtain ⟨d,h⟩ := mem_erase.mp hk
    obtain ⟨e,sk⟩ := mem_erase.mp h
    by_contra! p
    have ak := arrow_of_short hg t hi sk ar.1 e.symm sv vp vc p
    exact d (unique hg red (singleton_subset_iff.mpr (mem i)) (singleton_nonempty _)
      (by simpa using t.pos i hi) ak.2 ar.2)
  intro k hk V sv vp vc
  obtain ⟨d,h⟩ := mem_erase.mp hk
  obtain ⟨e,sk⟩ := mem_erase.mp h
  by_cases q : 0 < G.q j k
  · have ne : a i ∉ Y j := fun u => b.diff (hg.single _ _ _ (t.pos _ hi) (pos _ hj _ u))
    have diff : a k ≠ a i := by
      intro u
      exact e (hg.single _ _ _ (t.pos _ sk) (by rw [u]; exact t.pos _ hi))
    have nk : a k ∉ insert (a i) (Y j) := by
      intro h
      exact d (hg.single _ _ _ (t.pos _ sk) (pos j hj _ ((mem_insert.mp h).resolve_left diff)))
    have su := insert_subset (core k sk) (insert_subset (core i hi) (inU j hj))
    have neg : ∑ w ∈ U \ insert (a k) (insert (a i) (Y j)), g j w ≤ 0 := by
      refine sum_nonpos fun w h => le_of_not_gt fun p => ?_
      exact (mem_sdiff.mp h).2 (mem_insert_of_mem (mem_insert_of_mem (positive w (mem_sdiff.mp h).1 p).2))
    have r := sum_sdiff (f := g j) su
    rw [sum_insert nk,sum_insert ne] at r
    obtain ⟨v,hv,_,margin⟩ := b.other
    have z := top_loss hg t hj sk d.symm q (by linarith [top j v (b.sub hv)])
    exact external hg red b (mem _) (t.pos _ hi) e.symm d.symm (top j)
      (fun w hw _ => by linarith [top k w hw]) V sv vp vc
  have ve : V = ∅ := card_eq_zero.mp (by omega)
  rw [ve,sum_empty,add_zero]
  exact le_of_not_gt fun p => d (hg.single _ _ _ p (t.pos _ hj))

#print axioms transfer_full
#print axioms source
end Replication.GraphMargin.Minimal
end

/- From DelayPacket.lean -/

/-!
# Full payments persist under appending unpaid hits
-/
noncomputable section
namespace Replication.GraphMargin.Minimal
open Finset
open scoped Classical

variable {I W : Type*} [Fintype W] [DecidableEq W] {G : Graph I} {g : I → W → ℝ}
  {S : Finset I} {X : Finset W} {i j : I} {F Z H T U V : Finset W}

/-- The first pool consists of hits paying every external row.
The second consists of hits failing some external payment. -/
structure Pool (G : Graph I) (g : I → W → ℝ) (X : Finset W) (S : Finset I)
    (i : I) (F Z : Finset W) : Prop where
  out : i ∉ S
  good : ∀ w ∈ F, w ∈ X ∧ 0 < g i w ∧ Full G g X S i w
  weak : ∀ w ∈ Z, w ∈ X ∧ 0 < g i w ∧ ¬ Full G g X S i w

namespace Pool
omit [Fintype W] [DecidableEq W] in
theorem sub (p : Pool G g X S i F Z) (u : U ⊆ F) (v : V ⊆ Z) :
    Pool G g X S i U V :=
  ⟨p.out, fun w h => p.good w (u h), fun w h => p.weak w (v h)⟩

omit [Fintype W] [DecidableEq W] in
theorem dis (p : Pool G g X S i F Z) : Disjoint F Z :=
  disjoint_left.mpr fun w h k => (p.weak w k).2.2 (p.good w h).2.2

omit [Fintype W] in
theorem hits (p : Pool G g X S i F Z) : ∀ w ∈ F ∪ Z, w ∈ X ∧ 0 < g i w := by
  intro w hw
  rcases mem_union.mp hw with h|h
  · exact ⟨(p.good w h).1,(p.good w h).2.1⟩
  · exact ⟨(p.weak w h).1,(p.weak w h).2.1⟩

theorem neg (p : Pool G g X S i F Z) (hg : Legal G g) (ne : j ≠ i) :
    ∀ w ∈ F ∪ Z, g j w ≤ 0 :=
  fun w hw => le_of_not_gt fun h => ne (hg.single _ _ _ h (p.hits w hw).2)

omit [DecidableEq W] in
theorem lower (p : Pool G g X S i F Z) (hg : Legal G g) (red : Reduced g X)
    {f z : W} (hf : f ∈ F) (hz : z ∈ Z) : g i z ≤ g i f := by
  obtain ⟨fx,fp,ff⟩ := p.good f hf
  refine le_of_not_gt fun h => (p.weak z hz).2.2 ?_
  apply transfer_full hg red (singleton_subset_iff.mpr fx) (mem_singleton_self _) fp ff
    p.out _ _ (p.weak z hz).2.1
  · simpa using h.le
  · intro k hk w hw
    rw [mem_singleton.mp hw]
    exact le_of_not_gt fun a => p.out ((hg.single _ _ _ a fp) ▸ hk)
  · intro k ne
    rw [sum_singleton]
    exact le_of_not_gt fun a => ne (hg.single _ _ _ a fp)

theorem lose (p : Pool G g X S i F Z) (r : Pool G g X S j H T)
    (hg : Legal G g) (red : Reduced g X) (ne : i ≠ j)
    (n : F.Nonempty) (ht : T = ∅)
    (l : (∑ w ∈ F, g i w) + ∑ w ∈ H, g i w ≤ 0)
    (c : F.card + Z.card + H.card ≤ G.q i j + 1) :
    (∑ w ∈ F, g i w) + (∑ w ∈ Z, g i w) + ∑ w ∈ H, g i w ≤ 0 := by
  subst T
  obtain ⟨f,hf⟩ := n
  suffices aux : ∀ R ⊆ Z, (∑ w ∈ F, g i w) + (∑ w ∈ R, g i w) + ∑ w ∈ H, g i w ≤ 0 from
    aux Z Subset.rfl
  intro R
  induction R using Finset.induction_on with
  | empty => simpa using fun _ : (∅ : Finset W) ⊆ Z => l
  | @insert z R hz ih =>
    intro sub
    have zZ := sub (mem_insert_self _ _)
    have sz := (subset_insert z R).trans sub
    have prev := ih sz
    let L := (F ∪ insert z R) ∪ H
    have pa := p.sub (Subset.refl _) sub
    have jd : Disjoint (F ∪ insert z R) H := disjoint_left.mpr fun w hw hv =>
      ne (hg.single _ _ _ (pa.hits _ hw).2 (r.good w hv).2.1)
    have eq (k : I) : (∑ w ∈ L, g k w) =
        (∑ w ∈ F, g k w) + (∑ w ∈ insert z R, g k w) + ∑ w ∈ H, g k w := by
      rw [show L = _ from rfl, sum_union jd, sum_union pa.dis]
    have size : L.card ≤ G.q i j + 1 := by
      unfold L
      rw [card_union_of_disjoint jd,card_union_of_disjoint pa.dis]
      have := card_le_card sub
      omega
    have lx : L ⊆ X := union_subset (fun w h => (pa.hits w h).1) (fun w h => (r.good w h).1)
    have fm : f ∈ L := mem_union_left _ (mem_union_left _ hf)
    have ng (k : I) (ki : k ≠ i) (kj : k ≠ j) (w : W) (hw : w ∈ L) : g k w ≤ 0 := by
      rcases mem_union.mp hw with e|e
      · exact pa.neg hg ki _ e
      · exact le_of_not_gt fun a => kj (hg.single _ _ _ a (r.good _ e).2.1)
    by_contra! win
    have pos : 0 < ∑ w ∈ L, g i w := by rwa [eq]
    have losej := (prefix_block G g hg i j ne L size).resolve_left pos.not_ge
    apply (p.weak z zZ).2.2
    refine transfer_full hg red lx fm (p.good _ hf).2.1 (p.good _ hf).2.2 p.out
      (fun k hk => ng k (fun e => p.out (e ▸ hk)) (fun e => r.out (e ▸ hk))) ?_
      (p.weak z zZ).2.1 ?_
    · intro k ki
      by_cases kj : k = j
      · exact kj.symm ▸ losej
      exact sum_nonpos (ng k ki kj)
    · rw [eq,sum_insert hz]
      linarith

/-- A single full hit on the losing side can be replaced by an unpaid hit. -/
theorem replace (p : Pool G g X S i F Z) (r : Pool G g X S j H ∅)
    (hg : Legal G g) (red : Reduced g X) (ne : i ≠ j)
    {f : W} (hf : f ∈ F)
    (l : g i f + ∑ w ∈ H, g i w ≤ 0)
    (c : Z.card + H.card ≤ G.q i j + 1) :
    (∑ w ∈ Z, g i w) + ∑ w ∈ H, g i w ≤ 0 := by
  by_cases z : Z.Nonempty
  · obtain ⟨v,hv⟩ := z
    have a := p.sub (singleton_subset_iff.mpr hf) (erase_subset v Z)
    have b := a.lose r hg red ne (singleton_nonempty f) rfl (by simpa using l) (by
      rw [card_singleton,card_erase_of_mem hv]
      have := card_pos.mpr (show Z.Nonempty from ⟨v,hv⟩)
      omega)
    rw [sum_singleton] at b
    rw [← add_sum_erase _ _ hv]
    linarith [p.lower hg red hf hv]
  rw [not_nonempty_iff_eq_empty.mp z,sum_empty,zero_add]
  exact sum_nonpos fun w hw => r.neg hg ne _ (mem_union_left _ hw)

#print axioms lose
#print axioms replace
end Pool
end Replication.GraphMargin.Minimal
end

/- From DelayQuota.lean -/

/-! # Arithmetic of a two-row race with paid prefixes and unpaid tails -/
namespace Replication.GraphMargin.Quota

structure Bad (A B u v z w q : ℕ) : Prop where
  posA : 0 < A
  posB : 0 < B
  left : (u+z)*A + v*B < q*A*B
  right : u*A + (v+w)*B < q*A*B

namespace Bad
variable {A B u v z w q : ℕ}

theorem swap (h : Bad A B u v z w q) : Bad B A v u w z q :=
  ⟨h.posB,h.posA,by linarith only [h.right],by linarith only [h.left]⟩

theorem bound (h : Bad A B u v z w q) : u+z < q*B := by
  apply Nat.lt_of_mul_lt_mul_right (a := A)
  linarith only [h.left,Nat.zero_le (v*B)]

theorem tail (h : Bad A B u v z w q) : z < q*B := by
  have := h.bound
  omega

theorem one (h : Bad 1 1 u v z w q) : u+1+(v+1)+z ≤ q+1 := by
  linarith only [h.left]

theorem cut (h : Bad A B u v z w q) (_ge : B ≤ A) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ u+1 ∧ B*a > u ∧ b ≤ v ∧ v ≤ A*b ∧ a+b ≤ q+1 ∧
      B*(a-1) ≤ u ∧ A*(b-1) ≤ v ∧ a ≤ q := by
  let a := u / B + 1
  have hB := h.posB
  have hA := h.posA
  have ua : B * (a-1) ≤ u := by simpa [a] using Nat.mul_div_le u B
  have ub : u < B*a := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_succ_self _)
  have aq : a ≤ q := by
    have := h.bound
    exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hB).mpr (by omega : u < q*B))
  have pa : 0 < a := Nat.succ_pos _
  have al : a ≤ u+1 := Nat.add_le_add_right (Nat.div_le_self _ _) _
  have sum : (q+1-a) + (a-1) = q := by omega
  have vb : v ≤ A*(q+1-a) := by
    apply Nat.le_of_mul_le_mul_right _ hB
    have s := congrArg (fun n : ℕ => n*A*B) sum
    linarith only [s,h.right,Nat.mul_le_mul_right A ua,Nat.zero_le (w*B)]
  by_cases z0 : v = 0
  · subst v
    exact ⟨a,0,pa,al,ub,le_rfl,Nat.zero_le _,by omega,ua,by simp,aq⟩
  let b := (v-1) / A + 1
  have pb : 0 < b := Nat.succ_pos _
  have bu : A*(b-1) ≤ v-1 := by simpa [b] using Nat.mul_div_le (v-1) A
  have bl : v-1 < A*b := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hA).mp (Nat.lt_succ_self _)
  have bv := Nat.le_mul_of_pos_left (b-1) hA
  have bq : b-1 < q+1-a := Nat.lt_of_mul_lt_mul_left (bu.trans_lt (by omega : v-1 < A*(q+1-a)))
  exact ⟨a,b,pa,al,ub,by omega,by omega,by omega,ua,by omega,aq⟩

theorem back (h : Bad A B u v z w q) (ge : B ≤ A) {b : ℕ}
    (d : v < (A-B+1)*(b-1)) : v ≤ A*(b-1) := by
  have := h.posB
  exact d.le.trans (Nat.mul_le_mul_right _ (by omega : A-B+1 ≤ A))

private theorem delete (h : Bad A B u v z w q) (ha : 1 < A) {a b k : ℕ}
    (p : 0 < a) (l : a ≤ u+1) (r : b ≤ v) (s : v ≤ A*b) (t : k+b ≤ q+1)
    (d : B*(k-1) ≤ u+(A-1)*(a-1)) :
    Bad (A-1) B (u+1-a) (v-b) z (w-min w (q+1-k-b)) q := by
  obtain ⟨A,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : A ≠ 0)
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨U,hu⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ u)
  obtain ⟨V,hv⟩ := Nat.exists_eq_add_of_le r
  subst u v
  simp only [Nat.succ_sub_one] at d ⊢
  rw [show x+U+1-(x+1) = U by omega,show b+V-b = V by omega]
  have hp : 0 < A := by omega
  have hl : (U+z)*A + V*B < q*A*B := by
    apply Nat.lt_of_mul_lt_mul_right (a := A+1)
    have hh := Nat.mul_lt_mul_of_pos_right h.left hp
    have hx := Nat.zero_le (x*(A+1)*A)
    linarith only [hh,hx,Nat.mul_le_mul_right B s]
  refine ⟨hp,h.posB,hl,?_⟩
  by_cases e : w ≤ q+1-k-b
  · rw [min_eq_left e,Nat.sub_self]
    linarith only [hl,Nat.zero_le (z*A)]
  · rw [min_eq_right (by omega : q+1-k-b ≤ w)]
    have hw : w-(q+1-k-b)+q+1 = w+k+b := by omega
    have he := congrArg (fun n : ℕ => n*B) hw
    have hk := Nat.mul_le_mul_right B (show k ≤ k-1+1 by omega)
    linarith only [he,h.right,d,hk]

theorem takeI (h : Bad A B u v z w q) (ge : B ≤ A) (ha : 1 < A) {a b : ℕ}
    (p : 0 < a) (l : a ≤ u+1) (r : b ≤ v) (s : v ≤ A*b) (t : a+b ≤ q+1) :
    Bad (A-1) B (u+1-a) (v-b) z (w-min w (q+1-a-b)) q := by
  apply h.delete ha p l r s t
  have hb := Nat.mul_le_mul_right (a-1) ge
  have e := congrArg (fun n : ℕ => n*(a-1)) (by omega : A-1+1=A)
  linarith only [hb,e,show a-1 ≤ u by omega]

theorem takeTrim (h : Bad A B u v z w q) (_ge : B ≤ A) (ha : 1 < A) {a b a0 : ℕ}
    (p : 0 < a0) (l : a0 ≤ a) (r : b ≤ v) (s : v ≤ A*b) (t : a+b ≤ q+1)
    (d : B*(a-1) ≤ u) :
    Bad (A-1) B (u+1-a0) (v-b) z (w-min w (q+1-a-b)) q := by
  have := Nat.le_mul_of_pos_left (a-1) h.posB
  exact h.delete ha p (by omega) r s t (by omega)

theorem takeJ (h : Bad A B u v z w q) (ge : B ≤ A) (hb : 1 < B) {a b : ℕ}
    (p : 0 < b) (l : a ≤ u) (r : b ≤ v+1) (s : u < B*a) (t : a+b ≤ q+1)
    (d : (A-B+1)*(b-1) ≤ v) :
    Bad A (B-1) (u-a) (v+1-b) (z-min z (q+1-a-b)) w q := by
  rw [show q+1-a-b = q+1-b-a by omega]
  apply swap
  apply h.swap.delete hb p r l s.le (by omega)
  have e := congrArg (fun n : ℕ => n*(b-1)) (by omega : A-B+1+(B-1)=A)
  linarith only [e,d]

theorem batch (h : Bad A B u v z w q) (ge : B ≤ A) {b : ℕ}
    (p : 0 < b) (l : A*(b-1) ≤ v) (t : b ≤ q) :
    b*B ≤ v+B ∧ z < (q-b+1)*B := by
  have e := congrArg (fun n : ℕ => n*B) (show b-1+1=b by omega)
  have f := congrArg (fun n : ℕ => n*A*B) (show q-b+1+(b-1)=q by omega)
  constructor
  · linarith only [e,l,Nat.mul_le_mul_right (b-1) ge]
  · apply Nat.lt_of_mul_lt_mul_right (a := A)
    linarith only [h.left,f,Nat.mul_le_mul_right B l,Nat.zero_le (u*A)]

theorem single (h : Bad A 1 u v z w q) {b : ℕ}
    (p : 0 < b) (l : A*(b-1) ≤ v) :
    u+1+b+z ≤ q+1 := by
  have hl : u+z+(b-1) < q := by
    apply Nat.lt_of_mul_lt_mul_right (a := A)
    linarith only [h.left,l]
  omega

end Bad
#print axioms Bad.swap
#print axioms Bad.tail
#print axioms Bad.one
#print axioms Bad.cut
#print axioms Bad.back
#print axioms Bad.takeI
#print axioms Bad.takeTrim
#print axioms Bad.takeJ
#print axioms Bad.batch
#print axioms Bad.single
end Replication.GraphMargin.Quota

/- From DelayBatch.lean -/

/-! # Disjoint groups of hits and simultaneous payments -/
namespace Replication.GraphMargin.Quota
open Finset

variable {W : Type*} [DecidableEq W] {x : W → ℝ} {F Z H : Finset W}
  {A a B b m : ℕ}

theorem batch_groups (fc : a*B ≤ F.card) (hc : b*B ≤ H.card)
    (cap : ∀ w, x w ≤ 1) (neg : ∀ w ∈ H, x w ≤ 0)
    (pay : ∀ T ⊆ F, T.card = a → ∀ U ⊆ Z, U.card ≤ m →
      ∀ V ⊆ H, V.card = b →
        (∑ w ∈ T, x w) + (∑ w ∈ U, x w) + (∑ w ∈ V, x w) ≤ 0) :
    (∑ w ∈ F, x w) + (∑ w ∈ Z, x w) + (∑ w ∈ H, x w) ≤
      ((F.card-a*B : ℕ) : ℝ) + ((Z.card-m*B : ℕ) : ℝ) := by
  induction B generalizing F Z H with
  | zero =>
    have lim (S : Finset W) : (∑ w ∈ S, x w) ≤ (S.card : ℝ) := by
      calc
        _ ≤ ∑ _ ∈ S, (1 : ℝ) := sum_le_sum fun w _ => cap w
        _ = _ := by simp
    simp only [Nat.mul_zero,Nat.sub_zero]
    linarith only [lim F,lim Z,sum_nonpos neg]
  | succ B ih =>
    rw [Nat.mul_succ] at fc hc
    obtain ⟨T,tf,tc⟩ := exists_subset_card_eq (by omega : a ≤ F.card)
    obtain ⟨U,uz,uc⟩ := exists_subset_card_eq (min_le_right m Z.card)
    obtain ⟨V,vh,vc⟩ := exists_subset_card_eq (by omega : b ≤ H.card)
    have f : (F \ T).card = F.card-a := by rw [card_sdiff_of_subset tf,tc]
    have z : (Z \ U).card = Z.card-m := by rw [card_sdiff_of_subset uz,uc]; omega
    have h : (H \ V).card = H.card-b := by rw [card_sdiff_of_subset vh,vc]
    have rest := ih (F := F \ T) (H := H \ V) (Z := Z \ U)
      (by rw [f]; omega) (by rw [h]; omega)
      (fun w hw => neg w (sdiff_subset hw))
      (fun t st ct u su cu v sv cv => pay t (st.trans sdiff_subset) ct u (su.trans sdiff_subset) cu v (sv.trans sdiff_subset) cv)
    rw [f,z,show F.card-a-a*B=F.card-a*(B+1) by rw [Nat.mul_succ]; omega,
      show Z.card-m-m*B=Z.card-m*(B+1) by rw [Nat.mul_succ]; omega] at rest
    have part := pay T tf tc U uz (uc.trans_le (min_le_left _ _)) V vh vc
    linarith only [part,rest,sum_sdiff (f := x) tf,sum_sdiff (f := x) uz,
      sum_sdiff (f := x) vh]

theorem batch_bound (fc : F.card = A) (ba : B ≤ A) (zh : Z.card < (m+1)*B)
    (hc : b*B ≤ H.card) (cap : ∀ w, x w ≤ 1) (neg : ∀ w ∈ H, x w ≤ 0)
    (pay : ∀ f ∈ F, ∀ U ⊆ Z, U.card ≤ m → ∀ V ⊆ H, V.card = b →
      x f + (∑ w ∈ U, x w) + (∑ w ∈ V, x w) ≤ 0) :
    (∑ w ∈ F, x w) + (∑ w ∈ Z, x w) + (∑ w ∈ H, x w) ≤ (A:ℝ)-1 := by
  have g := batch_groups (F := F) (Z := Z) (m := m) (a := 1)
    (by rw [one_mul,fc]; exact ba) hc cap neg (by
      intro T tf tc
      obtain ⟨f,rfl⟩ := card_eq_one.mp tc
      simpa only [sum_singleton] using pay f (singleton_subset_iff.mp tf))
  have bp : 0 < B := by by_contra! e; rw [Nat.eq_zero_of_le_zero e, Nat.mul_zero] at zh; omega
  rw [Nat.add_mul,one_mul] at zh
  have p : F.card-1*B + (Z.card-m*B) + 1 ≤ A := by rw [one_mul]; omega
  have e : ((F.card-1*B : ℕ):ℝ) + ((Z.card-m*B : ℕ):ℝ) + 1 ≤ (A:ℝ) := by
    exact_mod_cast p
  linarith only [g,e]

#print axioms batch_groups
/-- A single blocking test at the two quotas suffices if every choice of
the paid prefixes obeys it. Partial final groups use the unit cap. -/
theorem batch_bad {u v z w q : ℕ} (h : Bad A B u v z w q) (ge : B ≤ A)
    (pa : 0 < a) (pb : 0 < b) (ua : u < B*a) (al : B*(a-1) ≤ u)
    (bl : A*(b-1) ≤ v) (t : a+b ≤ q+1)
    (fc : F.card = A+u) (zc : Z.card = z) (hc : H.card = B+v)
    (cap : ∀ t, x t ≤ 1) (neg : ∀ t ∈ H, x t ≤ 0)
    (pay : ∀ T ⊆ F, T.card = a → ∀ U ⊆ Z, U.card ≤ q+1-a-b →
      ∀ V ⊆ H, V.card = b →
        (∑ t ∈ T, x t) + (∑ t ∈ U, x t) + (∑ t ∈ V, x t) ≤ 0) :
    (∑ t ∈ F, x t) + (∑ t ∈ Z, x t) + (∑ t ∈ H, x t) ≤ (A:ℝ)-1 := by
  have e := congrArg (fun n : ℕ => n*B) (show a-1+1=a by omega)
  have d := congrArg (fun n : ℕ => n*B) (show b-1+1=b by omega)
  have l := congrArg (fun n : ℕ => n*A*B) (show q+1-a-b+a+(b-1)=q by omega)
  have fa : a*B ≤ F.card := by rw [fc]; linarith only [al,e,ge]
  have hb : b*B ≤ H.card := by
    rw [hc]
    linarith only [d,bl,Nat.mul_le_mul_right (b-1) ge]
  have bound : u+z < a*B + (q+1-a-b)*B := by
    apply Nat.lt_of_mul_lt_mul_right (a := A)
    linarith only [l,h.left,Nat.mul_le_mul_right B bl]
  have g := batch_groups fa hb cap neg pay
  have p : F.card-a*B + (Z.card-(q+1-a-b)*B) + 1 ≤ A := by
    rw [Nat.mul_comm B a] at ua
    omega
  have c : ((F.card-a*B : ℕ):ℝ) + ((Z.card-(q+1-a-b)*B : ℕ):ℝ) + 1 ≤ (A:ℝ) := by
    exact_mod_cast p
  linarith only [g,c]

#print axioms batch_bad
#print axioms batch_bound
end Replication.GraphMargin.Quota

/- From DelayDescent.lean -/

/-! # A two-row descent preserving the external payments -/
noncomputable section
namespace Replication.GraphMargin.Minimal.Pool
open Finset Quota
open scoped Classical
variable {I W : Type*} [Fintype W] [DecidableEq W] {G : Graph I} {g : I → W → ℝ}
  {S : Finset I} {X : Finset W} {i j : I} {F Z H T : Finset W}
  {A B u v z w a b : ℕ}

omit [Fintype W] [DecidableEq W] in
def Score (x : W → ℝ) (F Z H T : Finset W) (A : ℕ) : Prop :=
  (A:ℝ) - 1 < (∑ s ∈ F, x s) + (∑ s ∈ Z, x s) +
    (∑ s ∈ H, x s) + ∑ s ∈ T, x s

private theorem force (p : Pool G g X S i F Z) (r : Pool G g X S j H T)
    (hg : Legal G g) (red : Reduced g X) (ne : i ≠ j)
    (bad : Bad A B u v z w (G.q i j)) (ge : B ≤ A)
    (fc : F.card = A+u) (zc : Z.card = z) (hc : H.card = B+v)
    (xs : Score (g i) F Z H T A)
    (pa : 0<a) (pb : 0<b) (ua : u < B*a) (al : B*(a-1) ≤ u)
    (bl : A*(b-1) ≤ v) (t : a+b ≤ G.q i j+1) :
    ∃ U ⊆ F, U.card = a ∧ ∃ V ⊆ H, V.card = b ∧
      (∑ s ∈ V, g j s) + ∑ s ∈ U, g j s ≤ 0 := by
  by_contra! no
  have pay : ∀ U ⊆ F, U.card = a → ∀ L ⊆ Z, L.card ≤ G.q i j+1-a-b →
      ∀ V ⊆ H, V.card = b →
        (∑ s ∈ U, g i s) + (∑ s ∈ L, g i s) + ∑ s ∈ V, g i s ≤ 0 := by
    intro U uf cu L lz cl V vh cv
    have d : Disjoint U V := disjoint_left.mpr fun s e f =>
      ne (hg.single _ _ _ (p.good _ (uf e)).2.1 (r.good _ (vh f)).2.1)
    have h := prefix_block G g hg i j ne (U ∪ V)
      (by rw [card_union_of_disjoint d,cu,cv]; exact t)
    rw [sum_union d,sum_union d] at h
    exact (p.sub uf lz).lose (r.sub vh (empty_subset _)) hg red ne
      (card_pos.mp (by omega)) rfl (h.resolve_right (by linarith [no U uf cu V vh cv]))
      (by omega)
  have zt : (∑ s ∈ T, g i s) ≤ 0 := sum_nonpos fun s h =>
    r.neg hg ne s (mem_union_right _ h)
  have bb := batch_bad bad ge pa pb ua al bl t fc zc hc (hg.cap i)
    (fun s h => r.neg hg ne s (mem_union_left _ h)) pay
  unfold Score at xs
  linarith only [bb,zt,xs]

private theorem trim (p : Pool G g X S i F ∅) (r : Pool G g X S j H T)
    (hg : Legal G g) (red : Reduced g X) (ne : i ≠ j)
    (nf : F.Nonempty)
    (size : F.card + H.card + T.card ≤ G.q i j + 1)
    (loss : (∑ s ∈ H, g j s) + (∑ s ∈ T, g j s) + ∑ s ∈ F, g j s ≤ 0) :
    ∃ U ⊆ F, 0 < U.card ∧
      (∑ s ∈ U, g i s) + (∑ s ∈ H, g i s) + ∑ s ∈ T, g i s ≤ 1 ∧
      (∑ s ∈ H, g j s) + (∑ s ∈ T, g j s) + ∑ s ∈ U, g j s ≤ 0 := by
  have eq (U : Finset W) (uf : U ⊆ F) (k : I) :
      ∑ s ∈ U ∪ (H ∪ T), g k s =
      ((∑ s ∈ H, g k s) + ∑ s ∈ T, g k s) + ∑ s ∈ U, g k s := by
    have d : Disjoint U (H ∪ T) := disjoint_left.mpr fun s a b =>
      ne (hg.single _ _ _ (p.good s (uf a)).2.1 (r.hits s b).2)
    rw [sum_union d,sum_union r.dis,add_comm]
  have pos : 0 < ((∑ s ∈ H, g i s) + ∑ s ∈ T, g i s) + ∑ s ∈ F, g i s := by
    obtain ⟨k,hk⟩ := red (F ∪ (H ∪ T))
      (union_subset (fun s e => (p.good s e).1) (fun s e => (r.hits s e).1))
      (nf.mono subset_union_left)
    by_cases ki : k = i
    · subst k; rwa [eq F Subset.rfl] at hk
    by_cases kj : k = j
    · subst k; rw [eq F Subset.rfl] at hk; exact (hk.not_ge loss).elim
    apply False.elim
    apply hk.not_ge
    apply sum_nonpos
    intro s e
    rcases mem_union.mp e with a|a
    · exact p.neg hg ki s (mem_union_left _ a)
    exact r.neg hg kj s a
  let good := F.powerset.filter fun U =>
    0 < ((∑ s ∈ H, g i s) + ∑ s ∈ T, g i s) + ∑ s ∈ U, g i s
  obtain ⟨U,hu,hmin⟩ := exists_min_image good card
    ⟨F,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,pos⟩⟩
  obtain ⟨uf,win⟩ := mem_filter.mp hu
  have sub := mem_powerset.mp uf
  have nt : U.Nonempty := by
    by_contra! empty
    rw [empty,sum_empty,add_zero,← sum_union r.dis] at win
    exact win.not_ge (sum_nonpos (r.neg hg ne))
  refine ⟨U,sub,card_pos.mpr nt,?_,?_⟩
  · obtain ⟨s,hs⟩ := nt
    have prev : ((∑ s ∈ H, g i s) + ∑ s ∈ T, g i s) + ∑ t ∈ U.erase s, g i t ≤ 0 :=
      le_of_not_gt fun h => (card_erase_lt_of_mem hs).not_ge (hmin _ (mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset s U).trans sub),h⟩))
    rw [← add_sum_erase _ _ hs]
    linarith only [prev,hg.cap i s]
  · have t := prefix_block G g hg i j ne (U ∪ (H ∪ T))
      ((card_union_le _ _).trans ((Nat.add_le_add (card_le_card sub)
        (card_union_le _ _)).trans (by omega)))
    rw [eq U sub,eq U sub] at t
    exact t.resolve_left win.not_ge

/-- A forbidden state descends by removing a single group scoring at most
one at the larger demand and nonpositively at the other demand. -/
private theorem descend (p : Pool G g X S i F Z) (r : Pool G g X S j H T)
    (hg : Legal G g) (red : Reduced g X) (ne : i ≠ j)
    (bad : Bad A B u v z w (G.q i j)) (ge : B ≤ A)
    (fc : F.card = A+u) (zc : Z.card = z) (hc : H.card = B+v) (tc : T.card = w)
    (xs : Score (g i) F Z H T A) (ys : Score (g j) H T F Z B) :
    ∃ (U V R : Finset W), U ⊆ F ∧ V ⊆ H ∧ R ⊆ T ∧
      (∃ u' v' w', Bad (A-1) B u' v' z w' (G.q i j) ∧
        (F \ U).card = A-1+u' ∧ (H \ V).card = B+v' ∧ (T \ R).card = w') ∧
      Score (g i) (F \ U) Z (H \ V) (T \ R) (A-1) ∧
      Score (g j) (H \ V) (T \ R) (F \ U) Z B := by
  have bp := bad.posB
  by_cases ha : 1 < A
  · obtain ⟨a,b,pa,au,ua,bv,vb,t,al,bl,aq⟩ := bad.cut ge
    have h := p.force r hg red ne bad ge fc zc hc xs pa (b := max 1 b)
      (by omega) ua al (by rwa [show max 1 b - 1 = b-1 by omega]) (by omega)
    obtain ⟨U,uf,cu,V,vh,cv,ly⟩ := h
    obtain ⟨R,rt,cr⟩ := exists_subset_card_eq (show min w (G.q i j+1-a-b) ≤ T.card by omega)
    have pu := p.sub uf (empty_subset _)
    have sel : ∃ L ⊆ H, L.card = b ∧
        (∑ s ∈ L, g j s) + (∑ s ∈ R, g j s) + ∑ s ∈ U, g j s ≤ 0 := by
      have sz : R.card + U.card + b ≤ G.q j i + 1 := by rw [G.symm j i]; omega
      by_cases bz : b = 0
      · obtain ⟨s,es⟩ := card_eq_one.mp (show V.card = 1 by omega)
        rw [es,sum_singleton] at ly
        rw [es] at vh
        refine ⟨∅,empty_subset _,by simp [bz],?_⟩
        rw [sum_empty,zero_add]
        exact (r.sub Subset.rfl rt).replace pu hg red ne.symm
          (singleton_subset_iff.mp vh) ly (by omega)
      have ve : V.card = b := by omega
      exact ⟨V,vh,ve,(r.sub vh rt).lose pu hg red ne.symm
        (card_pos.mp (by omega)) rfl ly (by omega)⟩
    obtain ⟨L,lh,cl,loss⟩ := sel
    obtain ⟨M,mu,pm,small,losej⟩ := pu.trim (r.sub lh rt) hg red ne
      (card_pos.mp (by omega)) (by omega) loss
    have mf := mu.trans uf
    have mc := card_le_card mu
    have next := bad.takeTrim ge ha pm (show M.card ≤ a by omega) bv vb t al
    refine ⟨M,L,R,mf,lh,rt,⟨_,_,_,next,?_,?_,?_⟩,?_,?_⟩
    · rw [card_sdiff_of_subset mf]; omega
    · rw [card_sdiff_of_subset lh]; omega
    · rw [card_sdiff_of_subset rt]; omega
    · unfold Score at xs ⊢
      rw [Nat.cast_sub (by omega : 1 ≤ A),Nat.cast_one]
      linarith only [xs,small,sum_sdiff (f := g i) mf,sum_sdiff (f := g i) lh,
        sum_sdiff (f := g i) rt]
    · unfold Score at ys ⊢
      linarith only [ys,losej,sum_sdiff (f := g j) mf,sum_sdiff (f := g j) lh,
        sum_sdiff (f := g j) rt]
  have eA : A = 1 := by omega
  have eB : B = 1 := by omega
  subst A B
  have one := bad.one
  have two := bad.swap.one
  obtain ⟨U,uf,cu,V,vh,cv,ly⟩ := p.force r hg red ne bad ge fc zc hc xs
    (a := u+1) (b := v+1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have eu := eq_of_subset_of_card_le uf (by omega)
  have ev := eq_of_subset_of_card_le vh (by omega)
  subst U V
  have n := r.lose (p.sub Subset.rfl (empty_subset _)) hg red ne.symm
    (card_pos.mp (by omega)) rfl ly (by rw [G.symm j i]; omega)
  have iz : (∑ s ∈ Z, g j s) ≤ 0 := sum_nonpos fun s h =>
    p.neg hg ne.symm s (mem_union_right _ h)
  unfold Score at ys
  rw [Nat.cast_one] at ys
  exfalso
  linarith only [ys,n,iz]


private theorem impossible (hg : Legal G g) (red : Reduced g X)
    (p : Pool G g X S i F Z) (r : Pool G g X S j H T) (ne : i ≠ j)
    (bad : Bad A B u v z w (G.q i j))
    (fc : F.card = A+u) (zc : Z.card = z) (hc : H.card = B+v) (tc : T.card = w)
    (xs : Score (g i) F Z H T A) (ys : Score (g j) H T F Z B) : False := by
  induction n : A+B using Nat.strong_induction_on generalizing A B u v z w F Z H T with
  | ind n ih =>
    rcases le_total B A with ge|ge
    · obtain ⟨U,V,R,uf,vh,rt,⟨u',v',w',bad',fc',hc',tc'⟩,xs',ys'⟩ :=
        p.descend r hg red ne bad ge fc zc hc tc xs ys
      have := bad.posA
      exact ih (A-1+B) (by omega)
        (p.sub (sdiff_subset (t := U)) Subset.rfl)
        (r.sub (sdiff_subset (t := V)) (sdiff_subset (t := R)))
        bad' fc' zc hc' tc' xs' ys' rfl
    · have bs := bad.swap
      rw [G.symm i j] at bs
      obtain ⟨U,V,R,uh,vf,rz,⟨u',v',w',bad',hc',fc',zc'⟩,ys',xs'⟩ :=
        r.descend p hg red ne.symm bs ge hc tc fc zc ys xs
      have b := bad'.swap
      rw [G.symm j i] at b
      have := bad.posB
      exact ih (A+(B-1)) (by omega)
        (p.sub (sdiff_subset (t := V)) (sdiff_subset (t := R)))
        (r.sub (sdiff_subset (t := U)) Subset.rfl)
        b fc' zc' hc' tc xs' ys' rfl

/-- One side may retain its tail as a demand. The two full prefixes
pay every external row, even when their individual gains vary. -/
theorem alternative (hg : Legal G g) (red : Reduced g X)
    (p : Pool G g X S i F Z) (r : Pool G g X S j H T) (ne : i ≠ j)
    (pa : 0 < A) (pb : 0 < B) (af : A ≤ F.card) (bh : B ≤ H.card)
    (xs : Score (g i) F Z H T A) (ys : Score (g j) H T F Z B) :
    (F.card + Z.card - A)*A + (H.card - B)*B ≥ G.q i j*A*B ∨
    (H.card + T.card - B)*B + (F.card - A)*A ≥ G.q j i*B*A := by
  by_contra! h
  apply impossible hg red p r ne (A := A) (B := B) (u := F.card-A)
    (v := H.card-B) (z := Z.card) (w := T.card) _ (by omega) rfl (by omega) rfl xs ys
  refine ⟨pa,pb,?_,?_⟩
  · rw [show F.card-A+Z.card = F.card+Z.card-A by omega]
    exact h.1
  · rw [show H.card-B+T.card = H.card+T.card-B by omega,add_comm,
      G.symm i j,mul_right_comm (G.q j i) A B]
    exact h.2

#print axioms alternative
end Replication.GraphMargin.Minimal.Pool
end

/- From DelayNormalize.lean -/

/-!
# Normalizing a strict residual demand

If the full score beats every selection of fewer than D positions,
divide by the D-th largest gain and cap the result at one. This makes
the largest D gains equal without losing the required strict score.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I W : Type*}

/-- The entire word beats every subset smaller than the row demand. -/
def Room (g : I → W → ℝ) (X : Finset W) (S : Finset I) (D : I → ℕ) : Prop :=
  ∀ i ∈ S, ∀ T ⊆ X, T.card < D i → ∑ w ∈ T, g i w < ∑ w ∈ X, g i w

private theorem room_cap (g : W → ℝ) (X : Finset W) (d : ℕ) (pos : 0 < d)
    (h : ∀ T ⊆ X, T.card < d → ∑ w ∈ T, g w < ∑ w ∈ X, g w) :
    ∃ c : ℝ, 0 < c ∧ (d : ℝ) - 1 < ∑ w ∈ X, min 1 (g w / c) ∧
      ∃ T ⊆ X, T.card = d ∧ ∀ w ∈ T, c ≤ g w := by
  classical
  induction d generalizing X with
  | zero => omega
  | succ d ih =>
    have win : 0 < ∑ w ∈ X, g w := by simpa using h ∅ (empty_subset _) (by simp)
    have nonempty : X.Nonempty := by
      by_contra! e
      rw [e, sum_empty] at win
      exact lt_irrefl _ win
    obtain ⟨v, hv, high⟩ := exists_max_image X g nonempty
    have positive : 0 < g v := by
      by_contra! z
      exact win.not_ge (sum_nonpos fun w hw => (high w hw).trans z)
    by_cases z : d = 0
    · subst d
      refine ⟨g v, positive, ?_, {v}, singleton_subset_iff.mpr hv, by simp, by simp⟩
      have eq : (∑ w ∈ X, min 1 (g w / g v)) = (∑ w ∈ X, g w) / g v := by
        conv_rhs => rw [div_eq_mul_inv, sum_mul]
        refine sum_congr rfl fun w hw => ?_
        rw [← div_eq_mul_inv]
        exact min_eq_right ((div_le_one positive).mpr (high w hw))
      rw [eq]
      simpa using div_pos win positive
    have room (T : Finset W) (sub : T ⊆ X.erase v) (small : T.card < d) :
        ∑ w ∈ T, g w < ∑ w ∈ X.erase v, g w := by
      have out : v ∉ T := fun e => notMem_erase _ _ (sub e)
      have b := h (insert v T) (insert_subset hv (sub.trans (erase_subset _ _)))
        (by rw [card_insert_of_notMem out]; omega)
      rw [sum_insert out, ← add_sum_erase X g hv] at b
      exact lt_of_add_lt_add_left b
    obtain ⟨c, hc, bound, T, sub, size, large⟩ := ih (X.erase v) (Nat.pos_of_ne_zero z) room
    have out : v ∉ T := fun e => notMem_erase _ _ (sub e)
    have inside := sub.trans (erase_subset _ _)
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < T.card by omega)
    have le := (large u hu).trans (high u (inside hu))
    refine ⟨c, hc, ?_, insert v T, insert_subset hv inside, by rw [card_insert_of_notMem out, size], ?_⟩
    · rw [← add_sum_erase X _ hv, min_eq_left ((one_le_div hc).mpr le)]
      push_cast
      linarith
    · intro w hw
      rcases mem_insert.mp hw with rfl | e
      · exact le
      · exact large w e

variable [Fintype W] {G : Graph I} {g : I → W → ℝ}
  {X : Finset W} {S : Finset I} {D : I → ℕ}

/-- Normalize all active rows at once. Capping can only decrease
the scaled scores, so tests with arbitrary repetitions are preserved. -/
theorem normalize (hg : Legal G g) (pos : ∀ i ∈ S, 0 < D i) (h : Room g X S D) :
    ∃ g', Legal G g' ∧ (∀ i ∈ S, (D i : ℝ) - 1 < ∑ w ∈ X, g' i w) ∧
      ∀ i ∈ S, ∃ T ⊆ X, T.card = D i ∧ ∀ w ∈ T, g' i w = 1 := by
  classical
  have pick (i : I) : ∃ c : ℝ, 0 < c ∧ (i ∈ S →
      (D i : ℝ) - 1 < ∑ w ∈ X, min 1 (g i w / c) ∧
        ∃ T ⊆ X, T.card = D i ∧ ∀ w ∈ T, c ≤ g i w) := by
    by_cases hi : i ∈ S
    · obtain ⟨c, hc, b⟩ := room_cap (g i) X _ (pos i hi) (h i hi)
      exact ⟨c, hc, fun _ => b⟩
    exact ⟨1, one_pos, fun e => (hi e).elim⟩
  choose c pc cap using pick
  let u := fun (i : I) w => min 1 (g i w / c i)
  have positive (i : I) (w : W) (b : 0 < u i w) : 0 < g i w := by
    by_contra! e
    exact b.not_ge ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg e (pc i).le))
  have lose (v : W → ℕ) (i : I) (e : (∑ w, g i w * (v w : ℝ)) ≤ 0) :
      (∑ w, u i w * (v w : ℝ)) ≤ 0 := by
    calc
      _ ≤ ∑ w, g i w / c i * (v w : ℝ) :=
        sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
      _ = (∑ w, g i w * (v w : ℝ)) / c i := by
        simp only [div_mul_eq_mul_div]
        simp only [div_eq_mul_inv, sum_mul]
      _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg e (pc i).le
  refine ⟨u, ⟨fun _ _ => min_le_left _ _, ?_, ?_⟩, fun i hi => (cap i hi).1, ?_⟩
  · exact fun i j w a b => hg.single i j w (positive i w a) (positive j w b)
  · exact fun i j ne v len => (hg.block i j ne v len).imp (lose v i) (lose v j)
  · intro i hi
    obtain ⟨T, sub, size, large⟩ := (cap i hi).2
    exact ⟨T, sub, size, fun w hw => min_eq_left ((one_le_div (pc i)).mpr (large w hw))⟩

#print axioms normalize
end Replication.GraphMargin
end

/- From DelayExtract.lean -/

/-!
# The least residual demand after a full payment

Keep all hits which pay every external row. Among the others, take
a smallest set which together with the paying hits beats the original
threshold and all losses from the other endpoint. The cardinality
of this smallest set is a valid demand on the remaining positions.
-/
noncomputable section
namespace Replication.GraphMargin.Minimal
open Finset
open scoped Classical
variable {I W : Type*} {G : Graph I} {g : I → W → ℝ}
variable {X : Finset W} {S : Finset I} {i j : I} {d : ℕ}

/-- Positions owned by one row. -/
def P (g : I → W → ℝ) (X : Finset W) (i : I) := X.filter fun w => 0 < g i w

lemma mem_P {w : W} : w ∈ P g X i ↔ w ∈ X ∧ 0 < g i w := mem_filter

lemma P_sub : P g X i ⊆ X := filter_subset _ _

variable [Fintype W] [DecidableEq W]

omit [DecidableEq W] in
lemma P_disjoint (hg : Legal G g) (ne : i ≠ j) : Disjoint (P g X i) (P g X j) :=
  disjoint_left.mpr fun _ h h' => ne (hg.single _ _ _ (mem_P.mp h).2 (mem_P.mp h').2)

/-- The selected unpaid hits both beat the pairwise threshold and
supply a valid residual demand when their endpoint is retained. -/
theorem extract (hg : Legal G g) (red : Reduced g X) (ne : i ≠ j) (out : i ∉ S)
    (win : (d : ℝ) - 1 < ∑ w ∈ X, g i w) (pos : 0 < d)
    (units : ∃ T ⊆ X, T.card = d ∧ ∀ w ∈ T, g i w = 1)
    (head : ∃ u ∈ X, 0 < g i u ∧ (∀ w ∈ X, g i w ≤ g i u) ∧ Full G g X S i u) :
    ∃ F Z, Pool G g X S i F Z ∧ d ≤ F.card ∧
      ((d : ℝ) - 1 < (∑ w ∈ F, g i w) + (∑ w ∈ Z, g i w) + ∑ w ∈ P g X j, g i w) ∧
      (∀ T ⊆ X \ (F ∪ P g X j), T.card < Z.card →
        ∑ w ∈ T, g i w < ∑ w ∈ X \ (F ∪ P g X j), g i w) := by
  classical
  let F := (P g X i).filter (Full G g X S i)
  have fi : F ⊆ P g X i := filter_subset _ _
  have fsub := fi.trans P_sub
  have good (w) (h : w ∈ F) : w ∈ X ∧ 0 < g i w ∧ Full G g X S i w :=
    ⟨fsub h,(mem_P.mp (fi h)).2,(mem_filter.mp h).2⟩
  have size : d ≤ F.card := by
    obtain ⟨T,ts,c,ones⟩ := units
    obtain ⟨u,hx,hp,_,full⟩ := head
    rw [← c]
    apply card_le_card
    intro v hv
    have p : 0 < g i v := by rw [ones v hv]; exact one_pos
    refine mem_filter.mpr ⟨mem_P.mpr ⟨ts hv,p⟩,?_⟩
    apply transfer_full hg red (singleton_subset_iff.mpr hx) (mem_singleton_self _)
      hp full out _ _ p
    · rw [sum_singleton,ones _ hv]
      exact hg.cap _ _
    · intro k hk w hw
      rw [mem_singleton.mp hw]
      exact le_of_not_gt fun a => out ((hg.single _ _ _ a hp) ▸ hk)
    · intro k e
      rw [sum_singleton]
      exact le_of_not_gt fun a => e (hg.single _ _ _ a hp)
  have _nf := card_pos.mp (pos.trans_le size)
  have dis : Disjoint F (P g X j) := (P_disjoint hg ne).mono_left fi
  have sub := union_subset fsub (P_sub (g := g) (X := X) (i := j))
  let Y := X \ (F ∪ P g X j)
  have room := sum_sdiff (f := g i) sub
  rw [sum_union dis] at room
  let A := Y.filter fun w => 0 < g i w
  let L := A.powerset.filter fun Z =>
    (d : ℝ) - 1 < (∑ w ∈ F, g i w) + (∑ w ∈ Z, g i w) + ∑ w ∈ P g X j, g i w
  have upper (T : Finset W) : (∑ w ∈ T, g i w) ≤
      ∑ w ∈ T.filter (fun w => 0 < g i w), g i w := by
    rw [sum_filter]
    apply sum_le_sum
    intro w _
    split
    · exact le_rfl
    · exact le_of_not_gt (by assumption)
  have nl : L.Nonempty := by
    refine ⟨A,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,?_⟩⟩
    have high : (∑ w ∈ Y, g i w) ≤ ∑ w ∈ A, g i w := upper Y
    unfold Y at high
    linarith
  obtain ⟨Z,hz,least⟩ := exists_min_image L card nl
  obtain ⟨az,scores⟩ := mem_filter.mp hz
  have pool : Pool G g X S i F Z := by
    refine ⟨out,good,?_⟩
    intro w hw
    obtain ⟨wy,wp⟩ := mem_filter.mp (mem_powerset.mp az hw)
    obtain ⟨wx,no⟩ := mem_sdiff.mp wy
    exact ⟨wx,wp,fun q => no (mem_union_left _ (mem_filter.mpr ⟨mem_P.mpr ⟨wx,wp⟩,q⟩))⟩
  refine ⟨F,Z,pool,size,scores,?_⟩
  intro T ts tc
  by_contra! bad
  let U := T.filter fun w => 0 < g i w
  have ua : U ⊆ A := fun w h => mem_filter.mpr
    ⟨ts (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have high : (∑ w ∈ T, g i w) ≤ ∑ w ∈ U, g i w := upper T
  exact (lt_of_le_of_lt (card_filter_le _ _) tc).not_ge
    (least U (mem_filter.mpr ⟨mem_powerset.mpr ua,by linarith⟩))

#print axioms extract
end Replication.GraphMargin.Minimal
end

/- From DelaySupply.lean -/

/-!
# External payments from a removed source

An initial strict integer threshold and any number of fully paid edges
give a lower bound on the number of hits needed in the remaining set.
-/
noncomputable section
namespace Replication.GraphMargin.Minimal
open Finset
variable {I W : Type*} [DecidableEq W] {G : Graph I} {g : I → W → ℝ}
variable {S : Finset I} {X U V Y : Finset W} {i j k : I}

private lemma extend_payments (hk : k ∈ S) (full : ∀ w ∈ U, Full G g X S i w)
    (d : ℕ) (b : ℝ) (bound : ∀ T ⊆ X, T.card ≤ d → ∑ w ∈ T, g k w ≤ b) :
    ∀ T ⊆ X, T.card ≤ d + U.card * G.q i k →
      (∑ w ∈ T, g k w) + ∑ w ∈ U, g k w ≤ b := by
  induction U using Finset.induction_on with
  | empty => simpa using bound
  | @insert u U nu ih =>
    intro T ts tc
    rw [card_insert_of_notMem nu, Nat.succ_mul] at tc
    obtain ⟨A,at',ac⟩ := exists_subset_card_eq (show min T.card (G.q i k) ≤ T.card from min_le_left _ _)
    let P := A.filter fun w => 0 < g k w
    have pa : P ⊆ A := filter_subset _ _
    have pc : P.card ≤ G.q i k := (card_le_card pa).trans (by omega)
    have pay := full u (mem_insert_self _ _) k hk P (pa.trans (at'.trans ts))
      (fun w hw => (mem_filter.mp hw).2) pc
    have neg : ∑ w ∈ A \ P, g k w ≤ 0 := by
      apply sum_nonpos
      intro w hw
      obtain ⟨a,n⟩ := mem_sdiff.mp hw
      exact le_of_not_gt fun p => n (mem_filter.mpr ⟨a,p⟩)
    have rest := ih (fun w h => full w (mem_insert_of_mem h)) (T \ A)
      (sdiff_subset.trans ts) (by rw [card_sdiff_of_subset at']; omega)
    rw [sum_insert nu]
    linarith [sum_sdiff (f := g k) pa,sum_sdiff (f := g k) at']

/-- Removing two groups of fully paying positions raises the required
number of remaining hits on each external row. Further nonpositive
positions on that row may also be discarded. -/
theorem supply [Fintype W] (hg : Legal G g)
    (ui : U ⊆ X) (vj : V ⊆ X) (dis : Disjoint U V)
    (fu : ∀ w ∈ U, Full G g X S i w) (fv : ∀ w ∈ V, Full G g X S j w)
    (ys : Y ⊆ X \ (U ∪ V)) (k : I) (hk : k ∈ S)
    (neg : ∀ w ∈ (X \ (U ∪ V)) \ Y, g k w ≤ 0)
    (d : ℕ) (hd : 0 < d) (old : (d : ℝ) - 1 < ∑ w ∈ X, g k w)
    (T : Finset W) (ts : T ⊆ Y) (tc : T.card < d + U.card * G.q i k + V.card * G.q j k) :
    (∑ w ∈ T, g k w) < ∑ w ∈ Y, g k w := by
  have base (A : Finset W) (_ : A ⊆ X) (ac : A.card ≤ d - 1) :
      ∑ w ∈ A, g k w ≤ (d : ℝ) - 1 := by
    have e : (A.card : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast ac
    rw [Nat.cast_sub hd,Nat.cast_one] at e
    exact (sum_le_sum (s := A) fun w _ => hg.cap k w).trans (by simpa using e)
  have left := extend_payments hk fu (d-1) _ base
  have right := extend_payments hk fv (d-1 + U.card * G.q i k)
    ((d : ℝ) - 1 - ∑ w ∈ U, g k w)
    (fun A s c => le_sub_iff_add_le.mpr (left A s c)) T
    ((ts.trans ys).trans sdiff_subset) (by omega)
  have all := sum_sdiff (f := g k) (union_subset ui vj)
  rw [sum_union dis] at all
  linarith [sum_sdiff (f := g k) ys,sum_nonpos neg]

#print axioms supply
end Replication.GraphMargin.Minimal
end

/- From DelayInsert.lean -/

/-!
# Inserting a pair into a priced order

Prices count paths starting at a vertex. Inserting a new first vertex
leaves all other prices unchanged. A transferable payment on a pair
allows either orientation, chosen by comparing prices per unit demand.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

variable {I : Type*}

/-- An order read from the prices. Adjacent vertices cannot tie. -/
def Price (G : Graph I) (S : Finset I) (p : I → ℕ) : Prop :=
  ∀ i ∈ S, p i = 1 + ∑ k ∈ S, if p k ≤ p i then G.q i k * p k else 0

namespace Price
variable {G : Graph I} {R S : Finset I} {p : I → ℕ} {i j : I}

theorem lower (hp : Price G S p) (hi : i ∈ S) (hj : j ∈ S)
    (h : 0 < G.q i j) (le : p j ≤ p i) : p j < p i := by
  have s := single_le_sum (s := S)
    (f := fun k => if p k ≤ p i then G.q i k * p k else 0)
    (fun _ _ => Nat.zero_le _) hj
  simp only [ite_eq_left le] at s
  have := (Nat.le_mul_of_pos_left (p j) h).trans s
  exact lt_of_lt_of_eq (lt_of_le_of_lt this (lt_add_of_pos_left _ Nat.one_pos)) (hp i hi).symm

private def recost (G : Graph I) (R : Finset I) (p : I → ℕ) (i : I) : ℕ :=
  1 + ∑ k ∈ R, if _h : p k < p i then G.q i k * recost G R p k else 0
termination_by p i

theorem restrict (hp : Price G S p) (sub : R ⊆ S) :
    ∃ u, Price G R u ∧ ∀ i ∈ R, u i ≤ p i := by
  let u := recost G R p
  have step (i : I) : u i = 1 + ∑ k ∈ R, if p k < p i then G.q i k * u k else 0 := by
    unfold u
    conv_lhs => rw [recost]
    simp only [dite_eq_ite]
  have edge (i j : I) (hj : j ∈ R) (hq : 0 < G.q i j) (h : p j < p i) : u j < u i := by
    have s := single_le_sum (s := R)
      (f := fun k => if p k < p i then G.q i k * u k else 0)
      (fun _ _ => Nat.zero_le _) hj
    simp only [ite_eq_left h] at s
    have := (Nat.le_mul_of_pos_left (u j) hq).trans s
    exact lt_of_lt_of_eq (lt_of_le_of_lt this (lt_add_of_pos_left _ Nat.one_pos)) (step i).symm
  refine ⟨u, ?_, ?_⟩
  · intro i hi
    refine (step i).trans (congrArg (1 + ·) (sum_congr rfl ?_))
    intro k hk
    by_cases hq : 0 < G.q i k
    · by_cases h : p k < p i
      · rw [ite_eq_left h, ite_eq_left (edge i k hk hq h).le]
      have q : 0 < G.q k i := by rwa [G.symm]
      have lt := hp.lower (sub hk) (sub hi) q (le_of_not_gt h)
      rw [ite_eq_right h, ite_eq_right (edge k i hi q lt).not_ge]
    simp [Nat.eq_zero_of_not_pos hq]
  · intro i hi
    induction i using (measure p).wf.induction with
    | h i ih =>
      refine (step i).trans_le (le_trans (Nat.add_le_add_left ?_ _) (hp i (sub hi)).symm.le)
      refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
      intro k hk
      by_cases h : p k < p i
      · rw [ite_eq_left h, ite_eq_left h.le]
        exact Nat.mul_le_mul_left _ (ih k h hk)
      rw [ite_eq_right h]
      exact Nat.zero_le _

variable [DecidableEq I]

/-- A new first vertex sees all vertices already present. -/
theorem one (hp : Price G R p) (hi : i ∉ R) :
    ∃ u, Price G (insert i R) u ∧ u i = 1 + ∑ k ∈ R, G.q i k * p k ∧
      ∀ k ∈ R, u k = p k := by
  let u := fun k => if k = i then 1 + ∑ l ∈ R, G.q i l * p l else p k
  have old (k : I) (hk : k ∈ R) : u k = p k :=
    ite_eq_right (show k ≠ i by rintro rfl; exact hi hk)
  have head : u i = 1 + ∑ k ∈ R, G.q i k * p k := ite_eq_left rfl
  have edge (k : I) (hk : k ∈ R) (h : 0 < G.q i k) : u k < u i := by
    rw [head, old k hk]
    have := (Nat.le_mul_of_pos_left (p k) h).trans
      (single_le_sum (s := R) (f := fun r => G.q i r * p r) (fun _ _ => Nat.zero_le _) hk)
    exact lt_of_le_of_lt this (lt_add_of_pos_left _ Nat.one_pos)
  refine ⟨u, ?_, head, old⟩
  intro k hk
  rw [sum_insert hi]
  rcases mem_insert.mp hk with rfl|hk
  · simp only [G.diag, zero_mul, ite_self, zero_add]
    refine head.trans (congrArg (1 + ·) (sum_congr rfl ?_))
    intro l hl
    by_cases h : 0 < G.q k l
    · rw [ite_eq_left (edge l hl h).le, old l hl]
    simp [Nat.eq_zero_of_not_pos h]
  · have z : (if u i ≤ u k then G.q k i * u i else 0) = 0 := by
      by_cases h : 0 < G.q i k
      · rw [ite_eq_right (edge k hk h).not_ge]
      simp [G.symm k i, Nat.eq_zero_of_not_pos h]
    rw [z, zero_add, old k hk]
    refine (hp k hk).trans (congrArg (1 + ·) (sum_congr rfl ?_))
    intro l hl
    rw [old l hl]

private theorem bill {q A B a b t x X Y : ℕ}
    (hA : 0 < A) (hB : 0 < B) (ha : A ≤ a) (hb : B ≤ b)
    (h : (a + t - A) * A + (b - B) * B ≥ q * A * B) (hx : x ≤ X) :
    A * x + B * (Y + q * x) ≤ a * X + b * Y + t * x ∨
    A * (X + q * Y) + B * Y ≤ a * X + b * Y + t * x := by
  have e : (a + t - A) + A = a + t := Nat.sub_add_cancel (by omega)
  have f : (b - B) + B = b := Nat.sub_add_cancel hb
  have g := Nat.mul_le_mul_right x e.le
  have u := Nat.mul_le_mul_right Y f.le
  rcases le_total (B * x) (A * Y) with hxy|hyx
  · left
    have z : B * q * x ≤ (a + t - A) * x + (b - B) * Y := by
      apply le_of_mul_le_mul_left _ hA
      have d := Nat.mul_le_mul_right x h
      have r := Nat.mul_le_mul_left (b - B) hxy
      nlinarith only [d, r]
    nlinarith only [z, g, u, Nat.mul_le_mul_left a hx]
  · right
    have z : A * q * Y ≤ (a + t - A) * x + (b - B) * Y := by
      apply le_of_mul_le_mul_left _ hB
      have d := Nat.mul_le_mul_right Y h
      have r := Nat.mul_le_mul_left (a + t - A) hyx
      nlinarith only [d, r]
    have d : A * X + a * x ≤ a * X + A * x := by
      nlinarith only [
        Nat.mul_le_mul_left (a - A) hx, Nat.mul_le_mul_right X (Nat.sub_add_cancel ha).le,
        Nat.mul_le_mul_right x (Nat.sub_add_cancel ha).ge]
    nlinarith only [z, g, u, d]

private theorem extend (hp : Price G (insert i R) p) (hi : i ∉ R) (hj : j ∉ R)
    (ne : i ≠ j) :
    ∃ u, Price G (insert j (insert i R)) u ∧
      u j = (1 + ∑ k ∈ R, G.q j k * p k) + G.q i j * p i ∧
      u i = p i ∧ ∀ k ∈ R, u k = p k := by
  obtain ⟨u, hu, head, old⟩ := hp.one (i := j) (by simp [ne.symm, hj])
  refine ⟨u, hu, ?_, old i (mem_insert_self _ _), fun k hk => old k (mem_insert_of_mem hk)⟩
  rw [head, sum_insert hi, G.symm j i]
  omega

/-- Reinsert the deleted vertex. The other endpoint already belongs
to the residual graph with remaining demand t. -/
theorem pair {A B a b t : ℕ} (hp : Price G (insert i R) p)
    (hi : i ∉ R) (hj : j ∉ R) (ne : i ≠ j) (D : I → ℕ)
    (hA : 0 < A) (hB : 0 < B) (ha : A ≤ a) (hb : B ≤ b)
    (h : (a + t - A) * A + (b - B) * B ≥ G.q i j * A * B) :
    ∃ u, Price G (insert j (insert i R)) u ∧
      A * u i + B * u j + (∑ k ∈ R, D k * u k) ≤
        a + b + t * p i + ∑ k ∈ R, (D k + a * G.q i k + b * G.q j k) * p k := by
  let X := 1 + ∑ k ∈ R, G.q i k * p k
  let Y := 1 + ∑ k ∈ R, G.q j k * p k
  have hx : p i ≤ X := by
    have e := hp i (mem_insert_self _ _)
    rw [sum_insert hi] at e
    simp only [G.diag, zero_mul, ite_self, zero_add] at e
    refine e.trans_le (Nat.add_le_add_left (sum_le_sum ?_) _)
    intro k _
    split <;> omega
  have finish (u : I → ℕ) (hu : Price G (insert j (insert i R)) u)
      (old : ∀ k ∈ R, u k ≤ p k)
      (bound : A * u i + B * u j ≤ a * X + b * Y + t * p i) :
      ∃ v, Price G (insert j (insert i R)) v ∧
        A * v i + B * v j + (∑ k ∈ R, D k * v k) ≤
          a + b + t * p i + ∑ k ∈ R, (D k + a * G.q i k + b * G.q j k) * p k := by
    refine ⟨u, hu, le_trans (add_le_add bound (show (∑ k ∈ R, D k * u k) ≤
        ∑ k ∈ R, D k * p k from sum_le_sum fun k hk => Nat.mul_le_mul_left _ (old k hk))) ?_⟩
    unfold X Y
    simp only [mul_add, add_mul, mul_one, sum_add_distrib, mul_assoc, mul_sum]
    omega
  rcases bill hA hB ha hb h hx (Y := Y) with left | right
  · obtain ⟨u, hu, uj, ui, old⟩ := hp.extend hi hj ne
    exact finish u hu (fun k hk => (old k hk).le) (by rw [ui, uj]; exact left)
  · obtain ⟨v, hv, small⟩ := hp.restrict (subset_insert i R)
    obtain ⟨w, hw, wj, keep⟩ := hv.one hj
    obtain ⟨u, hu, ui, uj, old⟩ := hw.extend hj hi ne.symm
    have le (k : I) (hk : k ∈ R) : w k ≤ p k := (keep k hk).trans_le (small k hk)
    have wy : w j ≤ Y := wj.trans_le
      (Nat.add_le_add_left (sum_le_sum fun k hk => Nat.mul_le_mul_left _ (small k hk)) _)
    have ux : u i ≤ X + G.q i j * Y := by
      rw [ui, G.symm j i]
      exact add_le_add (Nat.add_le_add_left
        (sum_le_sum fun k hk => Nat.mul_le_mul_left _ (le k hk)) _) (Nat.mul_le_mul_left _ wy)
    rw [insert_comm i j R] at hu
    exact finish u hu (fun k hk => (old k hk).trans_le (le k hk))
      ((add_le_add (Nat.mul_le_mul_left _ ux)
        (Nat.mul_le_mul_left _ (uj.trans_le wy))).trans right)

/-- The same exchange when both vertices have been deleted. -/
theorem both {A B a b : ℕ} (hp : Price G R p)
    (hi : i ∉ R) (hj : j ∉ R) (ne : i ≠ j) (D : I → ℕ)
    (hA : 0 < A) (hB : 0 < B) (ha : A ≤ a) (hb : B ≤ b)
    (h : (a - A) * A + (b - B) * B ≥ G.q i j * A * B) :
    ∃ u, Price G (insert j (insert i R)) u ∧
      A * u i + B * u j + (∑ k ∈ R, D k * u k) ≤
        a + b + ∑ k ∈ R, (D k + a * G.q i k + b * G.q j k) * p k := by
  obtain ⟨v, hv, _, old⟩ := hp.one hi
  obtain ⟨u, hu, le⟩ := hv.pair (t := 0) hi hj ne D hA hB ha hb h
  simp only [zero_mul, add_zero] at le
  refine ⟨u, hu, le.trans_eq (congrArg (a + b + ·) (sum_congr rfl ?_))⟩
  intro k hk
  rw [old k hk]

#print axioms lower
#print axioms restrict
#print axioms one
#print axioms pair
#print axioms both
end Price
end Replication.GraphMargin
end

/- From DelayInduct.lean -/

/-!
# Induction on the number of positions

The induction hypothesis accepts arbitrary new demands on a shorter
word. Normalization supplies unit hits. A nonempty subset losing on
every row can then be deleted without lowering any score.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

variable {I W : Type*} [Fintype W] {G : Graph I}

/-- A score strictly exceeding the demand minus one beats every
selection of fewer positions than the demand. -/
theorem room_of_score {g : I → W → ℝ} {X : Finset W} {S : Finset I} {D : I → ℕ}
    (hg : Legal G g) (win : ∀ i ∈ S, (D i : ℝ) - 1 < ∑ w ∈ X, g i w) :
    Room g X S D := by
  intro i hi T _ small
  have size : (T.card : ℝ) + 1 ≤ D i := by exact_mod_cast (show T.card + 1 ≤ D i from small)
  calc
    _ ≤ ∑ _w ∈ T, (1 : ℝ) := sum_le_sum fun w _ => hg.cap i w
    _ = T.card := by simp
    _ < ∑ w ∈ X, g i w := by linarith [win i hi]

/-- It suffices to prove the induction step on reduced words with
unit top hits on every active row. -/
theorem room_induct
    (ready : ∀ (S : Finset I) (D : I → ℕ) (X : Finset W) (g : I → W → ℝ),
      S.Nonempty → Legal G g → (∀ i ∈ S, 0 < D i) →
      (∀ i ∈ S, (D i : ℝ) - 1 < ∑ w ∈ X, g i w) →
      (∀ i ∈ S, ∃ T ⊆ X, T.card = D i ∧ ∀ w ∈ T, g i w = 1) →
      Minimal.Reduced g X →
      (∀ (S' : Finset I) (D' : I → ℕ) (Y : Finset W), Y.card < X.card →
        (∀ i ∈ S', 0 < D' i) → Room g Y S' D' →
        ∃ p, Price G S' p ∧ ∑ i ∈ S', D' i * p i ≤ Y.card) →
      ∃ p, Price G S p ∧ ∑ i ∈ S, D i * p i ≤ X.card)
    (g : I → W → ℝ) (X : Finset W) (S : Finset I) (D : I → ℕ)
    (hg : Legal G g) (pos : ∀ i ∈ S, 0 < D i) (h : Room g X S D) :
    ∃ p, Price G S p ∧ ∑ i ∈ S, D i * p i ≤ X.card := by
  classical
  induction X using (measure (@card W)).wf.induction generalizing g S D with
  | h X ih =>
    by_cases nonempty : S.Nonempty
    · obtain ⟨u, legal, win, units⟩ := normalize hg pos h
      by_cases red : Minimal.Reduced u X
      · refine ready S D X u nonempty legal pos win units red ?_
        intro S' D' Y lt p r
        exact ih Y lt u S' D' legal p r
      unfold Minimal.Reduced at red
      push Not at red
      obtain ⟨V, sub, ne, bad⟩ := red
      have lt : (X \ V).card < X.card := by
        rw [card_sdiff_of_subset sub]
        have := card_le_card sub
        have := card_pos.mpr ne
        omega
      have remain : ∀ i ∈ S, (D i : ℝ) - 1 < ∑ w ∈ X \ V, u i w := by
        intro i hi
        linarith [sum_sdiff (f := u i) sub, bad i, win i hi]
      obtain ⟨p, hp, b⟩ := ih (X \ V) lt u S D legal pos (room_of_score legal remain)
      exact ⟨p, hp, b.trans lt.le⟩
    · rw [not_nonempty_iff_eq_empty.mp nonempty]
      exact ⟨fun _ => 0, by simp [Price], by simp⟩

#print axioms room_of_score
#print axioms room_induct
end Replication.GraphMargin
end

/- From DelayResolve.lean -/

/-!
# Removing a source and restoring its price

A single full hit is enough to transfer the payment to every unit hit.
For a pair the two-row bound permits deleting just one endpoint while
retaining an extra demand at the other. The orientation is decided
after the shorter problem has been solved.
-/
noncomputable section
namespace Replication.GraphMargin.Minimal
open Finset
open scoped Classical

variable {I W : Type*} [Fintype W] [DecidableEq W] [DecidableEq I]
  {G : Graph I} {g : I → W → ℝ} {X : Finset W} {S R : Finset I} {D : I → ℕ}
  {i j : I} {F Z H T : Finset W}

def FitsPrice (G : Graph I) (S : Finset I) (D : I → ℕ) (n : ℕ) : Prop :=
  ∃ p, Price G S p ∧ ∑ i ∈ S, D i * p i ≤ n

private def Shorter (G : Graph I) (g : I → W → ℝ) (X : Finset W) : Prop :=
  ∀ (S' : Finset I) (D' : I → ℕ) (Y : Finset W), Y.card < X.card →
    (∀ i ∈ S', 0 < D' i) → Room g Y S' D' → FitsPrice G S' D' Y.card

private theorem singleton_step (hg : Legal G g) (red : Reduced g X)
    (pos : ∀ i ∈ S, 0 < D i) (win : ∀ i ∈ S, (D i : ℝ)-1 < ∑ w ∈ X, g i w)
    (ih : Shorter G g X) (hi : i ∈ S)
    (units : ∃ U ⊆ X, U.card = D i ∧ ∀ w ∈ U, g i w = 1)
    (head : ∃ u ∈ X, 0 < g i u ∧ (∀ v ∈ X, g i v ≤ g i u) ∧ Full G g X (S.erase i) i u) :
    FitsPrice G S D X.card := by
  obtain ⟨U,ux,cu,unit⟩ := units
  obtain ⟨u,hu,pu,_,full⟩ := head
  have paid (w) (hw : w ∈ U) : Full G g X (S.erase i) i w := by
    refine transfer_full hg red (singleton_subset_iff.mpr hu) (mem_singleton_self _)
      pu full (notMem_erase i S) ?_ ?_ (by rw [unit w hw]; exact one_pos) ?_
    · intro k hk a ha
      rw [mem_singleton.mp ha]
      exact le_of_not_gt fun z => (mem_erase.mp hk).1 (hg.single _ _ _ z pu)
    · intro k ne
      rw [sum_singleton]
      exact le_of_not_gt fun z => ne (hg.single _ _ _ z pu)
    · rw [sum_singleton,unit w hw]
      exact hg.cap i u
  let L := fun k => D k + D i * G.q i k
  have left := card_sdiff_of_subset ux
  have pi := pos i hi
  have cx := card_le_card ux
  have less : (X \ U).card < X.card := by omega
  have room : Room g (X \ U) (S.erase i) L := by
    intro k hk A sa ca
    have sk := (mem_erase.mp hk).2
    refine supply (j := i) hg ux (empty_subset _) (disjoint_empty_right _)
      paid (by simp) (by simp) k hk (by simp) (D k) (pos k sk) (win k sk) A sa ?_
    simpa [cu,L] using ca
  obtain ⟨p,hp,b⟩ := ih _ _ _ less (fun k hk =>
    (pos k (mem_erase.mp hk).2).trans_le (Nat.le_add_right _ _)) room
  obtain ⟨t,ht,te,old⟩ := hp.one (notMem_erase i S)
  rw [insert_erase hi] at ht
  refine ⟨t,ht,?_⟩
  rw [← add_sum_erase _ _ hi,te]
  have eq : ∑ k ∈ S.erase i, D k * t k = ∑ k ∈ S.erase i, D k * p k :=
    sum_congr rfl fun k hk => by rw [old k hk]
  rw [eq]
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum] at b
  rw [Nat.mul_add,Nat.mul_one]
  omega

omit [DecidableEq I] in
private theorem score_pool (hg : Legal G g) (ne : i ≠ j)
    (r : Pool G g X R j H T)
    (xs : (D i : ℝ)-1 < (∑ w ∈ F,g i w) + (∑ w ∈ Z,g i w) + ∑ w ∈ P g X j,g i w) :
    Pool.Score (g i) F Z H T (D i) := by
  have sub : H ∪ T ⊆ P g X j := fun w h => mem_P.mpr (r.hits w h)
  have m : (∑ w ∈ P g X j,g i w) ≤ ∑ w ∈ H ∪ T,g i w := by
    have neg : ∑ w ∈ P g X j \ (H ∪ T), g i w ≤ 0 := sum_nonpos fun w hw =>
      le_of_not_gt fun a => ne (hg.single _ _ _ a (mem_P.mp (mem_sdiff.mp hw).1).2)
    linarith only [neg,sum_sdiff (f := g i) sub]
  rw [sum_union r.dis] at m
  unfold Pool.Score
  linarith only [m,xs]


private theorem pair_step (hg : Legal G g)
    (pos : ∀ i ∈ S, 0 < D i) (win : ∀ i ∈ S, (D i : ℝ)-1 < ∑ w ∈ X, g i w)
    (ih : Shorter G g X) (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j)
    (eq : S = insert j (insert i R))
    (p : Pool G g X R i F Z) (r : Pool G g X R j H T)
    (af : D i ≤ F.card) (bh : D j ≤ H.card)
    (retain : ∀ U ⊆ X \ (F ∪ P g X j), U.card < Z.card →
        ∑ w ∈ U, g i w < ∑ w ∈ X \ (F ∪ P g X j), g i w)
    (bound : (F.card + Z.card - D i)*D i + (H.card - D j)*D j ≥ G.q i j*D i*D j) :
    FitsPrice G S D X.card := by
  let Y := X \ (F ∪ P g X j)
  have fi : F ⊆ P g X i := fun w e => mem_P.mpr ⟨(p.good w e).1,(p.good w e).2.1⟩
  have hj' : H ⊆ P g X j := fun w e => mem_P.mpr ⟨(r.good w e).1,(r.good w e).2.1⟩
  have dis := (P_disjoint (X := X) hg ne).mono_left fi
  have old : F.card + H.card + Y.card ≤ X.card := by
    have n := card_sdiff_add_card_eq_card (union_subset (fi.trans P_sub)
      (P_sub (g := g) (X := X) (i := j)))
    rw [card_union_of_disjoint dis] at n
    have := card_le_card hj'
    unfold Y
    omega
  have less : Y.card < X.card := by have := pos i hi; omega
  have sub : R ⊆ S := eq.symm ▸ ((subset_insert i R).trans (subset_insert j _))
  let L := fun k => D k + F.card * G.q i k + H.card * G.q j k
  have lp : ∀ k ∈ R, 0 < L k := by
    intro k hk
    have := pos k (sub hk)
    unfold L
    omega
  have room : Room g Y R L := by
    intro k hk
    refine supply hg (fi.trans P_sub) (hj'.trans P_sub) (dis.mono_right hj')
      (fun w hw => (p.good w hw).2.2) (fun w hw => (r.good w hw).2.2)
      (sdiff_subset_sdiff Subset.rfl (union_subset_union Subset.rfl hj')) k hk ?_
      (D k) (pos k (sub hk)) (win k (sub hk))
    intro w hw
    obtain ⟨hw',ny⟩ := mem_sdiff.mp hw
    obtain ⟨wx,no⟩ := mem_sdiff.mp hw'
    have e : w ∈ P g X j := by
      by_contra out
      exact ny (mem_sdiff.mpr ⟨wx,fun b => (mem_union.mp b).elim
        (fun h => no (mem_union_left _ h)) out⟩)
    exact le_of_not_gt fun h => r.out ((hg.single _ _ _ h (mem_P.mp e).2) ▸ hk)
  have nj : j ∉ insert i R := by simp [ne.symm,r.out]
  unfold FitsPrice
  rw [eq]
  by_cases z : Z.card = 0
  · obtain ⟨s,hs,cost⟩ := ih R L Y less lp room
    rw [z,add_zero] at bound
    obtain ⟨t,ht,c⟩ := hs.both p.out r.out ne D (pos i hi) (pos j hj) af bh bound
    refine ⟨t,ht,?_⟩
    rw [sum_insert nj,sum_insert p.out]
    unfold L at cost
    omega
  let E := Function.update L i Z.card
  have stay : Room g Y (insert i R) E := by
    intro k hk
    rcases mem_insert.mp hk with h|h
    · subst k
      simpa only [E, Function.update_self] using retain
    have ki : k ≠ i := fun e => p.out (e ▸ h)
    simpa only [E, Function.update_of_ne ki] using room k h
  have ep : ∀ k ∈ insert i R, 0 < E k := by
    intro k hk
    rcases mem_insert.mp hk with h|h
    · subst k; simp [E,Nat.pos_of_ne_zero z]
    have ki : k ≠ i := fun e => p.out (e ▸ h)
    simpa only [E, Function.update_of_ne ki] using lp k h
  obtain ⟨s,hs,cost⟩ := ih _ _ _ less ep stay
  obtain ⟨t,ht,c⟩ := hs.pair p.out r.out ne D (pos i hi) (pos j hj) af bh bound
  refine ⟨t,ht,?_⟩
  rw [sum_insert nj,sum_insert p.out]
  have same : (∑ k ∈ R, E k * s k) = ∑ k ∈ R, L k * s k := by
    refine sum_congr rfl fun k hk => ?_
    rw [show E k = L k from Function.update_of_ne (fun e : k = i => p.out (e ▸ hk)) _ _]
  rw [sum_insert p.out,same,show E i = Z.card from Function.update_self _ _ _] at cost
  unfold L at cost
  omega


/-- The induction step for arbitrary positive demands on the active rows. -/
theorem resolve (G : Graph I) (S : Finset I) (D : I → ℕ) (X : Finset W) (g : I → W → ℝ)
    (ns : S.Nonempty) (hg : Legal G g) (pos : ∀ i ∈ S, 0 < D i)
    (win : ∀ i ∈ S, (D i : ℝ)-1 < ∑ w ∈ X, g i w)
    (units : ∀ i ∈ S, ∃ U ⊆ X, U.card = D i ∧ ∀ w ∈ U, g i w = 1)
    (red : Reduced g X)
    (ih : ∀ (S' : Finset I) (D' : I → ℕ) (Y : Finset W), Y.card < X.card →
        (∀ i ∈ S', 0 < D' i) → Room g Y S' D' →
        ∃ p, Price G S' p ∧ ∑ i ∈ S', D' i * p i ≤ Y.card) :
    ∃ p, Price G S p ∧ ∑ i ∈ S, D i * p i ≤ X.card := by
  have hits (i) (hi : i ∈ S) : ∃ w ∈ X, 0 < g i w := by
    obtain ⟨U,ux,cu,unit⟩ := units i hi
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < U.card by rw [cu]; exact pos i hi)
    exact ⟨w,ux hw,by rw [unit w hw]; exact one_pos⟩
  rcases source hg red S ns hits with ⟨i,hi,one⟩ |
    ⟨i,hi,j,hj,ne,u,ux,v,vx,ui,vj,topi,topj,fi,fj⟩
  · exact singleton_step hg red pos win ih hi (units i hi) one
  let R := (S.erase i).erase j
  have ni : i ∉ R := by simp [R]
  have nj : j ∉ R := notMem_erase _ _
  have eq : S = insert i (insert j R) := by
    unfold R
    rw [insert_erase (mem_erase.mpr ⟨ne.symm,hj⟩),insert_erase hi]
  obtain ⟨F,Z,p,af,xs,remi⟩ := extract hg red ne ni (win i hi) (pos i hi)
    (units i hi) ⟨u,ux,ui,topi,fi⟩
  obtain ⟨H,T,r,bh,ys,remj⟩ := extract hg red ne.symm nj (win j hj) (pos j hj)
    (units j hj) ⟨v,vx,vj,topj,fj⟩
  rcases Pool.alternative hg red p r ne (pos i hi) (pos j hj) af bh
      (score_pool hg ne r xs) (score_pool hg ne.symm p ys) with b|b
  · exact pair_step hg pos win ih hi hj ne (eq.trans (insert_comm _ _ _)) p r af bh remi b
  · exact pair_step hg pos win ih hj hi ne.symm eq r p bh af remj b

omit [DecidableEq W] [DecidableEq I] in
theorem room_price (G : Graph I) (g : I → W → ℝ) (X : Finset W) (S : Finset I) (D : I → ℕ)
    (hg : Legal G g) (pos : ∀ i ∈ S, 0 < D i) (h : Room g X S D) :
    ∃ p, Price G S p ∧ ∑ i ∈ S, D i * p i ≤ X.card := by
  classical
  exact room_induct (resolve G) g X S D hg pos h

#print axioms resolve
#print axioms room_price
end Replication.GraphMargin.Minimal
end

/- From DelayFinish.lean -/

/-!
# From residual demands to the order bound

An injective ranking refining the prices gives precisely the same path
counts. On the expanded word, strict victory is the demand-one case of
the subset condition.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
universe u v

theorem Price.order {I : Type u} [Fintype I] {G : Graph I} {p : I → ℕ}
    (h : Price G univ p) : ∃ f, Function.Injective f ∧ paths G f = p := by
  let e := Fintype.equivFin I
  let f := fun i => p i * Fintype.card I + (e i).val
  have inc (i j : I) (lt : p i < p j) : f i < f j := by
    have a := Nat.mul_le_mul_right (Fintype.card I) lt
    rw [Nat.succ_mul] at a
    have := (e i).isLt
    unfold f
    omega
  refine ⟨f, ?_, ?_⟩
  · intro i j he
    rcases lt_trichotomy (p i) (p j) with lt | eq | gt
    · exact ((inc i j lt).ne he).elim
    · unfold f at he
      rw [eq] at he
      exact e.injective (Fin.ext (Nat.add_left_cancel he))
    exact ((inc j i gt).ne he.symm).elim
  · funext i
    induction i using (measure f).wf.induction with
    | h i ih =>
      rw [paths]
      refine Eq.trans (congrArg (1 + ·) (sum_congr rfl ?_)) (h i (mem_univ _)).symm
      intro j _
      by_cases b : f j < f i
      · have le : p j ≤ p i := le_of_not_gt fun g => (inc i j g).asymm b
        rw [dite_eq_left b, ite_eq_left le, ih j b]
      rw [dite_eq_right b]
      by_cases q : 0 < G.q i j
      · exact (ite_eq_right fun le => b (inc j i (h.lower (mem_univ i) (mem_univ j) q le))).symm
      simp [Nat.eq_zero_of_not_pos q]

/-- The unrestricted delay lower bound follows from the priced
inequality on arbitrary sets of remaining rows and positions. -/
theorem order_of_room
    (step : ∀ (I : Type u) (W : Type v) [Fintype I] [Fintype W]
      (G : Graph I) (g : I → W → ℝ) (X : Finset W) (S : Finset I) (D : I → ℕ),
      Legal G g → (∀ i ∈ S, 0 < D i) → Room g X S D →
        ∃ p, Price G S p ∧ ∑ i ∈ S, D i * p i ≤ X.card) : OrderLower.{u,v} := by
  intro I J _ _ G g hg w hw
  obtain ⟨legal, win, size⟩ := positions G g hg w hw
  let b := fun i (a : Σ j, Fin (w j)) => g i a.1
  have room : Room b univ univ (fun _ => 1) := by
    intro i _ T _ small
    change T.card < 1 at small
    have z := card_eq_zero.mp (show T.card = 0 by omega)
    rw [z, sum_empty]
    exact win i
  obtain ⟨p, hp, bound⟩ := step I _ G b univ univ (fun _ => 1) legal (fun _ _ => one_pos) room
  obtain ⟨f, hf, eq⟩ := hp.order
  refine ⟨f, hf, ?_⟩
  simp only [one_mul, card_univ, size] at bound
  rw [eq]
  exact bound

#print axioms Price.order
#print axioms order_of_room
end Replication.GraphMargin
end

/- From DelayEquality.lean -/

/-!
# Unrestricted integer delay equals the minimum weighted path count

The lower bound applies to every legal table, with no condition on
how the positive gains of a row vary. It implies the priced theorem
with independent input demands by the earlier amplification argument.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
open scoped Classical
universe u v
variable {I : Type u} [Fintype I]

/-- The universal lower bound posed in SplitDichotomy. -/
theorem unrestricted_order_lower : OrderLower.{u,v} :=
  order_of_room fun _ _ _ _ => Minimal.room_price

theorem unrestricted_priced_lower : PricedLower.{u,v} :=
  order_iff_priced.mp unrestricted_order_lower

/-- A single ordered table attains the minimum against every finite
legal table, including arbitrary unequal positive gains. -/
theorem unrestricted_delay (G : Graph I) :
    ∃ f, Cheapest G f ∧ Legal G (gains (ordered G f)) ∧
      (∀ i, ∑ j, gains (ordered G f) i j * (paths G f j : ℝ) = 1) ∧
      ∀ {J : Type v} [Fintype J] (g : I → J → ℝ), Legal G g →
        ∀ w : J → ℕ, (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) →
          (∑ i, paths G f i) ≤ ∑ j, w j := by
  obtain ⟨f,hf⟩ := exists_cheapest G
  refine ⟨f,hf,legal_gains (order_form G f hf.1),unit_totals G f,?_⟩
  intro J _ g hg w hw
  obtain ⟨t,ht,b⟩ := unrestricted_order_lower I J G g hg w hw
  exact (hf.2 t ht).trans b

/-- Minimum over finite probe types in the vertex universe. The lower
bound above also compares probe types in any other universe. -/
def integerDelay (G : Graph I) : ℕ :=
  sInf {n | ∃ (J : Type u) (_ : Fintype J) (g : I → J → ℝ) (w : J → ℕ),
    Legal G g ∧ (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) ∧ ∑ j, w j = n}

def pathMinimum (G : Graph I) : ℕ :=
  sInf {n | ∃ f : I → ℕ, Function.Injective f ∧ ∑ i, paths G f i = n}

/-- M(G) = P(G) for every finite symmetric natural weighted graph. -/
theorem integerDelay_eq_pathMinimum (G : Graph I) : integerDelay G = pathMinimum G := by
  obtain ⟨f,hf,hg,unit,bound⟩ := unrestricted_delay.{u,u} G
  have actual : integerDelay G = ∑ i, paths G f i := by
    apply IsLeast.csInf_eq
    refine ⟨⟨I,inferInstance,_,_,hg,?_,rfl⟩,?_⟩
    · intro i; rw [unit]; exact one_pos
    · rintro _ ⟨J,j,g,w,leg,win,rfl⟩
      exact bound g leg w win
  rw [actual]
  symm
  apply IsLeast.csInf_eq
  refine ⟨⟨f,hf.1,rfl⟩,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact hf.2 t ht

#print axioms unrestricted_order_lower
#print axioms unrestricted_priced_lower
#print axioms unrestricted_delay
#print axioms integerDelay_eq_pathMinimum
end Replication.GraphMargin
end
