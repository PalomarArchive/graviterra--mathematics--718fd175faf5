module

public import TetraStereo.Projector

@[expose] public section

/-! # Deleting vertices without disconnecting the induced graph -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Graviterra.Spring.Network
open Matrix
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

omit [Fintype Ω] [DecidableEq ι]

omit [Fintype ι] [DecidableEq Ω] in
theorem reverse {x y : Ω} (h : B.Adj x y) : B.Adj y x := by
  obtain ⟨i,(⟨p,q⟩|⟨q,p⟩)⟩ := h
  · exact ⟨i,Or.inr ⟨q,p⟩⟩
  · exact ⟨i,Or.inl ⟨p,q⟩⟩

theorem along (h : B.Adj a b) (ha : a ∈ S) (hb : b ∈ S) {x : Ω → ℝ}
    (f : ∀ i ∈ B.edges S, x (B.l i) = x (B.r i)) : x a = x b := by
  obtain ⟨i,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ := h
  · exact f i (B.mem_edges.mpr ⟨ha,hb⟩)
  · exact (f i (B.mem_edges.mpr ⟨hb,ha⟩)).symm

theorem center (ha : a ∈ S) (h : ∀ b ∈ S, a ≠ b → B.Adj a b) : B.Joined S := by
  intro x f b hb d hd
  have e (u : Ω) (hu : u ∈ S) : x a = x u := by
    by_cases z : a = u
    · rw [z]
    exact B.along (h u hu z) ha hu f
  exact (e b hb).symm.trans (e d hd)

theorem clique_join (h : B.Clique S) : B.Joined S := by
  intro x f a ha b hb
  by_cases z : a = b
  · rw [z]
  exact B.along (h a ha b hb z) ha hb f

theorem grow (hs : B.Joined S) (ha : a ∈ S) (h : B.Adj a b) : B.Joined (insert b S) := by
  intro x f d hd e he
  have r (u) (hu : u ∈ insert b S) : x a = x u := by
    rcases Finset.mem_insert.mp hu with rfl|hh
    · exact B.along h (Finset.mem_insert_of_mem ha) (Finset.mem_insert_self _ _) f
    exact hs x (fun i hi => f i (B.edge_sub (Finset.subset_insert _ _) hi)) _ ha _ hh
  exact (r d hd).symm.trans (r e he)

theorem boundary (hs : B.Joined S) (sub : T ⊆ S) (ha : a ∈ T) (hb : b ∈ S) (hn : b ∉ T) :
    ∃ x ∈ T, ∃ y ∈ S, y ∉ T ∧ B.Adj x y := by
  by_contra! h
  have z := hs (fun i => if i ∈ T then 1 else 0) (by
    intro i hi
    obtain ⟨l,r⟩ := B.mem_edges.mp hi
    split_ifs with hl hr hr
    · rfl
    · exact (h _ hl _ r hr ⟨i,Or.inl ⟨rfl,rfl⟩⟩).elim
    · exact (h _ hr _ l hl ⟨i,Or.inr ⟨rfl,rfl⟩⟩).elim
    · rfl) a (sub ha) b hb
  simp [ha,hn] at z

theorem almost {T : Finset Ω} (hs : B.Joined S) (sub : T ⊆ S) (ht : B.Joined T)
    (ha : a ∈ T) (hne : T ≠ S) :
    ∃ U, ∃ y ∉ U, S = insert y U ∧ B.Joined U ∧ a ∈ U := by
  have gap : ¬ S ⊆ T := fun h => hne (Finset.Subset.antisymm sub h)
  obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp gap
  obtain ⟨u,hu,y,hy,hn,he⟩ := B.boundary hs sub ha hx hx'
  by_cases z : insert y T = S
  · exact ⟨T,y,hn,z.symm,ht,ha⟩
  exact almost hs (Finset.insert_subset hy sub) (B.grow ht hu he)
    (Finset.mem_insert_of_mem ha) z
termination_by S.card - T.card
decreasing_by
  have e := Finset.card_lt_card (show T ⊂ S from ⟨sub,gap⟩)
  rw [Finset.card_insert_of_notMem hn]
  omega

theorem drop (hs : B.Joined S) (ha : a ∈ S) (hb : b ∈ S) (ne : b ≠ a) :
    ∃ U, ∃ y ∉ U, S = insert y U ∧ B.Joined U ∧ a ∈ U := by
  apply B.almost hs (Finset.singleton_subset_iff.mpr ha)
    (B.clique_join (by simp [Clique])) (Finset.mem_singleton_self _)
  intro eq
  rw [← eq,Finset.mem_singleton] at hb
  exact ne hb

end Graviterra.Spring.Network
end

/-! # An augmented diagonal profile survives the zero-weight specialization -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Graviterra.Spring.Network
open Matrix
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

open Polynomial

abbrev Depth (Ω : Type) [Fintype Ω] := Fin (Fintype.card Ω + 1)

variable {κ : Type} {A : Finset κ} {c : κ → ℝ} {v : κ → Ω → ℝ}

theorem freeze (h : ∀ n : Depth Ω, n.val ≠ 0 →
    ∑ i ∈ A, c i * B.reading S w n.val (v i) = 0)
    {q : ℝ[X]} (hq : q.natDegree ≤ Fintype.card Ω) :
    ∑ i ∈ A, c i * (v i ⬝ᵥ aeval (B.block S w) q *ᵥ v i) =
      q.eval 0 * ∑ i ∈ A, c i * (v i ⬝ᵥ v i) := by
  rw [aeval_eq_sum_range' (show q.natDegree < Fintype.card Ω + 1 by omega)]
  simp only [sum_mulVec,smul_mulVec,dotProduct_sum,dotProduct_smul,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_zero,one_mulVec,coeff_zero_eq_eval_zero]
    ring
  intro n hn hn'
  have he := congrArg (q.coeff n * ·) (h ⟨n,Finset.mem_range.mp hn⟩ hn')
  simp only [Finset.mul_sum,mul_zero,reading] at he
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
  ring

def pin (S : Finset Ω) (a : Ω) := B.c a ^ 2 - (B.total S)⁻¹

def site (S : Finset Ω) (w : ι → ℝ) (n : Depth Ω) (i : Ω) :=
  if n.val = 0 then B.pin S i else B.reading S w n.val (B.point i)

theorem zero_row (hs : B.Joined S) (hw : ∀ i, 0 < w i)
    {c : Ω → ℝ} (h : ∀ n : Depth Ω, n.val ≠ 0 →
      ∑ i ∈ S, c i * B.reading S w n.val (B.point i) = 0) :
    ∑ i ∈ S, c i * B.pin S i = 0 := by
  obtain ⟨q,hq,hz,hk⟩ := kernel_polynomial (stiffness_selfadjoint B.vec (B.part S w))
  have he := B.freeze h hq
  apply (mul_eq_zero.mp (show q.eval 0 * (∑ i ∈ S, c i * B.pin S i) = 0 from ?_)).resolve_left hz
  conv_rhs => rw [← sub_self (q.eval 0 * ∑ i ∈ S, c i * (B.point i ⬝ᵥ B.point i))]
  conv_rhs => rhs; rw [← he]
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [B.site_diag hs hw q hk hi,self,pin]
  ring

def Sites (S : Finset Ω) (w : ι → ℝ) (r : Ω → ℝ) : Prop :=
  ∀ c : Ω → ℝ, (∑ i ∈ S, c i * r i = 0) →
    (∀ n : Depth Ω, ∑ i ∈ S, c i * B.site S w n i = 0) → ∀ i ∈ S, c i = 0

theorem often_sites {r : Ω → ℝ} (h : B.Sites S w r) : Often fun z => B.Sites S z r := by
  let R (z : ι → ℝ) : Option (Depth Ω) → Ω → ℝ
    | none => r
    | some n => B.site S z n
  have p (n : Option (Depth Ω)) (i : Ω) :
      ∃ f : MvPolynomial ι ℝ, ∀ z, MvPolynomial.eval z f = R z n i := by
    cases n with
    | none => exact ⟨MvPolynomial.C (r i),fun _ => MvPolynomial.eval_C _⟩
    | some n =>
      by_cases hn : n.val = 0
      · exact ⟨MvPolynomial.C (B.pin S i),fun _ => by simp [R,site,hn]⟩
      · simpa only [R,site,ite_eq_right hn] using B.read_poly S n.val (B.point i)
  obtain ⟨f,hf,hz⟩ := often_rank (w := w) S R p (fun c eq => h c (eq none) (fun n => eq (some n)))
  refine ⟨f,hf,fun z he c hc eq => hz z he c ?_⟩
  rintro (_|n)
  · exact hc
  · exact eq n

theorem Sites.positive {r c : Ω → ℝ} (s : B.Sites S w r) (hs : B.Joined S)
    (hw : ∀ i, 0 < w i) (hc : ∑ i ∈ S, c i * r i = 0)
    (eq : ∀ n : Depth Ω, n.val ≠ 0 →
      ∑ i ∈ S, c i * B.reading S w n.val (B.point i) = 0) : ∀ i ∈ S, c i = 0 := by
  apply s c hc
  intro n
  by_cases hn : n.val = 0
  · simpa only [site,ite_eq_left hn] using B.zero_row hs hw eq
  · simpa only [site,ite_eq_right hn] using eq n hn

end Graviterra.Spring.Network
end

/-! # Rooted and unrooted diagonal separation by a weak attachment -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Graviterra.Spring.Network
open Matrix
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

theorem site_step (hs : B.Joined S) (hw : ∀ i, 0 < w i) (hd : d ∉ S)
    {r : Ω → ℝ} (s : B.Sites S w r)
    (choice : r d = 0 ∨ ((∀ i, r i = 1) ∧ B.mass d ≠ B.total S))
    (ne : S.Nonempty) :
    B.Sites (insert d S) (B.part S w) r := by
  intro c hx eq
  rw [Finset.sum_insert hd] at hx
  have pre (n : Depth Ω) (hn : n.val ≠ 0) :
      ∑ i ∈ S, c i * B.reading S w n.val (B.point i) = 0 := by
    have h := eq n
    have z : B.reading S w n.val (B.point d) = 0 := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [reading,hj,pow_succ,← mulVec_mulVec,B.off hd,mulVec_zero,dotProduct_zero]
    have ee (i : Ω) : B.site (insert d S) (B.part S w) n i =
        B.reading S w n.val (B.point i) := by
      rw [site,ite_eq_right hn,reading,B.block_reduce (Finset.subset_insert _ _),reading]
    simpa only [Finset.sum_insert hd,ee,z,mul_zero,zero_add] using h
  have h0 : c d * B.pin (insert d S) d +
      ∑ i ∈ S, c i * B.pin (insert d S) i = 0 := by
    simpa only [site,Finset.sum_insert hd,Fin.val_zero,ite_true] using eq 0
  have cx : ∑ i ∈ S, c i * r i = 0 := by
    rcases choice with e|⟨hr,hn⟩
    · simpa only [e,mul_zero,zero_add] using hx
    simp only [hr,mul_one] at hx ⊢
    have e := B.zero_row hs hw pre
    simp only [pin,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul] at h0 e
    have hh : (∑ i ∈ S, c i) * (B.c d ^ 2 - (B.total S)⁻¹) = 0 := by
      rw [show c d = -(∑ i ∈ S, c i) from eq_neg_of_add_eq_zero_left hx] at h0
      linear_combination e - h0
    apply (mul_eq_zero.mp hh).resolve_right
    intro k
    apply hn
    rw [mass,sub_eq_zero.mp k,inv_inv]
  have sep := s.positive B hs hw cx pre
  rw [Finset.sum_eq_zero (fun i hi => by rw [sep i hi,zero_mul]),add_zero] at h0
  have pin : B.pin (insert d S) d ≠ 0 := by
    intro he
    have e : B.mass d = B.total (insert d S) := by
      rw [mass,sub_eq_zero.mp he,inv_inv]
    rw [total,Finset.sum_insert hd] at e
    exact (B.total_pos ne).ne (add_eq_left.mp e.symm).symm
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl|hi
  · exact (mul_eq_zero.mp h0).resolve_right pin
  exact sep i hi

theorem rooted (hs : B.Joined S) (ha : a ∈ S) :
    Often fun w => B.Sites S w (Pi.single a 1) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∃ b ∈ S, b ≠ a
    · obtain ⟨b,hb,ne⟩ := h
      obtain ⟨U,y,hy,rfl,hu,hua⟩ := B.drop hs ha hb ne
      obtain ⟨w,hw,s⟩ := (ih U (Finset.ssubset_insert hy) hu hua).pick
      exact B.often_sites (B.site_step hu hw hy s
        (Or.inl (Pi.single_eq_of_ne (show y ≠ a from fun e => hy (e.symm ▸ hua)) _)) ⟨a,hua⟩)
    push Not at h
    have e : S = {a} := Finset.eq_singleton_iff_unique_mem.mpr ⟨ha,h⟩
    subst S
    apply B.often_sites (w := fun _ => 1)
    intro c hx _ i hi
    rw [Finset.mem_singleton] at hi
    subst i
    simpa using hx

end Graviterra.Spring.Network
end

/-! # A full site matrix for every unequal clique -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Graviterra.Spring.Network
open Matrix
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

theorem singleton_sites (a : Ω) :
    Often fun w => B.Sites {a} w (fun _ => 1) := by
  apply B.often_sites (w := fun _ => 1)
  intro c hx _ i hi
  rw [Finset.mem_singleton] at hi
  subst i
  simpa using hx

theorem largest (hs : B.Clique S) (ha : a ∈ S) (hb : b ∈ S)
    (lt : B.mass b < B.mass a) (mx : ∀ j ∈ S, B.mass j ≤ B.mass a) :
    Often fun w => B.Sites S w (fun _ => 1) := by
  have ne : b ≠ a := fun e => lt.ne (congrArg B.mass e)
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∃ d ∈ S, d ≠ a ∧ d ≠ b
    · obtain ⟨d,hd,da,db⟩ := h
      have hda : a ∈ S.erase d := Finset.mem_erase.mpr ⟨da.symm,ha⟩
      have hdb : b ∈ S.erase d := Finset.mem_erase.mpr ⟨db.symm,hb⟩
      have sub := Finset.erase_subset d S
      have he : B.Clique (S.erase d) := fun x hx y hy => hs x (sub hx) y (sub hy)
      obtain ⟨w,hw,s⟩ := (ih _ (Finset.erase_ssubset hd) he hda hdb
        (fun j hj => mx _ (sub hj))).pick
      have hlt : B.mass a < B.total (S.erase d) :=
        Finset.single_lt_sum ne hda hdb (B.mass_pos _) (fun k _ _ => (B.mass_pos k).le)
      rw [← Finset.insert_erase hd]
      exact B.often_sites (B.site_step (B.clique_join he) hw (Finset.notMem_erase _ _) s
        (Or.inr ⟨fun _ => rfl,(lt_of_le_of_lt (mx d hd) hlt).ne⟩) ⟨_,hda⟩)
    push Not at h
    have e : S = insert b {a} := by
      ext i
      simp only [Finset.mem_insert,Finset.mem_singleton]
      constructor
      · intro hi
        exact or_iff_not_imp_right.mpr (h i hi)
      rintro (rfl|rfl)
      · exact hb
      · exact ha
    obtain ⟨w,hw,s⟩ := (B.singleton_sites a).pick
    rw [e]
    exact B.often_sites (B.site_step (B.clique_join (by simp [Clique])) hw
      (by simpa using ne) s (Or.inr ⟨fun _ => rfl,by simpa [total] using lt.ne⟩)
        (Finset.singleton_nonempty _))

theorem unequal (hs : B.Clique S) (ha : a ∈ S) (hb : b ∈ S) (h : B.mass a ≠ B.mass b) :
    Often fun w => B.Sites S w (fun _ => 1) := by
  obtain ⟨d,hd,mx⟩ := S.exists_max_image B.mass ⟨a,ha⟩
  rcases (mx a ha).lt_or_eq with e|e
  · exact B.largest hs hd ha e mx
  exact B.largest hs hd hb ((mx b hb).lt_of_ne (fun eq => h (e.trans eq.symm))) mx

end Graviterra.Spring.Network
end

/-! # A polynomial test for every induced subgraph, with isolation of a new star -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Graviterra.Spring.Network
open Matrix
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

open Polynomial

def row (S : Finset Ω) (w : ι → ℝ) (p : Depth Ω) (i : ι) :=
  B.reading S w p.val (B.vec i)

def Pairs (S : Finset Ω) (w : ι → ℝ) : Prop :=
  ∀ c : ι → ℝ, (∀ p q, ∑ i ∈ B.edges S, c i * B.row S w p i * B.row S w q i = 0) →
    ∀ i ∈ B.edges S, c i = 0

theorem often_pairs (h : B.Pairs S w) : Often fun z => B.Pairs S z := by
  let R (z : ι → ℝ) (p : Depth Ω × Depth Ω) (i : ι) :=
    B.row S z p.1 i * B.row S z p.2 i
  have pol (p : Depth Ω × Depth Ω) (i : ι) : ∃ f : MvPolynomial ι ℝ,
      ∀ z, MvPolynomial.eval z f = R z p i := by
    obtain ⟨f,hf⟩ := B.read_poly S p.1.val (B.vec i)
    obtain ⟨g,hg⟩ := B.read_poly S p.2.val (B.vec i)
    exact ⟨f*g,fun z => by rw [map_mul,hf,hg]; rfl⟩
  obtain ⟨f,hf,hz⟩ := often_rank (w := w) (B.edges S) R pol
    (fun c eq => h c (fun p q => by simpa only [R,← mul_assoc] using eq (p,q)))
  exact ⟨f,hf,fun z he c hc => hz z he c fun p =>
    by simpa only [R,← mul_assoc] using hc p.1 p.2⟩

def fresh (S : Finset Ω) (d : Ω) := B.edges (insert d S) \ B.edges S

def neighbor (d : Ω) (i : ι) := if B.l i = d then B.r i else B.l i

omit [Fintype Ω] in
theorem corner {i : ι} (he : i ∈ B.fresh S d) :
    B.neighbor d i ∈ S ∧
      ((B.l i = d ∧ B.r i = B.neighbor d i) ∨ (B.r i = d ∧ B.l i = B.neighbor d i)) := by
  obtain ⟨hi,hj⟩ := Finset.mem_sdiff.mp he
  rw [mem_edges] at hi hj
  by_cases l : B.l i = d
  · have ne : B.r i ≠ d := (B.apart i).symm.trans_eq l
    exact ⟨by simpa [neighbor,l] using (Finset.mem_insert.mp hi.2).resolve_left ne,
      Or.inl ⟨l,by simp [neighbor,l]⟩⟩
  have h := (Finset.mem_insert.mp hi.1).resolve_left l
  exact ⟨by simpa [neighbor,l] using h,
    Or.inr ⟨(Finset.mem_insert.mp hi.2).resolve_right (fun h' => hj ⟨h,h'⟩),
    by simp [neighbor,l]⟩⟩

omit [Fintype Ω] in
theorem neighbor_unique {i j : ι} (hi : i ∈ B.fresh S d) (hj : j ∈ B.fresh S d)
    (h : B.neighbor d i = B.neighbor d j) : i = j := by
  apply B.simple
  rcases (B.corner hi).2 with ⟨a,b⟩|⟨a,b⟩ <;> rcases (B.corner hj).2 with ⟨c,e⟩|⟨c,e⟩ <;>
    simp [a,b,c,e,h]

theorem fresh_eval {i : ι} (he : i ∈ B.fresh S d) (M : Matrix Ω Ω ℝ) :
    B.vec i ⬝ᵥ M *ᵥ B.vec i =
      (B.point (B.neighbor d i) - B.point d) ⬝ᵥ M *ᵥ (B.point (B.neighbor d i) - B.point d) := by
  unfold vec
  rcases (B.corner he).2 with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b,← neg_sub (B.point (B.neighbor d i)),mulVec_neg,neg_dotProduct,dotProduct_neg,
      neg_neg]
  rw [a,b]

theorem fresh_row (hd : d ∉ S) {i : ι} (he : i ∈ B.fresh S d) (p : Depth Ω) :
    B.row S w p i = if p.val = 0 then B.c (B.neighbor d i)^2 + B.c d^2
      else B.reading S w p.val (B.point (B.neighbor d i)) := by
  have ne : B.neighbor d i ≠ d := fun e => hd (e ▸ (B.corner he).1)
  rw [row,reading,B.fresh_eval he]
  split
  · next h => rw [h,pow_zero,one_mulVec,sub_dotProduct,dotProduct_sub,dotProduct_sub,
      self,self,B.distinct ne,B.distinct ne.symm]; ring
  next h =>
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero h
    have e : B.block S w ^ p.val *ᵥ B.point d = 0 := by
      rw [hn,pow_succ,← mulVec_mulVec,B.off hd,mulVec_zero]
    rw [reading,mulVec_sub,e,sub_zero,sub_dotProduct,B.power_symm _ _ _ (B.point d),
      e,dotProduct_zero,sub_zero]

end Graviterra.Spring.Network
end

/-! # A kernel contraction kills the old columns exactly -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Graviterra.Spring.Network
open Matrix
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

open Polynomial

omit [Fintype Ω] in
theorem decompose (S : Finset Ω) (d : Ω) (f : ι → ℝ) :
    ∑ i ∈ B.edges (insert d S), f i = (∑ i ∈ B.fresh S d, f i) + ∑ i ∈ B.edges S, f i :=
  (Finset.sum_sdiff (B.edge_sub (Finset.subset_insert d S))).symm

theorem contract (hs : B.Joined S) (hw : ∀ i, 0 < w i) (hd : d ∉ S) {c : ι → ℝ}
    (eq : ∀ p, ∑ i ∈ B.edges (insert d S), c i * B.row S w p i = 0) :
    ∑ i ∈ B.fresh S d, c i = 0 := by
  obtain ⟨q,hq,hz,hk⟩ := kernel_polynomial (stiffness_selfadjoint B.vec (B.part S w))
  have e := B.freeze (S := S) (w := w) (v := B.vec) (A := B.edges (insert d S)) (c := c)
    (fun p _ => eq p) hq
  have f : ∑ i ∈ B.edges (insert d S), c i * (B.vec i ⬝ᵥ B.vec i) = 0 := by
    simpa only [row,reading,Fin.val_zero,pow_zero,one_mulVec] using eq 0
  have zero (i) (hi : i ∈ B.edges S) : B.vec i ⬝ᵥ aeval (B.block S w) q *ᵥ B.vec i = 0 := by
    have h := B.mem_edges.mp hi
    rw [show B.vec i ⬝ᵥ aeval (B.block S w) q *ᵥ B.vec i =
      (B.point (B.l i) - B.point (B.r i)) ⬝ᵥ aeval (B.block S w) q *ᵥ B.vec i from rfl,sub_dotProduct,
      sub_eq_zero]
    exact B.shape hs hw (hk _) h.1 h.2
  rw [f,mul_zero,B.decompose,Finset.sum_eq_zero (s := B.edges S)
    (fun i hi => by rw [zero i hi,mul_zero]),add_zero] at e
  have g : (∑ i ∈ B.fresh S d, c i) * (q.eval 0 * ((B.total S)⁻¹ + B.c d^2)) = 0 := by
    rw [Finset.sum_mul]
    refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) e
    rw [B.fresh_eval hi,B.projected_edge hs hw q hk (B.corner hi).1 hd]
  have pos : 0 < B.c d := B.pos d
  have nn : 0 ≤ B.total S := Finset.sum_nonneg fun i _ => (B.mass_pos i).le
  exact (mul_eq_zero.mp g).resolve_right (mul_ne_zero hz (by positivity))

def lift (S : Finset Ω) (d : Ω) (c : ι → ℝ) (a : Ω) :=
  ∑ i ∈ B.fresh S d, if B.neighbor d i = a then c i else 0

omit [Fintype Ω] in
theorem lift_sum (S : Finset Ω) (d : Ω) (c : ι → ℝ) (f : Ω → ℝ) :
    ∑ a ∈ S, B.lift S d c a * f a = ∑ i ∈ B.fresh S d, c i * f (B.neighbor d i) := by
  simp only [lift,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [ite_mul,(B.corner hi).1]

omit [Fintype Ω] in
theorem lift_at {i : ι} (hi : i ∈ B.fresh S d) (c : ι → ℝ) :
    B.lift S d c (B.neighbor d i) = c i := by
  rw [lift,Finset.sum_eq_single_of_mem i hi,ite_eq_left rfl]
  exact fun j hj ne => ite_eq_right (fun h => ne (B.neighbor_unique hj hi h))

end Graviterra.Spring.Network
end

/-! # Weak attachment with arbitrary positive masses -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Graviterra.Spring.Network
open Matrix
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

def PinRule (S : Finset Ω) (d : Ω) (r : Ω → ℝ) :=
  (∀ i, r i = 1) ∨ ∀ i ∈ B.fresh S d, r (B.neighbor d i) = 0

theorem star (hs : B.Joined S) (hw : ∀ i, 0 < w i) (hd : d ∉ S)
    {c : ι → ℝ} {r : Ω → ℝ} (s : B.Sites S w r) (hr : B.PinRule S d r)
    (eq : ∀ p, ∑ i ∈ B.fresh S d, c i * B.row S w p i = 0) :
    ∀ i ∈ B.fresh S d, c i = 0 := by
  have old (p : Depth Ω) (hp : p.val ≠ 0) :
      ∑ a ∈ S, B.lift S d c a * B.reading S w p.val (B.point a) = 0 := by
    rw [B.lift_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) (eq p)
    rw [B.fresh_row hd hi,ite_eq_right hp]
  have h0 : ∑ a ∈ S, B.lift S d c a * (B.c a ^ 2 + B.c d ^ 2) = 0 := by
    rw [B.lift_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) (eq 0)
    rw [B.fresh_row hd hi,Fin.val_zero,ite_eq_left rfl]
  have hz : ∑ a ∈ S, B.lift S d c a * r a = 0 := by
    rcases hr with h|h
    · have e := B.zero_row hs hw old
      simp only [pin,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
        ← Finset.sum_mul] at h0 e
      simp only [h,mul_one]
      have ze : (∑ a ∈ S, B.lift S d c a) * (B.c d ^ 2 + (B.total S)⁻¹) = 0 := by
        linear_combination h0 - e
      have pos := B.pos d
      have nn : 0 ≤ B.total S := Finset.sum_nonneg fun i _ => (B.mass_pos i).le
      exact (mul_eq_zero.mp ze).resolve_right (by positivity)
    rw [B.lift_sum]
    exact Finset.sum_eq_zero fun i hi => by rw [h i hi,mul_zero]
  intro i hi
  rw [← B.lift_at hi c]
  exact s.positive B hs hw hz old _ (B.corner hi).1

theorem attach (hs : B.Joined S) (hd : d ∉ S) {r : Ω → ℝ} (hr : B.PinRule S d r)
    (old : Often fun w => B.Pairs S w) (sites : Often fun w => B.Sites S w r) :
    Often fun w => B.Pairs (insert d S) w := by
  obtain ⟨w,hw,a,s⟩ := (old.and sites).pick
  apply B.often_pairs (w := B.part S w)
  intro c eq
  have e (p q : Depth Ω) :
      ∑ i ∈ B.edges (insert d S), c i * B.row S w p i * B.row S w q i = 0 := by
    simpa only [row,reading,B.block_reduce (Finset.subset_insert d S)] using eq p q
  have z := B.star (c := c) hs hw hd s hr
    (fun p => B.contract hs hw hd (c := fun i => c i * B.row S w p i) (e p))
  have o := a c (fun p q => by
    have r := e p q
    rw [B.decompose,Finset.sum_eq_zero (s := B.fresh S d)
      (fun i hi => by rw [z i hi,zero_mul,zero_mul]),zero_add] at r
    exact r)
  intro i hi
  by_cases h : i ∈ B.edges S
  · exact o i h
  exact z i (Finset.mem_sdiff.mpr ⟨hi,h⟩)

theorem attach_proper (hs : B.Joined S) (hd : d ∉ S) (ha : a ∈ S) (gap : ¬ B.Adj d a)
    (old : Often fun w => B.Pairs S w) :
    Often fun w => B.Pairs (insert d S) w := by
  apply B.attach hs hd (r := Pi.single a 1) _ old (B.rooted hs ha)
  right
  intro i hi
  apply Pi.single_eq_of_ne
  intro he
  apply gap
  rw [← he]
  exact ⟨i,(B.corner hi).2⟩

end Graviterra.Spring.Network
end
