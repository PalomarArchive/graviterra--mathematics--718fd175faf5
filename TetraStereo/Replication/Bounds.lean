module

public import TetraStereo.Replication.Graph

@[expose] public section

/- From SplitApex.lean -/
/-!
# Adjoining one vertex with prescribed incident weights

The added vertex has index none. The old indices are embedded by some.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I J : Type*}

def apex (G : Graph I) (r : I → ℕ) : Graph (Option I) where
  q
    | none, none => 0
    | some i, none => r i
    | none, some i => r i
    | some i, some j => G.q i j
  symm := by rintro (_|i) (_|j) <;> first | rfl | exact G.symm i j
  diag := by rintro (_|i) <;> first | rfl | exact G.diag i

def hits [Fintype J] (g : I → J → ℝ) (w : J → ℕ) (i : I) : ℕ :=
  ∑ j, if 0 < g i j then w j else 0

theorem apex_old (G : Graph I) (r : I → ℕ) (i j : I) :
    (apex G r).q (some i) (some j) = G.q i j := rfl

#print axioms apex_old
end Replication.GraphMargin
end

/- From SplitReverse.lean -/
section
/-!
# Reversing a weighted path count

Expand the product of the forward and backward path counts at each
vertex. The two expansions have the same edge terms by symmetry.
Cancel them to compare the singleton contributions.
-/

namespace Replication.GraphMargin
open Finset

variable {I : Type*} [Fintype I]

private theorem path_product (G : Graph I) (f g : I → ℕ) :
    (∑ i, paths G f i * paths G g i) =
      (∑ i, paths G g i) + ∑ i, ∑ j,
        if f j < f i then G.q i j * paths G f j * paths G g i else 0 := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [paths, add_mul, one_mul, sum_mul]
  apply congrArg (paths G g i + ·)
  refine sum_congr rfl fun j _ => ?_
  by_cases h : f j < f i <;> simp [h]

/-- Reversing all strict comparisons preserves the total weighted path
count. Ties and an empty vertex set are allowed. -/
theorem reverse_cost (G : Graph I) (f : I → ℕ) :
    ∃ g : I → ℕ, (∀ i j, g i < g j ↔ f j < f i) ∧
      (∑ i, paths G g i) = ∑ i, paths G f i := by
  let g := fun i => (∑ j, f j) - f i
  have bound (i : I) : f i ≤ ∑ j, f j :=
    single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have rev (i j : I) : g i < g j ↔ f j < f i := by
    unfold g
    have hi := bound i
    have hj := bound j
    omega
  refine ⟨g, rev, ?_⟩
  have eq : (∑ i, paths G f i * paths G g i) =
      ∑ i, paths G g i * paths G f i :=
    sum_congr rfl fun i _ => mul_comm _ _
  rw [path_product G f g, path_product G g f] at eq
  have edge :
      (∑ i, ∑ j, if f j < f i then G.q i j * paths G f j * paths G g i else 0) =
      ∑ i, ∑ j, if g j < g i then G.q i j * paths G g j * paths G f i else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [rev, G.symm j i, mul_right_comm (G.q i j) (paths G f i)]
  rw [edge] at eq
  exact Nat.add_right_cancel eq

#print axioms reverse_cost
end Replication.GraphMargin
end

/- From SplitLift.lean -/
/-!
# Encoding input demands and output prices by two additional vertices

In the first extension a large price makes the new vertex precede all
its neighbors. In the second extension a large incident weight makes it
extremal in every cheap order, up to reversal.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I : Type*} [Fintype I]

/-- Input demand 1 + r at each vertex. -/
def loaded (G : Graph I) (r : I → ℕ) (f : I → ℕ) (i : I) : ℕ :=
  (1 + r i) + ∑ j, if _h : f j < f i then G.q i j * loaded G r f j else 0
termination_by f i

theorem loaded_zero (G : Graph I) (f : I → ℕ) (i : I) :
    loaded G (fun _ => 0) f i = paths G f i := by
  induction i using (measure f).wf.induction with
  | h i ih =>
    rw [loaded,paths,add_zero]
    apply congrArg (1 + ·)
    apply sum_congr rfl
    intro j _
    by_cases e : f j < f i
    · rw [dite_eq_left e,dite_eq_left e,ih j e]
    · rw [dite_eq_right e,dite_eq_right e]

private theorem positive (G : Graph I) (f : I → ℕ) (i : I) :
    1 ≤ paths G f i := by rw [paths]; omega

private theorem neighbor (G : Graph I) (f : I → ℕ) (i j : I)
    (e : f j < f i) : 1 + G.q i j * paths G f j ≤ paths G f i := by
  conv_rhs => rw [paths]
  apply Nat.add_le_add_left
  have z := single_le_sum (s := univ)
    (f := fun k => if _h : f k < f i then G.q i k * paths G f k else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ j)
  simp only [dite_eq_left e] at z
  exact z

private theorem before (G : Graph I) (r : I → ℕ) (f : Option I → ℕ)
    (i : I) (ok : r i = 0 ∨ f none < f (some i)) :
    r i ≤ (if f none < f (some i) then
      (apex G r).q (some i) none * paths (apex G r) f none else 0) := by
  rcases ok with e|e
  · rw [e]
    exact Nat.zero_le _
  · rw [ite_eq_left e]
    exact Nat.le_mul_of_pos_right _ (positive _ _ _)

theorem load_bound (G : Graph I) (r : I → ℕ) (f : Option I → ℕ)
    (ok : ∀ i, r i = 0 ∨ f none < f (some i)) (i : I) :
    loaded G r (fun i => f (some i)) i ≤ paths (apex G r) f (some i) := by
  induction i using (measure (fun i => f (some i))).wf.induction with
  | h i ih =>
    rw [loaded,paths,Fintype.sum_option,add_assoc]
    apply Nat.add_le_add_left
    apply Nat.add_le_add (before G r f i (ok i))
    apply sum_le_sum
    intro j _
    by_cases e : f (some j) < f (some i)
    · simp only [dite_eq_left e,apex_old]
      exact Nat.mul_le_mul_left _ (ih j e)
    · simp [e]

theorem restrict_bound (G : Graph I) (r : I → ℕ) (f : Option I → ℕ) (i : I) :
    paths G (fun i => f (some i)) i ≤ paths (apex G r) f (some i) := by
  induction i using (measure (fun i => f (some i))).wf.induction with
  | h i ih =>
    conv_lhs => rw [paths]
    conv_rhs => rw [paths,Fintype.sum_option]
    apply Nat.add_le_add_left
    apply le_trans _ (Nat.le_add_left _ _)
    apply sum_le_sum
    intro j _
    by_cases e : f (some j) < f (some i)
    · simp only [dite_eq_left e,apex_old]
      exact Nat.mul_le_mul_left _ (ih j e)
    · simp [e]

private theorem final_price (G : Graph I) (c : I → ℕ) (K : ℕ) (f : Option I → ℕ)
    (last : ∀ i, 0 < c i → f (some i) < f none) :
    K * (∑ i, c i * paths G (fun i => f (some i)) i) ≤
      ∑ i, paths (apex G (fun i => K * c i)) f i := by
  let H := apex G (fun i => K * c i)
  apply le_trans _ (single_le_sum (f := paths H f) (fun _ _ => Nat.zero_le _) (mem_univ none))
  conv_rhs => rw [paths,Fintype.sum_option]
  rw [mul_sum]
  apply le_trans _ (Nat.le_add_left _ _)
  apply le_trans _ (Nat.le_add_left _ _)
  apply sum_le_sum
  intro i _
  by_cases h : 0 < c i
  · rw [← mul_assoc]
    simp only [dite_eq_left (last i h)]
    exact Nat.mul_le_mul_left (K * c i) (restrict_bound G _ f i)
  · simp [Nat.eq_zero_of_not_pos h]

/-- An interior apex gives a length-two path with weight at least K².
An extremal apex realizes the price functional after reversal if needed. -/
theorem price_floor (G : Graph I) (c : I → ℕ) (K T : ℕ) (hK : T ≤ K)
    (hl : ∀ f : I → ℕ, Function.Injective f → T ≤ ∑ i, c i * paths G f i)
    (f : Option I → ℕ) (hf : Function.Injective f) :
    K*T ≤ ∑ v, paths (apex G (fun i => K * c i)) f v := by
  let H := apex G (fun i => K * c i)
  have endcase (g : Option I → ℕ) (hg : Function.Injective g)
      (last : ∀ i, 0 < c i → g (some i) < g none) :
      K*T ≤ ∑ v, paths H g v :=
    (Nat.mul_le_mul_left K (hl (fun i => g (some i))
      (fun _ _ h => Option.some.inj (hg h)))).trans (final_price G c K g last)
  by_cases last : ∀ i, 0 < c i → f (some i) < f none
  · exact endcase f hf last
  by_cases first : ∀ i, 0 < c i → f none < f (some i)
  · obtain ⟨g,rev,eq⟩ := reverse_cost H f
    have inj : Function.Injective g := by
      intro x y e
      apply hf
      exact le_antisymm (le_of_not_gt fun t => (ne_of_lt ((rev x y).mpr t)) e)
        (le_of_not_gt fun t => (ne_of_lt ((rev y x).mpr t)) e.symm)
    rw [← eq]
    exact endcase g inj fun i hi => (rev _ _).mpr (first i hi)
  push Not at first last
  obtain ⟨a,ha,ea⟩ := first
  obtain ⟨b,hb,eb⟩ := last
  have pa : f (some a) < f none := by
    refine lt_of_le_of_ne ea ?_
    intro e
    cases hf e
  have pb : f none < f (some b) := by
    refine lt_of_le_of_ne eb ?_
    intro e
    cases hf e
  have big : K ≤ paths H f none :=
    (Nat.le_mul_of_pos_right K ha).trans
      ((Nat.le_mul_of_pos_right _ (positive H f (some a))).trans
        ((Nat.le_add_left _ 1).trans (neighbor H f none (some a) pa)))
  have nb := neighbor H f (some b) none pb
  exact (Nat.mul_le_mul (Nat.le_mul_of_pos_right K hb) (hK.trans big)).trans
    (((Nat.le_add_left _ 1).trans nb).trans
      (single_le_sum (f := paths H f) (fun _ _ => Nat.zero_le _) (mem_univ (some b))))

def sourcePrice (c : I → ℕ) (T : ℕ) : Option I → ℕ
  | none => T
  | some i => c i

/-- A source costing T either comes before its neighbors, injecting the
demands in the recursion, or costs at least 2T all by itself. -/
theorem demand_floor (G : Graph I) (r c : I → ℕ) (T : ℕ)
    (hl : ∀ f : I → ℕ, Function.Injective f → T ≤ ∑ i, c i * loaded G r f i)
    (f : Option I → ℕ) (hf : Function.Injective f) :
    T+T ≤ ∑ v, sourcePrice c T v * paths (apex G r) f v := by
  let H := apex G r
  rw [Fintype.sum_option]
  change T+T ≤ T * paths H f none + ∑ i, c i * paths H f (some i)
  by_cases ok : ∀ i, r i = 0 ∨ f none < f (some i)
  · apply Nat.add_le_add (Nat.le_mul_of_pos_right T (positive H f none))
    apply (hl (fun i => f (some i)) (fun _ _ e => Option.some.inj (hf e))).trans
    exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (load_bound G r f ok i)
  push Not at ok
  obtain ⟨i,hi,ei⟩ := ok
  have lt : f (some i) < f none := by
    refine lt_of_le_of_ne ei ?_
    intro e
    cases hf e
  have big : 2 ≤ paths H f none := by
    apply le_trans _ (neighbor H f none (some i) lt)
    exact Nat.add_le_add_left (Nat.mul_pos (Nat.pos_of_ne_zero hi) (positive _ _ _)) 1
  rw [← Nat.mul_two]
  exact (Nat.mul_le_mul_left _ big).trans (Nat.le_add_right _ _)

#print axioms loaded_zero
#print axioms load_bound
#print axioms restrict_bound
#print axioms price_floor
#print axioms demand_floor
end Replication.GraphMargin
end

/- From SplitTable.lean -/
/-!
# Adjoining a probe and a rival to a legal score table

The fresh probe scores one on the fresh row. To make that row a sink,
charge it for each old hit and pay the total with extra fresh probes.
To make it a source, use a single fresh probe and charge the old rows.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I J : Type*}

namespace SplitTable
variable [Fintype J]

private def table (g : I → J → ℝ) (a : I → ℕ) (b : J → ℕ) :
    Option I → Option J → ℝ
  | none, none => 1
  | none, some j => -(b j : ℝ)
  | some i, none => -(a i : ℝ)
  | some i, some j => g i j

private def word (w : J → ℕ) (n : ℕ) : Option J → ℕ
  | none => n
  | some j => w j

variable (g : I → J → ℝ) (a : I → ℕ) (b : J → ℕ)

private lemma fresh (v : Option J → ℕ) :
    (∑ j, table g a b none j * (v j : ℝ)) =
      (v none : ℝ) - ((∑ j, b j * v (some j) : ℕ) : ℝ) := by
  simp [Fintype.sum_option,table,neg_mul,sum_neg_distrib,sub_eq_add_neg]

private lemma old (v : Option J → ℕ) (i : I) :
    (∑ j, table g a b (some i) j * (v j : ℝ)) =
      (∑ j, g i j * (v (some j) : ℝ)) - ((a i * v none : ℕ) : ℝ) := by
  simp [Fintype.sum_option,table,neg_mul,sub_eq_add_neg,add_comm]

private lemma incident {G : Graph I} (hg : Legal G g) (i : I) (q : ℕ)
    (charge : q ≤ a i ∨ ∀ j, 0 < g i j → q ≤ b j)
    (v : Option J → ℕ) (short : (∑ j, v j) ≤ q + 1) :
    (∑ j, table g a b none j * (v j : ℝ)) ≤ 0 ∨
      (∑ j, table g a b (some i) j * (v j : ℝ)) ≤ 0 := by
  rw [fresh,old]
  rw [Fintype.sum_option] at short
  by_contra! wins
  have net : (a i * v none : ℕ) < ∑ j, v (some j) := by
    have cap : (∑ j, g i j * (v (some j) : ℝ)) ≤ ∑ j : J, (v (some j) : ℝ) :=
      sum_le_sum fun j _ => mul_le_of_le_one_left (Nat.cast_nonneg _) (hg.cap i j)
    exact_mod_cast (sub_pos.mp wins.2).trans_le cap
  have paid : (∑ j, b j * v (some j)) < v none := by
    exact_mod_cast sub_pos.mp wins.1
  rcases charge with h | h
  · have := Nat.le_mul_of_pos_right (a i) (show 0 < v none by omega)
    omega
  obtain ⟨j,gj,wj⟩ : ∃ j, 0 < g i j ∧ 0 < v (some j) := by
    by_contra! no
    have nonpos : (∑ j, g i j * (v (some j) : ℝ)) ≤ 0 := by
      apply sum_nonpos
      intro j _
      rcases le_or_gt (g i j) 0 with u|u
      · exact mul_nonpos_of_nonpos_of_nonneg u (Nat.cast_nonneg _)
      · simp [Nat.eq_zero_of_le_zero (no j u)]
    exact (sub_pos.mp wins.2).not_ge (nonpos.trans (Nat.cast_nonneg _))
  have cost := (h j gj).trans (Nat.le_mul_of_pos_right (b j) wj)
  have le := single_le_sum (s := univ) (f := fun j => b j * v (some j))
    (fun _ _ => Nat.zero_le _) (mem_univ j)
  have : q < v none := lt_of_le_of_lt (cost.trans le) paid
  omega

private lemma legal {G : Graph I} (hg : Legal G g) (r : I → ℕ)
    (charge : ∀ i, r i ≤ a i ∨ ∀ j, 0 < g i j → r i ≤ b j) :
    Legal (apex G r) (table g a b) := by
  constructor
  · rintro (_|i) (_|j)
    · exact le_rfl
    · exact (neg_nonpos.mpr (Nat.cast_nonneg _)).trans zero_le_one
    · exact (neg_nonpos.mpr (Nat.cast_nonneg _)).trans zero_le_one
    · exact hg.cap i j
  · rintro (_|i) (_|k) (_|j) <;> simp [table]
    exact hg.single i k j
  · rintro (_|i) (_|k) ne v short
    · exact (ne rfl).elim
    · exact incident g a b hg k _ (charge k) v short
    · exact (incident g a b hg i _ (charge i) v short).symm
    rw [old,old]
    rw [Fintype.sum_option] at short
    have h := hg.block i k (fun e => ne (congrArg some e)) (fun j => v (some j))
      (le_trans (Nat.le_add_left _ _) short)
    exact h.imp (fun t => (sub_le_self _ (Nat.cast_nonneg _)).trans t)
      (fun t => (sub_le_self _ (Nat.cast_nonneg _)).trans t)

end SplitTable
open SplitTable

/-- The sink pays exactly the indicated sum of weighted old hits. -/
theorem sink_table [Fintype I] [Fintype J] (G : Graph I) (r : I → ℕ) (g : I → J → ℝ)
    (hg : Legal G g) (w : J → ℕ)
    (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    ∃ (u : Option I → Option J → ℝ) (v : Option J → ℕ),
      Legal (apex G r) u ∧ (∀ i, 0 < ∑ j, u i j * (v j : ℝ)) ∧
      (∑ j, v j) = 1 + ∑ j, w j + ∑ i, r i * hits g w i := by
  let b := fun j => ∑ i, if 0 < g i j then r i else 0
  let n := ∑ j, b j * w j
  refine ⟨table g 0 b,word w (1+n),legal g 0 b hg r ?_,?_,?_⟩
  · intro i
    right
    intro j pos
    have le := single_le_sum (s := univ) (f := fun i => if 0 < g i j then r i else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    simpa [b,pos] using le
  · rintro (_|i)
    · rw [fresh,sub_pos]
      change (n : ℝ) < ((1+n : ℕ) : ℝ)
      exact_mod_cast (show n < 1+n by omega)
    · simpa [table,word] using hw i
  · have eq : n = ∑ i, r i * hits g w i := by
      simp only [n,b,hits,sum_mul,mul_sum]
      rw [sum_comm]
      simp [ite_mul,mul_ite]
    rw [Fintype.sum_option]
    simp only [word,eq]
    omega

/-- The source uses one fresh probe without changing any old hit count. -/
theorem source_table [Fintype I] [Fintype J] (G : Graph I) (r : I → ℕ) (g : I → J → ℝ)
    (hg : Legal G g) (w : J → ℕ)
    (hw : ∀ i, (r i : ℝ) < ∑ j, g i j * (w j : ℝ)) :
    ∃ (u : Option I → Option J → ℝ) (v : Option J → ℕ),
      Legal (apex G r) u ∧ (∀ i, 0 < ∑ j, u i j * (v j : ℝ)) ∧
      hits u v none = 1 ∧ (∀ i, hits u v (some i) = hits g w i) := by
  refine ⟨table g r 0,word w 1,legal g r 0 hg r (fun _ => Or.inl le_rfl),?_,?_,?_⟩
  · rintro (_|i)
    · simp [table,word]
    · rw [old,sub_pos]
      simpa [word] using hw i
  · simp [hits,Fintype.sum_option,table,word]
  · intro i
    simp [hits,Fintype.sum_option,table,word]

#print axioms sink_table
#print axioms source_table
end Replication.GraphMargin
end

/- From SplitAmplify.lean -/
/-!
# Arbitrarily large integer delay gaps from one priced violation

Only the edge weights, table and word need vary with the size of the
requested gap. The two finite index types are fixed throughout.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Some legal word beats every ordering by strictly more than L. -/
def Gap (I J : Type*) [Fintype I] [Fintype J] (L : ℕ) : Prop :=
  ∃ (G : Graph I) (g : I → J → ℝ) (w : J → ℕ),
    Legal G g ∧ (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) ∧
      ∀ f : I → ℕ, Function.Injective f → (∑ j, w j) + L < ∑ i, paths G f i

/-- One more rival and one more probe suffice for arbitrary prices. -/
theorem price_amplification (G : Graph I) (c : I → ℕ) (g : I → J → ℝ)
    (hg : Legal G g) (w : J → ℕ)
    (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ))
    (bad : ∀ f : I → ℕ, Function.Injective f →
      (∑ i, c i * hits g w i) < ∑ i, c i * paths G f i)
    (L : ℕ) : Gap (Option I) (Option J) L := by
  let S := ∑ i, c i * hits g w i
  let K := S + (∑ j, w j) + L + 2
  obtain ⟨u,v,hu,hv,len⟩ := sink_table G (fun i => K * c i) g hg w hw
  refine ⟨_,u,v,hu,hv,fun f hf => ?_⟩
  simp only [mul_assoc,← mul_sum] at len
  have ge : S+1 ≤ K := by unfold K; omega
  have le := price_floor G c K (S+1) ge bad f hf
  rw [Nat.mul_succ] at le
  change (∑ j, v j) = 1 + ∑ j, w j + K * S at len
  have : 1 + (∑ j, w j) + L < K := by unfold K; omega
  omega

/-- The extra source accounts for arbitrary integral demands.
Its price is one more than the hit cost of the hypothesized violation. -/
theorem demand_amplification (G : Graph I) (r c : I → ℕ) (g : I → J → ℝ)
    (hg : Legal G g) (w : J → ℕ)
    (hw : ∀ i, (r i : ℝ) < ∑ j, g i j * (w j : ℝ))
    (bad : ∀ f : I → ℕ, Function.Injective f →
      (∑ i, c i * hits g w i) < ∑ i, c i * loaded G r f i)
    (L : ℕ) : Gap (Option (Option I)) (Option (Option J)) L := by
  let S := ∑ i, c i * hits g w i
  let T := S+1
  obtain ⟨u,v,hu,hv,one,old⟩ := source_table G r g hg w hw
  apply price_amplification (apex G r) (sourcePrice c T) u hu v hv _ L
  intro f hf
  apply lt_of_lt_of_le _ (demand_floor G r c T bad f hf)
  rw [Fintype.sum_option,one,mul_one]
  simp only [sourcePrice,old]
  exact Nat.add_lt_add_left (Nat.lt_succ_self S) _

#print axioms price_amplification
#print axioms demand_amplification
end Replication.GraphMargin
end

/- From SplitDichotomy.lean -/
/-!
# The exact lower bound, its priced version and bounded errors are equivalent
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
universe u v
variable {I : Type u} {J : Type v} [Fintype I] [Fintype J]

theorem hits_budget {G : Graph I} {g : I → J → ℝ} (hg : Legal G g) (w : J → ℕ) :
    (∑ i, hits g w i) ≤ ∑ j, w j := by
  classical
  unfold hits
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  by_cases h : ∃ k, 0 < g k j
  · obtain ⟨k,hk⟩ := h
    rw [sum_eq_single k, ite_eq_left hk]
    · intro i _ e
      exact ite_eq_right (fun hi => e (hg.single _ _ _ hi hk))
    · simp
  push Not at h
  simp [not_lt.mpr (h _)]

/-- Any ordinary violation produces arbitrarily large gaps. Every new
edge has the same weight, and all old edge weights stay fixed. -/
theorem cone_amplification (G : Graph I) (g : I → J → ℝ) (hg : Legal G g)
    (w : J → ℕ) (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ))
    (bad : ∀ f : I → ℕ, Function.Injective f → (∑ j, w j) < ∑ i, paths G f i)
    (K : ℕ) (large : 2 * ((∑ j, w j) + 1) ≤ K) :
    ∃ (u : Option I → Option J → ℝ) (v : Option J → ℕ),
      Legal (apex G (fun _ => K)) u ∧ (∀ i, 0 < ∑ j, u i j * (v j : ℝ)) ∧
        ∀ f : Option I → ℕ, Function.Injective f →
          (∑ j, v j) + K / 2 ≤ ∑ i, paths (apex G (fun _ => K)) f i := by
  obtain ⟨u,v,hu,hv,le⟩ := sink_table G (fun _ => K) g hg w hw
  refine ⟨u,v,hu,hv,fun f hf => ?_⟩
  rw [← mul_sum] at le
  have low := price_floor G (fun _ => 1) K ((∑ j, w j)+1) (by omega)
    (fun g hg => by simpa using bad g hg) f hf
  simp only [mul_one, Nat.mul_succ] at low
  have budget := Nat.mul_le_mul_left K (hits_budget hg w)
  omega

/-- Universal lower bound for every finite type of rivals and probes. -/
def OrderLower : Prop :=
  ∀ (I : Type u) (J : Type v) [Fintype I] [Fintype J] (G : Graph I)
    (g : I → J → ℝ), Legal G g → ∀ w : J → ℕ,
    (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) →
    ∃ f : I → ℕ, Function.Injective f ∧ (∑ i, paths G f i) ≤ ∑ j, w j

/-- Output prices and input demands are independent and can vary by row. -/
def PricedLower : Prop :=
  ∀ (I : Type u) (J : Type v) [Fintype I] [Fintype J] (G : Graph I)
    (r c : I → ℕ) (g : I → J → ℝ), Legal G g → ∀ w : J → ℕ,
    (∀ i, (r i : ℝ) < ∑ j, g i j * (w j : ℝ)) →
    ∃ f : I → ℕ, Function.Injective f ∧
      (∑ i, c i * loaded G r f i) ≤ ∑ i, c i * hits g w i

def BoundedGaps : Prop :=
  ∀ (I : Type u) (J : Type v) [Fintype I] [Fintype J], ∃ L, ¬ Gap I J L

theorem OrderLower.bounded (h : OrderLower.{u,v}) : BoundedGaps.{u,v} := by
  intro I J _ _
  refine ⟨0,?_⟩
  rintro ⟨G,g,w,hg,hw,bad⟩
  obtain ⟨f,hf,le⟩ := h I J G g hg w hw
  exact (bad f hf).not_ge le

theorem BoundedGaps.priced (h : BoundedGaps.{u,v}) : PricedLower.{u,v} := by
  intro I J _ _ G r c g hg w hw
  obtain ⟨L,hL⟩ := h (Option (Option I)) (Option (Option J))
  by_contra! bad
  exact hL (demand_amplification G r c g hg w hw bad L)

theorem PricedLower.order (h : PricedLower.{u,v}) : OrderLower.{u,v} := by
  intro I J _ _ G g hg w hw
  obtain ⟨f,hf,le⟩ := h I J G (fun _ => 0) (fun _ => 1) g hg w (by simpa using hw)
  simp only [one_mul,loaded_zero] at le
  exact ⟨f,hf,le.trans (hits_budget hg w)⟩

theorem order_iff_priced : OrderLower.{u,v} ↔ PricedLower.{u,v} :=
  ⟨fun h => h.bounded.priced, PricedLower.order⟩

theorem order_iff_bounded : OrderLower.{u,v} ↔ BoundedGaps.{u,v} :=
  ⟨OrderLower.bounded, fun h => h.priced.order⟩

theorem gap_dichotomy : OrderLower.{u,v} ∨
    ∃ (I : Type u) (J : Type v) (_fi : Fintype I) (_fj : Fintype J), ∀ L, Gap I J L := by
  by_cases h : OrderLower.{u,v}
  · exact Or.inl h
  right
  rw [order_iff_bounded, BoundedGaps] at h
  push Not at h
  exact h

#print axioms hits_budget
#print axioms cone_amplification
#print axioms order_iff_priced
#print axioms order_iff_bounded
#print axioms gap_dichotomy
end Replication.GraphMargin
end
