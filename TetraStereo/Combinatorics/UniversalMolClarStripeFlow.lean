module

public import TetraStereo.Combinatorics.UniversalMolClarColumns
public import TetraStereo.Combinatorics.UniversalMolClarLattice

@[expose] public section

/-! # One fixed stripe separates all balanced edge weights

A single left-sublattice binary pattern distinguishes north edges.
The other two directions form horizontal paths. Vertex totals and
the stripe sums at the right sites therefore determine all edge
weights, even for arbitrary additive multiplicities.
-/
namespace TetraStereo.Clar.Stripe
open Finset Equiv Columns
open scoped Classical
noncomputable section
variable {I : Type*} {E : I → I → Prop}

def tag (c : Chart E) (j : I) : Bool := decide ((c.L j).2 % 2 = 0)

theorem tag_eq (c : Chart E) (i : I) {j k : I} (hj : E i j) (hk : E i k) :
    tag c j = tag c k ↔ (c.L j).2 = (c.L k).2 := by
  have a := c.near i j hj
  have b := c.near i k hk
  simp only [tag,decide_eq_decide]
  unfold Neighbor at a b
  omega

theorem unique_north (c : Chart E) (i : I) {j k : I} (hj : E i j) (hk : E i k)
    (north : (c.L j).2 = (c.R i).2 + 1) (e : tag c j = tag c k) : j = k := by
  have a := c.near i j hj
  have b := c.near i k hk
  have y := (tag_eq c i hj hk).mp e
  unfold Neighbor at a b
  exact c.li (Prod.ext (by omega) y)

variable [Fintype I]

theorem flow {G : Type*} [AddCommGroup G] (c : Chart E) (w : I → I → G)
    (ok : ∀ i j, w i j ≠ 0 → E i j)
    (right : ∀ i b, ∑ j, (if tag c j = b then w i j else 0) = 0)
    (left : ∀ j, ∑ i, w i j = 0) : ∀ i j, w i j = 0 := by
  have flat (i j) (e : w i j ≠ 0) : (c.L j).2 = (c.R i).2 := by
    by_contra ne
    have a := c.near i j (ok _ _ e)
    unfold Neighbor at a
    have t := right i (tag c j)
    rw [sum_eq_single_of_mem j (mem_univ _),ite_eq_left rfl] at t
    · exact e t
    intro k _ nk
    split
    · rename_i h
      by_contra bad
      exact nk (unique_north c i (ok _ _ e) (ok _ _ bad) (by omega) h.symm).symm
    · rfl
  by_contra! bad
  obtain ⟨i,j,nz⟩ := bad
  obtain ⟨u,hu,maxu⟩ := (univ.filter fun i => ∃ j, w i j ≠ 0).exists_max_image
    (fun i => (c.R i).1) ⟨i,mem_filter.mpr ⟨mem_univ _,j,nz⟩⟩
  have level (v) (e : w u v ≠ 0) : c.L v = c.R u := by
    have a := c.near u v (ok _ _ e)
    have f := flat u v e
    unfold Neighbor at a
    by_contra k
    have b : (c.L v).1 ≠ (c.R u).1 := fun t => k (Prod.ext t f)
    have t := left v
    rw [sum_eq_single_of_mem u (mem_univ _)] at t
    · exact e t
    intro l _ nl
    by_contra n
    have m := maxu l (mem_filter.mpr ⟨mem_univ _,v,n⟩)
    have d := c.near l v (ok _ _ n)
    have g := flat l v n
    unfold Neighbor at d
    exact nl (c.ri (Prod.ext (by omega) (by omega)))
  obtain ⟨v,hv⟩ := (mem_filter.mp hu).2
  have t := right u (tag c v)
  rw [sum_eq_single_of_mem v (mem_univ _),ite_eq_left rfl] at t
  · exact hv t
  intro k _ ne
  have e : w u k = 0 := by
    by_contra bad
    exact ne (c.li ((level k bad).trans (level v hv).symm))
  simp [e]

assert_kernel_only flow

def mult (a b j : I) : ℤ := (if j = a then 1 else 0) + (if j = b then 1 else 0)

omit [Fintype I] in
theorem mult_zero {a b j : I} : mult a b j = 0 ↔ j ≠ a ∧ j ≠ b := by
  unfold mult
  split_ifs <;> simp_all

omit [Fintype I] in
theorem pair_eq {a b p q : I} (h : (∀ j, j = a ∨ j = b ↔ j = p ∨ j = q)) :
    (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by
  have ha := h a
  have hb := h b
  have hp := h p
  have hq := h q
  grind

theorem mass (P Q : Perm I) (j : I) : ∑ i, mult (P i) (Q i) j = 2 := by
  simp [mult,sum_add_distrib,←Equiv.symm_apply_eq]

theorem tagged (c : Chart E) (a b : I) (v : Bool) :
    ∑ j, (if tag c j = v then mult a b j else 0) =
      ((if tag c a = v then 1 else 0) + (if tag c b = v then 1 else 0) : ℤ) := by
  have one (y) :
      ∑ j, (if tag c j = v then (if j = y then (1:ℤ) else 0) else 0) =
        (if tag c y = v then 1 else 0) := by
    rw [sum_eq_single_of_mem y (mem_univ _)]
    · simp
    · intro z _ ne; simp [ne]
  simp only [mult,ite_add_zero,Finset.sum_add_distrib,one]

def palette (c : Chart E) (d : Double E) (i : I) :=
  ({tag c ((pair d).1 i),tag c ((pair d).2 i)} : Finset Bool)

omit [Fintype I] in
theorem palette_mem (c : Chart E) (d : Double E) (i : I) (v : Bool) :
    v ∈ palette c d i ↔ v = tag c ((pair d).1 i) ∨ v = tag c ((pair d).2 i) := by
  simp [palette]

theorem palette_inj (c : Chart E) : Function.Injective (palette c) := by
  intro d e he
  let P := (pair d).1
  let Q := (pair d).2
  let A := (pair e).1
  let B := (pair e).2
  let w (i j) := mult (P i) (Q i) j - mult (A i) (B i) j
  have p : Allowed E P := d.property.choose_spec.1
  have q : Allowed E Q := d.property.choose_spec.2.1
  have a : Allowed E A := e.property.choose_spec.1
  have b : Allowed E B := e.property.choose_spec.2.1
  have zero : ∀ i j, w i j = 0 := by
    apply flow c
    · intro i j h
      by_contra ne
      have l (s : Perm I) (hs : Allowed E s) : j ≠ s i := by
        intro eq;exact ne (eq.symm ▸ hs i)
      simp [w,mult_zero.mpr (show j ≠ P i ∧ j ≠ Q i from ⟨l _ p,l _ q⟩),
        mult_zero.mpr (show j ≠ A i ∧ j ≠ B i from ⟨l _ a,l _ b⟩)]
        at h
    · intro i v
      have m : ∀ t, t = tag c (P i) ∨ t = tag c (Q i) ↔
          t = tag c (A i) ∨ t = tag c (B i) := by
        intro t
        rw [←palette_mem c d,←palette_mem c e,he]
      have k (l r : ℤ) (y : Prop) [Decidable y] :
          (if y then l-r else 0) = (if y then l else 0) - (if y then r else 0) := by
        split <;> simp
      simp only [w,k,sum_sub_distrib,tagged]
      rcases pair_eq m with ⟨f,g⟩|⟨f,g⟩ <;> simp [f,g,add_comm]
    · intro j
      simp only [w,sum_sub_distrib,mass,sub_self]
  apply Subtype.ext
  rw [←d.property.choose_spec.2.2,←e.property.choose_spec.2.2]
  funext i
  apply Sym2.eq_iff.mpr
  apply pair_eq
  intro j
  have h := sub_eq_zero.mp (zero i j)
  have k := iff_of_eq (congrArg (· = 0) h)
  simp only [mult_zero] at k
  change j = P i ∨ j = Q i ↔ j = A i ∨ j = B i
  tauto

assert_kernel_only palette_inj

end
end TetraStereo.Clar.Stripe
