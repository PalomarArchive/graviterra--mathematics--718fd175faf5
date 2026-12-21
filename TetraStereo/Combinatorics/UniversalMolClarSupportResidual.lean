module

public import TetraStereo.Combinatorics.UniversalMolClarSupportSplit

@[expose] public section

/-! # What survives deletion of a dimer

The branch chosen for a residual word forces the specified edge.
Both the support restriction and the collective equation are thus
preserved, even when two amplitude contributions cancel elsewhere.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum
open scoped Classical
noncomputable section
variable {V : Type*} {E : V → V → Prop} {S : Finset V} {p : V → V}
  {i a b : V} {f g : Spin V → ℂ}

structure Config (E : V → V → Prop) (S : Finset V) [DecidableEq V] (f : Spin V → ℂ) : Prop where
  uses : Uses S f
  support : Supported E S f
  zero : collective S f = 0

theorem Supported.vanish (h : Supported E S f) (hi : i ∈ S) (x : Spin V)
    (e : ∀ j ∈ neighbours E S i, x i = x j) : f x = 0 := by
  by_contra k
  obtain ⟨p,hp,t⟩ := h x k
  obtain ⟨m,l,_⟩ := hp i hi
  exact t i hi (e _ (mem_neighbours.mpr ⟨m,l⟩))

theorem few {N : Finset V} (le : N.card ≤ 2)
    (ha : a ∈ N) (hb : b ∈ N) (ab : a ≠ b) :
    ∀ j ∈ N, j = a ∨ j = b := by
  intro j hj
  by_contra! e
  have sub : ({j,a,b} : Finset V) ⊆ N := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> assumption
  have k := (card_le_card sub).trans le
  simp [e.1,e.2,ab] at k

variable [DecidableEq V]

theorem Covers.delete (h : Covers E S p) (hi : i ∈ S) (e : p i = a) :
    Covers E (cut S i a) p := by
  intro j hj
  obtain ⟨ja,ji,js⟩ := mem_cut.mp hj
  obtain ⟨m,l,t⟩ := h j js
  obtain ⟨_,_,r⟩ := h i hi
  rw [e] at r
  refine ⟨mem_cut.mpr ⟨?_,?_,m⟩,l,t⟩
  · intro k
    rw [k,r] at t
    exact ji t.symm
  · intro k
    rw [k,e] at t
    exact ja t.symm

theorem Supported.part (h : Supported E S f) (hi : i ∈ S) {u : Spin V → Bool}
    (choose : ∀ x j, j ∈ neighbours E S i → j ≠ a → u x = x j) :
    Supported E (cut S i a) (part i a u f) := by
  intro x n
  obtain ⟨p,hp,t⟩ := h (assign i a x (u x)) (right_ne_zero_of_mul n)
  have e : p i = a := by
    by_contra ne
    obtain ⟨m,l,_⟩ := hp i hi
    apply t _ hi
    rw [assign_first,assign_away l.1.symm ne]
    exact choose x _ (mem_neighbours.mpr ⟨m,l⟩) ne
  have r := hp.delete hi e
  refine ⟨p,r,fun j hj => ?_⟩
  obtain ⟨ja,ji,js⟩ := mem_cut.mp hj
  obtain ⟨pa,pi,_⟩ := mem_cut.mp (r j hj).1
  have k := t j js
  rwa [assign_away ji ja,assign_away pi pa] at k

theorem detach_zero (d : i ≠ a) (h : Uses (cut S i a) f)
    (e : attach i a f = 0) : f = 0 := by
  funext x
  have t := congrFun e (assign i a x false)
  simpa [attach,assign_second d,h.assign,bracket,parity] using t

theorem detach_sum (d : i ≠ a) (e : i ≠ b) (ab : a ≠ b) (h : Uses (cut S i a) f)
    (eq : attach i a f + attach i b g = 0) : f = 0 := by
  funext x
  have t := congrFun eq (assign i a x (x b))
  simp only [Pi.add_apply,attach,assign_first,assign_second d,assign_away e.symm ab.symm,
    bracket_self,bracket_other,h.assign,zero_mul,add_zero,Pi.zero_apply] at t
  cases l : x b <;> simpa [l,parity] using t

theorem Config.one (h : Config E S f) (hi : i ∈ S)
    (ha : a ∈ neighbours E S i) (only : ∀ j ∈ neighbours E S i, j = a) :
    ∃ g, Config E (cut S i a) g ∧ f = attach i a g := by
  obtain ⟨ma,l⟩ := mem_neighbours.mp ha
  let g := part i a (fun _ => false) f
  have u : Uses (cut S i a) g := h.uses.part (fun _ _ _ => rfl)
  have eq : f = attach i a g :=
    split_one hi ma l.1 h.zero (fun x e => h.support.vanish hi x (fun j m => by
      rw [only j m];exact e))
  refine ⟨g,⟨u,h.support.part hi (fun _ j m ne => (ne (only j m)).elim),?_⟩,eq⟩
  have k := h.zero
  rw [eq,collective_attach hi ma l.1 u] at k
  exact detach_zero l.1 u.collective k

theorem Config.two (h : Config E S f) (hi : i ∈ S)
    (ha : a ∈ neighbours E S i) (hb : b ∈ neighbours E S i) (ab : a ≠ b)
    (only : ∀ j ∈ neighbours E S i, j = a ∨ j = b) :
    ∃ g k, Config E (cut S i a) g ∧ Config E (cut S i b) k ∧
      f = attach i a g + attach i b k := by
  obtain ⟨ma,l⟩ := mem_neighbours.mp ha
  obtain ⟨mb,r⟩ := mem_neighbours.mp hb
  let g := part i a (fun x => x b) f
  let k := part i b (fun x => x a) f
  have u : Uses (cut S i a) g :=
    h.uses.part (fun _ _ t => t _ (mem_cut.mpr ⟨ab.symm,r.1.symm,mb⟩))
  have v : Uses (cut S i b) k :=
    h.uses.part (fun _ _ t => t _ (mem_cut.mpr ⟨ab,l.1.symm,ma⟩))
  have eq : f = attach i a g + attach i b k :=
    split_two hi ma mb l.1 r.1 ab h.zero (fun x e w => h.support.vanish hi x
      (fun j m => by rcases only j m with rfl | rfl <;> assumption))
  have z := h.zero
  have add : collective S (attach i a g + attach i b k) =
      collective S (attach i a g) + collective S (attach i b k) := by
    funext x
    simp only [collective,Pi.add_apply,sum_add_distrib]
  rw [eq,add,collective_attach hi ma l.1 u,collective_attach hi mb r.1 v] at z
  refine ⟨g,k,⟨u,?_,detach_sum l.1 r.1 ab u.collective z⟩,
    ⟨v,?_,detach_sum r.1 l.1 ab.symm v.collective ((add_comm _ _).trans z)⟩,eq⟩
  · exact h.support.part hi (fun x j m ne => congrArg x ((only j m).resolve_left ne).symm)
  · exact h.support.part hi (fun x j m ne => congrArg x ((only j m).resolve_right ne).symm)

assert_kernel_only Config.one
assert_kernel_only Config.two
end
end TetraStereo.Clar.Support
