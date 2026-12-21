module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Tactic.Ring
public import TetraStereo.KernelOnly

@[expose] public section

/-! # An integral dual certificate for simultaneous face changes

Split each dual vertex into the two ends of an integer interval.
At a width maximizer the tight inequality graph satisfies Hall's
condition. Matching the upper nodes to the lower ones and summing
their paths produces a circulation of the same cost, meeting each
non-exterior face. Neither planarity nor a minimax theorem is assumed.
-/
namespace TetraStereo.Clar.Dual
open Finset Equiv Relation
open scoped Classical
noncomputable section

structure Net (A F : Type*) where
  s : A → F
  t : A → F
  root : F

abbrev Node (F : Type*) := Bool × F
abbrev Heights (F : Type*) := Node F → ℤ
variable {A F : Type*} (D : Net A F)

def width (z : Heights F) (f : F) := z (true,f) - z (false,f)
def score [Fintype F] (z : Heights F) := ∑ f, width z f

structure Valid (c : A → ℤ) (z : Heights F) : Prop where
  ordered : ∀ f, z (false,f) ≤ z (true,f)
  fixed : z (true,D.root) ≤ z (false,D.root)
  edge : ∀ e, z (true,D.s e) ≤ z (false,D.t e) + c e

inductive Tight (c : A → ℤ) (z : Heights F) : Node F → Node F → Prop
  | stay (f) (h : z (false,f) = z (true,f)) : Tight c z (false,f) (true,f)
  | outer : Tight c z (true,D.root) (false,D.root)
  | cross (e) (h : z (true,D.s e) = z (false,D.t e) + c e) :
    Tight c z (true,D.s e) (false,D.t e)

def stepUp (z : Heights F) (U : Node F → Prop) (a : Node F) :=
  z a + if U a then 1 else 0

variable {D} {c : A → ℤ} {z : Heights F}

theorem raise (h : Valid D c z) (U : Node F → Prop)
    (closed : ∀ a b, U a → Tight D c z a b → U b) :
    Valid D c (stepUp z U) := by
  have lift (a b : Node F) (k : ℤ) (le : z a ≤ z b + k)
      (e : z a = z b + k → Tight D c z a b) :
      stepUp z U a ≤ stepUp z U b + k := by
    by_cases eq : z a = z b + k
    · have sub := fun u => closed a b u (e eq)
      unfold stepUp
      split_ifs <;> first | omega | exact False.elim (by solve_by_elim)
    · unfold stepUp
      split_ifs <;> omega
  constructor
  · intro f
    simpa using lift (false,f) (true,f) 0 (by simpa using h.ordered f)
      (fun he => .stay f (by simpa using he))
  · simpa using lift (true,D.root) (false,D.root) 0 (by simpa using h.fixed)
      (fun _ => .outer)
  · exact fun e => lift _ _ _ (h.edge e) (.cross e)

variable [Fintype F]

def Maximal (D : Net A F) (c : A → ℤ) (z : Heights F) :=
  Valid D c z ∧ ∀ w, Valid D c w → score w ≤ score z

theorem maximize (D : Net A F) (c : A → ℤ) (nonneg : ∀ e, 0 ≤ c e)
    (bound : ∀ z, Valid D c z → ∀ f, width z f ≤ 1) :
    ∃ z, Maximal D c z := by
  let B (n : ℤ) := ∃ z, Valid D c z ∧ score z = n
  have b : ∃ k : ℤ, ∀ n, B n → n ≤ k := by
    refine ⟨∑ _f : F, (1 : ℤ), ?_⟩
    rintro n ⟨z,h,rfl⟩
    exact sum_le_sum fun f _ => bound z h f
  have e : ∃ n, B n := by
    refine ⟨_,fun _ => 0,⟨fun _ => le_rfl,le_rfl,fun e => ?_⟩,rfl⟩
    simpa using nonneg e
  obtain ⟨n,⟨z,h,rfl⟩,maxi⟩ := Int.exists_greatest_of_bdd b e
  exact ⟨z,h,fun w hw => maxi _ ⟨w,hw,rfl⟩⟩

theorem assignment (h : Maximal D c z) :
    ∃ π : Perm F, ∀ f, ReflTransGen (Tight D c z) (true,f) (false,π f) := by
  let R := ReflTransGen (Tight D c z)
  let N (f : F) := univ.filter fun g => R (true,f) (false,g)
  suffices hall : ∀ S : Finset F, S.card ≤ (S.biUnion N).card by
    obtain ⟨p,inj,step⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
    exact ⟨ofBijective p (Finite.injective_iff_bijective.mp inj),
      fun f => (mem_filter.mp (step f)).2⟩
  intro S
  let U (a : Node F) := ∃ f ∈ S, R (true,f) a
  have feas := raise h.1 U (by
    rintro a b ⟨f,hf,p⟩ e
    exact ⟨f,hf,p.tail e⟩)
  let visited (b : Bool) := univ.filter fun f => U (b,f)
  have le : S ⊆ visited true := fun f hf =>
    mem_filter.mpr ⟨mem_univ _,f,hf,ReflTransGen.refl⟩
  have eq : visited false = S.biUnion N := by
    ext g
    simp [visited,U,N]
  have score' : score (stepUp z U) = score z +
      (visited true).card - (visited false).card := by
    have d (f : F) : width (stepUp z U) f = width z f +
        (if U (true,f) then 1 else 0) - (if U (false,f) then 1 else 0) := by
      simp only [width,stepUp]
      ring_nf
    simp only [score,d,sum_sub_distrib,sum_add_distrib,visited]
    rw [sum_boole (fun f => U (true,f)),sum_boole (fun f => U (false,f))]
  have m := h.2 _ feas
  rw [score',eq] at m
  have := card_le_card le
  omega

assert_kernel_only assignment

variable [Fintype A]

def mass (m : A → ℕ) (v : A → ℤ) := ∑ e, (m e : ℤ) * v e
def drop (D : Net A F) (u : F → ℤ) (e : A) := u (D.s e) - u (D.t e)
def atFace (D : Net A F) (f : F) (e : A) : ℤ := if D.s e = f then 1 else 0
def Balanced (D : Net A F) (m : A → ℕ) := ∀ u, mass m (drop D u) = 0
def Covers (D : Net A F) (m : A → ℕ) := ∀ f, f ≠ D.root → 1 ≤ mass m (atFace D f)

omit [Fintype F] in
theorem mass_nonneg (m : A → ℕ) {v : A → ℤ} (h : ∀ e, 0 ≤ v e) : 0 ≤ mass m v :=
  sum_nonneg fun e _ => mul_nonneg (Int.natCast_nonneg _) (h e)

omit [Fintype F] in
theorem face_nonneg (D : Net A F) (m : A → ℕ) (f : F) :
    0 ≤ mass m (atFace D f) :=
  mass_nonneg _ fun e => by unfold atFace; split <;> decide

def bump (m : A → ℕ) (e i : A) := m i + if i = e then 1 else 0

omit [Fintype F] in
theorem bump_mass (m : A → ℕ) (e : A) (v : A → ℤ) :
    mass (bump m e) v = mass m v + v e := by
  simp [mass,bump,add_mul,sum_add_distrib,ite_mul]

omit [Fintype F] in
theorem trace {f : F} {a : Node F} (h : Valid D c z)
    (p : ReflTransGen (Tight D c z) (true,f) a) :
    ∃ m : A → ℕ, mass m c = z (true,f) - z a ∧
      (∀ u, mass m (drop D u) = u f - u a.2) ∧
      (a = (true,f) ∨ f = D.root ∨ 1 ≤ mass m (atFace D f)) := by
  induction p with
  | refl => exact ⟨fun _ => 0,by simp [mass],by simp [mass],.inl rfl⟩
  | @tail b a _ t ih =>
    obtain ⟨m,cost,bal,start⟩ := ih
    cases t with
    | stay g eq =>
      exact ⟨m,by rw [← eq];exact cost,bal,by simp at start; exact .inr start⟩
    | outer =>
      have eq := le_antisymm h.fixed (h.ordered _)
      refine ⟨m,by rw [← eq]; exact cost,bal,?_⟩
      rcases start with e|e|e
      · exact .inr (.inl (congrArg Prod.snd e.symm))
      · exact .inr (.inl e)
      · exact .inr (.inr e)
    | cross e eq =>
      refine ⟨bump m e,?_,?_,?_⟩
      · rw [bump_mass,cost,eq]; ring
      · intro u
        rw [bump_mass,bal,drop]
        dsimp
        ring
      · rw [bump_mass]
        have nn := face_nonneg D m f
        rcases start with he|he|he
        · have ef : D.s e = f := congrArg Prod.snd he
          rw [atFace,ite_eq_left ef]
          exact .inr (.inr (by omega))
        · exact .inr (.inl he)
        · right; right
          exact he.trans (le_add_of_nonneg_right (by unfold atFace; split <;> decide))

theorem collect (q : F → A → ℕ) (v : A → ℤ) :
    mass (fun e => ∑ f, q f e) v = ∑ f, mass (q f) v := by
  simp only [mass, Nat.cast_sum,Finset.sum_mul]
  exact sum_comm

/-- Every width maximum has a dual circulation at the same cost. -/
theorem circulation (h : Maximal D c z) :
    ∃ m : A → ℕ, Balanced D m ∧ Covers D m ∧ mass m c = score z := by
  obtain ⟨π,path⟩ := assignment h
  choose q cost bal start using fun f => trace h.1 (path f)
  refine ⟨fun e => ∑ f, q f e,?_,?_,?_⟩
  · intro u
    rw [collect]
    simp only [bal,sum_sub_distrib,Equiv.sum_comp π u,sub_self]
  · intro f hf
    rw [collect]
    have l : 1 ≤ mass (q f) (atFace D f) := by simpa [hf] using start f
    exact l.trans (single_le_sum (fun i _ => face_nonneg D (q i) f) (mem_univ f))
  · rw [collect]
    simp only [cost,score,width,sum_sub_distrib,Equiv.sum_comp π (fun g => z (false,g))]

assert_kernel_only maximize
assert_kernel_only circulation

end
end TetraStereo.Clar.Dual
