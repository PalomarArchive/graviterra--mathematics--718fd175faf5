module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-!
# Two versus three rounds of single-qubit measurements

This is an independent statement of Theorem 1 and Corollaries 2 and 3 of
*An exponential separation between two and three rounds of single-qubit
measurements* (Graviterra, Hexagon 2612.04507v1). Read `round_separation`
and `RoundBounds` at the end first. The definitions above them spell out
the graph hypothesis, the states, and the observation and decision models.

The only placeholder is the theorem being compared. All quantities in
the claim are defined here with imports from Mathlib alone.
-/

namespace TetraStereo.Clar
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section

/-! ## Bipartite graphs, matchings and simultaneous alternating cycles -/

variable {I : Type*} {E : I → I → Prop}

/-- The two vertex classes of a balanced bipartite graph. -/
abbrev Sites (I : Type*) := I ⊕ I

/-- Computational basis labels, one bit for each site. -/
abbrev Bits (I : Type*) := Sites I → Bool

/-- Integer coordinates for a cell of the honeycomb. -/
abbrev Point := ℤ × ℤ

/-- The three possible left neighbors of a right vertex. -/
def Neighbor (a b : Point) : Prop :=
  (a.1 = b.1 ∧ a.2 = b.2) ∨ (a.1 = b.1 + 1 ∧ a.2 = b.2) ∨
  (a.1 = b.1 ∧ a.2 = b.2 + 1)

/-- A perfect matching from right to left using only the edges of E. -/
def Allowed (E : I → I → Prop) (P : Perm I) := ∀ i, E i (P i)

/-- An injective placement of each vertex class on its own sublattice. -/
structure Chart (E : I → I → Prop) where
  L : I → Point
  R : I → Point
  li : Function.Injective L
  ri : Function.Injective R
  near : ∀ i j, E i j → Neighbor (L j) (R i)

section
variable [Fintype I]

/-- P is a perfect matching. On each tagged set of three right vertices,
P⁻¹Q preserves the set and has no fixed point. It therefore cycles those
vertices, giving a six-cycle alternating in P. Tags enforce disjointness. -/
def Sextets (E : I → I → Prop) (n : ℕ) : Prop :=
  ∃ (P Q : Perm I) (tag : I → Option (Fin n)), Allowed E P ∧ Allowed E Q ∧
    (∀ j, tag (P.symm (Q j)) = tag j) ∧
    (∀ j, tag j ≠ none → Q j ≠ P j) ∧
    ∀ k, (univ.filter (fun j => tag j = some k)).card = 3

/-- The maximum number of disjoint sextets alternating in a common matching. -/
def ClarNumber (E : I → I → Prop) (n : ℕ) :=
  Sextets E n ∧ ∀ k, Sextets E k → k ≤ n

end

/-! ## A solid honeycomb patch

The two ends of each dual edge represent the cells on the two sides of
a honeycomb edge. Cells outside the patch share the label `none`. -/

end
noncomputable section
namespace Dual

/-- Oriented edges on the dual cells, with a distinguished exterior cell. -/
structure Net (A F : Type*) where
  s : A → F
  t : A → F
  root : F
end Dual

variable {I : Type*} {E : I → I → Prop}

namespace Hex
open _root_.TetraStereo.Clar.Dual
variable {B : Finset Point}

/-- One step west in the cell coordinates. -/
def west (p : Point) : Point := (p.1 - 1,p.2)

/-- One step south in the cell coordinates. -/
def south (p : Point) : Point := (p.1,p.2 - 1)

/-- One step east in the cell coordinates. -/
def east (p : Point) : Point := (p.1 + 1,p.2)

/-- First adjacent cell of the dual edge at the bond from r to l. -/
def start (r l : Point) := if l = r then west r else if l = east r then south r else r

/-- Second adjacent cell of the dual edge at the bond from r to l. -/
def finish (r l : Point) := if l = r then south r else if l = east r then r else west r

/-- A cell belonging to the patch, or the exterior. -/
abbrev Face (B : Finset Point) := Option (↥B)

/-- Collapse all cells outside the patch to a single label. -/
def face (B : Finset Point) (p : Point) : Face B := if h : p ∈ B then some ⟨p,h⟩ else none

/-- An ordered right-left pair joined by a bond. -/
abbrev Edge (E : I → I → Prop) := {e : I × I // E e.1 e.2}

/-- The right endpoint of a bond. -/
def R (e : Edge E) := e.val.1

/-- The left endpoint of a bond. -/
def L (e : Edge E) := e.val.2

/-- The dual network of a patch with exterior as root. -/
def net (a : Chart E) (B : Finset Point) : Net (Edge E) (Face B) where
  s e := face B (start (a.R (R e)) (a.L (L e)))
  t e := face B (finish (a.R (R e)) (a.L (L e)))
  root := none

/-- Left-to-right bonds with at least one exterior side. -/
def Rim (D : Net (Edge E) (Face B)) (v w : I ⊕ I) :=
  ∃ e, (D.s e = none ∨ D.t e = none) ∧ v = .inl (L e) ∧ w = .inr (R e)

/-- Incidence of a vertex with an edge. -/
def star (v : I ⊕ I) (e : Edge E) := v = .inl (L e) ∨ v = .inr (R e)

/-- Number of bonds incident with a vertex. -/
def deg [Fintype I] (E : I → I → Prop) (v : I ⊕ I) :=
  (univ.filter fun e : Edge E => star v e).card

/-- The patch contains exactly the bonds bounding its cells. The exterior
is connected, expressed by constancy of every locally constant integer
labeling. All vertices of degree other than three lie on one rim component. -/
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

end Hex

namespace Support

/-- The symmetric adjacency relation on the union of the vertex classes. -/
def graph (E : I → I → Prop) : Sites I → Sites I → Prop
  | .inl l, .inr r => E r l
  | .inr r, .inl l => E r l
  | _, _ => False
end Support

end
end TetraStereo.Clar

/-! ## Pure states and the Born rule

An amplitude vector is a function of bit strings. An ensemble is a matrix
whose columns are subnormalized pure amplitudes. Only one column is
needed for each of the two pure hypotheses. -/

namespace TetraStereo.Clar
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section

namespace Inertia
variable {A : Type*} [Fintype A] {r : ℕ}

/-- The ensemble kernel in conjugate-first convention. -/
def gram (v : A → Fin r → ℂ) (i j : A) := ∑ k, conj (v i k) * v j k
end Inertia

namespace Quantum
open Inertia

section
/-- An operator given by its matrix entries. -/
abbrev Obs (H : Type*) := H → H → ℂ

/-- A family of r amplitude vectors stored as columns. -/
abbrev Ens (H : Type*) (r : ℕ) := H → Fin r → ℂ

/-- A list of physical vectors indexed by logical basis labels. -/
abbrev Code (L H : Type*) := L → H → ℂ

variable {H L : Type*} {r : ℕ}

/-- Identity operator. -/
def eye : Obs H := fun x y => if x = y then 1 else 0

/-- The j-th column of the ensemble. -/
def ket (A : Ens H r) (j : Fin r) (x : H) := A x j

/-- Place a pure amplitude vector in a one-column ensemble. -/
def vector (a : H → ℂ) : Ens H 1 := fun x _ => a x

/-- The matrix element of O between a and b. -/
def form [Fintype H] (a b : H → ℂ) (O : Obs H) :=
  ∑ x, ∑ y, conj (a x) * b y * O x y

/-- Entrywise contraction with a kernel in conjugate-first convention. -/
def pair [Fintype H] (D O : Obs H) := ∑ x, ∑ y, D x y * O x y

/-- The expectation of O in an ensemble. -/
def read [Fintype H] (A : Ens H r) (O : Obs H) := pair (gram A) O

/-- Matrix elements of O in the family V. -/
def pull [Fintype H] (V : Code L H) (O : Obs H) : Obs L :=
  fun i j => form (V i) (V j) O

/-- The superposition of vectors from V with amplitudes v. -/
def lift [Fintype L] (V : Code L H) (v : L → ℂ) (x : H) := ∑ i, v i * V i x

/-- Scalar multiplication of an operator. -/
def scaled (c : ℂ) (O : Obs H) : Obs H := fun x y => c * O x y

/-- Total squared norm of the columns. -/
def energy [Fintype H] (A : Ens H r) := ∑ x, ∑ j, Complex.normSq (A x j)

variable [Fintype L] [Fintype H]

/-- The Gram matrix of V equals a nonzero multiple of the identity. -/
def Ortho (V : Code L H) (c : ℂ) := c ≠ 0 ∧ pull V eye = scaled c eye

end

section
variable {J : Type*}
/-- Bit strings indexed by the set of spins. -/
abbrev Spin (J : Type*) := J → Bool
end

section
variable {J H L U : Type*} [Fintype J]

/-- Tensor product in product bases. -/
def tens (V : J → Code L H) : Code (J → L) (J → H) :=
  fun x y => ∏ j, V j (x j) (y j)

/-- Use the same single-site map at every site. -/
def power (J : Type*) [Fintype J] (V : Code L H) := tens (fun _ : J => V)

end

/-- Determinant of a two-by-two matrix. -/
def det (U : Obs Bool) := U false false * U true true - U false true * U true false

namespace Dimer

/-- The four basis labels of a dimer. -/
abbrev State := Spin Bool

/-- The two endpoint bits, in order. -/
def spin (a b : Bool) : State := fun i => if i then b else a

/-- The positive coefficient 1/√2. -/
def d : ℂ := (Real.sqrt 2 : ℂ)⁻¹

/-- The antisymmetric normalized two-spin singlet. -/
def V : Code Unit State := fun _ x =>
  if x false = x true then 0 else if x false then -d else d
end Dimer

variable {H G D : Type*}
/-- A product of independent dimer singlets. -/
def tailKet (D : Type*) [Fintype D] := power D Dimer.V (fun _ => ())

end Quantum
open Quantum

namespace Bonds
variable {I : Type*} [Fintype I]

/-- Regroup the spin bits into the endpoint pairs of a perfect matching. -/
def groups (p : Perm I) : Bits I ≃ (I → Dimer.State) where
  toFun x i := Dimer.spin (x (.inl (p i))) (x (.inr i))
  invFun f := Sum.elim (fun j => f (p.symm j) false) (fun i => f i true)
  left_inv x := by
    funext j
    cases j with
    | inl j =>
      change x (.inl (p (p.symm j))) = x (.inl j)
      rw [p.apply_symm_apply]
    | inr j => rfl
  right_inv f := by
    funext i b
    cases b with
    | false =>
      change f (p.symm (p i)) false = f i false
      rw [p.symm_apply_apply]
    | true => rfl

/-- Product of oriented singlets along a perfect matching. -/
def bond (p : Perm I) (x : Bits I) := tailKet I (groups p x)

end Bonds

namespace Matching
variable {I : Type*} [Fintype I]

/-- Perfect matchings supported by E. -/
abbrev Drawing (E : I → I → Prop) := {P : Perm I // Allowed E P}

/-- Complex amplitudes indexed by the allowed matchings. -/
abbrev Coeff (E : I → I → Prop) := Drawing E → ℂ
end Matching

namespace Support
open Matching

section
variable {I : Type*} {E : I → I → Prop} [Fintype I]

/-- Superpose the valence-bond vectors with the given coefficients. -/
def synthesize (a : Coeff E) (x : Bits I) := ∑ P, a P * Bonds.bond P.val x

end

/-- Invariance under the simultaneous action of every single-qubit special unitary. -/
def Invariant {V : Type*} [Fintype V] [DecidableEq V] (f : Spin V → ℂ) :=
  ∀ U : Obs Bool, det U = 1 → Ortho U 1 → lift (power V U) f = f

variable {I : Type*} [Fintype I] [DecidableEq I] {r : ℕ}

/-- Each ensemble column lies in the span of the allowed valence-bond vectors. -/
def Drawn (E : I → I → Prop) (A : Ens (Bits I) r) :=
  ∃ a : Fin r → Coeff E, ∀ j, synthesize (a j) = ket A j
end Support

namespace Affinity

/-- A single-qubit measurement row. -/
abbrev Bra := Bool → ℂ

variable {Z : Type*} [Fintype Z]

/-- Completeness of the rank-one effects associated with a family of rows. -/
def Frame (f : Z → Bra) : Prop :=
  ∀ a b : Bool, ∑ z, conj (f z a) * f z b = if a = b then 1 else 0

/-- Three right or left sites on a six-cycle. -/
abbrev Tri := Fin 3

/-- Cycle the three positions. -/
def turn : Equiv.Perm Tri where
  toFun := ![1,2,0]
  invFun := ![2,0,1]
  left_inv := by decide
  right_inv := by decide

/-- Select either of the two alternating matchings of a six-cycle. -/
def step (s : Bool) : Equiv.Perm Tri := if s then turn else Equiv.refl _

/-- Squared normalization denominator for a six-spin branch. -/
def den (b : Bool) : ℝ := if b then 12 else 20

/-- Normalization coefficient of a six-spin branch. -/
def scale (b : Bool) : ℂ := ((Real.sqrt (den b))⁻¹ : ℝ)

/-- Signed coefficient of the matching s in the branch b. -/
def coefficient (b s : Bool) := if b && s then -scale b else scale b

end Affinity

namespace Hidden
open Affinity

variable {I J : Type*} {n : ℕ}

/-- Two vertex orderings with n disjoint triples and a common remainder J. -/
structure Layout (I J : Type*) (n : ℕ) where
  R : (Fin n × Tri) ⊕ J ≃ I
  L : (Fin n × Tri) ⊕ J ≃ I

/-- Independently choose the matching on each of the n six-cycles. -/
def choose (s : Fin n → Bool) : Equiv.Perm (Fin n × Tri) where
  toFun y := (y.1,step (s y.1) y.2)
  invFun y := (y.1,(step (s y.1)).symm y.2)
  left_inv y := by simp
  right_inv y := by simp

/-- Combine cycle choices with a fixed matching on the remaining vertices. -/
def Layout.drawing (l : Layout I J n) (s : Fin n → Bool) : Equiv.Perm I :=
  l.R.symm.trans ((Equiv.sumCongr (choose s) (Equiv.refl J)).trans l.L)

/-- All of these independent choices are supported by E. -/
def Layout.Valid (l : Layout I J n) (E : I → I → Prop) : Prop :=
  ∀ s, Allowed E (l.drawing s)

variable [Fintype I]

/-- Convert each local coefficient to the normalized dimer convention. -/
def multiplier (b : Bool) (s : Fin n → Bool) :=
  ∏ k, coefficient b (s k) / Dimer.d ^ 3

/-- A product branch expanded as a sum over all cycle choices. -/
def Layout.branch (l : Layout I J n) (b : Bool) : Bits I → ℂ :=
  ∑ s, multiplier b s • Bonds.bond (l.drawing s)

/-- The normalized sum (false) or difference (true) of the two branches. -/
def Layout.cat (l : Layout I J n) (b : Bool) : Bits I → ℂ :=
  Dimer.d • (if b then l.branch false - l.branch true else l.branch false + l.branch true)

/-- A normalized real singlet in the span of the valence-bond states of E. -/
def Target (E : I → I → Prop) (v : Bits I → ℂ) : Prop :=
  Support.Drawn E (vector v) ∧ Support.Invariant v ∧
    energy (vector v) = 1 ∧ ∀ z, conj (v z) = v z

end Hidden
end
end TetraStereo.Clar

/-! ## Two parallel rounds with classical feedback

Each site is measured exactly once in the complete representation.
A trivial one-effect measurement fills an unused site, and zero effects
can pad alphabets. The second batch receives the first batch's entire
report. Both the rank-one and general positive-effect forms are explicit.
-/

namespace TetraStereo.Clar
open Finset Affinity Quantum
open scoped Classical ComplexConjugate
noncomputable section

namespace Affinity.Batch

/-- A first parallel batch of measurement rows and a second chosen from its report. -/
structure Plan (I Z : Type*) where
  pad : Z
  early : I → Bool
  initial : I → Z → Bra
  next : (I → Z) → I → Z → Bra

variable {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z]

/-- Every local measurement is complete, and earlier settings remain fixed. -/
structure Plan.Valid (r : Plan I Z) : Prop where
  base : ∀ i, Frame (r.initial i)
  frame : ∀ y i, Frame (r.next y i)
  keep : ∀ y i, r.early i = true → r.next y i = r.initial i

/-- Reveal exactly the first-batch outcomes and pad all other coordinates. -/
def report (pad : Z) (A : I → Bool) (z : I → Z) (i : I) := if A i then z i else pad

/-- The outcomes available when selecting the second batch. -/
def Plan.prefix (r : Plan I Z) := report r.pad r.early

/-- The measurement rows on a complete outcome path. -/
def Plan.setting (r : Plan I Z) (z : I → Z) := r.next (r.prefix z)

end Affinity.Batch

namespace Hidden
open Affinity.Batch

section
variable {V Z : Type*} [Fintype V] [DecidableEq V] [Fintype Z]

/-- Product amplitude for outcome z on a computational basis state x. -/
def basisAmp (F : V → Z → Bra) (x : V → Bool) (z : V → Z) : ℂ :=
  ∏ i, F i (z i) (x i)

/-- Amplitude for outcome z on a pure state v. -/
def observed (F : V → Z → Bra) (v : (V → Bool) → ℂ) (z : V → Z) : ℂ :=
  ∑ x, basisAmp F x z * v x

end

section
variable {I J Z : Type*} [Fintype I] [Fintype Z]

/-- Total variation distance on a finite outcome space. -/
def variation {K : Type*} [Fintype K] (P Q : K → ℝ) : ℝ :=
  ∑ z, |P z - Q z| / ((2 : ℕ) : ℝ)

/-- Born probabilities for a product of measurement rows. -/
def table (F : Sites I → Z → Bra) (v : Bits I → ℂ) (z : Sites I → Z) : ℝ :=
  Complex.normSq (observed F v z)

/-- Born probabilities along the paths of a two-batch row plan. -/
def batchTable (r : Plan (Sites I) Z) (v : Bits I → ℂ) (z : Sites I → Z) := table (r.setting z) v z

/-- A nonnegative probability mass function of total mass one. -/
def Distribution {K : Type*} [Fintype K] (P : K → ℝ) : Prop :=
  (∀ z, 0 ≤ P z) ∧ ∑ z, P z = 1

end

section
variable {I Z : Type*} [Fintype I] [Fintype Z]
open scoped ComplexOrder in
/-- A finite family of positive semidefinite single-qubit effects summing to identity. -/
def POVM (M : Z → Obs Bool) : Prop :=
  (∀ z, (Matrix.of (M z)).PosSemidef) ∧ ∑ z, M z = eye

/-- Born probabilities for a tensor product of single-qubit effects. -/
def record (M : Sites I → Z → Obs Bool) (v : Bits I → ℂ) (z : Sites I → Z) : ℝ :=
  (read (vector v) (tens (fun i => M i (z i)))).re

end

section
variable {V Z : Type*} [Fintype Z]

/-- A two-batch measurement allowing general single-qubit effects. -/
structure EffectPlan (V Z : Type*) where
  pad : Z
  early : V → Bool
  initial : V → Z → Obs Bool
  next : (V → Z) → V → Z → Obs Bool

/-- POVM completeness at every history and preservation of earlier settings. -/
structure EffectPlan.Valid (r : EffectPlan V Z) : Prop where
  base : ∀ i, POVM (r.initial i)
  effects : ∀ y i, POVM (r.next y i)
  keep : ∀ y i, r.early i = true → r.next y i = r.initial i

/-- Local effects chosen using only the first batch's report. -/
def EffectPlan.setting (r : EffectPlan V Z) (z : V → Z) :=
  r.next (report r.pad r.early z)

end

section
variable {I Z : Type*} [Fintype I] [Fintype Z]

/-- The full outcome law of a two-batch plan on a single copy. -/
def batchRecord (s : EffectPlan (Sites I) Z) (v : Bits I → ℂ) (z : Sites I → Z) :=
  record (s.setting z) v z
end

section
variable {K : Type*} [Fintype K]

/-- Acceptance probability and expected copy count under one hypothesis. -/
structure Result where
  accept : ℝ
  copies : ℝ

/-- Average the branch statistics with respect to P. -/
def average (P : K → ℝ) (x : K → ℝ) := ∑ z, P z * x z

/-- Combine continuation results and charge the present node's copy cost. -/
def mix (P : K → ℝ) (A : K → Result) (cost : ℕ) : Result :=
  ⟨average P (fun z => (A z).accept), cost + average P (fun z => (A z).copies)⟩

/-- Equal-prior probability of a correct decision, where acceptance selects the first state. -/
def success (x y : Result) := (x.accept + (1-y.accept)) / ((2 : ℕ) : ℝ)

end

variable {I : Type*} [Fintype I]

/-- Finite adaptive decision trees on independent copies with a copy cap k.
A node stops, draws private randomness, or measures a fresh copy with a
two-batch plan. The continuation depends on the entire outcome. The two
result records are evaluated on the same tree under the two hypotheses. -/
inductive TwoTest (v w : Bits I → ℂ) : ℕ → Result → Result → Prop
  | stop (k : ℕ) (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) :
      TwoTest v w k ⟨p,0⟩ ⟨p,0⟩
  | random {k : ℕ} {K : Type} [Fintype K] (P : K → ℝ) (p : Distribution P)
      {A B : K → Result} (next : ∀ z, TwoTest v w k (A z) (B z)) :
      TwoTest v w k (mix P A 0) (mix P B 0)
  | rows {k : ℕ} {Z : Type} [Fintype Z] (s : Plan (Sites I) Z) (h : s.Valid)
      {A B : (Sites I → Z) → Result} (next : ∀ z, TwoTest v w k (A z) (B z)) :
      TwoTest v w (k+1) (mix (batchTable s v) A 1) (mix (batchTable s w) B 1)
  | effects {k : ℕ} {Z : Type} [Fintype Z] (s : EffectPlan (Sites I) Z) (h : s.Valid)
      {A B : (Sites I → Z) → Result} (next : ∀ z, TwoTest v w k (A z) (B z)) :
      TwoTest v w (k+1) (mix (batchRecord s v) A 1) (mix (batchRecord s w) B 1)

end Hidden

/-! ## Three layers of single-qubit projective measurements -/

namespace Affinity.Triple

/-- Assign each spin to one layer and supply a binary measurement at each history. -/
structure Scheme (V : Type*) (m : ℕ) where
  layer : V → Fin m
  setting : (V → Bool) → V → Bool → Bra

/-- Every measurement is complete and depends only on strictly earlier outcomes. -/
structure Scheme.Valid {V : Type*} {m : ℕ} (s : Scheme V m) : Prop where
  frame : ∀ z i, Frame (s.setting z i)
  causal : ∀ z w i, (∀ j, s.layer j < s.layer i → z j = w j) → s.setting z i = s.setting w i

end Affinity.Triple

namespace Hidden
open Affinity.Triple

section
variable {I : Type*} [Fintype I] {m : ℕ}

/-- Born probabilities along the paths of a layered scheme. -/
def schemeTable (s : Scheme (Sites I) m) (v : Bits I → ℂ) (z : Bits I) :=
  table (s.setting z) v z
end

variable {K : Type*} [Fintype K]

/-- Equal-prior success of the decision D on the two outcome laws. -/
def winChance (P Q : K → ℝ) (D : K → Bool) :=
  ∑ z, if D z then P z / ((2 : ℕ) : ℝ) else Q z / ((2 : ℕ) : ℝ)

end Hidden
end
end TetraStereo.Clar

namespace TetraStereo.Clar.Hidden.Paper
open Affinity Affinity.Triple Quantum
open scoped Classical
noncomputable section

/-- All guarantees for a single ordered pair of real, orthogonal singlets.

The first distance bound is on the outcome distributions of one copy.
The two cost bounds on finite tests include both conditional expectations
and the copy cap. The second cost implication is Corollary 2. The three-round
upper bound permits a decision tailored to this pair of states. -/
def RoundBounds {I : Type*} [Fintype I] (η : ℝ) (E : I → I → Prop) (n : ℕ)
    (v w : Bits I → ℂ) : Prop :=
  Target E v ∧ Target E w ∧ form v w eye = 0 ∧
  (∀ {Z : Type} [Fintype Z] (s : EffectPlan (Sites I) Z), s.Valid →
    variation (batchRecord s v) (batchRecord s w) ≤ η ^ n) ∧
  (∀ {k x y}, TwoTest v w k x y → ((2 : ℕ) : ℝ)/3 ≤ success x y →
    η⁻¹ ^ n / 3 ≤ x.copies ∧ η⁻¹ ^ n / 3 ≤ y.copies ∧ η⁻¹ ^ n / 3 ≤ (k : ℝ)) ∧
  (∀ {k x y}, TwoTest v w k x y → ((2 : ℕ) : ℝ)/3 ≤ x.accept → y.accept ≤ 1/3 →
    η⁻¹ ^ n / 3 ≤ x.copies ∧ η⁻¹ ^ n / 3 ≤ y.copies ∧ η⁻¹ ^ n / 3 ≤ (k : ℝ)) ∧
  ∃ s : Scheme (Sites I) 3, s.Valid ∧ ∃ D,
    (3 + (3/5 : ℝ)^n)/4 ≤ winChance (schemeTable s v) (schemeTable s w) D ∧
    3/4 < winChance (schemeTable s v) (schemeTable s w) D

universe u₁ u₂

/-- Theorem 1 and Corollaries 2 and 3. A single rate works for every graph
with a positive number n of disjoint six-cycles alternating in a common
perfect matching. It works for the explicit pair in every valid layout.
Connected solid patches attain n = 7h with exactly 50h sites for every
positive h. -/
theorem round_separation :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
    (∀ (I : Type u₁) [Fintype I] (E : I → I → Prop) (n : ℕ),
      0 < n → Sextets E n → ∃ v w, RoundBounds η E n v w) ∧
    (∀ (I : Type u₁) (J : Type u₂) [Fintype I] [Fintype J]
        (E : I → I → Prop) (n : ℕ) (l : Layout I J n),
      l.Valid E → 0 < n → RoundBounds η E n (l.cat false) (l.cat true)) ∧
    ∀ (h : ℕ), 0 < h →
      ∃ (E : (Fin h × Fin 25) → (Fin h × Fin 25) → Prop)
        (a : Chart E) (B : Finset Point),
        Hex.Solid a B ∧
        (∀ v w, Relation.EqvGen (Support.graph E) v w) ∧
        Fintype.card (Sites (Fin h × Fin 25)) = 50*h ∧
        ClarNumber E (7*h) ∧
        ∃ v w, RoundBounds η E (7*h) v w := by
  sorry

end
end TetraStereo.Clar.Hidden.Paper
