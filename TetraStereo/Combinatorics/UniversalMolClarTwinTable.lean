module

public import TetraStereo.Combinatorics.UniversalMolClarTwinPauli
public import TetraStereo.Combinatorics.UniversalMolClarPhysicalRepresentation

@[expose] public section

/-! # A fixed Pauli setting recovers every physical marginal -/
namespace TetraStereo.Clar.Twin
open Finset Columns Product Quantum Support Matching Inertia
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → I → Prop} {c : Chart E} {t : ℝ}

variable [Fintype I] {r s : ℕ} {A : Ens (Bits I) r} {B : Ens (Bits I) s}

variable [DecidableEq I]

theorem frequency_read (c : Chart E) (A : Ens (Bits I) r) (z : Bits I) :
    Quantum.read A (effect (Physical.setting (mask c) (labels c z))) =
      (frequency 1 c A z : ℂ) := by
  rw [←effect_eq]
  exact (Physical.read_inst _ _).trans (frequency_eq 1 c A z)

theorem SameReal.tables (h : SameReal A B) : Physical.Tables A B := by
  intro a z
  have real : Product.IsReal (Physical.setting a z) := by
    intro i b
    cases u : a i <;> cases v : z i <;> cases b <;>
      simp [Physical.setting,Physical.bra,u,v]
  exact (Physical.read_inst _ _).trans ((h _ real).trans (Physical.read_inst _ _))

theorem tables (c : Chart E) (a : Drawn E A) (b : Drawn E B) :
    Physical.Tables A B ↔ SameReal A B := by
  refine ⟨fun h => (measured (t := 1) one_ne_zero c a b).mp ?_,SameReal.tables⟩
  funext z
  apply Complex.ofReal_injective
  rw [←frequency_read,←frequency_read,h]

theorem one_setting (c : Chart E) (a : Drawn E A) (b : Drawn E B) :
    (∀ z, Quantum.read A (effect (Physical.setting (mask c) z)) =
      Quantum.read B (effect (Physical.setting (mask c) z))) ↔ Physical.MarginalTables A B := by
  rw [Physical.all_marginals]
  refine ⟨fun h => (tables c a b).mpr ((measured (t := 1) one_ne_zero c a b).mp ?_),
    fun h => h _⟩
  funext z
  apply Complex.ofReal_injective
  rw [←frequency_read,←frequency_read,h]

theorem read_to_energy {H : Type*} {f g : Fintype H} {r s : ℕ}
    {A : Ens H r} {B : Ens H s}
    (h : @Quantum.read H r f A eye = @Quantum.read H s f B eye) :
    @energy H r g A = @energy H s g B := by
  have eq : @Quantum.read H r g A eye = @Quantum.read H s g B eye :=
    (Physical.read_inst _ _).trans (h.trans (Physical.read_inst _ _))
  rwa [read_energy,read_energy,Complex.ofReal_inj] at eq

theorem count_inst {H : Type*} {f g : Fintype H} :
    @Fintype.card H f - 1 = @Fintype.card H g - 1 := by
  rw [Subsingleton.elim f g]

theorem optimal_entries (c : Chart E) :
    ∃ T : Finset (Bits I), T.card = Fintype.card (Double E) - 1 ∧
      ∀ {r s} {A : Ens (Bits I) r} {B : Ens (Bits I) s}, Drawn E A → Drawn E B →
        Quantum.read A eye = Quantum.read B eye →
          ((∀ z ∈ T, Quantum.read A (effect (Physical.setting (mask c) z)) =
            Quantum.read B (effect (Physical.setting (mask c) z))) ↔ Physical.MarginalTables A B) := by
  obtain ⟨U,len,ok⟩ := selected_measurements (t := 1) one_ne_zero c
  have inj : Function.Injective (labels c) := Function.Involutive.injective (involutive c)
  refine ⟨U.image (labels c),(card_image_of_injective _ inj).trans (len.trans count_inst),?_⟩
  intro r s A B a b m
  rw [Physical.all_marginals]
  refine ⟨fun h => SameReal.tables ?_,fun h z _ => h _ z⟩
  apply (ok a b (read_to_energy m)).mp
  intro z hz
  apply Complex.ofReal_injective
  rw [←frequency_read,←frequency_read,h _ (mem_image_of_mem _ hz)]

theorem selected_real (c : Chart E) :
    ∃ T : Finset (Bits I), T.card = Fintype.card (Double E) - 1 ∧
      ∀ {s} {f : Bits I → ℂ} {B : Ens (Bits I) s},
        Drawn E (Quantum.vector f) → Drawn E B → RealRay f →
        Quantum.read (Quantum.vector f) eye = Quantum.read B eye →
        (∀ z ∈ T, Quantum.read (Quantum.vector f) (effect (Physical.setting (mask c) z)) =
          Quantum.read B (effect (Physical.setting (mask c) z))) →
        gram (Quantum.vector f) = gram B := by
  obtain ⟨T,len,ok⟩ := optimal_entries c
  refine ⟨T,len,?_⟩
  intro s f B a b real m eq
  exact real_ray real ((tables c a b).mp (Physical.all_marginals.mp ((ok a b m).mp eq)))

assert_kernel_only tables
assert_kernel_only one_setting
assert_kernel_only optimal_entries
assert_kernel_only selected_real
end
end TetraStereo.Clar.Twin
