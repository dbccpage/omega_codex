import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.ValuationRing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.DecompositionInertia.InertiaFieldResidueSurjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.Henselian.InertiaFixedField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.DecompositionInertia.InertiaFieldDiscreteValuation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.DiscreteRestrictionOverPrime
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.Henselian.UniqueValuationExtension

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLifts₂
open Polynomial IsLocalRing
open ShtukaTheory.Abelian (Qbar GalQ IsPrimeOver IsFrob)

namespace InertiaFieldHenselian

theorem henselian_of_equiv {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [HenselianLocalRing S] (e : R ≃+* S) :
    HenselianLocalRing R where
  toIsLocalRing := inferInstance
  is_henselian f hf a h hu := by
    have hm : ∀ x, x ∈ maximalIdeal R ↔ e x ∈ maximalIdeal S := fun x => by
      rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, MulEquiv.isUnit_map]
    have ev : ∀ (q : R[X]) x, (q.map (e : R →+* S)).eval (e x) = e (q.eval x) := fun q x => by
      rw [eval_map]
      exact eval₂_hom (e : R →+* S) x
    obtain ⟨b, hb, hb'⟩ := HenselianLocalRing.is_henselian (f.map (e : R →+* S)) (hf.map _) (e a)
      (by rw [ev]; exact (hm _).1 h) (by rw [derivative_map, ev]; exact hu.map e)
    obtain ⟨b, rfl⟩ := e.surjective b
    refine ⟨b, ?_, ?_⟩
    · apply e.injective
      rw [← ev, map_zero]
      exact hb
    · rw [hm, map_sub]
      exact hb'

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (O : ValuationSubring Ω) (L : IntermediateField F Ω)

def infEquiv : O.comap (algebraMap L Ω) ≃+* ↥(O.toSubring ⊓ L.toSubring) where
  toFun a := ⟨a.1.1, a.2, a.1.2⟩
  invFun a := ⟨⟨a.1, a.2.2⟩, a.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def incl : O.comap (algebraMap L Ω) →+* O where
  toFun a := ⟨a.1.1, a.2⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

instance : IsLocalHom (incl O L) where
  map_nonunit a h := by
    obtain ⟨b, hb⟩ := h.exists_right_inv
    have h1 : (a.1.1 : Ω) * b = 1 := congrArg Subtype.val hb
    have h2 : (b : Ω) ∈ L := by
      rw [eq_inv_of_mul_eq_one_right h1]
      exact inv_mem a.1.2
    exact IsUnit.of_mul_eq_one ⟨⟨b, h2⟩, b.2⟩ (Subtype.ext (Subtype.ext h1))

def Onto : Prop := ∀ a ∈ O, ∃ c, c ∈ L ∧ c ∈ O ∧ ∃ h : a - c ∈ O, (⟨a - c, h⟩ : O) ∈ maximalIdeal O

theorem isAlgClosed_residue [IsAlgClosed Ω] (h : Onto O L) : IsAlgClosed (ResidueField (O.comap (algebraMap L Ω))) := by
  have := O.isAlgClosed_residueField
  have hs : Function.Surjective (ResidueField.map (incl O L)) := fun x => by
    obtain ⟨a, rfl⟩ := residue_surjective x
    obtain ⟨c, hL, hO, h1, h2⟩ := h a a.2
    refine ⟨residue _ ⟨⟨c, hL⟩, hO⟩, ?_⟩
    rw [ResidueField.map_residue, eq_comm, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact h2
  exact IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective _ ⟨(ResidueField.map (incl O L)).injective, hs⟩).symm

theorem sub_mem [Algebra.IsAlgebraic L Ω] [HenselianLocalRing (O.comap (algebraMap L Ω))] (h : Onto O L) (σ : Ω ≃+* Ω)
    (hσ : ∀ c ∈ L, σ c = c) (a : Ω) (ha : a ∈ O) : σ a - a ∈ O.nonunits := by
  have e : O.comap (σ : Ω →+* Ω) = O :=
    ((O.comap (algebraMap L Ω)).forall_mem_iff_isIntegral_and_eq_of_henselianLocalRing O fun _ => Iff.rfl).2 _ fun x => by
      change σ x ∈ O ↔ (x : Ω) ∈ O
      rw [hσ x x.2]
  have e' : ∀ x, σ x ∈ O ↔ x ∈ O := fun x => by
    change x ∈ O.comap (σ : Ω →+* Ω) ↔ x ∈ O
    rw [e]
  obtain ⟨c, hL, -, h1, h2⟩ := h a ha
  have h3 : a - c ∈ O.nonunits := ValuationSubring.coe_mem_nonunits_iff.2 h2
  have h4 : σ (a - c) ∈ O.nonunits := by
    rw [ValuationSubring.mem_nonunits_iff_or] at h3 ⊢
    rwa [← map_inv₀, e', map_eq_zero]
  have h5 := O.nonunits.sub_mem h4 h3
  rwa [map_sub, hσ c hL, sub_sub_sub_cancel_right] at h5

end InertiaFieldHenselian

open InertiaFieldHenselian in
theorem aInertia : AInertia := by
  intro p v O K hp hO hK
  have hm := VersalFamily.AlgebraicValuationRing.mem_maximalIdeal v O hO
  have : Fact p.Prime := ⟨hp.prime⟩
  have hc : ((p : O) : Qbar) = p := map_natCast O.subtype p
  have hpm : (p : Qbar) ∈ O.nonunits := by
    rw [← hc, ValuationSubring.coe_mem_nonunits_iff, hm, hc, hp.apply_eq]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.prime.one_lt)
  have hl : O.LiesOverPrime p := hpm
  have : NumberField K := ⟨⟩
  have := ValuationSubring.isDiscreteValuationRing_comap_of_liesOverPrime K O hp.prime hl
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (O.comap (algebraMap K Qbar))
  have dvr := (ValuationSubring.isDiscreteValuationRing_comap_fixedField_inertiaSubgroupIn_of_irreducible K O p hl ϖ.1 ϖ.2 hϖ).1
  have on : Onto O (IntermediateField.fixedField (O.inertiaSubgroupIn K)) :=
    ValuationSubring.exists_mem_fixedField_inertiaSubgroupIn_sub_mem_nonunits K O p hl
  have he := ValuationSubring.henselianLocalRing_inf_fixedField_of_le_inertiaSubgroupIn O (O.inertiaSubgroupIn K) le_rfl
  generalize IntermediateField.fixedField (O.inertiaSubgroupIn K) = M at dvr on he
  have he' := henselian_of_equiv (infEquiv O M)
  refine ⟨M.restrictScalars ℚ, fun x hx => M.algebraMap_mem ⟨x, hx⟩, fun σ hσ a ha => ?_, dvr, he', isAlgClosed_residue O M on⟩
  have h := sub_mem O M on (σ : Qbar ≃+* Qbar) ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ) a ((hO a).2 ha)
  rw [pow_one]
  exact (hm ⟨_, ValuationSubring.nonunits_subset h⟩).1 (ValuationSubring.coe_mem_nonunits_iff.1 h)

end AbelianMotives.ClassicalResults₂.CanonicalLifts₂
