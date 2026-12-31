import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GeneralLinearStatements
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.LocalDatum
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ResidueFields.RootResidues
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CohomologyVanishing.ExactSequenceAnnihilators
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.SmoothPoints
section

namespace IntegralDuality

theorem integersIsDVR_holds : Classicality.ScalarPointStatements.IntegersIsDVR := by
  intro l _ E fd
  exact PhiModuleTheory.CoefficientIntegersDVR.isDiscreteValuationRing_coeffIntegers₂ E fd

end IntegralDuality

end
section

open ChangeOfWeight Filter NumberField IsLocalRing
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace HeckeNilpotenceProperty
def HeckeNilpotentOnFiniteModules : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (L : Fld) [NumberField L] [IsCMField L] (J₀ : LvJ L Rank.r), ∃ f > 0,
  ∀ (E : Cf l) (q : ℕ) (U : Ultrafilter ℕ) [IsDiscreteValuationRing (OE E)] (Λ : Classicality.AuxiliaryLocalData L l q U)
    (𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)) (X : Classicality.GLmLevelInput l E L Λ 𝒬) (S : Finset (Pl L)) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool),
    0 < Rank.r → X.Ok J₀ → Classicality.GeneralLinearGlobalData 𝒬 J₀ ix → IsHyperspecialOutsideLevel l J₀ S → (∀ n i, Λ.w n i ∉ S ∧ cP (Λ.w n i) ∉ S ∧ ∀ j, cP (Λ.w n i) ≠ Λ.w n j) →
    (∀ n, Λ.κ n = 0 ∨ (l : OE E) ^ n ∈ X.I ^ Λ.κ n) → ∀ x, Classicality.RootHeckeOperators X ix x →
    ∀ a : FiniteCoefficientModule (OE E) X.PG.Δ, (∀ v : a.X, X.ϖ • v = 0) → ∃ e : ℕ, ∀ᶠ n in (U : Filter ℕ),
      ∀ j (v : Classicality.ComplexCohomology (Classicality.cyC (Y := Classicality.GLLines L Rank.r) InvariantDownwardFamily.all InvariantDownwardFamily.emp (Classicality.indRep X.PG (X.Pk.𝒟.F n) a)) j),
        ((x ^ l ^ f - x) n) ^ e • v = 0
end HeckeNilpotenceProperty
end IntegralDuality
end
end
section

open LocalLiftingRing (Cf OE)
open AutomorphyLiftingStatement (Ql)

namespace IntegralDuality

theorem nUnit : Classicality.CoefficientFieldExtension.NonunitsStayNonunits := by
  intro l _ E E' hle y y' hyy' hy hu
  apply hy
  obtain ⟨u, hu⟩ := hu
  have hz1 : (y : Ql l) * (((u⁻¹ : (OE E')ˣ) : OE E') : Ql l) = 1 := by
    rw [hyy', ← hu]
    exact congrArg Subtype.val u.mul_inv
  have hyE : (y : Ql l) ∈ E := (Subring.mem_inf.1 y.2).1
  have hzE : (((u⁻¹ : (OE E')ˣ) : OE E') : Ql l) ∈ E := by
    rw [eq_inv_of_mul_eq_one_right hz1]
    exact E.inv_mem hyE
  have hzO := (Subring.mem_inf.1 ((u⁻¹ : (OE E')ˣ) : OE E').2).2
  exact isUnit_iff_exists_inv.2 ⟨⟨_, Subring.mem_inf.2 ⟨hzE, hzO⟩⟩, Subtype.ext hz1⟩

end IntegralDuality

end
section

open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open Classicality.ScalarExtensionStatements (coeffIntegersInclusion)

noncomputable section
namespace IntegralDuality
namespace IntegersFiniteOverPadicInt
variable {l : ℕ} [Fact l.Prime]

def padicIntToIntegers₅ (E' : Cf l) : ℤ_[l] →+* OE E' :=
  ((algebraMap ℚ_[l] (Ql l)).comp PadicInt.Coe.ringHom).codRestrict (OE E') fun z => by
    refine LocalLiftingRing.mem_coefficientRing_iff.2 ⟨E'.algebraMap_mem _, ?_⟩
    simp only [RingHom.comp_apply, norm_algebraMap']
    exact z.2

theorem padicIntToIntegers_val (E' : Cf l) (z : ℤ_[l]) : ((padicIntToIntegers₅ E' z : OE E') : Ql l) = algebraMap ℚ_[l] (Ql l) (z : ℚ_[l]) := rfl

theorem exists_norm_linearFunctional_bound (E' : Cf l) (fd : FiniteDimensional ℚ_[l] E') (φ : E'.toSubalgebra.toSubmodule →ₗ[ℚ_[l]] ℚ_[l]) :
    ∃ N : ℕ, ∀ x : E'.toSubalgebra.toSubmodule, ‖(x : Ql l)‖ ≤ 1 → ‖(l : ℚ_[l]) ^ N * φ x‖ ≤ 1 := by
  have : FiniteDimensional ℚ_[l] E'.toSubalgebra.toSubmodule := fd
  let ψ := LinearMap.toContinuousLinearMap φ
  have hl : ‖(l : ℚ_[l])‖ < 1 := Padic.norm_p_lt_one
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (‖ψ‖ + 1) by positivity) hl
  refine ⟨N, fun x hx => ?_⟩
  have h1 : ‖φ x‖ ≤ ‖ψ‖ * 1 := (ψ.le_opNorm x).trans (mul_le_mul_of_nonneg_left (by exact hx) (norm_nonneg _))
  rw [norm_mul, norm_pow]
  calc ‖(l : ℚ_[l])‖ ^ N * ‖φ x‖ ≤ 1 / (‖ψ‖ + 1) * (‖ψ‖ + 1) := by
        refine mul_le_mul hN.le (by linarith) (norm_nonneg _) (by positivity)
    _ = 1 := by field_simp

def scaledCoordinateMap (E' : Cf l) (fd : FiniteDimensional ℚ_[l] E') :
    @LinearMap ℤ_[l] ℤ_[l] _ _ (RingHom.id _) (OE E') (Fin (Module.finrank ℚ_[l] E'.toSubalgebra.toSubmodule) → ℤ_[l])
      _ _ (padicIntToIntegers₅ E').toAlgebra.toModule _ :=
  let := (padicIntToIntegers₅ E').toAlgebra
  have : FiniteDimensional ℚ_[l] E'.toSubalgebra.toSubmodule := fd
  let b := Module.finBasis ℚ_[l] E'.toSubalgebra.toSubmodule
  let N := fun i => (exists_norm_linearFunctional_bound E' fd (b.coord i)).choose
  let v : OE E' → E'.toSubalgebra.toSubmodule := fun x => ⟨x, (LocalLiftingRing.mem_coefficientRing_iff.1 x.2).1⟩
  { toFun := fun x i => ⟨(l : ℚ_[l]) ^ N i * b.coord i (v x), (exists_norm_linearFunctional_bound E' fd (b.coord i)).choose_spec _ (LocalLiftingRing.mem_coefficientRing_iff.1 x.2).2⟩
    map_add' := fun x y => funext fun i => Subtype.ext (by
      show _ = (l : ℚ_[l]) ^ N i * b.coord i (v x) + (l : ℚ_[l]) ^ N i * b.coord i (v y)
      rw [← mul_add, ← map_add]; rfl)
    map_smul' := fun z x => funext fun i => Subtype.ext (by
      show _ = (z : ℚ_[l]) * ((l : ℚ_[l]) ^ N i * b.coord i (v x))
      have : v (z • x) = (z : ℚ_[l]) • v x := Subtype.ext (by
        show ((padicIntToIntegers₅ E' z * x : OE E') : Ql l) = (z : ℚ_[l]) • (x : Ql l)
        rw [Algebra.smul_def]; rfl)
      show (l : ℚ_[l]) ^ N i * b.coord i (v (z • x)) = _
      rw [this, map_smul, smul_eq_mul]; ring) }

theorem scaledCoordinateMap_injective (E' : Cf l) (fd : FiniteDimensional ℚ_[l] E') : Function.Injective (scaledCoordinateMap E' fd) := by
  let := (padicIntToIntegers₅ E').toAlgebra
  have : FiniteDimensional ℚ_[l] E'.toSubalgebra.toSubmodule := fd
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h0 : ∀ i, (Module.finBasis ℚ_[l] E'.toSubalgebra.toSubmodule).coord i ⟨x, (LocalLiftingRing.mem_coefficientRing_iff.1 x.2).1⟩ = 0 := fun i => by
    have := congrArg (fun f => ((f i : ℤ_[l]) : ℚ_[l])) hx
    simp only [Pi.zero_apply, PadicInt.coe_zero] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero))
  have := (Module.finBasis ℚ_[l] E'.toSubalgebra.toSubmodule).ext_elem (x := ⟨x, (LocalLiftingRing.mem_coefficientRing_iff.1 x.2).1⟩) (y := 0)
    fun i => by simpa using h0 i
  exact Subtype.ext (by simpa using congrArg Subtype.val this)

theorem module_finite_padicInt (E' : Cf l) (fd : FiniteDimensional ℚ_[l] E') : @Module.Finite ℤ_[l] (OE E') _ _ (padicIntToIntegers₅ E').toAlgebra.toModule :=
  let := (padicIntToIntegers₅ E').toAlgebra
  Module.Finite.of_injective (scaledCoordinateMap E' fd) (scaledCoordinateMap_injective E' fd)

end IntegersFiniteOverPadicInt


theorem scalB : Classicality.ScalarExtensionStatements.CoeffIntegersFreeSummand := by
  intro l _ E E' h fd'
  have fdE : FiniteDimensional ℚ_[l] E :=
    FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap (IntermediateField.inclusion h).injective
  have := PhiModuleTheory.CoefficientIntegersDVR.isDiscreteValuationRing_coeffIntegers₂ E fdE
  let : Algebra (OE E) (OE E') := (coeffIntegersInclusion h).toAlgebra
  let : Algebra ℤ_[l] (OE E') := (IntegersFiniteOverPadicInt.padicIntToIntegers₅ E').toAlgebra
  let : Algebra ℤ_[l] (OE E) := (IntegersFiniteOverPadicInt.padicIntToIntegers₅ E).toAlgebra
  have : IsScalarTower ℤ_[l] (OE E) (OE E') := IsScalarTower.of_algebraMap_eq fun z => Subtype.ext rfl
  have : Module.Finite ℤ_[l] (OE E') := IntegersFiniteOverPadicInt.module_finite_padicInt E' fd'
  have : Module.Finite (OE E) (OE E') := Module.Finite.of_restrictScalars_finite ℤ_[l] (OE E) (OE E')
  have : Module.IsTorsionFree (OE E) (OE E') := Module.isTorsionFree_iff_algebraMap_injective.2 fun a b hab =>
    Subtype.ext (congrArg Subtype.val hab :)
  obtain ⟨d, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := OE E) (M := OE E')
  have hlin : ∀ k o x, b.coord k (coeffIntegersInclusion h o * x) = o * b.coord k x := fun k o x => by
    show b.coord k (o • x) = _
    rw [map_smul, smul_eq_mul]
  have hsum : ∀ x, x = ∑ k, coeffIntegersInclusion h (b.coord k x) * b k := fun x =>
    (b.sum_repr x).symm.trans (Finset.sum_congr rfl fun k _ => rfl)
  have hu : ∃ k, IsUnit (b.coord k 1) := by
    by_contra hn
    simp only [not_exists] at hn
    obtain ⟨-, ⟨ϖ, h1, h2⟩, -⟩ := LocalLiftingRing.oEx l E fdE
    have hc : ∀ k, ∃ c, b.coord k 1 = ϖ * c := fun k =>
      h2 _ (not_not.1 fun h => hn k (LocalLiftingRing.unit_iff.2 h))
    choose c hc using hc
    have h3 : coeffIntegersInclusion h ϖ * ∑ k, coeffIntegersInclusion h (c k) * b k = 1 := by
      rw [Finset.mul_sum]
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (hsum 1).symm
      rw [hc k, map_mul, mul_assoc]
    exact IntegralDuality.nUnit l E E' h ϖ (coeffIntegersInclusion h ϖ) rfl (fun hu => LocalLiftingRing.unit_iff.1 hu h1) (IsUnit.of_mul_eq_one _ h3)
  obtain ⟨k, u, hu⟩ := hu
  refine ⟨d, b, fun k => (b.coord k).toAddMonoidHom, (AddMonoidHom.mulLeft (↑u⁻¹ : OE E)).comp (b.coord k).toAddMonoidHom,
    hlin, hsum, fun o x => ?_, ?_⟩
  · show (↑u⁻¹ : OE E) * b.coord k (coeffIntegersInclusion h o * x) = o * ((↑u⁻¹ : OE E) * b.coord k x)
    rw [hlin, mul_left_comm]
  · show (↑u⁻¹ : OE E) * b.coord k 1 = 1
    rw [← hu]
    exact u.inv_mul

end IntegralDuality
end

end
section

open ChangeOfWeight Filter NumberField IsLocalRing
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace FiniteModuleAnnihilation
theorem fin_kill {O M : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [AddCommGroup M] [Module O M]
    [Finite M] (ϖ : O) (hϖ : Irreducible ϖ) : ∃ k, ∀ v : M, ϖ ^ k • v = 0 := by
  have hinf : Infinite O := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    obtain ⟨c, hc⟩ := (Finite.isField_of_domain O).mul_inv_cancel hϖ.ne_zero
    exact hϖ.not_isUnit ⟨⟨ϖ, c, hc, by rw [mul_comm]; exact hc⟩, rfl⟩
  have one : ∀ v : M, ∃ k, ϖ ^ k • v = 0 := fun v => by
    obtain ⟨o₁, o₂, he, hne⟩ := Function.not_injective_iff.1 (not_injective_infinite_finite fun o : O => o • v)
    have h0 : (o₁ - o₂) • v = 0 := by rw [sub_smul]; exact sub_eq_zero.2 he
    obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (sub_ne_zero.2 hne) hϖ
    refine ⟨k, ?_⟩
    rw [hu] at h0
    have := congrArg (fun w => ((u⁻¹ : Oˣ) : O) • w) h0
    simp only [smul_smul, smul_zero] at this
    rwa [← mul_assoc, Units.inv_mul, one_mul] at this
  choose k hk using one
  have := Fintype.ofFinite M
  refine ⟨∑ v, k v, fun v => ?_⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v) : k v ≤ ∑ w, k w)
  rw [hd, pow_add, mul_comm, mul_smul, hk, smul_zero]
end FiniteModuleAnnihilation
open FiniteModuleAnnihilation Classicality.CohomologyKillingQuotient in
theorem hkNil_of (h : HeckeNilpotenceProperty.HeckeNilpotentOnFiniteModules) : Classicality.T.HeckeResiduallyFiniteField := by
  intro _ l _ L _ _ J₀
  obtain ⟨f, hf, H⟩ := h l L J₀
  refine ⟨f, hf, ?_⟩
  intro E q U _ Λ 𝒬 X S ix hr hok hgl hgood hw hκ C η₀ 𝔟 M₀ hpts hmono x hx i
  have hI : X.Pk.𝒟.I = Ideal.span {X.ϖ} := X.Pk.hD.I.trans (X.Pk.hE.I.trans X.Pk.hC.I)
  have := (M₀.q i).fin
  obtain ⟨k, hk⟩ := fin_kill (M := (M₀.q i).X) X.ϖ hok.coefficientConditions.irr
  obtain ⟨e, he⟩ := ShortExactAnnihilation₂.devissage_uniformizer_pow X.Pk.𝒟 X.PG (Y := Classicality.GLLines L Rank.r) InvariantDownwardFamily.all InvariantDownwardFamily.emp X.ϖ hI (x ^ l ^ f - x)
    (fun a ha => by
      obtain ⟨e, he⟩ := H E q U Λ 𝒬 X S ix hr hok hgl hgood hw hκ x hx a ha
      exact ⟨e, he.mono fun n hn j => (kilZ_iff_forall_smul_eq_zero _ j _).2 (hn j)⟩) k (M₀.q i) hk
  refine ⟨e + e, he.mono fun n hn j v => ?_⟩
  rw [pow_add]
  exact (kilZ_iff_forall_smul_eq_zero _ j _).1 (cone_sendsCocyclesToCoboundaries_mul _ _ j _ _ (hn j) fun k' _ => hn k') v
end IntegralDuality
end
end
section

open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)

noncomputable section
namespace IntegralDuality
namespace CoefficientRingEquiv
section ext
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} (h : E ≤ E') (s : OE E' →+* Ql l)
  (hs : ∀ o, s (Classicality.ScalarExtensionStatements.coeffIntegersInclusion h o) = o)

theorem sInj : Function.Injective s := by
  refine (injective_iff_map_eq_zero s).2 fun x hx => ?_
  by_contra hx0
  have h0 : (x : Ql l) ≠ 0 := fun e => hx0 (Subtype.ext e)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 h0) (LocalLiftingRing.norm_l (l := l))
  obtain ⟨c, hc⟩ := LocalLiftingRing.dvd_of_norm (b := (l : OE E') ^ n) h0 (by simpa using hn.le)
  have h1 : s ((l : OE E') ^ n) = (l : Ql l) ^ n := by
    simp
  have h2 : (l : Ql l) ^ n ≠ 0 := pow_ne_zero _ LocalLiftingRing.l_ne
  rw [← h1, hc, map_mul, hx, zero_mul] at h2
  exact h2 rfl

def fractionFieldLift : E' →+* Ql l :=
  letI := (LocalLiftingRing.A.oe E').toAlgebra
  haveI := LocalLiftingRing.A.frac E'
  IsFractionRing.lift (sInj s)

theorem tau_o (o : OE E') : fractionFieldLift s (LocalLiftingRing.A.oe E' o) = s o := by
  let := (LocalLiftingRing.A.oe E').toAlgebra
  have := LocalLiftingRing.A.frac E'
  exact IsFractionRing.lift_algebraMap (sInj s) o

include h hs in
theorem tau_fix (z : E') (hz : (z : Ql l) ∈ E) : fractionFieldLift s z = z := by
  have key : ∀ z : E', (z : Ql l) ∈ E → ‖(z : Ql l)‖ ≤ 1 → fractionFieldLift s z = z := fun z hz h1 => by
    change fractionFieldLift s (LocalLiftingRing.A.oe E' (Classicality.ScalarExtensionStatements.coeffIntegersInclusion h ⟨z, LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hz, h1⟩⟩)) = _
    rw [tau_o, hs]
  by_cases h1 : ‖(z : Ql l)‖ ≤ 1
  · exact key z hz h1
  · have h3 := key z⁻¹ (by simpa using inv_mem hz)
      (by rw [IntermediateField.coe_inv, norm_inv]; exact inv_le_one_of_one_le₀ (not_le.1 h1).le)
    rwa [map_inv₀, IntermediateField.coe_inv, inv_inj] at h3

def fractionFieldLiftAlgHom : E' →ₐ[ℚ_[l]] Ql l :=
  { fractionFieldLift s with
    commutes' := fun c => tau_fix h s hs _ (by simpa using E.algebraMap_mem c) }

theorem fractionFieldLiftAlgHom_integer (o : OE E') : fractionFieldLiftAlgHom h s hs (LocalLiftingRing.A.oe E' o) = s o := tau_o s o

theorem norm_fractionFieldLiftAlgHom (z : E') : ‖fractionFieldLiftAlgHom h s hs z‖ = ‖(z : Ql l)‖ := by
  change spectralNorm ℚ_[l] (Ql l) _ = spectralNorm ℚ_[l] (Ql l) _
  unfold spectralNorm
  congr 1
  exact (minpoly.algHom_eq _ (fractionFieldLiftAlgHom h s hs).toRingHom.injective z).trans
    (minpoly.algHom_eq E'.val E'.val.toRingHom.injective z).symm

theorem fractionFieldLiftAlgHom_inclusion (o : OE E) : fractionFieldLiftAlgHom h s hs (LocalLiftingRing.A.oe E' (Classicality.ScalarExtensionStatements.coeffIntegersInclusion h o)) = o := by
  rw [fractionFieldLiftAlgHom_integer, hs]

end ext
section res
variable {l : ℕ} [Fact l.Prime] {E' : Cf l}

def restrictIsometryToIntegers (α : E' ≃ₐ[ℚ_[l]] E') (hα : ∀ z, ‖((α z : E') : Ql l)‖ = ‖(z : Ql l)‖) : OE E' →+* OE E' :=
  ((E'.val.toRingHom.comp α.toRingEquiv.toRingHom).comp (LocalLiftingRing.A.oe E')).codRestrict (OE E') fun o =>
    LocalLiftingRing.mem_coefficientRing_iff.2 ⟨(α (LocalLiftingRing.A.oe E' o)).2, by
      change ‖((α (LocalLiftingRing.A.oe E' o) : E') : Ql l)‖ ≤ 1
      rw [hα]; exact LocalLiftingRing.nle o⟩

theorem oe_resO_apply (α : E' ≃ₐ[ℚ_[l]] E') (hα : ∀ z, ‖((α z : E') : Ql l)‖ = ‖(z : Ql l)‖) (o : OE E') :
    LocalLiftingRing.A.oe E' (restrictIsometryToIntegers α hα o) = α (LocalLiftingRing.A.oe E' o) := Subtype.ext rfl

theorem norm_symm (α : E' ≃ₐ[ℚ_[l]] E') (hα : ∀ z, ‖((α z : E') : Ql l)‖ = ‖(z : Ql l)‖) (z : E') :
    ‖((α.symm z : E') : Ql l)‖ = ‖(z : Ql l)‖ := by
  rw [← hα, α.apply_symm_apply]

theorem restrictIsometryToIntegers_comp_eq_id (α : E' ≃ₐ[ℚ_[l]] E') (hα : ∀ z, ‖((α z : E') : Ql l)‖ = ‖(z : Ql l)‖)
    (β : E' ≃ₐ[ℚ_[l]] E') (hβ : ∀ z, ‖((β z : E') : Ql l)‖ = ‖(z : Ql l)‖) (hαβ : ∀ z, α (β z) = z) :
    (restrictIsometryToIntegers α hα).comp (restrictIsometryToIntegers β hβ) = RingHom.id _ :=
  RingHom.ext fun o => Subtype.ext (congrArg (fun z : E' => (z : Ql l))
    (show LocalLiftingRing.A.oe E' (restrictIsometryToIntegers α hα (restrictIsometryToIntegers β hβ o)) = LocalLiftingRing.A.oe E' o by rw [oe_resO_apply, oe_resO_apply, hαβ]) :)

def equivO (α : E' ≃ₐ[ℚ_[l]] E') (hα : ∀ z, ‖((α z : E') : Ql l)‖ = ‖(z : Ql l)‖) : OE E' ≃+* OE E' :=
  RingEquiv.ofRingHom (restrictIsometryToIntegers α hα) (restrictIsometryToIntegers α.symm (norm_symm α hα))
    (restrictIsometryToIntegers_comp_eq_id _ _ _ _ α.apply_symm_apply) (restrictIsometryToIntegers_comp_eq_id _ _ _ _ α.symm_apply_apply)

theorem oe_equivO_apply (α : E' ≃ₐ[ℚ_[l]] E') (hα : ∀ z, ‖((α z : E') : Ql l)‖ = ‖(z : Ql l)‖) (o : OE E') :
    LocalLiftingRing.A.oe E' (equivO α hα o) = α (LocalLiftingRing.A.oe E' o) := oe_resO_apply α hα o

end res
end CoefficientRingEquiv

theorem scalG : Classicality.ScalarExtensionStatements.CoeffIntegersEmbeddings := by
  intro l _ E E' h fd hn s hs
  let τ := CoefficientRingEquiv.fractionFieldLiftAlgHom h s hs
  let α := τ.restrictNormal' E'
  have hc : ∀ z, ((α z : E') : Ql l) = τ z := fun z => AlgHom.restrictNormal_commutes τ E' z
  have hα : ∀ z, ‖((α z : E') : Ql l)‖ = ‖(z : Ql l)‖ := fun z => by
    rw [hc]; exact CoefficientRingEquiv.norm_fractionFieldLiftAlgHom h s hs z
  refine ⟨CoefficientRingEquiv.equivO α.symm (CoefficientRingEquiv.norm_symm α hα), fun x => ?_, fun o => ?_⟩
  · rw [← CoefficientRingEquiv.fractionFieldLiftAlgHom_integer h s hs, CoefficientRingEquiv.oe_equivO_apply, ← hc, AlgEquiv.apply_symm_apply]
    rfl
  · have hf : α (LocalLiftingRing.A.oe E' (Classicality.ScalarExtensionStatements.coeffIntegersInclusion h o)) = LocalLiftingRing.A.oe E' (Classicality.ScalarExtensionStatements.coeffIntegersInclusion h o) :=
      Subtype.ext ((hc _).trans (CoefficientRingEquiv.fractionFieldLiftAlgHom_inclusion h s hs o))
    have := CoefficientRingEquiv.oe_equivO_apply α.symm (CoefficientRingEquiv.norm_symm α hα) (Classicality.ScalarExtensionStatements.coeffIntegersInclusion h o)
    conv_rhs at this => rw [← hf, AlgEquiv.symm_apply_apply]
    exact Subtype.ext (congrArg (fun z : E' => (z : Ql l)) this :)

end IntegralDuality

end
end
