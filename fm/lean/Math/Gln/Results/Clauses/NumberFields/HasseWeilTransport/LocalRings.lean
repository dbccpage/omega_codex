import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.WeilCohomology

set_option autoImplicit false

open NumberField IsDedekindDomain UnitarySimilitudeShimura

noncomputable section
namespace MainClauses.ArithmeticGeometry.Field.Geometry
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentationsGL (plE)

variable {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] (σ : k ≃+* F) (v : HeightOneSpectrum (𝓞 F))

def loc : Localization.AtPrime (plE σ v).asIdeal ≃+* Localization.AtPrime v.asIdeal :=
  Localization.localRingEquiv _ _ (RingOfIntegers.mapRingEquiv σ) (Ideal.ext fun _ => Iff.rfl)

theorem loc_algebraMap (a : 𝓞 k) : loc σ v (algebraMap _ _ a) = algebraMap _ _ (RingOfIntegers.mapRingEquiv σ a) :=
  Localization.localRingHom_to_map _ _ (RingOfIntegers.mapRingEquiv σ : 𝓞 k →+* 𝓞 F) (Ideal.ext fun _ => Iff.rfl) a

theorem toK_plE_algebraMap (a : 𝓞 k) : σ (LocalizedIntegers.toK (plE σ v) (algebraMap _ _ a)) = algebraMap _ _ (RingOfIntegers.mapRingEquiv σ a) :=
  have h : LocalizedIntegers.toK (plE σ v) (algebraMap _ _ a) = algebraMap (𝓞 k) k a := IsLocalization.lift_eq _ a
  (congrArg σ h :)

theorem toK_plE_eq_loc (φ : Localization.AtPrime v.asIdeal →ₐ[𝓞 F] F) (a) : σ (LocalizedIntegers.toK (plE σ v) a) = φ.toRingHom (loc σ v a) :=
  RingHom.congr_fun (IsLocalization.ringHom_ext (plE σ v).asIdeal.primeCompl (j := σ.toRingHom.comp (LocalizedIntegers.toK (plE σ v)))
    (k := φ.toRingHom.comp (loc σ v).toRingHom) (RingHom.ext fun x =>
      (toK_plE_algebraMap σ v x).trans ((φ.commutes _).symm.trans (congrArg φ (loc_algebraMap σ v x).symm)))) a

def localRingToField : Localization.AtPrime v.asIdeal →ₐ[𝓞 F] F where
  toRingHom := σ.toRingHom.comp ((LocalizedIntegers.toK (plE σ v)).comp (loc σ v).symm.toRingHom)
  commutes' x := by
    obtain ⟨y, rfl⟩ := (RingOfIntegers.mapRingEquiv σ).surjective x
    exact (congrArg (fun z => σ (LocalizedIntegers.toK (plE σ v) z)) ((loc σ v).symm_apply_eq.2 (loc_algebraMap σ v y).symm)).trans (toK_plE_algebraMap σ v y)

end MainClauses.ArithmeticGeometry.Field.Geometry
