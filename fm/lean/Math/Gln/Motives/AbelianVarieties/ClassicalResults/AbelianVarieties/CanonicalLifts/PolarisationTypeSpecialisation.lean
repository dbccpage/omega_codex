import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.AbelianSchemeFibres
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.TorsionSpecialisation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannRoch.JacobianTrivialKernelOfEulerCharacteristic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannRoch.JacobianEulerCharacteristicOfTensorPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.JacobianTrivialKernelOverLocalRing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianFibreSectionsSpecialization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Torsion.JacobianTorsionFiniteEtaleSubscheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.JacobianKernelClosedSubscheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianStabilizerFiniteOfEulerCharacteristic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundleCohomology.PicardH0PositiveOfTensorPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.VeryAmpleVanishing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.FiniteOfTrivial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PicZero.TensorUnit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.SectionsRankOfVanishing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.FieldBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.IsoInvariance
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.OrderedAffineCover.ExistsOfCompactSmall

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLifts₂
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory MonObj NeronModelInfra GoodReductionJacobian
open MainClauses.AbelianCuspForms (AbelianScheme law homAsPoint h0 specAlongRingHom)
open VersalFamily (AV Fibre OfType sp)

namespace SExtendAux

theorem generise {R B Ω k : Type} [CommRing R] [IsDomain R] [CommRing B] [Algebra R B] [Module.Finite R B] [Module.Flat R B] [Field Ω]
    [IsAlgClosed Ω] [Field k] (φ : R →+* Ω) (hφ : Function.Injective φ) (a : B →+* k) :
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (π : B →+* D) (b : D →+* Ω) (c : D →+* k), Function.Injective b ∧
      (b.comp π).comp (algebraMap R B) = φ ∧ c.comp π = a := by
  have := RingHom.ker_isPrime a
  obtain ⟨P, le, hP, hov⟩ := (RingHom.ker a).exists_ideal_le_liesOver_of_le (p := (⊥ : Ideal R)) (q := (RingHom.ker a).under R) bot_le
  have inj : Function.Injective (algebraMap R (B ⧸ P)) := (injective_iff_map_eq_zero _).2 fun r hr => by
    have : r ∈ P.under R := (Ideal.Quotient.eq_zero_iff_mem (I := P) (a := algebraMap R B r)).1 hr
    rwa [← P.over_def ⊥] at this
  let := φ.toAlgebra
  have : Module.IsTorsionFree R (B ⧸ P) := Module.isTorsionFree_iff_algebraMap_injective.2 inj
  have : Module.IsTorsionFree R Ω := Module.isTorsionFree_iff_algebraMap_injective.2 hφ
  let b : (B ⧸ P) →ₐ[R] Ω := IsAlgClosed.lift
  refine ⟨B ⧸ P, inferInstance, inferInstance, Ideal.Quotient.mk P, b, Ideal.Quotient.lift P a fun x hx => le hx, ?_,
    RingHom.ext fun r => b.commutes r, RingHom.ext fun _ => rfl⟩
  let := b.toRingHom.toAlgebra
  have := IsScalarTower.of_algHom b
  exact Algebra.IsAlgebraic.injective_tower_top (R := R) (B ⧸ P) hφ

theorem factor {D Ω : Type} [CommRing D] [IsDomain D] [CommRing Ω] (b : D →+* Ω) (hb : Function.Injective b) {K A : Scheme.{0}} (κ : K ⟶ A)
    [IsClosedImmersion κ] (y : Spec (.of D) ⟶ A) (z : Spec (.of Ω) ⟶ K) (h : z ≫ κ = sp b ≫ y) : ∃ w, w ≫ κ = y := by
  have : IsDominant (sp b) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical b).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 hb]; exact bot_le)⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant (sp b)
  refine ⟨IsClosedImmersion.lift κ y ?_, IsClosedImmersion.lift_fac _ _ _⟩
  have h1 := z.le_ker_comp κ
  rwa [h, ← Scheme.IdealSheafData.map_ker, (sp b).ker_eq_bot, Scheme.IdealSheafData.map_bot] at h1

variable {R : Type} [CommRing R] [IsNoetherianRing R] {𝒜 : AbelianScheme R} {𝓛 : 𝒜.X.left.Modules}

theorem torsion [IsDomain R] {Ω k : Type} [Field Ω] [IsAlgClosed Ω] [Field k] {g n : ℕ} (hg : SmoothOfRelativeDimension g 𝒜.X.hom)
    (hn : 0 < n) (hu : IsUnit (n : R)) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) {φ : R →+* Ω} (hφ : Function.Injective φ)
    (H : ∀ x : specAlongRingHom φ ⟶ 𝒜.X, x ^ n = 1 → Polarisation.MemKernel 𝒜.X.hom (law 𝒜.X) 𝓛 (sp φ) (homAsPoint x)) (ψ : R →+* k)
    (x : specAlongRingHom ψ ⟶ 𝒜.X) (hx : x ^ n = 1) : Polarisation.MemKernel 𝒜.X.hom (law 𝒜.X) 𝓛 (sp ψ) (homAsPoint x) := by
  have hA := MainClauses.AbelianCuspForms.bundle_of 𝒜.X
  obtain ⟨B, _, _, _, _, i, hi, _, h⟩ :=
    AbelianSchemePropertyBundle.exists_finite_etale_isClosedImmersion_nsmul_eq_one_iff_of_isUnit (law 𝒜.X) (hA.isCommutative _) hA g
      (fun s => SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq 𝒜.X.hom g s (hA.connectedFibres s).nonempty) n hn hu
  obtain ⟨K, κ, _, hK⟩ := hA.exists_isClosedImmersion_forall_iff_locIsoOnBase_sliceAt_mumfordBundle_of_isNoetherianRing (law 𝒜.X) 𝓛 h𝓛
  obtain ⟨z, hz⟩ : ∃ z : Spec (.of k) ⟶ Spec (.of B), z ≫ i = x.left :=
    (h _ _ (homAsPoint x)).1 (by rw [← MainClauses.AbelianCuspForms.toPt_pow, hx, MainClauses.AbelianCuspForms.toPt_one])
  obtain ⟨a, rfl⟩ := Spec.map_surjective z
  obtain ⟨D, _, _, π, b, c, hb, h1, h2⟩ := generise (B := B) φ hφ a.hom
  let y : specAlongRingHom φ ⟶ 𝒜.X := Over.homMk (sp b ≫ sp π ≫ i) (by
    change (sp b ≫ sp π ≫ i) ≫ 𝒜.X.hom = sp φ
    rw [Category.assoc, Category.assoc, hi, ← Spec.map_comp, ← Spec.map_comp, ← h1]
    rfl)
  have hy : y ^ n = 1 := MainClauses.AbelianCuspForms.toPt_injective (by
    rw [MainClauses.AbelianCuspForms.toPt_pow, MainClauses.AbelianCuspForms.toPt_one]
    exact (h _ _ (homAsPoint y)).2 ⟨sp b ≫ sp π, Category.assoc _ _ _⟩)
  obtain ⟨u, hu⟩ := (hK Ω (sp φ) (homAsPoint y)).2 (H y hy)
  obtain ⟨w, hw⟩ := factor b hb κ (sp π ≫ i) u hu
  refine (hK k (sp ψ) (homAsPoint x)).1 ⟨sp c ≫ w, ?_⟩
  change _ = x.left
  rw [Category.assoc, hw, ← hz, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h2]
  rfl

theorem euler [IsLocalRing R] (h𝓛 : Scheme.Modules.IsInvertible 𝓛) : ∃ χ : ℤ, ∀ (k : Type) [Field k] (ψ : R →+* k) (F : Fibre 𝒜 ψ)
    (𝒦 : F.B.X.left.OrderedAffineCover), (OModulePresheaf.ofModules F.B.X.hom (F.pull 𝓛)).eulerChar 𝒦 = χ := by
  have : CompactSpace 𝒜.X.left := QuasiCompact.compactSpace_of_compactSpace 𝒜.X.hom
  obtain ⟨𝒰⟩ := Scheme.nonempty_orderedAffineCover_of_compactSpace 𝒜.X.left
  obtain ⟨χ, h⟩ := OModulePresheaf.exists_forall_eulerChar_baseChange_eq_of_locallyTrivial_of_isLocalRing 𝒜.X.hom 𝓛 h𝓛.exists_trivialization 𝒰
  refine ⟨χ, fun k _ ψ F 𝒦 => ?_⟩
  let := ψ.toAlgebra
  have hp : IsPullback F.pr F.B.X.hom 𝒜.X.hom (Scheme.TwoAffineOpenCover.specMap R k) := F.isBase.isPullback
  have e : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 _ := Spec.map_id _
  have hq : IsPullback hp.isoPullback.hom F.B.X.hom (pullback.snd 𝒜.X.hom (Scheme.TwoAffineOpenCover.specMap R k))
      (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
    rw [e]
    exact IsPullback.of_horiz_isIso ⟨hp.isoPullback_hom_snd.trans (Category.comp_id _).symm⟩
  rw [← h k, ← OModulePresheaf.eulerChar_pullback_eq_eulerChar_of_isPullback_of_field k k _ _ _ hq _ (h𝓛.pullback _) _ 𝒦]
  exact OModulePresheaf.eulerChar_ofModules_eq_of_iso _ _ _
    ((Scheme.Modules.pullbackComp _ _).app 𝓛 ≪≫ (Scheme.Modules.pullbackCongr hp.isoPullback_hom_fst).app 𝓛).symm 𝒦

theorem cover {k : Type} [Field k] (B : AV k) : Nonempty B.X.left.OrderedAffineCover :=
  have : CompactSpace B.X.left := QuasiCompact.compactSpace_of_compactSpace B.X.hom
  Scheme.nonempty_orderedAffineCover_of_compactSpace _

end SExtendAux

open SExtendAux VersalFamily.FramedAbelianSchemeFibres in
theorem sExtend (root : LineBundleRoots) : SExtend := by
  intro R Ω _ _ _ _ _ 𝒜 𝓛 g φ F h6 hg h𝓛 hφ T k _ _ ψ F'
  obtain ⟨hB, -⟩ := MainClauses.AbelianCuspForms.to_bundle.1 Ω F.B
  obtain ⟨hB', hc', -, hd'⟩ := MainClauses.AbelianCuspForms.to_bundle.1 k F'.B
  have hg' : SmoothOfRelativeDimension g F'.B.X.hom := (smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback F'.isBase.isPullback hg
  have h𝓛' : Scheme.Modules.IsInvertible (F'.pull 𝓛) := h𝓛.pullback F'.pr
  obtain ⟨𝒦⟩ := cover F.B
  obtain ⟨𝒦'⟩ := cover F'.B
  obtain ⟨χ, hχ⟩ := euler h𝓛
  have h1 : (OModulePresheaf.ofModules F'.B.X.hom (F'.pull 𝓛)).eulerChar 𝒦' = 3 ^ g := by
    have : ((h0 F.B (F.pull 𝓛) : ℕ) : ℤ) = _ :=
      OModulePresheaf.finrank_sections_eq_eulerChar_of_iso_of_forall_subsingleton_HSucc F.B.X.hom _ _ (Iso.refl (F.pull 𝓛)) 𝒦
        (Polarisation.subsingleton_HSucc_of_closedImmersionBySections_of_isAlgClosed Ω _ (law F.B.X) hB _ T.ample.1 T.veryAmple 𝒦)
    rw [hχ, ← hχ Ω φ F 𝒦, ← this, T.h0]
    norm_cast
  have h3 : IsUnit ((3 : ℕ) : R) := isUnit_of_mul_isUnit_left (y := 2) (by convert h6 using 1; norm_num)
  obtain ⟨e, he⟩ := VersalFamily.LSpecialAux.points F
  obtain ⟨e', he'⟩ := VersalFamily.LSpecialAux.points F'
  obtain ⟨𝓜, h𝓜, ⟨i⟩⟩ := root k F'.B (F'.pull 𝓛) (by simpa [map_ofNat] using (h6.map ψ).ne_zero) h𝓛'
    (fun x hx => (memKernel_iff F' 𝓛 h𝓛 x (homAsPoint (e' x)) (he' x)).1 (torsion hg (by norm_num) h3 h𝓛 hφ (fun y hy => by
      obtain ⟨y, rfl⟩ := e.surjective y
      exact (memKernel_iff F 𝓛 h𝓛 y (homAsPoint (e y)) (he y)).2 ((T.kernel y).2 (by rwa [← map_pow, e.map_eq_one_iff] at hy)))
      ψ (e' x) (by rw [← map_pow, hx, map_one])))
    (FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isClosedImmersion_isFinite_forall_iff_isInStabilizer_of_eulerChar_ne_zero.kernelPts_finite_of_eulerChar_ne_zero
      k _ hB' _ h𝓛' 𝒦' (by rw [h1]; positivity))
  obtain ⟨c, hc⟩ := hB'.exists_forall_eulerChar_tensorPow_eq_mul_pow k _ (law F'.B.X) hc' g 𝒦' 𝓜 h𝓜
  have hc1 : c = 1 := by
    have := hc 3
    rw [← OModulePresheaf.eulerChar_ofModules_eq_of_iso _ _ _ i, h1] at this
    exact mul_right_cancel₀ (b := (3 : ℤ) ^ g) (by positivity) (this.symm.trans (_root_.one_mul _).symm)
  have hK : Polarisation.KernelTrivial F'.B.X.hom (law F'.B.X) 𝓜 := hB'.kernelTrivial_of_eulerChar_sq_eq_one k _ _ 𝒦' 𝓜 h𝓜 (by
    rw [← OModulePresheaf.eulerChar_ofModules_eq_of_iso _ _ _ 𝓜.tensorPowOneIso, hc, hc1]
    simp)
  refine ⟨𝓜, h𝓜, hK, ?_, ⟨i⟩⟩
  refine (Polarisation.geomFibreH0Finrank_pos_of_iso_tensorPow_tensor_of_inPicZero_of_kernelPts_finite k _ (law F'.B.X) hc' hB' g (hd' g hg')
    𝓜 h𝓜 (Polarisation.kernelPts_finite_of_kernelTrivial k _ _ 𝓜 h𝓜 hK) 3 (by norm_num) _ (Polarisation.inPicZero_tensorUnit k _ _)
    (F'.pull 𝓛) (i ≪≫ (ρ_ _).symm) (fun k' _ _ s => ?_) k (RingHom.id k)).trans_eq
    (Scheme.Modules.geomFibreH0Finrank_id_eq_finrank_sections k _ 𝓜 h𝓜)
  rw [Scheme.Modules.geomFibreH0Finrank_eq_of_isPullback ψ 𝒜.X.hom _ F'.pr F'.isBase.isPullback 𝓛 (F'.pull 𝓛) (Iso.refl _) k' s]
  exact (MainClauses.AbelianCuspForms.bundle_of 𝒜.X).geomFibreH0Finrank_pos_of_pos_of_injective_of_isDomain (law 𝒜.X) 𝓛 h𝓛 Ω φ hφ
    (by rw [← h0_eq F 𝓛 h𝓛, T.h0]; positivity) k' _

end AbelianMotives.ClassicalResults₂.CanonicalLifts₂
