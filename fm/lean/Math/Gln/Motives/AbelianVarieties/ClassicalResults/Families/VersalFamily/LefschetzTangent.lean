import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ProjectiveEmbedding.SectionsSeparatePoints
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianUnramifiedOfUnit

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra
  GoodReductionJacobian AlgebraicGeometry.Polarisation

namespace AbelianMotives.ClassicalResults₂.VersalFamily

theorem ker_fstHom_sq (k : Type) [Field k] :
    RingHom.ker (TrivSqZeroExt.fstHom k k k).toRingHom ^ 2 = ⊥ := by
  rw [pow_two, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  have hx' : x.fst = 0 := hx
  have hy' : y.fst = 0 := hy
  rw [Ideal.mem_bot]
  ext
  · simp [hx']
  · simp [hx', hy']

theorem eq_of_dualNumber_of_sq_eq_one (k : Type) [Field k] (h2 : (2 : k) ≠ 0)
    {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)
    (t : Spec (CommRingCat.of (DualNumber k)) ⟶ Spec (CommRingCat.of k))
    (x y : SchemeHomOver t f)
    (hxy : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ x.1 =
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ y.1)
    (hsq : (letI := L.pointGroup t; (x * y⁻¹) ^ 2) = L.one t) : x = y := by
  letI := L.pointGroup t
  have hc : GoodReductionJacobian.schemeHomOverComp
        (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)) rfl x =
      GoodReductionJacobian.schemeHomOverComp
        (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)) rfl y :=
    Subtype.ext hxy
  have hred : GoodReductionJacobian.schemeHomOverComp
      (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)) rfl
        (L.mul t x (L.inv t y)) = L.one _ := by
    rw [L.mul_natural, hc, ← L.mul_natural, L.mul_inv_cancel, L.one_natural]
  have h1 : x * y⁻¹ = 1 :=
    FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing.GoodReductionJacobian.RelativeGroupLaw.eq_one_of_sqZero_of_nsmul_eq_one_of_isUnit_of_isLocalRing
      L 2 (by simpa using h2) (CommRingCat.of (DualNumber k)) (CommRingCat.of k)
      (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)
      (fun a => ⟨TrivSqZeroExt.inl a, rfl⟩) (ker_fstHom_sq k) t _ hred
      ((FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing.GoodReductionJacobian.RelativeGroupLaw.pow_eq_nsmul₂
        L t 2 _).symm.trans hsq)
  exact mul_inv_eq_one.mp h1

theorem lefschetz_tangent
    (k : Type) [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛₀ : A.Modules) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀) (hK : KernelTrivial f L 𝓛₀)
    (hpos : letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Module k Γ(𝓛₀, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
      0 < Module.finrank k Γ(𝓛₀, ⊤))
    (n : ℕ) (hn : 3 ≤ n) (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓛₀.tensorPow n)
    (P : Spec (CommRingCat.of (DualNumber k)) ⟶ A)
    (hP : P ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))))
    (hP0 : P ≠ Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) ≫
      (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ P)) :
    ∃ s : 𝟙_ A.Modules ⟶ 𝓝,
      Scheme.Modules.pullbackSection
          (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ P) s = 0 ∧
        Scheme.Modules.pullbackSection P s ≠ 0 := by
  by_contra H
  push Not at H
  have hoι : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) = 𝟙 _ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap,
      Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  let P' : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) f := ⟨P, hP⟩
  let aε : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) f :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) ≫
        (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ P), by
      rw [Category.assoc, Category.assoc, hP, hoι, Category.comp_id]⟩
  have s2 := isInStabilizer_tensorPow_mul_inv_of_forall_pullbackSection_eq_zero_imp_dualNumber
    k f L hc hA 𝓛₀ h𝓛₀ hpos 2 n le_rfl hn 𝓝 e P' aε rfl H
  have k2 :=
    RelativeGroupLaw.isInStabilizer_pow_of_isInStabilizer_tensorPow_of_abelianSchemePropertyBundle
      k f L hc hA 𝓛₀ h𝓛₀ 2 _ _ s2
  have e2 := hK (DualNumber k) _ _
    ((isInStabilizer_iff_locIsoOnBase_pullback_sliceAt_mumfordBundle_unit
      k f L 𝓛₀ h𝓛₀ (DualNumber k) _ _).mp k2)
  have hPa : P' = aε := by
    refine eq_of_dualNumber_of_sq_eq_one k h2 L _ P' aε ?_ e2
    change _ ≫ P = _ ≫ _ ≫ _ ≫ P
    rw [← Category.assoc _ _ (_ ≫ P), hoι, Category.id_comp]
  exact hP0 (congrArg Subtype.val hPa)

end AbelianMotives.ClassicalResults₂.VersalFamily
