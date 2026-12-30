import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafSections.FiniteOfProper
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.MemIffTranslateIso
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.TensorPowerVanishing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.SectionsRankOfVanishing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianStabilizerFiniteOfEulerCharacteristic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannRoch.JacobianEulerCharacteristicSquareStabilizerRank
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianKrullRelativeDimensionOfFibreDimension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TorsionSubschemes.JacobianTorsionPointCardinality
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.OrderedAffineCover.ExistsOfCompactSmall

noncomputable section
namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
  NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation AlgebraicGeometry.RiemannForm

namespace RiemannRoch

theorem card_le_finrank_spec {k : Type} [Field k] {R : CommRingCat.{0}} (φ : CommRingCat.of k ⟶ R) [IsFinite (Spec.map φ)]
    {ι : Type} (x : ι → (Spec (.of k) ⟶ Spec R)) (hx : ∀ i, x i ≫ Spec.map φ = 𝟙 _) (hi : Function.Injective x)
    (z : Spec (.of k)) : Nat.card ι ≤ (Spec.map φ).finrank z := by
  letI : Algebra k R := φ.hom.toAlgebra
  have hfin : Module.Finite k R := (IsFinite.SpecMap_iff φ).1 inferInstance
  have h1 : (Spec.map φ).finrank z = Module.finrank k R := by
    have h := Scheme.Hom.finrank_SpecMap_algebraMap k R z
    rw [Module.rankAtStalk_eq_finrank_of_free] at h
    exact h
  have h2 : ∀ i, φ ≫ Spec.preimage (x i) = 𝟙 _ := fun i =>
    Spec.map_injective (by rw [Spec.map_comp, Spec.map_preimage, hx, Spec.map_id])
  let y : ι → (R →ₐ[k] k) := fun i =>
    { (Spec.preimage (x i)).hom with commutes' := fun c => congrArg (fun ψ => ψ.hom c) (h2 i) }
  have hy : Function.Injective y := fun i j h => hi (by
    have h3 : Spec.preimage (x i) = Spec.preimage (x j) := by
      ext r
      exact congrArg (fun ψ : R →ₐ[k] k => ψ r) h
    rw [← Spec.map_preimage (x i), h3, Spec.map_preimage])
  rw [h1]
  exact (Nat.card_le_card_of_injective y hy).trans (card_algHom_le_finrank k R k)

theorem card_le_finrank {k : Type} [Field k] {G : Scheme.{0}} (p : G ⟶ Spec (.of k)) [IsFinite p]
    {ι : Type} (x : ι → (Spec (.of k) ⟶ G)) (hx : ∀ i, x i ≫ p = 𝟙 _) (hi : Function.Injective x)
    (z : Spec (.of k)) : Nat.card ι ≤ p.finrank z := by
  have : IsAffine G := isAffine_of_isAffineHom p
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (G.isoSpec.inv ≫ p)
  have : IsFinite (Spec.map φ) := by rw [hφ]; infer_instance
  have h := card_le_finrank_spec φ (fun i => x i ≫ G.isoSpec.hom)
    (fun i => by rw [hφ, Category.assoc, Iso.hom_inv_id_assoc, hx])
    (fun i j h => hi ((cancel_mono _).1 h)) z
  rwa [hφ, Scheme.Hom.finrank_comp_left_of_isIso] at h

theorem isTorsionPoint_congr {k : Type} [Field k] {A T : Scheme.{0}} {f : A ⟶ Spec (.of k)} (L : RelativeGroupLaw k f)
    {t t' : T ⟶ Spec (.of k)} (h : t = t') (n : ℕ) (x : SchemeHomOver t f) (x' : SchemeHomOver t' f) (hx : x.1 = x'.1) :
    L.IsTorsionPoint t n x ↔ L.IsTorsionPoint t' n x' := by
  subst h
  rw [Subtype.ext hx]

theorem mem_kernelPts_iff {g : ℕ} {X : AV g} {𝓛 : X.A.Modules} {d : ℕ} (h : X.KernelIs 𝓛 d)
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) X.f) : x ∈ kernelPts X.f X.L 𝓛 ↔ X.L.IsTorsionPoint (𝟙 _) d x :=
  ((mem_kernelPts_iff_nonempty_pullback_translate_iso ℂ X.f X.L 𝓛 x).trans (h (ofUnitPt X.f x))).trans
    ((X.L.isTorsionPoint_def _ d _).symm.trans
      (isTorsionPoint_congr X.L ((ofUnitPt X.f x).2.symm.trans x.2) d (ofUnitPt X.f x) x rfl))

end RiemannRoch
open RiemannRoch

theorem riemannRoch (h4 : StUnif) : StRiemannRoch := by
  intro g X 𝓛 d s h𝓛 hd hs hker
  have := X.bundle.smooth
  have := X.bundle.proper
  have := X.L.smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq g X.dim
  have : CompactSpace X.A := QuasiCompact.compactSpace_of_compactSpace X.f
  obtain ⟨𝒦⟩ := Scheme.nonempty_orderedAffineCover_of_compactSpace X.A
  have hcard : Nat.card (kernelPts X.f X.L 𝓛) = d ^ (2 * g) :=
    (Nat.card_congr (Equiv.subtypeEquivRight (mem_kernelPts_iff hker))).trans
      (RelativeGroupLaw.natCard_isTorsionPoint_eq_pow_of_natCast_ne_zero ℂ X.f X.L X.comm X.bundle g d (Nat.cast_ne_zero.2 hd.ne'))
  have hK : (kernelPts X.f X.L 𝓛).Finite := Nat.finite_of_card_ne_zero (hcard.trans_ne (pow_pos hd _).ne')
  letI : Module ℂ Γ(𝓛, ⊤) := Scheme.TwoAffineOpenCover.moduleSectionsOfHom X.f 𝓛 ⊤
  have hfin : Module.Finite ℂ Γ(𝓛, ⊤) := IsInvertible.finite_sections_of_isProper ℂ X.f 𝓛 h𝓛
  have hpos : 0 < Module.finrank ℂ Γ(𝓛, ⊤) := Module.finrank_pos_iff_exists_ne_zero.2 ⟨s, hs⟩
  have hχ : ((Module.finrank ℂ Γ(𝓛, ⊤) : ℕ) : ℤ) = (OModulePresheaf.ofModules X.f 𝓛).eulerChar 𝒦 :=
    OModulePresheaf.finrank_sections_eq_eulerChar_of_iso_of_forall_subsingleton_HSucc X.f 𝓛 𝓛 (Iso.refl _) 𝒦 fun i =>
      subsingleton_HSucc_of_iso_tensorPow_of_finite_kernelPts_of_finrank_pos ℂ X.f X.L X.comm X.bundle 𝓛 h𝓛 hK hpos 1 one_pos 𝓛
        (tensorPowOneIso 𝓛).symm 𝒦 i
  obtain ⟨G, κ, h1, h2, h3⟩ :=
    RelativeGroupLaw.exists_isClosedImmersion_isFinite_forall_iff_isInStabilizer_of_eulerChar_ne_zero ℂ X.L X.bundle 𝓛 h𝓛 𝒦
      (hχ ▸ Int.natCast_ne_zero.2 hpos.ne')
  have hsq := AbelianSchemePropertyBundle.eulerChar_sq_eq_finrank_of_isInStabilizer_iff_universe_zero ℂ X.f X.L X.comm X.bundle g 𝒦 𝓛 h𝓛
    κ h1 h2 fun R _ t x => h3 t x
  choose y hy using fun x : kernelPts X.f X.L 𝓛 => (h3 _ x.1).2 x.2
  have hle := card_le_finrank (κ ≫ X.f) y (fun x => by rw [← Category.assoc, hy]; exact x.1.2)
    (fun a b h => Subtype.ext (Subtype.ext (by rw [← hy, ← hy, h]))) (IsLocalRing.closedPoint ℂ)
  have hsq' : Module.finrank ℂ Γ(𝓛, ⊤) ^ 2 = (κ ≫ X.f).finrank (IsLocalRing.closedPoint ℂ) := by
    rw [← hχ] at hsq
    exact_mod_cast hsq
  have hge : d ^ g ≤ Module.finrank ℂ Γ(𝓛, ⊤) := by
    rw [hcard, ← hsq', mul_comm, pow_mul] at hle
    exact (Nat.pow_le_pow_iff_left two_ne_zero).1 hle
  obtain ⟨σ, hσ⟩ := exists_linearIndependent_of_le_finrank hge
  exact ⟨σ, fun c hc => funext (Fintype.linearIndependent_iff.1 hσ c hc)⟩

end AbelianMotives.ClassicalResults₂.AppellHumbert₂
