import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryUniformisation.ComponentAction
import Gln.Reciprocity.RegularWeight.ModuliSpaces.AutomorphyFactor.ComponentAction
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.TangentPoints
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
import Gln.Reciprocity.RegularWeight.ModuliSpaces.AutomorphyFactor.ChartData
import Gln.Reciprocity.RegularWeight.ModuliSpaces.AutomorphyFactor.CoframeAction
import Gln.Reciprocity.RegularWeight.ModuliSpaces.AutomorphyFactor.CocycleData
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry
open _root_.IwahoriModel
open _root_.UnitaryShimuraModels.AbS
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace IwahoriModel.UnitaryUniformisation.UniformizationStabilizerGroups
open _root_.UnitaryCusps
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def archimedeanActionLinear (A : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) (m : ℂ) :
    (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) where
  toFun := actV A m
  map_add' a b := by funext w; simp [actV, mulVec_add]
  map_smul' r a := by funext w; simp [actV, mulVec_smul, smul_comm m r]
theorem act_emb (A : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) (m : ℕ) (z : UnitaryLift.EvenUnitaryIndex Rank.r → F) :
    actV A (m : ℂ) (archimedeanEmbeddingVector z) = archimedeanEmbeddingVector (m • (A.val *ᵥ z)) := by
  funext w i
  simp only [actV, archimedeanEmbeddingVector, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.map_apply, nsmul_eq_mul, map_mul,
    map_sum, map_natCast]
theorem rat_mv (M : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) (z : UnitaryLift.EvenUnitaryIndex Rank.r → F) : rationalToAdelicVector (M.val *ᵥ z) = (rationalToAdelicGL₂ M).val *ᵥ rationalToAdelicVector z := by
  funext i
  simp [rationalToAdelicVector, mulVec, dotProduct, map_sum]
theorem rat_nsmul (m : ℕ) (z : UnitaryLift.EvenUnitaryIndex Rank.r → F) : rationalToAdelicVector (m • z) = m • rationalToAdelicVector z := by
  funext i; simp [rationalToAdelicVector]
theorem div_vec (z : UnitaryLift.EvenUnitaryIndex Rank.r → F) (n : ℕ) (hn : 0 < n) : ∃ z', z = n • z' := by
  have hn' : (n : F) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨(n : F)⁻¹ • z, ?_⟩
  funext i
  simp [hn']
theorem smul_pt (c : UnitaryPELSetting F) {x : GUa F} {A : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F} {δ : c.D.G}
    (hδ : (c.eG δ).1 = x.1⁻¹ * rationalToAdelicGL₂ A⁻¹ * x.1) (z : UnitaryLift.EvenUnitaryIndex Rank.r → F) :
    δ • c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector (A.val *ᵥ z)) = c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector z) := by
  apply c.eV.injective
  rw [c.groupEquiv_smul, c.eV.apply_symm_apply, c.eV.apply_symm_apply, hδ, rat_mv, mulVec_mulVec, mulVec_mulVec]
  have e : ((x.1⁻¹ * rationalToAdelicGL₂ A⁻¹ * x.1).val * (x⁻¹ : GUa F).1.val * (rationalToAdelicGL₂ A).val) = (x⁻¹ : GUa F).1.val := by
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    rw [show (x⁻¹ : GUa F).1 = x.1⁻¹ from rfl, show rationalToAdelicGL₂ A⁻¹ = (rationalToAdelicGL₂ A)⁻¹ from map_inv _ _]
    group
  rw [e]
end IwahoriModel.UnitaryUniformisation.UniformizationStabilizerGroups
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry NeronModelInfra
open _root_.IwahoriModel
open _root_.UnitaryShimuraModels.AbS
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace IwahoriModel.UnitaryUniformisation.UniformizationStabilizerGroups
open _root_.UnitaryCusps
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def emV : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) where
  toFun := archimedeanEmbeddingVector
  map_zero' := by funext w i; simp [archimedeanEmbeddingVector]
  map_add' a b := by funext w i; simp [archimedeanEmbeddingVector]
theorem lift_core (c : UnitaryPELSetting F) {p p' : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC} {x : GUa F} {A : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F} {δ : c.D.G}
    (hδ : (c.eG δ).1 = x.1⁻¹ * rationalToAdelicGL₂ A⁻¹ * x.1) {m : ℕ} {Γ₁ Γ₂ : Submodule ℤ (Fin c.D.g → ℂ)}
    {E₁ : SchemeHomOver (𝟙 (Sp ℂ)) p.X.f ≃ ((Fin c.D.g → ℂ) ⧸ Γ₁.toAddSubgroup)}
    {E₂ : SchemeHomOver (𝟙 (Sp ℂ)) p'.X.f ≃ ((Fin c.D.g → ℂ) ⧸ Γ₂.toAddSubgroup)}
    (hU₁ : UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ₁ E₁) (hU₂ : UnitarySimilitudeShimura.Unif p'.X.f p'.X.L c.D.g Γ₂ E₂)
    (jR₁ jR₂ : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ))
    (hη₁ : ∀ z, (p.μ.η (c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector z))).1 =
      (E₁.symm (jR₁ (archimedeanEmbeddingVector z) : (Fin c.D.g → ℂ) ⧸ Γ₁.toAddSubgroup)).1)
    (hη₂ : ∀ z, (p'.μ.η (c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector z))).1 =
      (E₂.symm (jR₂ (archimedeanEmbeddingVector z) : (Fin c.D.g → ℂ) ⧸ Γ₂.toAddSubgroup)).1)
    (hsp₁ : ∀ z ∈ Γ₁, ∃ z', jR₁ (archimedeanEmbeddingVector z') = z) {d₁ : p.X.Lie} {d₂ : p'.X.Lie}
    {ℓ₁ : d₁.V ≃ₗ[ℂ] (Fin c.D.g → ℂ)} {ℓ₂ : d₂.V ≃ₗ[ℂ] (Fin c.D.g → ℂ)} (hl₁ : UnitaryShimuraModels.IsLieDifferentialOfUniformization d₁ Γ₁ E₁ ℓ₁)
    (hl₂ : UnitaryShimuraModels.IsLieDifferentialOfUniformization d₂ Γ₂ E₂ ℓ₂) (T : Hom p.X p'.X) (D' : d₁.V →ₗ[ℂ] d₂.V) (hD : Lie.IsDifferentialOf d₁ d₂ T D')
    (hT : ∀ y, (p.μ.η (δ • y)).1 ≫ Hom.m T = (p'.μ.η (m • y)).1) (w : Fin c.D.g → ℂ) :
    jR₂.symm (ℓ₂ (D' (ℓ₁.symm w))) = actV A (m : ℂ) (jR₁.symm w) := by
  have hmod : ∀ z, (ℓ₂.toLinearMap ∘ₗ D' ∘ₗ ℓ₁.symm.toLinearMap) (jR₁ (emV z)) -
      jR₂ (archimedeanActionLinear A (m : ℂ) (emV z)) ∈ Γ₂ := by
    intro z
    have u2 := UnitarySimilitudeShimura.un0.2 c.D.g c.D.g p.X p'.X d₁ d₂ Γ₁ E₁ Γ₂ E₂ ℓ₁ ℓ₂ T D' hU₁ hU₂ hl₁ hl₂ hD
      (ℓ₁.symm (jR₁ (archimedeanEmbeddingVector z)))
    rw [ℓ₁.apply_symm_apply, ← hη₁ z, ← smul_pt c hδ z, hT] at u2
    have e3 : m • c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector (A.val *ᵥ z)) =
        c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector (m • (A.val *ᵥ z))) := by
      rw [rat_nsmul, mulVec_smul, map_nsmul]
    rw [e3, hη₂] at u2
    have e4 := E₂.symm.injective (Subtype.ext u2)
    have e5 := (QuotientAddGroup.eq).1 e4
    have e6 : archimedeanActionLinear A (m : ℂ) (emV z) = archimedeanEmbeddingVector (m • (A.val *ᵥ z)) := act_emb A m z
    rw [e6]
    have e7 : (ℓ₂.toLinearMap ∘ₗ D' ∘ₗ ℓ₁.symm.toLinearMap) (jR₁ (emV z)) = ℓ₂ (D' (ℓ₁.symm (jR₁ (archimedeanEmbeddingVector z)))) := rfl
    rw [e7, sub_eq_neg_add]
    exact e5
  exact _root_.UniformisedCompactification.UniformizationStabilizerGroups.lift_eq hU₁.lat hU₂.lat jR₁ jR₂ (ℓ₂.toLinearMap ∘ₗ D' ∘ₗ ℓ₁.symm.toLinearMap) (archimedeanActionLinear A (m : ℂ)) emV
    (fun z n hn => div_vec z n hn) hmod hsp₁ w
end IwahoriModel.UnitaryUniformisation.UniformizationStabilizerGroups
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry NeronModelInfra
open _root_.IwahoriModel
open _root_.UnitaryShimuraModels.AbS
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open scoped TensorProduct
noncomputable section
namespace IwahoriModel.UnitaryUniformisation.UniformizationStabilizerGroups
open _root_.UnitaryCusps
section
variable {g g' g'' : ℕ} {X : _root_.UnitaryShimuraModels.AbS ℂ g} {Y : _root_.UnitaryShimuraModels.AbS ℂ g'} {W : _root_.UnitaryShimuraModels.AbS ℂ g''}
theorem isDifferential_comp_complex {d₁ : X.Lie} {d₂ : Y.Lie} {d₃ : W.Lie} {f : Hom X Y} {k : Hom Y W} {D : d₁.V →ₗ[ℂ] d₂.V}
    {E : d₂.V →ₗ[ℂ] d₃.V} (hf : Lie.IsDifferentialOf d₁ d₂ f D) (hk : Lie.IsDifferentialOf d₂ d₃ k E) :
    Lie.IsDifferentialOf d₁ d₃ (Hom.comp k f) (E ∘ₗ D) := fun T _ _ I h a v => by
  rw [Hom.comp_app, hf T I h a v, hk T I h a (D v)]; rfl
theorem isDifferential_inv {d₁ : X.Lie} {d₂ : Y.Lie} {t : Hom X Y} {τ : Hom Y X} [IsIso (Hom.m t)]
    (hτ : Hom.m τ = inv (Hom.m t)) (D : d₁.V ≃ₗ[ℂ] d₂.V) (h : Lie.IsDifferentialOf d₁ d₂ t (D : d₁.V →ₗ[ℂ] d₂.V)) :
    Lie.IsDifferentialOf d₂ d₁ τ (D.symm : d₂.V →ₗ[ℂ] d₁.V) := fun T _ _ I hI a v => by
  have e := h T I hI a (D.symm v)
  have e' : (D : d₁.V →ₗ[ℂ] d₂.V) (D.symm v) = v := D.apply_symm_apply v
  rw [e'] at e
  rw [← e]
  apply Subtype.ext
  simp only [Hom.app_val, Category.assoc, hτ, IsIso.hom_inv_id, Category.comp_id]
  rfl
end
end IwahoriModel.UnitaryUniformisation.UniformizationStabilizerGroups

namespace IwahoriModel.UnitaryUniformisation
open _root_.UnitaryCusps
open _root_.IwahoriModel.UnitaryUniformisation.UniformizationStabilizerGroups in
theorem thetaLift (ui : UnIff) (us : UniformisationSurjective) (en : IwahoriModel.SG.Entry) (pd : PhiData) : ThetaLift := by
  intro F _ _ _ c i i' R _ _ _ s₀ S S' ω o Y e p₁ p₂ θ δ x A ε yZ φ hU hs₀ hψ hsC hok hok' hk1 hk2 hθ hθr ha hδ hpt
    hφ1 hφ0 hφ2
  obtain ⟨m, hm, H⟩ := hθr
  refine ⟨m, hm, fun a a' Z h hZ => ?_⟩
  have hZa := UnitaryCusps.SectionsAsForms.neg_act ha hZ
  obtain ⟨hf, p, u', hl', hu, hc'⟩ := hpt Z hZ
  obtain ⟨p', hu'⟩ := us F c (UnitaryCusps.actF A.val Z) x hZa
  obtain ⟨o₁, hl₁⟩ := en _ c.D ℂ c.sC i p
  obtain ⟨o₂, hl₂⟩ := en _ c.D ℂ c.sC i p'
  have hr1 : IwahoriModel.SG.Rel 1 p p := (ui F c p p Z Z x x 1 hZ hZ hu hu).2 ⟨1, one_mem _, ⟨fun _ => 1, detProd_one_ne_zero, by
    rw [changeFrame_one]; funext w; simp [UnitaryCusps.actF]⟩, by simp [rationalToAdelicGL₂]⟩
  have hrδ : IwahoriModel.SG.Rel δ p p' := (ui F c p p' Z _ x x δ hZ hZa hu hu').2 ⟨A, uni_mem ha,
    ⟨fun _ => 1, detProd_one_ne_zero, (changeFrame_one _).symm⟩, by
      rw [hδ, show rationalToAdelicGL₂ A⁻¹ = (rationalToAdelicGL₂ A)⁻¹ from map_inv _ _]; group⟩
  have K1 := hk1.2 ℂ (algebraMap R ℂ)
  rw [hsC] at K1
  have K2 := hk2.2 ℂ (algebraMap R ℂ)
  rw [hsC] at K2
  have c1 := K1 p p u' o₁ (yZ Z ≫ e.hom) hψ hr1 hl' hl₁ hc'
  have c2 := K2 p p' u' o₂ (yZ Z ≫ e.hom) hψ hrδ hl' hl₂ hc'
  simp only [Category.assoc, Iso.hom_inv_id_assoc] at c1 c2
  have hs1 : (yZ Z ≫ p₁) ≫ S.f = specMapOfRingHom₂ (algebraMap R ℂ) := by
    rw [← hf, ← hk1.1]; simp
  have hs2 : (yZ Z ≫ p₂) ≫ S.f = specMapOfRingHom₂ (algebraMap R ℂ) := by
    rw [← hf, ← hk2.1]; simp
  have h1 : ⊤ ≤ (yZ Z ≫ p₁) ⁻¹ᵁ ω.U a := h.trans ((yZ Z).preimage_mono inf_le_left)
  have h2 : ⊤ ≤ (yZ Z ≫ p₂) ⁻¹ᵁ ω.U a' := h.trans ((yZ Z).preimage_mono inf_le_right)
  obtain ⟨χ₁, v₁, e₁, g₁, b₁, t₁, Γ₁, E₁, jR₁, d₁, ℓ₁, Dt₁, q₁, -, bc₁, tan₁, lv₁, un₁, J₁, -, sp₁, η₁, lie₁, isd₁⟩ :=
    pd F c i R s₀ (algebraMap R ℂ) S ω o a (yZ Z ≫ p₁) Z x p o₁ h1 hs1 hl₁ hu (by simpa using c1)
  obtain ⟨χ₂, v₂, e₂, g₂, b₂, t₂, Γ₂, E₂, jR₂, d₂, ℓ₂, Dt₂, q₂, -, bc₂, tan₂, lv₂, un₂, J₂, -, -, η₂, lie₂, isd₂⟩ :=
    pd F c i R s₀ (algebraMap R ℂ) S ω o a' (yZ Z ≫ p₂) _ x p' o₂ h2 hs2 hl₂ hu' (by simpa using c2)
  have f1 := hφ1 a Z hZ χ₁ v₁ e₁ g₁ b₁ p t₁ Γ₁ E₁ jR₁ d₁ ℓ₁ Dt₁ (fun r => Dt₁.symm (b₁ r)) q₁ bc₁ tan₁ lv₁ un₁ J₁ η₁
    lie₁ isd₁ (fun r => Dt₁.apply_symm_apply _)
  have f2 := hφ2 a' Z hZ χ₂ v₂ e₂ g₂ b₂ p' t₂ Γ₂ E₂ jR₂ d₂ ℓ₂ Dt₂ (fun r => Dt₂.symm (b₂ r)) q₂ bc₂ tan₂ lv₂ un₂ J₂ η₂
    lie₂ isd₂ (fun r => Dt₂.apply_symm_apply _)
  have H2 := H ℂ (yZ Z) a a' h χ₁ χ₂ v₁ v₂ e₁ e₂ g₁ g₂ b₁ b₂ (algebraMap R ℂ)
  rw [hsC] at H2
  obtain ⟨ph, Dφ, N, hact, hIs, hN, hdet⟩ := H2 p p' u' t₁ t₂ q₁ q₂ bc₁ bc₂ tan₁ tan₂
    (by rw [← Category.assoc]; exact hs1) hψ hl' (by rw [← Category.assoc]; exact hc') hrδ lv₁ lv₂
  have hiso : IsIso (Hom.m t₂) := lv₂.1
  obtain ⟨τ, hτ⟩ := _root_.UnitaryShimuraModels.Lvc.exists_inv t₂
  have hD := isDifferential_comp_complex (isDifferential_comp_complex isd₁ hIs) (isDifferential_inv hτ Dt₂ isd₂)
  have hT : ∀ y, (p.μ.η (δ • y)).1 ≫ Hom.m (Hom.comp τ (Hom.comp ph t₁)) = (p'.μ.η (m • y)).1 := fun y => by
    have e1 := congrArg Subtype.val (hact y)
    simp only [Hom.app_val] at e1
    have e2 : (p.μ.η (δ • y)).1 ≫ Hom.m t₁ ≫ Hom.m ph = (p'.μ.η (m • y)).1 ≫ Hom.m t₂ := by
      rw [← Category.assoc]; exact e1
    rw [Hom.comp_m, Hom.comp_m, ← Category.assoc, e2, Category.assoc, hτ, IsIso.hom_inv_id, Category.comp_id]
  refine ⟨jR₁, jR₂, fun r => ℓ₁ (Dt₁.symm (b₁ r)), fun l => ℓ₂ (Dt₂.symm (b₂ l)), N, J₂, f1, f2, hdet, fun r => ?_⟩
  have L := lift_core c hδ un₁ un₂ jR₁ jR₂ η₁ η₂ sp₁ lie₁ lie₂ _ _ hD hT (ℓ₁ (Dt₁.symm (b₁ r)))
  rw [← L, ℓ₁.symm_apply_apply]
  congr 1
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hN, map_sum, map_smul]
end IwahoriModel.UnitaryUniformisation
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel.UnitaryUniformisation
open _root_.UnitaryCusps
open _root_.IwahoriModel in
theorem adaptedUniformisation_of_thetaLift (ui : UnIff) (us : UniformisationSurjective) (en : IwahoriModel.SG.Entry) (lc : IwahoriModel.SG.LevelStructureCalculus) (vg : CoverUniformisation) (pu : PhiUniq)
    (tl : ThetaLift) : IwahoriModel.AdaptU :=
  adaptedUniformisation_of_thetaCl ui us en lc vg pu (thetaCl tl UniformizationStabilizerGroups.coFrLin UniformizationStabilizerGroups.coFrAct)
open _root_.IwahoriModel in
theorem adaptedUniformisation_of_phiData (ui : UnIff) (us : UniformisationSurjective) (en : IwahoriModel.SG.Entry) (lc : IwahoriModel.SG.LevelStructureCalculus) (vg : CoverUniformisation) (pu : PhiUniq)
    (pd : PhiData) : IwahoriModel.AdaptU :=
  adaptedUniformisation_of_thetaLift ui us en lc vg pu (thetaLift ui us en pd)
open _root_.IwahoriModel in
theorem adaptU (ui : UnIff) (us : UniformisationSurjective) (en : IwahoriModel.SG.Entry) (lc : IwahoriModel.SG.LevelStructureCalculus) (vg : CoverUniformisation) : IwahoriModel.AdaptU :=
  adaptedUniformisation_of_phiData ui us en lc vg (phiUniq phiData) phiData
end IwahoriModel.UnitaryUniformisation
end
end
