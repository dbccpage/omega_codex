import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.HasseMatrixIsogeny
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HodgeBundleFrames
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HodgeBundleHasseInvariant
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.DedekindStatement
import Gln.Functoriality.SmallRank.Schemes.SmoothOverDedekind.SmoothnessSpreading
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.Defs
import Mathlib.RingTheory.Etale.Descent
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.GraphClosureQuasiFinite
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.Specialisation
import Gln.Functoriality.SmallRank.Schemes.ProjectiveSpace.ProjectiveLineGluing
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.GeometricData02
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.IsogenyGoodReduction
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.GaloisAction
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.Composition
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.HasseMatrixOrdinary
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.Main
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.TowerPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HeckeMaps
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.QuasiAffineCharts
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.UniformisedVarieties
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.CuspInstances
import Gln.Reciprocity.RegularWeight.Lattices.GeometryOfNumbers.LocalisedLattice
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.PELDatum
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.Statement
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.PolarisationRoot
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.HodgeBundleAmple
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.Koecher
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ForgetLevel
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.IntegralAdelesLattice
import Gln.Reciprocity.RegularWeight.Schemes.OrdinaryLocusCover.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryUniformisation.AdaptedLatticeBasis
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HasseInvariant
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.UniformisedVarieties
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.IsogenyPairs
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.MajorantPositivity
import Gln.Functoriality.SmallRank.GroupTheory.ArithmeticGroups.ReductionTheoryPGL2
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Defs
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.RestrictionTheorem
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.AdelicToComplexMatrices
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.AdelicMatrices
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.ComplexFibre
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
noncomputable section
namespace IwahoriModel.SG.IsogenyThroughLevelPoints
open _root_.UnitaryShimuraModels
open _root_.IwahoriModel.SG.Hf
open _root_.UnitaryShimuraModels.Hf hiding Cond Full IsLocalBaseChange Par Pn ExtraTorsionCombination Qc_tors cL cond_desc cond_of_rel eta_Qc ex_c full_of_adm full_of_sh g_nsmul nsmul_inv sec_app yv exists_sub_mem_lattice_of_nsmul_mem
open _root_.IwahoriModel.SG.Lvc
open _root_.UnitaryShimuraModels.Lvc hiding Mid kernelEq_of_admissible exists_level_of_admissible den_one eta_eq eta_tors exists_twist mem_polarisationKernel_marking_iff₂ torsion_of_mem_polarisationKernel₂ iso_iff_mid kottwitzCondition_of_iso₃ admissible_of_level mid_rel nsmul_inv rel_mid sim_one t_pos
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i i' : Lev D} {M : ℕ} {hM : 0 < M} {K : Type} [Field K]
  [CharZero K] {s₀ : 𝓞 k →+* K} {δ : D.G}
open _root_.IwahoriModel.SG.Md
open _root_.UnitaryShimuraModels.Md (Ch cov affineChart_exists_glue fr)
variable {S : Sh i s₀} {S' : Sh i' s₀} {a : S'.X ⟶ S.X}

theorem FiniteEtaleCoverData.Good.pk {X : FiniteEtaleCoverData S S' δ a M hM} {R : Type} [CommRing R] {w : Sp R ⟶ S'.X} {s : K →+* R} {u : NaiveModuliObject i' R}
    {v : NaiveModuliObject i R} {φ : Hom u.X v.X} {ψ : Hom v.X u.X} (G : X.Good w s u v φ ψ) (hu : w ≫ S'.c = S'.pt s u)
    (hv : w ≫ a ≫ S.c = S.pt s v) : X.IsogenyPairConditions s u v φ ψ := by
  obtain ⟨A, _, y, _, r, sA, uA, vA, φA, ψA, g₁, g₂, e, rfl, h₁, h₂, P, l₁, l₂, b₁, b₂⟩ := G
  exact FiniteEtaleCoverData.IsogenyPairConditions.down X P (levelBaseChange_of_naiveBaseChange l₁) (levelBaseChange_of_naiveBaseChange l₂) (by rw [← hu, ← e, Category.assoc, h₁])
    (by rw [← hv, ← e, Category.assoc, h₂]) b₁ b₂

theorem FiniteEtaleCoverData.main (X : FiniteEtaleCoverData S S' δ a M hM) {T : Type} [CommRing T] (x : Sp T ⟶ S'.X) (s : K →+* T) (u : NaiveModuliObject i' T)
    (v : NaiveModuliObject i T) (hu : x ≫ S'.c = S'.pt s u) (hv : x ≫ a ≫ S.c = S.pt s v) :
    ∃ (φ : Hom u.X v.X) (ψ : Hom v.X u.X), X.IsogenyPairConditions s u v φ ψ := by
  have tl := X.tl
  let c : ∀ p, Ch x p ⊤ := fun p => (_root_.UnitaryShimuraModels.Md.Ch.ex x p ⊤ trivial).some
  have loc : ∀ p, ∃ (up : NaiveModuliObject i' (c p).C) (vp : NaiveModuliObject i (c p).C) (a₁ : up.X.A ⟶ u.X.A) (a₂ : vp.X.A ⟶ v.X.A)
      (φp : Hom up.X vp.X) (ψp : Hom vp.X up.X), NaiveObjectBaseChange (c p).φ u up a₁ ∧ NaiveObjectBaseChange (c p).φ v vp a₂ ∧
      S'.pt ((c p).φ.comp s) up = spm (c p).φ ≫ S'.pt s u ∧ S.pt ((c p).φ.comp s) vp = spm (c p).φ ≫ S.pt s v ∧
      X.Good (spm (c p).φ ≫ x) ((c p).φ.comp s) up vp φp ψp := by
    intro p
    obtain ⟨up, a₁, h₁⟩ := (tl.ob k D T _ (c p).φ).1 _ u
    obtain ⟨vp, a₂, h₂⟩ := (tl.ob k D T _ (c p).φ).1 _ v
    obtain ⟨r, hr⟩ := exists_ringHom_spm_eq (c p).s
    have pu := S'.pt_bc s _ u up a₁ h₁
    have pv := S.pt_bc s _ v vp a₂ h₂
    obtain ⟨φp, ψp, G⟩ := X.good_ex _ _ up vp (by rw [Category.assoc, hu, pu]) (by rw [Category.assoc, hv, pv])
      (fr (c p).U) r (by rw [hr]; exact (c p).w)
    exact ⟨up, vp, a₁, a₂, φp, ψp, levelBaseChange_of_obj_baseChange h₁, levelBaseChange_of_obj_baseChange h₂, pu, pv, G⟩
  choose up vp a₁ a₂ φp ψp h₁ h₂ pu pv G using loc
  have cmp : ∀ p q (C : Type) [CommRing C] (α : (c p).C →+* C) (β : (c q).C →+* C) (u' : NaiveModuliObject i' C) (v' : NaiveModuliObject i C)
      (b b' d d') (Φα Φβ : Hom u'.X v'.X) (Ψα Ψβ : Hom v'.X u'.X), spm α ≫ spm (c p).φ = spm β ≫ spm (c q).φ →
      NaiveObjectBaseChange α (up p) u' b → NaiveObjectBaseChange β (up q) u' b' → NaiveObjectBaseChange α (vp p) v' d → NaiveObjectBaseChange β (vp q) v' d' →
      Hom.m Φα ≫ d = b ≫ Hom.m (φp p) → Hom.m Φβ ≫ d' = b' ≫ Hom.m (φp q) →
      Hom.m Ψα ≫ b = d ≫ Hom.m (ψp p) → Hom.m Ψβ ≫ b' = d' ≫ Hom.m (ψp q) → Φα = Φβ ∧ Ψα = Ψβ := by
    intro p q C _ α β u' v' b b' d d' Φα Φβ Ψα Ψβ e hb hb' hd hd' e₁ e₂ e₃ e₄
    have G₁ := X.good_down (G p) hb hd e₁ e₃
    have G₂ := X.good_down (G q) hb' hd' e₂ e₄
    have eτ : β.comp ((c q).φ.comp s) = α.comp ((c p).φ.comp s) := by
      have : β.comp (c q).φ = α.comp (c p).φ := specMap_injective₇ (by rw [Cl.specMap_comp_eq₁₃, Cl.specMap_comp_eq₁₃, e])
      rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, this]
    rw [eτ, ← Category.assoc, ← e, Category.assoc] at G₂
    exact X.good_pair_unique G₁ G₂
  obtain ⟨φ₀, eφ⟩ := glue_gen tl c h₁ h₂ φp fun p q C _ α β u' v' b b' d d' Φα Φβ e hb hb' hd hd' e₁ e₂ => by
    obtain ⟨κ, hκ⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ hd.b.bc hb.b.bc
    obtain ⟨κ', hκ'⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ hd'.b.bc hb'.b.bc
    exact (cmp p q C α β u' v' b b' d d' Φα Φβ (κ (ψp p)) (κ' (ψp q)) e hb hb' hd hd' e₁ e₂ (hκ _).1 (hκ' _).1).1
  obtain ⟨ψ₀, eψ⟩ := glue_gen tl c h₂ h₁ ψp fun p q C _ α β v' u' d d' b b' Ψα Ψβ e hd hd' hb hb' e₃ e₄ => by
    obtain ⟨κ, hκ⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ hb.b.bc hd.b.bc
    obtain ⟨κ', hκ'⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ hb'.b.bc hd'.b.bc
    exact (cmp p q C α β u' v' b b' d d' (κ (φp p)) (κ' (φp q)) Ψα Ψβ e hb hb' hd hd' (hκ _).1 (hκ' _).1 e₃ e₄).2
  have Pk := fun p => (G p).pk (by rw [Category.assoc, hu, pu]) (by rw [Category.assoc, hv, pv])
  refine ⟨φ₀, ψ₀, lin_up tl c h₁ h₂ eφ (fun p => (Pk p).1), lin_up tl c h₂ h₁ eψ (fun p => (Pk p).2.1),
    comp_up tl c h₁ _ eφ eψ (fun p => (Pk p).2.2.1), comp_up tl c h₂ _ eψ eφ (fun p => (Pk p).2.2.2.1), ?_⟩
  rintro Ω _ _ _ σ _ rfl uΩ vΩ g g' φΩ p q θ θ' qu qv hl hl' e r hp hq y
  obtain ⟨P, ξ, rfl⟩ : ∃ (P : Sp T) (ξ : (c P).C →+* Ω), ξ.comp (c P).φ = σ := by
    let P : Sp T := (spm σ).base (IsLocalRing.closedPoint Ω)
    have := (c P).op
    obtain ⟨t, ht⟩ := (c P).mem
    have hr : Set.range (spm σ).base ⊆ Set.range (spm (c P).φ).base := by
      rintro _ ⟨o, rfl⟩
      rw [Subsingleton.elim o (IsLocalRing.closedPoint Ω)]
      exact ⟨t, ht⟩
    obtain ⟨ξ, hξ⟩ := exists_ringHom_spm_eq (IsOpenImmersion.lift (spm (c P).φ) (spm σ) hr)
    exact ⟨P, ξ, specMap_injective₇ (by rw [Cl.specMap_comp_eq₁₃, hξ]; exact IsOpenImmersion.lift_fac _ _ _)⟩
  obtain ⟨b₁, hb₁, e₁⟩ := past tl.ob hl (levelBaseChange_of_naiveBaseChange (h₁ P))
  obtain ⟨b₂, hb₂, e₂⟩ := past tl.ob hl' (levelBaseChange_of_naiveBaseChange (h₂ P))
  refine (Pk P).2.2.2.2 Ω ξ _ rfl uΩ vΩ b₁ b₂ φΩ p q θ θ' (qu.trans ?_) (qv.trans ?_) hb₁ hb₂ ?_ r hp hq y
  · rw [pu, Cl.specMap_comp_eq₁₃, Category.assoc]
  · rw [pv, Cl.specMap_comp_eq₁₃, Category.assoc]
  · refine (h₂ P).b.bc.pb.hom_ext ?_ ?_
    · rw [Category.assoc, e₂, e, Category.assoc, eφ, reassoc_of% e₁]
    · rw [Category.assoc, Category.assoc, hb₂.bc.pb.w, Hom.over, hb₁.bc.pb.w, ← Category.assoc, Hom.over]
end IwahoriModel.SG.IsogenyThroughLevelPoints
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels IsogenyThroughLevelPoints
theorem isogenyOnPoints_holds (bcE : AbelianSchemeBaseChangeExists) (bcH : HomBaseChange) (isog : IsogOf) (fac : Factor) (ob : ObjectBaseChange₂) (rc : RelCalc) (ac : Act)
    (en : Entry) (lc : LevelStructureCalculus) (ds : _root_.UnitaryShimuraModels.HeckeMaps.Desc) (rg : Rigid) (se : ShEx) (ef : EtFor) : IsogPts := by
  intro k _ _ D i i' δ K _ _ s₀ S S' a hs₀ hK _ ha
  obtain ⟨M₁, hM₁, H₁⟩ := cst_ex δ i
  have hn' : 0 < i'.n := by have := i'.hn; omega
  have hM : 0 < M₁ * (i'.n * i'.m) := by have := i'.hm; positivity
  obtain ⟨d₂⟩ := H₁ (M₁ * (i'.n * i'.m)) (dvd_mul_right _ _)
  obtain ⟨d₁, e₁⟩ := cst_one (M := M₁ * (i'.n * i'.m)) i' (dvd_mul_left _ _)
  obtain ⟨S₁⟩ := HeckeLevelMaps.nonempty_shimuraVarietyModel se hs₀ (i'.full _ hM)
  obtain ⟨π, hπ, hf, he, hs⟩ := ef k D i' _ hM K s₀ S₁ S' hs₀
  let X : FiniteEtaleCoverData S S' δ a _ hM := ⟨⟨bcE, bcH, isog, fac, ob, rc, ac, en, lc, ds, rg⟩, hs₀, hK, ha, S₁, π, hπ, hf, he, hs, d₁, e₁, d₂⟩
  have hm : d₂.m ∣ M₁ * (i'.n * i'.m) := ((dvd_mul_left d₂.m (i.n * i.m)).mul_left d₂.n₀).trans d₂.hd₂
  refine ⟨_ * d₂.m, _ * _, Nat.mul_pos hM d₂.hm, Nat.mul_pos hM hM, mul_dvd_mul_left _ hm,
    ((Nat.cast_ne_zero (R := K)).2 (Nat.mul_pos hM hM).ne').isUnit, fun T _ x s u u' _ _ _ hu hv => ?_⟩
  obtain ⟨φ, ψ, h1, h2, h3, h4, h5⟩ := X.main x s u u' hu hv
  exact ⟨φ, ψ, h1, h2, h3, h4, fun Ω _ _ _ σ v v' g g' φΩ p p' θ θ' _ bu bv e r hp hq =>
    h5 Ω σ _ rfl v v' g g' φΩ p p' θ θ' (S'.pt_bc s σ u v g bu) (S.pt_bc s σ u' v' g' bv) (.of_baseChange₂ bu) (.of_baseChange₂ bv) e r hp hq⟩
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open NumberField
open scoped TensorProduct
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
open _root_.IwahoriModel.SG.Om HasseMatrixBaseChange

theorem hasseVal_of_hasseIsog (hHI : HasseIsog) (ob : ObjectBaseChange₂) : HasseVal := by
  intro k _ _ D i R _ _ s₀ S ω o ℓ κ _ _ ρ Z h b hi hok hp hκ hpb
  haveI : IsAffineHom b := MorphismProperty.of_isPullback (P := @IsAffineHom) hpb.flip inferInstance
  haveI := sh_sep S
  haveI : S.X.IsSeparated := sep_of S.f
  have hZ : ∀ a, IsAffineOpen (b ⁻¹ᵁ ω.U a) := fun a => (ω.aff a).preimage b
  have hl : ∀ a, (ℓ : Γ(Z, b ⁻¹ᵁ ω.U a)) = 0 := fun a => by
    obtain ⟨t, -⟩ : ∃ t : κ →+* Γ(Z, b ⁻¹ᵁ ω.U a), (hZ a).fromSpec ≫ h = spm t :=
      ⟨(Spec.preimage ((hZ a).fromSpec ≫ h)).hom, (Spec.map_preimage _).symm⟩
    rw [← map_natCast t, hκ, map_zero]
  have hd : ∀ a, Nonempty (HasseData ℓ o a (chartMap (hZ a))) := fun a => by
    obtain ⟨v, e, g, f, hI, -⟩ := fr_ex ob (chartOfLieFrames o a).C (chartMap (hZ a))
    have f1 := fr_of hok.2.2 (chartOfLieFrames o a) hI
    obtain ⟨H, hH⟩ := (hHI _ D.g ℓ hp (hl a)).1 v.X e (frameBasis f1)
    exact ⟨⟨v, e, g, frameBasis f1, H, by rw [frameBasis_coe]; exact hI, hH⟩⟩
  let d : ∀ a, HasseData ℓ o a (chartMap (hZ a)) := fun a => (hd a).some
  refine ⟨fun a => (d a).H.det, ?_, ?_⟩
  · intro a a'
    have hUU := (ω.aff a).inf (ω.aff a')
    have hW := hUU.preimage b
    have q1 : b ⁻¹ᵁ (ω.U a ⊓ ω.U a') ≤ b ⁻¹ᵁ ω.U a := b.preimage_mono inf_le_left
    have q2 : b ⁻¹ᵁ (ω.U a ⊓ ω.U a') ≤ b ⁻¹ᵁ ω.U a' := b.preimage_mono inf_le_right
    refine PrimeSpectrum.toPiLocalization_injective _ (funext fun 𝔭 => ?_)
    let lam : Γ(Z, b ⁻¹ᵁ (ω.U a ⊓ ω.U a')) →+* Localization.AtPrime 𝔭.asIdeal := algebraMap _ _
    let ψ := lam.comp (res q1)
    let ψ' := lam.comp (res q2)
    have s1 : spm ψ ≫ (hZ a).fromSpec = spm lam ≫ hW.fromSpec := by
      rw [SpecialisationMapLemmas.specMap_comp₂₄, Category.assoc, res_spec (hZ a) hW q1]
    have s2 : spm ψ' ≫ (hZ a').fromSpec = spm lam ≫ hW.fromSpec := by
      rw [SpecialisationMapLemmas.specMap_comp₂₄, Category.assoc, res_spec (hZ a') hW q2]
    have x1 := over_chart (hZ a) ψ
    rw [s1, Category.assoc] at x1
    have h₀ : ⊤ ≤ (spm (ψ.comp (chartMap (hZ a))) ≫ (ω.aff a).fromSpec) ⁻¹ᵁ (ω.U a ⊓ ω.U a') := by
      rw [x1]
      exact fun y _ => top_le_fromSpec hW le_rfl (show (spm lam) y ∈ (⊤ : (Sp _).Opens) from trivial)
    have hT : (ℓ : Localization.AtPrime 𝔭.asIdeal) = 0 := by rw [← map_natCast ψ, hl a, map_zero]
    have key := hasseMatrix_det_chart_comparison ob hHI hp hok.2.2 o a a' (d a) (d a') hT ψ ψ' (s1.trans s2.symm) h₀
    have ee : ev _ _ h₀ = lam.comp (b.app (ω.U a ⊓ ω.U a')).hom := ev_of hUU _ h₀ (by
      rw [SpecialisationMapLemmas.specMap_comp₂₄, Category.assoc, x1]
      congr 1
      have := hUU.SpecMap_appLE_fromSpec b hW le_rfl
      rw [← Scheme.Hom.app_eq_appLE] at this
      exact this)
    have key' : lam (Z.presheaf.map (homOfLE q1).op (d a).H.det) =
        lam (b.app (ω.U a ⊓ ω.U a') (ω.c a a' : Γ(S.X, ω.U a ⊓ ω.U a'))) ^ (ℓ - 1) *
          lam (Z.presheaf.map (homOfLE q2).op (d a').H.det) := by
      rw [← _root_.UnitaryShimuraModels.Om.ev_apply, ee] at key
      exact key
    have fin : lam (b.app (ω.U a ⊓ ω.U a') (ω.c a a' : Γ(S.X, ω.U a ⊓ ω.U a')) ^ (ℓ - 1) *
        Z.presheaf.map (homOfLE q2).op (d a').H.det) =
        lam (b.app (ω.U a ⊓ ω.U a') (ω.c a a' : Γ(S.X, ω.U a ⊓ ω.U a'))) ^ (ℓ - 1) *
          lam (Z.presheaf.map (homOfLE q2).op (d a').H.det) := by rw [map_mul, map_pow]
    exact key'.trans fin.symm
  · intro T _ z a ha φ v e gv bs M hz hBC hTan hM
    let ψ := ev z _ ha
    have x1 := over_chart (hZ a) ψ
    rw [show spm ψ ≫ (hZ a).fromSpec = z from ev_spec z (hZ a) ha, hz] at x1
    obtain rfl : ψ.comp (chartMap (hZ a)) = φ := ring_ext (ω.aff a) x1
    have hT : (ℓ : T) = 0 := by rw [← map_natCast ψ, hl a, map_zero]
    have e2 := hasseMatrix_eq_mapMatrix hp hT (d a).fr (d a).hm (f₂ := bs) ⟨baseChange_upToIso_of_baseChange hBC, hTan⟩ hM
    rw [e2, ← RingHom.map_det]
    rfl
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
open NumberField
namespace IwahoriModel.AdelicLattices.HodgeFrameComparison
open _root_.IwahoriModel.SG
def hodgeLieFramesOfHodgeFrameData {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R]
    {s₀ : 𝓞 k →+* R} {S : Sh i s₀} {ω : _root_.UnitaryShimuraModels.Coc S.X} (o : HodgeBundleFrameData S ω) : HodgeBundleLieFrames S ω :=
  ⟨o.str, o.u, o.hu, o.d, o.f, o.chg⟩
end IwahoriModel.AdelicLattices.HodgeFrameComparison
namespace IwahoriModel.SG
theorem hodgeLineBundleExists_of_objBC (sx : ShEx) (ob : ObjectBaseChange₂) : HodgeLineBundleExists := by
  intro k _ _ D i R _ _ s₀ S hi hok
  obtain ⟨ω, ⟨o⟩⟩ := hodgeBundleExists_of_objectBaseChange sx ob k D i R s₀ S hi hok
  exact ⟨ω, ⟨IwahoriModel.AdelicLattices.HodgeFrameComparison.hodgeLieFramesOfHodgeFrameData o⟩⟩
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace TorsionCardOrdinaryPoint
open HasseMatrixBaseChange HasseInvariantCharts _root_.IwahoriModel.SG.Om
theorem card_tors {κ : Type} [CommRing κ] {g : ℕ} {X Y : AbS κ g} (θ : Hom X Y) (hθ : IsIso (Hom.m θ)) (ℓ : ℕ)
    (T : Type) [CommRing T] [Algebra κ T] :
    Nat.card {x : X.P T // ℓ • x = 0} = Nat.card {y : Y.P T // ℓ • y = 0} := by
  have hb : Function.Bijective (Hom.app θ (spm (algebraMap κ T))) := by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · have h1 := congrArg Subtype.val h
      simp only [Hom.app_val] at h1
      exact Subtype.ext ((cancel_mono _).1 h1)
    · have hf : inv (Hom.m θ) ≫ X.f = Y.f := by
        rw [IsIso.inv_comp_eq, Hom.over]
      refine ⟨⟨y.1 ≫ inv (Hom.m θ), by rw [Category.assoc, hf]; exact y.2⟩, Subtype.ext ?_⟩
      simp only [Hom.app_val, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  let e := AddEquiv.ofBijective (Hom.app θ (spm (algebraMap κ T))) hb
  exact Nat.card_congr (e.toEquiv.subtypeEquiv fun x => by
    show ℓ • x = 0 ↔ ℓ • e x = 0
    rw [← map_nsmul, AddEquiv.map_eq_zero_iff])
theorem in_basicOpen {κ : Type} [Field κ] {X : SmallScheme₄} (x : Sp κ ⟶ X) {U : X.Opens} (φ : Γ(X, U))
    (h : ⊤ ≤ x ⁻¹ᵁ U) : ⊤ ≤ x ⁻¹ᵁ X.basicOpen φ ↔ evalAt x U h φ ≠ 0 := by
  have e1 := Scheme.basicOpen_appLE x ⊤ U h φ
  rw [top_inf_eq] at e1
  rw [← e1]
  have hs : evalAt x U h φ = (Scheme.ΓSpecIso (CommRingCat.of κ)).hom (x.appLE U ⊤ h φ) := rfl
  rw [hs]
  generalize x.appLE U ⊤ h φ = s
  constructor
  · intro h1 h0
    have : s = 0 := by
      have h2 := Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of κ)) s
      rw [h0, map_zero] at h2
      exact h2.symm
    rw [this, Scheme.basicOpen_zero] at h1
    exact h1 (Set.mem_univ (IsLocalRing.closedPoint κ))
  · intro h0
    have hu : IsUnit s := by
      have h2 := Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of κ)) s
      rw [← h2]
      exact (isUnit_iff_ne_zero.2 h0).map (Scheme.ΓSpecIso (CommRingCat.of κ)).inv.hom
    rw [Scheme.basicOpen_of_isUnit _ hu]

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}
  {S : Sh i s₀} {ω : Coc S.X}
theorem ord_pt (ob : ObjectBaseChange₂) (hHO : HasseOrd) (hs : IsUnit (s₀ D.dis)) (o : HodgeBundleLieFrames S ω) {ℓ : ℕ} (hp : ℓ.Prime)
    {κ : Type} [Field κ] [IsAlgClosed κ] (hκ : (ℓ : κ) = 0) (ρ : R →+* κ) {Z : SmallScheme₄} (b : Z ⟶ S.X)
    (s : ∀ a, Γ(Z, b ⁻¹ᵁ ω.U a)) (hsec : ω.Sec b (ℓ - 1) s)
    (hsv : ∀ (T : Type) [CommRing T] (z : Sp T ⟶ Z) (a : ω.I) (ha : ⊤ ≤ z ⁻¹ᵁ (b ⁻¹ᵁ ω.U a))
      (φ : Γ(S.X, ω.U a) →+* T) (v : NaiveModuliObject i T) (e : v.X.Lie) (gv : v.X.A ⟶ (o.u a).X.A)
      (bs : Module.Basis (Fin D.g) T e.V) (M : Matrix (Fin D.g) (Fin D.g) T), z ≫ b = spm φ ≫ (ω.aff a).fromSpec →
      (o.u a).IsNaiveObjectBaseChange φ v gv → IsTangentBaseChange φ (o.d a) e gv (o.f a) bs → IsHasseMatrix ℓ v.X e bs M → evalAt _ _ ha (s a) = M.det)
    (z : Sp κ ⟶ Z) (v : NaiveModuliObject i κ) (hv : z ≫ b ≫ S.c = S.pt ρ v) :
    (⊤ ≤ z ⁻¹ᵁ ω.nz b s ↔ Nat.card {x : v.X.P κ // ℓ • x = 0} = ℓ ^ D.g) := by
  have hmem : z.base (IsLocalRing.closedPoint κ) ∈ (⨆ a, b ⁻¹ᵁ ω.U a) := by
    rw [AmpleSpreading.cov_pre]; trivial
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.1 hmem
  have k₁ : ⊤ ≤ z ⁻¹ᵁ (b ⁻¹ᵁ ω.U a) := fun y _ => by
    rw [Subsingleton.elim y (IsLocalRing.closedPoint κ)]; exact ha
  have k₁' : ⊤ ≤ (z ≫ b) ⁻¹ᵁ ω.U a := k₁
  have x₁ := ev_spec (z ≫ b) (ω.aff a) k₁'
  obtain ⟨v', e, g, bs, bc, tb⟩ := chart_data ob hs o a (ev (z ≫ b) (ω.U a) k₁')
  obtain ⟨M, hM⟩ := (hasse_isogeny_holds κ D.g ℓ hp hκ).1 v'.X e bs
  have hev := hsv κ z a k₁ _ v' e g bs M x₁.symm bc tb hM
  have hord := hHO κ D.g ℓ v'.X e bs M hp hκ hM
  have hpt : S.pt ρ v = S.pt ((ev (z ≫ b) (ω.U a) k₁').comp (o.str a)) v' := by
    rw [← hv, S.pt_bc _ _ _ _ _ bc, ← o.hu a]
    have e2 := congrArg (· ≫ S.c) x₁
    simp only [Category.assoc] at e2
    exact e2.symm
  have hρ : ρ = (ev (z ≫ b) (ω.U a) k₁').comp (o.str a) := by
    have h1 := S.pt_over ρ v
    rw [hpt, S.pt_over] at h1
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1).symm
  rw [← hρ] at hpt
  obtain ⟨θ, hθ, -⟩ := (S.pt_iff ρ v' v).1 hpt.symm
  rw [← card_tors θ hθ ℓ κ, ← hord, ← hev, ← in_basicOpen z (s a) k₁]
  constructor
  · intro h y hy
    exact AmpleSpreading.le_basicOpen ω b hsec a ⟨k₁ hy, h hy⟩
  · intro h y hy
    exact le_iSup (fun a => Z.basicOpen (s a)) a (h hy)
end TorsionCardOrdinaryPoint
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
noncomputable section
namespace IwahoriModel.SG.DenominatorDivisibility
open _root_.UnitaryShimuraModels IsogenyThroughLevelPoints
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {δ : D.G}

theorem den_dvd {M : ℕ} (h1 : ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ) {c : ℚ} (hc : D.Sim δ c) : c.den ∣ M ^ 2 := by
  obtain ⟨u, hu⟩ := hc
  have h : ∀ y ∈ D.Λ, (M ^ 2) • c • y ∈ D.Λ := fun y hy => (D.perf _).2 fun y' hy' => by
    have e : D.ψ (M • δ • y) (M • δ • y') = 0 := (D.perf _).1 (h1 y hy) _ (h1 y' hy')
    simp only [map_nsmul, AddMonoidHom.nsmul_apply, hu] at e
    have e' : u ((M ^ 2) • D.ψ (c • y) y') = 0 := by rw [map_nsmul, pow_two, mul_smul]; exact e
    rw [map_nsmul, AddMonoidHom.nsmul_apply]
    exact (map_eq_zero_iff u u.injective).1 e'
  have hg : 0 < 2 * D.g := by have := D.g_pos; omega
  let j₀ : Fin (2 * D.g) := ⟨0, hg⟩
  have hs : ∑ j, (Pi.single j₀ ((M : ℤ) ^ 2 * c.num) : Fin (2 * D.g) → ℤ) j • D.e j =
      c.den • ((M ^ 2) • c • D.e j₀) := by
    rw [Finset.sum_eq_single j₀ (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same,
      ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_smul,
      ← Int.cast_smul_eq_zsmul ℚ]
    congr 1
    have := Rat.mul_den_eq_num c
    push_cast
    rw [← this]; ring
  have hd := D.e_ind c.den _ _ (h _ (D.e_mem j₀)) hs j₀
  rw [Pi.single_eq_same, Int.natCast_dvd, Int.natAbs_mul] at hd
  have := c.reduced.symm.dvd_of_dvd_mul_right hd
  simpa [Int.natAbs_pow] using this

theorem exists_constants_primes_dvd_level {M : ℕ} (hM : 0 < M) (h : ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ) (j : Lev D) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ (∀ p : ℕ, p.Prime → p ∣ M₀ → p ∣ M * (j.n * j.m)) ∧ ∀ L, M₀ ∣ L → Nonempty (Cst δ j L) := by
  obtain ⟨c, uc, hc0, hc⟩ := D.G_sim δ
  have hc₂ : 0 < c.num.natAbs := Int.natAbs_pos.2 (Rat.num_ne_zero.2 hc0.ne')
  have he : ((M ^ 2 * c.den : ℕ) : ℚ) * c = M ^ 2 * (c.num.natAbs : ℕ) := by
    rw [Nat.cast_natAbs, abs_of_pos (Rat.num_pos.2 hc0), ← Rat.mul_den_eq_num]; push_cast; ring
  obtain ⟨t, ht⟩ := den_dvd (fun y hy => (h y hy).1) (⟨uc, hc⟩ : D.Sim δ c)
  refine ⟨M ^ 2 * c.den * (M * (j.n * j.m * M)), by have := c.den_pos; have := j.hm; have := j.hn; positivity,
    fun p hp hd => hp.dvd_of_dvd_pow (n := 6) (hd.trans ⟨t * (j.n * j.m) ^ 5, ?_⟩),
    fun L hd => ⟨⟨M, M, M ^ 2 * c.den, c.num.natAbs, c, hM, fun y hy => (h y hy).2, fun y hy => (h y hy).1,
      ⟨uc, hc⟩, hc0, hc₂, he, (Dvd.intro _ rfl).trans hd, (Dvd.intro_left _ rfl).trans hd⟩⟩⟩
  have : M ^ 2 * c.den * (M * (j.n * j.m * M)) * (t * (j.n * j.m) ^ 5) = M ^ 2 * (c.den * t) * M * M * (j.n * j.m) ^ 6 := by
    ring
  rw [this, ← ht]; ring
end IwahoriModel.SG.DenominatorDivisibility
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels IsogenyThroughLevelPoints DenominatorDivisibility
open _root_.IwahoriModel.SG.Hf
open _root_.IwahoriModel.SG.Lvc
theorem isogenyOnPoints_bounded_holds (bcE : AbelianSchemeBaseChangeExists) (bcH : HomBaseChange) (isog : IsogOf) (fac : Factor) (ob : ObjectBaseChange₂) (rc : RelCalc) (ac : Act)
    (en : Entry) (lc : LevelStructureCalculus) (ds : _root_.UnitaryShimuraModels.HeckeMaps.Desc) (rg : Rigid) (se : ShEx) (ef : EtFor) : IsogPtsN := by
  intro k _ _ D i i' δ K _ _ s₀ S S' a hs₀ hK ha M hM₀ hMδ
  obtain ⟨M₁, hM₁, hp, H₁⟩ := exists_constants_primes_dvd_level hM₀ hMδ i
  have hn' : 0 < i'.n := by have := i'.hn; omega
  have hM : 0 < M₁ * (i'.n * i'.m) := by have := i'.hm; positivity
  obtain ⟨d₂⟩ := H₁ (M₁ * (i'.n * i'.m)) (dvd_mul_right _ _)
  obtain ⟨d₁, e₁⟩ := cst_one (M := M₁ * (i'.n * i'.m)) i' (dvd_mul_left _ _)
  obtain ⟨S₁⟩ := HeckeLevelMaps.nonempty_shimuraVarietyModel se hs₀ (i'.full _ hM)
  obtain ⟨π, hπ, hf, he, hs⟩ := ef k D i' _ hM K s₀ S₁ S' hs₀
  let X : FiniteEtaleCoverData S S' δ a _ hM := ⟨⟨bcE, bcH, isog, fac, ob, rc, ac, en, lc, ds, rg⟩, hs₀, hK, ha, S₁, π, hπ, hf, he, hs, d₁, e₁, d₂⟩
  have hm : d₂.m ∣ M₁ * (i'.n * i'.m) := ((dvd_mul_left d₂.m (i.n * i.m)).mul_left d₂.n₀).trans d₂.hd₂
  refine ⟨_, _ * d₂.m, hM, Nat.mul_pos hM d₂.hm, fun p pp hd => ?_, by rw [pow_two]; exact mul_dvd_mul_left _ hm,
    fun T _ x s u u' _ _ _ hu hv => ?_⟩
  · rcases (Nat.Prime.dvd_mul pp).1 hd with h | h
    · exact (hp p pp h).mul_right _
    · exact h.mul_left _
  obtain ⟨φ, ψ, h1, h2, h3, h4, h5⟩ := X.main x s u u' hu hv
  rw [pow_two]
  exact ⟨φ, ψ, h1, h2, h3, h4, fun Ω _ _ _ σ v v' g g' φΩ p p' θ θ' _ bu bv e r hp hq =>
    h5 Ω σ _ rfl v v' g g' φΩ p p' θ θ' (S'.pt_bc s σ u v g bu) (S.pt_bc s σ u' v' g' bv) (.of_baseChange₂ bu) (.of_baseChange₂ bv) e r hp hq⟩
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct nonZeroDivisors
noncomputable section
namespace IwahoriModel.SG.SmoothSpreadGenericOpen
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS

theorem localSource (n : ℕ) : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} n) :=
  HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension.{0} n)

theorem genericOpen {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] {X : SmallScheme₄} (f : X ⟶ Sp R)
    [LocallyOfFiniteType f] [QuasiCompact f] (W : X.Opens)
    (hW : ∀ x : X, ((f x : PrimeSpectrum R)).asIdeal = ⊥ → x ∈ W) :
    ∃ r : R, r ≠ 0 ∧ ∀ x : X, r ∉ ((f x : PrimeSpectrum R)).asIdeal → x ∈ W := by
  have : LocallyOfFinitePresentation f := LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian X := {}
  have hZ : Topology.IsConstructible ((W : Set X)ᶜ) := by
    refine Topology.IsConstructible.compl (IsRetrocompact.isConstructible W.2 ?_)
    exact fun U _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _
  have hc := f.isConstructible_image hZ
  obtain ⟨S, hS⟩ := PrimeSpectrum.exists_constructibleSetData_iff.2 hc.compl
  let η : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  have hη : η ∈ S.toSet := by
    rw [hS]
    rintro ⟨x, hx, hxη⟩
    exact hx (hW x (by rw [hxη]))
  obtain ⟨C, hC, hC'⟩ : ∃ C ∈ S, η ∈ C.toSet := by simpa [PrimeSpectrum.ConstructibleSetData.toSet] using hη
  refine ⟨C.f, fun h0 ↦ hC'.2 (by simp [h0]), fun x hx ↦ ?_⟩
  by_contra hxW
  have h1 : (f x : PrimeSpectrum R) ∈ S.toSet := by
    refine Set.mem_biUnion hC ⟨?_, fun hz ↦ hx (hz (Set.mem_singleton _))⟩
    rintro _ ⟨i, rfl⟩
    have : C.g i = 0 := by simpa [η] using hC'.1 ⟨i, rfl⟩
    simp [this]
  rw [hS] at h1
  exact h1 ⟨x, hxW, rfl⟩

theorem smoothOfRelativeDimension_of_locally {Y X Z : SmallScheme₄} (g : Y ⟶ X) [IsOpenImmersion g] (f : X ⟶ Z) (n : ℕ)
    (h : ∀ y : Y, ∃ V : X.Opens, g y ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f)) :
    SmoothOfRelativeDimension n (g ≫ f) := by
  choose V hV hs using h
  have := localSource n
  refine IsZariskiLocalAtSource.of_iSup_eq_top (fun y ↦ g ⁻¹ᵁ V y) ?_ fun y ↦ ?_
  · rw [eq_top_iff]
    exact fun y _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨y, hV y⟩
  · have e : (g ⁻¹ᵁ V y).ι ≫ g ≫ f = (g ∣_ V y) ≫ (V y).ι ≫ f := by
      rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
    rw [e]
    exact IsZariskiLocalAtSource.comp (hs y) _

theorem finish {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] {X X' : SmallScheme₄} (f : X ⟶ Sp R) (f' : X' ⟶ Sp R')
    (j' : X' ⟶ X) (n : ℕ) (r : R) (hr : IsUnit (algebraMap R R' r))
    (hp : IsPullback j' f' f (spm (algebraMap R R')))
    (h : ∀ x : X, r ∉ ((f x : PrimeSpectrum R)).asIdeal →
      ∃ V : X.Opens, x ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f)) :
    SmoothOfRelativeDimension n f' := by
  let U : X.Opens := f ⁻¹ᵁ (PrimeSpectrum.basicOpen r)
  have hU : SmoothOfRelativeDimension n (U.ι ≫ f) := smoothOfRelativeDimension_of_locally _ _ _ fun y ↦ h _ y.2
  have hj : Set.range j' ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    have e : f (j' x) = spm (algebraMap R R') (f' x) := by
      rw [← Scheme.Hom.comp_apply, hp.w, Scheme.Hom.comp_apply]
    change f (j' x) ∈ PrimeSpectrum.basicOpen r
    rw [e]
    exact fun hc ↦ (f' x : PrimeSpectrum R').isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
      (show algebraMap R R' r ∈ (f' x : PrimeSpectrum R').asIdeal from hc) hr)
  let j2 : X' ⟶ U := IsOpenImmersion.lift U.ι j' hj
  have w2 : j2 ≫ U.ι = j' := IsOpenImmersion.lift_fac _ _ _
  have sq : IsPullback j2 f' (U.ι ≫ f) (spm (algebraMap R R')) := by
    refine ⟨⟨by rw [← Category.assoc, w2, hp.w]⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ hp.lift (s.fst ≫ U.ι) s.snd (by simpa using s.condition)) ?_ ?_ ?_⟩⟩
    · intro s
      rw [← cancel_mono U.ι, Category.assoc, w2, hp.lift_fst]
    · intro s
      exact hp.lift_snd _ _ _
    · intro s m h1 h2
      apply hp.hom_ext
      · rw [hp.lift_fst, ← h1, Category.assoc, w2]
      · rw [hp.lift_snd, h2]
  have := smoothOfRelativeDimension_isStableUnderBaseChange.{0} n
  exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n) sq hU

theorem existsPt {X Y Z P : SmallScheme₄} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (hp : IsPullback a b f g)
    (x : X) (y : Y) (h : f x = g y) : ∃ z : P, a z = x ∧ b z = y := by
  obtain ⟨z, h1, h2⟩ := Scheme.Pullback.exists_preimage_pullback x y h
  refine ⟨hp.isoPullback.inv z, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, hp.isoPullback_inv_fst, h1]
  · rw [← Scheme.Hom.comp_apply, hp.isoPullback_inv_snd, h2]

theorem affineStep {R K A : Type} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K] [CommRing A]
    [Algebra R A] {X XK : SmallScheme₄} (f : X ⟶ Sp R) [LocallyOfFinitePresentation f] (fK : XK ⟶ Sp K) (j : XK ⟶ X)
    (hp : IsPullback j fK f (spm (algebraMap R K))) (n : ℕ) (hsm : SmoothOfRelativeDimension n fK)
    (i : Sp A ⟶ X) [IsOpenImmersion i] (hi : i ≫ f = spm (algebraMap R A)) (y : XK) (q : Sp A) (hq : i q = j y) :
    ∃ V : X.Opens, j y ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f) := by
  have := localSource n
  have hsq := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R K A)
  set lI : Sp (K ⊗[R] A) ⟶ Sp K := Spec.map (CommRingCat.ofHom (S := K ⊗[R] A) Algebra.TensorProduct.includeLeftRingHom) with hlI
  set rI : Sp (K ⊗[R] A) ⟶ Sp A := Spec.map (CommRingCat.ofHom (S := K ⊗[R] A) Algebra.TensorProduct.includeRight.toRingHom) with hrI
  have hw : (rI ≫ i) ≫ f = lI ≫ spm (algebraMap R K) := by
    rw [Category.assoc, hi]; exact hsq.w.symm
  let l : Sp (K ⊗[R] A) ⟶ XK := hp.lift (rI ≫ i) lI hw
  have hl1 : l ≫ j = rI ≫ i := hp.lift_fst _ _ _
  have hl2 : l ≫ fK = lI := hp.lift_snd _ _ _
  have s : IsPullback (l ≫ fK) rI (spm (algebraMap R K)) (i ≫ f) := by
    rw [hl2, hi]; exact hsq
  have LS : IsPullback l rI j i := IsPullback.of_right s hl1 hp.flip
  have : IsOpenImmersion l := MorphismProperty.of_isPullback (P := @IsOpenImmersion) LS.flip inferInstance
  have hsmL : SmoothOfRelativeDimension n lI := hl2 ▸ IsZariskiLocalAtSource.comp hsm l
  have hloc : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) (algebraMap K (K ⊗[R] A)) :=
    (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)).1 hsmL
  have hfp : Algebra.FinitePresentation R A := by
    have h1 : LocallyOfFinitePresentation (spm (algebraMap R A)) := hi ▸ inferInstance
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)] at h1
    exact (RingHom.finitePresentation_algebraMap).1 h1
  obtain ⟨z, hz1, hz2⟩ := existsPt LS y q hq.symm
  have hzp : (z : PrimeSpectrum (K ⊗[R] A)).asIdeal.IsPrime := PrimeSpectrum.isPrime _
  obtain ⟨a, ha, hs⟩ := MiddleDegreeVanishing.SG.SmoothnessSpreadAlgebra.existsAway (K := K) n (z : PrimeSpectrum (K ⊗[R] A)).asIdeal hloc
  let D := Localization.Away a
  have : IsOpenImmersion (spm (algebraMap A D)) := IsOpenImmersion.of_isLocalization a
  let i2 : Sp D ⟶ X := spm (algebraMap A D) ≫ i
  have e2 : i2 ≫ f = spm (algebraMap R D) := by
    simp only [i2, Category.assoc, hi]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have h2 : SmoothOfRelativeDimension n (i2 ≫ f) := by
    rw [e2, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).2 hs)
  refine ⟨i2.opensRange, ?_, ?_⟩
  · have hmem : (q : PrimeSpectrum A) ∈ PrimeSpectrum.basicOpen a := by
      rw [← hz2]
      exact fun hc ↦ ha hc
    have hr := PrimeSpectrum.localization_away_comap_range D a
    obtain ⟨Q, hQ⟩ : (q : PrimeSpectrum A) ∈ Set.range (PrimeSpectrum.comap (algebraMap A D)) := by
      rw [hr]; exact hmem
    have hQ' : spm (algebraMap A D) Q = q := hQ
    refine ⟨Q, (Scheme.Hom.comp_apply (spm (algebraMap A D)) i Q).trans ?_⟩
    rw [hQ', hq]
  · have e3 : i2.opensRange.ι = i2.isoOpensRange.inv ≫ i2 := by
      rw [Iso.eq_inv_comp, Scheme.Hom.isoOpensRange_hom_ι]
    rw [e3, Category.assoc]
    exact IsZariskiLocalAtSource.comp h2 _

theorem exists_smooth_open_nhd {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {X XK : SmallScheme₄} (f : X ⟶ Sp R) [LocallyOfFinitePresentation f] (fK : XK ⟶ Sp K) (j : XK ⟶ X)
    (hp : IsPullback j fK f (spm (algebraMap R K))) (n : ℕ) (hsm : SmoothOfRelativeDimension n fK) (x : X)
    (hx : ((f x : PrimeSpectrum R)).asIdeal = ⊥) :
    ∃ V : X.Opens, x ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f) := by
  let y₀ : PrimeSpectrum K := ⟨⊥, Ideal.isPrime_bot⟩
  have h0 : f x = spm (algebraMap R K) y₀ := by
    refine PrimeSpectrum.ext (hx.trans ?_)
    change ⊥ = Ideal.comap (algebraMap R K) ⊥
    rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).1 (IsFractionRing.injective R K)]
  obtain ⟨y, rfl, -⟩ := existsPt hp x y₀ h0
  obtain ⟨_, ⟨V₀, hV₀, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (j y)) isOpen_univ
  have hV₁ : IsAffineOpen V₀ := hV₀
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (hV₁.fromSpec ≫ f)
  let A : Type := Γ(X, V₀)
  let : Algebra R A := φ.hom.toAlgebra
  let i : Sp A ⟶ X := hV₁.fromSpec
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion hV₁.fromSpec)
  have hi : i ≫ f = spm (algebraMap R A) := hφ.symm
  obtain ⟨q, hq⟩ : j y ∈ Set.range hV₁.fromSpec := by
    rw [IsAffineOpen.range_fromSpec]; exact hxV
  exact affineStep f fK j hp n hsm i hi y q hq

end IwahoriModel.SG.SmoothSpreadGenericOpen

namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS

theorem smSpread : SmoothSpreadsGenericFibre := by
  intro R K _ _ _ _ _ _ n X XK f _ _ fK j hp hsm
  have : LocallyOfFinitePresentation f := LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance
  let W : X.Opens := sSup {V | SmoothOfRelativeDimension n (V.ι ≫ f)}
  have hW : ∀ x : X, x ∈ W → ∃ V : X.Opens, x ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f) := by
    intro x hx
    obtain ⟨V, hV, hxV⟩ := TopologicalSpace.Opens.mem_sSup.1 hx
    exact ⟨V, hxV, hV⟩
  obtain ⟨r, hr0, hr⟩ := SmoothSpreadGenericOpen.genericOpen f W fun x hx ↦ by
    obtain ⟨V, hxV, hV⟩ := SmoothSpreadGenericOpen.exists_smooth_open_nhd f fK j hp n hsm x hx
    exact TopologicalSpace.Opens.mem_sSup.2 ⟨V, hV, hxV⟩
  refine ⟨r, hr0, fun R' _ _ X' f' j' hu hp' ↦ ?_⟩
  exact SmoothSpreadGenericOpen.finish f f' j' n r hu hp' fun x hx ↦ hW x (hr x hx)

end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace IwahoriModel.SG.SmoothnessFieldDescent
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS

attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem existsAway {K L A : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
    [Algebra.Smooth L (L ⊗[K] A)] (n : ℕ) (p : Ideal (L ⊗[K] A)) [p.IsPrime]
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) (algebraMap L (L ⊗[K] A))) :
    ∃ a : A, (1 : L) ⊗ₜ[K] a ∉ p ∧ Algebra.IsStandardSmoothOfRelativeDimension n K (Localization.Away a) := by
  obtain ⟨s, hs, hP⟩ := h
  obtain ⟨t, hts, htp⟩ : ∃ t ∈ s, t ∉ p := by
    by_contra hc
    push Not at hc
    exact (inferInstance : p.IsPrime).ne_top (top_le_iff.1 (hs ▸ Ideal.span_le.2 hc))
  let C := Localization.Away t
  have hC : Algebra.IsStandardSmoothOfRelativeDimension n L C := by
    have := hP t hts
    rwa [← IsScalarTower.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap] at this
  have hA : Algebra.Smooth K A := .of_smooth_tensorProduct_of_faithfullyFlat L
  let q : Ideal A := p.comap (algebraMap A (L ⊗[K] A))
  have h3 : Algebra.IsSmoothAt K q := inferInstance
  obtain ⟨a, ha, hD⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth K q
  refine ⟨a, ha, ?_⟩
  let D := Localization.Away a
  obtain ⟨_, _, _, _, ⟨P⟩⟩ := hD
  have hm : Algebra.IsStandardSmoothOfRelativeDimension P.dimension K D := ⟨_, _, _, ‹_›, ⟨P, rfl⟩⟩
  let a' : L ⊗[K] A := (1 : L) ⊗ₜ[K] a
  let E := Localization.Away a'
  have hE : Algebra.IsStandardSmoothOfRelativeDimension P.dimension L E :=
    .of_algEquiv _ (IsLocalization.Away.tensorProductEquivTMulRight K L a D)
  have hn : n = P.dimension := MiddleDegreeVanishing.SG.SmoothnessSpreadAlgebra.rankMatch (K := L) (Cx := C) (Cy := E) t a' _ _ fun hc ↦
    (Ideal.IsPrime.mul_notMem inferInstance htp ha) (Ideal.IsPrime.mem_of_pow_mem inferInstance _
      (hc.choose_spec ▸ p.zero_mem))
  rw [hn]; exact hm

theorem affineStep {K L A : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
    {X XL : SmallScheme₄} (f : X ⟶ Sp K) (fL : XL ⟶ Sp L) (j : XL ⟶ X)
    (hp : IsPullback j fL f (spm (algebraMap K L))) (n : ℕ) (hsm : SmoothOfRelativeDimension n fL)
    (i : Sp A ⟶ X) [IsOpenImmersion i] (hi : i ≫ f = spm (algebraMap K A)) (y : XL) (q : Sp A) (hq : i q = j y) :
    ∃ V : X.Opens, j y ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f) := by
  have := SmoothSpreadGenericOpen.localSource n
  have hsq := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct K L A)
  set lI : Sp (L ⊗[K] A) ⟶ Sp L := Spec.map (CommRingCat.ofHom (S := L ⊗[K] A) Algebra.TensorProduct.includeLeftRingHom) with hlI
  set rI : Sp (L ⊗[K] A) ⟶ Sp A := Spec.map (CommRingCat.ofHom (S := L ⊗[K] A) Algebra.TensorProduct.includeRight.toRingHom) with hrI
  have hw : (rI ≫ i) ≫ f = lI ≫ spm (algebraMap K L) := by
    rw [Category.assoc, hi]; exact hsq.w.symm
  let l : Sp (L ⊗[K] A) ⟶ XL := hp.lift (rI ≫ i) lI hw
  have hl1 : l ≫ j = rI ≫ i := hp.lift_fst _ _ _
  have hl2 : l ≫ fL = lI := hp.lift_snd _ _ _
  have s : IsPullback (l ≫ fL) rI (spm (algebraMap K L)) (i ≫ f) := by
    rw [hl2, hi]; exact hsq
  have LS : IsPullback l rI j i := IsPullback.of_right s hl1 hp.flip
  have : IsOpenImmersion l := MorphismProperty.of_isPullback (P := @IsOpenImmersion) LS.flip inferInstance
  have hsmL : SmoothOfRelativeDimension n lI := hl2 ▸ IsZariskiLocalAtSource.comp hsm l
  have hloc : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) (algebraMap L (L ⊗[K] A)) :=
    (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)).1 hsmL
  have hS : Algebra.Smooth L (L ⊗[K] A) := by
    have h1 : Smooth lI := SmoothOfRelativeDimension.smooth n lI
    have h2 : RingHom.Smooth (algebraMap L (L ⊗[K] A)) := (HasRingHomProperty.Spec_iff (P := @Smooth)).1 h1
    exact (RingHom.smooth_algebraMap).1 h2
  obtain ⟨z, hz1, hz2⟩ := SmoothSpreadGenericOpen.existsPt LS y q hq.symm
  have hzp : (z : PrimeSpectrum (L ⊗[K] A)).asIdeal.IsPrime := PrimeSpectrum.isPrime _
  obtain ⟨a, ha, hs⟩ := existsAway (L := L) n (z : PrimeSpectrum (L ⊗[K] A)).asIdeal hloc
  let D := Localization.Away a
  have : IsOpenImmersion (spm (algebraMap A D)) := IsOpenImmersion.of_isLocalization a
  let i2 : Sp D ⟶ X := spm (algebraMap A D) ≫ i
  have e2 : i2 ≫ f = spm (algebraMap K D) := by
    simp only [i2, Category.assoc, hi]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have h2 : SmoothOfRelativeDimension n (i2 ≫ f) := by
    rw [e2, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).2 hs)
  refine ⟨i2.opensRange, ?_, ?_⟩
  · have hmem : (q : PrimeSpectrum A) ∈ PrimeSpectrum.basicOpen a := by
      rw [← hz2]
      exact fun hc ↦ ha hc
    have hr := PrimeSpectrum.localization_away_comap_range D a
    obtain ⟨Q, hQ⟩ : (q : PrimeSpectrum A) ∈ Set.range (PrimeSpectrum.comap (algebraMap A D)) := by
      rw [hr]; exact hmem
    have hQ' : spm (algebraMap A D) Q = q := hQ
    refine ⟨Q, (Scheme.Hom.comp_apply (spm (algebraMap A D)) i Q).trans ?_⟩
    rw [hQ', hq]
  · have e3 : i2.opensRange.ι = i2.isoOpensRange.inv ≫ i2 := by
      rw [Iso.eq_inv_comp, Scheme.Hom.isoOpensRange_hom_ι]
    rw [e3, Category.assoc]
    exact IsZariskiLocalAtSource.comp h2 _

theorem exists_smooth_open_nhd {K L : Type} [Field K] [Field L] [Algebra K L] {X XL : SmallScheme₄} (f : X ⟶ Sp K) (fL : XL ⟶ Sp L)
    (j : XL ⟶ X) (hp : IsPullback j fL f (spm (algebraMap K L))) (n : ℕ)
    (hsm : SmoothOfRelativeDimension n fL) (x : X) :
    ∃ V : X.Opens, x ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f) := by
  let y₀ : PrimeSpectrum L := ⟨⊥, Ideal.isPrime_bot⟩
  have h0 : f x = spm (algebraMap K L) y₀ := Subsingleton.elim (α := PrimeSpectrum K) _ _
  obtain ⟨y, rfl, -⟩ := SmoothSpreadGenericOpen.existsPt hp x y₀ h0
  obtain ⟨_, ⟨V₀, hV₀, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (j y)) isOpen_univ
  have hV₁ : IsAffineOpen V₀ := hV₀
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (hV₁.fromSpec ≫ f)
  let A : Type := Γ(X, V₀)
  let : Algebra K A := φ.hom.toAlgebra
  let i : Sp A ⟶ X := hV₁.fromSpec
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion hV₁.fromSpec)
  have hi : i ≫ f = spm (algebraMap K A) := hφ.symm
  obtain ⟨q, hq⟩ : j y ∈ Set.range hV₁.fromSpec := by
    rw [IsAffineOpen.range_fromSpec]; exact hxV
  exact affineStep f fL j hp n hsm i hi y q hq

end IwahoriModel.SG.SmoothnessFieldDescent

namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS

theorem smDesc : SmoothDescendsField := by
  intro K L _ _ _ n X XL f fL j hp _ hsm
  have := SmoothSpreadGenericOpen.smoothOfRelativeDimension_of_locally (𝟙 X) f n fun x ↦ SmoothnessFieldDescent.exists_smooth_open_nhd f fL j hp n hsm x
  simpa using this

end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]

namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS

theorem main_goodIso : GoodIso := good_reduction_of_isogenous (object_extension_of_objectBaseChange Done.object_baseChange_holds)

theorem main_desc : _root_.UnitaryShimuraModels.HeckeMaps.Desc := _root_.UnitaryShimuraModels.HeckeMaps.desc_of_glue glue_holds₂

theorem main_heckeFullWithoutProperTarget : HeckeFullWithoutProperTarget :=
  heckeFullLevelNonProper_holds bcEx_holds bcHom_holds isogOf_holds factor_holds Done.object_baseChange_holds Done.relCalc Done.act Done.entry
    Done.levelStructureCalculus_holds Done.shEx main_goodIso

theorem main_isogPts : IsogPts :=
  isogenyOnPoints_holds bcEx_holds bcHom_holds isogOf_holds factor_holds Done.object_baseChange_holds Done.relCalc Done.act Done.entry
    Done.levelStructureCalculus_holds main_desc rigid_holds₂ Done.shEx Done.etFor

theorem main_heckeMapsOverField : HeckeMapsOverField :=
  heckeMapsOverField_holds main_heckeFullWithoutProperTarget main_isogPts Done.etFor etTrick_holds glue_holds₂ Done.relCalc Done.act
    Done.entry Done.levelStructureCalculus_holds Done.shEx main_desc

theorem main_flatCorrValuativeProper : FlatCorrValuativeProper := flatCorrValuativeProper_of_compactification MiddleDegreeVanishing.HeckeCorrespondence.propCrit UniformisedCompactification.cmpAll

theorem main_heckeClosureQuasiFinite : HeckeClosureQuasiFinite :=
  heckeClosureQuasiFinite_holds bcEx_holds bcHom_holds isogOf_holds factor_holds Done.object_baseChange_holds Done.relCalc Done.act Done.entry
    Done.levelStructureCalculus_holds Done.shEx clos_holds etale_forget_level_holds main_goodIso

theorem main_heckeMapsOverDedekind (hExt : HeckeExtensionOverDedekind) : HeckeMapsOverDedekind :=
  heckeMapsOverDedekind_holds main_heckeMapsOverField Done.shEx clos_holds graphClosed_holds main_flatCorrValuativeProper main_heckeClosureQuasiFinite hExt

theorem main_heckeR (hExt : HeckeExtensionOverDedekind) : HeckeR := heckeMaps_of_field_of_dedekind main_heckeMapsOverField (main_heckeMapsOverDedekind hExt)

theorem main_heckeCompR : HeckeCompR :=
  heckeMap_comp_dedekindDomain clos_holds Done.levelStructureCalculus_holds Done.entry Done.relCalc

theorem main_corEx (hExt : HeckeExtensionOverDedekind) (hTG : ThetaGlob) : CorEx :=
  correspondence_existence_holds (main_heckeR hExt) (galoisAction_of_heckeMaps (main_heckeR hExt) main_heckeCompR)
    Done.object_baseChange_holds hTG heckeMapSurjective_holds main_heckeCompR levFin_holds

theorem main_hasse :
    HasseIsog ∧ HasseVal ∧ HasseOrd ∧ HodgeLineBundleExists ∧ SmoothSpreadsGenericFibre ∧ SmoothDescendsField ∧ GoodIso :=
  ⟨hasse_isogeny_holds, hasseVal_of_hasseIsog hasse_isogeny_holds Done.object_baseChange_holds, hasseOrd_loc,
    hodgeLineBundleExists_of_objBC Done.shEx Done.object_baseChange_holds, smSpread, smDesc, main_goodIso⟩

end IwahoriModel.SG

end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace ComplexFibreSmooth
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D}
theorem trSh {R : Type} [CommRing R] {s s' : 𝓞 k →+* R} (h : s = s') (P : ∀ t : 𝓞 k →+* R, Sh i t → Prop)
    (S : Sh i s) (hP : P s S) : ∃ S' : Sh i s', P s' S' := by
  subst h; exact ⟨S, hP⟩
theorem specMap_comp_specMap₅ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (a : A →+* B) (b : B →+* C) :
    spm b ≫ spm a = spm (b.comp a) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
theorem sh_fin {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) :
    LocallyOfFiniteType S.f ∧ QuasiCompact S.f ∧ IsSeparated S.f := by
  have := S.cl
  have h := ShimuraModelExistence.qproj_closedImmersion_comp S.c S.π S.qp
  exact ⟨(HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj h).1, AffineOrdinaryLocusAux.quasiCompact_of_qProj h, (HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj h).2⟩

theorem exists_generic_and_complex_fibre (hShE : ShEx) (hF : ShField) {R : Type} [CommRing R] [IsDedekindDomain R] [CharZero R]
    {s₀ : 𝓞 k →+* R} (hs : Function.Injective s₀) (hok : i.Ok s₀) (S : Sh i s₀) (χ : R →+* ℂ)
    (hχ : Function.Injective χ) :
    ∃ (SK : Sh i ((algebraMap R (FractionRing R)).comp s₀)) (jK : SK.X ⟶ S.X) (SC : Sh i (χ.comp s₀))
      (jCK : SC.X ⟶ SK.X) (jM : SC.M ⟶ S.M) (σK : FractionRing R →+* ℂ),
      σK.comp (algebraMap R (FractionRing R)) = χ ∧
      IsPullback jK SK.f S.f (spm (algebraMap R (FractionRing R))) ∧ IsPullback jCK SC.f SK.f (spm σK) ∧
      IsPullback (jCK ≫ jK) SC.f S.f (spm χ) ∧ (jCK ≫ jK) ≫ S.c = SC.c ≫ jM ∧
      ∀ (T : Type) [CommRing T] (s : ℂ →+* T) (u : NaiveModuliObject i T), SC.pt s u ≫ jM = S.pt (s.comp χ) u := by
  obtain ⟨SK, jMK, jK, pK, cK, ptK⟩ := ((hShE k D i R s₀ hs hok).2 S).1 (FractionRing R) (nonZeroDivisors R)
  let σK : FractionRing R →+* ℂ := IsFractionRing.lift hχ
  have hσ : σK.comp (algebraMap R (FractionRing R)) = χ := IsLocalization.lift_comp _
  have hinj : Function.Injective ((algebraMap R (FractionRing R)).comp s₀) :=
    (IsFractionRing.injective R (FractionRing R)).comp hs
  obtain ⟨SC, jMC, jCK, pC, cC, ptC, -⟩ := hF k D i (FractionRing R) ℂ σK _ SK hinj
  have he : σK.comp ((algebraMap R (FractionRing R)).comp s₀) = χ.comp s₀ := by
    rw [← RingHom.comp_assoc, hσ]
  obtain ⟨SC', jCK', jM', h1, h2, h3, h4⟩ := trSh he (fun t (S' : Sh i t) => ∃ (j : S'.X ⟶ SK.X) (jM : S'.M ⟶ S.M),
      IsPullback j S'.f SK.f (spm σK) ∧ IsPullback (j ≫ jK) S'.f S.f (spm χ) ∧ (j ≫ jK) ≫ S.c = S'.c ≫ jM ∧
      ∀ (T : Type) [CommRing T] (s : ℂ →+* T) (u : NaiveModuliObject i T), S'.pt s u ≫ jM = S.pt (s.comp χ) u) SC
    ⟨jCK, jMC ≫ jMK, pC, by rw [← hσ, ← specMap_comp_specMap₅]; exact pC.paste_horiz pK,
      by rw [Category.assoc, cK, ← Category.assoc, cC, Category.assoc],
      fun T _ s u => by rw [← Category.assoc, ptC, ptK, ← hσ, RingHom.comp_assoc]⟩
  exact ⟨SK, jK, SC', jCK', jM', σK, hσ, pK, h1, h2, h3, h4⟩

theorem smooth_gen (hShE : ShEx) (hF : ShField) {R : Type} [CommRing R] [IsDedekindDomain R] [CharZero R]
    {s₀ : 𝓞 k →+* R} (hs : Function.Injective s₀) (hok : i.Ok s₀) (S : Sh i s₀) (χ : R →+* ℂ)
    (hχ : Function.Injective χ) (d : ℕ) (hSm : ∀ SC : Sh i (χ.comp s₀), SmoothOfRelativeDimension d SC.f) :
    ∃ r : R, r ≠ 0 ∧ ∀ (R' : Type) [CommRing R'] [Algebra R R'] (X' : SmallScheme₄) (f' : X' ⟶ Sp R') (j' : X' ⟶ S.X),
      IsUnit (algebraMap R R' r) → IsPullback j' f' S.f (spm (algebraMap R R')) → SmoothOfRelativeDimension d f' := by
  obtain ⟨SK, jK, SC, jCK, -, σK, -, pK, h1, -⟩ := exists_generic_and_complex_fibre hShE hF hs hok S χ hχ
  letI : Algebra (FractionRing R) ℂ := σK.toAlgebra
  have lK := (sh_fin SK).1
  have sK := smDesc (FractionRing R) ℂ d SK.X SC.X SK.f SC.f jCK h1 lK (hSm SC)
  have l := (sh_fin S).1
  have q := (sh_fin S).2.1
  exact smSpread R (FractionRing R) d S.X SK.X S.f SK.f jK pK sK
end ComplexFibreSmooth
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Matrix
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
def LatAt {F : Type} [Field F] [NumberField F] [IsCMField F] (c : IwahoriModel.UnitaryPELSetting F) (p q n : ℕ) (hq : 5 ≤ q)
    (hn : 4 * Rank.r + 10 ≤ n) : Prop := ∀ x : IwahoriModel.GUa F,
  ∃ Λ : Submodule (𝓞 F) (UnitaryLift.EvenUnitaryIndex Rank.r → F), (Λ : Set (UnitaryLift.EvenUnitaryIndex Rank.r → F)) = IwahoriModel.rationalLatticeSet c x ∧ Λ.FG ∧
    Submodule.span F (Λ : Set (UnitaryLift.EvenUnitaryIndex Rank.r → F)) = ⊤ ∧ UnitaryCusps.UniAt Λ q ∧
    ∀ (a : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) (r : ℕ), UnitaryCusps.IsUni a →
      (∀ v ∈ Λ, q ^ r • (a.val *ᵥ v) ∈ Λ ∧ q ^ r • ((a⁻¹ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F).val *ᵥ v) ∈ Λ) →
      ∃ (δ : c.D.G) (M M₁ M₂ e : ℕ) (h₁ : 0 < M₁) (h₂ : 0 < M₂), (c.eG δ).1 = (x.1)⁻¹ * IwahoriModel.rationalToAdelicGL₂ a⁻¹ * x.1 ∧
        0 < M ∧ M * M₁ * M₂ ∣ n ^ e ∧ (∀ y ∈ c.D.Λ, M • δ • y ∈ c.D.Λ ∧ M • δ⁻¹ • y ∈ c.D.Λ) ∧
        ((principalLevel₃ c.D n q (by omega) (by omega)).full M₁ h₁).K ≤ (principalLevel₃ c.D n q (by omega) (by omega)).K ∧
        ((principalLevel₃ c.D n q (by omega) (by omega)).full M₂ h₂).K ≤ ((principalLevel₃ c.D n q (by omega) (by omega)).full M₁ h₁).K ∧
        (∀ a ∈ (principalLevel₃ c.D n q (by omega) (by omega)).K, ∀ b ∈ ((principalLevel₃ c.D n q (by omega) (by omega)).full M₁ h₁).K,
          a * b * a⁻¹ ∈ ((principalLevel₃ c.D n q (by omega) (by omega)).full M₁ h₁).K) ∧
        (∀ a ∈ (principalLevel₃ c.D n q (by omega) (by omega)).K, ∀ b ∈ ((principalLevel₃ c.D n q (by omega) (by omega)).full M₂ h₂).K,
          a * b * a⁻¹ ∈ ((principalLevel₃ c.D n q (by omega) (by omega)).full M₂ h₂).K) ∧
        (∀ a ∈ ((principalLevel₃ c.D n q (by omega) (by omega)).full M₁ h₁).K, δ⁻¹ * a * δ ∈ (principalLevel₃ c.D n q (by omega) (by omega)).K) ∧
        (∀ a ∈ ((principalLevel₃ c.D n q (by omega) (by omega)).full M₂ h₂).K,
          δ * a * δ⁻¹ ∈ ((principalLevel₃ c.D n q (by omega) (by omega)).full M₁ h₁).K) ∧
        ∀ (Δ : Type) [Group Δ] [Finite Δ] (π : (principalLevel₃ c.D n q (by omega) (by omega)).K →* Δ),
          Function.Surjective π → (∀ a, π a = 1 ↔ a.1 ∈ ((principalLevel₃ c.D n q (by omega) (by omega)).full M₂ h₂).K) →
          ¬ p ∣ Nat.card Δ
def LatLev : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : IwahoriModel.UnitaryPELSetting F) (p : ℕ), UnitaryLift.Unr F →
  p.Prime → ∃ (q : ℕ) (hq : 5 ≤ q), q.Prime ∧ q ≠ p ∧ ∀ (n : ℕ) (hn : 4 * Rank.r + 10 ≤ n), q ∣ n → LatAt c p q n hq hn
def ThetaHasseCompatible {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R]
    {s₀ : 𝓞 k →+* R} {S : Sh i s₀} {ω : Coc S.X} (o : HodgeBundleLieFrames S ω) {l : ℕ} (cor : UniformisedCompactification.Cor l S.f ω) : Prop :=
  ∀ (ℓ : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (ρ : R →+* κ) (Z : SmallScheme₄) (h : Z ⟶ Sp κ) (b : Z ⟶ S.X)
    (s : ∀ a, Γ(Z, b ⁻¹ᵁ ω.U a)), ℓ.Prime → (ℓ : κ) = 0 → ¬ ℓ ∣ l → IsPullback b h S.f (spm ρ) →
    ω.Sec b (ℓ - 1) s → (∀ (T : Type) [CommRing T] (z : Sp T ⟶ Z) (a : ω.I) (ha : ⊤ ≤ z ⁻¹ᵁ (b ⁻¹ᵁ ω.U a))
      (φ : Γ(S.X, ω.U a) →+* T) (v : NaiveModuliObject i T) (e : v.X.Lie) (gv : v.X.A ⟶ (o.u a).X.A)
      (bs : Module.Basis (Fin D.g) T e.V) (M : Matrix (Fin D.g) (Fin D.g) T), z ≫ b = spm φ ≫ (ω.aff a).fromSpec →
      (o.u a).IsNaiveObjectBaseChange φ v gv → IsTangentBaseChange φ (o.d a) e gv (o.f a) bs → IsHasseMatrix ℓ v.X e bs M → evalAt _ _ ha (s a) = M.det) →
    cor.Compat h b (ℓ - 1) s
def FamEx : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : IwahoriModel.UnitaryPELSetting F) (p q n : ℕ) (hq : 5 ≤ q)
  (hn : 4 * Rank.r + 10 ≤ n) (R : Type) [CommRing R] [IsDedekindDomain R] [CharZero R] [Algebra R ℂ] (s₀ : 𝓞 c.k →+* R)
  (S : Sh (principalLevel₃ c.D n q (by omega) (by omega)) s₀) (ω : Coc S.X) (o : HodgeBundleLieFrames S ω) (XC : SmallScheme₄) (fC : XC ⟶ Sp ℂ)
  (b : XC ⟶ S.X) (u : UnitaryCusps.Unif F fC ω b) (xj : u.J → IwahoriModel.GUa F) (ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r),
  UnitaryLift.Unr F → p.Prime → q.Prime → q ≠ p → q ∣ n → Function.Injective s₀ → Function.Injective (algebraMap R ℂ) →
  (algebraMap R ℂ).comp s₀ = c.sC → (principalLevel₃ c.D n q (by omega) (by omega)).Ok s₀ → IsUnit (n : R) → Smooth S.f →
  IsPullback b fC S.f (spm (algebraMap R ℂ)) → IwahoriModel.IsReps c (principalLevel₃ c.D n q (by omega) (by omega)) xj →
  (∀ j Z, UnitaryCusps.IsNeg Z → IwahoriModel.IsUniformisedPoint c S (algebraMap R ℂ) Z (xj j) (u.π j Z ≫ b)) →
  (∀ j (γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F), γ ∈ u.Γ j ↔ γ ∈ IwahoriModel.GUq F ∧
    ∃ k ∈ IwahoriModel.Kof c (principalLevel₃ c.D n q (by omega) (by omega)), IwahoriModel.rationalToAdelicGL₂ γ * (xj j).1 = (xj j).1 * k.1) →
  (∀ a j Z, UnitaryCusps.IsNeg Z → IwahoriModel.PhiAt c ε o a (u.π j Z ≫ b) Z (xj j) (u.φ a j Z)) →
  (∀ a j Z, UnitaryCusps.IsNeg Z → ¬ (⊤ ≤ (u.π j Z ≫ b) ⁻¹ᵁ ω.U a) → u.φ a j Z = 0) →
  LatAt c p q n hq hn →
  ∃ (𝒞 : Type) (cf : 𝒞 → UniformisedCompactification.Cor p S.f ω),
    (∀ (j : u.J) (g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) (one : Fin Rank.r) (T₀ : ℕ), UnitaryCusps.IsUni g → ∃ (g' : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) (T : ℕ) (x : 𝒞),
      UnitaryCusps.IsUni g' ∧ UnitaryCusps.cuspSubspace g' one = UnitaryCusps.cuspSubspace g one ∧ T₀ ≤ T ∧ (cf x).AdaptedR u j g' one T) ∧
    ∀ x, ThetaHasseCompatible o (cf x)
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace SmoothStageTransfer
open LocalizationAwayDedekind ComplexFibreSmooth
theorem model_smoothOfRelativeDimension (hSmU : IwahoriModel.SmU) {F : Type} [Field F] [NumberField F] [IsCMField F] (hU : UnitaryLift.Unr F) (c : IwahoriModel.UnitaryPELSetting F)
    (i : Lev c.D) {s : 𝓞 c.k →+* ℂ} (h : s = c.sC) (S : Sh i s) : SmoothOfRelativeDimension (UnitaryCusps.unitaryDomainDim F) S.f := by
  subst h; exact hSmU F c i S hU
theorem unit_dvd {R : Type} [CommRing R] {n q : ℕ} (hn : IsUnit (n : R)) (h : q ∣ n) : IsUnit (q : R) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast h) hn

theorem stage (hSmU : IwahoriModel.SmU) (hF : ShField) {F : Type} [Field F] [NumberField F] [IsCMField F] (hU : UnitaryLift.Unr F)
    (c : IwahoriModel.UnitaryPELSetting F) (sQ : 𝓞 c.k →+* AlgebraicClosure ℚ) (σ : AlgebraicClosure ℚ →+* ℂ) (hσ : σ.comp sQ = c.sC)
    (i : Lev c.D) (htn : i.t ∣ i.n) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDedekindDomain R) (_ : CharZero R) (ψ : R →+* AlgebraicClosure ℚ)
      (s₀ : 𝓞 c.k →+* R) (S : Sh i s₀), Function.Injective ψ ∧ ψ.comp s₀ = sQ ∧ Algebra.FiniteType ℤ R ∧ i.Ok s₀ ∧
      Function.Injective s₀ ∧ IsUnit (i.n : R) ∧ SmoothOfRelativeDimension (UnitaryCusps.unitaryDomainDim F) S.f ∧
      ∃ (SC : Sh i ((σ.comp ψ).comp s₀)) (jM : SC.M ⟶ S.M) (j : SC.X ⟶ S.X),
        IsPullback j SC.f S.f (spm (σ.comp ψ)) ∧ j ≫ S.c = SC.c ≫ jM ∧
        ∀ (T : Type) [CommRing T] (s : ℂ →+* T) (u : NaiveModuliObject i T), SC.pt s u ≫ jM = S.pt (s.comp (σ.comp ψ)) u := by
  have hsQ : Function.Injective sQ := by
    have h : Function.Injective (σ.comp sQ) := by rw [hσ]; exact c.sC_inj
    exact Function.Injective.of_comp (f := σ) h
  have hn0 : (i.n : 𝓞 c.k) ≠ 0 := Nat.cast_ne_zero.2 (by have := i.hn; omega)
  have hN : (i.n : 𝓞 c.k) * c.D.dis ≠ 0 := mul_ne_zero hn0 (HeckeLevelMaps.discriminant_ne_zero₂ c.D)
  generalize hNe : (i.n : 𝓞 c.k) * c.D.dis = N at hN
  have d₁ := away_dedekind hN
  have e₁ := awayLift_comp sQ hsQ hN
  have hψ₁ := awayLift_inj sQ hsQ hN
  generalize awayLift sQ hsQ hN = ψ₁ at e₁ hψ₁
  have z₁ : CharZero (Localization.Away N) := ψ₁.charZero
  have hs₁ : Function.Injective (algebraMap (𝓞 c.k) (Localization.Away N)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hN)
  have uN : IsUnit (algebraMap (𝓞 c.k) (Localization.Away N) N) := IsLocalization.Away.algebraMap_isUnit N
  have hmul : algebraMap (𝓞 c.k) (Localization.Away N) N =
      algebraMap (𝓞 c.k) (Localization.Away N) (i.n : 𝓞 c.k) * algebraMap (𝓞 c.k) (Localization.Away N) c.D.dis := by
    rw [← map_mul, hNe]
  rw [hmul] at uN
  have un : IsUnit (i.n : Localization.Away N) := by
    have := isUnit_of_mul_isUnit_left uN
    rwa [map_natCast] at this
  have ud := isUnit_of_mul_isUnit_right uN
  have ok₁ : i.Ok (algebraMap (𝓞 c.k) (Localization.Away N)) := ⟨un, unit_dvd un htn, ud⟩
  obtain ⟨⟨S₁⟩, hS₁⟩ := Done.shEx c.k c.D i _ _ hs₁ ok₁
  have hχ₁ : Function.Injective (σ.comp ψ₁) := σ.injective.comp hψ₁
  have hχs : (σ.comp ψ₁).comp (algebraMap (𝓞 c.k) (Localization.Away N)) = c.sC := by
    rw [RingHom.comp_assoc, e₁, hσ]
  obtain ⟨r₁, hr₁, spread⟩ := smooth_gen Done.shEx hF hs₁ ok₁ S₁ (σ.comp ψ₁) hχ₁ (UnitaryCusps.unitaryDomainDim F)
    (fun SC => model_smoothOfRelativeDimension hSmU hU c i hχs SC)
  have d₂ := away_dedekind hr₁
  have e₂ := awayLift_comp ψ₁ hψ₁ hr₁
  have hψ₂ := awayLift_inj ψ₁ hψ₁ hr₁
  generalize awayLift ψ₁ hψ₁ hr₁ = ψ₂ at e₂ hψ₂
  have z₂ : CharZero (Localization.Away r₁) := ψ₂.charZero
  have hs₂ : Function.Injective ((algebraMap _ (Localization.Away r₁)).comp
      (algebraMap (𝓞 c.k) (Localization.Away N))) := by
    rw [RingHom.coe_comp]
    exact (IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hr₁)).comp hs₁
  have un₂ : IsUnit (i.n : Localization.Away r₁) := by
    have := un.map (algebraMap _ (Localization.Away r₁))
    rwa [map_natCast] at this
  have ok₂ : i.Ok ((algebraMap _ (Localization.Away r₁)).comp (algebraMap (𝓞 c.k) (Localization.Away N))) :=
    ⟨un₂, unit_dvd un₂ htn, ud.map (algebraMap _ (Localization.Away r₁))⟩
  obtain ⟨S₂, -, j, pb, -, -⟩ := (hS₁ S₁).1 (Localization.Away r₁) (Submonoid.powers r₁)
  have sm := spread (Localization.Away r₁) S₂.X S₂.f j (IsLocalization.Away.algebraMap_isUnit r₁) pb
  obtain ⟨SK, jK, SC, jCK, jMC, σK, -, -, -, h3, h4, h5⟩ := exists_generic_and_complex_fibre Done.shEx hF hs₂ ok₂ S₂ (σ.comp ψ₂) (σ.injective.comp hψ₂)
  have f₁ := away_fintype (A := 𝓞 c.k) N inferInstance
  refine ⟨Localization.Away r₁, inferInstance, d₂, z₂, ψ₂, _, S₂, hψ₂, ?_, away_fintype r₁ f₁, ok₂, hs₂, un₂, sm,
    SC, jMC, jCK ≫ jK, h3, h4, h5⟩
  rw [← RingHom.comp_assoc, e₂, e₁]
end SmoothStageTransfer
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open CategoryTheory.Limits
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace IwahoriModel
namespace SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace SmoothSourceUnits
theorem unit_of_dvd {R : Type} [CommRing R] {n m e : ℕ} (hn : IsUnit (n : R)) (h : m ∣ n ^ e) : IsUnit (m : R) := by
  have h1 : (m : R) ∣ ((n ^ e : ℕ) : R) := Nat.cast_dvd_cast h
  rw [Nat.cast_pow] at h1
  exact isUnit_of_dvd_unit h1 (hn.pow e)
theorem smooth_src {X Y Z : SmallScheme₄} (f : X ⟶ Y) (g : Y ⟶ Z) [Etale f] [Smooth g] : Smooth (f ≫ g) := by
  have : Smooth f := inferInstance
  infer_instance
end SmoothSourceUnits
open SmoothSourceUnits in
theorem famEx_of (hC : CorEx) (hA : IwahoriModel.AdaptU) (hE : EtForR) : FamEx := by
  intro F _ _ _ c p q n hq hn R _ _ _ _ s₀ S ω o XC fC b u xj ε hU hp hqp hqne hqn hs₀ hψ hsC hok hnu hsm hpb hR hpt hΓ
    hφ hφ0 hLat
  have hm1 : IsUnit (((principalLevel₃ c.D n q (by omega) (by omega)).m : ℕ) : R) := by
    show IsUnit ((1 : ℕ) : R)
    simp
  have key : ∀ x : {x : u.J × GL (UnitaryLift.EvenUnitaryIndex Rank.r) F × Fin Rank.r × ℕ // UnitaryCusps.IsUni x.2.1}, ∃ cor : UniformisedCompactification.Cor p S.f ω,
      (∃ (g' : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) (T : ℕ), UnitaryCusps.IsUni g' ∧ UnitaryCusps.cuspSubspace g' x.1.2.2.1 = UnitaryCusps.cuspSubspace x.1.2.1 x.1.2.2.1 ∧
        x.1.2.2.2 ≤ T ∧ cor.AdaptedR u x.1.1 g' x.1.2.2.1 T) ∧ ThetaHasseCompatible o cor := by
    rintro ⟨⟨j, g, one, T₀⟩, hg⟩
    obtain ⟨Λ, hΛ, hfg, hsp, huni, hb⟩ := hLat (xj j)
    obtain ⟨g', a, r, hg', ha, hcw, hT, hal, hmv, hct⟩ :=
      UnitaryCusps.adaptBasis F Λ q g one T₀ hfg hsp hqp (by omega) huni hg
    obtain ⟨δ, M, M₁, M₂, e, h₁, h₂, hδ, hM, hdv, hmvδ, hK1, hK2, hn1, hn2, hc1, hc2, hcard⟩ := hb a r ha hmv
    have hu0 : IsUnit (M : R) := unit_of_dvd hnu ((Dvd.intro _ rfl).trans ((Dvd.intro _ rfl).trans hdv))
    have hu1 : IsUnit (M₁ : R) := unit_of_dvd hnu ((Dvd.intro_left _ rfl).trans ((Dvd.intro _ rfl).trans hdv))
    have hu2 : IsUnit (M₂ : R) := unit_of_dvd hnu ((Dvd.intro_left _ rfl).trans hdv)
    have hm1' : IsUnit ((((principalLevel₃ c.D n q (by omega) (by omega)).full M₁ h₁).m : ℕ) : R) := by
      show IsUnit (((1 * M₁ : ℕ)) : R)
      simpa using hu1
    have hm2' : IsUnit ((((principalLevel₃ c.D n q (by omega) (by omega)).full M₂ h₂).m : ℕ) : R) := by
      show IsUnit (((1 * M₂ : ℕ)) : R)
      simpa using hu2
    have hok' : ((principalLevel₃ c.D n q (by omega) (by omega)).full M₁ h₁).Ok s₀ := hok
    have hfullLevelValid : ((principalLevel₃ c.D n q (by omega) (by omega)).full M₂ h₂).Ok s₀ := hok
    obtain ⟨S'⟩ := (IwahoriModel.SG.Done.shEx c.k c.D _ R s₀ hs₀ hok').1
    obtain ⟨S''⟩ := (IwahoriModel.SG.Done.shEx c.k c.D _ R s₀ hs₀ hfullLevelValid).1
    have hsm' : Smooth S'.f := by
      obtain ⟨f, -, _, -, hf⟩ := hE c.k c.D _ M₁ h₁ R s₀ S S' hs₀ hok hm1 hu1 hsm
      rw [← hf.1]
      exact smooth_src f S.f
    have hsm'' : Smooth S''.f := by
      obtain ⟨f, -, _, -, hf⟩ := hE c.k c.D _ M₂ h₂ R s₀ S S'' hs₀ hok hm1 hu2 hsm
      rw [← hf.1]
      exact smooth_src f S.f
    obtain ⟨cor, e', π, hk1, hk2, hπ, hker, hσ, hΔ', hθ, hθr, hcomp⟩ := hC c.k c.D _ _ _ δ R s₀ S S' S'' ω o p hs₀ hok hok'
      hfullLevelValid hm1 hm1' hm2' hK1 hK2 hn1 hn2 hc1 hc2 ⟨M, hM, hu0, hmvδ⟩ hsm hsm' hsm'' hcard
    refine ⟨cor, ⟨g', q ^ r, hg', hcw, hT, ?_⟩, fun ℓ κ _ _ ρ Z h b' s => hcomp ℓ κ ρ Z h b' s⟩
    refine hA F c _ _ R s₀ S S' ω o p cor e' π δ XC fC b u xj j g' a one (q ^ r) ε hU hs₀ hψ hsC hok hok' hn hn rfl hpb hR
      hpt hΓ hφ hφ0 hK1 hc1 hk1 hk2 hπ hker hσ hΔ' hθ hθr ha hal hδ ?_
    intro γ hγ hst
    obtain ⟨hγq, k, hk, ek⟩ := (hΓ j γ).1 hγ
    have hγu : UnitaryCusps.IsUni γ := AdelicLatticeRationalPoints.uni_core hγq hk ek
    have hcong : ∀ v ∈ Λ, ∃ v' ∈ Λ, γ.val *ᵥ v - v = n • v' := fun v hv => by
      obtain ⟨y', hy', e⟩ := AdelicLatticeRationalPoints.lev_core (i := principalLevel₃ c.D n q (by omega) (by omega)) rfl (by show 0 < n; omega) hk ek
        (show v ∈ IwahoriModel.rationalLatticeSet c (xj j) by rw [← hΛ]; exact hv)
      exact ⟨y', by rw [← SetLike.mem_coe, hΛ]; exact hy', e⟩
    have hst' : ∀ v, γ.val *ᵥ v ∈ UnitaryCusps.cuspSubspace g one ↔ v ∈ UnitaryCusps.cuspSubspace g one := by rwa [← hcw]
    have hc := hct n γ hγu hst' hcong
    have hau : UnitaryCusps.IsUni (a * γ * a⁻¹) := UnitaryCusps.LocalisedAdaptedBasis.uni_mul (UnitaryCusps.LocalisedAdaptedBasis.uni_mul ha hγu) (UnitaryCusps.LocalisedAdaptedBasis.uni_inv ha)
    obtain ⟨-, k', hk', e'⟩ := AdelicLatticeRationalPoints.cong_core (x := xj j) (i := principalLevel₃ c.D n q (by omega) (by omega)) rfl
      (by show 0 < n; omega) hau (fun y hy => by
        obtain ⟨v', hv', e⟩ := hc y (by rw [← SetLike.mem_coe, hΛ]; exact hy)
        exact ⟨v', by rw [← hΛ]; exact hv', e⟩)
    exact ⟨k', hk', e'⟩
  choose cf hcf using key
  refine ⟨_, cf, fun j g one T₀ hg => ?_, fun x => (hcf x).2⟩
  obtain ⟨g', T, h1, h2, h3, h4⟩ := (hcf ⟨⟨j, g, one, T₀⟩, hg⟩).1
  exact ⟨g', T, ⟨⟨j, g, one, T₀⟩, hg⟩, h1, h2, h3, h4⟩
end SG
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
def UniformisationWithRepresentatives : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : IwahoriModel.UnitaryPELSetting F) (i : Lev c.D) (R : Type)
  [CommRing R] [IsDedekindDomain R] [Algebra R ℂ] (s₀ : 𝓞 c.k →+* R) (S : Sh i s₀) (ω : Coc S.X) (o : HodgeBundleLieFrames S ω)
  (XC : SmallScheme₄) (fC : XC ⟶ Sp ℂ) (b : XC ⟶ S.X), UnitaryLift.Unr F → Function.Injective s₀ →
  Function.Injective (algebraMap R ℂ) → (algebraMap R ℂ).comp s₀ = c.sC → i.Ok s₀ → 4 * Rank.r + 10 ≤ i.n → i.r = 0 →
  IsPullback b fC S.f (spm (algebraMap R ℂ)) →
  ∃ (ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r) (u : UnitaryCusps.Unif F fC ω b) (xj : u.J → IwahoriModel.GUa F), IwahoriModel.IsReps c i xj ∧
    (∀ j Z, UnitaryCusps.IsNeg Z → IwahoriModel.IsUniformisedPoint c S (algebraMap R ℂ) Z (xj j) (u.π j Z ≫ b)) ∧
    (∀ j (γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F), γ ∈ u.Γ j ↔ γ ∈ IwahoriModel.GUq F ∧ ∃ k ∈ IwahoriModel.Kof c i, IwahoriModel.rationalToAdelicGL₂ γ * (xj j).1 = (xj j).1 * k.1) ∧
    (∀ a j Z, UnitaryCusps.IsNeg Z → IwahoriModel.PhiAt c ε o a (u.π j Z ≫ b) Z (xj j) (u.φ a j Z)) ∧
    ∀ a j Z, UnitaryCusps.IsNeg Z → ¬ (⊤ ≤ (u.π j Z ≫ b) ⁻¹ᵁ ω.U a) → u.φ a j Z = 0
namespace SmoothModelAtLevel
open LocalizationAwayDedekind ComplexFibreSmooth TorsionCardOrdinaryPoint SmoothStageTransfer
theorem smoothModelData_at (hMA : UnitaryCusps.MainAbs)
    (hSA : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], UnitaryLift.Unr F → UnitaryCusps.SiegAll F) (hSmU : IwahoriModel.SmU)
    (hVT : UniformisationWithRepresentatives) (hFam : FamEx) (hOm : HodgeLineBundleExists) (hHV : HasseVal) (hHO : HasseOrd) (hF : ShField)
    {F : Type} [Field F] [NumberField F] [IsCMField F] (hU : UnitaryLift.Unr F) (hCd : UnitaryCusps.Codim F) (c : IwahoriModel.UnitaryPELSetting F)
    (sQ : 𝓞 c.k →+* AlgebraicClosure ℚ) (σ : AlgebraicClosure ℚ →+* ℂ) (hσ : σ.comp sQ = c.sC) {p q n : ℕ}
    (hp : p.Prime) (hq : 5 ≤ q) (hn : 4 * Rank.r + 10 ≤ n) (hqP : q.Prime) (hqp : q ≠ p) (hqn : q ∣ n)
    (hLat : LatAt c p q n hq hn) :
    SmoothModelData (Rank.r ^ 2 * Fintype.card (InfinitePlace F)) p c.D (principalLevel₃ c.D n q (by omega) (by omega)) sQ σ := by
  obtain ⟨R, iR, iD, iZ, ψ, s₀, S, hψ, hψs, hft, hok, hs₀, hun, hsm, SC, jM, j, pj, cj, ptj⟩ :=
    stage hSmU hF hU c sQ σ hσ (principalLevel₃ c.D n q (by omega) (by omega)) hqn
  obtain ⟨ω, ⟨o⟩⟩ := hOm c.k c.D _ R s₀ S hs₀ hok
  letI : Algebra R ℂ := (σ.comp ψ).toAlgebra
  have hinj : Function.Injective (algebraMap R ℂ) := σ.injective.comp hψ
  have hcomp : (algebraMap R ℂ).comp s₀ = c.sC := by
    show (σ.comp ψ).comp s₀ = _
    rw [RingHom.comp_assoc, hψs, hσ]
  haveI : FaithfulSMul R ℂ := (faithfulSMul_iff_algebraMap_injective R ℂ).2 hinj
  have pj' : IsPullback j SC.f S.f (spm (algebraMap R ℂ)) := pj
  obtain ⟨ε, u, xj, hr, hpt, hΓ, hφ, hφ0⟩ := hVT F c _ R s₀ S ω o SC.X SC.f j hU hs₀ hinj hcomp hok hn rfl pj'
  haveI := hsm
  obtain ⟨𝒞, cf, hAd, hCH⟩ := hFam F c p q n hq hn R s₀ S ω o SC.X SC.f j u xj ε hU hp hqP hqp hqn hs₀ hinj hcomp
    hok hun (SmoothOfRelativeDimension.smooth (UnitaryCusps.unitaryDomainDim F) S.f) pj' hr hpt hΓ hφ hφ0 hLat
  obtain ⟨-, hqc, hse⟩ := sh_fin S
  haveI : EtaleCohomologyTheory.IsQuasiCompactSeparated S.X := ⟨QuasiCompact.compactSpace_of_compactSpace S.f, sep_of S.f⟩
  obtain ⟨r₂, hr₂, hmain⟩ := hMA F p R S.X SC.X S.f ω SC.f j u 𝒞 cf hCd pj' (hSA F hU) hAd
  unfold SmoothModelData
  refine ⟨R, iR, iD, ψ, s₀, S, hψ, hψs, hft, hok, by rw [dim_eq]; exact hsm, ⟨SC, jM, j, pj, cj, ptj⟩,
    r₂ * (p : R), mul_ne_zero hr₂ (Nat.cast_ne_zero.2 hp.ne_zero), ?_⟩
  intro ℓ κ _ _ ρ hℓ hκ hρ Z h a ha
  rw [map_mul, map_natCast] at hρ
  have hρ₂ := left_ne_zero_of_mul hρ
  have hρp := right_ne_zero_of_mul hρ
  have hnd : ¬ ℓ ∣ p := fun hd => hρp (by rw [← (Nat.prime_dvd_prime_iff_eq hℓ hp).1 hd]; exact hκ)
  obtain ⟨s, hsec, hsv⟩ := hHV c.k c.D _ R s₀ S ω o ℓ κ ρ Z h a hs₀ hok hℓ hκ ha
  refine ⟨ω.nz a s, fun z v _ hv => ord_pt Done.object_baseChange_holds hHO hok.2.2 o hℓ hκ ρ a s hsec hsv z v hv, ?_⟩
  rw [dim_eq]
  exact hmain κ ρ hρ₂ Z h a ha (ℓ - 1) s (by have := hℓ.two_le; omega) hsec
    (fun x => hCH x ℓ κ ρ Z h a s hℓ hκ hnd ha hsec hsv)
end SmoothModelAtLevel
theorem v4All_of (hMA : UnitaryCusps.MainAbs)
    (hSA : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], UnitaryLift.Unr F → UnitaryCusps.SiegAll F) (hSmU : IwahoriModel.SmU)
    (hVT : UniformisationWithRepresentatives) (hC : CorEx) (hA : IwahoriModel.AdaptU) (hE : EtForR) (hLL : LatLev) (hOm : HodgeLineBundleExists) (hHV : HasseVal)
    (hHO : HasseOrd) (hF : ShField) : V4All := by
  intro F _ _ _ hU hCd c sQ σ hσ p hp
  obtain ⟨q, hq, hqP, hqp, hLat⟩ := hLL F c p hU hp
  exact ⟨q, by omega, q, hqP.pos, fun n hn hqn =>
    SmoothModelAtLevel.smoothModelData_at hMA hSA hSmU hVT (famEx_of hC hA hE) hOm hHV hHO hF hU hCd c sQ σ hσ hp hq hn hqP hqp hqn (hLat n hn hqn)⟩
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]

namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS

theorem main_isogPtsN : IsogPtsN :=
  isogenyOnPoints_bounded_holds bcEx_holds bcHom_holds isogOf_holds factor_holds Done.object_baseChange_holds Done.relCalc Done.act Done.entry
    Done.levelStructureCalculus_holds main_desc rigid_holds₂ Done.shEx Done.etFor

theorem main_heckeExtensionOverDedekind (hHS : HomSpread) : HeckeExtensionOverDedekind :=
  heckeExtensionOverDedekind_holds etale_forget_level_holds main_heckeCompR etTrick_holds Done.shEx main_heckeMapsOverField
    (heckeMapExtends_q main_flatCorrValuativeProper main_heckeClosureQuasiFinite) (isogeny_extension_over_ring main_isogPtsN Done.object_baseChange_holds bcHom_holds hHS)

theorem main_thetaGlob (hHS : HomSpread) : ThetaGlob :=
  universal_isogeny_det_glues Done.object_baseChange_holds (main_heckeMapsOverDedekind (main_heckeExtensionOverDedekind hHS)) Done.levelStructureCalculus_holds Done.entry
    Done.act Done.relCalc

theorem main_heckeR_open (hHS : HomSpread) : HeckeR := main_heckeR (main_heckeExtensionOverDedekind hHS)

theorem main_corEx_open (hHS : HomSpread) : CorEx :=
  main_corEx (main_heckeExtensionOverDedekind hHS) (main_thetaGlob hHS)

end IwahoriModel.SG

end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace IwahoriModel
def FiniteDoubleCosets₂ : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D), UnitaryLift.Unr F →
  ∃ (n : ℕ) (x : Fin n → GUa F), ∀ g : GUa F, ∃ j, ∃ γ ∈ GUq F, ∃ k ∈ Kof c i, g.1 = rationalToAdelicGL₂ γ * (x j).1 * k.1
namespace RepresentativeUniformisation
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem heckePointDescription_id_of_ok {k : Type} [Field k] [NumberField k] {D : IwahoriModel.SG.Dat k} {i : IwahoriModel.SG.Lev D} {R : Type} [CommRing R]
    {s₀ : 𝓞 k →+* R} (S : IwahoriModel.SG.Sh i s₀) (ok : i.Ok s₀) : IwahoriModel.SG.HeckePointDescription S S 1 (𝟙 S.X) := by
  refine ⟨Category.id_comp _, ?_⟩
  intro Ω _ _ _ s p p' u u' x _ hR hu hu' hx
  have hd : IsUnit ((s.comp s₀) D.dis) := ok.2.2.map s
  have hi := ((IwahoriModel.SG.Done.levelStructureCalculus_holds k D Ω (s.comp s₀) i hd).2.2 p p' u u' hu hu').2 ⟨1, i.K.one_mem, hR⟩
  rw [Category.id_comp, hx]
  exact (S.pt_iff s u u').2 hi
theorem card_g (c : UnitaryPELSetting F) : c.D.g = Fintype.card (InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r) := by
  have h1 : Module.finrank ℤ c.D.O = Module.finrank ℚ F := by
    rw [← c.D.cardI, Fintype.card_congr c.emb, Embeddings.card]
  have h2 : Module.finrank ℚ F = 2 * Fintype.card (InfinitePlace F) := by
    rw [IsTotallyComplex.finrank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]
  have h3 : Fintype.card (UnitaryLift.EvenUnitaryIndex Rank.r) = 2 * Rank.r := by simp; omega
  rw [← c.D.rk, h1, h2, Fintype.card_prod, h3]; ring
theorem rat_mul (a b : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) : rationalToAdelicGL₂ (a * b) = rationalToAdelicGL₂ a * rationalToAdelicGL₂ b :=
  map_mul (Matrix.GeneralLinearGroup.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) a b
theorem rat_inv (a : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) : rationalToAdelicGL₂ a⁻¹ = (rationalToAdelicGL₂ a)⁻¹ :=
  map_inv (Matrix.GeneralLinearGroup.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) a
theorem rat_one : rationalToAdelicGL₂ (1 : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) = 1 := map_one (Matrix.GeneralLinearGroup.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)))
def dc (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D) : Setoid (GUa F) where
  r g g' := ∃ γ ∈ GUq F, ∃ k ∈ Kof c i, g.1 = rationalToAdelicGL₂ γ * g'.1 * k.1
  iseqv := ⟨fun g => ⟨1, one_mem _, 1, one_mem _, by simp⟩,
    fun {g g'} ⟨γ, hγ, k, hk, e⟩ => ⟨γ⁻¹, inv_mem hγ, k⁻¹, inv_mem hk, by
      rw [e, rat_inv]; simp [mul_assoc]⟩,
    fun {g g' g''} ⟨γ, hγ, k, hk, e⟩ ⟨γ', hγ', k', hk', e'⟩ => ⟨γ * γ', mul_mem hγ hγ', k' * k, mul_mem hk' hk, by
      rw [e, e', rat_mul]; simp [mul_assoc]⟩⟩
theorem reps_of (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D) {n : ℕ} {x : Fin n → GUa F}
    (h : ∀ g : GUa F, ∃ j, ∃ γ ∈ GUq F, ∃ k ∈ Kof c i, g.1 = rationalToAdelicGL₂ γ * (x j).1 * k.1) :
    ∃ (J : Type) (_ : Fintype J) (y : J → GUa F), IsReps c i y := by
  let s := dc c i
  have : Finite (Quotient s) := Finite.of_surjective (fun j => (Quotient.mk s (x j))) fun q => by
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    obtain ⟨j, hj⟩ := h g
    exact ⟨j, (Quotient.sound (s := s) hj).symm⟩
  refine ⟨Quotient s, Fintype.ofFinite _, Quotient.out, fun g => ?_, fun j j' γ hγ k hk e => ?_⟩
  · exact ⟨Quotient.mk s g, (Setoid.symm' s (Quotient.mk_out (s := s) g))⟩
  · have := Quotient.sound (s := s) (a := Quotient.out j) (b := Quotient.out j') ⟨γ, hγ, k, hk, e⟩
    rwa [Quotient.out_eq, Quotient.out_eq] at this
theorem reps_equiv {c : UnitaryPELSetting F} {i : IwahoriModel.SG.Lev c.D} {J J' : Type} {x : J → GUa F} (h : IsReps c i x) (e : J' ≃ J) :
    IsReps c i (x ∘ e) := by
  refine ⟨fun g => ?_, fun j j' γ hγ k hk q => e.injective (h.2 _ _ γ hγ k hk q)⟩
  obtain ⟨j, r⟩ := h.1 g
  exact ⟨e.symm j, by simpa using r⟩
end RepresentativeUniformisation
theorem uniformisationWithRepresentatives_of_finiteDoubleCosets (h : CoverUniformisation) (fd : FiniteDoubleCosets₂) : IwahoriModel.SG.UniformisationWithRepresentatives := by
  intro F _ _ _ c i R _ _ _ s₀ S ω o XC fC b hU hs hi hψ ok hn hr hP
  obtain ⟨n, x₀, h₀⟩ := fd F c i hU
  obtain ⟨J, _, x, hx⟩ := RepresentativeUniformisation.reps_of c i h₀
  have ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r := Fintype.equivOfCardEq (by rw [Fintype.card_fin]; exact RepresentativeUniformisation.card_g c)
  have t := h F c i i R s₀ S S (𝟙 _) ω o XC fC b J x ε hU hs hi hψ ok ok hn hn hr le_rfl (RepresentativeUniformisation.heckePointDescription_id_of_ok S ok) hP hx
  rw [Category.comp_id b] at t
  obtain ⟨u, e, h1, h2, h3, h4⟩ := t
  exact ⟨ε, u, x ∘ e, RepresentativeUniformisation.reps_equiv hx e, h1, h2, h3, h4⟩
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry Topology
noncomputable section
namespace IwahoriModel
def FinRed : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], UnitaryLift.Unr F →
  ∃ d : F, d ≠ 0 ∧ ∀ g : GUa F, ∃ γ ∈ GUq F, rationalToAdelicGL₂ γ * g.1 ∈ ModularityOverCMFields.PGLTwoReductionCM.BoundedDenominatorMatrices F (UnitaryLift.EvenUnitaryIndex Rank.r) d
namespace RepresentativeUniformisation
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def lat (c : UnitaryPELSetting F) : Set (UnitaryLift.EvenUnitaryIndex Rank.r → AutomorphicRepresentationsGL.FiniteAdeles₄ F) := c.eV '' (c.D.Λ : Set c.D.V)
theorem mem_lat (c : UnitaryPELSetting F) (y : c.D.V) : c.eV y ∈ lat c ↔ y ∈ c.D.Λ := c.eV.injective.mem_set_image
theorem lat_zero (c : UnitaryPELSetting F) : (0 : UnitaryLift.EvenUnitaryIndex Rank.r → AutomorphicRepresentationsGL.FiniteAdeles₄ F) ∈ lat c := ⟨0, c.D.Λ.zero_mem, map_zero _⟩
theorem lat_add {c : UnitaryPELSetting F} {y y' : UnitaryLift.EvenUnitaryIndex Rank.r → AutomorphicRepresentationsGL.FiniteAdeles₄ F} (h : y ∈ lat c) (h' : y' ∈ lat c) : y + y' ∈ lat c := by
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨z', hz', rfl⟩ := h'
  exact ⟨z + z', c.D.Λ.add_mem hz hz', map_add _ _ _⟩
theorem lat_neg {c : UnitaryPELSetting F} {y : UnitaryLift.EvenUnitaryIndex Rank.r → AutomorphicRepresentationsGL.FiniteAdeles₄ F} (h : y ∈ lat c) : -y ∈ lat c := by
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨-z, c.D.Λ.neg_mem hz, map_neg _ _⟩
theorem inv_vec (g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (t : UnitaryLift.EvenUnitaryIndex Rank.r → AutomorphicRepresentationsGL.FiniteAdeles₄ F) : (g⁻¹).val *ᵥ (g.val *ᵥ t) = t := by
  rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
theorem vec_inv (g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (t : UnitaryLift.EvenUnitaryIndex Rank.r → AutomorphicRepresentationsGL.FiniteAdeles₄ F) : g.val *ᵥ ((g⁻¹).val *ᵥ t) = t := by
  rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
def lvW (c : UnitaryPELSetting F) (T : Set (UnitaryLift.EvenUnitaryIndex Rank.r → AutomorphicRepresentationsGL.FiniteAdeles₄ F)) : Subgroup (GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) where
  carrier := {g | (∀ y ∈ lat c, g.val *ᵥ y ∈ lat c) ∧ (∀ y ∈ lat c, (g⁻¹).val *ᵥ y ∈ lat c) ∧
    ∀ t ∈ T, g.val *ᵥ t - t ∈ lat c}
  one_mem' := ⟨fun y h => by simpa using h, fun y h => by simpa using h, fun t _ => by simpa using lat_zero c⟩
  mul_mem' := fun {a b} ha hb => by
    refine ⟨fun y h => ?_, fun y h => ?_, fun t ht => ?_⟩
    · rw [Units.val_mul, ← mulVec_mulVec]; exact ha.1 _ (hb.1 _ h)
    · rw [_root_.mul_inv_rev, Units.val_mul, ← mulVec_mulVec]; exact hb.2.1 _ (ha.2.1 _ h)
    · have := lat_add (ha.1 _ (hb.2.2 t ht)) (ha.2.2 t ht)
      rwa [mulVec_sub, sub_add_sub_cancel, mulVec_mulVec, ← Units.val_mul] at this
  inv_mem' := fun {a} ha => by
    refine ⟨ha.2.1, fun y h => ?_, fun t ht => ?_⟩
    · rw [inv_inv]; exact ha.1 y h
    · have := lat_neg (ha.2.1 _ (ha.2.2 t ht))
      rwa [mulVec_sub, inv_vec, neg_sub] at this
theorem isOpen_lvW (c : UnitaryPELSetting F) {T : Set (UnitaryLift.EvenUnitaryIndex Rank.r → AutomorphicRepresentationsGL.FiniteAdeles₄ F)} (hT : T.Finite) : IsOpen (lvW c T : Set (GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) := by
  have ho : IsOpen (lat c) := c.Λ_open
  have hc : IsCompact (lat c) := c.Λ_cpt
  have hv : Continuous fun p : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) × (UnitaryLift.EvenUnitaryIndex Rank.r → AutomorphicRepresentationsGL.FiniteAdeles₄ F) => p.1.val *ᵥ p.2 :=
    (Units.continuous_val.comp continuous_fst).matrix_mulVec continuous_snd
  have hi : Continuous fun p : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) × (UnitaryLift.EvenUnitaryIndex Rank.r → AutomorphicRepresentationsGL.FiniteAdeles₄ F) => (p.1⁻¹).val *ᵥ p.2 :=
    (Units.continuous_val.comp (continuous_inv.comp continuous_fst)).matrix_mulVec continuous_snd
  have e1 : ∀ᶠ g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) in 𝓝 1, ∀ y ∈ lat c, g.val *ᵥ y ∈ lat c :=
    hc.eventually_forall_of_forall_eventually fun y hy => (hv.tendsto ((1 : GL _ _), y)).eventually
      (ho.mem_nhds (by simpa using hy))
  have e2 : ∀ᶠ g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) in 𝓝 1, ∀ y ∈ lat c, (g⁻¹).val *ᵥ y ∈ lat c :=
    hc.eventually_forall_of_forall_eventually fun y hy => (hi.tendsto ((1 : GL _ _), y)).eventually
      (ho.mem_nhds (by simpa using hy))
  have e3 : ∀ᶠ g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) in 𝓝 1, ∀ t ∈ T, g.val *ᵥ t - t ∈ lat c := by
    refine (Filter.eventually_all_finite hT).2 fun t _ => ?_
    have hs : Continuous fun g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) => g.val *ᵥ t - t :=
      (Units.continuous_val.matrix_mulVec continuous_const).sub continuous_const
    exact (hs.tendsto 1).eventually (ho.mem_nhds (by simpa using lat_zero c))
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [e1, e2, e3] with g a b d
  exact ⟨a, b, d⟩
def lvT (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D) : Set (UnitaryLift.EvenUnitaryIndex Rank.r → AutomorphicRepresentationsGL.FiniteAdeles₄ F) :=
  Set.range (fun j => c.eV ((i.n : ℚ)⁻¹ • c.D.e j)) ∪ Set.range (fun s => c.eV (i.x s))
theorem lvT_finite (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D) : (lvT c i).Finite :=
  (Set.finite_range _).union (Set.finite_range _)
theorem le_K (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D) : (lvW c (lvT c i)).comap (GUa F).subtype ≤ Kof c i := by
  intro k hk
  have act : ∀ y, c.eV (c.eG.symm k • y) = k.1.val *ᵥ c.eV y := fun y => by
    rw [c.groupEquiv_smul, MulEquiv.apply_symm_apply]
  have hs : ∀ y, c.eV y ∈ lvT c i → c.eG.symm k • y - y ∈ c.D.Λ := fun y hy => by
    rw [← mem_lat, map_sub, act]; exact hk.2.2 _ hy
  refine Subgroup.mem_map.2 ⟨c.eG.symm k, ?_, by simp⟩
  refine ⟨fun y => ⟨fun h => ?_, fun h => ?_⟩, fun j => hs _ (.inl ⟨j, rfl⟩), fun s => hs _ (.inr ⟨s, rfl⟩)⟩
  · have := hk.2.1 _ ((mem_lat c _).2 h)
    rw [act] at this
    rw [← mem_lat]
    simpa [inv_vec] using this
  · rw [← mem_lat, act]; exact hk.1 _ ((mem_lat c _).2 h)
end RepresentativeUniformisation
theorem finiteDoubleCosets_of_compact_reduction (h : FinRed) : FiniteDoubleCosets₂ := by
  intro F _ _ _ c i hU
  obtain ⟨d, d0, hd⟩ := h F hU
  obtain ⟨R, hR, hc⟩ := ModularityOverCMFields.PGLTwoReductionCM.reps (GUa F).subtype (Kof c i) (RepresentativeUniformisation.lvW c (RepresentativeUniformisation.lvT c i))
    (RepresentativeUniformisation.isOpen_lvW c (RepresentativeUniformisation.lvT_finite c i)) (RepresentativeUniformisation.le_K c i) (ModularityOverCMFields.PGLTwoReductionCM.isCompact_CB₂ (ι := UnitaryLift.EvenUnitaryIndex Rank.r) d0)
  obtain ⟨n, f, -, hf⟩ := hR.fin_param
  refine ⟨n, f, fun g => ?_⟩
  obtain ⟨γ, hγ, hm⟩ := hd g
  have hg : rationalToAdelicGL₂ γ * g.1 ∈ GUa F := mul_mem (NegativeFrameRationalAction.rat_mem ⟨γ, hγ⟩) g.2
  obtain ⟨r, hr, k, hk, e⟩ := hc ⟨_, hg⟩ hm
  rw [← hf] at hr
  obtain ⟨j, rfl⟩ := hr
  refine ⟨j, γ⁻¹, inv_mem hγ, k, hk, ?_⟩
  have e' : rationalToAdelicGL₂ γ * g.1 = (f j).1 * k.1 := congrArg Subtype.val e
  rw [RepresentativeUniformisation.rat_inv, mul_assoc, ← e', inv_mul_cancel_left]
theorem uniformisationWithRepresentatives_of_finiteReduction (ui : UnIff) (us : UniformisationSurjective) (ue : ComplexPointsUniformised) (ar : StabiliserIsCongruenceTorsion) (ph : PhiIn) (fr : FinRed) : IwahoriModel.SG.UniformisationWithRepresentatives :=
  uniformisationWithRepresentatives_of_finiteDoubleCosets (coverUniformisation_of_levelStructure ui us ue IwahoriModel.SG.Done.entry IwahoriModel.SG.Done.levelStructureCalculus_holds ar ph) (finiteDoubleCosets_of_compact_reduction fr)
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix
noncomputable section
namespace IwahoriModel.SG
def RationalLatticeProperties : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : IwahoriModel.UnitaryPELSetting F), ∃ q₀ : ℕ, ∀ x : IwahoriModel.GUa F,
  ∃ Λ : Submodule (𝓞 F) (UnitaryLift.EvenUnitaryIndex Rank.r → F), (Λ : Set (UnitaryLift.EvenUnitaryIndex Rank.r → F)) = IwahoriModel.rationalLatticeSet c x ∧ Λ.FG ∧
    Submodule.span F (Λ : Set (UnitaryLift.EvenUnitaryIndex Rank.r → F)) = ⊤ ∧ (∀ q : ℕ, q.Prime → q₀ ≤ q → UnitaryCusps.UniAt Λ q) ∧
    ∀ y ∈ c.D.Λ, ∀ N : ℕ, 0 < N → ∃ v ∈ Λ, ∃ z ∈ c.D.Λ, y = c.eV.symm ((x⁻¹ : IwahoriModel.GUa F).1.val *ᵥ IwahoriModel.rationalToAdelicVector v) + N • z
def BoundedTranslateLevelPropertiesLattice : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (p q n r : ℕ) (h3 : 3 ≤ n) (h4 : 4 ≤ q) (δ : D.G),
  p.Prime → q.Prime → q ≠ p → q ∣ n → (∀ y ∈ D.Λ, q ^ r • δ • y ∈ D.Λ ∧ q ^ r • δ⁻¹ • y ∈ D.Λ) →
  ∃ (M₁ M₂ e : ℕ) (h₁ : 0 < M₁) (h₂ : 0 < M₂), q ^ r * M₁ * M₂ ∣ n ^ e ∧
    ((principalLevel₃ D n q h3 h4).full M₁ h₁).K ≤ (principalLevel₃ D n q h3 h4).K ∧
    ((principalLevel₃ D n q h3 h4).full M₂ h₂).K ≤ ((principalLevel₃ D n q h3 h4).full M₁ h₁).K ∧
    (∀ a ∈ (principalLevel₃ D n q h3 h4).K, ∀ b ∈ ((principalLevel₃ D n q h3 h4).full M₁ h₁).K, a * b * a⁻¹ ∈ ((principalLevel₃ D n q h3 h4).full M₁ h₁).K) ∧
    (∀ a ∈ (principalLevel₃ D n q h3 h4).K, ∀ b ∈ ((principalLevel₃ D n q h3 h4).full M₂ h₂).K, a * b * a⁻¹ ∈ ((principalLevel₃ D n q h3 h4).full M₂ h₂).K) ∧
    (∀ a ∈ ((principalLevel₃ D n q h3 h4).full M₁ h₁).K, δ⁻¹ * a * δ ∈ (principalLevel₃ D n q h3 h4).K) ∧
    (∀ a ∈ ((principalLevel₃ D n q h3 h4).full M₂ h₂).K, δ * a * δ⁻¹ ∈ ((principalLevel₃ D n q h3 h4).full M₁ h₁).K) ∧
    ∀ (Δ : Type) [Group Δ] [Finite Δ] (π : (principalLevel₃ D n q h3 h4).K →* Δ), Function.Surjective π →
      (∀ a, π a = 1 ↔ a.1 ∈ ((principalLevel₃ D n q h3 h4).full M₂ h₂).K) → ¬ p ∣ Nat.card Δ
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField
noncomputable section
namespace IwahoriModel.SG
namespace CongruenceSubgroupPowers
variable {k : Type} [Field k] [NumberField k] (D : Dat k)
def principalCongruenceStabiliser (M : ℕ) : Subgroup D.G where
  carrier := {a | (∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ) ∧ ∀ y, M • y ∈ D.Λ → a • y - y ∈ D.Λ}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => ⟨fun y => by rw [mul_smul, ha.1, hb.1], fun y hy => by
    have := D.Λ.add_mem ((ha.1 _).2 (hb.2 y hy)) (ha.2 y hy)
    rwa [smul_sub, sub_add_sub_cancel, ← mul_smul] at this⟩
  inv_mem' := fun {a} ha => ⟨fun y => by rw [← ha.1, smul_inv_smul], fun y hy => by
    rw [← ha.1, smul_sub, smul_inv_smul, ← neg_sub]; exact D.Λ.neg_mem (ha.2 y hy)⟩
variable {D}
theorem inv_nsmul {M : ℕ} (hM : 0 < M) (y : D.V) : (M : ℚ)⁻¹ • (M • y) = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hM.ne'), one_smul]
theorem nsmul_inv {M : ℕ} (hM : 0 < M) (y : D.V) : M • ((M : ℚ)⁻¹ • y) = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hM.ne'), one_smul]
def subOne (a : D.G) : D.V →+ D.V := DistribSMul.toAddMonoidHom D.V a - AddMonoidHom.id _
theorem subOne_apply (a : D.G) (y : D.V) : subOne a y = a • y - y := rfl
theorem of_basis {M : ℕ} (hM : 0 < M) {a : D.G} (hs : ∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ)
    (hj : ∀ j, a • ((M : ℚ)⁻¹ • D.e j) - (M : ℚ)⁻¹ • D.e j ∈ D.Λ) (y : D.V) (hy : M • y ∈ D.Λ) :
    a • y - y ∈ D.Λ := by
  obtain ⟨c, z, hz, e⟩ := D.e_span M (M • y) hM hy
  have hy' : y = ∑ j, c j • ((M : ℚ)⁻¹ • D.e j) + z := by
    have := congrArg (fun w => (M : ℚ)⁻¹ • w) e
    simp only [inv_nsmul hM, smul_add, Finset.smul_sum] at this
    rw [this]; congr 1
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  rw [← subOne_apply, hy', map_add, map_sum]
  refine D.Λ.add_mem (D.Λ.sum_mem fun j _ => ?_) (D.Λ.sub_mem ((hs z).2 hz) hz)
  rw [map_zsmul]
  exact zsmul_mem (hj j) _
theorem mem_lev {n t : ℕ} (h3 : 3 ≤ n) (h4 : 4 ≤ t) {a : D.G} :
    a ∈ (principalLevel₃ D n t h3 h4).K ↔ a ∈ principalCongruenceStabiliser D n :=
  ⟨fun h => ⟨h.1, of_basis (by omega) h.1 h.2.1⟩, fun h => ⟨h.1, fun j => h.2 _ (by
    show n • ((n : ℚ)⁻¹ • D.e j) ∈ D.Λ
    rw [nsmul_inv (by omega)]; exact D.e_mem j), fun s => s.elim0⟩⟩
theorem mem_full {n t M : ℕ} (h3 : 3 ≤ n) (h4 : 4 ≤ t) (hM : 0 < M) (hd : n ∣ M) {a : D.G} :
    a ∈ ((principalLevel₃ D n t h3 h4).full M hM).K ↔ a ∈ principalCongruenceStabiliser D M := by
  constructor
  · intro h
    refine ⟨h.1, of_basis hM h.1 fun j => ?_⟩
    have := h.2.2 (Fin.natAdd 0 j)
    simpa [Lev.full, principalLevel₃] using this
  · intro h
    refine ⟨h.1, fun j => h.2 _ ?_, fun s => ?_⟩
    · obtain ⟨d, rfl⟩ := hd
      show (n * d) • ((n : ℚ)⁻¹ • D.e j) ∈ _
      rw [mul_comm, mul_smul, nsmul_inv (by omega)]
      exact nsmul_mem (D.e_mem j) _
    · have e : ∀ j, ((principalLevel₃ D n t h3 h4).full M hM).x (Fin.natAdd (principalLevel₃ D n t h3 h4).r j) = (M : ℚ)⁻¹ • D.e j :=
        fun j => by
          show (Fin.append (Fin.elim0 : Fin 0 → D.V) (fun j => (M : ℚ)⁻¹ • D.e j)) (Fin.natAdd 0 j) = _
          rw [Fin.append_right]
      exact Fin.addCases (motive := fun s => a • ((principalLevel₃ D n t h3 h4).full M hM).x s -
        ((principalLevel₃ D n t h3 h4).full M hM).x s ∈ D.Λ) (fun u => u.elim0) (fun j => by
          rw [e]; exact h.2 _ (by rw [nsmul_inv hM]; exact D.e_mem j)) s
theorem principalCongruenceStabiliser_anti {m m' : ℕ} (h : m ∣ m') : principalCongruenceStabiliser D m' ≤ principalCongruenceStabiliser D m := fun a ha => ⟨ha.1, fun y hy => ha.2 y (by
  obtain ⟨d, rfl⟩ := h
  rw [mul_comm, mul_smul]; exact nsmul_mem hy _)⟩
theorem normal {m M : ℕ} {a b : D.G} (ha : a ∈ principalCongruenceStabiliser D m) (hb : b ∈ principalCongruenceStabiliser D M) :
    a * b * a⁻¹ ∈ principalCongruenceStabiliser D M := by
  refine ⟨fun y => by rw [mul_smul, mul_smul, ha.1, hb.1, ← ha.1, smul_inv_smul] , fun y hy => ?_⟩
  have h1 : M • a⁻¹ • y ∈ D.Λ := by
    rw [smul_comm]
    exact ((principalCongruenceStabiliser D m).inv_mem ha).1 _ |>.2 hy
  have := (ha.1 _).2 (hb.2 _ h1)
  rwa [smul_sub, smul_inv_smul, ← mul_smul, ← mul_smul] at this
theorem conj_step {q r M : ℕ} (hq : 0 < q) {δ b : D.G} (hδ : ∀ y ∈ D.Λ, q ^ r • δ • y ∈ D.Λ ∧ q ^ r • δ⁻¹ • y ∈ D.Λ)
    (hb : b ∈ principalCongruenceStabiliser D (M * q ^ (2 * r))) (y : D.V) (hy : M • y ∈ D.Λ) : (δ * b * δ⁻¹) • y - y ∈ D.Λ := by
  have hQ : 0 < q ^ r := pow_pos hq r
  set w : D.V := ((q ^ r : ℕ) : ℚ)⁻¹ • δ⁻¹ • y with hw
  have hQw : q ^ r • w = δ⁻¹ • y := nsmul_inv hQ _
  have h1 : (M * q ^ (2 * r)) • w ∈ D.Λ := by
    rw [show M * q ^ (2 * r) = q ^ r * M * q ^ r by ring, mul_smul, mul_smul, hQw, smul_comm M δ⁻¹ y]
    exact (hδ _ hy).2
  have h2 := hb.2 w h1
  have e : (δ * b * δ⁻¹) • y - y = q ^ r • δ • (b • w - w) := by
    rw [smul_comm (q ^ r) δ, smul_sub, smul_comm (q ^ r) b, hQw, smul_sub, smul_smul, mul_smul, smul_inv_smul]
  rw [e]
  exact (hδ _ h2).1
theorem conj_mem {q r M : ℕ} (hq : 0 < q) {δ b : D.G}
    (hδ : ∀ y ∈ D.Λ, q ^ r • δ • y ∈ D.Λ ∧ q ^ r • δ⁻¹ • y ∈ D.Λ) (hb : b ∈ principalCongruenceStabiliser D (M * q ^ (2 * r))) :
    δ * b * δ⁻¹ ∈ principalCongruenceStabiliser D M := by
  have up : ∀ c ∈ principalCongruenceStabiliser D (M * q ^ (2 * r)), ∀ y ∈ D.Λ, (δ * c * δ⁻¹) • y ∈ D.Λ := fun c hc y hy => by
    have := D.Λ.add_mem (conj_step hq hδ hc y (nsmul_mem hy M)) hy
    rwa [sub_add_cancel] at this
  refine ⟨fun y => ⟨fun h => ?_, up b hb y⟩, conj_step hq hδ hb⟩
  have := up _ ((principalCongruenceStabiliser D _).inv_mem hb) _ h
  rwa [← mul_smul, show δ * b⁻¹ * δ⁻¹ * (δ * b * δ⁻¹) = 1 by group, one_smul] at this
theorem pow_mem {q m : ℕ} (hqm : q ∣ m) {a : D.G} (ha : a ∈ principalCongruenceStabiliser D m) : a ^ q ∈ principalCongruenceStabiliser D (q * m) := by
  refine ⟨((principalCongruenceStabiliser D m).pow_mem ha q).1, fun y hy => ?_⟩
  obtain ⟨m', rfl⟩ := hqm
  set S : D.V := ∑ i ∈ Finset.range q, a ^ i • y with hS
  have e : a ^ q • y - y = a • S - S := by
    rw [hS, Finset.smul_sum, ← Finset.sum_sub_distrib]
    have := Finset.sum_range_sub (fun i => a ^ i • y) q
    simp only [pow_zero, one_smul] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by rw [pow_succ', mul_smul]
  have h1 : ∀ A z : D.V, (q * m') • A = (q * m') • z + m' • (q • A - q • z) := fun A z => by
    rw [smul_sub, smul_smul, smul_smul, mul_comm m' q, add_sub_cancel]
  have h2 : (q * m') • S = (q * (q * m')) • y + ∑ i ∈ Finset.range q, m' • (a ^ i • q • y - q • y) := by
    rw [hS, Finset.smul_sum, Finset.sum_congr rfl fun i _ => by
      rw [h1 (a ^ i • y) y, smul_comm q (a ^ i) y], Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_smul]
  have h3 : (q * m') • S ∈ D.Λ := by
    rw [h2]
    refine D.Λ.add_mem hy (D.Λ.sum_mem fun i _ => nsmul_mem (((principalCongruenceStabiliser D _).pow_mem ha i).2 _ ?_) _)
    rwa [smul_smul, mul_comm]
  rw [e]
  exact ha.2 S h3
theorem pow_pow_mem {q n : ℕ} (hq : q ∣ n) {a : D.G} (ha : a ∈ principalCongruenceStabiliser D n) (s : ℕ) :
    a ^ (q ^ s) ∈ principalCongruenceStabiliser D (n * q ^ s) := by
  induction s with
  | zero => simpa using ha
  | succ s ih =>
    rw [pow_succ q s, pow_mul, show n * (q ^ s * q) = q * (n * q ^ s) by ring]
    exact pow_mem (hq.mul_right _) ih
end CongruenceSubgroupPowers
open CongruenceSubgroupPowers in
theorem boundedTranslateLevelPropertiesLattice_holds : BoundedTranslateLevelPropertiesLattice := by
  intro k _ _ D p q n r h3 h4 δ hp hq hqp hqn hδ
  have hn : 0 < n := by omega
  have hq0 : 0 < q := by omega
  have hM₁ : 0 < n * q ^ (2 * r) := by positivity
  have hM₂ : 0 < n * q ^ (4 * r) := by positivity
  have hd₁ : n ∣ n * q ^ (2 * r) := Dvd.intro _ rfl
  have hd₂ : n ∣ n * q ^ (4 * r) := Dvd.intro _ rfl
  have hδ' : ∀ y ∈ D.Λ, q ^ r • δ⁻¹ • y ∈ D.Λ ∧ q ^ r • δ⁻¹⁻¹ • y ∈ D.Λ := fun y hy => by
    rw [inv_inv]; exact (hδ y hy).symm
  have e₂ : n * q ^ (4 * r) = n * q ^ (2 * r) * q ^ (2 * r) := by ring
  refine ⟨n * q ^ (2 * r), n * q ^ (4 * r), 2 + 7 * r, hM₁, hM₂, ?_, fun a ha => ?_, fun a ha => ?_, fun a ha b hb => ?_,
    fun a ha b hb => ?_, fun a ha => ?_, fun a ha => ?_, ?_⟩
  · rw [show q ^ r * (n * q ^ (2 * r)) * (n * q ^ (4 * r)) = n ^ 2 * q ^ (7 * r) by ring, pow_add]
    exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hqn _)
  · rw [mem_full h3 h4 hM₁ hd₁] at ha
    exact (mem_lev h3 h4).2 (principalCongruenceStabiliser_anti hd₁ ha)
  · rw [mem_full h3 h4 hM₂ hd₂] at ha
    exact (mem_full h3 h4 hM₁ hd₁).2 (principalCongruenceStabiliser_anti ⟨q ^ (2 * r), e₂⟩ ha)
  · rw [mem_lev h3 h4] at ha
    rw [mem_full h3 h4 hM₁ hd₁] at hb ⊢
    exact normal ha hb
  · rw [mem_lev h3 h4] at ha
    rw [mem_full h3 h4 hM₂ hd₂] at hb ⊢
    exact normal ha hb
  · rw [mem_full h3 h4 hM₁ hd₁] at ha
    have := conj_mem hq0 hδ' ha
    rw [inv_inv] at this
    exact (mem_lev h3 h4).2 this
  · rw [mem_full h3 h4 hM₂ hd₂, e₂] at ha
    exact (mem_full h3 h4 hM₁ hd₁).2 (conj_mem hq0 hδ ha)
  · intro Δ _ _ π hπ hk hpΔ
    have : Fact q.Prime := ⟨hq⟩
    have hG : IsPGroup q Δ := fun d => by
      obtain ⟨a, rfl⟩ := hπ d
      refine ⟨4 * r, ?_⟩
      rw [← map_pow, hk]
      exact (mem_full h3 h4 hM₂ hd₂).2 (pow_pow_mem hqn ((mem_lev h3 h4).1 a.2) _)
    obtain ⟨s, hs⟩ := IsPGroup.iff_card.1 hG
    rw [hs] at hpΔ
    exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow hpΔ)).symm
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Filter Topology
noncomputable section
namespace IwahoriModel.UnitaryUniformisation
open _root_.UnitaryCusps
namespace DiagonalUnitaryReduction
open AdelicSymplecticBasics (Pl toV)
open _root_.ModularityOverCMFields.PGLTwoReductionCM (Bd)
variable {F : Type} [Field F] [NumberField F]

theorem den_set (K : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (hK : IsCompact K) :
    ∃ N : 𝓞 F, N ≠ 0 ∧ ∀ y ∈ K, algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (N : F) * y ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F := by
  classical
  obtain ⟨T, hT⟩ := AutomorphicRepresentationsGL.exists_subset_integralOutside_of_isCompact hK
  have hB : ∀ v : Pl F, ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ K, ‖AutomorphicRepresentationsGL.ev v y‖ ≤ B := fun v => by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (AutomorphicRepresentationsGL.ev_cont v).continuousOn
    exact ⟨max B 0, le_max_right _ _, fun y hy => (hB y hy).trans (le_max_left _ _)⟩
  choose B hB0 hBK using hB
  choose d hd0 hd using fun v : Pl F => SymplecticTransfer.exists_small v (B v)
  refine ⟨∏ v ∈ T, d v, Finset.prod_ne_zero_iff.2 fun v _ => hd0 v, fun y hy => AutomorphicRepresentationsGL.mem_integralFiniteAdeles.2 fun v => ?_⟩
  have hNle : ∀ u, ‖toV u ((∏ v ∈ T, d v : 𝓞 F) : F)‖ ≤ 1 := fun u => SymplecticTransfer.norm_toCompletion_integer_le_one _
  rw [map_mul, AutomorphicRepresentationsGL.ev_alg, norm_mul]
  by_cases hv : v ∈ T
  · have e : ((∏ u ∈ T, d u : 𝓞 F) : F) = (d v : F) * ((∏ u ∈ T.erase v, d u : 𝓞 F) : F) := by
      rw [← Finset.mul_prod_erase T d hv]; push_cast; rfl
    rw [e, map_mul, norm_mul]
    have h1 := SymplecticTransfer.norm_toCompletion_integer_le_one (v := v) (∏ u ∈ T.erase v, d u)
    have h2 := hBK v _ hy
    have h3 := hd v
    calc ‖toV v (d v : F)‖ * ‖toV v ((∏ u ∈ T.erase v, d u : 𝓞 F) : F)‖ * ‖AutomorphicRepresentationsGL.ev v y‖
        ≤ ‖toV v (d v : F)‖ * 1 * B v := by gcongr
      _ ≤ 1 := by rw [mul_one]; exact h3
  · exact mul_le_one₀ (hNle v) (norm_nonneg _) (hT hy v hv)

theorem isCompact_subset_bounded_denominators {ι : Type} [Fintype ι] [DecidableEq ι] (C : Set (GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) (hC : IsCompact C) :
    ∃ d : F, d ≠ 0 ∧ C ⊆ ModularityOverCMFields.PGLTwoReductionCM.BoundedDenominatorMatrices F ι d := by
  let K : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := ⋃ p : ι × ι, ((fun g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ F) => g.val p.1 p.2) '' C ∪
    (fun g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ F) => (g⁻¹).val p.1 p.2) '' C)
  have hK : IsCompact K := isCompact_iUnion fun p =>
    (hC.image ((Units.continuous_val (M := Matrix ι ι (AutomorphicRepresentationsGL.FiniteAdeles₄ F))).matrix_elem p.1 p.2)).union
      (hC.image ((Units.continuous_coe_inv (M := Matrix ι ι (AutomorphicRepresentationsGL.FiniteAdeles₄ F))).matrix_elem p.1 p.2))
  obtain ⟨N, hN0, hN⟩ := den_set K hK
  refine ⟨(N : F), by simpa using hN0, fun g hg => ⟨fun i j => hN _ ?_, fun i j => hN _ ?_⟩⟩
  · exact Set.mem_iUnion.2 ⟨(i, j), Or.inl ⟨_, hg, rfl⟩⟩
  · exact Set.mem_iUnion.2 ⟨(i, j), Or.inr ⟨_, hg, rfl⟩⟩

theorem den_nat (x y : AutomorphicRepresentationsGL.FiniteAdeles₄ F) : ∃ M : ℕ, M ≠ 0 ∧ (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * x ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F ∧ (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * y ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F := by
  obtain ⟨N, hN0, hN⟩ := den_set ({x, y} : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (Set.toFinite _).isCompact
  have hI : (Ideal.span {N} : Ideal (𝓞 F)) ≠ ⊥ := by simpa using hN0
  have hM0 : Ideal.absNorm (Ideal.span {N} : Ideal (𝓞 F)) ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.1 h)
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (Ideal.span {N} : Ideal (𝓞 F)))
  have key : ∀ t ∈ ({x, y} : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)),
      ((Ideal.absNorm (Ideal.span {N} : Ideal (𝓞 F)) : ℕ) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * t ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F := fun t ht => by
    have e : ((Ideal.absNorm (Ideal.span {N} : Ideal (𝓞 F)) : ℕ) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) =
        algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (z : F) * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (N : F) := by
      have e1 : (((Ideal.absNorm (Ideal.span {N} : Ideal (𝓞 F)) : ℕ) : 𝓞 F) : F) = (z : F) * (N : F) := by
        rw [hz, mul_comm]; rfl
      rw [← map_mul, ← e1]; simp
    rw [e, mul_assoc]
    exact (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F).mul_mem (ModularityOverCMFields.PGLTwoReductionCM.alg_O z) (hN t ht)
  exact ⟨_, hM0, key x (by simp), key y (by simp)⟩

theorem gcd_step {A : Type} [CommRing A] (O : Subring A) {a b w : A} {M : ℕ} {n : ℤ} (hM : M ≠ 0)
    (hb : b ∈ O) (hw : w ∈ O) (hab : a * b = (M : A) ^ 2) (hn : (n : A) = a + (M : A) ^ 3 * w) :
    ∃ q : ℕ, q ≠ 0 ∧ ∃ x ∈ O, ∃ y ∈ O, a = (q : A) * x ∧ (q : A) = a * y := by
  set m : ℤ := (M : ℤ) ^ 3 with hm
  have hm0 : m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hM)
  have hmA : (m : A) = (M : A) ^ 3 := by simp [hm]
  set q := Int.gcd n m with hq
  have hq0 : q ≠ 0 := fun h => hm0 (Int.gcd_eq_zero_iff.1 h).2
  obtain ⟨n', hn'⟩ := Int.gcd_dvd_left n m
  obtain ⟨m', hm'⟩ := Int.gcd_dvd_right n m
  have hbez : ((q : ℤ) : A) = (n : A) * (Int.gcdA n m : A) + (m : A) * (Int.gcdB n m : A) := by
    rw [hq, Int.gcd_eq_gcd_ab]; push_cast; rfl
  have hnA : (n : A) = (q : A) * (n' : A) := by
    conv_lhs => rw [hn']
    push_cast [← hq]; rfl
  have hmA' : (M : A) ^ 3 = (q : A) * (m' : A) := by
    rw [← hmA]; conv_lhs => rw [hm']
    push_cast [← hq]; rfl
  refine ⟨q, hq0, (n' : A) - (m' : A) * w, O.sub_mem (intCast_mem O n') (O.mul_mem (intCast_mem O m') hw),
    (Int.gcdA n m : A) + ((M : A) * b) * ((Int.gcdB n m : A) + w * (Int.gcdA n m : A)),
    O.add_mem (intCast_mem O _) (O.mul_mem (O.mul_mem (natCast_mem O M) hb)
      (O.add_mem (intCast_mem O _) (O.mul_mem hw (intCast_mem O _)))), ?_, ?_⟩
  · have : a = (n : A) - (M : A) ^ 3 * w := by rw [hn]; ring
    rw [this, hnA, hmA']; ring
  · have e : ((q : ℤ) : A) = (q : A) := by push_cast; rfl
    rw [← e, hbez, hn, hmA]
    have : (M : A) ^ 3 = a * b * M := by rw [hab]; ring
    rw [this]; ring

theorem rat_int {F : Type} [Field F] [NumberField F] (t : ℚ) (h : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (t : F) ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F) :
    ∃ n : ℤ, (n : ℚ) = t := by
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 F, (a : F) = (t : F) := LocalHarmonicAnalysis.Red.int_of fun v => by
    have := AutomorphicRepresentationsGL.mem_integralFiniteAdeles.1 h v
    rwa [AutomorphicRepresentationsGL.ev_alg] at this
  have hi : IsIntegral ℤ (algebraMap ℚ F t) := by
    have : algebraMap ℚ F t = (t : F) := by simp
    rw [this, ← ha]; exact a.2
  have hi' : IsIntegral ℤ t := (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ F).injective).1 hi
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi'
  exact ⟨n, by simpa using hn⟩

variable [IsCMField F]

theorem sim_dec (ν : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ) : ∃ (c : ℚ) (hc : 0 < c) (e : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ), ν = IwahoriModel.AdelicSimilitudeCharacter.qUnit c hc.ne' * e ∧
    ((e : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F ∧ (((e⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F := by
  set r : AutomorphicRepresentationsGL.FiniteAdeles₄ F := ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) with hr
  set ri : AutomorphicRepresentationsGL.FiniteAdeles₄ F := (((ν⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) with hri
  have hrri : r * ri = 1 := by
    exact congrArg Subtype.val (Units.mul_inv ν)
  obtain ⟨M, hM0, hMr, hMi⟩ := den_nat r ri
  have hMF : (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) ^ 2 = ((M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * r) * ((M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * ri) := by
    rw [show (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * r * ((M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * ri) = (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) ^ 2 * (r * ri) by ring, hrri, mul_one]
  have hMu : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((M : F) ^ 2)⁻¹ * (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) ^ 2 = 1 := by
    rw [← map_natCast (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)), ← map_pow, ← map_mul, inv_mul_cancel₀ (by simpa using hM0), map_one]
  let O : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := {y | algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((M : F) ^ 2)⁻¹ * (y - r) ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F}
  have hO : IsOpen O := AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.preimage (continuous_const.mul (continuous_id.sub continuous_const))
  have hrO : r ∈ O := by simp [O, zero_mem]
  obtain ⟨y, hyO, ⟨t, rfl⟩⟩ := mem_closure_iff.1 (ν : UnitarySimilitudeShimura.RationalFiniteAdeles F).2 O hO hrO
  have et : ((algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).comp (algebraMap ℚ F)) t = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (t : F) := by simp
  rw [et] at hyO
  set w : AutomorphicRepresentationsGL.FiniteAdeles₄ F := algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((M : F) ^ 2)⁻¹ * (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (t : F) - r) with hw
  have hwO : w ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F := hyO
  have htr : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (t : F) = r + (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) ^ 2 * w := by
    have : (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) ^ 2 * w = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (t : F) - r := by
      rw [hw, ← mul_assoc, mul_comm ((M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) ^ 2), hMu, one_mul]
    rw [this]; ring
  have hMt : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (((M : ℚ) * t : ℚ) : F) = (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * r + (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) ^ 3 * w := by
    have : (((M : ℚ) * t : ℚ) : F) = (M : F) * (t : F) := by push_cast; rfl
    rw [this, map_mul, htr, map_natCast]; ring
  obtain ⟨n, hn⟩ := rat_int (F := F) ((M : ℚ) * t) (by
    rw [hMt]
    exact (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F).add_mem hMr ((AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F).mul_mem ((AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F).pow_mem (natCast_mem _ M) 3) hwO))
  have hnA : (n : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * r + (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) ^ 3 * w := by
    rw [← hMt, ← hn]; simp
  obtain ⟨q, hq0, x, hx, y, hy, hax, hqy⟩ := gcd_step (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F) hM0 hMi hwO hMF.symm hnA
  have hqQ : (0 : ℚ) < (q : ℚ) / (M : ℚ) := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hq0)
    (by exact_mod_cast Nat.pos_of_ne_zero hM0)
  set c : ℚ := (q : ℚ) / (M : ℚ) with hc
  have hcF : (M : F) * (c : F) = (q : F) := by
    rw [hc]; push_cast
    rw [mul_div_cancel₀ _ (by exact_mod_cast hM0)]
  set Cc : AutomorphicRepresentationsGL.FiniteAdeles₄ F := algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (c : F) with hCc
  set Ci : AutomorphicRepresentationsGL.FiniteAdeles₄ F := algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((c⁻¹ : ℚ) : F) with hCi
  have hCC : Ci * Cc = 1 := by
    rw [hCi, hCc, ← map_mul, ← Rat.cast_mul, inv_mul_cancel₀ hqQ.ne', Rat.cast_one, map_one]
  have hMC : (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * Cc = (q : AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
    rw [hCc, ← map_natCast (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)), ← map_mul, hcF, map_natCast]
  have hMinv : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((M : F))⁻¹ * (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = 1 := by
    rw [← map_natCast (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)), ← map_mul, inv_mul_cancel₀ (by simpa using hM0), map_one]
  have hrx : r = Cc * x := by
    calc r = (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((M : F))⁻¹ * (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F)) * r := by rw [hMinv, one_mul]
      _ = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((M : F))⁻¹ * ((M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * r) := by ring
      _ = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((M : F))⁻¹ * ((M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (Cc * x)) := by rw [hax, ← hMC]; ring
      _ = (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((M : F))⁻¹ * (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F)) * (Cc * x) := by ring
      _ = Cc * x := by rw [hMinv, one_mul]
  have hqu : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((q : F))⁻¹ * (q : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = 1 := by
    rw [← map_natCast (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)), ← map_mul, inv_mul_cancel₀ (by simpa using hq0), map_one]
  have hxy : x * y = 1 := by
    have e1 : (q : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (x * y) = (q : AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by rw [← mul_assoc, ← hax, ← hqy]
    calc x * y = (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((q : F))⁻¹ * (q : AutomorphicRepresentationsGL.FiniteAdeles₄ F)) * (x * y) := by rw [hqu, one_mul]
      _ = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((q : F))⁻¹ * ((q : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (x * y)) := by ring
      _ = 1 := by rw [e1, hqu]
  have hyr : y = Cc * ri := by
    calc y = (r * ri) * y := by rw [hrri, one_mul]
      _ = (Cc * ri) * (x * y) := by rw [hrx]; ring
      _ = Cc * ri := by rw [hxy, mul_one]
  refine ⟨c, hqQ, (IwahoriModel.AdelicSimilitudeCharacter.qUnit c hqQ.ne')⁻¹ * ν, by group, ?_, ?_⟩
  · have e : (((((IwahoriModel.AdelicSimilitudeCharacter.qUnit c hqQ.ne')⁻¹ * ν : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ)) : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = Ci * r := rfl
    rw [e, hrx, ← mul_assoc, hCC, one_mul]; exact hx
  · have e : (((((IwahoriModel.AdelicSimilitudeCharacter.qUnit c hqQ.ne')⁻¹ * ν)⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = ri * Cc := by
      rw [_root_.mul_inv_rev, inv_inv]; rfl
    rw [e, mul_comm, ← hyr]; exact hy

end DiagonalUnitaryReduction
end IwahoriModel.UnitaryUniformisation
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace IwahoriModel
namespace BasePullbackSquare
theorem exists_isPullback_lift_of_comp {𝒞 : Type*} [Category 𝒞] {E X Y Z W P : 𝒞} {g : E ⟶ X} {fe : E ⟶ Y} {f : X ⟶ Z} {m : Y ⟶ Z}
    (h : IsPullback g fe f m) {s : W ⟶ Y} {j : P ⟶ X} {q : P ⟶ W} (o : IsPullback j q f (s ≫ m)) :
    ∃ b : P ⟶ E, IsPullback b q fe s ∧ b ≫ g = j := by
  have hw : j ≫ f = (q ≫ s) ≫ m := by rw [Category.assoc]; exact o.w
  refine ⟨h.lift j (q ≫ s) hw, ?_, h.lift_fst _ _ _⟩
  exact IsPullback.of_right (by rw [h.lift_fst]; exact o) (h.lift_snd _ _ _) h
end BasePullbackSquare
theorem twC (h₁ : SG.ShEx) (h₂ : SG.ShField) : ComplexFibreIsModel := by
  intro b i dm X σ
  have hχ : Function.Injective (σ.comp (b.𝒪.subtype.comp b.r)) :=
    σ.injective.comp (Subtype.val_injective.comp b.rinj)
  obtain ⟨SK, jK, SC, jCK, jM, σK, -, -, -, hp, hc, hpt⟩ :=
    SG.ComplexFibreSmooth.exists_generic_and_complex_fibre h₁ h₂ b.inj X.ok X.S (σ.comp (b.𝒪.subtype.comp b.r)) hχ
  have hA : IsPullback (X.A.g ≫ X.a) X.A.fe X.S.f (specMapOfRingHom₂ (b.𝒪.subtype.comp b.r)) := by
    have := X.A.sqe.paste_horiz X.sq
    rwa [SG.ComplexFibreSmooth.specMap_comp_specMap₅] at this
  obtain ⟨bS, hb, hbj⟩ := BasePullbackSquare.exists_isPullback_lift_of_comp hA (s := specMapOfRingHom₂ σ) (j := jCK ≫ jK) (q := SC.f)
    (by rw [SG.ComplexFibreSmooth.specMap_comp_specMap₅]; exact hp)
  refine ⟨SC, bS, hb, fun o y hy => ?_⟩
  have e := hpt ℂ (RingHom.id ℂ) o
  rw [hbj, hc, ← Category.assoc, hy, e]
  rfl
end IwahoriModel
end
end
