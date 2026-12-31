import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.Charts
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.LieFrames
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.FrameFactors
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.FamilyValuations
import Gln.Reciprocity.RegularWeight.Families.CoefficientBaseChange.TransportLemmas
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ModelExistence
import Gln.Reciprocity.RegularWeight.AbelianVarieties.HeckeIsogenies.IsogenyLevelIsomorphisms
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.HeckeMapsAndModels
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace NonPolarizableAndCovers
open IwahoriModel IwahoriModel.IwahoriLevelModel₂ UnitarySimilitudeShimura UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.PointsWithModels Crystallinity Crystallinity.ShimuraVarietyDatum

def IsogPi : Prop := AllFam fun c T L w l ψ i hi S hp X H hN M =>
  ∀ (ob : UnitaryShimuraModels.ModuliObjectBaseChange) (en : ∀ q : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k), ∃ u, UnitaryShimuraModels.IsImageAtLevel₂ i q u) (e : M.X ≅ S.X), M.f = e.hom ≫ S.f →
    ∀ (hLv : ∀ (p : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k)) (u : UnitaryShimuraModels.NaiveModuliObject₂ i Qb), UnitaryShimuraModels.IsImageAtLevel₂ i p u →
      (T.pt (c.b.K i) (L.cls p)).1 ≫ M.j ≫ e.hom ≫ S.c = S.pt (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) u),
    (∀ v p, (M.red v p).1 ≫ e.hom = (Cx.red (X v) hi S hp L H hN p).1) →
    ∀ (ω : UnitaryShimuraModels.Coc S.X) (om : UnitaryShimuraModels.HodgeBundleData S ω) (a0 : (UnitarySimilitudeShimura.Sp Qb ⟶ M.X) → ω.I)
      (ha0 : ∀ x, ⊤ ≤ x ⁻¹ᵁ FrameDeterminantsIsogenyFactors.trU e ω (a0 x)) (ν : Over c.k w → Qb → ℝ), NuAx ν →
    ValAx M (torsionPointValuation L hi S hp X H hN ν) →
    ∀ v p δ a a' (cc : Ew c.k w) (n : ℤ), 0 ≤ n → cw ψ δ⁻¹ = cc • 1 →
      Valued.v cc = WithZero.exp (-n) → ⊤ ≤ (M.red v p).1 ⁻¹ᵁ FrameDeterminantsIsogenyFactors.trU e ω a →
      ⊤ ≤ (M.red v (T.act p δ)).1 ⁻¹ᵁ FrameDeterminantsIsogenyFactors.trU e ω a' →
      ν v (FrameDeterminantsIsogenyFactors.isogFam L e ω en hLv l ob om a0 ha0 p δ) = (c.D.N : ℝ) * n +
        ν v (FrameDeterminantsIsogenyFactors.frFam (FrameDeterminantsIsogenyFactors.trG e ω) a0 ha0 ((T.pt (c.b.K i) (T.act p δ)).1 ≫ M.j) a') -
        ν v (FrameDeterminantsIsogenyFactors.frFam (FrameDeterminantsIsogenyFactors.trG e ω) a0 ha0 ((T.pt (c.b.K i) p).1 ≫ M.j) a)

theorem isogPi_of_rest (h : IsogRest) : IsogPi := by
  intro c T L w l ψ i hi S hp X H hN M hl hs hpr hf ob en e h1 h2 h3 ω om a0 ha0 ν hν hv
  exact (h c T L w l ψ i hi S hp X H hN M hl hs hpr hf ob en e h1 h2 h3 ω om a0 ha0 ν hν hv).isog_pi
end NonPolarizableAndCovers
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace NonPolarizableAndCovers
open IwahoriModel IwahoriModel.IwahoriLevelModel₂ UnitarySimilitudeShimura UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.PointsWithModels Crystallinity Crystallinity.ShimuraVarietyDatum

def IsogReg : Prop := AllFam fun c T L w l ψ i hi S hp X H hN M =>
  ∀ (ob : UnitaryShimuraModels.ModuliObjectBaseChange) (en : ∀ q : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k), ∃ u, UnitaryShimuraModels.IsImageAtLevel₂ i q u) (e : M.X ≅ S.X), M.f = e.hom ≫ S.f →
    ∀ (hLv : ∀ (p : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k)) (u : UnitaryShimuraModels.NaiveModuliObject₂ i Qb), UnitaryShimuraModels.IsImageAtLevel₂ i p u →
      (T.pt (c.b.K i) (L.cls p)).1 ≫ M.j ≫ e.hom ≫ S.c = S.pt (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) u),
    (∀ v p, (M.red v p).1 ≫ e.hom = (Cx.red (X v) hi S hp L H hN p).1) →
    ∀ (ω : UnitaryShimuraModels.Coc S.X) (om : UnitaryShimuraModels.HodgeBundleData S ω) (a0 : (UnitarySimilitudeShimura.Sp Qb ⟶ M.X) → ω.I)
      (ha0 : ∀ x, ⊤ ≤ x ⁻¹ᵁ FrameDeterminantsIsogenyFactors.trU e ω (a0 x)) (ν : Over c.k w → Qb → ℝ), NuAx ν →
    ValAx M (torsionPointValuation L hi S hp X H hN ν) →
    ∀ δ K' (s : T.sm K') (s₀ : T.sm (c.b.K i)) h₁ h₂ a a',
      ∃ Θ : Γ(T.S K', (T.t 1 K' (c.b.K i) s s₀ h₁ ≫ M.j) ⁻¹ᵁ FrameDeterminantsIsogenyFactors.trU e ω a ⊓
        (T.t δ K' (c.b.K i) s s₀ h₂ ≫ M.j) ⁻¹ᵁ FrameDeterminantsIsogenyFactors.trU e ω a'), ∀ p h, evQ (T.pt K' p).1 h Θ =
          FrameDeterminantsIsogenyFactors.isogFam L e ω en hLv l ob om a0 ha0 p δ *
            FrameDeterminantsIsogenyFactors.frFam (FrameDeterminantsIsogenyFactors.trG e ω) a0 ha0 ((T.pt (c.b.K i) p).1 ≫ M.j) a /
              FrameDeterminantsIsogenyFactors.frFam (FrameDeterminantsIsogenyFactors.trG e ω) a0 ha0 ((T.pt (c.b.K i) (T.act p δ)).1 ≫ M.j) a'
end NonPolarizableAndCovers
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace NonPolarizableAndCovers.IntegralFrameLifts
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Om IwahoriModel.IwahoriLevelModel₂.FrameDeterminantsIsogenyFactors

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  {s : 𝓞 k →+* Ω} {A : Type} [CommRing A]

def IntFr (φ : A →+* Ω) {Y : AbS Ω D.g} {iY : D.O →+* End Y} (F : LieFr D s Y iY) : Prop :=
  ∃ (X₀ : AbS A D.g) (i₀ : D.O →+* End X₀) (gA : Y.A ⟶ X₀.A) (d₀ : X₀.Lie) (f₀ : Fin D.N → d₀.V) (c₀ : A),
    IsBC φ X₀ Y gA ∧ (∀ b, Hom.m (End.h (iY b)) ≫ gA = gA ≫ Hom.m (End.h (i₀ b))) ∧ φ c₀ = s (D.τ D.a) ∧
    Om.Fr f₀ ((Adm.LieDifferentialRingHom d₀ lieD_holds).comp i₀ (D.a : D.O)) c₀ ∧ IsTangentBaseChange φ d₀ F.d gA f₀ (fun j => (F.e j).1)

theorem hom_cancel {φ : A →+* Ω} (hφ : Function.Injective φ) {g g' : ℕ} {X : AbS A g} {X' : AbS Ω g}
    {gX : X'.A ⟶ X.A} {Y : AbS A g'} (hb : IsBC φ X X' gX) {u u' : Hom X Y}
    (h : gX ≫ Hom.m u = gX ≫ Hom.m u') : u = u' := by
  have := X.bundle.smooth
  have := Y.bundle.proper
  have : IsSchemeTheoreticallyDominant (spm φ) := AbelianSchemeRigidity.std_spec φ hφ
  have : IsSchemeTheoreticallyDominant gX := IsSchemeTheoreticallyDominant.of_isPullback hb.pb.flip
  exact Hom.ext' (AbelianSchemeRigidity.ext_of_std _ _ Y.f (by rw [Hom.over, Hom.over]) gX h)

theorem det_int {φ : A →+* Ω} (hφ : Function.Injective φ)
    (hext : ∀ (X Y : AbS A D.g) (X' Y' : AbS Ω D.g) (gX : X'.A ⟶ X.A) (gY : Y'.A ⟶ Y.A) (θ : Hom X' Y'),
      IsBC φ X X' gX → IsBC φ Y Y' gY → ∃ θ₀ : Hom X Y, Hom.m θ ≫ gY = gX ≫ Hom.m θ₀)
    {Y Y' : AbS Ω D.g} {iY : D.O →+* End Y} {iY' : D.O →+* End Y'} {F : LieFr D s Y iY} {F' : LieFr D s Y' iY'}
    (hF : IntFr φ F) (hF' : IntFr φ F') (θ : Hom Y Y') (hθ : IsOrderLinearHom iY iY' θ) : detF F F' θ hθ ∈ φ.range := by
  obtain ⟨X₀, i₀, gA, d₀, f₀, c₀, hb, hi, hc, hf, ht⟩ := hF
  obtain ⟨X₀', i₀', gA', d₀', f₀', c₀', hb', hi', hc', hf', ht'⟩ := hF'
  obtain rfl : c₀ = c₀' := hφ (hc.trans hc'.symm)
  have hx := hext X₀ X₀' Y Y' gA gA' θ hb hb'
  obtain ⟨θ₀, h₀⟩ := hx
  have hl₀ : IsOrderLinearHom i₀ i₀' θ₀ := fun b => hom_cancel hφ hb (by
    have e := congrArg Hom.m (hθ b)
    simp only [Hom.comp_m] at e ⊢
    rw [← Category.assoc, ← hi, Category.assoc, ← h₀, ← Category.assoc, e, Category.assoc, hi', ← Category.assoc, h₀,
      Category.assoc])
  have hD := (lieD_holds A D.g D.g X₀ X₀' d₀ d₀' θ₀).exists
  obtain ⟨D₀, hD₀⟩ := hD
  have hp := d_plus hl₀ hD₀ (Dv := (Adm.LieDifferentialRingHom d₀ lieD_holds).comp i₀) (Dv' := (Adm.LieDifferentialRingHom d₀' lieD_holds).comp i₀')
    (fun b => Adm.isD_Dv d₀ lieD_holds (i₀ b)) (fun b => Adm.isD_Dv d₀' lieD_holds (i₀' b)) (D.a : D.O) c₀
  have hm : ∀ j, ∃ m : Fin D.N → A, ∑ l, m l • f₀' l = D₀ (f₀ j) := fun j =>
    (Submodule.mem_span_range_iff_exists_fun A).1 (by
      rw [hf'.2]; exact hp _ (by rw [← hf.2]; exact Submodule.subset_span ⟨j, rfl⟩))
  choose m hm using hm
  have t1 : IsTangentBaseChange φ d₀' F'.d gA' (fun j => D₀ (f₀ j)) (fun j => dOf F F' θ (F.e j).1) :=
    tangentBaseChange_iff_forall.2 fun j => tan_D h₀ hD₀ (dOf_spec F F' θ) (tangentBaseChange_iff_forall.1 ht j)
  have t2 := tan_lin hb' t1 ht' m (fun j => (hm j).symm)
  refine ⟨(Matrix.of m).det, ?_⟩
  unfold detF
  rw [detIn_eq, ← Matrix.det_transpose, RingHom.map_det]
  congr 1
  ext j l
  rw [LinearMap.toMatrix_apply]
  have hF : (dOf F F' θ).restrict (d_plus hθ (dOf_spec F F' θ) F.hD F'.hD (D.a : D.O) _) (F.e l) =
      ∑ r, φ (m l r) • F'.e r := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    exact t2 l
  rw [hF, map_sum]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp

variable {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} {S : Sh i s₀} {ω : Coc S.X}

theorem frAt_int (ob : ModuliObjectBaseChange) (hs : IsUnit (s₀ D.dis)) (om : HodgeBundleData S ω) (a : ω.I) (x : Sp Ω ⟶ S.X)
    (h : ⊤ ≤ x ⁻¹ᵁ ω.U a) (s : R →+* Ω) (v : NaiveModuliObject₂ i Ω) (hv : x ≫ S.c = S.pt s v) (e : v.X.Lie)
    (φ : A →+* Ω) (y : Sp A ⟶ S.X) (hy : ⊤ ≤ y ⁻¹ᵁ ω.U a) (hxy : spm φ ≫ y = x) :
    IntFr φ (frAt ob hs om a x h s v hv e) := by
  have hI := (isFr_at ob om a x h s v hv e).choose_spec.choose_spec
  have h0 := fr_ex ob (chartOfHodgeBundleData om a).C (ev y _ hy)
  obtain ⟨v₀, e₀, g₀, b₀, h₀, -⟩ := h0
  have hev : φ.comp (ev y _ hy) = ev x _ h := (ev_of (ω.aff a) _ h (by
    rw [SpecialisationMapLemmas.specMap_comp₂₄, Category.assoc, ev_spec, hxy])).symm
  have h1 := moduli_localBaseChange_cancel h₀.1 hI.1 hev
  obtain ⟨G, hG, nG⟩ := h1
  have t := tan_cancel h₀.1.b.bc nG.b.bc h₀.2 (by rw [hG, hev]; exact hI.2)
  have hsx : (ev x _ h).comp (chartOfHodgeBundleData om a).str = s :=
    str_ev (chartOfHodgeBundleData om a) (by rw [ev_spec x (ω.aff a) h, ← Category.assoc, hv, S.pt_over])
  refine ⟨v₀.X, v₀.ι, G, e₀, b₀, _, nG.b.bc, nG.ι, ?_, fr_of hs (chartOfHodgeBundleData om a) h₀ (Adm.isD_Dv e₀ lieD_holds (v₀.ι D.a)), ?_⟩
  · rw [← hsx, ← hev]; rfl
  · have : (fun j => ((frAt ob hs om a x h s v hv e).e j).1) =
        (isFr_at ob om a x h s v hv e).choose_spec.choose := funext fun j =>
      frOf_e (s := s.comp s₀) _ _ _ (frAt_fr ob hs om a x h s v hv e) j
    rw [this]
    exact t

theorem frLift_int (ob : ModuliObjectBaseChange) (hs : IsUnit (s₀ D.dis)) (om : HodgeBundleData S ω) {a a' : ω.I} {x x' : Sp Ω ⟶ S.X}
    (h : ⊤ ≤ x ⁻¹ᵁ ω.U a) (h' : ⊤ ≤ x' ⁻¹ᵁ ω.U a') (s : R →+* Ω) (u u' : NaiveModuliObject₂ i Ω)
    (hv : x ≫ S.c = S.pt s u) (hv' : x' ≫ S.c = S.pt s u') (e : u.X.Lie) (e' : u'.X.Lie)
    {Y Y' : AbS Ω D.g} {iY : D.O →+* End Y} {iY' : D.O →+* End Y'} (θ : Hom Y u.X) [IsIso (Hom.m θ)]
    (hl : IsOrderLinearHom iY u.ι θ) (θ' : Hom Y' u'.X) [IsIso (Hom.m θ')] (hl' : IsOrderLinearHom iY' u'.ι θ') (d : Y.Lie) (d' : Y'.Lie)
    (P : Ω → Prop) (hP : ∀ (β : Hom u.X u'.X) (hβ : IsOrderLinearHom u.ι u'.ι β),
      P (detF (frAt ob hs om a x h s u hv e) (frAt ob hs om a' x' h' s u' hv' e') β hβ))
    (α : Hom Y Y') (hα : IsOrderLinearHom iY iY' α) :
    P (detF (frLift ob hs om a x h s u hv e θ hl d) (frLift ob hs om a' x' h' s u' hv' e' θ' hl' d') α hα) := by
  have hi := Lvc.exists_inv θ
  obtain ⟨ψ, hψ⟩ := hi
  have hc : Hom.comp (Hom.comp θ' (Hom.comp α ψ)) θ = Hom.comp θ' α := Hom.ext' (by simp [Hom.comp_m, hψ])
  have hlψ : IsOrderLinearHom u.ι iY ψ := fun b => Hom.ext' (by
    have e := congrArg Hom.m (hl b)
    simp only [Hom.comp_m, hψ] at e ⊢
    rw [IsIso.eq_inv_comp, ← Category.assoc, ← e, Category.assoc, IsIso.hom_inv_id, Category.comp_id])
  have hlA := orderLinear_comp₂ (orderLinear_comp₂ hlψ hα) hl'
  have p1 : detF (frLift ob hs om a x h s u hv e θ hl d) (frAt ob hs om a x h s u hv e) θ hl = 1 :=
    frameDet_pullbackFrame_eq_one θ hl e _ (hs.map s) _ d
  have p2 : detF (frLift ob hs om a' x' h' s u' hv' e' θ' hl' d') (frAt ob hs om a' x' h' s u' hv' e') θ' hl' = 1 :=
    frameDet_pullbackFrame_eq_one θ' hl' e' _ (hs.map s) _ d'
  have c1 := frameDet_comp (frLift ob hs om a x h s u hv e θ hl d) (frAt ob hs om a x h s u hv e)
    (frAt ob hs om a' x' h' s u' hv' e') hl hlA
  have c2 := frameDet_comp (frLift ob hs om a x h s u hv e θ hl d) (frLift ob hs om a' x' h' s u' hv' e' θ' hl' d')
    (frAt ob hs om a' x' h' s u' hv' e') hα hl'
  rw [p1, mul_one] at c1
  rw [p2, one_mul] at c2
  rw [← c2, ← frameDet_congr _ _ hc (orderLinear_comp₂ hl hlA) (orderLinear_comp₂ hα hl'), c1]
  exact hP _ _

theorem lieDet_cast {s s' : 𝓞 k →+* Ω} {g : ℕ} {X Y : AbS Ω g} {i : D.O →+* End X} {i' : D.O →+* End Y}
    (h : s = s') (F : LieFr D s X i) (G : LieFr D s Y i') (φ : Hom X Y) (hφ : IsOrderLinearHom i i' φ) :
    detF (F.castFrame h) (G.castFrame h) φ hφ = detF F G φ hφ := by
  subst h; rfl
end NonPolarizableAndCovers.IntegralFrameLifts
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
noncomputable section
namespace NonPolarizableAndCovers.IntegralFrameAtPoint
open IwahoriModel IwahoriModel.IwahoriLevelModel₂ UnitarySimilitudeShimura UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.PointsWithModels Crystallinity Crystallinity.ShimuraVarietyDatum IwahoriModel.IwahoriLevelModel₂.FrameDeterminantsIsogenyFactors NonPolarizableAndCovers.IntegralFrameLifts

theorem top_of_res {A κ : Type} [CommRing A] [IsLocalRing A] [Field κ] (ρ : A →+* κ) [IsLocalHom ρ] {Z : UnitaryShimuraModels.SmallScheme₄}
    (y : UnitaryShimuraModels.Sp A ⟶ Z) (U : Z.Opens) (h : ⊤ ≤ (UnitaryShimuraModels.spm ρ ≫ y) ⁻¹ᵁ U) : ⊤ ≤ y ⁻¹ᵁ U := by
  have h1 : (UnitaryShimuraModels.spm ρ ≫ y) (IsLocalRing.closedPoint κ) ∈ U := h (Set.mem_univ _)
  have h2 : (UnitaryShimuraModels.spm ρ) (IsLocalRing.closedPoint κ) = IsLocalRing.closedPoint A := by
    have : IsLocalHom (CommRingCat.ofHom ρ).hom := inferInstanceAs (IsLocalHom ρ)
    exact Spec_closedPoint (f := CommRingCat.ofHom ρ)
  rw [Scheme.Hom.comp_apply, h2] at h1
  exact (Scheme.preimage_eq_top_of_closedPoint_mem (R := CommRingCat.of A) y h1).ge

theorem top_pre {Z Z' Z'' : UnitaryShimuraModels.SmallScheme₄} (f : Z ⟶ Z') (y : Z' ⟶ Z'') (U : Z''.Opens) (h : ⊤ ≤ y ⁻¹ᵁ U) :
    ⊤ ≤ (f ≫ y) ⁻¹ᵁ U := by
  rw [Scheme.Hom.comp_preimage, top_le_iff.1 h]; exact le_rfl

variable {c : UnitaryAlgebraSetting} {T : UnitarySimilitudeShimura.Tower c.C c.I} (L : ShimuraTowerIdentification₂ c T) {w : Pl c.k} {l : Loc c.D w} {ψ : Spl c.B c.D.N w}
  {i : Lev c.D} (hi : l.Good i) {S : Sh i (sW w)} (hp : IsProper S.f) {v : UnitarySimilitudeShimura.Over c.k w} (X : Cx l v) (H : PointsWithModels.Hy)
  (hN : HNd l) {M : UnitarySimilitudeShimura.Model T c.E₀ (c.b.K i) ψ} (e : M.X ≅ S.X) (ω : UnitaryShimuraModels.Coc S.X)

theorem ext_pt (hLv : ∀ (p : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k)) (u : UnitaryShimuraModels.NaiveModuliObject₂ i Qb), UnitaryShimuraModels.IsImageAtLevel₂ i p u →
      (T.pt (c.b.K i) (L.cls p)).1 ≫ M.j ≫ e.hom ≫ S.c = S.pt (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) u) (p : T.Pt) (U : S.X.Opens)
    (hU : ⊤ ≤ (Cx.red X hi S hp L H hN p).1 ⁻¹ᵁ U) :
    ∃ (B : (X.ctx hi).B) (y : UnitaryShimuraModels.Sp B.O ⟶ S.X), UnitaryShimuraModels.spm B.O.subtype ≫ y = ptOf e p ∧ ⊤ ≤ y ⁻¹ᵁ U := by
  have rc := H.rc _ (X.primeProjectiveModelSetting hi S hp)
  have h0 := rc.2.2.1 ((Cx.fam X hi S hp L H hN).P p)
  obtain ⟨B, y, -, o⟩ := h0
  have hr := (rc.2.2.2.1 B _ y o).2
  have hz := (rc.1 _).unique hr ((Cx.fam X hi S hp L H hN).hz p)
  obtain ⟨u, r₀, h1, -, -, h4⟩ := o
  have h4' : UnitaryShimuraModels.spm B.O.subtype ≫ y ≫ S.c = S.pt (X.𝒪.subtype.comp X.r) u := h4
  have h5 := hLv (Cx.sec L p) u h1
  have := S.cl
  refine ⟨B, y, ?_, ?_⟩
  · rw [← cancel_mono S.c, Category.assoc, h4', Cx.r_toQ, ← h5, Cx.cls_sec]
    simp [ptOf]
  · have h6 := top_pre (UnitaryShimuraModels.spm X.ρ.symm.toRingHom) _ U hU
    have h7 : UnitaryShimuraModels.spm X.ρ.symm.toRingHom ≫ (Cx.red X hi S hp L H hN p).1 = (Cx.fam X hi S hp L H hN).z p := by
      show UnitaryShimuraModels.spm X.ρ.symm.toRingHom ≫ UnitaryShimuraModels.spm X.ρ.toRingHom ≫ _ = _
      rw [← Category.assoc, Cx.ρ1, Category.id_comp]
    rw [h7, ← hz] at h6
    have : IsLocalHom ((IsLocalRing.residue X.𝒪).comp B.inc) := RingHom.isLocalHom_comp _ _
    exact top_of_res ((IsLocalRing.residue X.𝒪).comp B.inc) y U h6

theorem frameAt_int (en : ∀ q : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k), ∃ u, UnitaryShimuraModels.IsImageAtLevel₂ i q u)
    (hLv : ∀ (p : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k)) (u : UnitaryShimuraModels.NaiveModuliObject₂ i Qb), UnitaryShimuraModels.IsImageAtLevel₂ i p u →
      (T.pt (c.b.K i) (L.cls p)).1 ≫ M.j ≫ e.hom ≫ S.c = S.pt (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) u)
    (ob : UnitaryShimuraModels.ModuliObjectBaseChange) (om : UnitaryShimuraModels.HodgeBundleData S ω) (p p' : T.Pt) (a a' : ω.I)
    (hU : ⊤ ≤ (Cx.red X hi S hp L H hN p).1 ⁻¹ᵁ ω.U a) (hU' : ⊤ ≤ (Cx.red X hi S hp L H hN p').1 ⁻¹ᵁ ω.U a')
    (h : ⊤ ≤ ptOf e p ⁻¹ᵁ ω.U a) (h' : ⊤ ≤ ptOf e p' ⁻¹ᵁ ω.U a')
    (α : Hom (liftOf L p).X (liftOf L p').X) (hα : IsOrderLinearHom (liftOf L p).i (liftOf L p').i α) :
    detF (frameAt L e ω en hLv l ob om a p h) (frameAt L e ω en hLv l ob om a' p' h') α hα ∈ X.𝒪 := by
  have e1 := ext_pt L hi hp X H hN e hLv p _ hU
  have e2 := ext_pt L hi hp X H hN e hLv p' _ hU'
  obtain ⟨B, y, hy, hyU⟩ := e1
  obtain ⟨B', y', hy', hyU'⟩ := e2
  have e3 := (H.rd.db (X.ctx hi)).1 B B' ∅
  obtain ⟨B₂, hSH, h1, h2, -⟩ := e3
  unfold frameAt
  rw [lieDet_cast]
  refine frLift_int ob _ om h h' _ _ _ _ _ _ _ _ _ _ _ _ _ (fun x => x ∈ X.𝒪) (fun β hβ => ?_) α hα
  have hd := det_int (φ := B₂.O.subtype) Subtype.val_injective
    (fun X₁ Y₁ X' Y' gX gY θ b1 b2 => (H.rd.db (X.ctx hi)).2.2.2 B₂ _ _ X₁ Y₁ X' Y' gX gY θ hSH b1 b2)
    (frAt_int ob (UnitaryShimuraModels.IntegralPointsContraction.isUnit_dis_of_ov l (FrameDeterminantsIsogenyFactors.localizationMap_liesOver l)) om a _ h (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) _ (ptOf_pt hLv p)
      (lieEx_holds Qb _ (objOf L en p).X).1.some B₂.O.subtype (UnitaryShimuraModels.spm (Subring.inclusion h1) ≫ y) (top_pre _ _ _ hyU)
      (by rw [← hy, ← Category.assoc, ← SpecialisationMapLemmas.specMap_comp₂₄]; rfl))
    (frAt_int ob (UnitaryShimuraModels.IntegralPointsContraction.isUnit_dis_of_ov l (FrameDeterminantsIsogenyFactors.localizationMap_liesOver l)) om a' _ h' (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) _ (ptOf_pt hLv p')
      (lieEx_holds Qb _ (objOf L en p').X).1.some B₂.O.subtype (UnitaryShimuraModels.spm (Subring.inclusion h2) ≫ y') (top_pre _ _ _ hyU')
      (by rw [← hy', ← Category.assoc, ← SpecialisationMapLemmas.specMap_comp₂₄]; rfl)) β hβ
  obtain ⟨x, hx⟩ := hd
  have : (B₂.inc x : Qb) ∈ X.𝒪 := (B₂.inc x).2
  rw [B₂.inc_val] at this
  exact hx ▸ this

theorem pt_top (hLv : ∀ (p : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k)) (u : UnitaryShimuraModels.NaiveModuliObject₂ i Qb), UnitaryShimuraModels.IsImageAtLevel₂ i p u →
      (T.pt (c.b.K i) (L.cls p)).1 ≫ M.j ≫ e.hom ≫ S.c = S.pt (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) u) (p : T.Pt) (U : S.X.Opens)
    (hU : ⊤ ≤ (Cx.red X hi S hp L H hN p).1 ⁻¹ᵁ U) : ⊤ ≤ ptOf e p ⁻¹ᵁ U := by
  have e1 := ext_pt L hi hp X H hN e hLv p _ hU
  obtain ⟨B, y, hy, hyU⟩ := e1
  rw [← hy]; exact top_pre _ _ _ hyU
end NonPolarizableAndCovers.IntegralFrameAtPoint
end
end
section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace NonPolarizableAndCovers.IsogenyLiftUniqueness
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Om NumberField CategoryTheory AlgebraicGeometry IwahoriModel.IwahoriLevelModel₂.FrameDeterminantsIsogenyFactors

section
variable {T T' : Type} [CommRing T] [CommRing T'] {g g' : ℕ}
theorem lift_ex {σ : T →+* T'} {X : AbS T g} {X' : AbS T' g} {Y : AbS T g'} {Y' : AbS T' g'} {gX : X'.A ⟶ X.A}
    {gY : Y'.A ⟶ Y.A} (hX : IsBC σ X X' gX) (hY : IsBC σ Y Y' gY) (φ : Hom X Y) :
    ∃ φ' : Hom X' Y', Hom.m φ' ≫ gY = gX ≫ Hom.m φ := by
  obtain ⟨b, hb⟩ := bcHom_holds T T' σ g g' X X' gX Y Y' gY hX hY
  exact ⟨b φ, (hb φ).1⟩

theorem lift_uniq {σ : T →+* T'} {X : AbS T g} {X' : AbS T' g} {Y : AbS T g'} {Y' : AbS T' g'} {gX : X'.A ⟶ X.A}
    {gY : Y'.A ⟶ Y.A} (hX : IsBC σ X X' gX) (hY : IsBC σ Y Y' gY) {φ : Hom X Y} {a b : Hom X' Y'}
    (ha : Hom.m a ≫ gY = gX ≫ Hom.m φ) (hb : Hom.m b ≫ gY = gX ≫ Hom.m φ) : a = b := by
  obtain ⟨c, hc⟩ := bcHom_holds T T' σ g g' X X' gX Y Y' gY hX hY
  rw [(hc φ).2 a ha, (hc φ).2 b hb]

theorem lift_comp {X X' Y Y' Z Z' : SmallScheme₄} {a : X ⟶ Y} {a' : X' ⟶ Y'} {b : Y ⟶ Z} {b' : Y' ⟶ Z'} {gX : X' ⟶ X}
    {gY : Y' ⟶ Y} {gZ : Z' ⟶ Z} (h : a' ≫ gY = gX ≫ a) (h' : b' ≫ gZ = gY ≫ b) :
    (a' ≫ b') ≫ gZ = gX ≫ a ≫ b := by
  rw [Category.assoc, h', reassoc_of% h]
end

variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem mat_ex {A : Type} [CommRing A] {g : ℕ} {X Y : AbS A g} {ι : D.O →+* End X} {ι' : D.O →+* End Y} {Φ : Hom X Y}
    (h : IsOrderLinearHom ι ι' Φ) (d : X.Lie) (d' : Y.Lie) {c : A} {b : Fin D.N → d.V} {b' : Fin D.N → d'.V}
    (hb : Fr b ((Adm.LieDifferentialRingHom d lieD_holds).comp ι (D.a : D.O)) c) (hb' : Fr b' ((Adm.LieDifferentialRingHom d' lieD_holds).comp ι' (D.a : D.O)) c) :
    ∃ (Dφ : d.V →ₗ[A] d'.V) (N : Matrix (Fin D.N) (Fin D.N) A), Lie.IsDifferentialOf d d' Φ Dφ ∧
      ∀ j, Dφ (b j) = ∑ l, N j l • b' l := by
  obtain ⟨Dφ, hD, -⟩ := lieD_holds A g g X Y d d' Φ
  have key := d_plus h hD (Dv := (Adm.LieDifferentialRingHom d lieD_holds).comp ι) (Dv' := (Adm.LieDifferentialRingHom d' lieD_holds).comp ι')
    (fun c => Adm.isD_Dv d lieD_holds (ι c)) (fun c => Adm.isD_Dv d' lieD_holds (ι' c)) (D.a : D.O) c
  have e1 : ∀ j, ∃ r : Fin D.N → A, ∑ l, r l • b' l = Dφ (b j) := fun j =>
    (Submodule.mem_span_range_iff_exists_fun A).1 (by
      rw [hb'.2]; apply key; rw [← hb.2]; exact Submodule.subset_span ⟨j, rfl⟩)
  choose m hm using e1
  exact ⟨Dφ, Matrix.of m, hD, fun j => (hm j).symm⟩

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

theorem lieDet_frOf_eq_det {s : 𝓞 k →+* Ω} {g : ℕ} {X Y : AbS Ω g} (ι : D.O →+* End X) (ι' : D.O →+* End Y) (d : X.Lie)
    (d' : Y.Lie) (b : Fin D.N → d.V) (b' : Fin D.N → d'.V)
    (hb : Fr b ((Adm.LieDifferentialRingHom d lieD_holds).comp ι (D.a : D.O)) (s (D.τ D.a)))
    (hb' : Fr b' ((Adm.LieDifferentialRingHom d' lieD_holds).comp ι' (D.a : D.O)) (s (D.τ D.a))) {Φ : Hom X Y} (h : IsOrderLinearHom ι ι' Φ)
    {Dφ : d.V →ₗ[Ω] d'.V} (hD : Lie.IsDifferentialOf d d' Φ Dφ) (m : Matrix (Fin D.N) (Fin D.N) Ω)
    (hm : ∀ j, Dφ (b j) = ∑ l, m j l • b' l) :
    detF (frOf D s ι d b hb) (frOf D s ι' d' b' hb') Φ h = m.det := by
  obtain rfl : Dφ = dOf (frOf D s ι d b hb) (frOf D s ι' d' b' hb') Φ :=
    isDifferential_unique₂ hD (dOf_spec (frOf D s ι d b hb) (frOf D s ι' d' b' hb') Φ)
  unfold detF
  rw [detIn_eq, ← Matrix.det_transpose]
  congr 1
  ext j l
  rw [Matrix.transpose_apply, LinearMap.toMatrix_apply]
  have hF : ∀ hh, (dOf (frOf D s ι d b hb) (frOf D s ι' d' b' hb') Φ).restrict hh ((frOf D s ι d b hb).e j) =
      ∑ r, m j r • (frOf D s ι' d' b' hb').e r := fun hh => by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    rw [LinearMap.restrict_coe_apply, frOf_e, hm]
    exact Finset.sum_congr rfl (fun r _ => by rw [frOf_e])
  rw [hF, map_sum]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem lieDet_castS {s s' : 𝓞 k →+* Ω} (e : s = s') {g : ℕ} {X Y : AbS Ω g} {ι : D.O →+* End X} {ι' : D.O →+* End Y}
    (F : LieFr D s X ι) (G : LieFr D s Y ι') (φ : Hom X Y) (h : IsOrderLinearHom ι ι' φ) :
    detF (F.castFrame e) (G.castFrame e) φ h = detF F G φ h := by
  subst e; rfl

variable {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} {S : Sh i s₀} {ω : Coc S.X}

theorem det_pt (ob : ModuliObjectBaseChange) (hs : IsUnit (s₀ D.dis)) (om : HodgeBundleData S ω) (a a' : ω.I) {A : Type} [CommRing A]
    {r₁ : Γ(S.X, ω.U a) →+* A} {r₂ : Γ(S.X, ω.U a') →+* A} {u₁ u₂ : NaiveModuliObject₂ i A} {d₁ : u₁.X.Lie} {d₂ : u₂.X.Lie}
    {g₁ g₂ b₁ b₂} (h₁ : IsFr (chartOfHodgeBundleData om a).C r₁ u₁ d₁ g₁ b₁) (h₂ : IsFr (chartOfHodgeBundleData om a').C r₂ u₂ d₂ g₂ b₂)
    {Φ : Hom u₁.X u₂.X} (hΦ : IsOrderLinearHom u₁.ι u₂.ι Φ) {Dφ : d₁.V →ₗ[A] d₂.V} (hD : Lie.IsDifferentialOf d₁ d₂ Φ Dφ)
    {N : Matrix (Fin D.N) (Fin D.N) A} (hN : ∀ j, Dφ (b₁ j) = ∑ l, N j l • b₂ l) (σ : A →+* Ω)
    (x x' : Sp Ω ⟶ S.X) (h : ⊤ ≤ x ⁻¹ᵁ ω.U a) (h' : ⊤ ≤ x' ⁻¹ᵁ ω.U a') (e₁ : σ.comp r₁ = ev x _ h)
    (e₂ : σ.comp r₂ = ev x' _ h') (s : R →+* Ω) (v v' : NaiveModuliObject₂ i Ω) (hv : x ≫ S.c = S.pt s v)
    (hv' : x' ≫ S.c = S.pt s v') (e : v.X.Lie) (e' : v'.X.Lie) :
    ∃ (G₁ : v.X.A ⟶ u₁.X.A) (G₂ : v'.X.A ⟶ u₂.X.A) (Φ' : Hom v.X v'.X) (hl : IsOrderLinearHom v.ι v'.ι Φ'),
      u₁.IsNaiveObjectBaseChange₂ σ v G₁ ∧ u₂.IsNaiveObjectBaseChange₂ σ v' G₂ ∧ Hom.m Φ' ≫ G₂ = G₁ ≫ Hom.m Φ ∧
      detF (frAt ob hs om a x h s v hv e) (frAt ob hs om a' x' h' s v' hv' e') Φ' hl = σ N.det := by
  have hI := (isFr_at ob om a x h s v hv e).choose_spec.choose_spec
  have hI' := (isFr_at ob om a' x' h' s v' hv' e').choose_spec.choose_spec
  obtain ⟨G₁, c₁, n₁⟩ := moduli_localBaseChange_cancel h₁.1 hI.1 e₁
  obtain ⟨G₂, c₂, n₂⟩ := moduli_localBaseChange_cancel h₂.1 hI'.1 e₂
  have t₁ : IsTangentBaseChange σ d₁ e G₁ b₁ (isFr_at ob om a x h s v hv e).choose_spec.choose :=
    tan_cancel h₁.1.b.bc n₁.b.bc h₁.2 (by rw [c₁, e₁]; exact hI.2)
  have t₂ : IsTangentBaseChange σ d₂ e' G₂ b₂ (isFr_at ob om a' x' h' s v' hv' e').choose_spec.choose :=
    tan_cancel h₂.1.b.bc n₂.b.bc h₂.2 (by rw [c₂, e₂]; exact hI'.2)
  have B₁ := baseChange_of_localBaseChange n₁
  have B₂ := baseChange_of_localBaseChange n₂
  obtain ⟨Φ', hΦ'⟩ := lift_ex B₁.1 B₂.1 Φ
  have hl : IsOrderLinearHom v.ι v'.ι Φ' := fun b => by
    refine lift_uniq B₁.1 B₂.1 (φ := Hom.comp Φ (End.h (u₁.ι b))) (lift_comp (B₁.2.1 b) hΦ') ?_
    rw [hΦ b]
    exact lift_comp hΦ' (B₂.2.1 b)
  obtain ⟨D', hD', -⟩ := lieD_holds Ω D.g D.g v.X v'.X e e' Φ'
  have t₃ : IsTangentBaseChange σ d₂ e' G₂ (fun j => Dφ (b₁ j))
      (fun j => D' ((isFr_at ob om a x h s v hv e).choose_spec.choose j)) :=
    tangentBaseChange_iff_forall.2 fun j => tan_D hΦ' hD hD' (tangentBaseChange_iff_forall.1 t₁ j)
  have hm := tan_lin B₂.1 t₃ t₂ (fun j l => N j l) hN
  refine ⟨G₁, G₂, Φ', hl, B₁, B₂, hΦ', ?_⟩
  unfold frAt
  rw [lieDet_frOf_eq_det _ _ _ _ _ _ _ _ hl hD' (N.map σ) hm]
  exact (RingHom.map_det σ N).symm

theorem lieDet_conj {s : 𝓞 k →+* Ω} {g : ℕ} {X X' Y Y' : AbS Ω g} {ι : D.O →+* End X} {ι' : D.O →+* End X'}
    {κ : D.O →+* End Y} {κ' : D.O →+* End Y'} (F : LieFr D s X ι) (F' : LieFr D s X' ι') (G : LieFr D s Y κ)
    (G' : LieFr D s Y' κ') {θ : Hom X Y} {θ' : Hom X' Y'} {φ : Hom X X'} {Φ : Hom Y Y'} (l : IsOrderLinearHom ι κ θ)
    (l' : IsOrderLinearHom ι' κ' θ') (lφ : IsOrderLinearHom ι ι' φ) (lΦ : IsOrderLinearHom κ κ' Φ) (e : Hom.comp θ' φ = Hom.comp Φ θ)
    (h : detF F G θ l = 1) (h' : detF F' G' θ' l' = 1) : detF F F' φ lφ = detF G G' Φ lΦ := by
  have a1 := frameDet_comp F F' G' lφ l'
  have a2 := frameDet_comp F G G' l lΦ
  rw [h', one_mul, frameDet_congr F G' e _ (orderLinear_comp₂ l lΦ), a2, h, mul_one] at a1
  exact a1.symm

theorem orderLinear_inverse {T : Type} [CommRing T] {g : ℕ} {X Y : AbS T g} {O : Type} [Ring O] {a : O →+* End X}
    {b : O →+* End Y} {θ : Hom X Y} {ι : Hom Y X} [IsIso (Hom.m θ)] (hι : Hom.m ι = inv (Hom.m θ))
    (h : IsOrderLinearHom a b θ) : IsOrderLinearHom b a ι := fun c => by
  have e := congrArg Hom.m (h c)
  simp only [Hom.comp_m] at e
  apply Hom.ext'
  simp only [Hom.comp_m, hι]
  rw [← cancel_mono (Hom.m θ), Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.assoc, e,
    IsIso.inv_hom_id_assoc]
end NonPolarizableAndCovers.IsogenyLiftUniqueness
end
end
section
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain
noncomputable section
namespace NonPolarizableAndCovers
open UnitarySimilitudeShimura UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.PointsWithModels LevelIsogenyConditions

def IsogPtsK : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (δ : D.G) (K : Type)
  [Field K] [CharZero K] (s₀ : 𝓞 k →+* K) (S : Sh i s₀) (S' : Sh i' s₀) (a : S'.X ⟶ S.X),
  Function.Injective s₀ → (∀ a ∈ i'.K, δ⁻¹ * a * δ ∈ i.K) → IsHeckeMap₂ S' S δ a →
  ∃ m n : ℕ, 0 < m ∧ m ∣ n ∧ 0 < n ∧ ∀ (T : Type) [CommRing T] (x : UnitaryShimuraModels.Sp T ⟶ S'.X) (s : K →+* T) (u : NaiveModuliObject₂ i' T)
    (u' : NaiveModuliObject₂ i T), x ≫ S'.c = S'.pt s u → x ≫ a ≫ S.c = S.pt s u' →
    ∃ (φ : Hom u.X u'.X) (ψ : Hom u'.X u.X), IsOrderLinearHom u.ι u'.ι φ ∧ IsOrderLinearHom u'.ι u.ι ψ ∧ Hom.comp ψ φ = n • Hom.id _ ∧
      Hom.comp φ ψ = n • Hom.id _ ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (σ : T →+* Ω) (s₁ : K →+* Ω), s₁ = σ.comp s →
        ∀ (v : NaiveModuliObject₂ i' Ω) (v' : NaiveModuliObject₂ i Ω) (g : v.X.A ⟶ u.X.A) (g' : v'.X.A ⟶ u'.X.A) (φΩ : Hom v.X v'.X)
        (p p' : InfiniteLevelPoint₂ D (s₁.comp s₀)) (θ : Hom p.X v.X) (θ' : Hom p'.X v'.X), u.IsNaiveObjectBaseChange₂ σ v g → u'.IsNaiveObjectBaseChange₂ σ v' g' →
        Hom.m φΩ ≫ g' = g ≫ Hom.m φ → Rel δ p p' → IsLevelImageBy i' p v θ → IsLevelImageBy i p' v' θ' →
        ∀ y, Hom.app φΩ _ (Hom.app θ _ (p.μ.η (δ • y))) = Hom.app θ' _ (p'.μ.η (m • y))

def GenId : Prop := ∀ (c : UnitaryAlgebraSetting) (T : UnitarySimilitudeShimura.Tower c.C c.I) (L : ShimuraTowerIdentification₂ c T) (w : Pl c.k) (l : Loc c.D w)
  (ψ : Spl c.B c.D.N w) (i : Lev c.D) (hi : l.Good i) (S : Sh i (sW w)) (M : UnitarySimilitudeShimura.Model T c.E₀ (c.b.K i) ψ)
  (e : M.X ≅ S.X), M.f = e.hom ≫ S.f →
  (∀ (p : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k)) (u : UnitaryShimuraModels.NaiveModuliObject₂ i Qb), UnitaryShimuraModels.IsImageAtLevel₂ i p u →
    (T.pt (c.b.K i) (L.cls p)).1 ≫ M.j ≫ e.hom ≫ S.c = S.pt (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) u) →
  ∃ (SK : Sh i (algebraMap (𝓞 c.k) c.k)) (ε : T.S (c.b.K i) ≅ SK.X), IsTowerModelIso L SK ε ∧
    ∀ (A : Type) [CommRing A] (s : c.k →+* A) (u : NaiveModuliObject₂ i A) (x : UnitaryShimuraModels.Sp A ⟶ T.S (c.b.K i)), x ≫ T.f _ = UnitaryShimuraModels.spm s →
      x ≫ M.j ≫ e.hom ≫ S.c = S.pt (s.comp (UnitarySimilitudeShimura.LocalizedIntegers.toK w)) u → x ≫ ε.hom ≫ SK.c = SK.pt s u

def FamIsog : Prop := ∀ (c : UnitaryAlgebraSetting) (T : UnitarySimilitudeShimura.Tower c.C c.I) (L : ShimuraTowerIdentification₂ c T) (w : Pl c.k) (l : Loc c.D w)
  (ψ : Spl c.B c.D.N w) (i : Lev c.D) (hi : l.Good i) (S : Sh i (sW w)) (M : UnitarySimilitudeShimura.Model T c.E₀ (c.b.K i) ψ)
  (e : M.X ≅ S.X), M.f = e.hom ≫ S.f →
  (∀ (p : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k)) (u : UnitaryShimuraModels.NaiveModuliObject₂ i Qb), UnitaryShimuraModels.IsImageAtLevel₂ i p u →
    (T.pt (c.b.K i) (L.cls p)).1 ≫ M.j ≫ e.hom ≫ S.c = S.pt (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) u) →
  ∀ δ K' (s' : T.sm K') (s₀ : T.sm (c.b.K i)) h₁ h₂, ∃ m : ℕ, 0 < m ∧
    ∀ (A : Type) [CommRing A] (y : UnitaryShimuraModels.Sp A ⟶ T.S K') (s : c.k →+* A) (u₁ u₂ : NaiveModuliObject₂ i A), y ≫ T.f K' = UnitaryShimuraModels.spm s →
      y ≫ T.t 1 K' (c.b.K i) s' s₀ h₁ ≫ M.j ≫ e.hom ≫ S.c = S.pt (s.comp (UnitarySimilitudeShimura.LocalizedIntegers.toK w)) u₁ →
      y ≫ T.t δ K' (c.b.K i) s' s₀ h₂ ≫ M.j ≫ e.hom ≫ S.c = S.pt (s.comp (UnitarySimilitudeShimura.LocalizedIntegers.toK w)) u₂ →
      ∃ Φ : Hom u₁.X u₂.X, IsOrderLinearHom u₁.ι u₂.ι Φ ∧
        ∀ (σ : A →+* Qb) (v₁ v₂ : NaiveModuliObject₂ i Qb) (g₁ : v₁.X.A ⟶ u₁.X.A) (g₂ : v₂.X.A ⟶ u₂.X.A) (Φ' : Hom v₁.X v₂.X)
          (q q' : InfiniteLevelPoint₂ c.D (sQ c.k)) (θ : Hom q.X v₁.X) (θ' : Hom q'.X v₂.X), u₁.IsNaiveObjectBaseChange₂ σ v₁ g₁ → u₂.IsNaiveObjectBaseChange₂ σ v₂ g₂ →
          Hom.m Φ' ≫ g₂ = g₁ ≫ Hom.m Φ → UnitaryShimuraModels.spm σ ≫ y = (T.pt K' (L.cls q)).1 → Rel (c.b.eG.symm δ) q q' →
          IsLevelImageBy i q v₁ θ → IsLevelImageBy i q' v₂ θ' →
          ∀ x, Hom.app Φ' _ (Hom.app θ _ (q.μ.η (c.b.eG.symm δ • x))) = Hom.app θ' _ (q'.μ.η (m • x))

def FamIsogOf : Prop := IsogPtsK → GenId → FamIsog
end NonPolarizableAndCovers
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency.types false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain
noncomputable section
namespace NonPolarizableAndCovers.AffineChartIsogeny
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Om UnitaryShimuraModels.PointsWithModels IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriLevelModel₂.FrameDeterminantsIsogenyFactors IsogenyLiftUniqueness LevelIsogenyConditions

theorem aff_inf {Y X : SmallScheme₄} {R : Type} [CommRing R] (f : Y ⟶ Sp R) [IsSeparated f] (p₁ p₂ : Y ⟶ X) [IsAffineHom p₁]
    [IsAffineHom p₂] {U U' : X.Opens} (hU : IsAffineOpen U) (hU' : IsAffineOpen U') :
    IsAffineOpen (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ U') := by
  have e : terminal.from Y = f ≫ terminal.from _ := terminal.hom_ext _ _
  have : IsSeparated (terminal.from Y) := by rw [e]; infer_instance
  exact (hU.preimage p₁).inf (hU'.preimage p₂)

theorem exists_eq_specMap₂ {A B : Type} [CommRing A] [CommRing B] (f : Sp A ⟶ Sp B) : ∃ s : B →+* A, f = spm s :=
  ⟨(Spec.preimage f).hom, by simp [spm]⟩

section
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}
  {S : Sh i s₀} {ω : Coc S.X}
theorem chart_ring (ob : ModuliObjectBaseChange) (hs : IsUnit (s₀ D.dis)) (om : HodgeBundleData S ω) (a : ω.I) {A : Type} [CommRing A]
    (x : Sp A ⟶ S.X) (h : ⊤ ≤ x ⁻¹ᵁ ω.U a) (s : R →+* A) (hx : x ≫ S.f = spm s) :
    ∃ (r : Γ(S.X, ω.U a) →+* A) (u : NaiveModuliObject₂ i A) (d : u.X.Lie) (g : u.X.A ⟶ (chartOfHodgeBundleData om a).C.u.X.A) (b : Fin D.N → d.V),
      spm r ≫ (ω.aff a).fromSpec = x ∧ IsFr (chartOfHodgeBundleData om a).C r u d g b ∧ x ≫ S.c = S.pt s u ∧
      Fr b ((Adm.LieDifferentialRingHom d lieD_holds).comp u.ι (D.a : D.O)) (s (s₀ (D.τ D.a))) := by
  have e := ev_spec x (ω.aff a) h
  obtain ⟨u, d, g, b, hI, -⟩ := fr_ex ob (chartOfHodgeBundleData om a).C (ev x _ h)
  have es : (ev x _ h).comp (chartOfHodgeBundleData om a).str = s := str_ev (chartOfHodgeBundleData om a) (by rw [e]; exact hx)
  have p2 := moduliPoint_comp_of_localBaseChange ob S.toMod (chartOfHodgeBundleData om a).str hI.1
  rw [← (chartOfHodgeBundleData om a).hu, ← Category.assoc, e, es] at p2
  have f := fr_of hs (chartOfHodgeBundleData om a) hI (Adm.isD_Dv d lieD_holds (u.ι D.a))
  rw [es] at f
  exact ⟨_, u, d, g, b, e, hI, p2.symm, f⟩
end

variable {c : UnitaryAlgebraSetting} {T : UnitarySimilitudeShimura.Tower c.C c.I} (L : ShimuraTowerIdentification₂ c T) {w : Pl c.k} {ψ : Spl c.B c.D.N w} {i : Lev c.D}
  {S : Sh i (sW w)} {M : UnitarySimilitudeShimura.Model T c.E₀ (c.b.K i) ψ} (e : M.X ≅ S.X) (ω : UnitaryShimuraModels.Coc S.X)
  (en : ∀ q : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k), ∃ u, UnitaryShimuraModels.IsImageAtLevel₂ i q u)
  (hLv : ∀ (p : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k)) (u : UnitaryShimuraModels.NaiveModuliObject₂ i Qb), UnitaryShimuraModels.IsImageAtLevel₂ i p u →
      (T.pt (c.b.K i) (L.cls p)).1 ≫ M.j ≫ e.hom ≫ S.c = S.pt (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) u)
  (l : Loc c.D w) (ob : UnitaryShimuraModels.ModuliObjectBaseChange) (om : UnitaryShimuraModels.HodgeBundleData S ω)

theorem isogW_eq_lieDet_div (a a' : ω.I) (p p' : T.Pt) (h : ⊤ ≤ ptOf e p ⁻¹ᵁ ω.U a) (h' : ⊤ ≤ ptOf e p' ⁻¹ᵁ ω.U a') (δ : c.D.G)
    {m : ℕ} (hm : 0 < m) (Φ : Hom (objOf L en p).X (objOf L en p').X) (hl : IsOrderLinearHom (objOf L en p).ι (objOf L en p').ι Φ)
    (hx : ∀ x, Hom.app Φ _ (Hom.app (levelIsoOfLift L en p) _ ((liftOf L p).μ.η (δ • x))) =
      Hom.app (levelIsoOfLift L en p') _ ((liftOf L p').μ.η (m • x))) :
    isogenyFactor (frameAt L e ω en hLv l ob om a p h) (frameAt L e ω en hLv l ob om a' p' h') δ =
      detF (frAt ob (UnitaryShimuraModels.IntegralPointsContraction.isUnit_dis_of_ov l (localizationMap_liesOver l)) om a (ptOf e p) h (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (objOf L en p) (ptOf_pt hLv p)
          (lieEx_holds Qb _ (objOf L en p).X).1.some)
        (frAt ob (UnitaryShimuraModels.IntegralPointsContraction.isUnit_dis_of_ov l (localizationMap_liesOver l)) om a' (ptOf e p') h' (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (objOf L en p') (ptOf_pt hLv p')
          (lieEx_holds Qb _ (objOf L en p').X).1.some) Φ hl / (m : Qb) ^ c.D.N := by
  obtain ⟨ι, hι⟩ := UnitaryShimuraModels.Lvc.exists_inv (levelIsoOfLift L en p')
  have l₁ := levelIsoOfLift_lin L en p
  have l₂ := levelIsoOfLift_lin L en p'
  have l₃ := orderLinear_inverse hι l₂
  have l₄ := orderLinear_comp₂ (orderLinear_comp₂ l₁ hl) l₃
  have e1 : Hom.comp ι (levelIsoOfLift L en p') = Hom.id _ := Hom.ext' (by simp only [Hom.comp_m, hι]; exact IsIso.hom_inv_id _)
  have e2 : Hom.comp (levelIsoOfLift L en p') (Hom.comp ι (Hom.comp Φ (levelIsoOfLift L en p))) = Hom.comp Φ (levelIsoOfLift L en p) :=
    Hom.ext' (by simp only [Hom.comp_m, hι, Category.assoc, IsIso.inv_hom_id, Category.comp_id])
  have hR : RelBy δ (liftOf L p) (liftOf L p') (Hom.comp ι (Hom.comp Φ (levelIsoOfLift L en p))) m :=
    ⟨hm, l₄, fun y => by rw [Hom.comp_app, Hom.comp_app, hx, ← Hom.comp_app, e1, Hom.app_id]⟩
  rw [isogenyFactor_eq _ _ hR]
  congr 1
  unfold frameAt
  rw [lieDet_castS]
  exact lieDet_conj _ _ _ _ l₁ l₂ l₄ hl e2 (frameDet_pullbackFrame_eq_one _ l₁ _ _ _ _ _) (frameDet_pullbackFrame_eq_one _ l₂ _ _ _ _ _)
end NonPolarizableAndCovers.AffineChartIsogeny

namespace NonPolarizableAndCovers
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Om UnitaryShimuraModels.PointsWithModels IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriLevelModel₂.FrameDeterminantsIsogenyFactors IsogenyLiftUniqueness LevelIsogenyConditions AffineChartIsogeny
theorem isogReg_of (hF : FamIsog) : IsogReg := by
  intro c T L w l ψ i hi S hp X H hN M hl hs hpr hf ob en e he hLv _ ω om a0 ha0 ν _ _ δ K' s' s₀ h₁ h₂ a a'
  obtain ⟨m, hm, F⟩ := hF c T L w l ψ i hi S M e he hLv δ K' s' s₀ h₁ h₂
  have hd := UnitaryShimuraModels.IntegralPointsContraction.isUnit_dis_of_ov l (localizationMap_liesOver l)
  have hj : IsAffineHom M.j := MorphismProperty.of_isPullback (P := @IsAffineHom) M.pb.flip inferInstance
  have f₁ := (T.transition_finiteEtale₂ 1 K' _ s' s₀ h₁).1
  have f₂ := (T.transition_finiteEtale₂ δ K' _ s' s₀ h₂).1
  have pr : IsProper (T.f K') := proper_of (T.sp K' s').2
  have hV : IsAffineOpen ((T.t 1 K' (c.b.K i) s' s₀ h₁ ≫ M.j) ⁻¹ᵁ trU e ω a ⊓
      (T.t δ K' (c.b.K i) s' s₀ h₂ ≫ M.j) ⁻¹ᵁ trU e ω a') :=
    aff_inf (T.f K') _ _ ((ω.aff a).preimage e.hom) ((ω.aff a').preimage e.hom)
  obtain ⟨s, hs'⟩ := exists_eq_specMap₂ (hV.fromSpec ≫ T.f K')
  have ov : ∀ g hg, (hV.fromSpec ≫ T.t g K' (c.b.K i) s' s₀ hg ≫ M.j ≫ e.hom) ≫ S.f = spm (s.comp (UnitarySimilitudeShimura.LocalizedIntegers.toK w)) := by
    intro g hg
    simp only [Category.assoc]
    rw [← he, M.pb.w, reassoc_of% (T.t_over g K' _ s' s₀ hg), reassoc_of% hs']
    exact (Cl.specMap_comp_eq₁₃ _ _).symm
  have l₁ : ⊤ ≤ (hV.fromSpec ≫ T.t 1 K' (c.b.K i) s' s₀ h₁ ≫ M.j ≫ e.hom) ⁻¹ᵁ ω.U a := by
    have := top_le_fromSpec hV inf_le_left
    simpa only [Scheme.Hom.comp_preimage, trU] using this
  have l₂ : ⊤ ≤ (hV.fromSpec ≫ T.t δ K' (c.b.K i) s' s₀ h₂ ≫ M.j ≫ e.hom) ⁻¹ᵁ ω.U a' := by
    have := top_le_fromSpec hV inf_le_right
    simpa only [Scheme.Hom.comp_preimage, trU] using this
  obtain ⟨r₁, u₁, d₁, g₁, b₁, e₁, I₁, q₁, F₁⟩ := chart_ring ob hd om a _ l₁ _ (ov 1 h₁)
  obtain ⟨r₂, u₂, d₂, g₂, b₂, e₂, I₂, q₂, F₂⟩ := chart_ring ob hd om a' _ l₂ _ (ov δ h₂)
  simp only [Category.assoc] at q₁ q₂
  obtain ⟨Φ, hΦ, FΦ⟩ := F _ hV.fromSpec s u₁ u₂ hs' q₁ q₂
  obtain ⟨Dφ, N, hD, hN'⟩ := mat_ex hΦ d₁ d₂ F₁ F₂
  have hmk : (m : c.k) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  refine ⟨N.det * s ((m : c.k)⁻¹ ^ c.D.N), fun p h => ?_⟩
  have hσ := ev_spec (T.pt K' p).1 hV h
  have sv : (ev (T.pt K' p).1 _ h).comp s = algebraMap c.k Qb := SpecialisationMapLemmas.eq_of_specMap_eq₃ (by
    rw [Cl.specMap_comp_eq₁₃, ← hs', ← Category.assoc, hσ]; exact (T.pt K' p).2)
  have x₁ : spm ((ev (T.pt K' p).1 _ h).comp r₁) ≫ (ω.aff a).fromSpec = ptOf e p := by
    rw [Cl.specMap_comp_eq₁₃, Category.assoc, e₁, reassoc_of% hσ, reassoc_of% (T.pt_t 1 K' _ s' s₀ h₁ p), T.act_one]; rfl
  have x₂ : spm ((ev (T.pt K' p).1 _ h).comp r₂) ≫ (ω.aff a').fromSpec = ptOf e (T.act p δ) := by
    rw [Cl.specMap_comp_eq₁₃, Category.assoc, e₂, reassoc_of% hσ, reassoc_of% (T.pt_t δ K' _ s' s₀ h₂ p)]; rfl
  have t₁ : ⊤ ≤ ptOf e p ⁻¹ᵁ ω.U a := by
    rw [← x₁, Scheme.Hom.comp_preimage, (ω.aff a).fromSpec_preimage_self]; exact le_rfl
  have t₂ : ⊤ ≤ ptOf e (T.act p δ) ⁻¹ᵁ ω.U a' := by
    rw [← x₂, Scheme.Hom.comp_preimage, (ω.aff a').fromSpec_preimage_self]; exact le_rfl
  obtain ⟨G₁, G₂, Φ', hl', B₁, B₂, lΦ, hdet⟩ := det_pt ob hd om a a' I₁ I₂ hΦ hD hN' (ev (T.pt K' p).1 _ h)
    (ptOf e p) (ptOf e (T.act p δ)) t₁ t₂ (ev_of _ _ t₁ x₁).symm (ev_of _ _ t₂ x₂).symm (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)
    (objOf L en p) (objOf L en (T.act p δ)) (ptOf_pt hLv p) (ptOf_pt hLv _)
    (lieEx_holds Qb _ (objOf L en p).X).1.some (lieEx_holds Qb _ (objOf L en (T.act p δ)).X).1.some
  have hx := FΦ (ev (T.pt K' p).1 _ h) _ _ G₁ G₂ Φ' (liftOf L p) (liftOf L (T.act p δ)) (levelIsoOfLift L en p)
    (levelIsoOfLift L en (T.act p δ)) B₁ B₂ lΦ (by rw [liftOf_cls]; exact hσ) (relBy_lift L (liftOf L) (liftOf_cls L) p δ)
    (isLevel_liftOf_objOf L en p).choose_spec (isLevel_liftOf_objOf L en (T.act p δ)).choose_spec
  rw [← isogenyWeight_eq_frameFactor_div L e ω en hLv l ob om a0 ha0 a a' p δ t₁ t₂,
    isogW_eq_lieDet_div L e ω en hLv l ob om a a' p (T.act p δ) t₁ t₂ _ hm Φ' hl' hx, hdet]
  show ev (T.pt K' p).1 _ h (N.det * s ((m : c.k)⁻¹ ^ c.D.N)) = _
  rw [map_mul, ← RingHom.comp_apply _ s, sv, map_pow, map_inv₀, map_natCast, inv_pow, div_eq_mul_inv]
end NonPolarizableAndCovers
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace NonPolarizableAndCovers
open UnitaryShimuraModels LevelIsogenyConditions
theorem isogPtsK_holds : IsogPtsK := by
  intro k _ _ D i i' δ K _ _ s₀ S S' a hs₀ hK ha
  obtain ⟨M₁, hM₁, H₁⟩ := cst_ex δ i
  have hn' : 0 < i'.n := by have := i'.hn; omega
  have hM : 0 < M₁ * (i'.n * i'.m) := by have := i'.hm; positivity
  obtain ⟨d₂⟩ := H₁ (M₁ * (i'.n * i'.m)) (dvd_mul_right _ _)
  obtain ⟨d₁, e₁⟩ := cst_one (M := M₁ * (i'.n * i'.m)) i' (dvd_mul_left _ _)
  obtain ⟨S₁⟩ := HeckeMaps.nonempty_shimuraModel Done.shEx hs₀ (i'.full _ hM)
  obtain ⟨π, hπ, hf, he, hs⟩ := Done.etFor k D i' _ hM K s₀ S₁ S' hs₀
  let X : HeckeCoverData S S' δ a _ hM := ⟨⟨bcEx_holds, bcHom_holds, isogOf_holds, factor_holds, Done.moduliObjectBaseChange_holds, Done.relCalc, Done.act, Done.entry,
    Done.levelStructureCalculus_holds₂, UnitaryShimuraModels.HeckeMaps.desc_of_glue glue_holds₂, rigid_holds₂⟩, hs₀, hK, ha, S₁, π, hπ, hf, he, hs, d₁, e₁, d₂⟩
  have hm : d₂.m ∣ M₁ * (i'.n * i'.m) := ((dvd_mul_left d₂.m (i.n * i.m)).mul_left d₂.n₀).trans d₂.hd₂
  refine ⟨_ * d₂.m, _ * _, Nat.mul_pos hM d₂.hm, mul_dvd_mul_left _ hm, Nat.mul_pos hM hM,
    fun T _ x s u u' hu hv => ?_⟩
  obtain ⟨φ, ψ, h1, h2, h3, h4, h5⟩ := X.main x s u u' hu hv
  refine ⟨φ, ψ, h1, h2, h3, h4, fun Ω _ _ _ σ s₁ hs₁ v v' g g' φΩ p p' θ θ' bu bv e r hp hq => ?_⟩
  subst hs₁
  exact h5 Ω σ _ rfl v v' g g' φΩ p p' θ θ' (S'.pt_bc s σ u v g bu) (S.pt_bc s σ u' v' g' bv) (.isLocalBaseChange_of_baseChange bu) (.isLocalBaseChange_of_baseChange bv) e r hp hq
end NonPolarizableAndCovers
end
end
