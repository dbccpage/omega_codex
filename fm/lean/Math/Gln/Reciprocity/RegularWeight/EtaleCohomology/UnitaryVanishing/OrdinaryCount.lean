import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Reciprocity.RegularWeight.ModuliSpaces.ParahoricCells.LatticeLemmas
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.RestrictionTheorem
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.PELDatum
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HodgeBundleHasseInvariant
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.MajorantPositivity
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
open NearbyCycles (lin)
variable [Rank]
namespace OrdinaryCountLinearAlgebra
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0} {τ : Ixh → Fin 3} {Q : Type}

theorem lin_single (θ : Q → Q →₀ ℤ) (y : Q) : lin θ (Finsupp.single y 1) = θ y := by
  simp [lin, Finsupp.linearCombination_single]

theorem stU_add (j : ℕ) (F F' : LocalGL₃ u → Q →₀ ℤ) (h : LocalGL₃ u) :
    stU u l hl τ j (fun h' => F h' + F' h') h = stU u l hl τ j F h + stU u l hl τ j F' h := by
  simp only [stU, Finset.sum_add_distrib]

theorem stS_add (j : ℕ) (F F' : LocalGL₃ u → Q →₀ ℤ) (h : LocalGL₃ u) :
    stS u l hl τ j (fun h' => F h' + F' h') h = stS u l hl τ j F h + stS u l hl τ j F' h := by
  simp only [stS, Finset.sum_add_distrib]

section core
variable (i : ℕ) (F : LocalGL₃ u → Q →₀ ℤ) (R : LocalGL₃ u → Q) (Good : LocalGL₃ u → Prop)
    (hGU : ∀ h (j : ℕ) (N : PairAcrossCut j → Fin l), Good h → IsUpperAdmissible τ N → Good (h * upR u l hl j N))
    (hGS : ∀ h (N : PairAcrossCut i → Fin l), Good h → IsUpperAdmissible (τ ∘ adjacentTransposition i) N ∧ NoMid N →
      Good (h * (localPermutationMatrix₂ u (adjacentTransposition i) * upR u l hl i N * localPermutationMatrix₂ u (adjacentTransposition i))))
    (hF : ∀ h, Good h → F h = Finsupp.single (R h) 1)
include hGU hF in
theorem linU (θ : Q → Q →₀ ℤ) (Φ : LocalGL₃ u → Q →₀ ℤ) (hθ : ∀ h, Good h → θ (R h) = Φ h) (j : ℕ) (h : LocalGL₃ u)
    (hg : Good h) : lin θ (stU u l hl τ j F h) = stU u l hl τ j Φ h := by
  simp only [stU, map_sum]
  refine Finset.sum_congr rfl fun N hN => ?_
  have hA : IsUpperAdmissible τ N := (Finset.mem_filter.1 hN).2
  rw [hF _ (hGU h j N hg hA), lin_single, hθ _ (hGU h j N hg hA)]

include hGS hF in
theorem linS (θ : Q → Q →₀ ℤ) (Φ : LocalGL₃ u → Q →₀ ℤ) (hθ : ∀ h, Good h → θ (R h) = Φ h) (h : LocalGL₃ u)
    (hg : Good h) : lin θ (stS u l hl τ i F h) = stS u l hl τ i Φ h := by
  simp only [stS, map_sum]
  refine Finset.sum_congr rfl fun N hN => ?_
  have hA := (Finset.mem_filter.1 hN).2
  rw [hF _ (hGS h N hg hA), lin_single, hθ _ (hGS h N hg hA)]

include hGU hGS hF in
theorem core (h1 : Good 1) (ρ0 ρu ρd : Q → Q →₀ ℤ) (σ : Bool → Q → Q →₀ ℤ)
    (h0 : ∀ h, Good h → ρ0 (R h) = stU u l hl τ i F h + stS u l hl τ i F h)
    (hu : ∀ h, Good h → ρu (R h) = stU u l hl τ (i + 1) F h)
    (hd : ∀ h, Good h → ρd (R h) = stU u l hl τ (i - 1) F h)
    (hT : ∀ h, Good h → σ true (R h) = stU u l hl τ i F h)
    (hS : ∀ h, Good h → σ false (R h) = stS u l hl τ i F h)
    (c1 : stU u l hl τ i (stS u l hl τ i F) 1 = l • stU u l hl τ (i - 1) (stU u l hl τ (i + 1) F) 1)
    (c2 : stS u l hl τ i (stU u l hl τ i F) 1 = l • stU u l hl τ (i - 1) (stU u l hl τ (i + 1) F) 1)
    (ε : Bool) :
    lin ρ0 (σ ε (R 1)) = lin (σ ε) (ρ0 (R 1)) ∧
    lin ρ0 (σ ε (R 1)) = (1 : ℤ) • lin (σ ε) (σ ε (R 1)) + ((l : ℤ) ^ 1) • lin ρu (ρd (R 1)) := by
  have eud : lin ρu (ρd (R 1)) = stU u l hl τ (i - 1) (stU u l hl τ (i + 1) F) 1 := by
    rw [hd 1 h1]; exact linU F R Good hGU hF ρu _ hu _ 1 h1
  have e0 := h0 1 h1
  rw [eud, pow_one, one_smul, natCast_zsmul]
  cases ε with
  | true =>
    rw [hT 1 h1, linU F R Good hGU hF ρ0 _ h0 _ 1 h1, stU_add, e0, map_add,
      linU F R Good hGU hF (σ true) _ hT _ 1 h1, linS i F R Good hGS hF (σ true) _ hT 1 h1, c1, c2]
    exact ⟨by with_reducible_and_instances rfl, by with_reducible_and_instances rfl⟩
  | false =>
    rw [hS 1 h1, linS i F R Good hGS hF ρ0 _ h0 1 h1, stS_add, e0, map_add,
      linU F R Good hGU hF (σ false) _ hS _ 1 h1, linS i F R Good hGS hF (σ false) _ hS 1 h1, c1, c2]
    exact ⟨by rw [add_comm], by rw [add_comm]⟩
end core
end OrdinaryCountLinearAlgebra
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField CategoryTheory
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
open NearbyCycles (IntegralModel₂ ModelCorrespondence)
variable [Rank]
namespace LeviInvariance
open CoordinateSubspacePattern MovedPointCellMembership SwappableCellType SwapCellConfiguration CellPatternEquivalence AdmissibleUnipotentSum SwapCellWeightFormula BlockCellWeights ParahoricCellLift
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → AutomorphyLiftingStatement.Pl E} {l : ℕ}
  {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K] {ν : NearbyCycles.TraitValuation O} {n : ℕ}
  {G : GeometricHeckeSystem v l K ν n} {d : InnerVertexIndex ι → ℕ} {i : InnerVertexIndex ι}

theorem levInv (c : Ctx G d i) (hk : LocalHeckeResults) (hw : WordsAndTubes) : LevInv c.τ (F c) := by
  intro g g' hg hg' hL
  have hb : G.T.Blk (c.P 1) i.1 := (patOn_of_mem_parahoric_cell c hk hw _ (mem_parahoric_cell_of_good c hk hw c.good_one)).2
  have e := (G.ParahoricLevels i).rd.s₁ (c.P 1) (c.P 1) g g' (G.T.Sim_refl _ _) hb (fun b _ => by
    rw [W₁_self, W₂_self, moveSubspace_one_eq, moveSubspace_one_eq, c.hW₁, c.hW₂]
    have := hk.levS E (v i.1) l G.T.hl (G.T.one i.1) c.τ g g' hg hg' hL b
    rwa [coordinateSubspace_one_eq_zero c.no1] at this)
  rw [mv_mv, mv_mv, one_mul, one_mul] at e
  simp only [F, R, e]

theorem inPar_one (τ : Ixh → Fin 3) {u : AutomorphyLiftingStatement.Pl E} : InPar τ (1 : LocalGL₃ u) := fun a b hab => by
  rw [Units.val_one]; exact Matrix.one_apply_ne (by rintro rfl; exact lt_irrefl _ hab)

end LeviInvariance

theorem ordG (h : LocalHeckeResults) (hw : WordsAndTubes) (hr : ReducedCountsExist) : OrdinaryPartCounts := by
  intro E _ _ ι _ _ v l O K _ _ _ _ ν n G d i hs ρ ρU ρS hρ hρU hρS ε x hx hz
  obtain ⟨c, rfl⟩ := ParahoricCellLift.lift h hw G hs x hx hz
  have cc := h.cntO E (v i.1) l G.T.hl (G.T.one i.1) c.τ (i.2.val + 1) (SwapCellConfiguration.hi' i).1 (SwapCellConfiguration.hi' i).2 c.atB c.no1 _
    (AdmissibleUnipotentSum.F c) (LeviInvariance.levInv c h hw)
    (fun x k hk => AdmissibleUnipotentSum.F_inv c x k (MovedPointCellMembership.parahoricSubgroup_mono₂ _ _ (MovedPointCellMembership.sAll_sub _) hk)) 1 (LeviInvariance.inPar_one _)
  exact OrdinaryCountLinearAlgebra.core (i.2.val + 1) (AdmissibleUnipotentSum.F c) (AdmissibleUnipotentSum.R c) c.Good
    (fun _ _ N hh hA => c.good_U h hh N hA) (fun _ N hh hA => c.good_S h hh N hA)
    (fun _ hh => AdmissibleUnipotentSum.F_good c h hw hh) c.good_one (ρ none) (ρ (some (succOperatorIndex i))) (ρ (some (predOperatorIndex i))) ρS
    (fun _ hh => SwapCellWeightFormula.rho_T c h hw hr _ (hρ none (Or.inl rfl)) hh)
    (fun _ hh => SwapCellWeightFormula.rho_up c h hw hr _ (hρ _ (Or.inr (Or.inl rfl))) hh)
    (fun _ hh => SwapCellWeightFormula.rho_dn c h hw hr _ (hρ _ (Or.inr (Or.inr rfl))) hh)
    (fun _ hh => BlockCellWeights.rhoS_T c h hw hr ρU ρS hρU hρS hh)
    (fun _ hh => BlockCellWeights.rhoS_F c h hw hr ρU ρS hρU hρS hh) cc.1 cc.2 ε

end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix
open scoped ComplexOrder
noncomputable section
namespace IwahoriModel
namespace NormalizedFrameContinuity
open MatrixMoebiusCocycle HermitianDomainMoebiusAction
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def frameNorm (Z : UnitaryCusps.InfiniteFrame F) : UnitaryCusps.PlacewiseMatrix F := fun w => (Z w).toRows₁ * ((Z w).toRows₂)⁻¹
theorem rows_eq (Z : UnitaryCusps.InfiniteFrame F) (w : InfinitePlace F) : Z w = stackedBlockRows (Z w).toRows₁ (Z w).toRows₂ :=
  (fromRows_toRows _).symm
theorem neg_det {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) (w : InfinitePlace F) :
    (Z w).toRows₂.det ≠ 0 ∧ (-(frameNorm Z w + (frameNorm Z w)ᴴ)).PosDef :=
  neg_rows _ _ (by rw [← form_rows, ← rows_eq]; exact hZ w)
theorem frameNorm_dom {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) : UnitaryCusps.InDom (frameNorm Z) := fun w => (neg_det hZ w).2
theorem std_frameNorm {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) :
    ∃ hh : UnitaryCusps.PlacewiseMatrix F, UnitaryCusps.placeDetProduct hh ≠ 0 ∧ UnitaryCusps.standardFrame (frameNorm Z) = UnitaryCusps.changeFrame₂ Z hh := by
  refine ⟨fun w => ((Z w).toRows₂)⁻¹, Finset.prod_ne_zero_iff.2 fun w _ =>
    (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 (neg_det hZ w).1)).ne_zero, ?_⟩
  funext w
  show stackedBlockRows _ 1 = Z w * _
  conv_rhs => rw [rows_eq Z w]
  rw [rows_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (neg_det hZ w).1)]
  rfl
theorem frameNorm_eq {Z : UnitaryCusps.InfiniteFrame F} {ζ hh : UnitaryCusps.PlacewiseMatrix F} (e : UnitaryCusps.standardFrame ζ = UnitaryCusps.changeFrame₂ Z hh) : frameNorm Z = ζ := by
  funext w
  have h := congrFun e w
  change stackedBlockRows (ζ w) 1 = Z w * hh w at h
  rw [rows_eq Z w, rows_mul] at h
  obtain ⟨e1, e2⟩ := fromRows_inj h
  have h2 : hh w = ((Z w).toRows₂)⁻¹ := (Matrix.inv_eq_right_inv e2.symm).symm
  rw [e1, h2]
  rfl
theorem neg_act (γ : GUq F) {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) : UnitaryCusps.IsNeg (UnitaryCusps.actF γ.1.val Z) := fun w => by
  have e : (UnitaryCusps.actF γ.1.val Z w)ᴴ * UnitaryCusps.Sfm ℂ * UnitaryCusps.actF γ.1.val Z w =
      (((fac γ : ℝ)) : ℂ) • ((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w) := by
    show (γ.1.val.map w.embedding * Z w)ᴴ * UnitaryCusps.Sfm ℂ * (γ.1.val.map w.embedding * Z w) = _
    rw [conjTranspose_mul]
    calc _ = (Z w)ᴴ * ((γ.1.val.map w.embedding)ᴴ * UnitaryCusps.Sfm ℂ * γ.1.val.map w.embedding) * Z w := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [emb_sim, Matrix.mul_smul, Matrix.smul_mul]
  rw [e, ← smul_neg]
  exact (hZ w).smul (show (0 : ℂ) < ((fac γ : ℝ) : ℂ) by exact_mod_cast fac_pos γ)
theorem cont_frameNorm {E : Type} [TopologicalSpace E] {B : Set E} {Z : E → UnitaryCusps.InfiniteFrame F} (hc : ContinuousOn Z B)
    (hn : ∀ z ∈ B, UnitaryCusps.IsNeg (Z z)) : ContinuousOn (fun z => frameNorm (Z z)) B := by
  refine continuousOn_pi.2 fun w => ?_
  have hw : ContinuousOn (fun z => Z z w) B := (continuous_apply w).comp_continuousOn hc
  have h1 : ContinuousOn (fun z => (Z z w).toRows₁) B :=
    (continuous_matrix fun i j => continuous_id.matrix_elem (Sum.inl i) j).comp_continuousOn hw
  have h2 : ContinuousOn (fun z => (Z z w).toRows₂) B :=
    (continuous_matrix fun i j => continuous_id.matrix_elem (Sum.inr i) j).comp_continuousOn hw
  have h3 : ContinuousOn (fun z => ((Z z w).toRows₂)⁻¹) B := by
    have e : (fun z => ((Z z w).toRows₂)⁻¹) =
        fun z => ((Z z w).toRows₂).det⁻¹ • ((Z z w).toRows₂).adjugate := by
      funext z
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [e]
    exact (((continuous_id.matrix_det).comp_continuousOn h2).inv₀ fun z hz => (neg_det (hn z hz) w).1).smul
      ((continuous_id.matrix_adjugate).comp_continuousOn h2)
  exact h1.mul h3
theorem finrank_mat : Module.finrank ℝ (UnitaryCusps.PlacewiseMatrix F) = 2 * Rank.r ^ 2 * Fintype.card (InfinitePlace F) := by
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_matrix, Complex.finrank_real_complex]
  ring
end NormalizedFrameContinuity
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
section
open CategoryTheory AlgebraicGeometry NumberField Set Topology Metric Module Filter
noncomputable section
namespace IwahoriModel
namespace UniformizationDimUpperBound
open _root_.IwahoriModel.SG _root_.IwahoriModel.LowRankChartMeagre _root_.IwahoriModel.AffineSubvarietyMeagre _root_.IwahoriModel.FrameBlockCoordinateContinuity
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem no_inj (hI : UniformisedCohomology.InvDom) {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : finrank ℝ E < 2 * d) {r : ℝ} (hr : 0 < r) (φ : (Fin d → ℂ) → E) (hc : ContinuousOn φ (ball 0 r))
    (hinj : InjOn φ (ball 0 r)) : False := by
  have hfin : finrank ℝ (Fin d → ℂ) = 2 * d := by
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm]
  let B : E ≃L[ℝ] (Fin (finrank ℝ E) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨L, hL⟩ := (finrank_le_iff_exists_linearMap (R := ℝ) (M := Fin (finrank ℝ E) → ℝ)
    (M' := Fin d → ℂ)).1 (by rw [hfin]; simp; omega)
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  let U : Set (Fin (finrank ℝ E) → ℝ) := L ⁻¹' ball 0 r
  have hU : IsOpen U := isOpen_ball.preimage hLc
  let g : (Fin (finrank ℝ E) → ℝ) → (Fin (finrank ℝ E) → ℝ) := fun u => B (φ (L u))
  have hg : ContinuousOn g U := B.continuous.comp_continuousOn (hc.comp hLc.continuousOn fun u hu => hu)
  have hgi : InjOn g U := fun u hu u' hu' e => hL (hinj hu hu' (B.injective e))
  have hop := hI _ U g hU hg hgi
  have hne : LinearMap.range L ≠ ⊤ := fun h => by
    have h2 := LinearMap.finrank_range_le L
    rw [h, finrank_top, hfin] at h2
    simp at h2
    omega
  obtain ⟨a, ha⟩ := SetLike.exists_not_mem_of_ne_top _ hne rfl
  have h0 : (0 : Fin d → ℂ) ∈ ball (0 : Fin d → ℂ) r := mem_ball_self hr
  have hB0 : ContinuousAt (fun z => B (φ z)) 0 :=
    B.continuous.continuousAt.comp (hc.continuousAt (ball_mem_nhds 0 hr))
  have hmem : g '' U ∈ 𝓝 (B (φ 0)) := hop.mem_nhds ⟨0, by simpa [U] using h0, by simp [g]⟩
  have hev : ∀ᶠ z in 𝓝 (0 : Fin d → ℂ), z ∈ ball (0 : Fin d → ℂ) r ∧ B (φ z) ∈ g '' U :=
    Filter.Eventually.and (ball_mem_nhds 0 hr) (hB0.eventually hmem)
  have hT : Tendsto (fun t : ℝ => t • a) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t • a) (𝓝 0) (𝓝 ((0 : ℝ) • a)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨hzb, u, hu, hgu⟩, ht⟩ := ((hT.eventually hev).and self_mem_nhdsWithin).exists
  have e : L u = t • a := hinj hu hzb (B.injective hgu)
  refine ha ⟨t⁻¹ • u, ?_⟩
  rw [map_smul, e, smul_smul, inv_mul_cancel₀ ht, one_smul]

omit [NumberField F] [IsCMField F] in
theorem act_one (Z : UnitaryCusps.InfiniteFrame F) : UnitaryCusps.actF (1 : GL UnitaryCusps.BlockIndex₅ F).val Z = Z := by
  funext w
  show ((1 : GL UnitaryCusps.BlockIndex₅ F).val).map w.embedding * Z w = Z w
  rw [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]

variable (H : SmoothnessHypotheses) {c : UnitaryPELSetting F} {i : Lev c.D} (S : Sh i c.sC)
include H in
theorem le_dim (hU' : UnitaryLift.Unr F) (hI : UniformisedCohomology.InvDom) [LocallyOfFiniteType S.f] (d : ℕ) {y : EtaleCohomologyTheory.Sp ℂ ⟶ S.X} (hy : y ≫ S.f = 𝟙 _)
    (hd : _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d y) : d ≤ Rank.r ^ 2 * Fintype.card (InfinitePlace F) := by
  by_contra hlt
  obtain ⟨U, hU1, hU2⟩ := hd
  have hp : UnitarySimilitudeShimura.UniformisationPurity.pt y ∈ U := (UnitarySimilitudeShimura.UniformisationPurity.le_iff y U).1 hU1
  obtain ⟨A, _, _, a, _, ⟨q, hq⟩, ha, hs⟩ := UnitarySimilitudeShimura.UniformisationPurity.std_rel (U.ι ≫ S.f) d ⟨_, hp⟩
  rw [← Category.assoc] at ha
  have := UnitarySimilitudeShimura.UniformisationPurity.finiteType_of_isOpenImmersion (a ≫ U.ι) ha
  have hr : UnitarySimilitudeShimura.UniformisationPurity.pt y ∈ range (a ≫ U.ι) := ⟨q, by
    change U.ι (a q) = _
    rw [hq]; rfl⟩
  obtain ⟨σ₀, -⟩ := UnitarySimilitudeShimura.UniformisationPurity.factor (a ≫ U.ι) ha y hy hr
  obtain ⟨ch, x, v, hv, hz⟩ := H.uh F c i S A d (a ≫ U.ι) σ₀ ha hU'
  have hvE : DifferentiableOn ℂ (fun z => toE (v z)) (ball 0 ch.r) := hv
  refine no_inj hI (E := FrameChangeNormedSpace F) ?_ ch.pos (fun z => psi (v z))
    (psi_cont hvE.continuousOn fun z h => (hz z h).1) fun z hz1 z' hz2 e => ?_
  · simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
    nlinarith [not_le.1 hlt]
  obtain ⟨g, hg, e'⟩ := psi_eq (hz z hz1).1 (hz z' hz2).1 e
  have h1 := (SmoothnessAlongAction.same_iff H S (hz z hz1).1 (hz z' hz2).1 (hz z hz1).2 (hz z' hz2).2).2
    ⟨1, one_mem _, 1, one_mem _, ⟨g, hg, by rw [act_one]; exact e'⟩, by simp⟩
  have h2 := (cancel_mono (a ≫ U.ι)).1 h1
  have h3 : (ch.σ z).toRingHom = (ch.σ z').toRingHom :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective h2)
  exact ch.inj hz1 hz2 (AlgHom.coe_ringHom_injective h3)

end UniformizationDimUpperBound
end IwahoriModel
end
end
section
open CategoryTheory AlgebraicGeometry NumberField Set Topology
noncomputable section
namespace IwahoriModel
namespace SmoothnessAtComplexPoints
open _root_.IwahoriModel.SG _root_.IwahoriModel.PositiveDefiniteOrbitOpen
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem glue {X Z : EtaleCohomologyTheory.SmallScheme₂} (f : X ⟶ Z) (n : ℕ)
    (h : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f)) :
    SmoothOfRelativeDimension n f := by
  choose V hV hs using h
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} n) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension.{0} n)
  refine IsZariskiLocalAtSource.of_iSup_eq_top V ?_ hs
  rw [eq_top_iff]
  exact fun y _ => TopologicalSpace.Opens.mem_iSup.2 ⟨y, hV y⟩

theorem open_univ {X : EtaleCohomologyTheory.SmallScheme₂} (f : X ⟶ EtaleCohomologyTheory.Sp ℂ) [LocallyOfFiniteType f] (O : Set X) (hO : IsOpen O)
    (h : ∀ x : EtaleCohomologyTheory.Sp ℂ ⟶ X, x ≫ f = 𝟙 _ → UnitarySimilitudeShimura.UniformisationPurity.pt x ∈ O) (p : X) : p ∈ O := by
  by_contra hp
  obtain ⟨A, _, _, a, _, ⟨q, rfl⟩, ha⟩ := UnitarySimilitudeShimura.UniformisationPurity.aff_ex f p
  have := UnitarySimilitudeShimura.UniformisationPurity.finiteType_of_isOpenImmersion a ha
  have hc : IsClosed (X := PrimeSpectrum A) (a ⁻¹' Oᶜ) := hO.isClosed_compl.preimage a.continuous
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 hc
  have hq : (q : PrimeSpectrum A) ∈ PrimeSpectrum.zeroLocus (I : Set A) := hI ▸ hp
  have hne : I ≠ ⊤ := fun e => by
    rw [e] at hq
    exact q.2.ne_top (top_le_iff.1 hq)
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hne
  obtain ⟨σ⟩ := UnitarySimilitudeShimura.UniformisationPurity.pt_ex (A ⧸ I)
  let τ : A →ₐ[ℂ] ℂ := σ.comp (Ideal.Quotient.mkₐ ℂ I)
  have hτ : ∀ b ∈ I, τ b = 0 := fun b hb => by
    have : Ideal.Quotient.mk I b = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hb
    simp [τ, this]
  have hx : (EtaleCohomologyTheory.specMapOfRingHom₂ τ.toRingHom ≫ a) ≫ f = 𝟙 _ := by
    rw [Category.assoc, ha, UnitarySimilitudeShimura.UniformisationPurity.spm_algHom_comp_spm_algebraMap]
    simp
  have h1 := h _ hx
  have h2 : UnitarySimilitudeShimura.UniformisationPurity.pt (EtaleCohomologyTheory.specMapOfRingHom₂ τ.toRingHom) ∈ PrimeSpectrum.zeroLocus (I : Set A) := fun b hb => by
    change τ b ∈ IsLocalRing.maximalIdeal ℂ
    simp [hτ b hb]
  rw [← hI] at h2
  exact h2 h1

variable (H : SmoothnessHypotheses) {c : UnitaryPELSetting F} {i : Lev c.D} (S : Sh i c.sC)
include H in
theorem to_slice {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) {x : GUa F} {y y₁ : EtaleCohomologyTheory.Sp ℂ ⟶ S.X} (h : PtOf c i S Z x y)
    (h₁ : PtOf c i S Z 1 y₁) (d : ℕ) : _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d y ↔ _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d y₁ := by
  refine SmoothnessAlongAction.smoothAt_iff_of_rational_translate H S hZ hZ h h₁ (c.eG.symm x⁻¹) 1 1 (by simp [UnitaryCusps.placeDetProduct]) ?_ ?_ d
  · funext w
    show Z w = (UnitaryCusps.actF (1 : GL UnitaryCusps.BlockIndex₅ F).val Z) w * (1 : Matrix (Fin Rank.r) (Fin Rank.r) ℂ)
    rw [UniformizationDimUpperBound.act_one, Matrix.mul_one]
  · rw [MulEquiv.apply_symm_apply]
    simp

theorem sh_qc : QuasiCompact S.f := by
  obtain ⟨m, M, h, j, hh, hj, hq, e⟩ := S.qp
  have : QuasiCompact S.π := by rw [← e]; infer_instance
  have := S.cl
  show QuasiCompact (S.c ≫ S.π)
  infer_instance

end SmoothnessAtComplexPoints

theorem complexShimuraVariety_smooth_of_orbit_dense (H : SmoothnessHypotheses) (hO : OrbDense) (hI : UniformisedCohomology.InvDom) : SmU := by
  intro F _ _ _ c i S hU
  obtain ⟨hl, -⟩ := IwahoriModel.SG.HeckeLevelMaps.shimuraModel_locallyOfFiniteType_and_isSeparated S
  have hq := SmoothnessAtComplexPoints.sh_qc S
  have := S.red
  have : CompactSpace S.X := QuasiCompact.compactSpace_of_compactSpace S.f
  have : IsNoetherian S.X := { __ := LocallyOfFiniteType.isLocallyNoetherian S.f }
  obtain ⟨Z₀, hZ₀⟩ := PositiveDefiniteOrbitOpen.neg_ex (F := F)
  obtain ⟨y₀, h₀⟩ := SmoothnessAlongAction.ex H S hZ₀ 1
  obtain ⟨d, x, hx, hsm, -⟩ := UnitarySimilitudeShimura.UniformisationPurity.start S.f _
    (irreducibleComponent_mem_irreducibleComponents (UnitarySimilitudeShimura.UniformisationPurity.pt y₀))
  obtain ⟨Z₁, x₁, hZ₁, h₁⟩ := SmoothnessAlongAction.surj H S hU x hx
  obtain ⟨y₁, hy₁⟩ := SmoothnessAlongAction.ex H S hZ₁ 1
  have hs₁ := (SmoothnessAtComplexPoints.to_slice H S hZ₁ h₁ hy₁ d).1 hsm
  have hall : ∀ Z y, UnitaryCusps.IsNeg Z → PtOf c i S Z 1 y → _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d y :=
    fun Z y hZ hy => UniformizationDimLowerBound.smoothAt_of_smoothAt_negative_frame H hO S hU hZ₁ hy₁ d hs₁ hZ hy
  have hpt : ∀ x : EtaleCohomologyTheory.Sp ℂ ⟶ S.X, x ≫ S.f = 𝟙 _ → _root_.UnitaryShimuraModels.IsSmoothOfDimAt S.f d x := fun x hx => by
    obtain ⟨Z, x', hZ, h⟩ := SmoothnessAlongAction.surj H S hU x hx
    obtain ⟨y, hy⟩ := SmoothnessAlongAction.ex H S hZ 1
    exact (SmoothnessAtComplexPoints.to_slice H S hZ h hy d).2 (hall Z y hZ hy)
  have hd : d = Rank.r ^ 2 * Fintype.card (InfinitePlace F) :=
    le_antisymm (UniformizationDimUpperBound.le_dim H S hU hI d hx (hpt x hx)) (UniformizationDimLowerBound.ge_dim H S hU d hall)
  rw [← hd]
  refine SmoothnessAtComplexPoints.glue S.f d fun p => ?_
  obtain ⟨V, hV, hs⟩ := SmoothnessAtComplexPoints.open_univ S.f (UnitarySimilitudeShimura.UniformisationPurity.SmoothLocusOfDim S.f d) (UnitarySimilitudeShimura.UniformisationPurity.isOpen_smoothLocus₂ d)
    (fun x hx => (UnitarySimilitudeShimura.UniformisationPurity.smAt_iff_pt_mem_Sm d x).1 (hpt x hx)) p
  exact ⟨V, hV, hs⟩

end IwahoriModel
end
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
theorem heckeMapEtale_of (hf : IwahoriModel.SG.HeckeMapsOverField) : HeckeMapsEtale.HeckeMapEtale := by
  intro k _ _ D i i' δ s₀ S S' hs hK hM
  obtain ⟨a, h1, -, h3, h4, -⟩ := hf k D i i' δ ℂ s₀ S S' hs hK hM fun x hx => isUnit_iff_ne_zero.2 hx
  exact ⟨a, h1, h3, fun p p' u u' x hr hL hL' hx => h4 ℂ (RingHom.id ℂ) p p' u u' x hr hL hL' hx⟩
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex
open scoped ComplexOrder
noncomputable section
namespace IwahoriModel
namespace HolomorphicDeterminantProduct
open «un-hol»
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {g n : ℕ}
theorem entryHol {s : Set (Fin n → ℂ)} {v : (Fin n → ℂ) → UnitaryCusps.InfiniteFrame F} (h : DifferentiableOn ℂ v s) (w : InfinitePlace F)
    (a : UnitaryLift.EvenUnitaryIndex Rank.r) (b : Fin Rank.r) : DifferentiableOn ℂ (fun z => v z w a b) s := by
  let _ : NormedAddCommGroup (Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (Fin Rank.r) ℂ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℂ (Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (Fin Rank.r) ℂ) := Matrix.normedSpace
  let L : UnitaryCusps.InfiniteFrame F →L[ℂ] ℂ :=
    { toFun := fun Z => Z w a b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := (continuous_apply b).comp ((continuous_apply a).comp (continuous_apply w)) }
  exact fun z hz => show DifferentiableWithinAt ℂ (L ∘ v) s z from L.differentiableAt.comp_differentiableWithinAt z (h z hz)
theorem prodHol {ι : Type} (t : Finset ι) {s : Set (Fin n → ℂ)} {f : ι → (Fin n → ℂ) → ℂ}
    (h : ∀ i ∈ t, DifferentiableOn ℂ (f i) s) : DifferentiableOn ℂ (fun z => ∏ i ∈ t, f i z) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem detHolG {ι : Type} [Fintype ι] [DecidableEq ι] {s : Set (Fin n → ℂ)} {M : (Fin n → ℂ) → Matrix ι ι ℂ}
    (hM : ∀ a b, DifferentiableOn ℂ (fun z => M z a b) s) : DifferentiableOn ℂ (fun z => (M z).det) s := by
  simp only [Matrix.det_apply']
  exact DifferentiableOn.fun_sum fun σ _ => (prodHol Finset.univ (f := fun i z => M z (σ i) i) fun i _ => hM _ _).const_mul _
theorem complexStructure_mulVec_eq_projection (Z : UnitaryCusps.InfiniteFrame F) (w : InfinitePlace F) (v : UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) :
    FrameComplexStructure₂ Z w *ᵥ v = I • ((2 : ℂ) • (Z w *ᵥ ((((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w)⁻¹ * (Z w)ᴴ * UnitaryCusps.Sfm ℂ) *ᵥ v)) - v) := by
  simp only [FrameComplexStructure₂, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  simp only [Matrix.mul_assoc]
theorem star_mv {m k : Type} [Fintype k] (A : Matrix m k ℂ) (x : k → ℂ) : star (A *ᵥ x) = A.map star *ᵥ star x := by
  funext i
  simp [Matrix.mulVec, dotProduct]
theorem hermitianFormMatrix_map_star : (UnitaryCusps.Sfm ℂ).map star = UnitaryCusps.Sfm ℂ := by
  ext a b
  rcases a with a | a <;> rcases b with b | b <;> simp [UnitaryCusps.Sfm, Matrix.one_apply]
theorem star_form (A : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (Fin Rank.r) ℂ) (y : UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) :
    star (Aᴴ *ᵥ (UnitaryCusps.Sfm ℂ *ᵥ y)) = Aᵀ *ᵥ (UnitaryCusps.Sfm ℂ *ᵥ star y) := by
  rw [star_mv, star_mv, hermitianFormMatrix_map_star]
  congr 1
  ext a b
  simp
def coframeFirstHalf (T : Matrix (Fin Rank.r) (Fin Rank.r) ℂ) : (UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℂ] (Fin Rank.r → ℂ) where
  toFun v := (fun s => v (Sum.inl s)) - T *ᵥ fun s => v (Sum.inr s)
  map_add' a b := by
    have e : (fun s => (a + b) (Sum.inr s)) = (fun s => a (Sum.inr s)) + fun s => b (Sum.inr s) := rfl
    rw [e, Matrix.mulVec_add]
    funext s
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  map_smul' t a := by
    have e : (fun s => (t • a) (Sum.inr s)) = t • fun s => a (Sum.inr s) := rfl
    rw [e, Matrix.mulVec_smul]
    funext s
    simp only [Pi.smul_apply, Pi.sub_apply, RingHom.id_apply, smul_eq_mul]
    ring
theorem coframeFirstHalf_mulVec_eq_zero (M : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (Fin Rank.r) ℂ) (hd : M.toRows₂.det ≠ 0) (c : Fin Rank.r → ℂ) :
    coframeFirstHalf (M.toRows₁ * (M.toRows₂)⁻¹) (M *ᵥ c) = 0 := by
  have e1 : (fun s => (M *ᵥ c) (Sum.inl s)) = M.toRows₁ *ᵥ c := rfl
  have e2 : (fun s => (M *ᵥ c) (Sum.inr s)) = M.toRows₂ *ᵥ c := rfl
  show (fun s => (M *ᵥ c) (Sum.inl s)) - (M.toRows₁ * (M.toRows₂)⁻¹) *ᵥ (fun s => (M *ᵥ c) (Sum.inr s)) = 0
  rw [e1, e2, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hd), Matrix.mul_one, sub_self]
theorem coFr_J {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) (u : InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) (q : InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r) :
    coFr Z (fun w => FrameComplexStructure₂ Z w *ᵥ u w) q = -(I * coFr Z u q) := by
  obtain ⟨w, b⟩ := q
  have hM := isUnitForm hZ w
  have hJ := complexStructure_mulVec_eq_projection Z w (u w)
  generalize hc : ((((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w)⁻¹ * (Z w)ᴴ * UnitaryCusps.Sfm ℂ) *ᵥ u w) = c at hJ
  rcases b with r | r
  · have h0 := coframeFirstHalf_mulVec_eq_zero (Z w) (NormalizedFrameContinuity.neg_det hZ w).1 c
    show coframeFirstHalf _ (FrameComplexStructure₂ Z w *ᵥ u w) r = -(I * coframeFirstHalf _ (u w) r)
    rw [hJ, map_smul, map_sub, map_smul, h0]
    simp
  · have key : (Z w)ᴴ *ᵥ (UnitaryCusps.Sfm ℂ *ᵥ (Z w *ᵥ c)) = (Z w)ᴴ *ᵥ (UnitaryCusps.Sfm ℂ *ᵥ u w) := by
      rw [← hc, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      congr 1
      rw [show (Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w * (((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w)⁻¹ * (Z w)ᴴ * UnitaryCusps.Sfm ℂ) =
        ((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w) * ((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w)⁻¹ * ((Z w)ᴴ * UnitaryCusps.Sfm ℂ) by simp only [Matrix.mul_assoc],
        Matrix.mul_nonsing_inv _ hM, Matrix.one_mul]
    have key2 := congrArg star key
    rw [star_form, star_form] at key2
    show ((Z w)ᵀ *ᵥ (UnitaryCusps.Sfm ℂ *ᵥ star (FrameComplexStructure₂ Z w *ᵥ u w))) r = -(I * ((Z w)ᵀ *ᵥ (UnitaryCusps.Sfm ℂ *ᵥ star (u w))) r)
    have e1 : star (FrameComplexStructure₂ Z w *ᵥ u w) = (-I) • ((2 : ℂ) • star (Z w *ᵥ c) - star (u w)) := by
      rw [hJ]
      funext a
      simp [mul_sub]
    rw [e1, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, key2]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
def coL (Z : UnitaryCusps.InfiniteFrame F) : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] (InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) where
  toFun := coFr Z
  map_add' a b := by
    funext q
    obtain ⟨w, s | s⟩ := q
    · show coframeFirstHalf _ (a w + b w) s = coframeFirstHalf _ (a w) s + coframeFirstHalf _ (b w) s
      rw [map_add]; rfl
    · show ((Z w)ᵀ *ᵥ (UnitaryCusps.Sfm ℂ *ᵥ star (a w + b w))) s = ((Z w)ᵀ *ᵥ (UnitaryCusps.Sfm ℂ *ᵥ star (a w))) s + ((Z w)ᵀ *ᵥ (UnitaryCusps.Sfm ℂ *ᵥ star (b w))) s
      rw [star_add, Matrix.mulVec_add, Matrix.mulVec_add]; rfl
  map_smul' t a := by
    funext q
    obtain ⟨w, s | s⟩ := q
    · show coframeFirstHalf _ ((t : ℂ) • a w) s = (t : ℂ) * coframeFirstHalf _ (a w) s
      rw [map_smul]; rfl
    · show ((Z w)ᵀ *ᵥ (UnitaryCusps.Sfm ℂ *ᵥ star ((t : ℂ) • a w))) s = (t : ℂ) * ((Z w)ᵀ *ᵥ (UnitaryCusps.Sfm ℂ *ᵥ star (a w))) s
      have e : star ((t : ℂ) • a w) = (t : ℂ) • star (a w) := by
        funext b; simp
      rw [e, Matrix.mulVec_smul, Matrix.mulVec_smul]; rfl
theorem smul_of_I {ι : Type} (T : (Fin g → ℂ) →ₗ[ℝ] (ι → ℂ)) (TI : ∀ x, T (I • x) = I • T x) (a : ℂ) (x : Fin g → ℂ) :
    T (a • x) = a • T x := by
  have sm : a • x = a.re • x + a.im • I • x := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    nth_rewrite 1 [← Complex.re_add_im a]
    ring
  rw [sm, map_add, map_smul, map_smul, TI]
  funext q
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  nth_rewrite 3 [← Complex.re_add_im a]
  ring
theorem sum_of_I {ι : Type} (T : (Fin g → ℂ) →ₗ[ℝ] (ι → ℂ)) (TI : ∀ x, T (I • x) = I • T x) (x : Fin g → ℂ) (q : ι) :
    T x q = ∑ s, x s * T (Pi.single s 1) q := by
  have e : x = ∑ s, x s • (Pi.single s 1 : Fin g → ℂ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e]
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun s _ => by rw [smul_of_I T TI]; rfl
theorem mat_eq {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) {H : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] (Fin g → ℂ)}
    (bij : Function.Bijective H) (cx : ∀ u, H (fun w => FrameComplexStructure₂ Z w *ᵥ u w) = -(I • H u))
    {V : Fin g → InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ} (hV : ∀ r, H (V r) = Pi.single r 1)
    (ε : Fin g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r) (U : Fin g → InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) :
    (Matrix.of fun r q => coFr Z (U r) (ε q)) =
      (Matrix.of fun r s => H (U r) s) * Matrix.of fun s q => coFr Z (V s) (ε q) := by
  let e := LinearEquiv.ofBijective H bij
  let T : (Fin g → ℂ) →ₗ[ℝ] (InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) := coL Z ∘ₗ e.symm.toLinearMap
  have hT : ∀ u, T (H u) = coFr Z u := fun u => by
    show coFr Z (e.symm (e u)) = _
    rw [e.symm_apply_apply]
  have TI : ∀ x, T (I • x) = I • T x := fun x => by
    obtain ⟨u, rfl⟩ := bij.2 x
    have e1 : I • H u = H (-(fun w => FrameComplexStructure₂ Z w *ᵥ u w)) := by rw [map_neg, cx, neg_neg]
    rw [e1, hT, hT]
    funext q
    have : coFr Z (-(fun w => FrameComplexStructure₂ Z w *ᵥ u w)) = -coFr Z (fun w => FrameComplexStructure₂ Z w *ᵥ u w) := map_neg (coL Z) _
    rw [this]
    simp [coFr_J hZ]
  ext r q
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [← hT, sum_of_I T TI]
  exact Finset.sum_congr rfl fun s _ => by rw [← hV, hT]
theorem coFrHol {s : Set (Fin n → ℂ)} {Z : (Fin n → ℂ) → UnitaryCusps.InfiniteFrame F} (dZ : DifferentiableOn ℂ Z s)
    (neg : ∀ z ∈ s, UnitaryCusps.IsNeg (Z z)) (u : InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) (q : InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r) :
    DifferentiableOn ℂ (fun z => coFr (Z z) u q) s := by
  obtain ⟨w, b | b⟩ := q
  · simp only [coFr, Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    refine (differentiableOn_const _).sub (DifferentiableOn.fun_sum fun k _ => DifferentiableOn.mul
      (DifferentiableOn.fun_sum fun l _ => (entryHol dZ w _ _).mul ?_) (differentiableOn_const _))
    exact invHol (M := fun z => (Z z w).toRows₂) (fun a b => entryHol dZ w _ _) (fun z hz => (NormalizedFrameContinuity.neg_det (neg z hz) w).1) _ _
  · simp only [coFr, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact DifferentiableOn.fun_sum fun k _ => (entryHol dZ w _ _).mul (differentiableOn_const _)
theorem differentiableOn_det_family {s : Set (Fin n → ℂ)} {H : (Fin n → ℂ) → (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] (Fin g → ℂ)}
    (hol : ∀ u, DifferentiableOn ℂ (fun z => H z u) s) (U : Fin g → InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) :
    DifferentiableOn ℂ (fun z => (Matrix.of fun r t => H z (U r) t : Matrix (Fin g) (Fin g) ℂ).det) s :=
  detHolG fun a b => differentiableOn_pi.1 (hol (U a)) b
theorem differentiableOn_det_coframe {s : Set (Fin n → ℂ)} {Z : (Fin n → ℂ) → UnitaryCusps.InfiniteFrame F} (dZ : DifferentiableOn ℂ Z s)
    (neg : ∀ z ∈ s, UnitaryCusps.IsNeg (Z z)) (U : Fin g → InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) (ε : Fin g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r) :
    DifferentiableOn ℂ (fun z => (Matrix.of fun r q => coFr (Z z) (U r) (ε q) : Matrix (Fin g) (Fin g) ℂ).det) s :=
  detHolG fun a b => coFrHol dZ neg (U a) (ε b)
theorem differentiableOn_prod_det_lowerBlock {s : Set (Fin n → ℂ)} {Z : (Fin n → ℂ) → UnitaryCusps.InfiniteFrame F} (dZ : DifferentiableOn ℂ Z s) :
    DifferentiableOn ℂ (fun z => ∏ w, ((Z z w).toRows₂).det) s :=
  prodHol Finset.univ fun w _ => detHol fun a b => entryHol dZ w (Sum.inr a) b
theorem holPhi {r : ℝ} {H : (Fin n → ℂ) → (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] (Fin g → ℂ)}
    (hol : ∀ u, DifferentiableOn ℂ (fun z => H z u) (Metric.ball 0 r)) (bij : ∀ z ∈ Metric.ball 0 r, Function.Bijective (H z))
    {Z : (Fin n → ℂ) → UnitaryCusps.InfiniteFrame F} (dZ : DifferentiableOn ℂ Z (Metric.ball 0 r))
    (neg : ∀ z ∈ Metric.ball 0 r, UnitaryCusps.IsNeg (Z z))
    (cx : ∀ z ∈ Metric.ball 0 r, ∀ u, H z (fun w => FrameComplexStructure₂ (Z z) w *ᵥ u w) = -(I • H z u))
    {V : (Fin n → ℂ) → Fin g → InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ} (hV : ∀ z ∈ Metric.ball 0 r, ∀ s, H z (V z s) = Pi.single s 1)
    (ε : Fin g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r) :
    DifferentiableOn ℂ (fun z => (∏ w, ((Z z w).toRows₂).det) * (Matrix.of fun s q => coFr (Z z) (V z s) (ε q)).det)
      (Metric.ball 0 r) := by
  intro z₀ h₀
  let U := V z₀
  let A : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ := fun z => Matrix.of fun r s => H z (U r) s
  let B : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ := fun z => Matrix.of fun r q => coFr (Z z) (U r) (ε q)
  have hA : DifferentiableOn ℂ (fun z => (A z).det) (Metric.ball 0 r) :=
    differentiableOn_det_family hol U
  have hB : DifferentiableOn ℂ (fun z => (B z).det) (Metric.ball 0 r) :=
    differentiableOn_det_coframe dZ neg U ε
  have hP : DifferentiableOn ℂ (fun z => ∏ w, ((Z z w).toRows₂).det) (Metric.ball 0 r) :=
    differentiableOn_prod_det_lowerBlock dZ
  have hA0 : (A z₀).det ≠ 0 := by
    have : A z₀ = 1 := by
      ext a b
      simp only [A, U, Matrix.of_apply, hV z₀ h₀, Pi.single_apply, Matrix.one_apply]
      simp [eq_comm]
    rw [this, det_one]; exact one_ne_zero
  have hO : IsOpen (Metric.ball (0 : Fin n → ℂ) r ∩ (fun z => (A z).det) ⁻¹' {0}ᶜ) :=
    hA.continuousOn.isOpen_inter_preimage Metric.isOpen_ball isOpen_compl_singleton
  have hm : Metric.ball (0 : Fin n → ℂ) r ∩ (fun z => (A z).det) ⁻¹' {0}ᶜ ∈ nhds z₀ := hO.mem_nhds ⟨h₀, hA0⟩
  have hG : DifferentiableOn ℂ (fun z => (∏ w, ((Z z w).toRows₂).det) * ((B z).det / (A z).det))
      (Metric.ball 0 r ∩ (fun z => (A z).det) ⁻¹' {0}ᶜ) := by
    simp only [div_eq_mul_inv]
    exact (hP.mono Set.inter_subset_left).mul ((hB.mono Set.inter_subset_left).mul ((hA.mono Set.inter_subset_left).inv fun z hz => hz.2))
  refine ((hG.differentiableAt hm).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hm fun z hz => ?_)).differentiableWithinAt
  have := mat_eq (neg z hz.1) (bij z hz.1) (cx z hz.1) (hV z hz.1) ε U
  show _ * _ = _ * ((B z).det / (A z).det)
  rw [show B z = A z * _ from this, det_mul, mul_div_cancel_left₀ _ hz.2]
end HolomorphicDeterminantProduct
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex Topology
open scoped ComplexOrder
noncomputable section
namespace IwahoriModel
namespace BaireIdentityTheorem
open «un-hol»
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {n : ℕ}
theorem id_ball {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {r : ℝ} {f : (Fin n → ℂ) → E}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) {z₁ : Fin n → ℂ} (h1 : z₁ ∈ Metric.ball 0 r)
    (hz : ∀ᶠ z in 𝓝 z₁, f z = 0) {z : Fin n → ℂ} (h2 : z ∈ Metric.ball 0 r) : f z = 0 := by
  let l : ℂ → Fin n → ℂ := fun t => z₁ + t • (z - z₁)
  have cl : Differentiable ℂ l := (differentiable_const _).add (differentiable_id.smul_const _)
  let D : Set ℂ := l ⁻¹' Metric.ball 0 r
  have oD : IsOpen D := Metric.isOpen_ball.preimage cl.continuous
  have l0 : l 0 = z₁ := by simp [l]
  have l1 : l 1 = z := by simp [l]
  have cD : Convex ℝ D := by
    intro a ha b hb s t hs ht hst
    have e : l (s • a + t • b) = s • l a + t • l b := by
      have ht' : t = 1 - s := by linarith
      subst ht'
      funext i
      simp only [l, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul, Pi.sub_apply]
      push_cast
      ring
    show l _ ∈ Metric.ball (0 : Fin n → ℂ) r
    rw [e]
    exact convex_ball (0 : Fin n → ℂ) r ha hb hs ht hst
  have hd : DifferentiableOn ℂ (f ∘ l) D := hf.comp cl.differentiableOn fun t ht => ht
  have ha := hd.analyticOnNhd oD
  have h0 : (0 : ℂ) ∈ D := by show l 0 ∈ Metric.ball (0 : Fin n → ℂ) r; rwa [l0]
  have hev : (f ∘ l) =ᶠ[𝓝 0] 0 := by
    have : Filter.Tendsto l (𝓝 0) (𝓝 z₁) := by
      have := cl.continuous.tendsto 0
      rwa [l0] at this
    exact this.eventually hz
  have := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero cD.isPreconnected h0 hev
  have h3 : (f ∘ l) 1 = 0 := this (show l 1 ∈ Metric.ball (0 : Fin n → ℂ) r by rwa [l1])
  simpa [l1] using h3
theorem baire_id {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {r : ℝ} (hr : 0 < r) {ι : Type}
    [Countable ι] {f : ι → (Fin n → ℂ) → E} {g : (Fin n → ℂ) → E} (hf : ∀ i, DifferentiableOn ℂ (f i) (Metric.ball 0 r))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 r)) (cov : ∀ z ∈ Metric.ball 0 r, ∃ i, f i z = g z) :
    ∃ i, ∀ z ∈ Metric.ball 0 r, f i z = g z := by
  let B := Metric.ball (0 : Fin n → ℂ) r
  have oB : IsOpen B := Metric.isOpen_ball
  have : LocallyCompactSpace B := oB.locallyCompactSpace
  have : Nonempty B := ⟨⟨0, Metric.mem_ball_self hr⟩⟩
  have hc : ∀ i, IsClosed {z : B | f i z.1 = g z.1} := fun i =>
    isClosed_eq (continuousOn_iff_continuous_domRestrict.1 (hf i).continuousOn)
      (continuousOn_iff_continuous_domRestrict.1 hg.continuousOn)
  obtain ⟨i, z₁, hz₁⟩ := nonempty_interior_of_iUnion_of_closed hc (Set.eq_univ_of_forall fun z => by
    obtain ⟨i, hi⟩ := cov z.1 z.2
    exact Set.mem_iUnion.2 ⟨i, hi⟩)
  refine ⟨i, fun z hz => ?_⟩
  have hev : ∀ᶠ z in 𝓝 z₁.1, (fun z => f i z - g z) z = 0 := by
    have h1 : ∀ᶠ y in 𝓝 z₁, f i y.1 = g y.1 := Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hz₁) fun y hy => hy
    rw [nhds_subtype_eq_comap, Filter.eventually_comap] at h1
    filter_upwards [h1, oB.mem_nhds z₁.2] with y hy hyB
    exact sub_eq_zero.2 (hy ⟨y, hyB⟩ rfl)
  exact sub_eq_zero.1 (id_ball ((hf i).sub hg) z₁.2 hev hz)
instance countF : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
instance countG : Countable (GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) := by
  have : Countable (Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) := inferInstanceAs (Countable (UnitaryLift.EvenUnitaryIndex Rank.r → UnitaryLift.EvenUnitaryIndex Rank.r → F))
  exact (Units.val_injective (α := Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F)).countable
theorem normHol {s : Set (Fin n → ℂ)} {Z : (Fin n → ℂ) → UnitaryCusps.InfiniteFrame F} (hE : ∀ w a b, DifferentiableOn ℂ (fun z => Z z w a b) s)
    (neg : ∀ z ∈ s, UnitaryCusps.IsNeg (Z z)) (w : InfinitePlace F) (a b : Fin Rank.r) :
    DifferentiableOn ℂ (fun z => NormalizedFrameContinuity.frameNorm (Z z) w a b) s := by
  simp only [NormalizedFrameContinuity.frameNorm, Matrix.mul_apply]
  exact DifferentiableOn.fun_sum fun k _ => (hE w _ _).mul (invHol (M := fun z => (Z z w).toRows₂)
    (fun a b => hE w _ _) (fun z hz => (NormalizedFrameContinuity.neg_det (neg z hz) w).1) _ _)
theorem actHol {s : Set (Fin n → ℂ)} {Z : (Fin n → ℂ) → UnitaryCusps.InfiniteFrame F} (dZ : DifferentiableOn ℂ Z s)
    (γ : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) (w : InfinitePlace F) (a : UnitaryLift.EvenUnitaryIndex Rank.r) (b : Fin Rank.r) :
    DifferentiableOn ℂ (fun z => UnitaryCusps.actF γ (Z z) w a b) s := by
  simp only [UnitaryCusps.actF, Matrix.mul_apply]
  exact DifferentiableOn.fun_sum fun k _ => (HolomorphicDeterminantProduct.entryHol dZ w _ _).const_mul _
theorem frame_one {r : ℝ} (hr : 0 < r) {v₂ v : (Fin n → ℂ) → UnitaryCusps.InfiniteFrame F} (d₂ : DifferentiableOn ℂ v₂ (Metric.ball 0 r))
    (dv : DifferentiableOn ℂ v (Metric.ball 0 r)) (n₂ : ∀ z ∈ Metric.ball 0 r, UnitaryCusps.IsNeg (v₂ z))
    (nv : ∀ z ∈ Metric.ball 0 r, UnitaryCusps.IsNeg (v z)) {G : Set (GL (UnitaryLift.EvenUnitaryIndex Rank.r) F)} (hG : ∀ γ ∈ G, γ ∈ GUq F)
    (cov : ∀ z ∈ Metric.ball 0 r, ∃ γ ∈ G, NormalizedFrameContinuity.frameNorm (UnitaryCusps.actF γ.val (v₂ z)) = NormalizedFrameContinuity.frameNorm (v z)) :
    ∃ γ ∈ G, ∀ z ∈ Metric.ball 0 r, NormalizedFrameContinuity.frameNorm (UnitaryCusps.actF γ.val (v₂ z)) = NormalizedFrameContinuity.frameNorm (v z) := by
  let f : G → (Fin n → ℂ) → InfinitePlace F → Fin Rank.r → Fin Rank.r → ℂ := fun γ z w a b => NormalizedFrameContinuity.frameNorm (UnitaryCusps.actF γ.1.val (v₂ z)) w a b
  let g : (Fin n → ℂ) → InfinitePlace F → Fin Rank.r → Fin Rank.r → ℂ := fun z w a b => NormalizedFrameContinuity.frameNorm (v z) w a b
  have hf : ∀ γ, DifferentiableOn ℂ (f γ) (Metric.ball 0 r) := fun γ =>
    differentiableOn_pi.2 fun w => differentiableOn_pi.2 fun a => differentiableOn_pi.2 fun b =>
      normHol (Z := fun z => UnitaryCusps.actF γ.1.val (v₂ z)) (fun w a b => actHol d₂ _ w a b)
        (fun z hz => NormalizedFrameContinuity.neg_act ⟨γ.1, hG _ γ.2⟩ (n₂ z hz)) w a b
  have hg : DifferentiableOn ℂ g (Metric.ball 0 r) :=
    differentiableOn_pi.2 fun w => differentiableOn_pi.2 fun a => differentiableOn_pi.2 fun b =>
      normHol (fun w a b => HolomorphicDeterminantProduct.entryHol dv w a b) nv w a b
  obtain ⟨γ, hγ⟩ := baire_id hr hf hg fun z hz => by
    obtain ⟨γ, h1, h2⟩ := cov z hz
    exact ⟨⟨γ, h1⟩, funext fun w => funext fun a => funext fun b => congrFun (congrFun (congrFun h2 w) a) b⟩
  exact ⟨γ.1, γ.2, fun z hz => funext fun w => Matrix.ext fun a b => congrFun (congrFun (congrFun (hγ z hz) w) a) b⟩
theorem norm_eq {g : ℕ} {H : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] (Fin g → ℂ)} (inj : Function.Injective H)
    {Z Z' : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) (hZ' : UnitaryCusps.IsNeg Z') (cx : ∀ u, H (fun w => FrameComplexStructure₂ Z w *ᵥ u w) = -(I • H u))
    (cx' : ∀ u, H (fun w => FrameComplexStructure₂ Z' w *ᵥ u w) = -(I • H u)) : NormalizedFrameContinuity.frameNorm Z = NormalizedFrameContinuity.frameNorm Z' := by
  funext w
  have e1 := graphSolve (LeftColumnBlock H w)ᴴ (graphEq (w := w) hZ cx) (gramUnit (mulVec_injective_of_negative_frame hZ cx inj))
  have e2 := graphSolve (LeftColumnBlock H w)ᴴ (graphEq (w := w) hZ' cx') (gramUnit (mulVec_injective_of_negative_frame hZ cx inj))
  exact e1.trans e2.symm
theorem chg_of_norm {Z Z' : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) (hZ' : UnitaryCusps.IsNeg Z') (e : NormalizedFrameContinuity.frameNorm Z = NormalizedFrameContinuity.frameNorm Z') :
    ∃ hh : UnitaryCusps.PlacewiseMatrix F, UnitaryCusps.placeDetProduct hh ≠ 0 ∧ Z' = UnitaryCusps.changeFrame₂ Z hh := by
  obtain ⟨h1, d1, e1⟩ := NormalizedFrameContinuity.std_frameNorm hZ
  obtain ⟨h2, d2, e2⟩ := NormalizedFrameContinuity.std_frameNorm hZ'
  rw [e, e2] at e1
  have u2 : ∀ w, IsUnit (h2 w).det := fun w =>
    isUnit_iff_ne_zero.2 fun e => d2 (Finset.prod_eq_zero (Finset.mem_univ w) e)
  refine ⟨fun w => h1 w * (h2 w)⁻¹, ?_, ?_⟩
  · simp only [UnitaryCusps.placeDetProduct, Matrix.det_mul, Finset.prod_mul_distrib] at d1 d2 ⊢
    refine mul_ne_zero d1 (Finset.prod_ne_zero_iff.2 fun w _ => ?_)
    exact (Matrix.isUnit_nonsing_inv_det _ (u2 w)).ne_zero
  · funext w
    have := congrFun e1 w
    simp only [UnitaryCusps.changeFrame₂] at this ⊢
    rw [← Matrix.mul_assoc, ← this, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (u2 w), Matrix.mul_one]
end BaireIdentityTheorem
end IwahoriModel
end
end
