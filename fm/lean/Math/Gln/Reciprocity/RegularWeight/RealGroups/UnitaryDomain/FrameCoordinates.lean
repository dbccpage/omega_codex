import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.MatrixInequalities
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.AlgebraicityStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.UniformisedVarieties
import Gln.Functoriality.SmallRank.ModuliSpaces.PeriodMap.HolomorphicIntegrals
import Gln.Reciprocity.RegularWeight.RealGroups.UnitaryDomain.HolomorphicUniformisation
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Ampleness
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.RingValuedPoints
import Gln.Functoriality.SmallRank.Analysis.SeveralComplexVariables.Osgood
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UnitaryCusps.FrameCoordinateChange
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def matrixTauCoord (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ := z.toRows₁ * z.toRows₂⁻¹

theorem splitForm_mulVec_eq_elim (v : BlockIndex₅ → ℂ) : Sfm ℂ *ᵥ v = Sum.elim (v ∘ Sum.inr) (v ∘ Sum.inl) := by
  ext (i | i) <;> simp [Sfm, mulVec, dotProduct, fromBlocks, Fintype.sum_sum_type, one_apply]

theorem det_ne_of_neg (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) : z.toRows₂.det ≠ 0 := by
  intro h0
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hzx : z *ᵥ x = Sum.elim (z.toRows₁ *ᵥ x) 0 := by
    conv_lhs => rw [← fromRows_toRows z]
    rw [fromRows_mulVec, hx]
  have key : star x ⬝ᵥ ((-(zᴴ * Sfm ℂ * z)) *ᵥ x) = 0 := by
    rw [neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_neg, dotProduct_mulVec,
      ← star_mulVec, hzx, splitForm_mulVec_eq_elim]
    simp [dotProduct, Fintype.sum_sum_type]
  exact (hz.dotProduct_mulVec_pos hx0).ne' key

theorem matrixTauCoord_mul (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (h : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (hh : h.det ≠ 0) :
    matrixTauCoord (z * h) = matrixTauCoord z := by
  have e : z * h = fromRows (z.toRows₁ * h) (z.toRows₂ * h) := by
    conv_lhs => rw [← fromRows_toRows z]
    rw [fromRows_mul]
  rw [matrixTauCoord, matrixTauCoord, e, toRows₁_fromRows, toRows₂_fromRows, Matrix.mul_inv_rev, Matrix.mul_assoc,
    ← Matrix.mul_assoc h, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hh), Matrix.one_mul]

theorem eq_mul_of_matrixTauCoord_eq (z z' : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (h1 : z.toRows₂.det ≠ 0) (h2 : z'.toRows₂.det ≠ 0)
    (e : matrixTauCoord z = matrixTauCoord z') : z' = z * (z.toRows₂⁻¹ * z'.toRows₂) := by
  have ez : ∀ H : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ, z * H = fromRows (z.toRows₁ * H) (z.toRows₂ * H) := fun H => by
    conv_lhs => rw [← fromRows_toRows z]
    rw [fromRows_mul]
  rw [ez, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h1), Matrix.one_mul]
  have : z.toRows₁ * z.toRows₂⁻¹ * z'.toRows₂ = z'.toRows₁ := by
    change matrixTauCoord z * _ = _
    rw [e, matrixTauCoord, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h2), Matrix.mul_one]
  rw [this, fromRows_toRows]

theorem det_inv_mul_ne (a b : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (ha : a.det ≠ 0) (hb : b.det ≠ 0) :
    (a⁻¹ * b).det ≠ 0 := by
  rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv']
  exact mul_ne_zero (inv_ne_zero ha) hb

theorem neg_mul_same (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (h : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ)
    (hh : h.det ≠ 0) : (-((z * h)ᴴ * Sfm ℂ * (z * h))).PosDef := by
  have e : -((z * h)ᴴ * Sfm ℂ * (z * h)) = hᴴ * (-(zᴴ * Sfm ℂ * z)) * h := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  rw [e]
  exact hz.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det h).2
    (isUnit_iff_ne_zero.2 hh)))

theorem det_ne_zero_of_detProd_ne_zero (h : PlacewiseMatrix F) (hh : placeDetProduct h ≠ 0) (w : InfinitePlace F) : (h w).det ≠ 0 :=
  Finset.prod_ne_zero_iff.1 hh w (Finset.mem_univ _)

theorem isNeg_frameChange {Z : InfiniteFrame F} (hZ : IsNeg Z) {h : PlacewiseMatrix F} (hh : ∀ w, (h w).det ≠ 0) : IsNeg (changeFrame₂ Z h) :=
  fun w => neg_mul_same (Z w) (hZ w) (h w) (hh w)

theorem splitForm_map_ringHom (e : F →+* ℂ) : (Sfm F).map e = Sfm ℂ := by
  simp [Sfm, fromBlocks_map]

theorem uni_map {g : GL BlockIndex₅ F} (hg : IsUni g) (w : InfinitePlace F) :
    (g.val.map w.embedding)ᴴ * Sfm ℂ * g.val.map w.embedding = Sfm ℂ := by
  have h1 := congrArg (fun M => M.map w.embedding) hg
  simp only [Matrix.map_mul, splitForm_map_ringHom] at h1
  rw [← h1]
  congr 2
  ext a b
  simp [conjTranspose_apply, cmConjugation, IsCMField.complexEmbedding_complexConj]

theorem isNeg_act_unitary {g : GL BlockIndex₅ F} (hg : IsUni g) {Z : InfiniteFrame F} (hZ : IsNeg Z) : IsNeg (actF g.val Z) := by
  intro w
  have e : (actF g.val Z w)ᴴ * Sfm ℂ * actF g.val Z w = (Z w)ᴴ * Sfm ℂ * Z w := by
    simp only [actF, conjTranspose_mul]
    calc _ = (Z w)ᴴ * ((g.val.map w.embedding)ᴴ * Sfm ℂ * g.val.map w.embedding) * Z w := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [uni_map hg w]
  rw [e]; exact hZ w

theorem std_form (ζ : PlacewiseMatrix F) (w : InfinitePlace F) :
    (standardFrame ζ w)ᴴ * Sfm ℂ * standardFrame ζ w = ζ w + (ζ w)ᴴ := by
  simp only [standardFrame]
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, Sfm, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp [add_comm]

theorem neg_std_iff (ζ : PlacewiseMatrix F) : IsNeg (standardFrame ζ) ↔ InDom ζ := by
  refine forall_congr' fun w => ?_
  rw [std_form, add_comm]

end UnitaryCusps.FrameCoordinateChange
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology Metric
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UnitaryCusps.FrameCoordinateChange
variable [IwahoriModel.Rank]
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def eqvIdx (F : Type) [Field F] [NumberField F] [IsCMField F] : Fin (unitaryDomainDim F) ≃ InfinitePlace F × Fin IwahoriModel.Rank.r × Fin IwahoriModel.Rank.r :=
  Fintype.equivOfCardEq (by simp [unitaryDomainDim, Fintype.card_prod]; ring)

def flatTauCoord (Z : InfiniteFrame F) : Fin (unitaryDomainDim F) → ℂ := fun k => matrixTauCoord (Z (eqvIdx F k).1) (eqvIdx F k).2.1 (eqvIdx F k).2.2

def IsBottomBlockInvertible (Z : InfiniteFrame F) : Prop := ∀ w, (Z w).toRows₂.det ≠ 0

theorem matrixTauCoord_eq_of_flatTauCoord_eq {Z Z' : InfiniteFrame F} (h : flatTauCoord Z = flatTauCoord Z') (w : InfinitePlace F) : matrixTauCoord (Z w) = matrixTauCoord (Z' w) := by
  ext a b
  have := congrFun h ((eqvIdx F).symm (w, a, b))
  simpa [flatTauCoord] using this

theorem exists_frameChange_of_flatTauCoord_eq {Z Z' : InfiniteFrame F} (h1 : IsBottomBlockInvertible Z) (h2 : IsBottomBlockInvertible Z') (e : flatTauCoord Z = flatTauCoord Z') :
    ∃ h : PlacewiseMatrix F, placeDetProduct h ≠ 0 ∧ Z' = changeFrame₂ Z h := by
  refine ⟨fun w => (Z w).toRows₂⁻¹ * (Z' w).toRows₂, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun w _ => det_inv_mul_ne _ _ (h1 w) (h2 w)
  · funext w
    exact eq_mul_of_matrixTauCoord_eq _ _ (h1 w) (h2 w) (matrixTauCoord_eq_of_flatTauCoord_eq e w)

theorem flatTauCoord_frameChange (Z : InfiniteFrame F) {h : PlacewiseMatrix F} (hh : ∀ w, (h w).det ≠ 0) : flatTauCoord (changeFrame₂ Z h) = flatTauCoord Z := by
  funext k
  simp only [flatTauCoord, changeFrame₂]
  rw [matrixTauCoord_mul _ _ (hh _)]

theorem toRows₂_mul (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (h : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) : (z * h).toRows₂ = z.toRows₂ * h := by
  ext a b; simp [Matrix.mul_apply, toRows₂]

theorem isBottomBlockInvertible_of_chg {Z : InfiniteFrame F} {h : PlacewiseMatrix F} (hZ : IsBottomBlockInvertible (changeFrame₂ Z h)) : IsBottomBlockInvertible Z := by
  intro w hw
  apply hZ w
  simp only [changeFrame₂, toRows₂_mul, det_mul, hw, zero_mul]

theorem isBottomBlockInvertible_of_neg {Z : InfiniteFrame F} (hZ : IsNeg Z) : IsBottomBlockInvertible Z := fun w => det_ne_of_neg _ (hZ w)

theorem det_diff {E n : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype n] [DecidableEq n]
    (M : E → Matrix n n ℂ) (x : E) (hM : ∀ i j, DifferentiableAt ℂ (fun p => M p i j) x) :
    DifferentiableAt ℂ (fun p => (M p).det) x := by
  simp only [det_apply']
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  refine (differentiableAt_const _).mul ?_
  have := (HasFDerivAt.finsetProd (u := Finset.univ) (g := fun i p => M p (σ i) i)
    (fun i _ => (hM (σ i) i).hasFDerivAt)).differentiableAt
  simpa only [Finset.prod_apply] using this

theorem inv_entry_diff {E n : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype n] [DecidableEq n]
    (M : E → Matrix n n ℂ) (x : E) (hM : ∀ i j, DifferentiableAt ℂ (fun p => M p i j) x) (hd : (M x).det ≠ 0)
    (a b : n) : DifferentiableAt ℂ (fun p => (M p)⁻¹ a b) x := by
  simp only [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine ((det_diff M x hM).inv hd).mul (det_diff _ x fun i j => ?_)
  by_cases h : i = b
  · subst h; simp [updateRow_self]
  · simpa [updateRow_ne h] using hM i j

theorem differentiableAt_matrixTauCoord {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (V : E → Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (x : E)
    (hV : ∀ i j, DifferentiableAt ℂ (fun p => V p i j) x) (hd : (V x).toRows₂.det ≠ 0) (a b : Fin IwahoriModel.Rank.r) :
    DifferentiableAt ℂ (fun p => matrixTauCoord (V p) a b) x := by
  simp only [matrixTauCoord, Matrix.mul_apply]
  refine DifferentiableAt.fun_sum fun c _ => ?_
  exact (hV _ _).mul (inv_entry_diff (fun p => (V p).toRows₂) x (fun i j => hV _ _) hd c b)

def infiniteFrameEntryCLM (w : InfinitePlace F) (i : BlockIndex₅) (j : Fin IwahoriModel.Rank.r) : InfiniteFrame F →L[ℂ] ℂ :=
  { toFun := fun Z => Z w i j
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := by fun_prop }

theorem differentiableAt_flatTauCoord {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (V : E → InfiniteFrame F) (x : E)
    (hV : DifferentiableAt ℂ V x) (hd : IsBottomBlockInvertible (V x)) : DifferentiableAt ℂ (fun p => flatTauCoord (V p)) x := by
  rw [differentiableAt_pi]
  intro k
  exact differentiableAt_matrixTauCoord (fun p => V p (eqvIdx F k).1) x (fun i j => (infiniteFrameEntryCLM (eqvIdx F k).1 i j).differentiableAt.comp x hV) (hd _) _ _

end UnitaryCusps.FrameCoordinateChange
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology Metric
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UnitaryCusps.FrameCoordinateChange
variable [IwahoriModel.Rank]
open UniformisedCompactification (Osgood)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem locInv (ho : Osgood) {n : ℕ} (g : (Fin n → ℂ) → (Fin n → ℂ)) {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball 0 r)) (hi : Set.InjOn g (ball 0 r)) :
    ∃ (O : Set (Fin n → ℂ)) (ψ : (Fin n → ℂ) → (Fin n → ℂ)), IsOpen O ∧ g 0 ∈ O ∧ ψ (g 0) = 0 ∧
      DifferentiableOn ℂ ψ O ∧ ∀ x ∈ O, ψ x ∈ ball (0 : Fin n → ℂ) r ∧ g (ψ x) = x := by
  have hdet := ho n (ball 0 r) g isOpen_ball hg hi
  have hc := UnitarySimilitudeShimura.HolomorphicSmoothness.hol_contDiffOn isOpen_ball hg
  have hs : ∀ z (hz : z ∈ ball (0 : Fin n → ℂ) r), HasStrictFDerivAt g
      ((LinearMap.equivOfDetNeZero _ (hdet z hz)).toContinuousLinearEquiv : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) z :=
    fun z hz => by
      have := (hc.contDiffAt (isOpen_ball.mem_nhds hz)).hasStrictFDerivAt (by simp)
      have e : ((LinearMap.equivOfDetNeZero _ (hdet z hz)).toContinuousLinearEquiv :
          (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) = fderiv ℂ g z := ContinuousLinearMap.ext fun v => rfl
      rw [e]; exact this
  have h0 : (0 : Fin n → ℂ) ∈ ball (0 : Fin n → ℂ) r := mem_ball_self hr
  set P := (hs 0 h0).toOpenPartialHomeomorph g with hP
  have hPc : ⇑P = g := (hs 0 h0).toOpenPartialHomeomorph_coe
  have hsrc : (0 : Fin n → ℂ) ∈ P.source := (hs 0 h0).mem_toOpenPartialHomeomorph_source
  have htg : g 0 ∈ P.target := (hs 0 h0).image_mem_toOpenPartialHomeomorph_target
  have hl : P.symm (g 0) = 0 := by
    have := P.left_inv hsrc
    rwa [hPc] at this
  refine ⟨P.target ∩ P.symm ⁻¹' ball 0 r, P.symm, P.isOpen_inter_preimage_symm isOpen_ball,
    ⟨htg, by simp only [Set.mem_preimage, hl, h0]⟩, hl, ?_, fun x hx => ⟨hx.2, ?_⟩⟩
  · intro x hx
    have hz := hx.2
    have hd := (hs _ hz).hasFDerivAt
    have hd' : HasFDerivAt (⇑P) ((LinearMap.equivOfDetNeZero _ (hdet _ hz)).toContinuousLinearEquiv :
        (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (P.symm x) := by rw [hPc]; exact hd
    exact (P.hasFDerivAt_symm hx.1 hd').differentiableAt.differentiableWithinAt
  · have := P.right_inv hx.1
    rwa [hPc] at this

theorem differentiableAt_frame_of_entries {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (V : E → InfiniteFrame F) (x : E)
    (h : ∀ w i j, DifferentiableAt ℂ (fun p => V p w i j) x) : DifferentiableAt ℂ V x := by
  have : DifferentiableAt ℂ (fun p => (fun w i j => V p w i j : InfinitePlace F → BlockIndex₅ → Fin IwahoriModel.Rank.r → ℂ)) x :=
    differentiableAt_pi.2 fun w => differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => h w i j
  exact this

def placeMatrixEntryCLM (w : InfinitePlace F) (a b : Fin IwahoriModel.Rank.r) : PlacewiseMatrix F →L[ℂ] ℂ :=
  { toFun := fun ζ => ζ w a b
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := by fun_prop }

theorem act_diff (g : Matrix BlockIndex₅ BlockIndex₅ F) (Z : InfiniteFrame F) : DifferentiableAt ℂ (fun Z' : InfiniteFrame F => actF g Z') Z := by
  refine differentiableAt_frame_of_entries _ _ fun w i j => ?_
  simp only [actF, Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ => (infiniteFrameEntryCLM w k j).differentiableAt.const_mul _

theorem actStd_diff (g : Matrix BlockIndex₅ BlockIndex₅ F) (ζ : PlacewiseMatrix F) :
    DifferentiableAt ℂ (fun ζ' : PlacewiseMatrix F => actF g (standardFrame ζ')) ζ := by
  refine differentiableAt_frame_of_entries _ _ fun w i j => ?_
  simp only [actF, standardFrame, Matrix.mul_apply, Fintype.sum_sum_type, fromRows_apply_inl, fromRows_apply_inr]
  exact (DifferentiableAt.fun_sum fun k _ => (placeMatrixEntryCLM w k j).differentiableAt.const_mul _).add
    (differentiableAt_const _)

end UnitaryCusps.FrameCoordinateChange
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NumberField Matrix Filter Topology Metric
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev algOn jpA evA rho)
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UnitaryCusps.FrameCoordinateChange
variable [IwahoriModel.Rank]
open UniformisedCompactification (Osgood)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}

theorem frameAction_one (Z : InfiniteFrame F) : actF (1 : GL BlockIndex₅ F).val Z = Z := by
  funext w; simp [actF]

def ptOf (u : Unif F f ω a) (j : u.J) (Z : InfiniteFrame F) (hZ : IsNeg Z) : ComplexPointsOver f := ⟨u.π j Z, u.ovr j Z hZ⟩

theorem chartAt (ho : Osgood) [hs : SmoothOfRelativeDimension (unitaryDomainDim F) f] (u : Unif F f ω a) (j : u.J)
    (Z₀ : InfiniteFrame F) (hZ₀ : IsNeg Z₀) (i : ω.I) (hi : In (ptOf u j Z₀ hZ₀) (a ⁻¹ᵁ ω.U i)) :
    ∃ (W : Y.Opens) (_ : IsAffineOpen W) (γ : GL BlockIndex₅ F) (O : Set (Fin (unitaryDomainDim F) → ℂ))
      (ψ : (Fin (unitaryDomainDim F) → ℂ) → (Fin (unitaryDomainDim F) → ℂ)) (v : (Fin (unitaryDomainDim F) → ℂ) → InfiniteFrame F)
      (q : (Fin (unitaryDomainDim F) → ℂ) → ComplexPointsOver f) (r : ℝ),
      W ≤ a ⁻¹ᵁ ω.U i ∧ γ ∈ u.Γ j ∧ IsBottomBlockInvertible (actF γ.val Z₀) ∧ IsOpen O ∧ flatTauCoord (actF γ.val Z₀) ∈ O ∧
      ψ (flatTauCoord (actF γ.val Z₀)) = 0 ∧ DifferentiableOn ℂ ψ O ∧ (∀ x ∈ O, ψ x ∈ ball 0 r ∧ flatTauCoord (v (ψ x)) = x) ∧
      DifferentiableOn ℂ v (ball 0 r) ∧ DifferentiableOn ℂ (fun z => u.φ i j (v z)) (ball 0 r) ∧
      (∀ z ∈ ball (0 : Fin (unitaryDomainDim F) → ℂ) r, IsNeg (v z) ∧ (q z).1 = u.π j (v z) ∧ In (q z) W) ∧
      (∀ b : Γ(Y, W), DifferentiableOn ℂ (fun z => ev W b (q z)) (ball 0 r)) ∧ q 0 = ptOf u j Z₀ hZ₀ ∧
      Set.InjOn q (ball 0 r) ∧ 0 < r ∧
      ∀ ε > 0, ∀ᶠ p in 𝓝 (ptOf u j Z₀ hZ₀), ∃ z ∈ ball (0 : Fin (unitaryDomainDim F) → ℂ) (min r ε), q z = p := by
  obtain ⟨W, hW, hy, hle, hst⟩ := UnitarySimilitudeShimura.AutomorphicAmpleness.exists_std hs hi
  let := algOn f W
  have : Algebra.IsStandardSmoothOfRelativeDimension (unitaryDomainDim F) ℂ Γ(Y, W) := hst.toAlgebra
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (R := ℂ) (S := Γ(Y, W)) (unitaryDomainDim F)
  have hfin : Algebra.FiniteType ℂ Γ(Y, W) := inferInstance
  have hf : (hW.fromSpec : Sp Γ(Y, W) ⟶ Y) ≫ f = specMapOfRingHom₂ (algebraMap ℂ Γ(Y, W)) := UnitarySimilitudeShimura.AutomorphicAmpleness.fromSpec_f hW
  have hU : ⊤ ≤ ((hW.fromSpec : Sp Γ(Y, W) ⟶ Y) ≫ a) ⁻¹ᵁ ω.U i := by
    intro p _
    change ((hW.fromSpec : Sp Γ(Y, W) ⟶ Y) ≫ a) p ∈ ω.U i
    rw [Scheme.Hom.comp_apply]
    exact hle (hW.range_fromSpec ▸ Set.mem_range_self _ : _ ∈ (W : Set Y))
  obtain ⟨c, j', v, hv, hφv, hz⟩ := u.hol i Γ(Y, W) (unitaryDomainDim F) hW.fromSpec (evA (ptOf u j Z₀ hZ₀) W hy) hf hU
  have hA : algebraMap ℂ Γ(Y, W) = rho f W := rfl
  obtain ⟨q, hq⟩ : ∃ q : (Fin (unitaryDomainDim F) → ℂ) → ComplexPointsOver f, q = fun z => jpA hW hA (c.σ z) := ⟨_, rfl⟩
  have hq1 : ∀ z ∈ ball (0 : Fin (unitaryDomainDim F) → ℂ) c.r, (q z).1 = u.π j' (v z) := fun z hz' => by
    rw [(hz z hz').2, hq]; rfl
  have hqW : ∀ z, In (q z) W := fun z => by rw [hq]; exact UnitarySimilitudeShimura.AutomorphicAmpleness.pointOfAlgHom_mem hW hA _
  have hev : ∀ z b, ev W b (q z) = c.σ z b := fun z b => by rw [hq]; exact UnitarySimilitudeShimura.AutomorphicAmpleness.eval_pointOfAlgHom hW hA _ b
  have hq0 : q 0 = ptOf u j Z₀ hZ₀ := by
    refine UnitarySimilitudeShimura.AutomorphicAmpleness.complexPointsOver_ext_of_ev_eq hW (hqW 0) hy fun b => ?_
    rw [hev, c.ctr, UnitarySimilitudeShimura.AutomorphicAmpleness.evA_apply]
  have h00 : (0 : Fin (unitaryDomainDim F) → ℂ) ∈ ball 0 c.r := mem_ball_self c.pos
  have e0 : u.π j Z₀ = u.π j' (v 0) := by rw [← hq1 0 h00, hq0]; rfl
  obtain ⟨rfl, γ, hγ, h₀, hh₀, e₀⟩ := (u.eq_iff j j' Z₀ (v 0) hZ₀ (hz 0 h00).1).1 e0
  have hbot : IsBottomBlockInvertible (actF γ.val Z₀) := isBottomBlockInvertible_of_chg (by rw [← e₀]; exact isBottomBlockInvertible_of_neg (hz 0 h00).1)
  have hgd : DifferentiableOn ℂ (fun z => flatTauCoord (v z)) (ball 0 c.r) := fun z hz' =>
    (differentiableAt_flatTauCoord v z (hv.differentiableAt (isOpen_ball.mem_nhds hz')) (isBottomBlockInvertible_of_neg (hz z hz').1)).differentiableWithinAt
  have hinj : Set.InjOn q (ball 0 c.r) := fun z hz1 z' hz2 e =>
    c.inj hz1 hz2 (AlgHom.ext fun b => by rw [← hev, ← hev, e])
  have hginj : Set.InjOn (fun z => flatTauCoord (v z)) (ball 0 c.r) := fun z hz1 z' hz2 e => by
    obtain ⟨h, hh, e'⟩ := exists_frameChange_of_flatTauCoord_eq (isBottomBlockInvertible_of_neg (hz z hz1).1) (isBottomBlockInvertible_of_neg (hz z' hz2).1) e
    refine hinj hz1 hz2 (Subtype.ext ?_)
    rw [hq1 z hz1, hq1 z' hz2]
    exact (u.eq_iff j j (v z) (v z') (hz z hz1).1 (hz z' hz2).1).2 ⟨rfl, 1, one_mem _, h, hh, by rw [frameAction_one]; exact e'⟩
  obtain ⟨O, ψ, hO, hgO, hψ0, hψd, hψ⟩ := locInv ho _ c.pos hgd hginj
  have hg0 : flatTauCoord (v 0) = flatTauCoord (actF γ.val Z₀) := by rw [e₀, flatTauCoord_frameChange _ (det_ne_zero_of_detProd_ne_zero h₀ hh₀)]
  refine ⟨W, hW, γ, O, ψ, v, q, c.r, hle, hγ, hbot, hO, hg0 ▸ hgO, hg0 ▸ hψ0, hψd, hψ, hv, hφv,
    fun z hz' => ⟨(hz z hz').1, hq1 z hz', hqW z⟩, fun b => (c.hol b).congr fun z _ => hev z b, hq0, hinj,
    c.pos, fun ε hε => ?_⟩
  obtain ⟨S, ε', hε', hS⟩ := c.nhd ε hε
  have e1 : ∀ᶠ p in 𝓝 (ptOf u j Z₀ hZ₀), ∀ s ∈ S, ‖ev W s p - ev W s (ptOf u j Z₀ hZ₀)‖ < ε' := by
    rw [Filter.eventually_all_finset]
    intro s _
    have := (UnitarySimilitudeShimura.AutomorphicAmpleness.ev_cont s hy).tendsto
    rw [Metric.tendsto_nhds] at this
    simpa [dist_eq_norm] using this ε' hε'
  filter_upwards [e1, UnitarySimilitudeShimura.AutomorphicAmpleness.ev_in hy] with p h1 h2
  obtain ⟨z, hz', e⟩ := hS (evA p W h2) fun s hs' => by
    rw [UnitarySimilitudeShimura.AutomorphicAmpleness.evA_apply, UnitarySimilitudeShimura.AutomorphicAmpleness.evA_apply]; exact h1 s hs'
  exact ⟨z, hz', UnitarySimilitudeShimura.AutomorphicAmpleness.complexPointsOver_ext_of_ev_eq hW (hqW z) h2 fun b => by rw [hev, e, UnitarySimilitudeShimura.AutomorphicAmpleness.evA_apply]⟩

end UnitaryCusps.FrameCoordinateChange
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NumberField Matrix Filter Topology Metric
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UnitaryCusps.FrameCoordinateChange
variable [IwahoriModel.Rank]
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def detBot (Z : InfiniteFrame F) : ℂ := ∏ w, (Z w).toRows₂.det

theorem detBot_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (V : E → InfiniteFrame F) (x : E)
    (hV : DifferentiableAt ℂ V x) : DifferentiableAt ℂ (fun p => detBot (V p)) x := by
  have he : ∀ w i j, DifferentiableAt ℂ (fun p => V p w i j) x := fun w i j =>
    (infiniteFrameEntryCLM w i j).differentiableAt.comp x hV
  simp only [detBot]
  classical
  have := (HasFDerivAt.finsetProd (u := Finset.univ) (g := fun w p => (V p w).toRows₂.det)
    fun w _ => (det_diff (fun p => (V p w).toRows₂) x (fun i j => he w _ _)).hasFDerivAt).differentiableAt
  simpa only [Finset.prod_apply] using this

theorem detBot_ne {Z : InfiniteFrame F} (h : IsBottomBlockInvertible Z) : detBot Z ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => h w

theorem detBot_chg (Z : InfiniteFrame F) (h : PlacewiseMatrix F) : detBot (changeFrame₂ Z h) = detBot Z * placeDetProduct h := by
  simp only [detBot, placeDetProduct, changeFrame₂, toRows₂_mul, det_mul, Finset.prod_mul_distrib]

theorem isBottomBlockInvertible_nhds {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (V : E → InfiniteFrame F) (x : E)
    (hV : DifferentiableAt ℂ V x) (h : IsBottomBlockInvertible (V x)) : ∀ᶠ y in 𝓝 x, IsBottomBlockInvertible (V y) := by
  refine Filter.eventually_all.2 fun w => ?_
  have hc : ContinuousAt (fun p => (V p w).toRows₂.det) x :=
    (det_diff (fun p => (V p w).toRows₂) x fun i j => (infiniteFrameEntryCLM w _ _).differentiableAt.comp x hV).continuousAt
  exact hc.eventually_ne (h w)

theorem chg_chg_inv (Z : InfiniteFrame F) {h : PlacewiseMatrix F} (hh : ∀ w, (h w).det ≠ 0) :
    changeFrame₂ (changeFrame₂ Z h) (fun w => (h w)⁻¹) = Z := by
  funext w
  simp only [changeFrame₂, Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hh w)), Matrix.mul_one]

theorem act_inv_act (γ : GL BlockIndex₅ F) (Z : InfiniteFrame F) : actF (γ⁻¹).val (actF γ.val Z) = Z := by
  funext w
  simp only [actF, ← Matrix.mul_assoc, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  simp

theorem neg_back {γ : GL BlockIndex₅ F} (hγ : IsUni γ⁻¹) {X : InfiniteFrame F} {h : PlacewiseMatrix F} (hh : ∀ w, (h w).det ≠ 0)
    (H : IsNeg (changeFrame₂ (actF γ.val X) h)) : IsNeg (actF γ.val X) ∧ IsNeg X := by
  have h1 : IsNeg (actF γ.val X) := by
    have := isNeg_frameChange H (h := fun w => (h w)⁻¹) fun w => by
      rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero (hh w)
    rwa [chg_chg_inv _ hh] at this
  refine ⟨h1, ?_⟩
  have := isNeg_act_unitary hγ h1
  rwa [act_inv_act] at this

end UnitaryCusps.FrameCoordinateChange
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NumberField Matrix Filter Topology Metric
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UnitaryCusps.FrameCoordinateChange
variable [IwahoriModel.Rank]
open UniformisedCompactification (Osgood)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}

theorem exists_chart (u : Unif F f ω a) (j : u.J) (Z : InfiniteFrame F) (hZ : IsNeg Z) :
    ∃ i, In (ptOf u j Z hZ) (a ⁻¹ᵁ ω.U i) := by
  have : a ((ptOf u j Z hZ).1 (IsLocalRing.closedPoint ℂ)) ∈ (⨆ i, ω.U i) := by rw [ω.cov]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 this
  exact ⟨i, (UnitarySimilitudeShimura.AutomorphicAmpleness.in_iff _ _).2 hi⟩

theorem tendsto_pt (ho : Osgood) [SmoothOfRelativeDimension (unitaryDomainDim F) f] (u : Unif F f ω a) (j : u.J)
    (Z : ℕ → InfiniteFrame F) (Z₀ : InfiniteFrame F) (hZ : ∀ m, IsNeg (Z m)) (hZ₀ : IsNeg Z₀) (hl : Tendsto Z atTop (𝓝 Z₀)) :
    Tendsto (fun m => ptOf u j (Z m) (hZ m)) atTop (𝓝 (ptOf u j Z₀ hZ₀)) := by
  obtain ⟨i, hi⟩ := exists_chart u j Z₀ hZ₀
  obtain ⟨W, hW, γ, O, ψ, v, q, r, hle, hγ, hbot, hO, hO0, hψ0, hψd, hψ, hv, hφv, hvq, hevq, hq0, hinj, hr, -⟩ :=
    chartAt ho u j Z₀ hZ₀ i hi
  have hdμ := differentiableAt_flatTauCoord _ Z₀ (act_diff γ.val Z₀) hbot
  have e1 : ∀ᶠ m in atTop, IsBottomBlockInvertible (actF γ.val (Z m)) ∧ flatTauCoord (actF γ.val (Z m)) ∈ O :=
    hl.eventually ((isBottomBlockInvertible_nhds _ Z₀ (act_diff γ.val Z₀) hbot).and
      (hdμ.continuousAt.preimage_mem_nhds (hO.mem_nhds hO0)))
  have hψc : ContinuousAt ψ (flatTauCoord (actF γ.val Z₀)) := (hψd.differentiableAt (hO.mem_nhds hO0)).continuousAt
  have hz : Tendsto (fun m => ψ (flatTauCoord (actF γ.val (Z m)))) atTop (𝓝 0) := by
    rw [← hψ0]; exact hψc.tendsto.comp (hdμ.continuousAt.tendsto.comp hl)
  have h00 : (0 : Fin (unitaryDomainDim F) → ℂ) ∈ ball 0 r := mem_ball_self hr
  have hp0 : In (ptOf u j Z₀ hZ₀) W := hq0 ▸ (hvq 0 h00).2.2
  have hq : Tendsto (fun m => q (ψ (flatTauCoord (actF γ.val (Z m))))) atTop (𝓝 (ptOf u j Z₀ hZ₀)) := by
    refine UnitarySimilitudeShimura.AutomorphicAmpleness.tendsto_of_aff hW hp0 (e1.mono fun m hm => (hvq _ (hψ _ hm.2).1).2.2) fun b => ?_
    have hc : ContinuousAt (fun z => ev W b (q z)) 0 := ((hevq b).differentiableAt (isOpen_ball.mem_nhds h00)).continuousAt
    have := hc.tendsto.comp hz
    rwa [Function.comp_def, hq0] at this
  refine hq.congr' (e1.mono fun m ⟨hb, hm⟩ => ?_)
  obtain ⟨hz1, hz2⟩ := hψ _ hm
  obtain ⟨h, hh, e⟩ := exists_frameChange_of_flatTauCoord_eq hb (isBottomBlockInvertible_of_neg (hvq _ hz1).1) hz2.symm
  refine Subtype.ext ?_
  rw [(hvq _ hz1).2.1]
  exact ((u.eq_iff j j _ _ (hZ m) (hvq _ hz1).1).2 ⟨rfl, γ, hγ, h, hh, e⟩).symm

end UnitaryCusps.FrameCoordinateChange
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NumberField Matrix Filter Topology Metric
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UnitaryCusps.FrameCoordinateChange
variable [IwahoriModel.Rank]
open UniformisedCompactification (Osgood)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}

theorem not_noLim (ho : Osgood) [SmoothOfRelativeDimension (unitaryDomainDim F) f] (u : Unif F f ω a) (j j₀ : u.J)
    (Z : ℕ → InfiniteFrame F) (Z₀ : InfiniteFrame F) (hZ : ∀ m, IsNeg (Z m)) (hZ₀ : IsNeg Z₀)
    (hl : Tendsto (fun m => ptOf u j (Z m) (hZ m)) atTop (𝓝 (ptOf u j₀ Z₀ hZ₀))) : ¬ NoLim (u.Γ j) Z := by
  classical
  obtain ⟨i, hi⟩ := exists_chart u j₀ Z₀ hZ₀
  obtain ⟨W, hW, γ, O, ψ, v, q, r, hle, hγ, hbot, hO, hO0, hψ0, hψd, hψ, hv, hφv, hvq, hevq, hq0, hinj, hr, hnhd⟩ :=
    chartAt ho u j₀ Z₀ hZ₀ i hi
  let z : ℕ → (Fin (unitaryDomainDim F) → ℂ) := fun m =>
    if h : ∃ z ∈ ball (0 : Fin (unitaryDomainDim F) → ℂ) r, q z = ptOf u j (Z m) (hZ m) then h.choose else 0
  have hzs : ∀ m, (∃ z ∈ ball (0 : Fin (unitaryDomainDim F) → ℂ) r, q z = ptOf u j (Z m) (hZ m)) →
      z m ∈ ball 0 r ∧ q (z m) = ptOf u j (Z m) (hZ m) := fun m h => by
    simp only [z, dif_pos h]; exact h.choose_spec
  have hev : ∀ ε > 0, ∀ᶠ m in atTop, z m ∈ ball 0 r ∧ q (z m) = ptOf u j (Z m) (hZ m) ∧ ‖z m‖ < ε := by
    intro ε hε
    filter_upwards [hl.eventually (hnhd ε hε)] with m ⟨z', hz', e⟩
    have hz'r : z' ∈ ball (0 : Fin (unitaryDomainDim F) → ℂ) r := ball_subset_ball (min_le_left _ _) hz'
    obtain ⟨h1, h2⟩ := hzs m ⟨z', hz'r, e⟩
    have : z m = z' := hinj h1 hz'r (h2.trans e.symm)
    refine ⟨h1, h2, ?_⟩
    rw [this]
    have := mem_ball_zero_iff.1 hz'
    exact this.trans_le (min_le_right _ _)
  have htz : Tendsto z atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hev ε hε] with m hm
    simpa [dist_eq_norm] using hm.2.2
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (hev r hr)
  have H : ∀ m, ∃ γ' ∈ u.Γ j, ∃ h, placeDetProduct h ≠ 0 ∧ v (z (m + M)) = changeFrame₂ (actF γ'.val (Z (m + M))) h := by
    intro m
    obtain ⟨h1, h2, -⟩ := hM (m + M) (Nat.le_add_left _ _)
    have e : u.π j (Z (m + M)) = u.π j₀ (v (z (m + M))) := by
      rw [← (hvq _ h1).2.1, h2]; rfl
    exact ((u.eq_iff j j₀ _ _ (hZ _) (hvq _ h1).1).1 e).2
  choose γ' hγ' h' hh' e' using H
  intro hN
  apply hN (v 0) (fun m => m + M) γ' h' (hvq 0 (mem_ball_self hr)).1 (strictMono_id.add_const M) hγ' hh'
  have hc : ContinuousAt v 0 := (hv.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).continuousAt
  have := hc.tendsto.comp (htz.comp (tendsto_add_atTop_nat M))
  refine this.congr fun m => ?_
  exact e' m

end UnitaryCusps.FrameCoordinateChange

namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (Osgood)
open FrameCoordinateChange

theorem alTop (ho : Osgood) : UniformisationContinuousOpen := by
  intro F _ _ _ X Y _ f _ ω a _ u
  refine ⟨fun j Z Z₀ U h₀ hZ hZ₀ hl => ?_, fun j j₀ Z Z₀ U h₀ h hU hZ hZ₀ ht => ?_⟩
  · have hp := tendsto_pt ho u j Z Z₀ hZ hZ₀ hl
    refine ⟨hp.eventually (UnitarySimilitudeShimura.AutomorphicAmpleness.ev_in (f := f) (y := ptOf u j Z₀ hZ₀) h₀), fun h t => ?_⟩
    have := (UnitarySimilitudeShimura.AutomorphicAmpleness.ev_cont t (y := ptOf u j Z₀ hZ₀) h₀).tendsto.comp hp
    rw [UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of t (y := ptOf u j Z₀ hZ₀) h₀] at this
    refine this.congr fun m => ?_
    exact UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of t (y := ptOf u j (Z m) (hZ m)) (h m)
  · refine not_noLim ho u j j₀ Z Z₀ hZ hZ₀ ?_
    refine UnitarySimilitudeShimura.AutomorphicAmpleness.tendsto_of_aff hU (y := ptOf u j₀ Z₀ hZ₀) h₀ (Filter.Eventually.of_forall h) fun b => ?_
    rw [UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of b (y := ptOf u j₀ Z₀ hZ₀) h₀]
    refine (ht b).congr fun m => ?_
    exact (UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of b (y := ptOf u j (Z m) (hZ m)) (h m)).symm

end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (osgood)
theorem alTop' : UniformisationContinuousOpen := alTop osgood
end UnitaryCusps
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NumberField Matrix Filter Topology Metric
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (Osgood)
open FrameCoordinateChange
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem piHol (ho : Osgood) : PiHol := by
  intro F _ _ _ X Y _ f _ ω a _ u j i ζ₀ hd hi
  have hZ₀ : IsNeg (standardFrame ζ₀) := (neg_std_iff ζ₀).2 hd
  obtain ⟨W, hW, γ, O, ψ, v, q, r, hle, hγ, hbot, hO, hO0, hψ0, hψd, hψ, hv, hφv, hvq, hevq, hq0, hinj, hr, -⟩ :=
    chartAt ho u j (standardFrame ζ₀) hZ₀ i hi
  have hγi : IsUni γ⁻¹ := (u.ari j).uni _ (inv_mem hγ)
  obtain ⟨μ, hμ⟩ : ∃ μ : PlacewiseMatrix F → (Fin (unitaryDomainDim F) → ℂ), μ = fun ζ => flatTauCoord (actF γ.val (standardFrame ζ)) := ⟨_, rfl⟩
  have key : ∀ ζ, IsBottomBlockInvertible (actF γ.val (standardFrame ζ)) → μ ζ ∈ O → ∃ hS : IsNeg (standardFrame ζ), InDom ζ ∧
      ptOf u j (standardFrame ζ) hS = q (ψ (μ ζ)) ∧
      u.φ i j (standardFrame ζ) = u.φ i j (v (ψ (μ ζ))) * (detBot (actF γ.val (standardFrame ζ)) * (detBot (v (ψ (μ ζ))))⁻¹) ^ 2 := by
    intro ζ hb hm
    obtain ⟨hz1, hz2⟩ := hψ _ hm
    have hvn := (hvq _ hz1).1
    obtain ⟨h, hh, e⟩ := exists_frameChange_of_flatTauCoord_eq hb (isBottomBlockInvertible_of_neg hvn) (by rw [hz2, hμ])
    obtain ⟨hA, hS⟩ := neg_back hγi (det_ne_zero_of_detProd_ne_zero h hh) (e ▸ hvn)
    have hπ : u.π j (standardFrame ζ) = u.π j (v (ψ (μ ζ))) := (u.eq_iff j j _ _ hS hvn).2 ⟨rfl, γ, hγ, h, hh, e⟩
    refine ⟨hS, (neg_std_iff ζ).1 hS, Subtype.ext ?_, ?_⟩
    · rw [(hvq _ hz1).2.1]; exact hπ
    · have hD : detBot (actF γ.val (standardFrame ζ)) ≠ 0 := detBot_ne hb
      rw [e, detBot_chg, u.φ_hom _ _ _ _ hA hh, u.φ_inv _ _ _ hS _ hγ]
      field_simp
  have hUo : IsOpen {ζ | IsBottomBlockInvertible (actF γ.val (standardFrame ζ)) ∧ μ ζ ∈ O} := by
    refine isOpen_iff_mem_nhds.2 fun ζ ⟨hb, hm⟩ => ?_
    have hdμ : DifferentiableAt ℂ μ ζ := by rw [hμ]; exact differentiableAt_flatTauCoord _ ζ (actStd_diff γ.val ζ) hb
    exact (isBottomBlockInvertible_nhds _ ζ (actStd_diff γ.val ζ) hb).and (hdμ.continuousAt.preimage_mem_nhds (hO.mem_nhds hm))
  have hdz : ∀ ζ, IsBottomBlockInvertible (actF γ.val (standardFrame ζ)) → μ ζ ∈ O → DifferentiableAt ℂ (fun ζ => ψ (μ ζ)) ζ := by
    intro ζ hb hm
    have hdμ : DifferentiableAt ℂ μ ζ := by rw [hμ]; exact differentiableAt_flatTauCoord _ ζ (actStd_diff γ.val ζ) hb
    exact (hψd.differentiableAt (hO.mem_nhds hm)).comp ζ hdμ
  refine ⟨{ζ | IsBottomBlockInvertible (actF γ.val (standardFrame ζ)) ∧ μ ζ ∈ O}, hUo, ⟨hbot, by rw [hμ]; exact hO0⟩,
    fun ζ ⟨hb, hm⟩ => ?_, ?_, fun t => ?_⟩
  · obtain ⟨hS, hD, hp, -⟩ := key ζ hb hm
    refine ⟨hD, ?_⟩
    have := ((hvq _ (hψ _ hm).1).2.2).mono hle
    rw [← hp] at this
    exact this
  · have hG : DifferentiableOn ℂ (fun ζ => u.φ i j (v (ψ (μ ζ))) *
        (detBot (actF γ.val (standardFrame ζ)) * (detBot (v (ψ (μ ζ))))⁻¹) ^ 2) {ζ | IsBottomBlockInvertible (actF γ.val (standardFrame ζ)) ∧ μ ζ ∈ O} := by
      intro ζ ⟨hb, hm⟩
      have hzb := (hψ _ hm).1
      have h1 := (hφv.differentiableAt (isOpen_ball.mem_nhds hzb)).comp ζ (hdz ζ hb hm)
      have h2 : DifferentiableAt ℂ (fun ζ => v (ψ (μ ζ))) ζ :=
        (hv.differentiableAt (isOpen_ball.mem_nhds hzb)).comp ζ (hdz ζ hb hm)
      have h3 := detBot_diff (fun ζ' => actF γ.val (standardFrame ζ')) ζ (actStd_diff γ.val ζ)
      have h4 := detBot_diff (fun ζ' => v (ψ (μ ζ'))) ζ h2
      exact (h1.mul ((h3.mul (h4.inv (detBot_ne (isBottomBlockInvertible_of_neg (hvq _ hzb).1)))).pow 2)).differentiableWithinAt
    exact hG.congr fun ζ ⟨hb, hm⟩ => (key ζ hb hm).2.2.2
  · have hG : DifferentiableOn ℂ (fun ζ => ev W (Y.presheaf.map (homOfLE hle).op t) (q (ψ (μ ζ))))
        {ζ | IsBottomBlockInvertible (actF γ.val (standardFrame ζ)) ∧ μ ζ ∈ O} := by
      intro ζ ⟨hb, hm⟩
      have hzb := (hψ _ hm).1
      exact (((hevq _).differentiableAt (isOpen_ball.mem_nhds hzb)).comp ζ (hdz ζ hb hm)).differentiableWithinAt
    refine hG.congr fun ζ ⟨hb, hm⟩ => ?_
    obtain ⟨hS, -, hp, -⟩ := key ζ hb hm
    have hin := (hvq _ (hψ _ hm).1).2.2
    show ev _ t (ptOf u j (standardFrame ζ) hS) = _
    rw [hp, UnitarySimilitudeShimura.AutomorphicAmpleness.ev_res hle t hin]
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (osgood)
theorem piHol' : PiHol := piHol osgood
end UnitaryCusps
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry Filter Topology NumberField Matrix
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated)
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace SectionsAsForms
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

def stdCoord (Z : InfiniteFrame F) : PlacewiseMatrix F := fun w => (Z w).toRows₁ * ((Z w).toRows₂)⁻¹
def lowBlock (Z : InfiniteFrame F) : PlacewiseMatrix F := fun w => (Z w).toRows₂

theorem neg_std {ζ : PlacewiseMatrix F} (hζ : InDom ζ) : IsNeg (standardFrame ζ) := by
  intro w
  simp only [standardFrame]
  rw [FrameStability.std_form]; exact hζ w

theorem splitFrame {Z : InfiniteFrame F} (hZ : IsNeg Z) : Z = changeFrame₂ (standardFrame (stdCoord Z)) (lowBlock Z) ∧ InDom (stdCoord Z) ∧ placeDetProduct (lowBlock Z) ≠ 0 :=
  ⟨funext fun w => (FrameStability.frame_split (Z w) (hZ w)).1, fun w => (FrameStability.frame_split (Z w) (hZ w)).2,
    Finset.prod_ne_zero_iff.2 fun w _ => FrameStability.neg_low_det (Z w) (hZ w)⟩

theorem differentiableAt_stdCoord {Z₀ : InfiniteFrame F} (hZ : IsNeg Z₀) : DifferentiableAt ℂ stdCoord Z₀ := by
  refine differentiableAt_pi.2 fun w => differentiableAt_pi.2 fun l => differentiableAt_pi.2 fun k => ?_
  exact FrameCoordinateChange.differentiableAt_matrixTauCoord (fun Z : InfiniteFrame F => Z w) Z₀ (fun i j => (FrameCoordinateChange.infiniteFrameEntryCLM w i j).differentiableAt)
    (FrameStability.neg_low_det (Z₀ w) (hZ w)) l k

theorem differentiableAt_detProd_lowBlock (Z₀ : InfiniteFrame F) : DifferentiableAt ℂ (fun Z => placeDetProduct (lowBlock Z)) Z₀ := by
  classical
  have := (HasFDerivAt.finsetProd (u := Finset.univ) (g := fun w (Z : InfiniteFrame F) => (lowBlock Z w).det)
    fun w _ => (FrameCoordinateChange.det_diff (fun Z : InfiniteFrame F => (Z w).toRows₂) Z₀
      (fun i j => (FrameCoordinateChange.infiniteFrameEntryCLM w (Sum.inr i) j).differentiableAt)).hasFDerivAt).differentiableAt
  simp only [placeDetProduct]
  exact this

section U
variable {X Y : SmallScheme₂} [IsQuasiCompactSeparated Y] {f : Y ⟶ Sp ℂ} [SmoothOfRelativeDimension (unitaryDomainDim F) f] {ω : Coc X} {a : Y ⟶ X}
  [IsAffineHom a] (u : Unif F f ω a)

theorem frm_split {m : ℕ} {s : ∀ i, Γ(Y, a ⁻¹ᵁ ω.U i)} (hs : ω.Sec a m s) (j : u.J) {Z : InfiniteFrame F} (hZ : IsNeg Z) :
    formOfSection u m s j Z = formOfSection u m s j (standardFrame (stdCoord Z)) / placeDetProduct (lowBlock Z) ^ (2 * m) := by
  obtain ⟨e, hD, hd⟩ := splitFrame hZ
  have := frm_hom u hs j (standardFrame (stdCoord Z)) (lowBlock Z) (neg_std hD) hd
  rw [← e] at this
  rw [← this, mul_div_cancel_left₀ _ (pow_ne_zero _ hd)]

theorem hol_std (hp : PiHol) {m : ℕ} {s : ∀ i, Γ(Y, a ⁻¹ᵁ ω.U i)} (hs : ω.Sec a m s) (j : u.J) {ζ₀ : PlacewiseMatrix F}
    (hD : InDom ζ₀) : DifferentiableAt ℂ (fun ζ => formOfSection u m s j (standardFrame ζ)) ζ₀ := by
  obtain ⟨i, hc⟩ := ex_chart ω a (u.π j (standardFrame ζ₀))
  obtain ⟨U, hU, h0, hin, hφ, hev⟩ := hp F X Y f ω a u j i ζ₀ hD hc
  have hn := hU.mem_nhds h0
  have h1 : DifferentiableAt ℂ (fun ζ => evZ u j _ (s i) (standardFrame ζ)) ζ₀ := (hev (s i)).differentiableAt hn
  have h2 : DifferentiableAt ℂ (fun ζ => u.φ i j (standardFrame ζ) ^ m) ζ₀ := (hφ.differentiableAt hn).fun_pow m
  have h3 : u.φ i j (standardFrame ζ₀) ^ m ≠ 0 := pow_ne_zero m (u.φ_ne i j _ (neg_std hD) hc)
  refine (h1.fun_mul (h2.fun_inv h3)).congr_of_eventuallyEq ?_
  filter_upwards [hn] with ζ hζ
  rw [val_eq u hs (neg_std (hin ζ hζ).1) (hin ζ hζ).2, div_eq_mul_inv]

theorem frm_hol (hp : PiHol) {m : ℕ} {s : ∀ i, Γ(Y, a ⁻¹ᵁ ω.U i)} (hs : ω.Sec a m s) (j : u.J) :
    DifferentiableOn ℂ (formOfSection u m s j) {Z | IsNeg Z} := by
  intro Z₀ hZ₀
  obtain ⟨_, hD, hd⟩ := splitFrame hZ₀
  have h1 : DifferentiableAt ℂ (fun Z => formOfSection u m s j (standardFrame (stdCoord Z))) Z₀ := (hol_std u hp hs j hD).comp Z₀ (differentiableAt_stdCoord hZ₀)
  have h2 : DifferentiableAt ℂ (fun Z => placeDetProduct (lowBlock Z) ^ (2 * m)) Z₀ := (differentiableAt_detProd_lowBlock Z₀).fun_pow _
  have h3 : placeDetProduct (lowBlock Z₀) ^ (2 * m) ≠ 0 := pow_ne_zero _ hd
  refine (h1.fun_mul (h2.fun_inv h3)).differentiableWithinAt.congr_of_eventuallyEq ?_
    (by rw [frm_split u hs j hZ₀, div_eq_mul_inv])
  filter_upwards [self_mem_nhdsWithin] with Z hZ
  rw [frm_split u hs j hZ, div_eq_mul_inv]

end U
end SectionsAsForms

theorem sectionsAreForms_of_holomorphic (hp : PiHol) : SectionsAreForms := by
  intro F _ _ _ X Y _ f _ ω a _ u m s hs
  exact ⟨SectionsAsForms.formOfSection u m s, fun j => ⟨SectionsAsForms.frm_hol u hp hs j, fun Z h hZ hd => SectionsAsForms.frm_hom u hs j Z h hZ hd,
    fun γ hγ Z hZ => SectionsAsForms.frm_inv u hs j γ hγ Z hZ⟩, SectionsAsForms.repForm u hs⟩

end UnitaryCusps
end
end
