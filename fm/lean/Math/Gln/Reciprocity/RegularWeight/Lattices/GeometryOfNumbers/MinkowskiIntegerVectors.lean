import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Rank
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.Lattices.Minkowski.CovolumeNoShortVectors
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.StabilityTheorem
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.StabiliserUnit
import Gln.Reciprocity.RegularWeight.Lattices.GeometryOfNumbers.ShortVectorsTheorem
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.EisensteinNonvanishing
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.BalancingByUnits
import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.MatrixInequalities
import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.SchwarzPick
section
set_option linter.unusedSectionVars false
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Matrix
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (minkCov realBasis)
namespace MinkowskiGrowthBound
variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

abbrev PlacewiseVector (F : Type) [Field F] [NumberField F] : Type := InfinitePlace F → Fin IwahoriModel.Rank.r → ℂ

def mxE : (Fin IwahoriModel.Rank.r → mixedSpace F) ≃ₗ[ℝ] PlacewiseVector F where
  toFun y w i := (y i).2 ⟨w, IsTotallyComplex.isComplex w⟩
  invFun v i := (fun _ => 0, fun w => v w.1 i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv y := by
    funext i
    refine Prod.ext (funext fun w => ?_) rfl
    exact absurd w.2 (not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _))
  right_inv v := rfl

def integerVectorEmbedding (x : Fin IwahoriModel.Rank.r → 𝓞 F) : PlacewiseVector F := fun w i => w.embedding (x i : F)

theorem mixedEmbedding_eq_integerVectorEmbedding (x : Fin IwahoriModel.Rank.r → 𝓞 F) : mxE (fun i => mixedEmbedding F (x i : F)) = integerVectorEmbedding x := by
  funext w i
  simp [mxE, integerVectorEmbedding, mixedEmbedding_apply_isComplex]

def bV : Module.Basis (Σ _ : Fin IwahoriModel.Rank.r, Module.Free.ChooseBasisIndex ℤ (𝓞 F)) ℝ (PlacewiseVector F) :=
  (Pi.basis fun _ => latticeBasis F).map mxE

theorem of_mem_span_basis_vectors {y : PlacewiseVector F} (hy : y ∈ Submodule.span ℤ (Set.range (bV (F := F)))) :
    ∃ x : Fin IwahoriModel.Rank.r → 𝓞 F, y = integerVectorEmbedding x := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hy
    have h1 : latticeBasis F j ∈ Submodule.span ℤ (Set.range (latticeBasis F)) :=
      Submodule.subset_span ⟨j, rfl⟩
    rw [mem_span_latticeBasis] at h1
    obtain ⟨o, ho⟩ := h1
    refine ⟨Pi.single i o, ?_⟩
    rw [← mixedEmbedding_eq_integerVectorEmbedding]
    simp only [bV, Module.Basis.map_apply, Pi.basis_apply]
    congr 1
    funext a
    by_cases ha : a = i
    · subst ha
      simpa using ho.symm
    · simp [Pi.single_eq_of_ne ha]
  | zero => exact ⟨0, by funext w i; simp [integerVectorEmbedding]⟩
  | add a b _ _ ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨x', rfl⟩ := hb
    exact ⟨x + x', by funext w i; simp [integerVectorEmbedding]⟩
  | smul c a _ ha =>
    obtain ⟨x, rfl⟩ := ha
    exact ⟨c • x, by funext w i; simp [integerVectorEmbedding]⟩

def placewiseMatrixMap (A : InfinitePlace F → Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) : PlacewiseVector F →ₗ[ℂ] PlacewiseVector F :=
  LinearMap.pi fun w => (Matrix.toLin' (A w) : (Fin IwahoriModel.Rank.r → ℂ) →ₗ[ℂ] (Fin IwahoriModel.Rank.r → ℂ)) ∘ₗ LinearMap.proj w

theorem det_placewiseMatrixMap (A : InfinitePlace F → Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) :
    LinearMap.det (placewiseMatrixMap A) = ∏ w, (A w).det := by
  rw [placewiseMatrixMap, LinearMap.det_pi]
  simp only [LinearMap.det_toLin']

def placewiseFlatten {g : ℕ} (ε : Fin g ≃ InfinitePlace F × Fin IwahoriModel.Rank.r) : PlacewiseVector F ≃ₗ[ℝ] (Fin g → ℂ) where
  toFun v r := v (ε r).1 (ε r).2
  invFun u w i := u (ε.symm (w, i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by funext w i; simp
  right_inv u := by funext r; simp

theorem minkowski_exists_bounded_integer_vector : ∃ R : ℝ, 0 < R ∧ ∀ A : InfinitePlace F → Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ, (∀ w, ‖(A w).det‖ = 1) →
    ∃ x : Fin IwahoriModel.Rank.r → 𝓞 F, x ≠ 0 ∧ ∀ w i, ‖(A w *ᵥ integerVectorEmbedding x w) i‖ ≤ R := by
  classical
  obtain ⟨g, hg⟩ : ∃ g, g = Fintype.card (InfinitePlace F × Fin IwahoriModel.Rank.r) := ⟨_, rfl⟩
  have ε : Fin g ≃ InfinitePlace F × Fin IwahoriModel.Rank.r := (Fintype.equivFinOfCardEq hg.symm).symm
  have : Nonempty (Fin IwahoriModel.Rank.r) := ⟨⟨0, IwahoriModel.Rank.pos⟩⟩
  have hg0 : 0 < g := by rw [hg]; exact Fintype.card_pos
  obtain ⟨κ, hκ, hMk⟩ := minkCov g
  let flat := placewiseFlatten (F := F) ε
  let b1 := (bV (F := F)).map flat
  let idx := b1.indexEquiv (realBasis g)
  let bG : Module.Basis (Fin g × Fin 2) ℝ (Fin g → ℂ) := b1.reindex idx
  set c₀ := |(realBasis g).det bG| with hc₀
  have hc₀0 : 0 ≤ c₀ := abs_nonneg _
  set R : ℝ := max 1 (c₀ / κ + 1) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := by linarith
  refine ⟨R, hR0, fun A hA => ?_⟩
  by_contra hno
  push Not at hno
  let T : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) :=
    (flat : PlacewiseVector F →ₗ[ℝ] (Fin g → ℂ)) ∘ₗ ((placewiseMatrixMap A).restrictScalars ℝ) ∘ₗ (flat.symm : (Fin g → ℂ) →ₗ[ℝ] PlacewiseVector F)
  have hT : |LinearMap.det T| = 1 := by
    have e : T = (flat : PlacewiseVector F →ₗ[ℝ] (Fin g → ℂ)) ∘ₗ ((placewiseMatrixMap A).restrictScalars ℝ) ∘ₗ
      (flat.symm : (Fin g → ℂ) →ₗ[ℝ] PlacewiseVector F) := rfl
    rw [e, LinearMap.det_conj, LinearMap.det_restrictScalars, Algebra.norm_complex_apply, det_placewiseMatrixMap,
      Complex.normSq_eq_norm_sq, norm_prod, Finset.prod_eq_one (fun w _ => hA w)]
    simp
  let W : Fin g × Fin 2 → (Fin g → ℂ) := T ∘ bG
  have hdet : |(realBasis g).det W| = c₀ := by
    have := (realBasis g).det_comp T bG
    change |(realBasis g).det (T ∘ bG)| = _
    rw [this, abs_mul, hT, one_mul]
  have hc₀ne : c₀ ≠ 0 := by
    have hu := ((realBasis g).is_basis_iff_det (v := ⇑bG)).1 ⟨bG.linearIndependent, bG.span_eq⟩
    exact (abs_pos.2 hu.ne_zero).ne'
  have hli : LinearIndependent ℝ W := by
    have hu : IsUnit ((realBasis g).det W) := by
      refine isUnit_iff_ne_zero.2 fun h0 => hc₀ne ?_
      rw [← hdet, h0, abs_zero]
    exact (((realBasis g).is_basis_iff_det).2 hu).1
  have hmin : ∀ c : Fin g × Fin 2 → ℤ, c ≠ 0 → R ≤ ‖∑ k, (c k : ℂ) • W k‖ := by
    intro c hc
    set y : Fin g → ℂ := ∑ k, (c k : ℝ) • bG k with hy
    have e1 : ∑ k, (c k : ℂ) • W k = T y := by
      rw [hy, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul]
      funext r
      simp [W]
    have hy0 : y ≠ 0 := by
      intro h0
      obtain ⟨k, hk⟩ := Function.ne_iff.1 hc
      have := Fintype.linearIndependent_iff.1 bG.linearIndependent (fun k => (c k : ℝ)) h0 k
      exact hk (by simpa using this)
    have hy' : flat.symm y ∈ Submodule.span ℤ (Set.range (bV (F := F))) := by
      rw [hy, map_sum]
      refine Submodule.sum_mem _ fun k _ => ?_
      have e2 : flat.symm ((c k : ℝ) • bG k) = c k • bV (idx.symm k) := by
        rw [map_smul, Int.cast_smul_eq_zsmul]
        congr 1
        simp [bG, b1, Module.Basis.reindex_apply, Module.Basis.map_apply]
      rw [e2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    obtain ⟨x, hx⟩ := of_mem_span_basis_vectors hy'
    have hx0 : x ≠ 0 := by
      rintro rfl
      apply hy0
      have : flat.symm y = 0 := by
        rw [hx]; funext w i; simp [integerVectorEmbedding]
      simpa using this
    obtain ⟨w, i, hlt⟩ := hno x hx0
    rw [e1]
    have e3 : T y (ε.symm (w, i)) = (A w *ᵥ integerVectorEmbedding x w) i := by
      have : T y = flat (placewiseMatrixMap A (flat.symm y)) := rfl
      rw [this, hx]
      simp [flat, placewiseFlatten, placewiseMatrixMap]
    calc R ≤ ‖(A w *ᵥ integerVectorEmbedding x w) i‖ := hlt.le
      _ = ‖T y (ε.symm (w, i))‖ := by rw [e3]
      _ ≤ ‖T y‖ := norm_le_pi_norm _ _
  have hK := hMk W R hli hR0 hmin
  rw [hdet] at hK
  have h2 : R ≤ R ^ (2 * g) := le_self_pow₀ hR1 (by omega)
  have h3 : c₀ / κ + 1 ≤ R := le_max_right _ _
  have h4 : c₀ / κ < R ^ (2 * g) := by linarith
  rw [div_lt_iff₀ hκ] at h4
  linarith

end MinkowskiGrowthBound
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MinkowskiGrowthBound
open FrameStability

theorem quad_fact (B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (x : Fin IwahoriModel.Rank.r → ℂ) :
    matrixQuadForm (Bᴴ * B) x = ∑ i, ‖(B *ᵥ x) i‖ ^ 2 := by
  have e : star x ⬝ᵥ ((Bᴴ * B) *ᵥ x) = star (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
    rw [star_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  unfold matrixQuadForm
  rw [e]
  generalize B *ᵥ x = y
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  norm_cast

theorem place_fact (Q : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (hQ : Q.PosDef) :
    ∃ B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ, Q⁻¹ = Bᴴ * B ∧ ‖B.det‖ ^ 2 * Q.det.re = 1 := by
  obtain ⟨B, -, hB⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hQ.inv.isStrictlyPositive
  have hB' : Q⁻¹ = Bᴴ * B := hB
  refine ⟨B, hB', ?_⟩
  have hu : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit
  have h1 : (Q⁻¹).det * Q.det = 1 := by
    rw [← det_mul, Matrix.nonsing_inv_mul _ hu, det_one]
  have h2 : (Q⁻¹).det = ((‖B.det‖ ^ 2 : ℝ) : ℂ) := by
    rw [hB', det_mul, det_conjTranspose, Complex.star_def, Complex.conj_mul']
    push_cast
    rfl
  rw [h2] at h1
  have h3 := congrArg Complex.re h1
  rwa [Complex.re_ofReal_mul, Complex.one_re] at h3

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem majorantNormSq_smul₂ (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (c : ℂ) (x : BlockIndex₅ → ℂ) : majorantNormSq z (c • x) = ‖c‖ ^ 2 * majorantNormSq z x := by
  unfold majorantNormSq
  rw [mulVec_smul, star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, Complex.star_def,
    Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul]

theorem nrm_scale (d : F) (hd : d ≠ 0) : ∃ D : ℝ, 0 < D ∧ ∀ (Z : InfiniteFrame F) (v : BlockIndex₅ → F), nrmF Z (d • v) = D * nrmF Z v := by
  refine ⟨∏ w : InfinitePlace F, ‖w.embedding d‖ ^ 2, Finset.prod_pos fun w _ => ?_, fun Z v => ?_⟩
  · have : w.embedding d ≠ 0 := by simpa using hd
    have := norm_pos_iff.mpr this
    positivity
  · unfold nrmF
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    have : (fun i => w.embedding ((d • v) i)) = w.embedding d • fun i => w.embedding (v i) := by
      funext i; simp
    rw [this, majorantNormSq_smul₂]

theorem peterssonFactor_act_unitary₂ {g : GL BlockIndex₅ F} (hg : IsUni g) (Z : InfiniteFrame F) : petF (actF g.val Z) = petF Z := by
  unfold petF
  refine Finset.prod_congr rfl fun w _ => ?_
  simp only [actF]
  rw [form_act _ (FrameStability.uni_place hg w)]

def upperBlockVector (x : Fin IwahoriModel.Rank.r → 𝓞 F) : BlockIndex₅ → F := Sum.elim (fun i => (x i : F)) 0

theorem majorantNormSq_upperBlockVector {ζ : PlacewiseMatrix F} (hζ : InDom ζ) (x : Fin IwahoriModel.Rank.r → 𝓞 F) (w : InfinitePlace F) :
    majorantNormSq (standardFrame ζ w) (fun i => w.embedding (upperBlockVector x i)) = 2 * matrixQuadForm (-(ζ w + (ζ w)ᴴ))⁻¹ (integerVectorEmbedding x w) := by
  have e : (fun i => w.embedding (upperBlockVector x i)) = Sum.elim (integerVectorEmbedding x w) 0 := by
    funext i
    rcases i with i | i <;> simp [upperBlockVector, integerVectorEmbedding]
  rw [e]
  exact majorantNormSq_elim_zero _ (hζ w) _

def tS (B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) : ℝ := (‖B.det‖ ^ ((IwahoriModel.Rank.r : ℝ)⁻¹))⁻¹

theorem auxQuantity_pos {B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hB : B.det ≠ 0) : 0 < tS B :=
  inv_pos.2 (Real.rpow_pos_of_pos (norm_pos_iff.2 hB) _)

theorem tS_pow_mul_norm_det {B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hB : B.det ≠ 0) :
    tS B ^ IwahoriModel.Rank.r * ‖B.det‖ = 1 := by
  have h : 0 < ‖B.det‖ := norm_pos_iff.2 hB
  have hr : (IwahoriModel.Rank.r : ℝ) ≠ 0 := by exact_mod_cast IwahoriModel.Rank.pos.ne'
  rw [tS, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul h.le, inv_mul_cancel₀ hr, Real.rpow_one,
    inv_mul_cancel₀ h.ne']

theorem scale_det {B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hB : B.det ≠ 0) :
    ‖(((tS B : ℝ) : ℂ) • B).det‖ = 1 := by
  rw [det_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (auxQuantity_pos hB).le]
  simpa using tS_pow_mul_norm_det hB

theorem scale_quad {B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hB : B.det ≠ 0) (a : Fin IwahoriModel.Rank.r → ℂ) {R : ℝ}
    (h : ∀ i, ‖((((tS B : ℝ) : ℂ) • B) *ᵥ a) i‖ ≤ R) :
    matrixQuadForm (Bᴴ * B) a ≤ IwahoriModel.Rank.r * R ^ 2 * (tS B)⁻¹ ^ 2 := by
  have ht := auxQuantity_pos hB
  have key : ∀ i, ‖(B *ᵥ a) i‖ ^ 2 ≤ R ^ 2 * (tS B)⁻¹ ^ 2 := by
    intro i
    have h1 := h i
    rw [smul_mulVec, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le] at h1
    have h2 : (tS B * ‖(B *ᵥ a) i‖) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    calc ‖(B *ᵥ a) i‖ ^ 2 = (tS B * ‖(B *ᵥ a) i‖) ^ 2 * (tS B)⁻¹ ^ 2 := by
          field_simp
      _ ≤ R ^ 2 * (tS B)⁻¹ ^ 2 := by gcongr
  rw [quad_fact]
  refine (Finset.sum_le_sum fun i _ => key i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem top_decomp (x : Fin IwahoriModel.Rank.r → 𝓞 F) :
    upperBlockVector x = ∑ i, (x i : F) • (Pi.single (Sum.inl i) 1 : BlockIndex₅ → F) := by
  funext j
  rcases j with j | j
  · simp [upperBlockVector, Pi.single_apply, Algebra.smul_def]
  · simp [upperBlockVector]

theorem top_ne {x : Fin IwahoriModel.Rank.r → 𝓞 F} (hx : x ≠ 0) : upperBlockVector x ≠ 0 := by
  intro h
  apply hx
  funext i
  have := congrFun h (Sum.inl i)
  simpa [upperBlockVector] using this

theorem mulVec_ne {g : GL BlockIndex₅ F} {y : BlockIndex₅ → F} (hy : y ≠ 0) : g.val *ᵥ y ≠ 0 := by
  intro h
  apply hy
  have e : g⁻¹.val *ᵥ (g.val *ᵥ y) = y := by
    rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel]
    simp
  rw [← e, h, mulVec_zero]

theorem ringOfIntegers_smul_eq_coe_smul (a : 𝓞 F) (y : BlockIndex₅ → F) : a • y = (a : F) • y := by
  funext i
  simp [Algebra.smul_def]

theorem peterssonFactor_le_of_no_short_vector {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} (hs : Submodule.span F (Λ : Set (BlockIndex₅ → F)) = ⊤)
    {g : GL BlockIndex₅ F} (hg : IsUni g) : ∃ C : ℝ, 0 < C ∧ ∀ ζ : PlacewiseMatrix F, InDom ζ → ∀ H : ℝ, 0 ≤ H →
      (∀ v ∈ Λ, v ≠ 0 → 1 ≤ H * nrmF (actF g.val (standardFrame ζ)) v) →
        petF (actF g.val (standardFrame ζ)) ≤ C * H ^ IwahoriModel.Rank.r := by
  classical
  obtain ⟨R, hR, hM⟩ := minkowski_exists_bounded_integer_vector (F := F)
  choose d hd md using fun i : Fin IwahoriModel.Rank.r => lat_mul hs (g.val *ᵥ (Pi.single (Sum.inl i) 1 : BlockIndex₅ → F))
  set δ : 𝓞 F := ∏ i, d i with hδd
  have hδ0 : δ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hd i
  have hδ : (δ : F) ≠ 0 := by simpa using hδ0
  have mδ : ∀ i, δ • (g.val *ᵥ (Pi.single (Sum.inl i) 1 : BlockIndex₅ → F)) ∈ Λ := by
    intro i
    have e : δ = (∏ j ∈ Finset.univ.erase i, d j) * d i :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
    rw [e, mul_smul]
    exact Λ.smul_mem _ (md i)
  obtain ⟨D, hD, hDn⟩ := nrm_scale _ hδ
  have hr0 : (0 : ℝ) < IwahoriModel.Rank.r := by exact_mod_cast IwahoriModel.Rank.pos
  set n := Fintype.card (InfinitePlace F) with hn'
  set c : ℝ := 2 * IwahoriModel.Rank.r * R ^ 2 with hc
  have hc0 : 0 < c := mul_pos (mul_pos two_pos hr0) (pow_pos hR 2)
  set K : ℝ := D * c ^ n with hK
  have hK0 : 0 < K := mul_pos hD (pow_pos hc0 _)
  refine ⟨K ^ IwahoriModel.Rank.r, pow_pos hK0 _, fun ζ hζ H hH hv => ?_⟩
  choose B hB1 hB2 using fun w => place_fact _ (hζ w)
  have hdet : ∀ w, (B w).det ≠ 0 := by
    intro w h0
    have := hB2 w
    rw [h0, norm_zero] at this
    norm_num at this
  obtain ⟨x, hx0, hxb⟩ := hM (fun w => ((tS (B w) : ℝ) : ℂ) • B w) fun w => scale_det (hdet w)
  have hq : ∀ w, matrixQuadForm (-(ζ w + (ζ w)ᴴ))⁻¹ (integerVectorEmbedding x w) ≤ IwahoriModel.Rank.r * R ^ 2 * (tS (B w))⁻¹ ^ 2 := by
    intro w
    rw [hB1]
    exact scale_quad (hdet w) _ (hxb w)
  set u := upperBlockVector x with hu
  set v : BlockIndex₅ → F := g.val *ᵥ ((δ : F) • u) with hvd
  have hvL : v ∈ Λ := by
    have e : v = ∑ i, x i • (δ • (g.val *ᵥ (Pi.single (Sum.inl i) 1 : BlockIndex₅ → F))) := by
      simp only [ringOfIntegers_smul_eq_coe_smul]
      rw [hvd, hu, top_decomp, Finset.smul_sum]
      refine (map_sum g.val.mulVecLin _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [mulVecLin_apply, mulVec_smul, mulVec_smul, smul_comm]
    rw [e]
    exact Λ.sum_mem fun i _ => Λ.smul_mem _ (mδ i)
  have hv0 : v ≠ 0 := mulVec_ne (smul_ne_zero hδ (top_ne hx0))
  have hn : nrmF (actF g.val (standardFrame ζ)) v = D * nrmF (standardFrame ζ) u := by
    rw [hvd, nrm_act hg, hDn]
  set β : ℝ := ∏ w, (tS (B w))⁻¹ with hβ
  have hβ0 : 0 < β := Finset.prod_pos fun w _ => inv_pos.2 (auxQuantity_pos (hdet w))
  have hub : nrmF (standardFrame ζ) u ≤ c ^ n * β ^ 2 := by
    have e : c ^ n * β ^ 2 = ∏ w : InfinitePlace F, (c * (tS (B w))⁻¹ ^ 2) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hβ, Finset.prod_pow]
    rw [e]
    unfold nrmF
    refine Finset.prod_le_prod₀ (fun w _ => ?_) fun w _ => ?_
    · rw [hu, majorantNormSq_upperBlockVector hζ]
      have := quad_nonneg (hζ w).inv (integerVectorEmbedding x w)
      linarith
    · rw [hu, majorantNormSq_upperBlockVector hζ, hc]
      linarith [hq w]
  have hpet : petF (actF g.val (standardFrame ζ)) = ∏ w, (-(ζ w + (ζ w)ᴴ)).det.re := by
    rw [peterssonFactor_act_unitary₂ hg]
    unfold petF
    refine Finset.prod_congr rfl fun w _ => ?_
    simp only [standardFrame]
    rw [std_form]
  have hbr : β ^ IwahoriModel.Rank.r = ∏ w, ‖(B w).det‖ := by
    rw [hβ, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [inv_pow]
    exact inv_eq_of_mul_eq_one_right (tS_pow_mul_norm_det (hdet w))
  have hone : (β ^ IwahoriModel.Rank.r) ^ 2 * petF (actF g.val (standardFrame ζ)) = 1 := by
    rw [hpet, hbr, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun w _ => hB2 w
  have hp0 : 0 ≤ petF (actF g.val (standardFrame ζ)) := by
    have h0 : 0 < (β ^ IwahoriModel.Rank.r) ^ 2 := by positivity
    by_contra hneg
    push Not at hneg
    nlinarith
  have h1 : 1 ≤ H * (K * β ^ 2) := by
    refine (hv v hvL hv0).trans ?_
    rw [hn]
    apply mul_le_mul_of_nonneg_left _ hH
    calc D * nrmF (standardFrame ζ) u ≤ D * (c ^ n * β ^ 2) := by gcongr
      _ = K * β ^ 2 := by rw [hK]; ring
  have h2 : 1 ≤ (H * (K * β ^ 2)) ^ IwahoriModel.Rank.r := one_le_pow₀ h1
  calc petF (actF g.val (standardFrame ζ)) = 1 * petF (actF g.val (standardFrame ζ)) := by rw [one_mul]
    _ ≤ (H * (K * β ^ 2)) ^ IwahoriModel.Rank.r * petF (actF g.val (standardFrame ζ)) := by gcongr
    _ = K ^ IwahoriModel.Rank.r * H ^ IwahoriModel.Rank.r * ((β ^ IwahoriModel.Rank.r) ^ 2 * petF (actF g.val (standardFrame ζ))) := by
        rw [mul_pow, mul_pow, ← pow_mul β 2, ← pow_mul β IwahoriModel.Rank.r, mul_comm 2 IwahoriModel.Rank.r]
        ring
    _ = K ^ IwahoriModel.Rank.r * H ^ IwahoriModel.Rank.r := by rw [hone, mul_one]

end MinkowskiGrowthBound
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MinkowskiGrowthBound
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def seriesAbsSum (Γ : Subgroup (GL BlockIndex₅ F)) (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (k : ℕ) (Z : InfiniteFrame F) : ℝ :=
  ∑' q : Γ ⧸ subspaceStabiliser Γ (spanL L), ‖((planeFramePairing (q.out.1.val * L) Z) ^ k)⁻¹‖

theorem sum_nonneg (Γ : Subgroup (GL BlockIndex₅ F)) (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (k : ℕ) (Z : InfiniteFrame F) :
    0 ≤ seriesAbsSum Γ L k Z := tsum_nonneg fun _ => norm_nonneg _

theorem sum_chg (Γ : Subgroup (GL BlockIndex₅ F)) (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (k : ℕ) (Z : InfiniteFrame F) (h : PlacewiseMatrix F) :
    seriesAbsSum Γ L k (changeFrame₂ Z h) = ‖placeDetProduct h‖⁻¹ ^ k * seriesAbsSum Γ L k Z := by
  unfold seriesAbsSum
  rw [← tsum_mul_left]
  refine tsum_congr fun q => ?_
  rw [StabiliserUnitReal.planeFramePairing_changeFrame, mul_pow, mul_inv, norm_mul, norm_inv, norm_pow, inv_pow]

theorem sum_act {Γ : Subgroup (GL BlockIndex₅ F)} {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} {k : ℕ}
    (hP : ∀ γ ∈ Γ, ∀ (M : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) Z, planeFramePairing (γ.val * M) (actF γ.val Z) = planeFramePairing M Z)
    (hT : ∀ γ : Γ, ∀ s ∈ subspaceStabiliser Γ (spanL L), ∀ Z, planeFramePairing ((γ * s).1.val * L) Z ^ k = planeFramePairing (γ.1.val * L) Z ^ k)
    (g : Γ) (Z : InfiniteFrame F) : seriesAbsSum Γ L k (actF g.1.val Z) = seriesAbsSum Γ L k Z := by
  have h1 : ∀ q : Γ ⧸ subspaceStabiliser Γ (spanL L),
      planeFramePairing (q.out.1.val * L) (actF g.1.val Z) ^ k =
        planeFramePairing ((Quotient.out (g⁻¹ • q : Γ ⧸ subspaceStabiliser Γ (spanL L))).1.val * L) Z ^ k := by
    intro q
    obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (subspaceStabiliser Γ (spanL L)) (g⁻¹ * q.out)
    have e1 : g⁻¹ • q = (QuotientGroup.mk (g⁻¹ * q.out) : Γ ⧸ subspaceStabiliser Γ (spanL L)) := by
      rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq']
    rw [e1, hs, hT _ _ s.2]
    have e2 : g.1.val * ((g⁻¹ * q.out).1.val * L) = q.out.1.val * L := by
      rw [← Matrix.mul_assoc, ← Units.val_mul, Subgroup.coe_mul, Subgroup.coe_inv, ← mul_assoc,
        mul_inv_cancel, one_mul]
    rw [← e2, hP g.1 g.2]
  have key := Equiv.tsum_eq (MulAction.toPerm (α := Γ) (β := Γ ⧸ subspaceStabiliser Γ (spanL L)) g⁻¹)
    (fun q => ‖((planeFramePairing ((Quotient.out q).1.val * L) Z) ^ k)⁻¹‖)
  simp only [MulAction.toPerm_apply] at key
  unfold seriesAbsSum
  rw [← key]
  exact tsum_congr fun q => by rw [h1 q]

theorem size_chg (Γ : Subgroup (GL BlockIndex₅ F)) (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (k : ℕ) (Z : InfiniteFrame F) {h : PlacewiseMatrix F}
    (hh : placeDetProduct h ≠ 0) : seriesAbsSum Γ L k (changeFrame₂ Z h) ^ 2 * petF (changeFrame₂ Z h) ^ k = seriesAbsSum Γ L k Z ^ 2 * petF Z ^ k := by
  rw [sum_chg, SeriesFamilyConstruction.peterssonFactor_changeFrame]
  have hx : ‖placeDetProduct h‖ ≠ 0 := norm_ne_zero_iff.2 hh
  generalize ‖placeDetProduct h‖ = x at hx
  generalize seriesAbsSum Γ L k Z = S
  generalize petF Z = P
  have e : (x⁻¹ ^ k * S) ^ 2 * (P * x ^ 2) ^ k = (x⁻¹ ^ k * x ^ k) ^ 2 * (S ^ 2 * P ^ k) := by
    rw [mul_pow P, ← pow_mul x 2 k, mul_comm 2 k, pow_mul x k 2]
    ring
  rw [e, ← mul_pow, inv_mul_cancel₀ hx, one_pow, one_pow, one_mul]

theorem cond_tr {Γ : Subgroup (GL BlockIndex₅ F)} {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} {n : ℕ} (hA : Arith Γ Λ n)
    {γ g : GL BlockIndex₅ F} (hγ : γ ∈ Γ) (hg : IsUni g) {Z : InfiniteFrame F} {ζ : PlacewiseMatrix F} {h : PlacewiseMatrix F} (hh : placeDetProduct h ≠ 0)
    (e : actF γ.val Z = changeFrame₂ (actF g.val (standardFrame ζ)) h) {H : ℝ}
    (hv : ∀ v ∈ Λ, v ≠ 0 → 1 ≤ H * nrmF Z v) :
    ∀ v ∈ Λ, v ≠ 0 → 1 ≤ H * nrmF (actF g.val (standardFrame ζ)) v := by
  intro v hvL hv0
  have hgi : ∀ (a : GL BlockIndex₅ F) (y : BlockIndex₅ → F), a.val *ᵥ (a⁻¹.val *ᵥ y) = y := by
    intro a y
    rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel]
    simp
  have e1 : nrmF (actF g.val (standardFrame ζ)) v = nrmF (changeFrame₂ (actF g.val (standardFrame ζ)) h) v := by
    have a1 := MajorantFreeAction.nrm_inv hg (standardFrame ζ) hh (g⁻¹.val *ᵥ v)
    have a2 := FrameStability.nrm_act hg (standardFrame ζ) (g⁻¹.val *ᵥ v)
    rw [hgi] at a1 a2
    rw [a1, a2]
  have e2 : nrmF (actF γ.val Z) v = nrmF Z (γ⁻¹.val *ᵥ v) := by
    have a2 := FrameStability.nrm_act (hA.uni γ hγ) Z (γ⁻¹.val *ᵥ v)
    rwa [hgi] at a2
  rw [e1, ← e, e2]
  refine hv _ ?_ (mulVec_ne hv0)
  obtain ⟨v', hv', hd⟩ := hA.lev γ⁻¹ (Γ.inv_mem hγ) v hvL
  have : γ⁻¹.val *ᵥ v = v + n • v' := by rw [← hd]; abel
  rw [this]
  exact Λ.add_mem hvL (nsmul_mem hv' n)

theorem act_std_cont (g : GL BlockIndex₅ F) : Continuous fun ζ : PlacewiseMatrix F => actF g.val (standardFrame ζ) := by
  refine continuous_pi fun w => ?_
  simp only [actF, standardFrame]
  refine Continuous.matrix_mul continuous_const ?_
  refine continuous_matrix fun i j => ?_
  rcases i with i | i
  · simp only [fromRows_apply_inl]
    exact (continuous_apply w).matrix_elem i j
  · simp only [fromRows_apply_inr]
    exact continuous_const

theorem sum_bd (h2 : EpsteinOrbitSummability F) {Γ : Subgroup (GL BlockIndex₅ F)} {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} {n : ℕ}
    (hA : Arith Γ Λ n) {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} (hL : IsSemi L) {k : ℕ} (hk : IsWt k)
    {G₀ : Finset (GL BlockIndex₅ F)} {𝔖 : Set (PlacewiseMatrix F)} (hS : IsSieg Γ G₀ 𝔖) {g : GL BlockIndex₅ F} (hg : IsUni g) :
    ∃ B : ℝ, ∀ ζ ∈ 𝔖, seriesAbsSum Γ L k (actF g.val (standardFrame ζ)) ≤ B := by
  by_contra hno
  push Not at hno
  choose ζ hζ hlt using fun m : ℕ => hno (m : ℝ)
  obtain ⟨φ, hφ, hc⟩ := hS.sub ζ hζ
  have key : ∃ B : ℝ, ∀ᶠ m in atTop, seriesAbsSum Γ L k (actF g.val (standardFrame (ζ (φ m)))) ≤ B := by
    rcases hc with ⟨ζ₀, hζ₀, ht⟩ | ⟨δ, hδ⟩
    · have hZ₀ : IsNeg (actF g.val (standardFrame ζ₀)) := FrameStability.act_neg hg (FrameStability.std_neg hζ₀)
      obtain ⟨U, hU, u, hu, hb⟩ := seriesLocalSummableBound_of_epstein h2 Γ Λ n hA L hL k hk _ hZ₀
      have tend := ((act_std_cont g).tendsto ζ₀).comp ht
      refine ⟨∑' q, u q, (tend.eventually hU).mono fun m hm => ?_⟩
      exact Summable.tsum_le_tsum (fun q => (hb q _ hm).2)
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => (hb q _ hm).2) hu) hu
    · obtain ⟨Bf, hBf, hev⟩ := SeriesNonvanishing.dom_b termGramDeterminantBound_holds h2 term_domination SeriesNonvanishing.regB hA hL hg hδ hk
      refine ⟨∑' q, Bf q, hev.mono fun m hm => ?_⟩
      exact Summable.tsum_le_tsum (fun q => hm q)
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => hm q) hBf) hBf
  obtain ⟨B, hB⟩ := key
  obtain ⟨m, hm1, hm2⟩ := (hB.and (eventually_ge_atTop ⌈B⌉₊)).exists
  have h3 := hlt (φ m)
  have h4 : (m : ℝ) ≤ φ m := by exact_mod_cast hφ.id_le m
  have h5 : B ≤ m := (Nat.le_ceil B).trans (by exact_mod_cast hm2)
  linarith

theorem growth_of_epstein_summable (h2 : EpsteinOrbitSummability F) : StabiliserUnitReal.PGrowth F := by
  intro hSg Γ Λ n hA L hL k hk
  obtain ⟨G₀, 𝔖, hS⟩ := hSg Γ Λ n hA
  obtain ⟨hT, hP⟩ := seriesTermInvariance_holds Γ Λ n hA L hL k hk
  choose! B hB using fun g (hg : g ∈ G₀) => sum_bd h2 hA hL hk hS (hS.uni g hg)
  choose! C hC0 hC using fun g (hg : g ∈ G₀) => peterssonFactor_le_of_no_short_vector hA.span (hS.uni g hg)
  refine ⟨∑ g ∈ G₀, B g ^ 2 * C g ^ k, ((IwahoriModel.Rank.r * k : ℕ) : ℝ), fun Z hZ H hH hv => ?_⟩
  obtain ⟨γ, hγ, g, hg, ζ, hζ, h, hh, e⟩ := hS.cov Z hZ
  have hdom := hS.dom ζ hζ
  have hneg : IsNeg (actF g.val (standardFrame ζ)) := FrameStability.act_neg (hS.uni g hg) (FrameStability.std_neg hdom)
  have hs1 : seriesAbsSum Γ L k Z ^ 2 * petF Z ^ k =
      seriesAbsSum Γ L k (actF g.val (standardFrame ζ)) ^ 2 * petF (actF g.val (standardFrame ζ)) ^ k := by
    rw [← size_chg Γ L k (actF g.val (standardFrame ζ)) hh, ← e, peterssonFactor_act_unitary₂ (hA.uni γ hγ)]
    rw [sum_act hP hT ⟨γ, hγ⟩ Z]
  have hc := cond_tr hA hγ (hS.uni g hg) hh e hv
  have hH0 : 0 ≤ H := by linarith
  have hp := hC g hg ζ hdom H hH0 hc
  have hp0 := (SeriesBoundaryLimits.peterssonFactor_pos_of_isNeg hneg).le
  have hS0 := sum_nonneg Γ L k (actF g.val (standardFrame ζ))
  have hb := hB g hg ζ hζ
  have hC' := hC0 g hg
  change seriesAbsSum Γ L k Z ^ 2 * petF Z ^ k ≤ _
  rw [hs1, Real.rpow_natCast]
  have hsum : B g ^ 2 * C g ^ k ≤ ∑ g ∈ G₀, B g ^ 2 * C g ^ k :=
    Finset.single_le_sum (f := fun g => B g ^ 2 * C g ^ k)
      (fun g' hg' => mul_nonneg (sq_nonneg _) (pow_nonneg (hC0 g' hg').le _)) hg
  calc seriesAbsSum Γ L k (actF g.val (standardFrame ζ)) ^ 2 * petF (actF g.val (standardFrame ζ)) ^ k
      ≤ B g ^ 2 * (C g * H ^ IwahoriModel.Rank.r) ^ k := by gcongr
    _ = B g ^ 2 * C g ^ k * H ^ (IwahoriModel.Rank.r * k) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ (∑ g ∈ G₀, B g ^ 2 * C g ^ k) * H ^ (IwahoriModel.Rank.r * k) := by gcongr

end MinkowskiGrowthBound

theorem stabiliserUnit_growth {F : Type} [Field F] [NumberField F] [IsCMField F] : StabiliserUnitReal.PGrowth F :=
  MinkowskiGrowthBound.growth_of_epstein_summable (GramDeterminantEstimate.epsteinOrbitSummability_of_epstein_bound epsA)

end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps.InteriorPlaneRigidity
variable [IwahoriModel.Rank]

def nuW (l z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) : ℝ :=
  ‖(fromCols l z).det‖ ^ 2 / ((lᴴ * Sfm ℂ * l).det.re * (-(zᴴ * Sfm ℂ * z)).det.re)

theorem IsOrthonormalSplitting.zp {p z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ} (h : IsOrthonormalSplitting p z) : zᴴ * Sfm ℂ * p = 0 := by
  have := congrArg conjTranspose h.pz
  simpa [conjTranspose_mul, hermitian_splitForm_conjTranspose₂, Matrix.mul_assoc] using this

theorem IsOrthonormalSplitting.res {p z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ} (h : IsOrthonormalSplitting p z) (l : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) :
    l = p * (pᴴ * Sfm ℂ * l) + z * (-(zᴴ * Sfm ℂ * l)) := by
  have e1 : fromRows (pᴴ * Sfm ℂ) (zᴴ * Sfm ℂ) * fromCols p (-z) = 1 := by
    rw [fromRows_mul_fromCols, Matrix.mul_neg, Matrix.mul_neg, h.pp, h.pz, h.zp, h.normEqNegOne]
    simp
  have e2 := mul_eq_one_comm.mp e1
  rw [fromCols_mul_fromRows] at e2
  have e3 : (p * (pᴴ * Sfm ℂ) + -z * (zᴴ * Sfm ℂ)) * l = l := by rw [e2, Matrix.one_mul]
  rw [Matrix.add_mul] at e3
  simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg] at e3 ⊢
  exact e3.symm

theorem norm_det_splitForm : ‖(Sfm ℂ).det‖ = 1 := by
  have e : Sfm ℂ * Sfm ℂ = 1 := by
    ext (i | i) (j | j) <;> simp [Sfm, mul_apply, Fintype.sum_sum_type, one_apply]
  have h := congrArg det e
  rw [det_mul, det_one] at h
  have h2 : ‖(Sfm ℂ).det‖ * ‖(Sfm ℂ).det‖ = 1 := by rw [← norm_mul, h, norm_one]
  nlinarith [norm_nonneg (Sfm ℂ).det, sq_nonneg (‖(Sfm ℂ).det‖ - 1)]

theorem IsOrthonormalSplitting.det_norm {p z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ} (h : IsOrthonormalSplitting p z) : ‖(fromCols p z).det‖ = 1 := by
  have e : (fromCols p z)ᴴ * Sfm ℂ * fromCols p z = fromBlocks 1 0 0 (-1) := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul_fromCols,
      h.pp, h.pz, h.zp, h.normEqNegOne]
  have h1 := congrArg det e
  rw [det_mul, det_mul, det_conjTranspose, det_fromBlocks_zero₂₁, det_one, det_neg, det_one] at h1
  have h2 := congrArg norm h1
  simp only [norm_mul, norm_star, norm_det_splitForm] at h2
  simp at h2
  nlinarith [norm_nonneg (fromCols p z).det, sq_nonneg (‖(fromCols p z).det‖ - 1)]

theorem cols_block (p z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (a d : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) :
    fromCols (p * a + z * d) z = fromCols p z * fromBlocks a 0 d 1 := by
  ext i (j | j) <;> simp [mul_apply, fromCols, fromBlocks, Fintype.sum_sum_type, one_apply]

theorem IsOrthonormalSplitting.form {p z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ} (h : IsOrthonormalSplitting p z) (a d : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) :
    (p * a + z * d)ᴴ * Sfm ℂ * (p * a + z * d) = aᴴ * a - dᴴ * d := by
  have e : (p * a + z * d)ᴴ * Sfm ℂ * (p * a + z * d) =
      (p * a)ᴴ * Sfm ℂ * (p * a) + (p * a)ᴴ * Sfm ℂ * (z * d) + (z * d)ᴴ * Sfm ℂ * (p * a) +
        (z * d)ᴴ * Sfm ℂ * (z * d) := by
    rw [conjTranspose_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    abel
  rw [e, form_mul, form_mul, form_mul, form_mul, h.pp, h.pz, h.zp, h.normEqNegOne]
  simp [sub_eq_add_neg]

theorem form_det_re (m a : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) :
    (aᴴ * m * a).det.re = ‖a.det‖ ^ 2 * m.det.re := by
  rw [det_mul, det_mul, det_conjTranspose]
  have e2 : star a.det * m.det * a.det = m.det * (a.det * (starRingEnd ℂ) a.det) := by
    rw [show star a.det = (starRingEnd ℂ) a.det from rfl]; ring
  rw [e2, Complex.mul_conj, Complex.mul_re, Complex.sq_norm]
  simp [mul_comm]

theorem inj_of_det {a : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (h : a.det ≠ 0) : Function.Injective a.mulVec :=
  Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det a).mpr (isUnit_iff_ne_zero.mpr h))

theorem place_main {p z l : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ} (h : IsOrthonormalSplitting p z) (hl : (lᴴ * Sfm ℂ * l).PosDef) :
    ∃ a c : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ, a.det ≠ 0 ∧ l = (p + z * c) * a ∧ (1 - cᴴ * c).PosDef ∧
      nuW l z = ((1 - cᴴ * c).det.re)⁻¹ := by
  obtain ⟨a, d, hres⟩ : ∃ a d, l = p * a + z * d := ⟨_, _, h.res l⟩
  have hH : lᴴ * Sfm ℂ * l = aᴴ * a - dᴴ * d := by
    conv_lhs => rw [hres]
    exact h.form a d
  have had : a.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hav⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 := hl.dotProduct_mulVec_pos hv
    rw [hH, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hav, mulVec_zero, zero_sub,
      dotProduct_neg, Matrix.dotProduct_mulVec, ← star_mulVec] at h1
    have h2 := dotProduct_star_self_nonneg (d *ᵥ v)
    have h3 := add_pos_of_pos_of_nonneg h1 h2
    rw [neg_add_cancel] at h3
    exact lt_irrefl _ h3
  have hau : IsUnit a.det := isUnit_iff_ne_zero.mpr had
  have e1 : a⁻¹ * a = 1 := Matrix.nonsing_inv_mul _ hau
  have e2 : a * a⁻¹ = 1 := Matrix.mul_nonsing_inv _ hau
  have e3 : (a⁻¹)ᴴ * aᴴ = 1 := by rw [← conjTranspose_mul, e2, conjTranspose_one]
  have hinj : Function.Injective (a⁻¹).mulVec :=
    inj_of_det (by simpa [Matrix.det_nonsing_inv] using had)
  set c := d * a⁻¹ with hc
  have e4 : (a⁻¹)ᴴ * (lᴴ * Sfm ℂ * l) * a⁻¹ = 1 - cᴴ * c := by
    rw [hH, Matrix.mul_sub, Matrix.sub_mul, hc, conjTranspose_mul]
    congr 1
    · rw [← Matrix.mul_assoc, e3, Matrix.one_mul, e2]
    · simp only [Matrix.mul_assoc]
  have hX : (1 - cᴴ * c).PosDef := by
    rw [← e4]; exact hl.conjTranspose_mul_mul_same hinj
  have e5 : lᴴ * Sfm ℂ * l = aᴴ * (1 - cᴴ * c) * a := by
    rw [← e4]
    simp only [← Matrix.mul_assoc]
    rw [show aᴴ * (a⁻¹)ᴴ = 1 by rw [← conjTranspose_mul, e1, conjTranspose_one], Matrix.one_mul]
    rw [Matrix.mul_assoc _ a⁻¹ a, e1, Matrix.mul_one]
  refine ⟨a, c, had, ?_, hX, ?_⟩
  · rw [Matrix.add_mul, Matrix.mul_assoc z c a, hc, Matrix.mul_assoc, e1, Matrix.mul_one]
    exact hres
  have e6 : (fromCols l z).det = (fromCols p z).det * a.det := by
    conv_lhs => rw [hres]
    rw [cols_block, det_mul, det_fromBlocks_zero₁₂, det_one, mul_one]
  have e7 : (-(zᴴ * Sfm ℂ * z)).det.re = 1 := by rw [h.normEqNegOne]; simp
  have hD : 0 < (1 - cᴴ * c).det.re := by
    have := hX.det_pos
    exact (Complex.lt_def.1 this).1
  unfold nuW
  rw [e6, norm_mul, h.det_norm, e5, form_det_re, e7, one_mul, mul_one]
  have : ‖a.det‖ ≠ 0 := norm_ne_zero_iff.mpr had
  field_simp

end UnitaryCusps.InteriorPlaneRigidity
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps.InteriorPlaneRigidity
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def sqSum (c : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) : ℝ := ∑ i, ∑ j, ‖c i j‖ ^ 2

theorem sqSum_nonneg (c : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) : 0 ≤ sqSum c :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

theorem entry_le_sqSum (c : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (i j : Fin IwahoriModel.Rank.r) :
    ‖c i j‖ ^ 2 ≤ sqSum c :=
  (Finset.single_le_sum (f := fun j => ‖c i j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ‖c i j‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i))

theorem trace_gram (c : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) : (c * cᴴ).trace.re = sqSum c := by
  simp only [Matrix.trace, diag_apply, mul_apply, conjTranspose_apply, sqSum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show star (c i j) = (starRingEnd ℂ) (c i j) from rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp [-Complex.ofReal_pow]

theorem inv_form {c : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hX : (1 - cᴴ * c).PosDef) :
    ∃ P : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ, P.PosSemidef ∧ (1 + P) * (1 - c * cᴴ) = 1 := by
  set W := (1 - cᴴ * c)⁻¹ with hW
  have hu : IsUnit (1 - cᴴ * c).det := isUnit_iff_ne_zero.mpr (fun h0 => by
    have := hX.det_pos
    rw [h0] at this
    exact lt_irrefl _ this)
  have e1 : W * (1 - cᴴ * c) = 1 := Matrix.nonsing_inv_mul _ hu
  refine ⟨c * W * cᴴ, hX.inv.posSemidef.mul_mul_conjTranspose_same c, ?_⟩
  have : (1 + c * W * cᴴ) * (1 - c * cᴴ) = 1 - c * cᴴ + c * (W * (1 - cᴴ * c)) * cᴴ := by
    noncomm_ring
  rw [this, e1]; simp

theorem tr_bound {c : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hX : (1 - cᴴ * c).PosDef) :
    0 < (1 - cᴴ * c).det.re ∧ 1 + sqSum c ≤ ((1 - cᴴ * c).det.re)⁻¹ := by
  have hpos := Complex.lt_def.1 hX.det_pos
  have hD : 0 < (1 - cᴴ * c).det.re := hpos.1
  refine ⟨hD, ?_⟩
  obtain ⟨P, hP, e⟩ := inv_form hX
  have hdet : (1 + P).det * (1 - cᴴ * c).det = 1 := by
    have e1 := congrArg det e
    rw [det_mul, det_one, show (1 - c * cᴴ).det = (1 - cᴴ * c).det from
      Matrix.det_one_sub_mul_comm c cᴴ] at e1
    exact e1
  have hreal : (1 - cᴴ * c).det = (((1 - cᴴ * c).det.re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using hpos.2.symm
  have hP1 : (1 + P).det.re = ((1 - cᴴ * c).det.re)⁻¹ := by
    have e2 : (1 + P).det = ((((1 - cᴴ * c).det.re)⁻¹ : ℝ) : ℂ) := by
      rw [hreal] at hdet
      rw [Complex.ofReal_inv]
      exact eq_inv_of_mul_eq_one_left hdet
    rw [e2, Complex.ofReal_re]
  have e3 : P = c * cᴴ + P * (c * cᴴ) := by
    have : (1 + P) * (1 - c * cᴴ) = 1 + (P - c * cᴴ - P * (c * cᴴ)) := by noncomm_ring
    rw [this] at e
    have h0 : P - c * cᴴ - P * (c * cᴴ) = 0 := by simpa using e
    rw [sub_sub, sub_eq_zero] at h0
    exact h0
  have e4 : P.trace.re = sqSum c + (cᴴ * P * c).trace.re := by
    conv_lhs => rw [e3]
    rw [Matrix.trace_add, Complex.add_re, trace_gram, Matrix.mul_assoc, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm c]
  have h5 : 0 ≤ (cᴴ * P * c).trace.re := ComplexMatrixInequalities.trace_re_nonneg (hP.conjTranspose_mul_mul_same c)
  have h6 := ComplexMatrixInequalities.one_add_trace hP
  rw [hP1] at h6
  linarith

theorem nu_one {c : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hX : (1 - cᴴ * c).PosDef) :
    1 ≤ ((1 - cᴴ * c).det.re)⁻¹ := by
  have := (tr_bound hX).2
  linarith [sqSum_nonneg c]

theorem c_small {c : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hX : (1 - cᴴ * c).PosDef) :
    sqSum c ≤ 2 * (((1 - cᴴ * c).det.re)⁻¹ - 1) := by
  have := (tr_bound hX).2
  linarith [sqSum_nonneg c]

theorem form_add (x₁ x₂ y₁ y₂ : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) :
    (x₁ + x₂)ᴴ * Sfm ℂ * (y₁ + y₂) =
      x₁ᴴ * Sfm ℂ * y₁ + x₁ᴴ * Sfm ℂ * y₂ + x₂ᴴ * Sfm ℂ * y₁ + x₂ᴴ * Sfm ℂ * y₂ := by
  rw [conjTranspose_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  abel

theorem perp_orth {p z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ} (h : IsOrthonormalSplitting p z) (c a : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) :
    ((p + z * c) * a)ᴴ * Sfm ℂ * (z + p * cᴴ) = 0 := by
  have a1 : pᴴ * Sfm ℂ * (p * cᴴ) = cᴴ := by rw [← Matrix.mul_assoc, h.pp, Matrix.one_mul]
  have a2 : (z * c)ᴴ * Sfm ℂ * z = -cᴴ := by
    rw [conjTranspose_mul, Matrix.mul_assoc cᴴ, Matrix.mul_assoc cᴴ, h.normEqNegOne]
    simp
  have a3 : (z * c)ᴴ * Sfm ℂ * (p * cᴴ) = 0 := by rw [form_mul, h.zp]; simp
  have e : (p + z * c)ᴴ * Sfm ℂ * (z + p * cᴴ) = 0 := by
    rw [form_add, h.pz, a1, a2, a3]; simp
  rw [conjTranspose_mul, Matrix.mul_assoc aᴴ, Matrix.mul_assoc aᴴ, e]
  simp [-Complex.ofReal_pow]

theorem perp_neg {p z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ} (h : IsOrthonormalSplitting p z) {c : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ}
    (hX : (1 - cᴴ * c).PosDef) : (-((z + p * cᴴ)ᴴ * Sfm ℂ * (z + p * cᴴ))).PosDef := by
  have a1 : zᴴ * Sfm ℂ * (p * cᴴ) = 0 := by rw [← Matrix.mul_assoc, h.zp]; simp
  have a2 : (p * cᴴ)ᴴ * Sfm ℂ * z = 0 := by
    rw [conjTranspose_mul, Matrix.mul_assoc cᴴᴴ, Matrix.mul_assoc cᴴᴴ, h.pz]
    simp
  have a3 : (p * cᴴ)ᴴ * Sfm ℂ * (p * cᴴ) = c * cᴴ := by rw [form_mul, h.pp]; simp
  have e : -((z + p * cᴴ)ᴴ * Sfm ℂ * (z + p * cᴴ)) = 1 - c * cᴴ := by
    rw [form_add, h.normEqNegOne, a1, a2, a3]; simp [sub_eq_add_neg, add_comm]
  rw [e]
  set W := (1 - cᴴ * c)⁻¹ with hW
  have hu : IsUnit (1 - cᴴ * c).det := isUnit_iff_ne_zero.mpr (fun h0 => by
    have := hX.det_pos
    rw [h0] at this
    exact lt_irrefl _ this)
  have e1 : W * (1 - cᴴ * c) = 1 := Matrix.nonsing_inv_mul _ hu
  have hP : (1 + c * W * cᴴ).PosDef :=
    Matrix.PosDef.one.add_posSemidef (hX.inv.posSemidef.mul_mul_conjTranspose_same c)
  have e2 : (1 + c * W * cᴴ) * (1 - c * cᴴ) = 1 := by
    have : (1 + c * W * cᴴ) * (1 - c * cᴴ) = 1 - c * cᴴ + c * (W * (1 - cᴴ * c)) * cᴴ := by
      noncomm_ring
    rw [this, e1]; simp
  rw [← Matrix.inv_eq_right_inv e2]
  exact hP.inv

theorem cols_rmul' (l z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (k : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) :
    fromCols l (z * k) = fromCols l z * fromBlocks 1 0 0 k := by
  ext i (j | j) <;> simp [mul_apply, fromCols, fromBlocks, Fintype.sum_sum_type, one_apply]

theorem nu_chg (l z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) {k : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hk : k.det ≠ 0) :
    nuW l (z * k) = nuW l z := by
  unfold nuW
  have e1 : -((z * k)ᴴ * Sfm ℂ * (z * k)) = kᴴ * (-(zᴴ * Sfm ℂ * z)) * k := by
    rw [show z * k = z * k from rfl]
    simp only [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
  rw [cols_rmul', det_mul, det_fromBlocks_zero₂₁, det_one, one_mul, e1, form_det_re, norm_mul, mul_pow]
  have : ‖k.det‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  by_cases h0 : (lᴴ * Sfm ℂ * l).det.re * (-(zᴴ * Sfm ℂ * z)).det.re = 0
  · have : (lᴴ * Sfm ℂ * l).det.re * (‖k.det‖ ^ 2 * (-(zᴴ * Sfm ℂ * z)).det.re) = 0 := by
      rw [mul_left_comm, h0, mul_zero]
    rw [this, h0]; simp
  · have h1 : (lᴴ * Sfm ℂ * l).det.re ≠ 0 := left_ne_zero_of_mul h0
    have h2 : (-(zᴴ * Sfm ℂ * z)).det.re ≠ 0 := right_ne_zero_of_mul h0
    field_simp

theorem nu_prod (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (Z : InfiniteFrame F) :
    nuL L Z = ∏ w : InfinitePlace F, nuW (L.map w.embedding) (Z w) := by
  unfold nuL nuW dhL petF planeFramePairing
  rw [norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]

theorem place_pos {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} (hL : IsSemi L) (hd : 0 < dhL L) (w : InfinitePlace F) :
    ((L.map w.embedding)ᴴ * Sfm ℂ * L.map w.embedding).PosDef := by
  have h1 : dhL L ≠ 0 := hd.ne'
  unfold dhL at h1
  have h2 := Finset.prod_ne_zero_iff.mp h1 w (Finset.mem_univ w)
  refine (hL.2 w).posDef_iff_det_ne_zero.mpr fun h0 => h2 ?_
  rw [h0]; simp

theorem one_le_nuW {l z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ} (hz : (-(zᴴ * Sfm ℂ * z)).PosDef)
    (hl : (lᴴ * Sfm ℂ * l).PosDef) : 1 ≤ nuW l z := by
  obtain ⟨p, k, hk, hA⟩ := adapt hz
  obtain ⟨a, c, -, -, hX, e⟩ := place_main hA hl
  rw [← nu_chg l z hk, e]
  exact nu_one hX

theorem nuGe : NuGe F := by
  intro L Z hL hd hZ
  rw [nu_prod]
  have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : InfinitePlace F => (1 : ℝ))
    (g := fun w => nuW (L.map w.embedding) (Z w)) (fun _ _ => zero_le_one)
    (fun w _ => one_le_nuW (hZ w) (place_pos hL hd w))
  simpa using this

theorem nuW_le_nuL {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} (hL : IsSemi L) (hd : 0 < dhL L) {Z : InfiniteFrame F} (hZ : IsNeg Z)
    (w : InfinitePlace F) : nuW (L.map w.embedding) (Z w) ≤ nuL L Z := by
  classical
  rw [nu_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
  have h1 := one_le_nuW (hZ w) (place_pos hL hd w)
  have h2 : (1 : ℝ) ≤ ∏ v ∈ Finset.univ.erase w, nuW (L.map v.embedding) (Z v) := by
    have := Finset.prod_le_prod₀ (s := Finset.univ.erase w) (f := fun _ : InfinitePlace F => (1 : ℝ))
      (g := fun v => nuW (L.map v.embedding) (Z v)) (fun _ _ => zero_le_one)
      (fun v _ => one_le_nuW (hZ v) (place_pos hL hd v))
    simpa using this
  nlinarith

end UnitaryCusps.InteriorPlaneRigidity
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps.InteriorPlaneRigidity
variable [IwahoriModel.Rank]
open UnitaryCusps.SeriesNonvanishing
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem IsOrthonormalSplitting.neg {p z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ} (h : IsOrthonormalSplitting p z) : (-(zᴴ * Sfm ℂ * z)).PosDef := by
  rw [h.normEqNegOne, neg_neg]; exact Matrix.PosDef.one

theorem norm_frame {Z : InfiniteFrame F} (hZ : IsNeg Z) :
    ∃ (P : InfiniteFrame F) (k : PlacewiseMatrix F), placeDetProduct k ≠ 0 ∧ ∀ w, IsOrthonormalSplitting (P w) (changeFrame₂ Z k w) := by
  choose p k hk hA using fun w => adapt (hZ w)
  exact ⟨p, k, Finset.prod_ne_zero_iff.mpr fun w _ => hk w, hA⟩

theorem nu_frame (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (Z : InfiniteFrame F) {k : PlacewiseMatrix F} (hk : placeDetProduct k ≠ 0) :
    nuL L (changeFrame₂ Z k) = nuL L Z := by
  rw [nu_prod, nu_prod]
  exact Finset.prod_congr rfl fun w _ =>
    nu_chg _ _ (Finset.prod_ne_zero_iff.mp hk w (Finset.mem_univ w))

theorem perp_frame {P Z : InfiniteFrame F} (hA : ∀ w, IsOrthonormalSplitting (P w) (Z w)) {M : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F}
    (hM : IsSemi M) (hd : 0 < dhL M) :
    ∃ E : PlacewiseMatrix F, (∀ w i j, ‖E w i j‖ ^ 2 ≤ 2 * (nuL M Z - 1)) ∧
      (∀ w, (M.map w.embedding)ᴴ * Sfm ℂ * (Z w + P w * E w) = 0) ∧
      IsNeg (fun w => Z w + P w * E w) := by
  have hZ : IsNeg Z := fun w => (hA w).neg
  have key : ∀ w, ∃ e : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ, (∀ i j, ‖e i j‖ ^ 2 ≤ 2 * (nuL M Z - 1)) ∧
      (M.map w.embedding)ᴴ * Sfm ℂ * (Z w + P w * e) = 0 ∧
      (-((Z w + P w * e)ᴴ * Sfm ℂ * (Z w + P w * e))).PosDef := by
    intro w
    obtain ⟨a, c, -, e1, hX, e2⟩ := place_main (hA w) (place_pos hM hd w)
    refine ⟨cᴴ, fun i j => ?_, ?_, perp_neg (hA w) hX⟩
    · have h1 := c_small hX
      rw [← e2] at h1
      have h2 := nuW_le_nuL hM hd hZ w
      have h3 : ‖cᴴ i j‖ ^ 2 ≤ sqSum c := by
        have : ‖cᴴ i j‖ = ‖c j i‖ := by simp [conjTranspose_apply]
        rw [this]
        exact entry_le_sqSum c j i
      linarith
    · rw [e1]; exact perp_orth (hA w) c a
  choose E h1 h2 h3 using key
  exact ⟨E, h1, h2, h3⟩

theorem near (P Z : InfiniteFrame F) {U : Set (InfiniteFrame F)} (hU : U ∈ 𝓝 Z) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ E : PlacewiseMatrix F, (∀ w i j, ‖E w i j‖ < ρ) → (fun w => Z w + P w * E w) ∈ U := by
  let Ψ : (InfinitePlace F → Fin IwahoriModel.Rank.r → Fin IwahoriModel.Rank.r → ℂ) → InfiniteFrame F := fun E w => Z w + P w * Matrix.of (E w)
  have hw : ∀ w, Continuous fun E : InfinitePlace F → Fin IwahoriModel.Rank.r → Fin IwahoriModel.Rank.r → ℂ =>
      (Matrix.of (E w) : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) := fun w => continuous_apply w
  have hc : Continuous Ψ := by
    refine continuous_pi fun w => ?_
    show Continuous fun E : InfinitePlace F → Fin IwahoriModel.Rank.r → Fin IwahoriModel.Rank.r → ℂ => Z w + P w * Matrix.of (E w)
    exact continuous_const.add (Continuous.matrix_mul continuous_const (hw w))
  have h0 : Ψ 0 = Z := by
    funext w
    show Z w + P w * (0 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) = Z w
    simp
  have h1 : Ψ ⁻¹' U ∈ 𝓝 (0 : InfinitePlace F → Fin IwahoriModel.Rank.r → Fin IwahoriModel.Rank.r → ℂ) :=
    hc.continuousAt.preimage_mem_nhds (by rwa [h0])
  obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨ρ, hρ, fun E hE => ?_⟩
  let E' : InfinitePlace F → Fin IwahoriModel.Rank.r → Fin IwahoriModel.Rank.r → ℂ := fun w i j => E w i j
  have hmem : E' ∈ Metric.ball (0 : InfinitePlace F → Fin IwahoriModel.Rank.r → Fin IwahoriModel.Rank.r → ℂ) ρ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hρ]
    intro w
    rw [dist_pi_lt_iff hρ]
    intro i
    rw [dist_pi_lt_iff hρ]
    intro j
    simpa [dist_eq_norm, E'] using hE w i j
  exact hb hmem

theorem inv_gram {B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hB : B.det ≠ 0) : (B⁻¹)ᴴ * (Bᴴ * B) * B⁻¹ = 1 := by
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  have e3 : (B⁻¹)ᴴ * Bᴴ = 1 := by
    rw [← conjTranspose_mul, Matrix.mul_nonsing_inv _ hu, conjTranspose_one]
  rw [← Matrix.mul_assoc, e3, Matrix.one_mul, Matrix.mul_nonsing_inv _ hu]

theorem factor_det {Q B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hQ : Q.PosDef) (hB : Q = Bᴴ * B) : B.det ≠ 0 := by
  intro h0
  have := hQ.det_pos
  rw [hB, det_mul, h0, mul_zero] at this
  exact lt_irrefl _ this

theorem exists_isOrthonormalSplitting {l N : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ} (hl : (lᴴ * Sfm ℂ * l).PosDef)
    (hN : (-(Nᴴ * Sfm ℂ * N)).PosDef) (ho : lᴴ * Sfm ℂ * N = 0) :
    ∃ B C : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ, IsOrthonormalSplitting (l * B) (N * C) := by
  obtain ⟨B, hB⟩ := pos_factor hl
  obtain ⟨C, hC⟩ := pos_factor hN
  have hBd := factor_det hl hB
  have hCd := factor_det hN hC
  refine ⟨B⁻¹, C⁻¹, ?_, ?_, ?_⟩
  · rw [form_mul, hB, inv_gram hBd]
  · rw [form_mul, show Nᴴ * Sfm ℂ * N = -(Cᴴ * C) by rw [← hC, neg_neg], Matrix.mul_neg, Matrix.neg_mul,
      inv_gram hCd]
  · rw [form_mul, ho]; simp

theorem same_plane {g : Matrix BlockIndex₅ BlockIndex₅ ℂ} (hg : gᴴ * Sfm ℂ * g = Sfm ℂ) {l N₁ N₂ : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ}
    (hl : ((g * l)ᴴ * Sfm ℂ * (g * l)).PosDef) (hN : (-(N₂ᴴ * Sfm ℂ * N₂)).PosDef)
    (h1 : lᴴ * Sfm ℂ * N₁ = 0) (h2 : (g * l)ᴴ * Sfm ℂ * N₂ = 0) :
    ∃ h : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ, g * N₁ = N₂ * h := by
  obtain ⟨B, C, hA⟩ := exists_isOrthonormalSplitting hl hN h2
  have e1 : (g * l)ᴴ * Sfm ℂ * (g * N₁) = 0 := by
    have : (g * l)ᴴ * Sfm ℂ * (g * N₁) = lᴴ * (gᴴ * Sfm ℂ * g) * N₁ := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [this, hg, h1]
  have e2 : (g * l * B)ᴴ * Sfm ℂ * (g * N₁) = 0 := by
    rw [conjTranspose_mul, Matrix.mul_assoc Bᴴ, Matrix.mul_assoc Bᴴ, e1]; simp
  have e3 := hA.res (g * N₁)
  rw [e2, Matrix.mul_zero, zero_add, Matrix.mul_assoc] at e3
  exact ⟨_, e3⟩

theorem small_of {x ρ : ℝ} (hρ : 0 < ρ) (hx : x < 1 + ρ ^ 2 / 4) {E : PlacewiseMatrix F}
    (h : ∀ w i j, ‖E w i j‖ ^ 2 ≤ 2 * (x - 1)) (w : InfinitePlace F) (i j : Fin IwahoriModel.Rank.r) : ‖E w i j‖ < ρ := by
  refine lt_of_pow_lt_pow_left₀ 2 hρ.le ?_
  have := h w i j
  nlinarith [sq_pos_of_pos hρ]

theorem act_planes {γ : GL BlockIndex₅ F} (hu : IsUni γ) {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} {N₁ N₂ : InfiniteFrame F}
    (hd : ∀ w : InfinitePlace F, ((γ.val * L).map w.embedding)ᴴ * Sfm ℂ * (γ.val * L).map w.embedding
      |>.PosDef) (hN : IsNeg N₂)
    (h1 : ∀ w : InfinitePlace F, (L.map w.embedding)ᴴ * Sfm ℂ * N₁ w = 0)
    (h2 : ∀ w : InfinitePlace F, ((γ.val * L).map w.embedding)ᴴ * Sfm ℂ * N₂ w = 0) :
    ∃ h : PlacewiseMatrix F, actF γ.val N₁ = changeFrame₂ N₂ h := by
  have key : ∀ w : InfinitePlace F, ∃ h, γ.val.map w.embedding * N₁ w = N₂ w * h := by
    intro w
    have a := hd w
    have b := h2 w
    rw [Matrix.map_mul] at a b
    exact same_plane (FrameStability.uni_place hu w) a (hN w) (h1 w) b
  choose h hh using key
  exact ⟨h, funext hh⟩

theorem pdI : PdI F := by
  intro Γ Λ n hA Z hZ
  obtain ⟨P, k, hk, hAd⟩ := norm_frame hZ
  have hZ₁ : IsNeg (changeFrame₂ Z k) := fun w => (hAd w).neg
  obtain ⟨U, hU, hm⟩ := MajorantFreeAction.free_main hA hZ₁
  obtain ⟨ρ, hρ, hn⟩ := near P (changeFrame₂ Z k) hU
  refine ⟨ρ ^ 2 / 4, by positivity, fun L hL hd γ hγ h1 h2 => ?_⟩
  rw [← nu_frame L Z hk] at h1
  rw [← nu_frame _ Z hk] at h2
  have hu := hA.uni γ hγ
  have hL' := semi_act hL hu
  have hd' : 0 < dhL (γ.val * L) := by rw [planeDet_unitary_mul L hu]; exact hd
  obtain ⟨E₁, b₁, o₁, n₁⟩ := perp_frame hAd hL hd
  obtain ⟨E₂, b₂, o₂, n₂⟩ := perp_frame hAd hL' hd'
  obtain ⟨h, hh⟩ := act_planes hu (fun w => place_pos hL' hd' w) n₂ o₁ o₂
  exact hm γ hγ _ (hn E₁ (small_of hρ h1 b₁)) n₁ _ (hn E₂ (small_of hρ h2 b₂)) h hh

end UnitaryCusps.InteriorPlaneRigidity
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps.CuspProjectorGeometry
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
open SeriesNonvanishing InteriorPlaneRigidity
variable {c : Fin IwahoriModel.Rank.r} {X : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F}

theorem planeDet_fromRows_one (X : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F) : dhL (fromRows X 1) =
    ∏ w : InfinitePlace F, (X.map w.embedding + (X.map w.embedding)ᴴ).det.re := by
  simp only [dhL, form_std]

theorem kap_pos : 0 < ‖∏ _w : InfinitePlace F, (1 + prE ℂ c).det‖ := by
  refine norm_pos_iff.2 (Finset.prod_ne_zero_iff.2 fun w _ => ?_)
  rw [prE, ← diagonal_one, diagonal_add, det_diagonal]
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  split_ifs <;> norm_num

theorem norm_same {σ : GL BlockIndex₅ F} (hu : IsUni σ) {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} (hd : dhL L ≠ 0)
    {K : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F} (hh : σ.val * L = L * K) (Z : InfiniteFrame F) :
    ‖planeFramePairing (σ.val * L) Z‖ = ‖planeFramePairing L Z‖ := by
  have h1 := planeDet_unitary_mul L hu
  rw [hh, planeDet_mul_right] at h1
  have hc := mul_left_cancel₀ hd (h1.trans (mul_one _).symm)
  rw [Finset.prod_pow] at hc
  have hn : 0 ≤ ∏ w : InfinitePlace F, ‖(K.map w.embedding).det‖ := Finset.prod_nonneg fun w _ => norm_nonneg _
  rw [hh, pair_rmul, norm_mul, norm_prod, (pow_eq_one_iff_of_nonneg hn two_ne_zero).1 hc, mul_one]

theorem core (h1 : NuGe F) (h3 : PdI F) {Γ : Subgroup (GL BlockIndex₅ F)} {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} {n : ℕ}
    (hA : Arith Γ Λ n) {ζ : ℕ → PlacewiseMatrix F} {z : BoundaryCoordinates F c} (hs : IsStandardBoundarySequence ζ ⟨c, z⟩) :
    ∃ X, Gd c X ∧ ∃ N : ℝ, 0 < N ∧ ∀ δ ∈ Γ, Par c δ → ∃ b : ℂ,
      Tendsto (fun m => planeFramePairing (δ.val * plL c X) (standardFrame (ζ m))) atTop (𝓝 b) ∧
      ((∃ K : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F,
        δ.val * plL c X = plL c X * K) → ‖b‖ = N) ∧ ((¬ ∃ K : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F,
        δ.val * plL c X = plL c X * K) → N < ‖b‖) := by
  have hn : 0 < n := by have := hA.ten; omega
  have hA' := arith_cong hA (splitLattice_fg (c := c) hA.fg) (span_splitLattice_eq_top hA.span)
  have hZ : IsNeg (standardFrame (bzM z)) := fun w => by rw [neg_form_stdFrame]; exact boundaryLift_mem_domain hs.neg w
  obtain ⟨ε, hε, hP⟩ := h3 _ _ _ hA' _ hZ
  obtain ⟨X, hX, hlt⟩ := weak_approximation_by_block_planes (c := c) (z := z) hs.neg hε
  rw [← planeDet_fromRows_one] at hlt
  change nuL (fromRows X 1) (standardFrame (bzM z)) < 1 + ε at hlt
  have hd : 0 < dhL (fromRows X 1) := by
    rw [planeDet_fromRows_one]; exact Finset.prod_pos fun w _ => (Complex.lt_def.1 (hX.pos w).det_pos).1
  have hdp := mul_pos hd (peterssonFactor_pos_of_neg_frame hZ)
  have hκ := kap_pos (F := F) (c := c)
  have hp0 : 0 < ‖planeFramePairing (fromRows X 1) (standardFrame (bzM z))‖ := by
    have := h1 _ _ hX.semi' hd hZ
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [sq_term _ _ hdp.ne', zero_pow two_ne_zero]
    positivity
  refine ⟨X, hX, _, div_pos hp0 hκ, fun δ hδ hp => ?_⟩
  obtain ⟨a, b, hb, e1, e2⟩ := hX.blk δ.val
  have e1' : hp.bar.val * plL c X = fromRows a b := e1
  have e2' : hp.bar.val * (fromRows X 1 : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) = fromRows a (b + prE F c) := e2
  have hu := hp.u_det hA hδ
  rw [← hX.det_change_eq_det_compression] at hu
  have hf := hX.fac hp
  have hN : ‖blockPlaneBoundaryTerm a b z * ∏ w : InfinitePlace F, ((chM c δ X).map w.embedding).det‖ =
      ‖planeFramePairing (hp.bar.val * (fromRows X 1 : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F)) (standardFrame (bzM z))‖ / ‖∏ _w : InfinitePlace F, (1 + prE ℂ c).det‖ := by
    rw [e2', hb.pairing_add_prE_eq_det_mul_boundaryTerm, norm_mul, norm_mul, mul_div_cancel_left₀ _ hκ.ne', norm_prod]
    simp only [det_emb]
    rw [hu, mul_one]
  refine ⟨blockPlaneBoundaryTerm a b z * ∏ w : InfinitePlace F, ((chM c δ X).map w.embedding).det, ?_, ?_, fun hK => ?_⟩
  · rw [e1'] at hf
    exact ((hb.lim hs).mul_const _).congr fun m =>
      (pair_rmul _ _ _).symm.trans (congrArg (fun M => planeFramePairing M (standardFrame (ζ m))) hf.symm)
  · rintro ⟨K : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F, hK⟩
    have hdet : IsUnit (chM c δ X).det := by
      refine isUnit_iff_ne_zero.2 fun h0 => ?_
      simp [h0] at hu
    obtain ⟨K', hK'⟩ : ∃ K' : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F, K' = K * (chM c δ X)⁻¹ := ⟨_, rfl⟩
    have e3 : fromRows a b = plL c X * K' := by
      rw [hK', ← Matrix.mul_assoc, ← hK, hf, e1', Matrix.mul_nonsing_inv_cancel_right _ _ hdet]
    rw [plL, fromRows_mul, fromRows_ext_iff] at e3
    have e4 : prE F c * K' = prE F c := by
      have := hb.ea
      rwa [e3.1, ← mul_assoc, hX.ex] at this
    have e5 : hp.bar.val * (fromRows X 1 : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) =
        (fromRows X 1 : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) * K' := by
      rw [e2', fromRows_mul, e3.1, e3.2, sub_mul, e4, sub_add_cancel]
    rw [hN, norm_same hp.bar_uni hd.ne' e5]
  · rw [hN]
    refine div_lt_div_of_pos_right ?_ hκ
    have hne : hp.bar ≠ 1 := fun h0 => hK ⟨chM c δ X, by rw [hf, h0]; simp⟩
    have hm := hp.bar_mem hn (hA.lev _ hδ) (hA.lev _ (inv_mem hδ))
    have hge : 1 + ε ≤ nuL (hp.bar.val * (fromRows X 1 : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F)) (standardFrame (bzM z)) :=
      not_lt.1 fun h => hne (hP _ hX.semi' hd _ hm hlt h)
    have hda := planeDet_unitary_mul (fromRows X 1) hp.bar_uni
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [sq_term _ _ hdp.ne', sq_term (hp.bar.val * (fromRows X 1 : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F)) _ (by rw [hda]; exact hdp.ne'), hda]
    exact mul_lt_mul_of_pos_left (hlt.trans_le hge) hdp

theorem conj_mul (g γ : GL BlockIndex₅ F) (M : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) :
    γ.val * (g.val * M) = g.val * ((g⁻¹ * γ * g).val * M) := by
  simp only [Units.val_mul, ← Matrix.mul_assoc]
  rw [← Units.val_mul g, mul_inv_cancel]; simp

theorem stab_of_fac {Γ : Subgroup (GL BlockIndex₅ F)} {s : Γ} {M : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F}
    {K : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F} (h : s.1.val * M = M * K) : s ∈ subspaceStabiliser Γ (spanL M) := by
  set W := spanL M with hW
  have hle : W.map s.1.val.mulVecLin ≤ W := by
    rintro _ ⟨_, ⟨κ, rfl⟩, rfl⟩
    refine ⟨K *ᵥ κ, ?_⟩
    simp only [mulVecLin_apply, mulVec_mulVec, h]
  let e : (BlockIndex₅ → F) ≃ₗ[F] (BlockIndex₅ → F) := LinearEquiv.ofLinear s.1.val.mulVecLin s.1⁻¹.val.mulVecLin
    (LinearMap.ext fun v => by simpa using mv_cancel s.1 v)
    (LinearMap.ext fun v => by simpa using mv_cancel' s.1 v)
  have hfr : Module.finrank F W ≤ Module.finrank F (W.map s.1.val.mulVecLin) :=
    (LinearEquiv.finrank_map_eq e W).symm.le
  have heq := Submodule.eq_of_le_of_finrank_le hle hfr
  intro v
  constructor
  · intro hv
    rw [← heq] at hv
    obtain ⟨u, hu, huv⟩ := hv
    have : u = v := by
      rw [← mv_cancel' s.1 u, ← mv_cancel' s.1 v]; exact congrArg _ huv
    exact this ▸ hu
  · intro hv; exact hle ⟨v, hv, rfl⟩

theorem par_of_le (hX : Gd c X) {g γ : GL BlockIndex₅ F} (hu : IsUni (g⁻¹ * γ * g))
    (h : cuspSubspace g c ≤ spanL (γ.val * (g.val * plL c X))) : Par c (g⁻¹ * γ * g) := by
  refine hX.par hu fun v hv => ?_
  obtain ⟨κ, hκ⟩ := h (Submodule.mem_map_of_mem (f := g.val.mulVecLin) hv)
  simp only [mulVecLin_apply] at hκ
  refine ⟨κ, ?_⟩
  rw [conj_mul, ← mulVec_mulVec, ← mulVec_mulVec] at hκ
  have e := congrArg (fun x => (g⁻¹ * γ * g)⁻¹.val *ᵥ (g⁻¹.val *ᵥ x)) hκ
  simpa only [mv_cancel', mulVecLin_apply] using e

theorem unique_largest_limit_inv_term (hT : ∀ M : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F, IsSemi M → ∀ k : ℕ, 0 < k → ∀ g : GL BlockIndex₅ F, IsUni g →
    ∃ ℓ : CuspBoundaryDatum F → ℂ, (∀ ζ δ, IsStandardBoundarySequence ζ δ →
        Tendsto (fun m => ((planeFramePairing M (actF g.val (standardFrame (ζ m)))) ^ k)⁻¹) atTop (𝓝 (ℓ δ))) ∧
      ∀ δ, ℓ δ ≠ 0 → cuspSubspace g δ.1 ≤ spanL M) (h1 : NuGe F) (h3 : PdI F)
    (Γ : Subgroup (GL BlockIndex₅ F)) (Λ : Submodule (𝓞 F) (BlockIndex₅ → F)) (n : ℕ) (hA : Arith Γ Λ n) (g : GL BlockIndex₅ F)
    (hg : IsUni g) (ζ : ℕ → PlacewiseMatrix F) (δ : CuspBoundaryDatum F) (hs : IsStandardBoundarySequence ζ δ) :
    ∃ L, IsSemi L ∧ planeRadical L = cuspSubspace g δ.1 ∧ ∃ q₀ : Γ ⧸ subspaceStabiliser Γ (spanL L),
      ∀ t : Γ ⧸ subspaceStabiliser Γ (spanL L) → ℂ,
        (∀ q, Tendsto (fun m => (termA Γ L (actF g.val (standardFrame (ζ m))) q)⁻¹) atTop (𝓝 (t q))) →
        t q₀ ≠ 0 ∧ ∀ q, q ≠ q₀ → ‖t q‖ < ‖t q₀‖ := by
  obtain ⟨c, z⟩ := δ
  have hA' := arithmetic_conj hA hg
  obtain ⟨X, hX, N, hN, hkey⟩ := core h1 h3 hA' hs
  have hL : IsSemi (g.val * plL c X) := semi_act hX.semi hg
  refine ⟨g.val * plL c X, hL, hX.rad hg, cosetOne Γ _, fun t ht => ?_⟩
  have hK : prodEmbeddings g.val.det ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun w _ => (map_ne_zero _).2 ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  have hK0 : 0 < ‖prodEmbeddings g.val.det‖ := norm_pos_iff.2 hK
  have hdq : ∀ s : Γ, g⁻¹ * s.1 * g ∈ cjG g Γ := fun s => conj_mem_conjSubgroup₂ s.2
  have hval : ∀ q : Γ ⧸ subspaceStabiliser Γ (spanL (g.val * plL c X)),
      cuspSubspace g c ≤ spanL (q.out.1.val * (g.val * plL c X)) → ∃ x : ℝ, ‖t q‖ = (‖prodEmbeddings g.val.det‖ * x)⁻¹ ∧
        (q.out ∈ subspaceStabiliser Γ (spanL (g.val * plL c X)) → x = N) ∧
        (q.out ∉ subspaceStabiliser Γ (spanL (g.val * plL c X)) → N < x) := by
    intro q hq
    obtain ⟨b, hb, hb1, hb2⟩ := hkey _ (hdq q.out) (par_of_le hX (hA'.uni _ (hdq q.out)) hq)
    have hb0 : b ≠ 0 := by
      refine norm_pos_iff.1 ?_
      by_cases h : ∃ K : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F,
        (g⁻¹ * q.out.1 * g).val * plL c X = plL c X * K
      · rw [hb1 h]; exact hN
      · exact hN.trans (hb2 h)
    have ht2 : Tendsto (fun m => (termA Γ (g.val * plL c X) (actF g.val (standardFrame (ζ m))) q)⁻¹) atTop
        (𝓝 (prodEmbeddings g.val.det * b)⁻¹) := by
      simp only [termA, conj_mul g q.out.1, pair_act]
      exact (hb.const_mul _).inv₀ (mul_ne_zero hK hb0)
    refine ⟨‖b‖, by rw [tendsto_nhds_unique (ht q) ht2, norm_inv, norm_mul], fun h => hb1 ?_,
      fun h => hb2 fun ⟨K, hK⟩ => h (stab_of_fac (K := K) ?_)⟩
    · obtain ⟨K, hK⟩ := stab_fac h
      refine ⟨K, ?_⟩
      rw [conj_mul, Matrix.mul_assoc] at hK
      have := congrArg (fun M => g⁻¹.val * M) hK
      simpa only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] using this
    · rw [conj_mul, hK, Matrix.mul_assoc]
  have hst0 := out_stab Γ (g.val * plL c X)
  obtain ⟨x₀, e0, e1, -⟩ := hval (cosetOne Γ _) (by
    rw [← hX.rad hg]
    rintro _ ⟨κ, -, rfl⟩
    obtain ⟨κ', hκ'⟩ := (inv_mem hst0 _).2 (⟨κ, rfl⟩ : (g.val * plL c X) *ᵥ κ ∈ spanL (g.val * plL c X))
    refine ⟨κ', ?_⟩
    simp only [mulVecLin_apply] at hκ' ⊢
    rw [← mulVec_mulVec κ' _ (g.val * plL c X), hκ']
    exact mv_cancel _ _)
  rw [e1 hst0] at e0
  have hpos : 0 < ‖t (cosetOne Γ (g.val * plL c X))‖ := by rw [e0]; positivity
  refine ⟨norm_pos_iff.1 hpos, fun q hq => ?_⟩
  by_cases hcq : cuspSubspace g c ≤ spanL (q.out.1.val * (g.val * plL c X))
  · obtain ⟨x, f0, -, f2⟩ := hval q hcq
    have hns : q.out ∉ subspaceStabiliser Γ (spanL (g.val * plL c X)) := fun hmem => hq (by
      rw [← QuotientGroup.out_eq' q]
      exact QuotientGroup.eq.2 (by simpa using hmem))
    rw [f0, e0]
    exact inv_strictAnti₀ (mul_pos hK0 hN) (mul_lt_mul_of_pos_left (f2 hns) hK0)
  · obtain ⟨ℓ, hℓ, hℓc⟩ := hT _ (semi_act hL (hA.uni _ q.out.2)) 1 one_pos g hg
    have htq : t q = ℓ ⟨c, z⟩ := tendsto_nhds_unique (ht q) (by simpa [termA] using hℓ ζ ⟨c, z⟩ hs)
    have : t q = 0 := by
      by_contra hne
      exact hcq (hℓc ⟨c, z⟩ (htq ▸ hne))
    rw [this, norm_zero]; exact hpos

end UnitaryCusps.CuspProjectorGeometry

namespace UnitaryCusps.SeriesNonvanishing
variable [IwahoriModel.Rank]
theorem klingenUniqueLargestTerm_holds (F : Type) [Field F] [NumberField F] [IsCMField F] : KlingenUniqueLargestTerm F :=
  fun Γ Λ n hA g hg ζ δ _ hs => CuspProjectorGeometry.unique_largest_limit_inv_term bvTerm InteriorPlaneRigidity.nuGe InteriorPlaneRigidity.pdI Γ Λ n hA g hg ζ δ hs
end UnitaryCusps.SeriesNonvanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps.HermitianWeakApproximation
variable [IwahoriModel.Rank]
open UnitaryCusps.InteriorPlaneRigidity
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem dense_emb : DenseRange (fun (x : F) (w : InfinitePlace F) => w.embedding x) := by
  have h1 := InfiniteAdeleRing.denseRange_algebraMap F
  let e : InfiniteAdeleRing F → (InfinitePlace F → ℂ) :=
    fun a w => InfinitePlace.Completion.extensionEmbedding w (a w)
  have hc : Continuous e := continuous_pi fun w =>
    (InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp (continuous_apply w)
  have hs : Function.Surjective e := by
    intro b
    have hw := fun w : InfinitePlace F => InfinitePlace.Completion.surjective_extensionEmbedding_of_isComplex
      (IsTotallyComplex.isComplex w) (b w)
    choose a ha using hw
    exact ⟨a, funext ha⟩
  have h2 := hs.denseRange.comp h1 hc
  convert h2 using 1
  funext x w
  simp [e]

theorem form_herm (l : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) : (lᴴ * Sfm ℂ * l).IsHermitian := by
  unfold Matrix.IsHermitian
  simp [conjTranspose_mul, hermitian_splitForm_conjTranspose₂, Matrix.mul_assoc]

theorem adapted_size {z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ} (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) :
    ∃ p : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ, pᴴ * Sfm ℂ * p = 1 ∧
      ‖(fromCols p z).det‖ ^ 2 = (-(zᴴ * Sfm ℂ * z)).det.re := by
  obtain ⟨p, k, hk, h⟩ := adapt hz
  refine ⟨p, h.pp, ?_⟩
  have e1 : (fromCols p (z * k)).det = (fromCols p z).det * k.det := by
    have e0 : fromCols p (z * k) = fromCols p z * fromBlocks 1 0 0 k := by
      ext i (j | j) <;> simp [mul_apply, fromCols, fromBlocks, Fintype.sum_sum_type, one_apply]
    rw [e0, det_mul, det_fromBlocks_zero₂₁, det_one, one_mul]
  have e2 : ‖(fromCols p z).det‖ * ‖k.det‖ = 1 := by
    rw [← norm_mul, ← e1]; exact h.det_norm
  have e3 : (kᴴ * (-(zᴴ * Sfm ℂ * z)) * k).det.re = 1 := by
    have : kᴴ * (-(zᴴ * Sfm ℂ * z)) * k = 1 := by
      have h2 := h.normEqNegOne
      rw [show (z * k)ᴴ * Sfm ℂ * (z * k) = kᴴ * (zᴴ * Sfm ℂ * z) * k by
        simp only [conjTranspose_mul, Matrix.mul_assoc]] at h2
      rw [Matrix.mul_neg, Matrix.neg_mul, h2, neg_neg]
    rw [this]; simp
  rw [form_det_re] at e3
  have hk0 : ‖k.det‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  have e4 : ‖(fromCols p z).det‖ = ‖k.det‖⁻¹ := eq_inv_of_mul_eq_one_left e2
  rw [e4]
  field_simp
  linarith

theorem inj_of_pos {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} {w : InfinitePlace F}
    (h : ((L.map w.embedding)ᴴ * Sfm ℂ * L.map w.embedding).PosDef) : Function.Injective L.mulVec := by
  intro a b hab
  have h0 : L *ᵥ (a - b) = 0 := by rw [mulVec_sub, sub_eq_zero]; exact hab
  by_contra hne
  have hv : (w.embedding ∘ (a - b)) ≠ 0 := fun hh => hne (sub_eq_zero.1 (funext fun i =>
    (map_eq_zero w.embedding).1 (congrFun hh i)))
  have h1 := h.dotProduct_mulVec_pos hv
  have h2 : L.map w.embedding *ᵥ (w.embedding ∘ (a - b)) = 0 := by
    funext i
    have := RingHom.map_mulVec w.embedding L (a - b) i
    rw [← this, h0]; simp
  rw [← mulVec_mulVec, h2] at h1
  simp at h1

theorem mat_seq (A : InfiniteFrame F) : ∃ L : ℕ → Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F,
    ∀ w, Tendsto (fun n => (L n).map w.embedding) atTop (𝓝 (A w)) := by
  have hd := dense_emb (F := F)
  have h1 : ∀ (i : BlockIndex₅) (j : Fin IwahoriModel.Rank.r), ∃ u : ℕ → F,
      Tendsto (fun n (w : InfinitePlace F) => w.embedding (u n)) atTop (𝓝 (fun w => A w i j)) := by
    intro i j
    obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.1 (hd (fun w => A w i j))
    choose v hv using hu
    refine ⟨v, ?_⟩
    have : (fun n (w : InfinitePlace F) => w.embedding (v n)) = u := funext hv
    rw [this]; exact ht
  choose u hu using h1
  refine ⟨fun n => of fun i j => u i j n, fun w => ?_⟩
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  simpa using tendsto_pi_nhds.1 (hu i j) w

theorem form_cont : Continuous (fun l : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ => lᴴ * Sfm ℂ * l) :=
  (continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_id

theorem cols_cont (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) : Continuous (fun l : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ => (fromCols l z).det) := by
  refine Continuous.matrix_det ?_
  refine continuous_matrix fun i j => ?_
  rcases j with j | j
  · simpa using (continuous_id.matrix_elem i j)
  · simpa using continuous_const

theorem weak_approximation : RationalPlaneWeakApproximation F := by
  intro Z hZ ε hε
  have hp := fun w => adapted_size (hZ w)
  choose P hP1 hP2 using hp
  obtain ⟨L, hL⟩ := mat_seq (F := F) P
  have hf : ∀ w : InfinitePlace F, Tendsto (fun n => ((L n).map w.embedding)ᴴ * Sfm ℂ * (L n).map w.embedding)
      atTop (𝓝 1) := by
    intro w
    have := (form_cont.tendsto (P w)).comp (hL w)
    rwa [hP1] at this
  have hdet : ∀ w : InfinitePlace F, Tendsto (fun n => (((L n).map w.embedding)ᴴ * Sfm ℂ * (L n).map w.embedding).det.re)
      atTop (𝓝 1) := by
    intro w
    have c : Continuous (fun m : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ => m.det.re) :=
      Complex.continuous_re.comp continuous_id.matrix_det
    have h := (c.tendsto 1).comp (hf w)
    have e : (det (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ)).re = 1 := by simp
    rw [e] at h
    exact h
  have hD : Tendsto (fun n => dhL (L n)) atTop (𝓝 1) := by
    have := tendsto_finsetProd (Finset.univ : Finset (InfinitePlace F)) (fun w _ => hdet w)
    simpa [dhL] using this
  have hq : Tendsto (fun n => planeFramePairing (L n) Z) atTop (𝓝 (∏ w, (fromCols (P w) (Z w)).det)) :=
    tendsto_finsetProd _ fun w _ => ((cols_cont (Z w)).tendsto (P w)).comp (hL w)
  have hN : Tendsto (fun n => ‖planeFramePairing (L n) Z‖ ^ 2) atTop (𝓝 (petF Z)) := by
    have e : petF Z = ‖∏ w, (fromCols (P w) (Z w)).det‖ ^ 2 := by
      rw [norm_prod, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun w _ => (hP2 w).symm
    rw [e]
    exact hq.norm.pow 2
  have hpet := SeriesNonvanishing.peterssonFactor_pos_of_neg_frame hZ
  have hnu : Tendsto (fun n => nuL (L n) Z) atTop (𝓝 1) := by
    have := hN.div (hD.mul_const (petF Z)) (by simpa using hpet.ne')
    rw [one_mul, div_self hpet.ne'] at this
    exact this
  have E1 : ∀ᶠ n in atTop, ∀ w : InfinitePlace F,
      (((L n).map w.embedding)ᴴ * Sfm ℂ * (L n).map w.embedding).PosDef := by
    refine eventually_all.2 fun w => ?_
    obtain ⟨c, hc, hl⟩ := ComplexMatrixInequalities.eventually_low (l := atTop)
      (A := fun n => ((L n).map w.embedding)ᴴ * Sfm ℂ * (L n).map w.embedding) Matrix.PosDef.one
      (fun n => form_herm _) fun i j => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hf w) i) j
    filter_upwards [hl] with n h1
    have := h1.add_posSemidef (ComplexMatrixInequalities.smul_one_posSemidef hc.le)
    simpa using this
  have E2 := hD.eventually (lt_mem_nhds one_pos)
  have E3 := hnu.eventually (gt_mem_nhds (lt_add_of_pos_right 1 hε))
  obtain ⟨n, h1, h2, h3⟩ := (E1.and (E2.and E3)).exists
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  exact ⟨L n, ⟨inj_of_pos (h1 w), fun w => (h1 w).posSemidef⟩, h2, h3⟩

end UnitaryCusps.HermitianWeakApproximation
end
end
