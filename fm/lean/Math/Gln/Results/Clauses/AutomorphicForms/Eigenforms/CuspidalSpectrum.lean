import Gln.Results.Clauses.AutomorphicForms.Eigenforms.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteAndInfinitePlaces

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix MeasureTheory Complex
open NumberField.InfinitePlace.Completion
open scoped InnerProductSpace

namespace MainClauses.ArithmeticGeometry.Eigen
open RamanujanSelberg (G RationalTimesCentre Pl finitePlaceEmbedding infinitePlaceEmbedding HasAlmostSquareIntegrableCoefficient)
open CharactersWithLocalConditions (Fld)
open GeneralLinearForms.MainStatements₂ (IsInvariant)
open GeneralLinearForms.MainStatements₂.Spectrum (IsUnitary IsL2Cusp)

theorem emb_scalar {A B : Type} [CommRing A] [CommRing B] {n : ℕ} (ι : A →ₙ+* B) (z : Aˣ) :
    ∃ y : Bˣ, RamanujanSelberg.emb ι (GeneralLinearGroup.scalar (Fin n) z) = GeneralLinearGroup.scalar (Fin n) y := by
  refine ⟨Units.mkOfMulEqOne (1 + ι (z - 1)) (1 + ι (↑z⁻¹ - 1)) ?_, Units.ext (Matrix.ext fun a b => ?_)⟩
  · have : ι ((z - 1) + (↑z⁻¹ - 1) + (z - 1) * (↑z⁻¹ - 1)) = 0 := by
      rw [← map_zero ι]
      exact congrArg ι (by linear_combination z.mul_inv)
    rw [map_add, map_add, map_mul] at this
    linear_combination this
  · show (1 : Matrix (Fin n) (Fin n) B) a b + ι (diagonal (fun _ => z.val) a b - (1 : Matrix (Fin n) (Fin n) A) a b) = diagonal (fun _ => 1 + ι (z - 1)) a b
    rcases eq_or_ne a b with rfl | h
    · rw [one_apply_eq, one_apply_eq, diagonal_apply_eq, diagonal_apply_eq]
    · simp [h]

theorem polar {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H ≃ₗᵢ[ℂ] H) (x y : H) : ⟪x, T y⟫_ℂ =
    (1 / 4 : ℂ) * (⟪x + y, T (x + y)⟫_ℂ - ⟪x - y, T (x - y)⟫_ℂ - I * (⟪x + I • y, T (x + I • y)⟫_ℂ - ⟪x - I • y, T (x - I • y)⟫_ℂ)) := by
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_I]
  linear_combination (1 / 2 * (⟪x, T y⟫_ℂ - ⟪y, T x⟫_ℂ)) * I_mul_I

variable {k : Fld} [NumberField k] {n : ℕ}

theorem along (C : St_centre) (S : GeneralLinearForms.MainStatements₂.Spectrum.Free) (pos : 0 < n) {μ : Measure (G k n ⧸ RationalTimesCentre k n)} {η f f'} (inv : IsInvariant μ) (un : IsUnitary η)
    (hf : IsL2Cusp μ η f) (hf' : IsL2Cusp μ η f') {F : Type} [NormedField F] [ProperSpace F] [CharZero F] (small : ∃ t : Fˣ, ‖t.val‖ < 1) {j : GL (Fin n) F →* G k n}
    (cont : Continuous j) (cen : ∀ z, ∃ y, j (GeneralLinearGroup.scalar (Fin n) z) = GeneralLinearGroup.scalar (Fin n) y) (diag : ∀ f, IsL2Cusp μ η f → HasAlmostSquareIntegrableCoefficient j f) :
    IsAlmostSquareIntegrable (coefficient μ f f' ∘ j) := by
  obtain ⟨-, H, _, _, _, U, J, sp, ex, -⟩ := S.spectrum k n μ η pos inv un
  have val {a b} (ha : IsL2Cusp μ η a) (hb : IsL2Cusp μ η b) (g) : coefficient μ a b g = ⟪J b, U g (J a)⟫_ℂ := by
    rw [(sp.act a g ha).2]
    exact (sp.product _ b (sp.act a g ha).1 hb).symm
  have one (x : H) : IsAlmostSquareIntegrableOnSL fun h => ⟪x, U (j h) x⟫_ℂ := by
    obtain ⟨a, ha, rfl⟩ := sp.onto x
    obtain ⟨μ', p, i, l⟩ := diag a ha
    obtain rfl := (S.measure k n pos).unique inv ⟨p, i⟩
    simp only [← val ha ha]
    exact l
  refine (C F small n _ pos ?_ fun z g => ?_).2 fun g ν haar p lt => ?_
  · rw [funext (val hf hf')]
    exact continuous_const.inner ((ex _).comp cont)
  · obtain ⟨y, e⟩ := cen z
    have move (x : G k n) : x * (GeneralLinearGroup.scalar (Fin n) y * j g) = RamanujanSelberg.blockScalarDiagonal n y * (x * j g) := by
      rw [RamanujanSelberg.FiniteInfinitePlaceEmbedding.blockScalarDiagonal_eq_scalar, ← mul_assoc, ← mul_assoc]
      exact congrArg (· * j g) (Units.ext (Matrix.scalar_commute y.val (fun _ => .all ..) x.val).symm)
    simp only [Function.comp_apply, coefficient, map_mul, e, move, hf.1.2.2.1 y, mul_assoc, integral_const_mul, norm_mul, un.2.1 y, one_mul]
  · have e (h) : (coefficient μ f f' ∘ j) (g * h) = ⟪(U (j g)).symm (J f'), U (j h) (J f)⟫_ℂ := by
      rw [Function.comp_apply, val hf hf', map_mul, map_mul, ← (U (j g)).inner_map_map ((U (j g)).symm _), LinearIsometryEquiv.apply_symm_apply]
      rfl
    simp only [e]
    rw [funext fun h : (GeneralLinearGroup.det : GL (Fin n) F →* Fˣ).ker => polar (U (j h.1)) _ _]
    exact (((one _ ν haar p lt).sub (one _ ν haar p lt)).sub (((one _ ν haar p lt).sub (one _ ν haar p lt)).const_mul I)).const_mul _

theorem spectrum (C : St_centre) (M : GeneralLinearForms.MainStatements₂.AllFieldsComplements) (pos : 0 < n) : Spectrum k n := fun μ η f f' inv un hf hf' => by
  have t a ha := (M.fields k).spectrum.tempered n μ η a pos inv un ha
  obtain ⟨sound, H, _, _, _, U, J, sp, -⟩ := M.free.spectrum.spectrum k n μ η pos inv un
  refine ⟨fun g => sound.product _ f' (sp.act f g hf).1.1 hf'.1, fun v => ?_, fun w hw => along C M.free.spectrum pos inv un hf hf' ⟨Units.mk0 2⁻¹ (by norm_num), by norm_num⟩
      (RamanujanSelberg.FiniteInfinitePlaceEmbedding.datInf w _ (isometryEquivRealOfIsReal hw).continuous (isometryEquivRealOfIsReal hw).symm.continuous).jc (emb_scalar _) fun a ha => (t a ha).2.1 w hw,
    fun w hw => along C M.free.spectrum pos inv un hf hf' ⟨Units.mk0 2⁻¹ (by norm_num), by norm_num⟩
      (RamanujanSelberg.FiniteInfinitePlaceEmbedding.datInf w _ (isometryEquivComplexOfIsComplex hw).continuous (isometryEquivComplexOfIsComplex hw).symm.continuous).jc (emb_scalar _) fun a ha => (t a ha).2.2 w hw⟩
  have : ProperSpace (v.adicCompletion k) := SymplecticTransfer.fvProper v
  have : CharZero (v.adicCompletion k) := algebraRat.charZero _
  obtain ⟨x, x0, x1⟩ := NormedField.exists_norm_lt_one (AdelicSymplecticBasics.Fv k v)
  exact along C M.free.spectrum pos inv un hf hf' ⟨Units.mk0 x (norm_pos_iff.1 x0), x1⟩ (RamanujanSelberg.FiniteInfinitePlaceEmbedding.datFin v).jc (emb_scalar _) fun a ha => (t a ha).1 v

end MainClauses.ArithmeticGeometry.Eigen
