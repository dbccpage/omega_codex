import Gln.Results.AllFields.ArchimedeanComponents.Steps
import Gln.Results.Clauses.AutomorphicForms.Eigenforms.IntegrabilityModuloCentre
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.Theorem
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.PartialSums
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.XiExponent

set_option autoImplicit false

open Matrix MeasureTheory
open scoped InnerProductSpace GeneralLinearForms.KunzeStein

namespace MainClauses.ArithmeticGeometry.Infinity
open SymplecticTransfer (URep)
open LocalHarmonicAnalysis.NumberFieldFlath (KFiniteVectorSpace cf irrGK_range_coefficient)
open LocalHarmonicAnalysis.Lr (MatrixCoefficientModule)
open RamanujanSelberg.HarishChandraXiIntegrability (SLn HarishChandraXi₃)
open MainClauses.ArithmeticGeometry.Eigen (IsAlmostSquareIntegrable IsAlmostSquareIntegrableOnSL)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem scalar_norm (σ : URep (GL (Fin n) 𝕜)) {g} {c : ℂ} (h : ∀ u, σ.ρ g u = c • u) : ‖c‖ = 1 := by
  have := σ.nontriv
  obtain ⟨u, u0⟩ := exists_ne (0 : σ.E)
  have e := (σ.ρ g).norm_map u
  rw [h, norm_smul] at e
  exact mul_right_cancel₀ (norm_ne_zero_iff.2 u0) (e.trans (one_mul _).symm)

theorem co_cont (σ : URep (GL (Fin n) 𝕜)) (u v) : Continuous (σ.co u v) := continuous_const.inner (σ.cont u)

theorem s_decay (b : St_bridge) (m : St_module) : St_decay := by
  intro 𝕜 _ n pos σ χ ν P S A r
  have := σ.nontriv
  obtain ⟨a, a0⟩ := exists_ne (0 : σ.E)
  obtain ⟨fin, -, br⟩ := b 𝕜 n pos σ
  obtain ⟨hc, auxiliaryProperty₄⟩ := m 𝕜 n pos σ
  have maps := (br a a0 P).2.2.1 r
  obtain ⟨T, t, t0⟩ := id maps
  have onto := LocalHarmonicAnalysis.Lr.G.onto A.gk (irrGK_range_coefficient σ LocalHarmonicAnalysis.Lr.G.ch1 a0) t t0
  have coef := LocalHarmonicAnalysis.Lr.standardModule_coefficients LocalHarmonicAnalysis.Lr.ext LocalHarmonicAnalysis.Lr.inv n σ a χ P T a0 A.qc A.le A.gk t
  refine ⟨fun ⟨x, x0, l⟩ => ?_, ?_⟩
  · choose om hom using hc.centre
    have s0 := RankinSelbergTheory.UnitaryExponents.cen_sum A (.id _) (V := MatrixCoefficientModule σ a) om (by
      rintro _ ⟨u, rfl⟩ z g
      show 1 * ⟪a, σ.ρ (g * GeneralLinearGroup.scalar _ z) u.1⟫_ℂ = om z * (1 * ⟪a, σ.ρ g u.1⟫_ℂ)
      rw [(LocalHarmonicAnalysis.ur σ).mul, one_mul, one_mul, ← inner_smul_right, ← map_smul, ← hom]) (fun z => scalar_norm σ (hom z)) maps
    obtain ⟨x₀, h0, d⟩ := CyclicBaseChange.V.hold 𝕜 (CyclicBaseChange.V.smallLowerBlockVolume_holds 𝕜) n (LocalHarmonicAnalysis.ur σ) x x0 l
    obtain ⟨u, u0, k, dd⟩ := CyclicBaseChange.V.kFiniteCoefficientDecay_holds 𝕜 n (LocalHarmonicAnalysis.ur σ) x₀ pos auxiliaryProperty₄ h0 d
    obtain ⟨f₀, hf₀, e⟩ := coef ⟨u, k⟩
    refine CyclicBaseChange.V.langlandsLimitAgainstDecay_holds 𝕜 n χ ν P S A s0 f₀ hf₀ ?_ fun f hf => ?_
    · rintro rfl
      obtain ⟨f, hf, q⟩ := onto _ ⟨⟨u, k⟩, rfl⟩
      have := e f hf _ q 1
      rw [show σ.ρ 1 u = u from (LocalHarmonicAnalysis.ur σ).one _] at this
      exact u0 (by simpa [LocalHarmonicAnalysis.Lr.pr] using this)
    · obtain ⟨w, hw⟩ := (t f hf).1
      rw [← funext (e f hf w hw.symm)]
      exact dd _ w.2
  · rintro rfl u hu v hv
    rw [fin] at hu hv
    obtain ⟨f₀, hf₀, e⟩ := coef ⟨v, hv⟩
    obtain ⟨f, hf, q⟩ := onto _ ⟨⟨u, hu⟩, rfl⟩
    obtain ⟨C, -, hC⟩ := RamanujanSelberg.StandardModuleCoefficientBound.tbA A f hf f₀ hf₀
    exact ⟨C, fun g => (congrArg Norm.norm (e f hf _ q g)).trans_le (hC g)⟩

theorem kunzeStein_holds (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : GeneralLinearForms.KunzeStein.KunzeSteinSpecialLinear 𝕜 n := by
  obtain ⟨τ, d, K, L⟩ := GeneralLinearForms.KunzeStein.lfR 𝕜
  exact GeneralLinearForms.KunzeStein.kunzeStein _ τ d K L n

theorem s_all (m : St_module) : St_all := by
  intro 𝕜 _ n pos σ
  obtain ⟨hc, -⟩ := m 𝕜 n pos σ
  have C (u v) := MainClauses.ArithmeticGeometry.Eigen.s_centre 𝕜 ⟨Units.mk0 2⁻¹ (by norm_num), by norm_num⟩ n (σ.co u v) pos (co_cont σ u v) fun z g => by
    obtain ⟨c, e⟩ := hc.centre z
    show ‖⟪v, σ.ρ (_ * g) u⟫_ℂ‖ = ‖⟪v, σ.ρ g u⟫_ℂ‖
    rw [(LocalHarmonicAnalysis.ur σ).mul, e, inner_smul_right, norm_mul, scalar_norm σ e, one_mul]
  refine ⟨⟨fun h u v => (C u v).2 fun g => ?_, fun h u v => by simpa only [one_mul] using (C u v).1 (h u v) 1⟩, fun h u v ν haar p lt => ?_⟩
  · have e : (fun x => σ.co u v (g * x)) = σ.co u (σ.ρ g⁻¹ v) := funext fun x => by
      show ⟪v, σ.ρ (g * x) u⟫_ℂ = ⟪σ.ρ g⁻¹ v, σ.ρ x u⟫_ℂ
      rw [LocalHarmonicAnalysis.NumberFieldFlath.in_inv, inv_inv, (LocalHarmonicAnalysis.ur σ).mul]
    exact e ▸ h u _
  · obtain ⟨n, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
    obtain ⟨_, ks⟩ := kunzeStein_holds 𝕜 n ν haar
    refine GeneralLinearForms.KunzeStein.allCoefficients _ ν ks σ.E (σ.ρ.comp (SLn 𝕜 (n + 1)).subtype) (fun x => (σ.cont x).comp continuous_subtype_val)
      (hc.dense.mono fun x hx => Submodule.subset_span fun q hq => ?_) u v p lt
    obtain ⟨c, hc⟩ := h x hx x hx
    have xi := RamanujanSelberg.StandardModuleCoefficientBound.xiL (𝕜 := 𝕜) ⟨RamanujanSelberg.HarishChandraXiIntegrability.kakDecomposition_holds 𝕜, RamanujanSelberg.HarishChandraXiIntegrability.ser 𝕜, RamanujanSelberg.HarishChandraXiIntegrability.sph 𝕜, RamanujanSelberg.HarishChandraXiIntegrability.minorBoundOfSpherical_holds 𝕜, RamanujanSelberg.HarishChandraXiIntegrability.xiI 𝕜, RamanujanSelberg.HarishChandraXiIntegrability.cov 𝕜, RamanujanSelberg.HarishChandraXiIntegrability.lat 𝕜, RamanujanSelberg.HarishChandraXiIntegrability.volumeBoundOfCoveringAndLattice_holds 𝕜, RamanujanSelberg.HarishChandraXiIntegrability.xiIntegrabilityOfKAK_holds 𝕜⟩ (n + 1) ν haar q hq
    refine xi.of_le_mul (c := c) ((co_cont σ x x).comp continuous_subtype_val).aestronglyMeasurable (.of_forall fun s => ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ HarishChandraXi₃ s.1 from integral_nonneg fun k => (LocalHarmonicAnalysis.Lr.F.zero_lt_sphericalFunction _ _).le)]
    exact hc _

theorem s_regular (w : St_weak) (b : St_back) : St_regular := by
  intro 𝕜 _ n pos σ
  obtain ⟨n, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
  have c (x) : Continuous fun s => σ.ρ.comp (SLn 𝕜 (n + 1)).subtype s x := (σ.cont x).comp continuous_subtype_val
  refine ⟨fun h u v ν haar p lt => ?_, fun h => ⟨⟨Measure.haar, inferInstance⟩, fun ν haar => ?_⟩⟩
  · obtain ⟨_, ks⟩ := kunzeStein_holds 𝕜 n ν haar
    exact b _ ν ks σ.E (σ.ρ.comp (SLn 𝕜 (n + 1)).subtype) c (fun f i C a x y => h.2 ν haar f i C a x y) u v p lt
  · obtain ⟨_, ks⟩ := kunzeStein_holds 𝕜 n ν haar
    exact fun f i C a x y => w _ ν ks σ.E (σ.ρ.comp (SLn 𝕜 (n + 1)).subtype) c (fun u v q hq => h u v ν haar q hq) f i C a x y

end MainClauses.ArithmeticGeometry.Infinity
