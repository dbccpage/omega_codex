import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.HardFlag
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.FlagOnMixture
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.LovaszExtension.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.LovaszExtension.SignMatrixCode
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.Scalars.Main
namespace SteinbergRankThree.Isogeny.GaussianMixingBounds
open GaussianFoundations Sheaf Filter Fintype
open scoped UpperHalfPlane Topology

namespace Placing.MeanPreservingPlacing
variable {K : Lin} [Ranked K] [Scalars K] [Complete K] {τ : Bool → ℍ} {A : Type} [Fintype A] [Nonempty A] {b Λ D : ℕ}
  {ω : A → Matrix (Fin b) (Fin b) ℤ} {π : Placing K τ ω Λ D} {y : GaussianFoundations.Flag (K.Sub A)} {a z : ℝ} (P : π.MeanPreservingPlacing z y) (p : 0 < a)
include p

theorem mixed_univ : P.mixed a .univ = 0 := P.mixed_eq_zero p (by rw [← Set.compl_empty, P.isWidth.compl, P.isWidth.empty])

theorem le_mixed (q : 0 < b) (S) : P.lag 0 S * √b / a - Flag.d2 y (y.map (signMap S)) ^ 2 / card A * b / a ^ 2 ≤ P.mixed (a / √b) S := by
  grw [P.mixed_eq, P.meanSignExcess_le_sq_div (a := a / √b) (by positivity), ← (by norm_num : (1 : ℝ) ≤ 4)]
  refine le_of_eq ?_; field_simp; linear_combination Flag.d2 y (y.map (signMap S)) ^ 2 * Real.sq_sqrt b.cast_nonneg

theorem exists_chain : ∃ c : Chain K π.V, (∀ ε > (0 : ℝ), c.Tempered ∧ c.σ (ε • z • 1) ≤ ε * (1 + 2 * a)) ∧
    ∫ s, lovasz (P.mixed a) (charge ω s) ∂gauss _ ≤ ∫ s, lovasz (overlap c) (charge (ω ·.2) s) ∂gauss _ := by
  classical
  obtain ⟨w, law⟩ := exists_weights ω
  obtain ⟨c, cold, m⟩ := P.cools.exists_chain (P.old.map _) P.new p w (Prod.snd ⁻¹' ·)
  rw [law _ (P.mixed_eq_zero p P.isWidth.empty) (P.mixed_univ p)]
  exact ⟨c, cold, m.trans (law (fun S => overlap c (Prod.snd ⁻¹' S)) (by simp) (by simp)).ge⟩

end Placing.MeanPreservingPlacing

theorem exists_scale {R : ℝ} {b : ℕ} (h : 1 ≤ R) (l : 2 * R ≤ √b) :
    ∃ Λ : ℕ, 0 < Λ ∧ Λ ≤ b ∧ R ≤ b ∧ R * √b ≤ Λ ∧ (Λ ^ 2 + b) * √b ≤ 4 * R * Λ * b := by
  have sq := Real.sq_sqrt b.cast_nonneg
  generalize √b = s at *
  obtain ⟨Λ, lo, hi⟩ : ∃ Λ : ℕ, R * s ≤ Λ ∧ Λ ≤ 2 * R * s := ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by nlinarith)).le.trans (by nlinarith)⟩
  have p : 0 < s := by linarith
  have k : s ≤ Λ := by nlinarith
  use Λ; rify; rw [← sq]
  exact ⟨by linarith, by nlinarith, by nlinarith, lo, by linear_combination s * (s + Λ) * k + 2 * s * Λ * hi⟩

theorem exists_gaussianMixingBounds {K L : Lin} [Tensor K] [Ranked L] [Complete L] [Scalars L] (h : Maass.HardSubspace₂.Separating (⊤ : Class K))
    (two : ∀ v : K.M, v + v = 0 → v = 0) (e : Emb K L) (τ : Bool → ℍ) : ∃ β > 0, ∃ C, ∀ ε > 0, ∃ (b : ℕ) (ι : Type) (_ : Fintype ι) (_ : Nonempty ι)
      (V : ι → Twist τ (Fin b ⊕ Fin b)), ∃ c r, (chains L V).GaussianMixingBounds c r β C ε := by
  obtain ⟨γ, γ0, B, flag⟩ := exists_flag h two e
  obtain ⟨κ, κ0, W, W0, C, C0, ask⟩ := exists_questions (half_pos γ0) B
  obtain ⟨D, place⟩ := exists_placing L τ
  obtain ⟨M, moments⟩ := exists_moments L τ
  refine ⟨κ / 2, by positivity, M, fun ε ε0 => ?_⟩
  obtain ⟨R, moments⟩ := moments κ κ0 ε ε0
  let R' := max R 1
  let H := 3 * R' * D / ε
  obtain ⟨η, small, η0⟩ : ∃ η : ℝ, D * η ^ 2 + 4 * H * η / (γ / 8) + 2 * (γ / 8) < γ / 2 ∧ 0 < η :=
    (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp; linarith)).filter_mono (nhdsWithin_le_nhds (a := 0) (s := Set.Ioi 0))
      |>.and self_mem_nhdsWithin |>.exists
  obtain ⟨b, ⟨A, _, _, size, flag⟩, ⟨ask, code⟩, b2, big⟩ := ((flag C C0 D (η ^ 2) (by positivity)).and_eventually ((ask.and exists_code).and
    ((eventually_ge_atTop 2).and ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (max W (2 * R')))))).exists
  obtain ⟨lW, lR⟩ : W ≤ √b ∧ 2 * R' ≤ √b := max_le_iff.1 big
  obtain ⟨Λ, Λ0, le, Rb, lo, hi⟩ := exists_scale (le_max_right R 1) lR
  obtain ⟨ω, code, gram⟩ := code A size
  obtain ⟨I, _, _, Q, few, ask⟩ := ask A ω code
  obtain ⟨π⟩ := place ω code.sq b2 Λ0 le
  obtain ⟨y, s, ⟨S, wide⟩, smooth, v, lv, int⟩ := flag Q few π.card_le π.inverse π.comm
  have z0 : 0 < 3 / (4 * Λ * b * ε) := by positivity
  obtain ⟨P⟩ := π.exists_meanPreservingPlacing z0 s
  have a0 : 0 < W / √b := by positivity
  have l := P.div_card_le_lag_zero_add (H := H) (δ := γ / 8) int lv η0 (by positivity) z0 (by
    grw [mul_assoc (D : ℝ), hi]; exact le_of_eq (by simp only [H, R']; field)) S
  have mixes := ask (P.lag 0) (fun S => Flag.d2 y (y.map (signMap S)) ^ 2 / card A) (P.mixed (W / √b)) P.isWidth
    ⟨S, by linarith [(le_div_iff₀ (by positivity)).2 wide]⟩ P.lag_zero_le_share (fun S => ⟨by positivity, by simp only [signMap_compl]⟩) P.lag_zero_sq_le
    (by rwa [← Finset.expect_div, div_le_iff₀ (by positivity)]) (P.mixed_eq_zero a0 P.isWidth.empty) (P.mixed_univ a0) (P.mixed_nonneg a0)
    (P.mixed_le a0) (P.le_mixed W0 (two_pos.trans_le b2))
  obtain ⟨c, cold, m⟩ := P.exists_chain a0
  obtain ⟨t, cold⟩ := cold (ε / 3) (by positivity)
  rw [smul_smul, show ε / 3 * (3 / (4 * Λ * b * ε)) = (4 * Λ * b : ℝ)⁻¹ by field] at cold
  have k := moments (b := b) (Λ := Λ) ((le_max_left R 1).trans Rb) ((mul_le_mul_of_nonneg_right (le_max_left R 1) (Real.sqrt_nonneg _)).trans lo)
    (ι := π.E × A) (ω := fun a => ω a.2) (V := π.V) (fun a => code.sq a.2) (fun a => gram a.2) π.spells c t
    (by linear_combination cold + 2 * ε / 3 * (div_le_one (W0.trans_le lW)).2 lW) (mixes.trans m)
  exact ⟨b, π.E × A, inferInstance, inferInstance, π.V, _, k⟩
