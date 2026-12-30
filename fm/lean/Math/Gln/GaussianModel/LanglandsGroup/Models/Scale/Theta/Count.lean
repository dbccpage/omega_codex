import Gln.GaussianModel.Foundations.Theta.CountLimit
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.CongruentBoxes

noncomputable section
open GaussianFoundations GaussianFoundations.Theta
namespace LanglandsGroupTheory.AnyScale
open Filter Topology MeasureTheory
open Ideles hiding Class
variable {K : Type} [Field K] [NumberField K]

variable [PrimeFacts K]

variable {L : Lin} [World L] [Reductions L] {𝓜 : LargeMatrices K L} [Lines 𝓜] {C ε : ℝ} {g k : ℕ} (T : Test 𝓜) (B : Bubbles 𝓜 C)
include B

theorem Test.count_near (m : 0 < g * k) (e : 0 < ε) : ∃ b > 0, ∀ x x', inorm x ≤ b → inorm x' ≤ b → T.count g k x ≤ T.count g k x' + ε := by
  have c := B.one_le
  obtain ⟨b₁, p1, F⟩ := exists_fits 𝓜 (h := ε / 3 / C) (by positivity)
  obtain ⟨V, v, -, H⟩ := T.exists_near (ε := ε / 3) (by positivity)
  obtain ⟨b, b0, H⟩ := eventually_fine.1 (H.and (tendsto_inorm.eventually_le_const (div_pos p1 (Real.exp_pos 1))))
  have : Nonempty {x : Idele K // inorm x ≤ b} := ⟨realIdele K (-Real.log b), by simp [Real.exp_log b0]⟩
  obtain ⟨⟨x₀, l0⟩, low⟩ := exists_lt_of_ciInf_lt
    (lt_add_of_pos_right (⨅ x : {x : Idele K // inorm x ≤ b}, T.count g k x) (by positivity : 0 < ε / 3))
  obtain ⟨b₂, p2, P⟩ := eventually_fine.1 (exists_prime v (F T) x₀)
  refine ⟨min b b₂, lt_min b0 p2, fun x x' l l' => ?_⟩
  obtain ⟨p, F, v, s⟩ := P x (le_min_iff.1 l).2
  have h1 := count_prime B (F _ (s.trans ((le_div_iff₀' (Real.exp_pos 1)).1 (H x₀ l0).2))) m 1
  rw [pow_one, div_mul_cancel, mul_div_cancel₀ _ (by positivity)] at h1
  have h2 : T.count g k (x / primeIdele p) ≤ 1 * T.count g k x₀ + ε / 3 :=
    mean_le_affine (T.integrable _ (·.count g k)) (T.integrable _ (·.count g k)) _ _ fun z m => by
      rw [one_mul]; exact ((H x₀ l0).1 _ v z m).2 g k
  have h3 := ciInf_le (f := fun x : {x : Idele K // inorm x ≤ b} => T.count g k x)
    ⟨0, Set.forall_mem_range.2 fun x => integral_nonneg fun z => Line.count_nonneg ..⟩ ⟨x', (le_min_iff.1 l').1⟩
  linarith

theorem Test.congruent : ∃ C', ∀ g : ℕ, 0 < g → ∃ S ∈ cofinite, ∀ m > 0, g ∣ m → ∀ᶠ x in fine K, ∀ p ∈ S, ∀ j : ℕ, ∀ h ≥ (g : ℝ)⁻¹,
    meanDist ((h * m / inorm x * Real.log (pnorm p)) • 𝓜.div (some p)) (T.val m (x * primeIdele p ^ j)) (T.val m x) ≤ C' * h := by
  obtain ⟨C', -, H⟩ := exists_congruent B
  refine ⟨C', fun g g0 => ?_⟩
  obtain ⟨b, b0, H⟩ := H g g0
  refine ⟨_, H T, ?_⟩
  rintro _ m ⟨k, rfl⟩
  obtain ⟨b', b1, near⟩ := T.count_near B m (ε := (g : ℝ)⁻¹ ^ 2) (by positivity)
  filter_upwards [tendsto_inorm.eventually_le_const b0, tendsto_inorm.eventually_le_const b1] with x l l' p H j
  exact H k (Nat.pos_of_mul_pos_left m) x l j (near _ _ l' ((inorm_mul_prime x p j).trans l'))

end LanglandsGroupTheory.AnyScale
