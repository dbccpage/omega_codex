import Gln.GaussianModel.RankTwo.Heights.Poles.PartialFractions
import Gln.GaussianModel.RankTwo.Heights.Basic

noncomputable section
namespace RankTwoForms.Heights.Poles
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Set
open Fractions hiding pow_unit

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} (𝒮 : Sizes S j)
  {F X : Sys (Fun E)} {κ μ ν R ε H Λ : ℝ}

@[simps] def cost : Cost (𝒮.neutral.image (Fun.const E)) (surface S j).const where
  le c X := ∃ R, 𝒮.BothSizesLeCost c R ∧ Fun.const E R = X
  mem := by rintro _ _ ⟨_, -, rfl⟩; simp
  perm g := by rintro ⟨R, c, rfl⟩; exact ⟨_, c.perm g, by simp⟩
  sup := by rintro _ _ _ _ ⟨_, c, rfl⟩ ⟨_, d, rfl⟩; exact ⟨_, c.sup d, by simp⟩
  inf := by
    rintro _ T _ _ ⟨R, c, rfl⟩ ⟨G, g, rfl⟩ r o
    exact ⟨R ⊓ G, by simpa [mul_comm] using c.inf_pow_neutral (T := T) g (by simpa using r) (by simpa using o), by simp⟩

variable (S j) in
def Flat (X : Sys (Fun E)) (κ μ R ε : ℝ) : Prop := ∀ Λ, μ ≤ Λ → Λ ≤ R → X.hull (surface S j).const (Λ * κ) ∈ Icc ((μ - ε) * κ) ((μ + ε) * κ)

variable {𝒮} in
theorem Flat.hull_partialFractions (f : Flat S j X κ μ R ε) (h : ∀ i, 𝒮.HasSize i H X) (lo : μ ≤ ν) (one : 1 ≤ ν) (hi : 4 * ν ≤ R) (p : 0 < κ) (l : 0 ≤ Λ) :
    (cost 𝒮).Hull X (Λ * κ) (18 * ν * H * κ) ((μ + ε + 2 * Λ * ε) * κ) := by
  obtain ⟨N, A, -, -, -, -, -, rfl⟩ := (h 0).exists_off countable_empty
  simp only [Sizes.hasSize_sys, forall_and, forall_const] at h
  obtain ⟨n, -, r, h⟩ := h
  obtain ⟨L, ⟨a, b⟩, J, -, m, -, c⟩ := Sizes.exists_minimiser (Λ := 2 * ν * κ) n h (by positivity)
  have x := (f ν lo (by linarith)).1
  have y := (f (4 * ν) (by linarith) hi).2
  rw [Sys.hull_sys] at x y
  rw [le_div_iff₀ r] at x
  replace y := (unnormalisedHull_mono m.nonneg (by linarith) le_rfl le_rfl).trans ((div_le_iff₀ r).1 y)
  have z := exc_nonneg (Fun.const E J) A
  have s : exc (Fun.const E J) A * κ ≤ 2 * ε * exc (Fun.const E N) A * κ := by
    linear_combination x + y + m.tangent (Λ' := ν * κ) (by positivity) + exc (Fun.const E J) A * a + exc (Fun.const E J) A * κ * one
  refine Cost.hull_sys.2 ⟨_, m.le, ⟨J, fun i => (c i).mono (by linarith), rfl⟩, ?_⟩
  linear_combination y - m.eq + Λ * s + mul_nonneg m.nonneg z

def Grows {Ω : Lin} [Tensor Ω] (k : SubField Ω) (F M : Sys Ω) (κ g R ε : ℝ) : Prop := ∀ Λ, 2 * g ≤ Λ → Λ ≤ R → ∀ Y : Sys Ω, Y.Over k ⊤ →
  Sys.Covers k 0 Y M → Y.hull k (Λ * κ / 2) + (g - ε) * κ ≤ (Y * F).hull k (Λ * κ)

def HasLinearRelationBound (F : Sys (Fun E)) (n : ℕ) (B : Sys (Fun E)) : Prop := ∀ ⦃M κ μ g ν R ε H⦄, Flat S j M κ μ R ε → Flat S j (M * F) κ (μ + g) R ε →
  (∀ i, 𝒮.HasSize i H M) → (∀ i, 𝒮.HasSize i H F) → 0 < κ → 0 ≤ g → 0 ≤ ε → μ + g ≤ ν → 1 ≤ ν → 4 * ν ≤ R →
    ∃ c ≤ 54 * n * ν * H * κ, ∃ d ≤ (μ + n * g + 7 * n * R * ε) * κ, (cost 𝒮).Hull (B * M) (R * κ) c d

theorem neutral_le : 𝒮.neutral.image (Fun.const E) ≤ (surface S j).const := by rintro _ _ _ ⟨_, -, rfl⟩; simp

theorem exists_poles (f : 𝒮.HasSize 0 H F) (e : 0 < ε) {n : ℕ} (n0 : 1 ≤ (n : ℝ)) :
    ∃ B, Gen (𝒮.neutral.image (Fun.const E)) B (F ^ n) ∧ HasLinearRelationBound 𝒮 F n B ∧ ∀ M (κ μ g R : ℝ), M.Over (surface S j).const ⊤ → 0 < κ → 0 ≤ μ → 0 ≤ g →
      4 * (μ + n * g) ≤ R → Flat S j M κ μ R (ε * R) → Flat S j (F ^ n * M) κ (μ + n * g) R (ε * R) → Grows (surface S j).const F M κ g R (ε * R) →
        (μ + n * g - 17 * n * ε * R) * κ ≤ (B * M).hull (surface S j).const ((μ + n * g) * κ) := by
  have up := neutral_le 𝒮
  obtain ⟨-, B, -, -, b, h⟩ := exists_fractions (cost 𝒮) (surface_const S j ▸ (Fun.const E).rich_range) (𝒮.neutral_isRich.image _) up f.over.top
    (𝒮.surface_field_le_neutral_image f.over.kernel) e n
  refine ⟨B, b, fun M κ μ g ν R ε H fm ff s f p g0 e lo o hi => ?_, fun M κ μ g R m p u g0 le fm fn grow => ?_⟩
  swap
  · have : g ≤ n * g := le_mul_of_one_le_left g0 n0
    have ⟨x, _⟩ := fn _ le_rfl (by linarith)
    have ⟨y, _⟩ := fn (2 * (μ + n * g)) (by linarith) (by linarith)
    have ⟨_, z⟩ := fn _ (by linarith) le
    have a := (h M (4 * (μ + n * g) * κ) m (by positivity)).2 _ (4 * ε * R * κ)
      (by rw [tail, show 4 * (μ + n * g) * κ / 2 = 2 * (μ + n * g) * κ by ring]; linarith) (grow _ (by linarith) le)
    have ⟨_, r, o⟩ := gen_iff.1 b
    have t := div_le_div_of_nonneg_right (((b.isSub up).mul_right m.source).unnormalisedHull_sub_le (Λ := (μ + n * g) * κ) (Λ' := 4 * (μ + n * g) * κ)
      ((o.mono up le_rfl).mul m).source (by positivity) (by gcongr; linarith)) (B * M).rank_nonneg
    nth_rw 2 [show (B * M).rank = (F ^ n * M).rank by simp only [Sys.rank_mul, r]] at t
    simp only [sub_div, ← Sys.hull_eq_div] at t
    have : 0 ≤ R := le.trans' (by positivity)
    linear_combination a + t + x + z + (fm _ (by linarith) le).1 + n * κ * ε * le + 3 * ε * R * κ * n0
  have one : 1 ≤ R := by linarith
  have m := (s 0).isOver.top
  have := (s 0).nonneg
  refine ⟨_, ?_, _, ?_, (h M (R * κ) m (by positivity)).1 _ _ _ _ (fm.hull_partialFractions s (by linarith) o hi p (by positivity))
    (ff.hull_partialFractions (fun i => (s i).mul (f i)) lo o hi p (by positivity))⟩
  · linear_combination 18 * ν * H * κ * n0
  · linear_combination (n : ℝ) * (fm R (by linarith) le_rfl).1 + (1 + 2 * n) * ε * κ * one + 3 * R * ε * κ * n0

end RankTwoForms.Heights.Poles
