import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.LipschitzKinds
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.FrameIndependence

noncomputable section
namespace RankTwoForms.Heights.Complete.Frames
open GaussianFoundations Component Filter MeasureTheory Set

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Surface K P} (𝓕 : Frames 𝓢)

structure Steady (r η B h C n μ : ℝ) (φ : Level) : Prop where
  mem : n ∈ Icc (1 - η) (1 - h)
  valid : (Kind.far r (8 * C) (n + h) φ).Valid
  vol : 𝓕.vol (.far r (8 * C) (n + h) φ) = μ * r ^ 2
  range : μ ∈ Icc ((1 - η) ^ 2 - ∫ x, φ x ^ 2) 2
  above {τ : Kind} {ζ} : ζ ∈ Icc 0 (η / 4) → τ.Near r (n + h) (n + 2 * h + ζ) C (16 * C) φ → 𝓕.vol τ ≤ (μ + (8 * ζ + 40 * h) / η) * r ^ 2
  below {τ : Kind} {φ'} : Centred B φ' → ∫ x, (φ' x - φ x) ^ 2 < (h / 2) ^ 2 → τ.Near r (n - h / 2) (n + h / 2) (C / 4) (4 * C) φ' →
    τ.Valid ∧ 𝓕.Below τ (.far r (8 * C) (n + h) φ) ∧ (μ - 16 * h / η) * r ^ 2 ≤ 𝓕.vol τ

theorem exists_steady [Counted 𝓢] {η B h C : ℝ} {M : ℕ} (m : 2 ≤ M) (p : 0 < h) (e : η = 4 * M * h) (small : η ≤ 1 / 8) (big : 1 + 2 * B ≤ C) :
    ∀ᶠ r in atTop, ∀ φ, Centred B φ → ∫ x, φ x ^ 2 ≤ 3 / 4 → ∃ j ≤ M + 1, ∃ μ, 𝓕.Steady r η B h (C * 8 ^ j) (1 - η + j * h) μ φ := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ((1 + 2 * B) / (h / 2)), eventually_ge_atTop (2 * (C * 8 ^ (4 * M)) + 4 + 4 * B)] with r r1 large huge φ c var
  have B0 := c.nonneg; have m' : (2 : ℝ) ≤ M := mod_cast m
  have η0 : 0 < η := by rw [e]; positivity
  have hη : 8 * h ≤ η := by nlinarith
  have r0 : 0 < r ^ 2 := by positivity
  rw [div_le_iff₀' (half_pos p)] at large
  have C0 : 0 ≤ C := by linarith
  have mono {i k : ℕ} (l : i ≤ k) : C * 8 ^ i ≤ C * 8 ^ k := by gcongr; norm_num
  have low (i : ℕ) : C ≤ C * 8 ^ i := by simpa using mono i.zero_le
  have steps {i k : ℕ} (l : i ≤ k) : 0 ≤ i * h ∧ i * h ≤ k * h := ⟨by positivity, by gcongr⟩
  let τ (i : ℕ) := Kind.far r (C * 8 ^ i) (1 - η + i * h) φ
  have near (i) : (τ i).Near r _ _ _ _ φ := Kind.near_far ..
  have grid (i) (l : i ≤ 4 * M) : (τ i).Valid ∧ 𝓕.vol (τ i) / r ^ 2 ∈ Icc ((1 - η) ^ 2 - ∫ x, φ x ^ 2) 2 := by
    have ⟨_, top⟩ := steps l; push_cast at top
    have t : (τ i).Near r (1 - η) 1 (1 + B) _ φ := (near i).mono r1 (c := by linarith [low i]) (d := mono l)
    have o : 1 + B ≤ (1 - η) * r := by nlinarith
    exact ⟨t.valid r1 c (by linarith) le_rfl le_rfl, (le_div_iff₀ r0).2 (t.le_vol 𝓕 r1 c (by linarith) le_rfl le_rfl o),
      (div_le_iff₀ r0).2 (t.vol_le 𝓕 r1 c (by linarith) le_rfl le_rfl o huge)⟩
  obtain ⟨j, hj, lip⟩ := exists_lipschitz (M := M) (by omega) fun i l => Icc_subset_Icc_left (by nlinarith) (grid i l).2
  have up (D : ℕ) (l : D ≤ 3 * M) : 𝓕.vol (τ (j + D)) ≤ 𝓕.vol (τ j) + 8 * (D * h) / η * r ^ 2 :=
    ((div_le_iff₀ r0).1 (lip D l)).trans_eq (by rw [e]; field_simp; ring)
  have ⟨j₁, j₂⟩ := steps hj; have Cj := low j
  have eq : Kind.far r (8 * (C * 8 ^ (j + 1))) (1 - η + (j + 1 : ℕ) * h + h) φ = τ (j + 2) := by simp only [τ]; push_cast; congr 1 <;> ring
  have below {σ : Kind} {φ'} (c' : Centred B φ') (d : ∫ x, (φ' x - φ x) ^ 2 < (h / 2) ^ 2)
      (t : σ.Near r (1 - η + (j + 1 : ℕ) * h - h / 2) (1 - η + (j + 1 : ℕ) * h + h / 2) (C * 8 ^ (j + 1) / 4) (4 * (C * 8 ^ (j + 1))) φ') :
      σ.Valid ∧ 𝓕.Below σ (τ (j + 2)) ∧ 𝓕.Below (τ j) σ := by
    refine ⟨t.valid r1 c' ?_ ?_ ?_, .inr (t.exists_add 𝓕 r1 c' (near _) c (half_pos p) ?_ ?_ ?_ large (by simpa only [sub_sq_comm] using d)),
      .inr ((near j).exists_add 𝓕 r1 c t c' (half_pos p) ?_ ?_ ?_ large d)⟩ <;> push_cast [pow_succ] <;> linarith
  have zero : ∫ x, (φ x - φ x) ^ 2 < (h / 2) ^ 2 := by simpa using pow_pos (half_pos p) 2
  have v := (grid j (by omega)).1
  refine ⟨j + 1, by omega, 𝓕.vol (τ (j + 2)) / r ^ 2, by push_cast; constructor <;> linarith, eq ▸ (grid _ (by omega)).1, by rw [eq, div_mul_cancel₀ _ r0.ne'],
    (grid _ (by omega)).2, fun {σ ζ} z t => ?_, fun {σ φ'} c' d t => ?_⟩
  · obtain ⟨v', a, b⟩ := below c zero ((near (j + 1)).mono r1 (c := by linarith [low (j + 1)]) (d := by linarith [low (j + 1)]))
    have d₁ := (div_le_iff₀ p).1 (Nat.le_ceil (ζ / h))
    have d₂ := (lt_div_iff₀ p).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (div_nonneg z.1 p.le)))
    have d₃ : ⌈ζ / h⌉₊ ≤ M := Nat.ceil_le.2 ((div_le_iff₀ p).2 (by linarith [z.2]))
    generalize ⌈ζ / h⌉₊ = D at *
    have far := mono (by omega : j + 4 ≤ j + (4 + D))
    have : 𝓕.vol σ ≤ 𝓕.vol (τ (j + (4 + D))) := by
      have ⟨_, _⟩ := z
      refine Below.vol_le (.inr (t.exists_add 𝓕 r1 c (near _) c (half_pos p) ?_ ?_ ?_ large zero)) (t.valid r1 c ?_ ?_ ?_) <;> push_cast [pow_succ] at far ⊢ <;> linarith
    grw [this, up _ (by omega), b.vol_le v, a.vol_le v', add_mul (_ / _), div_mul_cancel₀ _ r0.ne']
    gcongr; push_cast; linarith
  · obtain ⟨v', a, b⟩ := below c' d t
    refine ⟨v', eq ▸ a, ?_⟩
    rw [sub_mul, div_mul_cancel₀ _ r0.ne']; linear_combination up 2 (by omega) + b.vol_le v

end RankTwoForms.Heights.Complete.Frames
