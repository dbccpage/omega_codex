import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Defs
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Entropy.AlgebraicFamilyApproximation
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Galois.FiltrationStepCode

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {𝓠 : Filter ℕ} {ε : ℝ} {Γ : ℕ → Type} [∀ n, Group (Γ n)]
  [∀ n, Fintype (Γ n)] [∀ n, SheetGroup (Γ n)] {law : ∀ n, Cover.FrobeniusLaw (Γ n)} {W : ∀ n, Cover.Places P (law n)}
  {x : ∀ n, Γ n → ℝ → RealFiltration G.Sub}

open Galois
open scoped NNReal

theorem IsFineSeq.isTwisted_code (fine : IsFineSeq ⊤ 𝓠 W x) (family : ∀ n γ, IsFamily (x n γ)) {Z : ℕ → ℕ → G.Sub} {s : ℕ → ℝ}
    (cells : ∀ n, IsCells (n + 1) (Z n)) (long : ∀ n, 1 ≤ (n + 1 : ℕ) * s n) (R : ℝ) (hε : 0 < ε) :
    ∃ Q ∈ 𝓠, ∀ᶠ n in atTop, IsTwisted (W n) Q ε fun γ u => code (n + 1) (Z n) (s n) R (x n γ u) := by
  obtain ⟨r, rfl⟩ : ∃ r, ε = 8 * r := ⟨ε / 8, by ring⟩
  have pos : 0 < r := by linarith
  refine (fine.defect_le (r ^ 4) (by positivity)).imp fun Q h => ⟨h.1, ?_⟩
  filter_upwards [h.2, fine.dist_le √(r * r ^ 2) (by positivity), tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const pos]
    with n ⟨θ, hθ, small⟩ cont late
  replace late : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ r := by simpa using late
  refine ⟨fun γ => ?_, r * θ, by positivity, small.mono fun p small mem good γ u _ => ?_⟩
  · obtain ⟨ρ, hρ, cont⟩ := cont γ
    obtain ⟨k, height⟩ := (family n γ).height
    exact .of_bounds (k := (n + 1 : ℕ) / r * k) (N := 0) hρ hρ <| height.mono fun u height =>
      ⟨fun v hv => (cells n).dist_code_le (long n) pos late (cont u v hv),
        ((cells n).nearHeight_code (long n) pos late height).mono le_rfl (mul_assoc ..).ge, by simp⟩
  · simp only [mul_assoc r, mul_smul r]
    refine (Finset.sum_le_sum fun g _ =>
      (cells n).gap_code_le (long n) pos late (smul_nonneg (by positivity) (place_nonneg (W n) p g)) _ _).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div, sum_size_places _ good]
    grw [eventually_top.1 (small mem good.1 γ) u]
    exact le_of_eq (by field_simp; ring)

theorem IsFineSeq.exists_algebraic [IsThick 𝓠] (base : G.HasBaseCurve P) (marks : ∀ n, G.HasMarks (W n) (Ici 0))
    (split : ∀ n, ∀ᶠ p in 𝓠, (law n).measure p {1}ᶜ = 0) (family : ∀ n γ, IsFamily (x n γ)) (fine : IsFineSeq ⊤ 𝓠 W x)
    (hε : 0 < ε) : ∀ᶠ n in atTop, ∃ γ s c N, ∃ A : ℕ → ℝ → G.Sub, (∀ k, Algebraic P atTop 𝓠 (A k)) ∧
      ∀ᶠ u in atTop, dist (gridFilt s c N (A · u)) (G.tensor.inl (x n γ u)) ≤ ε := by
  obtain ⟨R₀, tails⟩ := fine.sq (ε / 4) (by positivity)
  obtain ⟨R, le, one⟩ : ∃ R : ℝ≥0, R₀ ≤ R ∧ (1 : ℝ) ≤ R := ⟨R₀ + 1, le_self_add, by simp⟩
  obtain ⟨r, hr, small⟩ := exists_pos_mul_lt hε (16 * R)
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ≥0, ∀ n, (s n : ℝ) = 2 * R * (1 / (n + 1)) := ⟨fun n => 2 * R * (1 / (n + 1)), fun _ => by simp⟩
  have eq (n : ℕ) : ((n + 1 : ℕ) : ℝ) * s n = 2 * R := by rw [hs]; push_cast; field_simp
  choose Z cells using fun n : ℕ => exists_isCells G n.succ_pos
  filter_upwards [tails, exists_algebraic_of_isTwisted base marks split
      (fun _ => fine.isTwisted_code (s := fun n => s n) family cells (fun n => by linarith [eq n]) R) (by positivity : 0 < r ^ 2 / 10 ^ 5),
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * (R : ℝ))).eventually_le_const (u := ε / 4) (by simpa)]
    with n tails ⟨γ, B, hB, near⟩ mesh
  obtain ⟨η, hη, few⟩ := exists_pos_mul_lt (pow_pos hr 2) (520 * (Finset.range (n + 1)).card)
  obtain ⟨A, hA, mean⟩ := exists_coefficients (Z := fun k _ => Z n k) hη hB
    (fun k => ⟨_, (Algebraic.const ((cells n).degGE k)).left, by simp [hη.le]⟩) (.range (n + 1))
  refine ⟨γ, s n, -R, n + 1, A, hA, ?_⟩
  filter_upwards [near, mean] with u near mean
  refine ((cells n).dist_inl_le (NNReal.coe_pos.1 (by rw [hs]; positivity)) (eq n) hr ((mean _).trans ?_)).trans ?_
  · rw [code] at near
    rw [(cells n).overlap_eq]
    linarith [pow_pos hr 2]
  · linarith [hs n, dist_truncate_le_two_mul le (x n γ u), eventually_top.1 (tails γ) u]

end FontaineMazurTheory.Monodromy
