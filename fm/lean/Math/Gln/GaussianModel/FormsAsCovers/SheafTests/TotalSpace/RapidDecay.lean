import Gln.GaussianModel.FormsAsCovers.Boundary.GoodPrimes.SheafNorms
import Gln.GaussianModel.FormsAsCovers.Period.Shtukas

namespace FormsAsCovers.Tests.Box
open Grand Grand.Entry Grand.Limit FormsAsCovers.Boundary.Good Set Real Filter Topology
open FormsAsCovers.Period (total)

variable {n : ℕ} {P P' : Type} [Divisors P] {c : P → Chain n} {f : P' → P} {𝒱 : PointedCone ℝ (P' → ℝ)} {h : P → ℝ}

theorem rapid_on (U : FormsAsCovers.Boundary.HasUnits c) (v : IsBase 𝒱 fun p => c (f p)) (d : ∃ H, Dominates H h) (on : OnBoundary 𝒱 (fun p => c (f p)) (h ∘ f)) {b : ℝ} (hb : 1 < b) :
    ∃ S : Set (P → ℝ), S.Countable ∧ S ⊆ (total P).Div ∧ ∀ᶠ T in (total P).rich, ∀ t : ℤ → T.Ob → ℝ, (norms T fun _ => True).FarTestRecurrence t →
      (∃ a ≥ 1, ∀ k : ℕ, ∃ C ≥ 0, ∀ j (J : ℕ), ∀ D ∈ S, (∃ V ∈ 𝒱, ∀ p, InTube (c (f p)) (b ^ j / b ^ J) (b ^ (-j) / b ^ J) → D (f p) ≤ V p) →
        (norms T fun _ => True).le D (t j) (C * a ^ j.natAbs / (b ^ J) ^ k)) → ∀ j, (norms T fun _ => True).Rapid b h majorant (t j) := by
  have hY (u : P → ℝ) (h : IsConvex u) : u ∘ id ∈ (total P).Convex := h
  obtain ⟨K, split⟩ := exists_split U v d on 5
  choose E split using fun k => ((tendsto_pow_atTop_atTop_of_one_lt hb).eventually (split k)).choice
  refine ⟨(range fun x : ℕ × ℕ × Fin 3 => E x.1 x.2.1 x.2.2) ∩ (total P).Div, (countable_range _).mono inter_subset_left, inter_subset_right, ?_⟩
  filter_upwards [eventually_countable_forall.2 fun k => eventually_cut.{1} hY (E := E k) (one_le_pow₀ (n := K) hb.le)
    ((split k).mono fun J h i => ⟨h.1.nonneg i, pow_right_comm b J K ▸ h.2 i⟩)] with T cut t ⟨g, ne, recurs⟩ ⟨a, ha, decays⟩ j k
  obtain ⟨A, cut⟩ := cut k _ _ (cuts_top T)
  generalize (norms T fun _ => True) = ν at *
  obtain ⟨G, hG, grows⟩ := ν.exists_growth ne
  have pos : 0 < b := by positivity
  obtain ⟨l, small⟩ := exists_absorb hb (A := (2 * b ^ K) ^ T.C * (G ^ 4 * a ^ 4)) (by positivity) k
  obtain ⟨C, hC, sees⟩ := decays (l + 1)
  filter_upwards [split k, cut, small (A * C), eventually_ge_atTop (g.natDegree + j.natAbs)] with J ⟨split, dom⟩ cut small far
  refine ν.mono (cut _ (C * (G ^ 4 * a ^ 4) ^ J / (b ^ J) ^ (l + 1)) (by positivity) fun e => ?_) (fun p => by simpa using split.le p)
    (le_trans (le_of_eq (by rw [mul_pow _ (G ^ 4 * a ^ 4)]; ring)) small)
  have quot (i : ℤ) : b ^ i / b ^ J = b ^ (i - J) := by rw [zpow_sub₀ pos.ne', zpow_natCast]
  have long {i : ℤ} (l : 2 * J ≤ i) : b ^ J ≤ b ^ i / b ^ J := by rw [quot, ← zpow_natCast]; exact zpow_le_zpow_right₀ hb.le (by omega)
  have range {i : ℤ} (l : i.natAbs ≤ 4 * J) : b ^ i / b ^ J ∈ Icc ((b ^ J) ^ 5)⁻¹ ((b ^ J) ^ 5) := by
    rw [quot, ← pow_mul, ← zpow_natCast, ← zpow_neg]
    constructor <;> exact zpow_le_zpow_right₀ hb.le (by omega)
  suffices ∃ i₀ : ℤ, i₀.natAbs = 3 * J ∧ ∀ i ∈ Icc i₀ (i₀ + g.natDegree), ∃ V ∈ 𝒱, ∀ p, InTube (c (f p)) (b ^ i / b ^ J) (b ^ (-i) / b ^ J) → E k J e (f p) ≤ V p by
    obtain ⟨i₀, abs, misses⟩ := this
    refine ν.mono (grows _ t (recurs _) i₀ (C * a ^ (4 * J) / (b ^ J) ^ (l + 1)) (by positivity) (fun i m => ?_) (4 * J) j
      ⟨by omega, by omega⟩) le_rfl (le_of_eq (by ring))
    exact ν.mono (sees i J _ ⟨⟨(k, J, e), rfl⟩, (dominates hY (dom e).2.choose_spec.2).div⟩ (misses i m)) le_rfl (by gcongr; grind)
  fin_cases e
  · exact ⟨3 * J, by omega, fun i m => split.first.misses v.first (long (by grind)) (by positivity)⟩
  · refine ⟨-(3 * J), by omega, fun i m => ?_⟩
    exact (split.second.misses v.second (long (i := -i) (by grind)) (by positivity)).imp fun V h => ⟨h.1, fun p k => h.2 p k.mirror⟩
  · exact ⟨3 * J, by omega, fun i m => split.rest _ (range (by grind)) _ (range (by grind))⟩

end FormsAsCovers.Tests.Box
