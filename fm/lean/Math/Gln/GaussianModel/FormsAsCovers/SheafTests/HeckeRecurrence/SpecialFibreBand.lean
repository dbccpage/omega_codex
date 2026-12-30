import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.Defs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace FormsAsCovers.Tests.Hecke
open Real FormsAsCovers.Graph
open scoped ContDiff
variable {τ : ℝ → ℝ} {ℓ σ s z z' : ℝ}

def link (ℓ σ s : ℝ) : ℝ := exp s * (smoothTransition (20 * (s - σ + ℓ / 2)) - smoothTransition (20 * (s - σ - ℓ / 2)))

theorem contDiff_link : ContDiff ℝ ∞ (link ℓ σ) := by unfold link; fun_prop

variable (l : 0.69 ≤ ℓ)
include l

theorem link_nonneg : 0 ≤ link ℓ σ s := mul_nonneg (exp_nonneg _) (sub_nonneg.2 (smoothTransition.monotone (by linarith)))

theorem mem_of_link (h : link ℓ σ s ≠ 0) : s ∈ Set.Ioo (σ - ℓ / 2) (σ + ℓ / 2 + 0.05) := by
  constructor <;> contrapose! h
  · rw [link, smoothTransition.zero_of_nonpos (by linarith), smoothTransition.zero_of_nonpos (by linarith)]; simp
  · rw [link, smoothTransition.one_of_one_le (by linarith), smoothTransition.one_of_one_le (by linarith)]; simp

theorem hasCompactSupport_link : HasCompactSupport (link ℓ σ) :=
  .of_support_subset_isCompact isCompact_Icc fun _ h => Set.Ioo_subset_Icc_self (mem_of_link l h)

variable (h : IsProgression τ ℓ z z')
include h

theorem tsum_link_le (near : |s - σ| ≤ 1 / 4) (pos : 0 < τ s) : ∑' t, τ t * link ℓ σ t ≤ exp (σ + 1) * τ s := by
  obtain ⟨a, k⟩ := h.support
  obtain ⟨_, _⟩ := abs_le.1 near
  rw [tsum_eq_single s fun t ne => by_contra fun o => ne ?_, mul_comm]
  · grw [link, smoothTransition.le_one, ← smoothTransition.nonneg, sub_zero, mul_one]
    gcongr; linarith
  obtain ⟨i, rfl⟩ := (k s).1 pos.ne'
  obtain ⟨j, rfl⟩ := (k t).1 (left_ne_zero_of_mul o)
  obtain ⟨_, _⟩ := mem_of_link l (right_ne_zero_of_mul o)
  have : (j : ℝ) < i + 1 ∧ (i : ℝ) < j + 1 := by constructor <;> nlinarith
  rw [show j = i by norm_cast at this; omega]

theorem tsum_link_mem {I : Set ℝ} (c : Convex ℝ I) (m : ∀ s, τ s ≠ 0 → σ - ℓ / 2 ≤ s → τ s * exp s ∈ I) : ∑' t, τ t * link ℓ σ t ∈ I := by
  obtain ⟨a, k⟩ := h.support
  obtain ⟨i, ⟨x, y⟩, -⟩ := existsUnique_add_zsmul_mem_Ico (a := ℓ) (by linarith) a (σ - ℓ / 2)
  rw [zsmul_eq_mul] at x y
  rw [tsum_eq_sum (s := {a + i * ℓ, a + (i + 1) * ℓ}) fun t ne => by_contra fun o => ne ?_, Finset.sum_pair (ne_of_lt (by linarith))]
  · convert c (m _ ((k _).2 ⟨i, rfl⟩) x) (m (a + (i + 1) * ℓ) ((k _).2 ⟨i + 1, by simp⟩) (by linarith))
      (smoothTransition.nonneg (20 * (a + i * ℓ - σ + ℓ / 2))) (sub_nonneg.2 (smoothTransition.le_one _)) (add_sub_cancel ..) using 1
    rw [link, link, smoothTransition.zero_of_nonpos (x := 20 * (a + i * ℓ - σ - ℓ / 2)) (by linarith),
      smoothTransition.one_of_one_le (x := 20 * (a + (i + 1) * ℓ - σ + ℓ / 2)) (by linarith), smul_eq_mul, smul_eq_mul]
    ring_nf
  obtain ⟨j, rfl⟩ := (k t).1 (left_ne_zero_of_mul o)
  obtain ⟨_, _⟩ := mem_of_link l (right_ne_zero_of_mul o)
  have : (j : ℝ) < i + 2 ∧ (i : ℝ) < j + 1 := by constructor <;> nlinarith
  obtain rfl | rfl : j = i ∨ j = i + 1 := by norm_cast at this; omega
  all_goals simp

theorem le_tsum_link (p : 0 ≤ z) : min (exp (σ - ℓ / 2) * z) z' ≤ ∑' t, τ t * link ℓ σ t :=
  Set.mem_Ici.1 <| tsum_link_mem l h (convex_Ici _) fun s o b => by
    grw [Set.mem_Ici, ← h.le o, b, min_mul_of_nonneg _ _ (exp_nonneg s)]
    simp [exp_neg, mul_comm _ (exp s)]

theorem tsum_link_eq (p : 0 ≤ z) (lt : z' < exp (σ - ℓ / 2) * z) : ∑' t, τ t * link ℓ σ t = z' :=
  Set.mem_singleton_iff.1 <| tsum_link_mem l h (convex_singleton _) fun s o b => by
    grw [b, ← inv_mul_lt_iff₀ (exp_pos s), ← exp_neg] at lt
    rw [← (h.le o).eq_of_not_lt (mt h.eq lt.ne), min_eq_right lt.le]
    simp [exp_neg, mul_comm _ (exp s)]

end FormsAsCovers.Tests.Hecke
