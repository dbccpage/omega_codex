import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.FixedScale
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.FirstAveraging.FlowInvariance

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Second

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply unshared HasConsts moveConsts berth relationSites spare)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

set_option maxHeartbeats 800000

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup L n}

theorem blursTwice_of (once : FirstSmoothing c) (moved : GradesMoved c) (stencils : HasNearSpanningEquations c) (thick : c.IsThick) : DoubleSmoothing c := by
  obtain ⟨A, big, h⟩ := twice_scaled once moved stencils thick
  clear once moved stencils
  refine ⟨A, 2, fun 𝓓 τ u ε β K ne range pu pε near => ?_⟩
  obtain ⟨ζ, pζ, one, tiny⟩ : ∃ ζ > (0 : ℝ), ζ ≤ 1 ∧ (21 * 𝓓.card + ε) * ζ ≤ ε :=
    ((eventually_le_nhds one_pos).and (((continuous_const_mul _).tendsto 0).eventually_le_const (by simpa))).exists_gt
  obtain ⟨k₀, h⟩ := h ζ pζ
  obtain ⟨b, pb, room, narrow, flat⟩ : ∃ b > (0 : ℚ), (∀ t ∈ 𝓓, k₀ * b ≤ t ∧ 8 * b ≤ t ∧ t + 8 * b ≤ τ) ∧ 7 * b ≤ u ∧ |K| * (7 * b) + b ≤ ζ := Eventually.exists_gt <| by
    clear h
    have := Rat.continuous_coe_real
    refine .and (𝓓.eventually_all.2 fun t m => have ⟨_, _⟩ := range t m; .and ?_ (.and ?_ ?_)) (.and ?_ ?_) <;> exact (Continuous.tendsto (by fun_prop) _).eventually_le_const (by simpa)
  have top : 8 * b ≤ τ := ne.elim fun t m => by linarith only [(range t m).1, (room t m).2.2]
  have full := div_mul_cancel₀ τ pb.ne'
  obtain ⟨w₀, pw₀, h⟩ := h (τ / b - 8) (sub_nonneg.2 ((le_div_iff₀ pb).2 top)) β near b pb 𝓓 ne (fun t m => ⟨(room t m).1, by linarith only [full, (room t m).2.2]⟩) τ
    (by linarith only [full, pb])
  obtain ⟨w, pw, w₁, w₂⟩ : ∃ w > (0 : ℚ), w ≤ b ∧ w ≤ w₀ := ⟨_, lt_min pb pw₀, inf_le_left, inf_le_right⟩
  refine ⟨w, pw, ?_⟩
  filter_upwards [self_mem_nhdsWithin, h] with v (pv : 0 < v) ⟨s, ps, h⟩ δ₁ pδ₁
  obtain ⟨σ, f, rfl⟩ := exists_isFlow c ps
  have pS : (0 : ℝ) < σ.c ^ (2 * frank n - 2) := by positivity
  obtain ⟨F, sub, fin, low, δ, pδ, ν, pν, r, pr, h⟩ := h _ (mul_pos pS pδ₁)
  have down {t τ} (m : t ∈ Ioc 0 (τ * σ.c)) : t / σ.c ∈ Ioc 0 τ := ⟨div_pos m.1 ps, (div_le_iff₀ ps).2 m.2⟩
  refine ⟨(fun l => ⟨l.src / σ.c, l.tgt / σ.c, σ.hom l.val⟩) '' F, letters_flow σ sub, fin.image _, forall_mem_image.2 fun l m => (low l m).imp down down,
    _, div_pos pδ pS, ν * σ.c ^ (2 * frank n - 2), by positivity, r, pr, fun a ma m₀ k => ?_⟩
  obtain ⟨η, pη, h⟩ := h (a * σ.c) ⟨mul_nonneg ma.1 ps.le, by grw [ma.2]⟩ m₀ k
  refine ⟨min η (η / σ.c), by positivity, fun Λ _ G J good => ?_⟩
  have slow (j) := f.slow (good j).1
  obtain ⟨P, blur, src, link⟩ := h G (J.pull σ) (fun j => (slow j).mono (by linear_combination σ.c * w₂) le_rfl) fun j => by
    refine f.capped (slow j) ma.1 ?_ (by positivity)
    simp only [mul_div_cancel_right₀ _ ps.ne']
    exact ⟨fun t m => ((good j).2.even t ⟨w₂.trans m.1, m.2⟩).1, fun t m => ((good j).2.edge t ⟨w₂.trans m.1, m.2⟩).trans ((Rat.cast_le.2 w₂).trans (mul_one _).ge)⟩
  replace blur (j) := f.blur (slow j) ma.1 (blur j)
  refine ⟨fun j => (P j).flow σ, fun j => ⟨(blur j).fits u pu.le, forall_mem_image.2 (src j), fun _ bracket _ => (blur j).test (good j).1 ma.1 (good j).2
    (fun t m => by constructor <;> linarith only [(room t m).2.1, (room t m).2.2, w₁, pb]) (by grw [w₁, flat]) ⟨pζ.le, one⟩ tiny pr.le narrow bracket⟩, fun links ρ taut => ?_⟩
  rw [Rat.cast_mul, Rat.cast_pow] at links
  have := link (First.mixes_flow f.flows (J := J) links (f.theta a) fun p m => ⟨p, m, rfl⟩) (u * σ.c) (mul_pos pu ps).le
    (fun P => σ.c ^ (2 * frank n - 2) * ρ (P.flow σ)) (f.flows.taut (M := J.side true) (good true).1.fin taut :)
  rw [← mul_sub, abs_mul, abs_of_pos pS, mul_left_comm] at this
  exact le_of_mul_le_mul_left this pS

end FormsAsCovers.Summit.Robustness.Second
