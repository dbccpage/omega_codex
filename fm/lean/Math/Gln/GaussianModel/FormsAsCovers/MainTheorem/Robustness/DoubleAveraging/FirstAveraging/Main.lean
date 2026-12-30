import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.FirstAveraging.CommonDegree
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.FirstAveraging.FlowInvariance
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Main

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Second

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply unshared HasConsts moveConsts berth relationSites spare)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

set_option maxHeartbeats 800000 in
theorem blursOnce {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] (c : Blur.ModuleRanks.Setup L n) : FirstSmoothing c := by
  filter_upwards [first_scaled c fun _ m => (Blur.Thick.isThick c.generated c.mem m).1, eventually_ge_atTop 1] with A h big 𝓓 τ u ε β ne range pu pε near
  have some := ne.card_pos
  obtain ⟨k₀, h⟩ := h (min ε 1 / (13 * 𝓓.card)) (by positivity)
  obtain ⟨b, pb, room, narrow⟩ : ∃ b > (0 : ℚ), (∀ t ∈ 𝓓, k₀ * b ≤ t ∧ b ≤ t ∧ t + 7 * b ≤ τ) ∧ 7 * b ≤ u := Eventually.exists_gt <| by
    refine .and (𝓓.eventually_all.2 fun t m => have ⟨_, _⟩ := range t m; .and ?_ (.and ?_ ?_)) ?_ <;> exact (Continuous.tendsto (by fun_prop) _).eventually_le_const (by simpa)
  have top : 8 * b ≤ τ := ne.elim fun t m => by linarith only [(room t m).2.1, (room t m).2.2]
  obtain ⟨e, pe, w₀, pw₀, h⟩ := h (τ / b - 7) (sub_nonneg.2 ((le_div_iff₀ pb).2 (by linarith only [top, pb])))
  obtain ⟨C, m, pm, h⟩ := h β near
  obtain ⟨w, pw, w₁, w₂, w₃⟩ : ∃ w > (0 : ℚ), w ≤ b / 2 ∧ w ≤ w₀ * b ∧ w ≤ e :=
    ((eventually_le_nhds (half_pos pb)).and ((eventually_le_nhds (mul_pos pw₀ pb)).and ((Rat.continuous_coe_real.tendsto 0).eventually_le_const (by simpa)))).exists_gt
  refine ⟨w, pw, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (((continuous_const_mul (A : ℚ)).tendsto 0).eventually_le_const (u := b / 2) (by simpa))] with v (pv : 0 < v) (lv : A * v ≤ b / 2)
  obtain ⟨z, pz, large, h⟩ := ((eventually_gt_atTop 0).and (((tendsto_id.const_mul_atTop pv).eventually_ge_atTop C).and ((tendsto_id.const_mul_atTop pb).eventually h))).exists
  refine ⟨m * z ^ (2 * frank n - 2), by positivity, fun s ps F₂ secs few high δ pδ ν₀ pν₀ => ?_⟩
  obtain ⟨σ, σ', f, eq, f', x, y⟩ := First.exists_flows c (div_pos pz ps)
  obtain rfl := (eq_div_iff ps.ne').1 eq
  have pos := σ.pos
  dsimp only [id] at large h
  have full : (τ / b - 7 + 7) * (b * (σ.c * s)) = τ * s * σ.c := by rw [sub_add_cancel]; field_simp
  obtain ⟨F, sub, fin, low, 𝓤, window, ν, pν, less, r, pr, h⟩ := h _ large (by linear_combination σ.c * s * lv) ((𝓓.image (· * s)).image (· * σ.c)) ((ne.image _).image _)
    (Finset.forall_mem_image.2 <| Finset.forall_mem_image.2 fun t m => ⟨by linear_combination σ.c * s * (room t m).1, by linear_combination σ.c * s * (room t m).2.2 - full⟩)
    (σ.c ^ (2 * frank n - 2) * s ^ (2 * frank n - 2)) (by positivity) _ (letters_flow σ' secs) (few.image _) (forall_mem_image.2 fun p m => div_pos (high p m) σ'.pos)
    (σ.c ^ (2 * frank n - 2) * δ / 8) (by positivity) (ν₀ / σ.c ^ (2 * frank n - 2)) (by positivity)
  replace top : 7 * b ≤ τ - v := by linarith only [top, (le_mul_of_one_le_left pv.le (mod_cast big)).trans lv, pb]
  have down {t} (l : t ≤ 7 * (b * (σ.c * s))) : t / σ.c ≤ (τ - v) * s := (div_le_iff₀ pos).2 (by linear_combination l + σ.c * s * top)
  refine ⟨_, letters_flow σ sub, fin.image _, forall_mem_image.2 fun l m => ⟨⟨div_pos (low l m).1.1 pos, down (low l m).1.2⟩,
    div_pos (low l m).2.1 pos, down (low l m).2.2⟩, r * (σ.c ^ (2 * frank n - 2) * δ / 8) / σ.c ^ (2 * frank n - 2), by positivity, ν * σ.c ^ (2 * frank n - 2), by positivity,
    by rwa [Rat.cast_mul, Rat.cast_pow, ← le_div_iff₀ (by positivity)], r, pr, fun a ma => ⟨𝓤.image fun T => (2 * ((T - v * (σ.c * s)) / 5) + a * σ.c + v * (σ.c * s)) / σ.c,
      Finset.forall_mem_image.2 fun T m => ?_, fun m₀ k => ?_⟩⟩
  · have := mul_le_mul_of_nonneg_right ((le_mul_of_one_le_left pv.le (mod_cast big)).trans lv) pz.le
    refine ⟨div_nonneg ?_ pos.le, (div_le_iff₀ pos).2 ?_⟩ <;>
      linarith only [this, (window m).1, (window m).2, mul_nonneg ma.1 pos.le, mul_le_mul_of_nonneg_right ma.2 pos.le, mul_pos pv pz, mul_le_mul_of_nonneg_right narrow pz.le]
  obtain ⟨η, pη, h⟩ := h m₀ k
  refine ⟨min η (η / σ.c), by positivity, fun Λ _ G J slow cap => ?_⟩
  replace slow (j) := f.slow (slow j)
  obtain ⟨Ω, _, B, C, blur, link⟩ := h (a * σ.c) ⟨mul_nonneg ma.1 pos.le, by linear_combination σ.c * ma.2⟩ G (J.pull σ) (fun j => (slow j).mono (by linear_combination σ.c * s * w₁) le_rfl)
    fun j => First.capped_flow f (slow j) ma.1 (cap j) (by positivity) (by positivity) (by ring) (by linear_combination σ.c * s * w₂) full.le w₃
  refine ⟨Ω, ‹_›, Row.flow σ '' B, (Row.flow σ '' C ·), fun j => ?_, fun links => ?_⟩
  · have := First.first_flow (M := J.side j) (u := u * s) (𝓔 := 𝓤.image fun T => (2 * ((T - v * (σ.c * s)) / 5) + a * σ.c + v * (σ.c * s)) / σ.c) f (slow j) ma.1
      (blur j _ (fun T m => Finset.mem_image.2 ⟨_, Finset.mem_image_of_mem _ m, div_mul_cancel₀ _ pos.ne'⟩) _ (by linear_combination σ.c * s * narrow) (min ε 1)
      ⟨by rw [Finset.card_image_of_injective _ (mul_left_injective₀ pos.ne'), Finset.card_image_of_injective _ (mul_left_injective₀ ps.ne'),
        mul_div_cancel₀ _ (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 some.ne'))], inf_le_right⟩) pr.le (by positivity) inf_le_left
    rw [Rat.cast_mul, mul_pow]; simpa only [Formal.flow, zero_div] using this
  rw [Rat.cast_mul, Rat.cast_pow] at links ⊢
  refine First.alike_flow (M := J.side true) f' x y ?_
  rw [show (σ.c : ℝ) ^ (2 * frank n - 2) * (r * δ) = 8 * (r * (σ.c ^ (2 * frank n - 2) * δ / 8)) by ring]
  exact link (First.mixes_flow (J := J) f.flows links (f.theta a) fun p m => ⟨p, m, rfl⟩)

end FormsAsCovers.Summit.Robustness.Second
