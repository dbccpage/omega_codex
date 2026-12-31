import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.FlatFibreFrames
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.NearScales.RuzsaBalancedLattices
import Gln.GaussianModel.RankTwo.Points.Cuts.RowDegree
import Gln.GaussianModel.RankTwo.Points.Cuts.Yomdin

noncomputable section
namespace RankTwoForms.Heights.ExactFrameFilter
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points Component ValuedField

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {𝓢 : Surface K Q.P} {X Y T : Samp K Q.P} {a b : Fin 2 → ℝ} {γ ε w : ℝ}

theorem yomdin {p : ℝ} (p0 : 0 < p) (e : 0 < ε) : ∀ᶠ η in 𝓝[>] 0, ∀ {i X V A μ}, IsCuttingBlock 𝓢 i (η ^ 2) V A → IsAlg 𝓢 X → (axis 𝓢 i).RowBound X (p + η) → 0 < μ →
    IsFlat 𝓢 η (p * μ) X → Below 𝓢 η (A * μ) (V * X) → IsFlat 𝓢 ε (A * μ) (V * X) := by
  obtain ⟨γ, g, rfl⟩ : ∃ γ > 0, 8 * γ = ε := ⟨ε / 8, by positivity, by ring⟩
  filter_upwards [self_mem_nhdsWithin, small id (1 / 2) (by simp), small id (γ ^ 4) (pow_pos g _), small (3 * ·) (γ ^ 2) (by simp [g]),
    small (fun η => (1 - γ ^ 2) * ((1 + 2 * η) * (p + η) + η) + η * p) p (by simp [p0, g])] with η (z : 0 < η) (h₁ : η < _) (h₂ : η < _) h₃ h₄ i X V A μ v x row m flat high
  have big : 1 ≤ A := le_trans ((one_le_inv₀ (by positivity)).2 (by nlinarith)) v.large
  have le : η / A ≤ η := div_le_self z.le big
  have := x.pos; have := (x.mul v.isAlg).pos
  obtain ⟨τ, t, ξ, l, fills⟩ := v.fills
  obtain ⟨size, U, U', u, u', wears⟩ := row.often.wears (γ := η / A) (x.hasRank _) fills v.size (t.trans_eq (by field_simp))
    (by rw [div_mul_cancel₀ _ (by positivity)]; nlinarith) (le.trans h₁.le) (by positivity) (by positivity) (by positivity)
  have := Samp.SampledCutSharesBounded.yomdin (w := 𝓢.w) (X := X.map red) (V := V.map red) (γ := γ) (ν := A * μ) (d := (1 + 2 * (η / A)) * ((p + η) / A) + η / A)
    (by simpa using v.isAlg.rank) ⟨size, U, U', u, u', fun n Y g c => (wears c).trans (by
      have := (X.map red * V.map red).mean_rank_nonneg 𝓢.w; gcongr _ + _ * (?_ * _); exact le.trans h₂.le)⟩ ?_ ?_
  · rw [IsFlat, mul_comm V]; simpa only [← Samp.map_mul, Samp.rank_map, mul_assoc] using this
  · rw [show _ * (A * μ) = ((1 + 2 * (η / A)) * (p + η) + η) * μ by field_simp, Samp.rank_map]
    obtain s | s := le_total (1 - γ ^ 2) 0
    · rw [mul_assoc]; exact (mul_nonpos_of_nonpos_of_nonneg s (by positivity)).trans ((X.map red).hull_nonneg _)
    refine le_trans ?_ (flat.trans (Samp.hull_mono _ _ (by gcongr; linarith [show 0 ≤ η / A * (p + η) by positivity])))
    grw [le]; linear_combination μ * 𝓢.w X.rank * h₄.le
  · grw [← Samp.map_mul, Samp.rank_map, Samp.hull_map_le, mul_comm X, high _ (by positivity), ← h₃.le, mul_comm V]
    · exact le_of_eq (by ring)
    all_goals exact Samp.mean_rank_nonneg ..

namespace Ready
variable (R : Ready 𝓢)
include R

theorem exists_seed (z : 0 < w) (e : 0 < ε) : ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∀ {V V' A A'}, IsCuttingBlock 𝓢 0 (η ^ 2) V A → IsCuttingBlock 𝓢 1 (η ^ 2) V' A' →
    ∃ᶠ C in pads 𝓢 fun _ => w, Below 𝓢 η (A' * w * C.2) (V' * C.1) → Below 𝓢 η (A * A' * C.2) (V * (V' * C.1)) →
      IsFlat 𝓢 ε (A * A' * C.2) (V * (V' * C.1)) := of_small <| by
  filter_upwards [yomdin (𝓢 := 𝓢) z e] with ξ second x
  refine of_small ?_
  filter_upwards [yomdin (𝓢 := 𝓢) z x, small id 1 one_pos, small (fun η => η + η ^ 2) ξ] with η first o l n
  refine ⟨η, ⟨n, o⟩, fun {V V' A A'} v v' => .filter_mono (((R.tame (fun _ => z) n).and_eventually (eventually_isFlat 0 n)).mono ?_) flats_le_pads⟩
  rintro ⟨C, κ⟩ ⟨⟨obeys, s, σ, O, t, piece, iso, deg⟩, c, (k : 0 < κ), flat⟩ b b'
  have a : 0 < A := v.large.trans_lt' (by positivity)
  have a' : 0 < A' := v'.large.trans_lt' (by positivity)
  have le : η ≤ ξ := by nlinarith
  have flat := first (μ := w * κ) v' c (obeys.columns (.refl _)) (by positivity) (mul_assoc w w κ ▸ flat) (mul_assoc A' w κ ▸ b)
  obtain ⟨t', rfl, (d : Member.degree t' 0 ≤ _)⟩ := v'.plain
  have row := R.fits.rows (t := t + t') (M := Q.plain t' * C) piece (by rw [Q.plain_add, ← mul_assoc, mul_comm _ C]; exact iso.mul_right _)
  have := (v'.isAlg.mul c).pos; have := (v.isAlg.mul (v'.isAlg.mul c)).pos
  have ⟨τ, t, ρ, r, fills⟩ := v.fills
  rw [mul_assoc]
  exact second (i := 0) ⟨v.isAlg, v.size, v.plain.imp fun _ h => ⟨h.1, by grw [h.2, le]⟩, by grw [← v.large, le], by grw [v.fine, le], τ, by grw [t, le], ρ,
    by grw [r, le], fills⟩ (v'.isAlg.mul c) (fun Θ _ η e => (row Θ ‹_› η e).mono fun _ h r => (h r).trans (by
      rw [Member.degree_add]; gcongr _ * (_ + ?_ * _) + _; linarith)) (by positivity) (mul_left_comm A' w κ ▸ flat)
    fun Λ p => (b' Λ p).trans (by rw [mul_assoc A]; gcongr)

theorem seeds (i) (z : 0 < w) (e : 0 < ε) : ∀ᶠ V in cuttingBlockFilter 𝓢 i, ∀ᶠ V' in cuttingBlockFilter 𝓢 i.rev,
    ∃ᶠ C in pads 𝓢 fun _ => w, IsFlat 𝓢 ε (V.2 * V'.2 * C.2) (V.1 * (V'.1 * C.1)) := by
  obtain ⟨η, ⟨n, o⟩, h⟩ := R.exists_seed z e
  have le (i) := pads_le_box (𝓢 := 𝓢) (γ := η / 9) i (fun _ => z) (by positivity)
  filter_upwards [eventually_isCuttingBlock i (pow_pos n 2), R.tendsto_knife i (η / 9) (η / 6) w w] with V v ⟨_, _, t⟩
  filter_upwards [eventually_isCuttingBlock _ (pow_pos n 2), R.tendsto_knife _ (η / 9) (η / 6) w w, R.tendsto_knife _ (η / 6) (η / 3) w V.2] with V' v' ⟨_, _, t'⟩ ⟨_, _, u⟩
  rw [box_rev, box_rev] at u
  have b := le _ ((u.comp t).eventually (eventually_below η))
  fin_cases i
  · exact (h v v').mp <| by filter_upwards [le _ (t'.eventually (eventually_below η)), b] with C a b h using h a (mul_left_comm V'.1 _ _ ▸ b)
  refine (h v' v).mp ?_
  filter_upwards [le _ (t.eventually (eventually_below η)), b] with C a b h
  rw [mul_left_comm V.1, mul_comm V.2]
  exact h a (mul_comm V.2 V'.2 ▸ b)

theorem ruzsa (e : 0 < ε) : ∃ η ∈ Set.Ioc 0 (min ε 1), ∀ {X B D α β δ μ}, IsFlat 𝓢 η α X → IsFlat 𝓢 η μ (B * D) → Below 𝓢 η β (X * B) → Below 𝓢 η δ (X * D) →
    IsAlg 𝓢 X → IsAlg 𝓢 B → IsAlg 𝓢 D → 0 < α → 0 < β → 0 < δ → μ * α = β * δ → IsFlat 𝓢 ε δ (X * D) := of_small <| by
  obtain ⟨ξ, x, h⟩ := Complete.Near.ruzsa K 𝓢.w e
  filter_upwards [small id (min ε 1), small (fun η => η + η / ξ) ξ] with η o l n
  have most {X μ} (b : Below 𝓢 η μ X) (p : 0 < μ) : X.AtMost 𝓢.w ξ μ :=
    (b _ (by positivity)).trans (by have := X.mean_rank_nonneg 𝓢.w; linear_combination μ * 𝓢.w X.rank * l.le)
  have le : η ≤ ξ := by linarith [div_pos n x]
  exact ⟨η, ⟨n, o.le⟩, fun f f' b b' x y z p q r eq => ((x.mul z).steady R.steady).le_hull_fibre fun θ t =>
    h t p q r x.pos y.pos z.pos x.rank y.rank z.rank ((f.mono le).balancedAt t) (((eq_div_of_mul_eq p.ne' eq ▸ f').mono le).balancedAt t) (most b q) (most b' r)⟩

variable (p : ∀ i, 0 < a i) (e : 0 < ε)
include p e

theorem flat_knife (i) : ∀ᶠ V in cuttingBlockFilter 𝓢 i, ∀ᶠ X in flats 𝓢 a, IsFlat 𝓢 ε (V.2 * a i.rev * X.2) (X.1 * V.1) := by
  obtain ⟨η, ⟨n, o⟩, ruzsa⟩ := R.ruzsa e
  have := (le_min_iff.1 o).2; have := p i; have := p i.rev; have := R.knives_neBot i.rev
  obtain ⟨w, z, base⟩ := R.tendsto_base (γ := η / 6) i p (by positivity)
  filter_upwards [R.seeds i z n, R.tendsto_knife i (η / 6) (η / 3) (a i) (a i.rev)] with V seeds ⟨v, _, t⟩
  obtain ⟨V', seeds, v', _, t'⟩ := (seeds.and (R.tendsto_knife _ (η / 6) (η / 3) (a i.rev) (a i))).exists
  rw [box_rev] at t'
  filter_upwards [base, eventually_isFlat i n, flats_le_pads <| pads_le_box i p (by positivity) (t.eventually (eventually_below η))] with X base ⟨x, _, f⟩ b
  obtain ⟨C, f', ⟨c, _⟩, b'⟩ := (seeds.and_eventually (eventually_pos.and ((t'.comp base).eventually (eventually_below η)))).exists
  exact ruzsa f (mul_comm V.1 _ ▸ f') (β := V'.2 * a i * C.2) (mul_left_comm V'.1 _ _ ▸ b') (mul_comm V.1 _ ▸ b) x (v'.mul c) v (by positivity) (by positivity)
    (by positivity) (by ring)

theorem flat_cuttingBlockFilter : ∀ᶠ V in cuttingBlockFilter 𝓢 0, ∀ᶠ V' in cuttingBlockFilter 𝓢 1, ∀ᶠ X in flats 𝓢 a,
    IsFlat 𝓢 ε (V.2 * V'.2 * X.2) (X.1 * V.1 * V'.1) ∧ Below 𝓢 ε (V.2 * V'.2 * X.2) (X.1 * V.1 * V'.1) := by
  obtain ⟨η, ⟨n, o⟩, ruzsa⟩ := R.ruzsa e
  obtain ⟨_, _⟩ := le_min_iff.1 o
  have := p 0; have := p 1
  obtain ⟨w, z, base⟩ := R.tendsto_base (γ := η / 3) 0 p (by positivity)
  filter_upwards [R.seeds 0 z n, R.tendsto_knife 0 (η / 9) (η / 6) (a 0) (a 1)] with V seeds ⟨v, _, t⟩
  filter_upwards [seeds, R.tendsto_knife (.rev 0) (η / 6) (η / 3) (a 1) V.2] with V' seeds ⟨v', _, t'⟩
  rw [box_rev, box_rev] at t'
  have t := (t'.comp t).mono_left (flats_le_pads.trans (pads_le_box 0 p (by positivity)))
  filter_upwards [base, eventually_isFlat 0 n, t.eventually (eventually_below η), t.eventually (eventually_below ε)] with X base ⟨x, _, f⟩ b b₁
  obtain ⟨C, f', ⟨c, _⟩, b'⟩ := (seeds.and_eventually (eventually_pos.and (base.eventually (eventually_below (q := a 1) η)))).exists
  simp only [Function.comp, show V'.1 * (V.1 * X.1) = X.1 * (V.1 * V'.1) by ac_rfl] at b b₁
  rw [mul_assoc X.1]
  exact ⟨ruzsa (α := a 0 * a 1 * X.2) f (mul_rotate' C.1 _ _ ▸ f') (β := a 0 * a 1 * C.2) b' b x c (v.mul v') (by positivity) (by positivity) (by positivity) (by ring), b₁⟩

def _root_.RankTwoForms.Heights.ExactFrameFilter.HasPartner (𝓢 : Surface K Q.P) (i : Fin 2) (V : Samp K Q.P × ℝ) (p γ ε : ℝ) (X : Samp K Q.P) : Prop :=
  ∃ ρ ≤ ε, HasWideGeneratingCuts 𝓢 i V ((1 + γ) * p) ρ ∧ ∀ L, IsRuler 𝓢 i ((1 + γ) * p) ρ L → ∃ Z, ∃ μ > 0, IsAlg 𝓢 Z ∧ IsFlat 𝓢 ε (V.2 * μ) (Z * V.1) ∧
    IsFlat 𝓢 ε (p * μ) (X * Z) ∧ (X * Z * L).hull 𝓢.w (4 * (p * μ)) ≤ (1 + ε) * ((2 + γ) * p * μ) * (𝓢.w (X * Z).rank * 𝓢.w L.rank)

theorem partners (i) (g : 0 < γ) : ∃ 𝒲 ∈ cuttingBlockFilter 𝓢 i.rev, ∀ᶠ V in cuttingBlockFilter 𝓢 i, ∀ W ∈ 𝒲, ∀ᶠ X in flats 𝓢 a, HasPartner 𝓢 i V (a i) γ ε (X.1 * W.1) := by
  obtain ⟨η, ⟨n, o⟩, ruzsa⟩ := R.ruzsa e
  obtain ⟨le, o⟩ := le_min_iff.1 o
  have := p i; have := p i.rev; have := R.knives_neBot i.rev
  obtain ⟨w, z, base⟩ := R.tendsto_base (γ := η / 12) i p (by positivity)
  refine ⟨_, R.tendsto_knife _ (η / 12) (η / 10) (a i.rev) (a i), ?_⟩
  obtain ⟨ρ, r, r₁, r₂⟩ : ∃ ρ > 0, ρ ≤ η / 9 ∧ ρ ≤ η / 9 * a i := ⟨min (η / 9) (η / 9 * a i), by positivity, by simp⟩
  filter_upwards [R.seeds i z n, R.tendsto_knife i (η / 6) (η / 3) (a i) (a i.rev), eventually_rulers (c := (1 + γ) * a i) i r (by positivity)]
    with V seeds ⟨v, _, t⟩ rulers W ⟨u, _, tw⟩
  filter_upwards [base, eventually_isFlat i n, flats_le_pads <| pads_le_box i p (by positivity) (t.eventually (eventually_below η))] with X base ⟨x, _, f⟩ b
  refine ⟨ρ, by linarith, rulers, fun L ⟨_, _, s, l⟩ => ?_⟩
  have l := ((tendsto_atTop.2 (eventually_large (𝓢 := 𝓢) i.rev)).const_mul_atTop (show 0 < 1 + η / 9 by positivity)).eventually (l ((1 + η / 9) * a i) (by positivity))
  obtain ⟨V', seeds, l, ⟨v', _, t'⟩, -, -, t''⟩ := (seeds.and <| l.and <| (R.tendsto_knife _ (η / 12) (η / 3) (a i.rev) (a i)).and
    (R.tendsto_knife _ (η / 10) (η / 9) W.2 (a i))).exists
  simp only [box_rev] at t' t'' tw
  obtain ⟨C, f', ⟨c, _⟩, b', high⟩ := (seeds.and_eventually <| eventually_pos.and <| ((t'.comp base).eventually (eventually_below η)).and <|
    (t''.comp (tw.comp base)).eventually (mem_box s)).exists
  have low := ruzsa f f' (β := V.2 * a i.rev * X.2) (mul_comm V.1 _ ▸ b) (δ := a i * V'.2 * C.2) (mul_left_comm V'.1 _ _ ▸ b') x v (v'.mul c) (by positivity)
    (by positivity) (by positivity) (by ring)
  refine ⟨V'.1 * C.1, V'.2 * C.2, by positivity, v'.mul c, ?_, ?_, ?_⟩
  · convert f'.mono le using 1 <;> ac_rfl
  · convert low.mul u using 1 <;> ac_rfl
  simp only [Function.comp, show V'.1 * (W.1 * (X.1 * C.1)) = X.1 * W.1 * (V'.1 * C.1) by ac_rfl] at high
  have := high.isAlg.pos
  refine (l sides_self sides_rev high (by positivity)).trans ?_
  gcongr ?_ * _
  nth_grw 1 [r₂]
  grw [r₁, ← le]
  have slack : 0 ≤ η * (8 * γ / 9 + 52 / 81) := by positivity
  linear_combination a i * V'.2 * C.2 * (2 * η / 81 * o + slack)

end Ready
end RankTwoForms.Heights.ExactFrameFilter
