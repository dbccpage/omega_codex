import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Polytope.HodgeBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Polytope.DirectImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.TameSheaves

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Polytope
open Filter FormsAsCovers.Summit.Transport
open Real (exp exp_pos)
open Grand.Limit (Divisors IsConvex majorant)

variable {P : Type} [Divisors P] {d r : ℕ} {X : Summit.Model P d} {f U : P → ℝ} {s : Fin r → P → ℝ} {i : Fin r} {κ ε : ℝ}

theorem Tamed.onTame {H} {t : Test H} {h B} (b : Tamed X t ∅ h (min κ 1) B ε) : OnTame X t h κ B ε := fun _ _ _ f s => b.le f (IsSlim.slower s (min_le_left ..))

theorem tamed_of_deep {I : Type} {l : Filter I} {H : I → (convex P).Convex} {t : ∀ i, Test (H i)} {D h a} (deep : Deep X l t D h a) (mem : κ ∈ Set.Ioc 0 1) (pos : 0 ≤ a)
    (lt : a < ε) : ∀ᶠ i in l, Tamed X (t i) (D i) (h i) κ 0 ε := by
  obtain ⟨η, p, small, le⟩ : ∃ η > 0, η ≤ (ε - a) / 2 ∧ η ≤ 1 := ⟨_, lt_min (half_pos (sub_pos.2 lt)) one_pos, le_min_iff.1 le_rfl⟩
  obtain ⟨ι, _, b, θ, w, sum, k⟩ := deep (((Real.continuous_rpow_const mem.1.le).tendsto' 0 0 (by simp [mem.1.ne'])).mono_left nhdsWithin_le_nhds) η p
  refine k.mono fun i k => ⟨mem, ⟨le_rfl, pos.trans lt.le⟩, fun Y E m fine slim => (k fine).trans ?_⟩
  have z := slim.nonneg
  have : gauges (h i) b θ E ≤ m * η := by
    grw [← sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (slim _ ⟨w.pos j, (w.le j).trans le⟩) (w.nonneg j)).trans_eq (mul_left_comm ..)
  dsimp only
  grw [this, zero_mul, slim.size]; nlinarith

theorem exists_push (d d' : ℕ) : ∃ C > 0, ∀ {P P' : Type} [Divisors P] [Divisors P'] {X : Summit.Model P d} {X' : Summit.Model P' d'} {pull} (f : X.Hom X' pull)
    {H : (convex P).Convex} {H'} (dom : pull H.1 ∈ Deg H') {t : Test H} {h} {h' : Deg H'} {κ B ε}, 0 < κ → 0 ≤ B → 0 ≤ ε → IsAmple (X.self.all.rich H) h →
      IsConvex (h'.1 - pull h.1) → OnTame X t h (min κ 1) B ε → OnTame X' (t ∘ₗ .funLeft ℝ ℝ (f.isPull.deg dom)) h' κ (C * B) (C * ε) := by
  obtain ⟨C, p, l₁, l₂⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop ((d + 1) * cost d' d)).and
    (eventually_ge_atTop ((2 + cost d 1) * 2 * ((d + 1) * cost d' d * (1 + cost d' 1)))))).exists
  refine ⟨C, p, ?_⟩
  intro P P' _ _ X X' pull f H H' dom t h h' κ B ε κ0 B0 ε0 am le bound
  exact ((Tamed.push ⟨⟨lt_min κ0 one_pos, min_le_right ..⟩, ⟨B0, ε0⟩, bound⟩ f dom am le).mono (by gcongr) (by gcongr)).onTame

def IsTameFor (e : Extras X f s i) (k : ℕ) (U : P → ℝ) (a K C : ℝ) (t : ℕ → ∀ H : (convex P).Convex, Test H) : Prop :=
  ∀ κ > 0, ∀ ε > 0, ∀ᶠ L : ℕ in atTop, ∀ᶠ H in polars P, X.IsBig H.1 →
    ∀ᶠ x in above H fun N => least f U s i (e.W L) (e.E L) L (a * exp (L / 9)) K N + (N * exp (-(L / 4))) • f,
      OnTame X ((a * exp (L / 9) * x.1 * (K * x.1) ^ k) • t L H) x.2 κ C ε

set_option maxHeartbeats 800000 in
theorem exists_hodge [NeZero d] (grid : X.IsGrid f s) (big : X.IsBig U) {b : ℝ} (b0 : 0 < b) : ∃ C ≥ 0, ∀ ⦃Q⦄, Exceeds X (f + ∑ j, s j) majorant U Q →
    ∀ ⦃e : Extras X f s i⦄ ⦃k j t a K B⦄, e.Bounds k U j t → 1 ≤ a → 1 ≤ K → 0 ≤ B → IsTameFor e k U a K B t →
      ∀ c > (0 : ℝ), IsTameFor e k (b • Q + c • U) a K (C * B) t := by
  obtain ⟨M, M0, size⟩ : ∃ M > (0 : ℝ), U ≤ M • majorant := let ⟨M, h⟩ := big.convex.exists_size
    ⟨M + 1, by linarith [h.nonneg], fun p => (le_of_abs_le (h p)).trans (mul_le_mul_of_nonneg_right (by simp) (Grand.Limit.majorant_pos p).le)⟩
  obtain ⟨C, C0, main⟩ := exists_uniform d (div_pos b0 M0)
  refine ⟨C, C0, ?_⟩
  intro Q hodge e k j t a K B bounds a1 K1 B0 tame c c0 κ κ0 ε ε0
  have mem : min κ 1 ∈ Set.Ioc 0 1 := ⟨lt_min κ0 one_pos, min_le_right ..⟩
  have cf := grid.first.convex
  obtain ⟨W, W0, dom, η, η0, N₀, main⟩ := main ((hodge.smul M0.le).mono (.of_le (add_nonneg grid.first.nonneg (Finset.sum_nonneg fun j _ => (grid.segment j).nonneg)) size)) big
    (by simpa using grid.convex_box zero_le_one (t := 1) fun _ => zero_le_one) c c0 B _ mem.1 ε ε0 _ (Extras.room_pos d)
  filter_upwards [tame _ mem.1 η η0, bounds 1, e.eventually_convex, (tendsto_const_div_atTop_nhds_zero_nat |a * K ^ k|).eventually_lt_const η0] with L tame bounds wall small
  filter_upwards [tame, bounds, polars_mem (Tests.Space.mem_div big.convex)] with H tame bounds memU bigH
  set w := Function.update (fun _ : Fin r => K) i (a * exp (L / 9)) with hw
  set p := fun N => least f U s i (e.W L) (e.E L) L (a * exp (L / 9)) K N + (N * exp (-(L / 4))) • f
  have pw (j) : 0 < w j := by rw [hw, Function.update_apply]; split_ifs <;> positivity
  refine eventually_above.2 fun x x0 => ?_
  have edge := tamed_of_deep (deep_smul ((bounds bigH x x0).2 W W0 dom) (tendsto_id.mono_right <|
    beyond_mono (c := x) (H := H) (b := least f U s i (e.W L) (e.E L) L (exp (L / 9)) 1) (b' := p) fun N z =>
    (((grid.convex_box le_rfl (t := w - Function.update (fun _ => (1 : ℝ)) i (exp (L / 9))) fun j => by
      simp only [hw, Pi.sub_apply, Function.update_apply]; split_ifs <;> nlinarith [exp_pos (L / 9)]).const_mul z).add
        (cf.const_mul (mul_nonneg z (exp_pos (-(L / 4))).le))).congr fun _ => by simp [p, least, ← hw, sub_mul, Finset.sum_sub_distrib]; ring)
    (a * K ^ k) (a' := |a * K ^ k| / L) (by rw [pow_one]; rfl)) mem (by positivity) small
  have rest (M : ℝ) : ∀ᶠ N in atTop, IsConvex (p N - U - M • (f + ∑ j, s j)) := by
    have large {x : ℝ} (z : 0 < x) : ∀ᶠ N in atTop, 0 ≤ N * x - M := ((tendsto_id.atTop_mul_const z).eventually_ge_atTop M).mono fun _ => sub_nonneg.2
    filter_upwards [eventually_ge_atTop 0, large (add_pos (exp_pos (-(L / 2))) (exp_pos (-(L / 4)))), eventually_all.2 fun j => large (pw j)] with N z first others
    exact (((grid.convex_box first others).add (wall.const_mul z)).add (e.convex L)).congr fun _ => by
      simp [p, least, ← hw, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]; ring
  filter_upwards [eventually_beyond.1 ((eventually_iSup.1 (eventually_iSup.1 (tame bigH) x) x0).and edge), rest 0, rest N₀] with N both zero rest q more
  have fibre := (hodge.convex.const_mul b0.le).add (big.convex.const_mul c0.le)
  obtain ⟨inner, outer⟩ := both (q + ⟨U, memU⟩) ((more.add fibre).congr fun _ => by dsimp [p, least]; ring)
  refine (main (Ω := ⟨U, memU⟩) bigH ⟨x, x0, show IsConvex (q.1 - x • H.1) from ((more.add fibre).add zero).congr fun _ => by dsimp [p, least]; ring⟩ rfl
    (((more.add rest).add (bigH.convex.const_mul x0.le)).congr fun _ => by dsimp [p, least]; field_simp; ring) ⟨mem, ⟨B0, η0.le⟩, inner⟩ ?_).onTame
  rwa [show a * exp (L / 9) * N * (K * N) ^ k = a * K ^ k * (exp (L / 9) * N ^ (k + 1)) by ring, mul_smul]

end FormsAsCovers.Summit.Fibres.Polytope
