import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Generic.BoundedLegs
import Gln.GaussianModel.RankTwo.Heights.Frames.ProductExistence
import Gln.GaussianModel.RankTwo.Heights.Frames.PolynomialRates
import Gln.GaussianModel.RankTwo.Heights.MarkovInequality
import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.Defs

namespace RankTwoForms.Heights.ExactFrameFilter
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points Component ValuedField

section
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  (𝓢 : Surface K Q.P)

structure IsNear (a : Fin 2 → ℝ) (η : ℝ) (t : Finset (Sys Ω)) (p : Samp K Q.P × ℝ) : Prop where
  absorbs : Absorbs 𝓢 (a · + η) η t p.1 p.2
  adds : AddsAll 𝓢 (a · + η) η p.1
  balanced : p.1.BalancedAt 𝓢.w η η (a 0 * a 1 * p.2)

variable {𝓢}

theorem Absorbs.mul_const {y ξ t T κ} {G : Space K Q.P} (h : Absorbs 𝓢 y ξ t T κ) (g : G.IsConst) : Absorbs 𝓢 y ξ t (T * G.toSample₂) κ :=
  ⟨h.isAlg.mul (g.isAlg 𝓢), h.pos, fun m z e l => by
    have := h.pos
    rw [h.isAlg.mean_mul, mul_comm T, mul_assoc, show G.toSample₂ = sampledSystem₂ G.source fun _ => ⊥ from congrArg Space.toSample₂ g.2, Samp.hull_const_mul _ _ _ _]
    exact (mul_le_mul_of_nonneg_left (h.hull m z e l) (exc_nonneg ..)).trans_eq (by simp [Weight.share]; ring)⟩

theorem eventually_isNear {a : MainLog → Fin 2 → ℝ} {v s} (c : Continuous a) (pos : ∀ u i, 0 < a u i) (h : s ∈ late 𝓢 (a v)) :
    ∀ᶠ x in (𝓝[>] 0 ×ˢ atTop) ×ˢ 𝓝 v, ∀ p, IsNear 𝓢 (a x.2) x.1.1 x.1.2 p → p ∈ s := by
  set l : Filter ((ℝ × Finset (Sys Ω)) × MainLog) := (𝓝[>] 0 ×ˢ atTop) ×ˢ 𝓝 v
  obtain ⟨z, p⟩ := tendsto_nhdsWithin_iff.1 (show Tendsto (·.1.1) l (𝓝[>] 0) from tendsto_fst.fst)
  simp only [Set.mem_Ioi] at p
  have t (i) : Tendsto (a ·.2 i) l (𝓝 (a v i)) := (((continuous_apply i).comp c).tendsto v).comp tendsto_snd
  have le {y : Fin 2 → ℝ} (h : ∀ i, a v i < y i) := eventually_all.2 fun i => ((t i).add z).eventually_le_const (u := y i) (by simpa using h i)
  suffices Tendsto id (l.bind fun x => 𝓟 {p | IsNear 𝓢 (a x.2) x.1.1 x.1.2 p}) (late 𝓢 (a v)) from mem_bind'.1 (mem_map.1 (this h))
  refine tendsto_limitFilter_iff.2 ⟨tendsto_pads.2 fun y ξ e t k => ?_, tendsto_of_addsAll fun ε e => ?_, fun θ q ε e => ?_⟩ <;> rw [eventually_bind]
  · filter_upwards [le k, z.eventually_le_const e, p, tendsto_fst.snd.eventually_ge_atTop t] with x k e p i _ h
    exact (h.absorbs.mono e i).mono_degree fun i => ⟨add_pos (pos ..) p, k i⟩
  · filter_upwards [le fun i => lt_add_of_pos_right _ e, z.eventually_le_const e] with x k e _ h using h.adds.mono k e
  have m (u) := mul_pos (pos u 0) (pos u 1)
  filter_upwards [z.eventually_le_const q, z.eventually_le_const (half_pos e), p,
    ((t 0).mul (t 1)).eventually_const_le (mul_lt_of_lt_one_left (m v) (sub_lt_self 1 (half_pos e)))] with x q _ p k X h
  have := h.absorbs.pos; have := m v; have := m x.2
  exact (h.balanced.raise (τ := ε / 2) (μ' := a v 0 * a v 1 * X.2) (by rw [← mul_assoc]; gcongr)).mono q (by linarith)

end

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {a b ε : ℝ}

variable (S) in
theorem raises_blocks (c : ℝ) (p : 0 < a) (q : 0 < b) (e : 0 < ε) : ∀ᶠ x : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, ∀ u, ‖u‖ ≤ c → ∀ m k : ℕ, m * x.1 ≤ b → k * x.1 ≤ a →
    Raises S.variety (![b * u.1.exp, a] · + ε) ε ((S.act (ratio u)).sysMap (S.prod (blocks x.1 x.2 m k))) := eventually_legs c fun v => by
  have e₄ : 0 < ε / 4 := by positivity
  obtain ⟨δ, (d : 0 < δ), h, h'⟩ := (eventually_mem_nhdsWithin.and ((raises_pow S 0 (c := b * v.1.exp + ε / 4) (by positivity) e₄).and (raises_pow S 1 p e₄))).exists
  set l : Filter ((ℝ × ℝ) × MainLog) := (𝓝[>] 0 ×ˢ atTop) ×ˢ 𝓝 v
  obtain ⟨z, p⟩ := tendsto_nhdsWithin_iff.1 (show Tendsto (·.1.1) l (𝓝[>] 0) from tendsto_fst.fst)
  have r : Tendsto (·.1.2) l atTop := tendsto_fst.snd
  have t : Tendsto (·.2.1.exp) l (𝓝 v.1.exp) := tendsto_snd.fst_nhds.rexp
  filter_upwards [p, r.eventually_gt_atTop 0, z.eventually_le_const d, (z.mul t).eventually_le_const (u := δ) (by simpa), (t.div_atTop r).eventually_le_const d,
    (r.inv_tendsto_atTop.div t v.1.exp_ne_zero).eventually_le_const (u := δ) (by simpa), Metric.tendsto_nhds.1 (t.const_mul b) _ e₄]
    with ⟨⟨d, r⟩, u⟩ (d0 : 0 < d) r0 h₁ h₂ h₃ (h₄ : r⁻¹ / u.1.exp ≤ δ) near m k hm hk
  dsimp only at *; rw [Real.dist_eq, abs_lt] at near; rw [div_le_iff₀ u.1.exp_pos] at h₄
  have x := h (skew d r * ratio u) m (by simpa [ratio, d0, Real.exp_pos]) (by simp [ratio, d0, r0, Real.exp_pos]; linear_combination d * h₄)
    (by simp [ratio, d0, Real.exp_pos]; linarith [mul_le_mul_of_nonneg_right hm u.1.exp_pos.le, near.2])
  have y := h' ((skew d r).mirror * ratio u) k (by simpa [ratio, d0]) (by simp [ratio, d0, r0, Real.exp_pos]; linear_combination d * h₃) (by simpa [ratio, d0])
  simpa [blocks] using (x.mul y fun i => by rw [Pi.single_apply]; positivity).mono (b := (![b * u.1.exp, a] · + ε)) (ε' := ε)
    (by simp; constructor <;> linarith [near.1]) (by linarith)

theorem hasExactBlocks {𝓛 : Legs S j} {𝓢 : Surface 𝓛.K 𝓛.Q.toSample.P} (F : 𝓛.Fits 𝓢) (frames : 𝓛.HasFrames) {𝓕 : Complete.Frames 𝓢}
    (eq : ∀ a b, 𝓕.late a b = late 𝓢 ![b, a]) : 𝓛.HasExactBlocks 𝓕 := fun a a0 b b0 𝒳 mem ζ z0 => by
  classical
  set c := max |𝓛.lo| |𝓛.hi|
  have net : ∀ᶠ x : ℝ × _ in 𝓝[>] 0 ×ˢ atTop, ∀ u : MainLog, ‖u‖ ≤ c → ∃ c, |c - b * u.1.exp| ≤ ζ ∧
      ∀ X : Complete.Frame _ _, X.Valid → IsNear 𝓢 ![b * u.1.exp, a] x.1 x.2 X.pair → X ∈ 𝒳 c := eventually_legs c fun v => by
    obtain ⟨s, m, h⟩ := mem_comap.1 (mem_inf_principal.1 (mem (b * v.1.exp) (by positivity)))
    filter_upwards [eventually_isNear (a := fun u => ![b * u.1.exp, a]) (by fun_prop) (by simp [a0.lt, b0.lt, Real.exp_pos]) (eq .. ▸ m),
      Metric.tendsto_nhds.1 (tendsto_snd.fst_nhds.rexp.const_mul b) ζ z0] with x k d using ⟨_, (dist_comm ..).trans_le d.le, fun X x n => h (k _ n) x⟩
  obtain ⟨⟨η, t⟩, net, (e : 0 < η)⟩ := (net.and (tendsto_fst self_mem_nhdsWithin)).exists
  have e₃ : 0 < η / 3 := by positivity
  obtain ⟨θ, ⟨t0, t1⟩, t2⟩ := ((Cuts.small (ε := min (1 / 2) (min (η / 3) (ζ / 3)))).and
    (small (· * (a + b)) (min (min η 1) (min (a / 2) (b / 2))) (by rw [zero_mul]; positivity))).exists
  simp only [le_min_iff, lt_min_iff] at t1 t2
  obtain ⟨ω, -, -, flat⟩ := frames.blocks.exists t0 t1.1
  obtain ⟨fine, hδ, _, hr, raise⟩ := eventually_prod_iff.1 (raises_blocks S c a0 b0 e₃)
  have log : Tendsto (fun r : ℝ => (a + b) * ((1 + r.log) / r)) atTop (𝓝 0) := by
    simpa [add_div] using (tendsto_inv_atTop_zero.add Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul (a + b)
  obtain ⟨r, hr, r1, r2, log⟩ := (hr.and ((eventually_ge_atTop 1).and ((eventually_ge_atTop ω⁻¹).and (log.eventually_le_const (half_pos z0))))).exists
  filter_upwards [flat (a + b) (by positivity) r r2, eventually_addsAll F c e₃, bases_absorbs F c e₃] with z flat adds base y y0 δ d0
  obtain ⟨d, flat, hδ, d0, d1⟩ := ((flat y y0).and (hδ.and (Cuts.small (ε := min (min δ (ζ / 2)) (min (θ * a) (θ * b)))))).exists
  simp only [le_min_iff] at d1
  have floor {x : ℝ} (p : 0 < x) : ∃ n : ℕ, n * d ≤ x ∧ x < (n + 1) * d :=
    ⟨⌊x / d⌋₊, (le_div_iff₀ d0).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ d0).1 (Nat.lt_floor_add_one _)⟩
  obtain ⟨⟨m, hm, _⟩, k, hk, _⟩ := And.intro (floor b0) (floor a0)
  obtain ⟨⟨d1, _⟩, _, _⟩ := d1
  have hb : (1 - θ) * b ≤ m * d := by linarith
  have ha : (1 - θ) * a ≤ k * d := by linarith
  have plain := (plain_blocks d0 r1 m k).mono (log.trans' (by have := Real.log_nonneg r1; gcongr ?_ * _; linarith)) d1
  refine ⟨blocks d r m k, 1, { plain with skew := plain.skew.trans (by linarith), degree i := ?_ }, Degrees.one.mono fun _ => z0.le, ?_⟩
  · grw [abs_sub_le _ (![m * d, k * d] i), plain.degree i, ← le_sub_iff_add_le', abs_le]
    fin_cases i <;> constructor <;> simp <;> linarith
  filter_upwards [flat m k ⟨by nlinarith only [hb, t2.2.2, t1.1, b0], by linarith⟩ ⟨by nlinarith only [ha, t2.2.1, t1.1, a0], by linarith⟩,
    𝓛.sizeFilter_le_bases ((base t _ (S.over_prod (blocks d r m k))).and (eventually_isUpperBaseAt ∅))] with p flat ⟨base, late⟩
  refine (flat.mem.of_le (by linarith)).mono fun u ⟨leg, flat⟩ => ?_
  replace leg : ‖u‖ ≤ c := norm_le_of_legBox leg
  refine (net u leg).imp fun c h => ⟨1, h.1, .one, by simp, fun O G N o g n eq => ?_⟩
  have κ := late.pos; have rank := g.1.rank_pos; have := n.rank_pos
  have flat := ((flat _ (o.mul (𝓛.reduces_plain u _))).mul (g.1.hasRank _)).raise (τ := 2 * θ) (μ' := b * a * p.2)
    (by have : 0 ≤ 1 - θ := by linarith
        grw [← ha, ← hb]; linarith [show 0 ≤ θ ^ 2 * (b * a * p.2) by positivity])
  rw [one_mul] at eq; rw [← eq] at flat
  have alg : IsAlg 𝓢 O := .of_rank (r := N.rank / G.rank / (1 / 2) ^ (blocks d r m k).card) (o.isLattice.mem_lattices F)
    (fun z => by rw [← congrFun n.rank_toSample z, eq]; simp [g.1.rank_toSample, rank.ne']) (by positivity)
  replace raise := raise hδ hr u leg m k hm hk
  have lattice := 𝓛.Q.isLattice_plain 𝓢.w ((blocks d r m k).map (· * ratio u)); have block := isAlg_plain 𝓢 ((blocks d r m k).map (· * ratio u))
  rw [← Huge.plain_eq] at lattice block; rw [← S.act_prod] at lattice
  refine ⟨h.2 _ ⟨n, div_pos κ u.1.exp_pos⟩ ⟨?_, ?_, ?_⟩, flat.mono t2.1.2.le (by linarith)⟩ <;> dsimp only [Complete.Frame.pair]
  · rw [eq, mul_comm O]
    refine Absorbs.mul_const ⟨block.mul alg, by positivity, fun {Z _ _} i z => ?_⟩ g
    exact (((base u O {_} leg o.isLattice alg fun _ h => ⟨Z, i, z, (Finset.mem_singleton.1 h).symm⟩).mul_raises F.fits raise lattice block (t := {Z})
      (by simp) fun _ => ⟨e₃, by linarith⟩).mono (by linarith)).hull (Finset.mem_singleton_self _) z
  · have h := ((adds u _ O leg late.degrees o.isLattice alg).mul (raise.addsAll F.fits lattice block) fun _ => e₃.le).mono (b := (![b * u.1.exp, a] · + η)) (ε' := η)
      (fun _ => by rw [Pi.add_apply]; linarith) (by linarith)
    exact eq ▸ ⟨h.isAlg.mul (g.isAlg 𝓢), fun d t => (h.adds d t).imp fun _ h _ T _ k => mul_right_comm _ T G.toSample₂ ▸ (h k).mul_const g⟩
  · convert flat.mono t2.1.1.le (show _ ≤ η by linarith) using 1
    exacts [F.w_eq, by simp [field]]

end RankTwoForms.Heights.ExactFrameFilter
