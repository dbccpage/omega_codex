import Gln.GaussianModel.MaassForms.Line.Rationality.PeriodsSeparatePoints
import Gln.GaussianModel.SteinbergRankThree.Line.Sites.Ideles

noncomputable section
namespace SteinbergRankThree.Line
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Line Maass.Descent Filter Topology
open GaussianFoundations.Ideles (pnorm pnorm_pos one_lt_pnorm')
variable {k : Lin} [Tensor k] {r h δ : ℝ}

variable {F : Type} [Field F] [NumberField F] {𝔩 : Ideles.Place F} [Complete k] {C : Curve k (Shift 𝔩) (Away 𝔩)}

theorem tendsto_of_periods {A m} (s : HasSections C .univ A r h m)
    (f : ∃ᶠ d in cocompact (Away 𝔩), Tendsto (fun v => dist (A (v + d)) (A v)) (cocompact _) (𝓝 0)) : ∃ Y, Tendsto A (cocompact _) (𝓝 Y) := by
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε p => ?_⟩)
  have q : 0 < ε / 20 := by positivity
  obtain ⟨T, -, α, S, i⟩ := interpolates_of_sections s q
  rw [farIn, principal_univ, inf_top_eq, far_plane] at i
  obtain ⟨n, z, -, w⟩ := i.exists_nat
  obtain ⟨s, mem, b⟩ := i.lists
  obtain ⟨d, lim, l⟩ := exists_list α (f.filter_mono far_plane.ge)
  obtain ⟨v, ⟨o, e, -⟩, good⟩ := (i.follows.and ((eventually_all_finset (.range n)).2 fun j _ =>
    (Tendsto.eventually_mem (Homeomorph.addRight (d j)).map_cocompact.le mem).and ((lim j).eventually_le_const q))).exists
  have a := (b _ o n (v + d ·) w (fun a ma b mb ne => Divisor.disjoint_def.2 fun u => by
    simpa [sub_sub] using Divisor.disjoint_def.1 (l n ma mb ne) (u - v)) fun j m => (good j (Finset.mem_range.2 m)).1).1.trans
      (Finset.sum_le_sum fun j m => (excess_le_dist₂ _ _).trans (good j m).2)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_le_mul_iff_right₀ (by positivity)] at a
  refine ⟨Metric.closedBall (A v) (8 * (ε / 20)), mem_map.2 ?_, fun Y y Z z => by linarith [dist_triangle_right Y Z (A v), y.out, z.out]⟩
  filter_upwards [i.eventually_excess_le₂ o, i.follows] with x b f
  show dist _ _ ≤ _
  rw [dist_eq_two_mul_excess, e, f.2.1]; linarith

variable {L : Lin} [Tensor L]

variable (C) in
structure Coordinates (j : SitedFieldEmbedding L k) where
  act : (Away 𝔩)ˣ → SitedFieldEmbedding L L
  act_one : act 1 = .id L
  act_mul (t t') : act (t * t') = (act t).comp (act t')
  frob : (Away 𝔩)ˣ
  A : Away 𝔩 → L.Sub Unit
  rank : ℝ
  bound : ℝ
  sections (t) : ∃ m : Modulus (Shift 𝔩), ∀ n : ℤ, ∃ m', (0 ≤ n → m' = m) ∧
    HasSections C .univ (fun u => j (act (frob ^ n * t) (A (t • u)))) rank (bound * pnorm 𝔩 ^ n) m'
  no_limit (Y) : ¬Tendsto (fun u => j (A u)) (cocompact _) (𝓝 Y)

variable {j : SitedFieldEmbedding L k} (c : Coordinates C j)

theorem unbounded {y : Away 𝔩} (z : y ≠ 0) : ∃ᶠ d in cocompact _, ∃ t : (Away 𝔩)ˣ, t • y = d := by
  classical
  have key (φ : Away 𝔩 → ℝ) (cφ : Continuous φ) (z : 0 < φ y) (t : (Away 𝔩)ˣ) (q : ℝ) (l : 1 < q)
      (e : ∀ u, φ (t • u) = q * φ u) : ∃ᶠ d in cocompact _, ∃ t : (Away 𝔩)ˣ, t • y = d := by
    have pow (n : ℕ) : φ (t ^ n • y) = q ^ n * φ y := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_smul, e, ih]; ring
    refine hasBasis_cocompact.frequently_iff.2 fun B b => ?_
    obtain ⟨M, b⟩ := b.bddAbove_image cφ.continuousOn
    obtain ⟨n, big⟩ := (((tendsto_pow_atTop_atTop_of_one_lt l).atTop_mul_const z).eventually_gt_atTop M).exists
    exact ⟨_, fun m => big.not_ge (b ⟨_, m, pow n⟩), t ^ n, rfl⟩
  by_cases r : Away.inf y = 0
  · obtain ⟨w, n, z⟩ : ∃ w n, Away.fin w n y ≠ 0 := by by_contra! h; exact z (Away.ext (by simpa [Away.inf_apply] using r) (by simpa [Away.fin_apply] using h))
    exact key (‖Away.fin w n ·‖) (by fun_prop) (norm_pos_iff.2 z) (toGL 𝔩 (Ideles.primeIdele w)⁻¹) _ (one_lt_pnorm' w) fun u => by
      simp [Units.smul_def, -map_inv]
  · exact key (‖Away.inf ·‖) (by fun_prop) (norm_pos_iff.2 r) (Units.map (addr 𝔩).toMonoidHom (.mk0 2 two_ne_zero)) 2 one_lt_two fun u => by
      simpa [Units.smul_def, map_ofNat, two_mul, two_smul] using norm_smul (2 : ℝ) (Away.inf u)

theorem Coordinates.separates {y : Away 𝔩} (z : y ≠ 0) :
    ∃ t : (Away 𝔩)ˣ, ¬Tendsto (fun v => dist (c.A (t • (v + y))) (c.A (t • v))) (cocompact _) (𝓝 0) := by
  by_contra! lim
  obtain ⟨_, s⟩ := c.sections 1
  obtain ⟨m, -, s⟩ := s 0
  simp only [zpow_zero, mul_one, c.act_one, one_smul, SitedFieldEmbedding.id_apply] at s
  refine (tendsto_of_periods s ((unbounded z).mono ?_)).elim c.no_limit
  rintro _ ⟨t, rfl⟩
  simpa [Function.comp_def] using (lim t).comp (Homeomorph.smul t⁻¹).map_cocompact.le

end SteinbergRankThree.Line
