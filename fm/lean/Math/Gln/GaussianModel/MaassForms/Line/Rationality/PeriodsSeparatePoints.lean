import Gln.GaussianModel.MaassForms.Line.Defs
import Gln.GaussianModel.MaassForms.Line.Interpolation.Existence

noncomputable section
namespace Maass.Line
open GaussianFoundations GaussianFoundations.Galois Adelic Descent Filter Topology
attribute [-simp] Matrix.GeneralLinearGroup.fin_two_smul
variable {k : Lin} [Tensor k] {r h δ : ℝ}

theorem interpolates_of_sections {G : HaarGroup} {P : Type} [MulAction G P] [LocallyFree G P] {C : Curve k G P} {O A m} (s : HasSections C O A r h m)
    (p : 0 < δ) : ∃ T ∈ C.frames, ∃ α S, T.Interpolates α (farIn G O) A r δ S := by
  obtain ⟨α, q, thin⟩ := (thin_mass_pos.and (m.mem (half_pos p))).exists
  have lim := tendsto_natCast_atTop_atTop.atTop_mul_const q
  obtain ⟨n, e, z, b⟩ := ((lim.eventually s.sections).and ((lim.eventually_gt_atTop 0).and ((lim.atTop_mul_const p).eventually_ge_atTop (h + δ / 2)))).exists
  obtain ⟨T, mem, w, o, S, l, a, f⟩ := e _ (half_pos p)
  refine ⟨T, mem, α, S, inf_le_left, w ▸ z, ⟨n, w⟩, l, by rw [w]; linarith [mul_le_mul_of_nonneg_left b T.unit_pos.le], ?_⟩
  filter_upwards [o, s.rk_eq, f _ (half_pos p) α thin] with x a b c using ⟨a, b, by linarith⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] [Complete k] {C : Curve k (Shift ℓ) (Plane ℓ)}

theorem tendsto_of_periods {A m} (s : HasSections C .univ A r h m)
    (f : ∃ᶠ d in cocompact (Plane ℓ), Tendsto (fun v => dist (A (v + d)) (A v)) (cocompact _) (𝓝 0)) : ∃ Y, Tendsto A (cocompact _) (𝓝 Y) := by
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

variable {L : Lin} [Tensor L] {E : Type} [NormedField E] {F : Quadratic ℓ E} {j : SitedFieldEmbedding L k} {Γ : Type} [Group Γ] (c : Coordinates F C j Γ)

theorem Coordinates.unbounded {y : Plane ℓ} (z : y ≠ 0) : ∃ᶠ d in cocompact _, ∃ t, c.idele t • y = d := by
  have key {K : Type} [NormedField K] (φ : 𝔸 ℓ →+* K) (cφ : Continuous φ) (i) (z : φ (y i) ≠ 0) (t) (q : K) (l : 1 < ‖q‖)
      (e : ∀ u : Plane ℓ, φ ((c.idele t • u) i) = q * φ (u i)) : ∃ᶠ d in cocompact _, ∃ t, c.idele t • y = d := by
    have pow (n : ℕ) : φ ((c.idele (t ^ n) • y) i) = q ^ n * φ (y i) := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', map_mul, mul_smul, e, ih]; ring
    refine hasBasis_cocompact.frequently_iff.2 fun B b => ?_
    obtain ⟨M, b⟩ := b.exists_bound_of_continuousOn (cφ.comp (continuous_apply i)).continuousOn
    obtain ⟨n, big⟩ := (((tendsto_pow_atTop_atTop_of_one_lt l).atTop_mul_const (norm_pos_iff.2 z)).eventually_gt_atTop M).exists
    exact ⟨_, fun m => big.not_ge (by simpa only [Function.comp_apply, pow, norm_mul, norm_pow] using b _ m), t ^ n, rfl⟩
  have scalar (p : Away ℓ) : ∃ t, ∀ (u : Plane ℓ) i, (c.idele t • u) i = p.1 * u i :=
    (c.exists_scalar p).imp fun t e u i => by rw [matrix_smul, e, Matrix.natCast_mulVec]; rfl
  obtain ⟨i, z⟩ := Function.ne_iff.1 z
  by_cases r : (y i).1 = 0
  · obtain ⟨p, z⟩ : ∃ p, ev p (y i).2 ≠ 0 := by by_contra! h; exact z (Prod.ext r (Af.ext (by simpa using h)))
    obtain ⟨t, e⟩ := scalar p
    refine key ((ev p).comp (.snd ..)) ((continuous_ev p).comp continuous_snd) i z t⁻¹ (p.1 : ℚ_[p])⁻¹ (by simpa using p.2.1.one_lt) fun u => ?_
    have := e ((c.idele t)⁻¹ • u) i
    rw [smul_inv_smul] at this
    rw [this, map_mul, map_natCast, map_inv, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 p.2.1.ne_zero)]
  · obtain ⟨p⟩ := (inferInstance : Nonempty (Away ℓ))
    obtain ⟨t, e⟩ := scalar p
    exact key (.fst ..) continuous_fst i r t (p.1 : ℝ) (by simpa using p.2.1.one_lt) fun u => by rw [e, map_mul, map_natCast]

theorem Coordinates.separates {y : Plane ℓ} (z : y ≠ 0) :
    ∃ t, ¬Tendsto (fun v => dist (c.A (c.idele t • (v + y))) (c.A (c.idele t • v))) (cocompact _) (𝓝 0) := by
  by_contra! lim
  obtain ⟨_, s⟩ := c.sections 1
  obtain ⟨m, -, s⟩ := s 0
  simp only [zpow_zero, mul_one, c.act_one, map_one, one_smul, SitedFieldEmbedding.id_apply] at s
  refine (tendsto_of_periods s ((c.unbounded z).mono ?_)).elim c.no_limit
  rintro _ ⟨t, rfl⟩
  simpa [Function.comp_def] using (lim t).comp (Homeomorph.smul (c.idele t)⁻¹).map_cocompact.le

end Maass.Line
