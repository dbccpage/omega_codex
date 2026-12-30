import Gln.GaussianModel.RankTwo.TameSystems.Perturbation.ClassSemicontinuity
import Gln.GaussianModel.RankTwo.TameSystems.GeneralSubspaces.Subsheaf
import Gln.GaussianModel.RankTwo.TameSystems.RiemannRoch.ErrorRate
import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.TruncatedHeightBoundCost
import Gln.GaussianModel.RankTwo.TameSystems.Limit.UniformFrames

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {X : ∀ n, Sys (Ω n)} {Y : ∀ n, (Ω n).Sub Unit} {B C δ ε τ u : ℝ} {j : ℕ}

theorem Limit.exists_tame (y : 𝓕.Subsheaf Y) (half : 𝓕.corank Y = 1 / 4) (u0 : 0 < u) (c0 : 0 < C) (d0 : 0 < δ) (d1 : δ ≤ 1 / 8) (t0 : 0 ≤ τ)
    (j0 : 0 < j) (big : 4 * τ ≤ j) (deg : 𝓕.dot 𝓕.rulings (𝓕.cls (quot Y)) ≤ 2 * C * u) (tail : 𝓕.tail (quot Y) (τ * u) ≤ 2 * δ * u) :
    ∃ Z, 𝓕.Rational Z ∧ 𝓕.NormLe (Z ^ j) (j * u * (√(8 * heightsConst * C) + 4 * C)) ∧ (∀ᶠ n in 𝓕.𝒰, Sys.Covers (𝓕.const n) (9 * δ / j) (quot Y n) (Z n)) ∧
      𝓕.vol (𝓕.cls (quot Y)) ≤ 𝓕.vol (𝓕.cls Z) + 3 * C * (16 * δ * C + 2 * gapConst * √(3 * C * δ)) * u ^ 2 := by
  have := heightsConst_pos
  have := gapConst_pos
  have j1 : (1 : ℝ) ≤ j := Nat.one_le_cast.2 j0
  obtain ⟨Z, z⟩ := 𝓕.exists_tames (τ := j * u) (by positivity) Y
  have H : 𝓕.dot 𝓕.rulings (𝓕.chern Y) ≤ C * u / 2 := by simp only [chern, half, map_smul, smul_eq_mul]; linarith
  have s : 𝓕.slack 𝓕.rulings Y (j * u / 2) ≤ δ * u / 2 := ((Move.slack_anti (by positivity) (by nlinarith)).trans
    (y.slack_le_tail (mul_nonneg t0 u0.le))).trans (by rw [half]; linarith)
  have s0 := Move.slack_nonneg y z.nonneg
  have g0 := gap_nonneg (𝓕 := 𝓕) Z Y
  have g' := z.gap_le (σ := j * u / 2) (by positivity)
  have g : j * 𝓕.gap Z Y ≤ δ := le_of_mul_le_mul_left (by linarith) u0
  have ⟨lo, hi⟩ := abs_le.1 ((abs_corank_sub_le Z Y).trans ((le_mul_of_one_le_left g0 j1).trans g))
  have p : 0 < 𝓕.corank Z := by linarith
  have r := z.subsheaf.rational p
  have D : 𝓕.dot 𝓕.rulings (𝓕.cls (quot Z)) ≤ 4 * C * u := by
    have := (z.ht_le y).trans H
    simp only [chern, map_smul, smul_eq_mul] at this
    nlinarith [mul_nonneg z.nonneg g0, (Nef.cls (𝓕 := 𝓕) (quot Z)).total_nonneg]
  refine ⟨_, r, ((z.subsheaf.normLe_of_slack (b := √j * u * √(8 * heightsConst * C)) p (z.squaresLe y) (by positivity) ?_).pow j).mono ?_,
    covers_quot y.field z.subsheaf.field p (by positivity) ?_, ?_⟩
  · rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    calc _ ≤ heightsConst * (2 * (j * u) * (C * u / 2)) := by gcongr
      _ = 1 / 8 * (j * u ^ 2 * (8 * heightsConst * C)) := by ring
      _ ≤ _ := by gcongr; linarith
  · rw [← dot_rulings_cls r, ← mul_assoc, ← mul_assoc, Real.mul_self_sqrt (by positivity)]; nlinarith
  · rw [half, gap_comm, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]; linarith
  have near := (y.chern_le z.subsheaf z.nonneg).weaken (ε := gapConst * √(3 * C * δ * (u / 2) ^ 2)) (by
    gcongr _ * √?_
    exact (mul_le_mul H (show 𝓕.slack 𝓕.rulings Y (j * u) + j * u * 𝓕.gap Z Y ≤ 3 * δ * u / 2 by linarith [mul_pos d0 u0]) (by positivity) (by positivity)).trans_eq (by ring))
  rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (half_pos u0).le] at near
  have le (α) (a : Nef α) : 𝓕.dot α (𝓕.cls (quot Y)) ≤ 𝓕.dot α (𝓕.cls (quot Z)) + (16 * δ * C + 2 * gapConst * √(3 * C * δ)) * u * 𝓕.dot 𝓕.rulings α := by
    have h := numLe_add_rulings.1 near α a
    have k := (Nef.cls (quot Z)).numLe_rulings a
    simp only [chern, half, map_smul, smul_eq_mul, dot_comm α 𝓕.rulings] at h k hi
    linarith [mul_le_mul_of_nonneg_right hi (a.dot_nonneg (.cls (quot Z))), mul_le_mul_of_nonneg_left (k.trans (mul_le_mul_of_nonneg_right D a.total_nonneg)) d0.le]
  have θ : 0 ≤ (16 * δ * C + 2 * gapConst * √(3 * C * δ)) * u := by positivity
  simp only [vol_eq_dot]
  linarith [le _ (.cls (quot Y)), le _ (.cls (quot Z)), dot_comm (𝓕.cls (quot Y)) (𝓕.cls (quot Z)), mul_le_mul_of_nonneg_left D θ, mul_le_mul_of_nonneg_left deg θ]

theorem Limit.exists_power (c0 : 0 < C) (e : 0 < ε) : ∃ δ > 0, ∃ k > 0, ∀ τ ≥ 0, ∀ᶠ j in atTop, ∃ (m : ℕ) (t : ℝ), m = j * k ∧ 0 < m ∧ 0 ≤ t ∧ t ≤ ε * m ∧
    ∀ (I : Type) (Ω : I → Lin) [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] (𝓕 : Varieties Ω (Fin 2)) X V, ∀ u > 0, ∀ v ≥ 0, 𝓕.Rational X → (∀ i, 𝓕.deg X i ≤ C * u) →
      𝓕.tail X (τ * u) ≤ δ * u → (𝓕.Box V fun _ => t * u) → v ≤ 𝓕.vol (𝓕.cls X) → m ^ 2 * (v - ε * u ^ 2) ≤ 𝓕.hull (V * X ^ m) (m ^ 2 * v) := by
  obtain ⟨B, eB⟩ : ∃ B, √(8 * heightsConst * C) + 4 * C = B := ⟨_, rfl⟩
  have b0 : 0 < B := by rw [← eB]; positivity
  have inv : Tendsto (fun r : ℕ => (r : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  obtain ⟨r, r0, r1, r2⟩ := ((eventually_gt_atTop 0).and (((inv.const_mul B).eventually_le_const (u := ε) (by simpa)).and
    (((inv.rpow_const (.inr rateExp_pos.le)).const_mul (2 * rateConst * B ^ 2)).eventually_le_const (u := ε / 2) (by simpa [rateExp_pos.ne'])))).exists
  obtain ⟨δ, d0, small⟩ := Degree.exists_small (b := 0) (fun δ => max (δ - 1 / 8) (3 * C * (16 * δ * C + 2 * gapConst * √(3 * C * δ)) + 10 * δ * r ^ 2 * C ^ 2 - ε / 2))
    (by simpa)
  simp only [max_lt_iff, sub_neg] at small
  refine ⟨δ, d0, r ^ 2, by positivity, fun τ t0 => ?_⟩
  obtain ⟨τ', t1, sub⟩ := exists_subsheaf C t0 d0
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (4 * τ')] with j big
  have j0 : 0 < j := (Nat.cast_pos (α := ℝ)).1 (by linarith)
  have one : (1 : ℝ) ≤ r := Nat.one_le_cast.2 r0
  refine ⟨j * r ^ 2, r * j * B, rfl, by positivity, by positivity, le_trans (le_of_eq (by push_cast; field_simp)) (mul_le_mul_of_nonneg_right r1 (by positivity)),
    fun I Ω _ _ 𝓕 X V u u0 v v0 x deg tail box vol => ?_⟩
  obtain ⟨Y, y, half, cov, same, tail'⟩ := sub I Ω 𝓕 X u u0 x deg
  obtain ⟨Z, z, norm, cov', vol'⟩ := Limit.exists_tame y half u0 c0 d0 small.1.le t1 j0 big.le
    (by rw [dot_eq_of_length same, dot_rulings_cls x]; linarith [deg 0, deg 1]) (by linarith)
  rw [vol_eq_dot, dot_eq_of_length same, dot_comm, dot_eq_of_length same, ← vol_eq_dot] at vol'
  rw [eB] at norm
  have top : v ≤ C * u * (C * u) := vol.trans ((Nef.cls X).vol_le.trans (by
    rw [Fin.prod_univ_two, degree_cls x, degree_cls x]; exact mul_le_mul (deg 0) (deg 1) (deg_nonneg ..) (by positivity)))
  have b1 : 0 < j * u * B := by positivity
  rw [show r * j * B * u = r * (j * u * B) by ring] at box
  have rate := (abs_le.1 (norm.abs_hull_pow_sub_le (k := r ^ 2) (Λ := (j * r ^ 2 : ℕ) ^ 2 * v) box b1 (le_mul_of_one_le_left b1.le one)
    (by gcongr; nlinarith) (by positivity))).1
  have lo := Growth.hull_le_of_covers (X := X ^ (j * r ^ 2)) (Y := Z ^ (j * r ^ 2)) (ε := 10 * δ * r ^ 2) (Λ := (j * r ^ 2 : ℕ) ^ 2 * v) (by
    filter_upwards [cov (δ / j) (by positivity), cov', x.over, z.over] with n a b c d
    exact ((a.trans b).pow c d _).mono (le_of_eq (by push_cast; field_simp; ring))) (x.over.pow _) (z.over.pow _) box.even.over (by positivity)
  rw [← pow_mul, cls_pow z, vol_smul, Fintype.card_fin, show j * u * B / (r * (j * u * B)) = (r : ℝ)⁻¹ by field_simp,
    show r * (j * u * B) / ((r ^ 2 : ℕ) * (j * u * B)) = (r : ℝ)⁻¹ by push_cast; field_simp] at rate
  simp only [mul_comm _ V] at lo
  push_cast at rate lo ⊢
  have m0 := sq_nonneg (j * r ^ 2 : ℝ)
  have := gapConst_pos
  have mn : (j * r ^ 2) ^ 2 * (v - 3 * C * (16 * δ * C + 2 * gapConst * √(3 * C * δ)) * u ^ 2) ≤
      min ((r ^ 2) ^ 2 * (j ^ 2 * 𝓕.vol (𝓕.cls Z))) ((j * r ^ 2) ^ 2 * v) :=
    le_min (by linarith [mul_le_mul_of_nonneg_left (vol.trans vol') m0]) (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) m0)
  linear_combination rate + lo + mn + (j * r ^ 2 * u) ^ 2 * (r2 + small.2.le) + 10 * δ * r ^ 2 * (j * r ^ 2) ^ 2 * top

theorem Limit.le_hull_pow {t : ℝ} (c0 : 0 < C) (e : 0 < ε) (t0 : 0 < t) : ∃ δ > 0, ∀ τ ≥ 0, ∀ᶠ m : ℕ in atTop,
    ∀ (I : Type) (Ω : I → Lin) [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] (𝓕 : Varieties Ω (Fin 2)) X, ∀ u > 0, 𝓕.Rational X → (∀ i, 𝓕.deg X i ≤ C * u) →
      𝓕.tail X (τ * u) ≤ δ * u → ∃ V, (𝓕.Box V fun _ => t * (m * u)) ∧ ∀ Λ ≥ 0, min (m ^ 2 * 𝓕.vol (𝓕.cls X)) Λ - ε * (m * u) ^ 2 ≤ 𝓕.hull (V * X ^ m) Λ := by
  obtain ⟨δ, d0, k, k0, h⟩ := exists_power c0 (lt_min (half_pos e) t0)
  refine ⟨δ, d0, fun τ p => ?_⟩
  filter_upwards [(Nat.tendsto_div_const_atTop k0.ne').eventually (h τ p), eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop.const_mul_atTop e).eventually_ge_atTop (4 * k * C ^ 2)] with m ⟨j, s, ej, _, s0, s1, h⟩ m0 big I Ω _ _ 𝓕 X u u0 x deg tail
  obtain ⟨r, r1, rfl⟩ : ∃ r : ℕ, (r : ℝ) ≤ k ∧ j + r = m := ⟨m % k, mod_cast (Nat.mod_lt _ k0).le, ej ▸ Nat.div_add_mod' ..⟩
  obtain ⟨V, v⟩ := 𝓕.exists_box (a := fun _ => s * u) fun _ => by positivity
  obtain ⟨W, w⟩ := 𝓕.exists_box (a := fun _ => t * ((j + r : ℕ) * u) - s * u) fun _ => by
    rw [sub_nonneg, ← mul_assoc]; gcongr; exact s1.trans (by gcongr <;> simp)
  refine ⟨V * W, by simpa [Pi.add_def] using v.mul w, fun Λ l => ?_⟩
  obtain ⟨c, c1, c2, ec⟩ : ∃ c ≥ 0, c ≤ 𝓕.vol (𝓕.cls X) ∧ (j + r : ℕ) ^ 2 * c = min ((j + r : ℕ) ^ 2 * 𝓕.vol (𝓕.cls X)) Λ :=
    ⟨min _ (Λ / (j + r : ℕ) ^ 2), le_min (Nef.cls X).vol_nonneg (by positivity), min_le_left .., by rw [mul_min_of_nonneg _ _ (by positivity), mul_div_cancel₀ _ (by positivity)]⟩
  have top : c ≤ C * u * (C * u) := c2.trans ((Nef.cls X).vol_le.trans (by
    rw [Fin.prod_univ_two, degree_cls x, degree_cls x]; exact mul_le_mul (deg 0) (deg 1) (deg_nonneg ..) (by positivity)))
  have o := v.even.over.mul (x.over.pow j)
  have o' := w.even.over.mul (x.over.pow r)
  have lo := (h I Ω 𝓕 X V u u0 c c1 x deg tail v c2).trans (hull_mono o (Λ' := Λ) (by positivity) (le_trans (by gcongr; simp) (ec.trans_le (min_le_right ..))))
  have hi := hullOver_le_mul (s := .univ) o o' l
  rw [hullOver_univ o l, hullOver_univ (o.mul o') l, mul_mul_mul_comm, ← pow_add] at hi
  refine le_trans ?_ (lo.trans hi)
  rw [← ec]
  push_cast at big ⊢
  have rest : 0 ≤ r ^ 2 * c + ε / 2 * u ^ 2 * (2 * j * r + r ^ 2) := by positivity
  linear_combination (j * u) ^ 2 * min_le_left (ε / 2) t + 2 * (j + r) * r * top + 2 * (j + r) * (C * u) ^ 2 * r1 + (j + r) * u ^ 2 / 2 * big + rest

theorem Limit.hull_le_vol_add {v Λ : ℝ} (x : 𝓕.Rational X) (vol : 𝓕.vol (𝓕.cls X) = v) (v0 : 0 < v) (l : 0 ≤ Λ) (h : v - ε ≤ 𝓕.hull X v) :
    𝓕.hull X Λ ≤ v + √(Λ * ε) := by
  obtain le | le := le_total Λ v
  · linarith [price_hull_le_parameter₂ x.over l, Real.sqrt_nonneg (Λ * ε)]
  obtain ⟨γ, g, rfl⟩ : ∃ γ ≥ 1, γ ^ 2 * v = Λ := ⟨√(Λ / v), by simpa [one_le_div v0], by rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ v0.ne']⟩
  have c := x.chord (.cls X) vol v0 one_pos g
  rw [show 𝓕.dot (𝓕.cls X) (𝓕.cls X) = 2 * v by rw [← vol, vol_eq_dot]; ring, one_pow, one_mul] at c
  have s := mul_le_mul (sub_le_self v (hull_nonneg x.over v0.le)) (sub_le_comm.1 h) (sub_nonneg.2 (price_hull_le_parameter₂ x.over v0.le)) v0.le
  linarith [Real.le_sqrt_of_sq_le (show (γ * (v - 𝓕.hull X v)) ^ 2 ≤ γ ^ 2 * v * ε by linear_combination γ ^ 2 * s)]

theorem uniform_volume {ε Λ : ℝ} (C : ℝ) (l : 0 ≤ Λ) (e : 0 < ε) : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ δ > 0, ∀ τ ≥ 0, ∀ᶠ m : ℕ in atTop,
    ∀ (I : Type) (Ω : I → Lin) [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] (𝓕 : Varieties Ω (Fin 2)) X, ∀ u > 0, 𝓕.Rational X → (∀ i, 𝓕.deg X i ≤ C * u) →
      𝓕.tail X (τ * u) ≤ δ * u → |𝓕.hullAt (X ^ m) (fun _ => η * (m * u)) (Λ * (m * u) ^ 2) / (m * u) ^ 2 - min (𝓕.vol (𝓕.cls X) / u ^ 2) Λ| ≤ ε := by
  obtain ⟨D, c0, c⟩ : ∃ D > 0, C ≤ D := ⟨max C 1, by positivity, le_max_left ..⟩
  obtain ⟨θ, θ0, θ1⟩ := exists_pos_mul_lt (half_pos e) Λ
  obtain ⟨d, d0, width⟩ := Limit.exists_widths θ0
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((Continuous.tendsto (f := fun η => η / d * (2 * D + η / d) + √(Λ * (η / d * (2 * D + η / d + 1))))
    (by fun_prop) 0).eventually_le_const (u := ε / 2) (by simpa))] with η (p : 0 < η) small
  have t0 := div_pos p d0
  have et := mul_div_cancel₀ η d0.ne'
  generalize η / d = t at *
  obtain ⟨δ, p₁, lo⟩ := Limit.le_hull_pow c0 (half_pos e) (mul_pos d0 p)
  obtain ⟨δ', p₂, hi⟩ := Limit.le_hull_pow c0 t0 t0
  refine ⟨_, lt_min p₁ p₂, fun τ τ0 => ?_⟩
  filter_upwards [lo τ τ0, hi τ τ0, eventually_gt_atTop 0] with m lo hi m0 I Ω _ _ 𝓕 X u u0 x deg tail
  replace deg (i) : 𝓕.deg X i ≤ D * u := (deg i).trans (by gcongr)
  obtain ⟨V, v, lo⟩ := lo I Ω 𝓕 X u u0 x deg (tail.trans (by gcongr; simp))
  obtain ⟨W, w, hi⟩ := hi I Ω 𝓕 X u u0 x deg (tail.trans (by gcongr; simp))
  have vol : 𝓕.vol (𝓕.cls (W * X ^ m)) = m ^ 2 * 𝓕.vol (𝓕.cls X) + t * u * m ^ 2 * (𝓕.deg X 0 + 𝓕.deg X 1 + t * u) := by
    simp [cls_mul w.even.rational (x.pow m), cls_pow x, w.cls_cube.1, vol_eq_dot, dot_comm (𝓕.cls X) 𝓕.rulings, dot_rulings_cls x]; ring
  have v0 := (Nef.cls (𝓕 := 𝓕) X).vol_nonneg
  have more : 0 < t * u * m ^ 2 * (𝓕.deg X 0 + 𝓕.deg X 1 + t * u) := by have := 𝓕.deg_nonneg X 0; have := 𝓕.deg_nonneg X 1; positivity
  have less : t * u * m ^ 2 * (𝓕.deg X 0 + 𝓕.deg X 1 + t * u) ≤ t * u * m ^ 2 * (D * u + D * u + t * u) := by gcongr <;> apply deg
  have q : 0 < (m * u) ^ 2 := by positivity
  have l' := mul_nonneg l q.le
  have r := w.even.rational.mul (x.pow m)
  have up := Limit.hull_le_vol_add (ε := t * (2 * D + t + 1) * (m * u) ^ 2) r vol (by positivity) l'
    (le_trans (by rw [min_eq_left (le_add_of_nonneg_right more.le)]; linarith) (hi _ (by positivity)))
  rw [mul_mul_mul_comm, Real.sqrt_mul' _ (mul_self_nonneg _), Real.sqrt_mul_self q.le] at up
  have a := (width 𝓕 (a := η * (m * u)) (x.over.pow m) v (by positivity) l').2 (mul_assoc ..).le
  have b := (width 𝓕 (a := η * (m * u)) (x.over.pow m) w (by positivity) l').1 (by rw [← et, mul_assoc])
  rw [div_sub' q.ne', abs_div, abs_of_pos q, div_le_iff₀ q, mul_min_of_nonneg _ _ q.le, mul_comm _ Λ,
    show (m * u) ^ 2 * (𝓕.vol (𝓕.cls X) / u ^ 2) = m ^ 2 * 𝓕.vol (𝓕.cls X) by field_simp, abs_le, sub_le_comm, le_min_iff]
  refine ⟨?_, ?_, ?_⟩ <;> linarith [lo _ l', mul_lt_mul_of_pos_right θ1 q, mul_le_mul_of_nonneg_right small q.le, price_hull_le_parameter₂ r.over l', mul_pos e q]

end
end Maass.Varieties
