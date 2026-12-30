import Gln.GaussianModel.RankTwo.Descent.Sides.Volumes.EventualSequences

noncomputable section
namespace RankTwoForms.Descent.Volumes
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Points Finset Varieties
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Quadrics S f}
  {X Y : ℕ → Sys (Fun K)} {a : ℕ → ℝ} {p : ℕ → ℝ × ℝ} {v Λ L : ℝ} {C : Type} [Fintype C] {c : Lattices.Lat → C} {μ α β α' β' : C → ℝ}

variable (Q c) in
def mean (μ : C → ℝ) : ℝ := ∑ i, μ i * (cell Q c i).mass

theorem mean_nonneg (h : ∀ i, 0 ≤ μ i) : 0 ≤ mean Q c μ := sum_nonneg fun i _ => mul_nonneg (h i) (Weight.mass_nonneg _)

theorem mean_le_hull (x : (family S f).Rational X) (m : ∀ i, MeasurableSet (c ⁻¹' {i})) (pos : ∀ i, 0 ≤ μ i)
    (h : ∀ τ : ℚ, 0 < τ → ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, ∀ᶠ q in S.variety.pads τ, ∃ M, Q.IsLattice Q.w (sysOver S f q.1 * X n) M ∧
      ∀ i, MultGE (M.map red) (cell Q c i) ((X n).rank * q.1.rank) (μ i * q.2) (ε + 3 * ε)) : mean Q c μ ≤ (family S f).hull X (mean Q c μ) := by
  obtain ⟨t, sep, r, d⟩ := exists_separators Q m
  have l : 0 ≤ mean Q c μ := mean_nonneg pos
  have main (τ : ℚ) (p : 0 < τ) : mean Q c μ ≤ (family S f).hullAt (X * members S f t) (fun _ => τ) (mean Q c μ) := by
    refine Degree.le_of_small (fun ε => (family S f).hullAt (X * members S f t) (fun _ => τ) (mean Q c μ) + (ε + 3 * ε + Fintype.card C * ε) * ∑ i, μ i) fun ε e =>
      le_of_tendsto_of_eventually_pads_le (mod_cast p) tendsto_const_nhds ((tendsto_padHull (x.mul r) (τ := τ) (mod_cast p) l).add_const _) ?_
    filter_upwards [h τ p ε e, sep ε e, x.over] with n h sep x
    filter_upwards [h, S.variety.pads_over _] with q ⟨M, l, h⟩ o using le_padHull sep l x.pos o.1.pos o.2 pos h
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨δ, p, k⟩ := hull_mul_le x.over l e
  refine le_trans ?_ (k _ r fun i => (d i).trans p.le)
  exact ge_of_tendsto' ((tendsto_hullAt (x.mul r).over l).comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_pi_nhds.2 fun _ => tendsto_small, .of_forall fun n _ => by positivity⟩))
    fun n => by simpa using main (1 / (n + 1)) (by positivity)

theorem le_vol (x : (family S f).Rational X) (h : v ≤ (family S f).hull X v) : v ≤ (family S f).vol ((family S f).cls X) := by
  obtain l | l := le_or_gt v 0
  · exact l.trans (Nef.cls X).vol_nonneg
  · have := hull_pow_le x l.le
    simp [volume_eq_vol (.cls X)] at this; nlinarith

theorem tendsto_hullAt_pow (x : (family S f).Rational X) (l : 0 ≤ Λ) : Tendsto (fun z : ℝ × ℕ => (family S f).hullAt (X ^ z.2) (fun _ => z.1 * z.2) (Λ * z.2 ^ 2) / z.2 ^ 2)
    ((𝓝[>] 0).curry atTop) (𝓝 (min ((family S f).vol ((family S f).cls X)) Λ)) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => eventually_curry_iff.2 (volume_eq_vol (𝓕 := family S f) (.cls X) ▸ hasVolume x Λ l ε e)

namespace HasFibreRectangles
variable (x : HasFibreRectangles Q a p c X α β)
include x

theorem le_hull : mean Q c (α * β) ≤ (family S f).hull X (mean Q c (α * β)) := by
  refine mean_le_hull x.rational x.measurable (fun i => mul_nonneg (x.pos i).1 (x.pos i).2) fun τ t ε e => ?_
  filter_upwards [x.late.flat t e, x.late.large 1, x.rect e] with n flat a1 ⟨M, l, h⟩
  filter_upwards [flat, S.variety.pads_over _] with q ⟨T, flat⟩ o
  exact ⟨M * T, mul_comm T M ▸ flat.lattice.mul l, fun i => by simpa using (sides (h i) flat o.2 a1 (x.pos i).1 (x.pos i).2).area⟩

theorem le_deg (i) : mean Q c (![α, β] i) ≤ (family S f).deg X i := by
  refine le_of_not_gt fun lt => ?_
  obtain ⟨b, b1, large⟩ := ((eventually_ge_atTop 1).and ((tendsto_id.const_mul_atTop (sub_pos.2 lt)).eventually_gt_atTop (∏ j, (family S f).deg X j))).exists
  have b0 : 0 ≤ b := by positivity
  obtain ⟨r, d⟩ := rational_members S f (x.late.degree (b := ![0, b] i) (b' := ![b, 0] i) (by fin_cases i <;> simp [b0]) (by fin_cases i <;> simp [b0]))
  have k := mean_le_hull (Q := Q) (μ := (![α, β] i · * b)) (x.rational.mul r) x.measurable (fun j => mul_nonneg (by fin_cases i <;> simp [x.pos]) b0) fun τ t ε e => by
    filter_upwards [x.late.flat t e, x.late.large b, x.rect e] with n flat ba ⟨M, l, h⟩
    filter_upwards [flat, S.variety.pads_over _] with q ⟨T, flat⟩ o
    refine ⟨_, flat.lattice.mul (l.mul (Q.isLattice_plain ..)), fun j => ?_⟩
    have s := sides (h j) flat o.2 (b1.trans ba) (x.pos j).1 (x.pos j).2
    rw [mul_left_comm, ← mul_assoc, Samp.map_mul, Samp.map_mul, Pi.mul_apply, Sys.rank_mul, rank_members Q, mul_right_comm (X n).rank, card_blocksOf]
    fin_cases i
    · simpa [blockRank] using s.fst b ⟨b1, ba⟩
    · simpa [blockRank] using s.snd b ⟨b1, ba⟩
  have h := ((le_vol (x.rational.mul r) k).trans (Nef.cls _).vol_le).trans (prod_le_prod₀ (fun j _ => (Nef.cls _).degree_nonneg j) fun j _ =>
    show _ ≤ (family S f).deg X j + ![![0, b] i, ![b, 0] i] j by rw [cls_mul x.rational r, map_add, degree_cls x.rational, degree_cls r]; linarith [d j])
  simp only [mean, mul_right_comm _ b, ← sum_mul] at h large
  fin_cases i <;> simp at h large <;> linarith

theorem hullAt_le {t} {τ : ℚ} (y : HasFibreRectangles Q a p c Y α' β') (sep : ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, ∀ i, Separator Q c (t n) ε i) (r : (family S f).Rational (members S f t))
    (t0 : 0 < τ) (Λ0 : 0 ≤ Λ) (L0 : 0 < L) (le : ∀ i, (α i + α' i) * (β i + β' i) ≤ Λ) :
    letI E := members S f t
    (family S f).hullAt (X * E) (fun _ => τ) Λ + mean Q c (2 * ((α + α') * (β + β')) - α * β) ≤
      (family S f).hullAt (X * E * Y * E) (fun _ => τ) (2 * Λ) + (1 + 3 * Λ / L) * (family S f).hullAt (X * E * Y) (fun _ => τ) L := by
  have t1 : (0 : ℝ) < τ := mod_cast t0
  have r₁ := x.rational.mul r
  have r₂ := r₁.mul y.rational
  have k (ε) (e : 0 < ε) := le_of_tendsto_of_eventually_pads_le t1 ((tendsto_padHull r₁ t1 Λ0).add_const (∑ i, (2 * ((α i + α' i) * (β i + β' i)) - α i * β i) * ((cell Q c i).mass - 7 * ε)))
    (((tendsto_padHull (Λ := 2 * Λ) (r₂.mul r) t1 (by positivity)).add ((tendsto_padHull r₂ t1 L0.le).const_mul (1 + 3 * Λ / L))).add_const
      (ε * Λ * (1 + 6 * Fintype.card C + 3 * Fintype.card C ^ 2))) <| by
    filter_upwards [x.late.flat t0 e, x.late.large 1, x.rect e, y.rect e, sep ε e, x.rational.over, y.rational.over] with n flat a1 ⟨M, l, h⟩ ⟨M', l', h'⟩ sep u v
    filter_upwards [flat, S.variety.pads_over _] with q ⟨T, flat⟩ o
    exact padHull_le sep flat l l' h h' u.pos v o.1.pos o.2 a1 e Λ0 L0 (fun i => and_assoc.1 ⟨x.pos i, y.pos i⟩) le
  simpa [mean] using le_on_closure (s := Set.Ioi 0) k (by fun_prop) (by fun_prop) (x := 0) (by simp)

theorem vol_le (y : HasFibreRectangles Q a p c Y α' β') :
    (family S f).vol ((family S f).cls X) - mean Q c (α * β) ≤ 2 * ((family S f).vol ((family S f).cls (X * Y)) - mean Q c ((α + α') * (β + β'))) := by
  obtain ⟨t, sep, r, d⟩ := exists_separators Q x.measurable
  have r₁ := x.rational.mul r
  have r₂ := r₁.mul y.rational
  obtain ⟨Λ, Λ0, large, le⟩ := ((eventually_ge_atTop 0).and ((eventually_ge_atTop ((family S f).vol ((family S f).cls X))).and
    (eventually_all.2 fun i => eventually_ge_atTop ((α i + α' i) * (β i + β' i))))).exists
  refine Degree.le_of_small (fun ε => 2 * ((family S f).vol ((family S f).cls (X * Y)) - mean Q c ((α + α') * (β + β'))) +
    3 * Λ * ε * (family S f).vol ((family S f).cls (X * Y))) fun ε e => ?_
  have k := le_of_tendsto_of_tendsto_of_frequently ((tendsto_hullAt_pow r₁ Λ0).add_const (2 * mean Q c ((α + α') * (β + β')) - mean Q c (α * β)))
    ((tendsto_hullAt_pow (Λ := 2 * Λ) (r₂.mul r) (by positivity)).add ((tendsto_hullAt_pow r₂ (inv_pos.2 e).le).const_mul (1 + 3 * Λ * ε))) <| by
    refine (frequently_curry_iff _).2 ((tendsto_nhdsWithin_iff.2 ⟨tendsto_small, .of_forall fun _ => Set.mem_Ioi.2 (by positivity)⟩).frequently
      (.of_forall fun j => ((eventually_ge_atTop 1).mono fun m m1 => ?_).frequently))
    have pow : members S f (m • t) = members S f t ^ m := by ext; simp [members]
    have k := (x.pow m1).hullAt_le (t := m • t) (τ := 1 / (j + 1) * m) (Λ := Λ * m ^ 2) (L := ε⁻¹ * m ^ 2) (y.pow m1)
      (fun ε e => (sep ε e).mono fun n h i => (h i).mono (le_self_nsmul (Multiset.zero_le _) (by positivity)) le_rfl) (pow ▸ r.pow m) (by positivity) (by positivity) (by positivity)
      fun i => by simp only [Pi.smul_apply]; simp only [nsmul_eq_mul]; linear_combination (m : ℝ) ^ 2 * le i
    rw [pow, show mean Q c _ = (2 * mean Q c ((α + α') * (β + β')) - mean Q c (α * β)) * m ^ 2 by
      simp only [mean, mul_sum, ← sum_sub_distrib, sum_mul]; congr! 1; simp; ring, show 3 * (Λ * m ^ 2) / (ε⁻¹ * m ^ 2) = 3 * Λ * ε by field_simp, ← mul_assoc 2] at k
    push_cast at k
    simp only [mul_pow]
    rwa [← mul_div_assoc, ← add_div, div_add' _ _ _ (by positivity), div_le_div_iff_of_pos_right (by positivity)]
  simp only [cls_mul r₂ r, cls_mul r₁ y.rational, cls_mul x.rational r, cls_eq_zero fun i => (d i).antisymm (deg_nonneg ..), add_zero, min_eq_left large] at k
  rw [← cls_mul x.rational y.rational] at k
  linear_combination k + min_le_left ((family S f).vol ((family S f).cls (X * Y))) (2 * Λ) + (1 + 3 * Λ * ε) * min_le_left ((family S f).vol ((family S f).cls (X * Y))) ε⁻¹

end HasFibreRectangles
end RankTwoForms.Descent.Volumes
