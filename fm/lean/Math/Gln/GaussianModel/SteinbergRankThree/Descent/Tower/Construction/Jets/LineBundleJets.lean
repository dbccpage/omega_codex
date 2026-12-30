import Gln.GaussianModel.RankTwo.Multipliers.Jets.Taylor.Slopes
import Gln.GaussianModel.RankTwo.Multipliers.Jets.Taylor.TriangleInequality
import Gln.GaussianModel.RankTwo.Multipliers.Jets.GenericPoint
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.SmallBalls.FieldIndependence
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.FatPointGeneric
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.Taylor.TriangleInequality

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology SubsystemClass

variable {K : Ground} {O : Origin₃ K} {B B' : Ball} {u : ℕ → ℕ} {X : ℕ → Sys (Fun K.k)} {Λ v : ℝ}

theorem Taylor.tendsto_rank₃ {T : (K.scaled u).Frame} (J : Taylor (O.prod B.members) u (T.sys * X)) (h : O.Small B) (y : (K.scaled u).Line X) (x : T.Counts (O.power B.members u * X))
    (l : (K.scaled u).vol ((K.scaled u).cls (T.sys * (O.power B.members u * X))) < Λ) (e : ∀ n, J.price n = Λ * T.κ n) :
    Tendsto (fun n => exc (J.source n) (J.ker B.radius n) / J.unit n) (hyperfilter ℕ) (𝓝 (O.weight B / Λ)) := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => by
  have := h.weight_pos
  have := (Varieties.Growth.vol_nonneg (.cls _)).trans_lt l
  filter_upwards [h.mass J.top T y x l (ε := ε * Λ / O.weight B) (by positivity), J.isTaylor, J.isMinimiser, J.over] with n m t i o
  have := T.isPad.unit_pos n
  have := (Sys.over_sys.1 (t.sys_eq ▸ ((Taylor.over_prod₃ O _).pow _).mul o)).2.2
  have u : 0 < J.unit n := by rw [Taylor.unit, e]; positivity
  rw [Metric.mem_closedBall, Real.dist_eq, div_sub' u.ne', abs_div, abs_of_pos u, div_le_iff₀ u, Taylor.unit, Taylor.ker, e]
  refine le_trans (le_of_eq ?_) ((m _ _ _ _ t.subsystemClassMk_eq₃ (e n ▸ i)).2.2.trans_eq (by field_simp))
  congr 2; field_simp

namespace MovingFatPoint.Line
variable {T : MovingFatPoint O B u} (x : T.Line X)
include x

theorem exists_taylor (l : T.vol X < Λ) {N A : ℕ → (Fun K.k).Sub Unit} (h : ∀ᶠ n in hyperfilter ℕ, sys (N n) (A n) = X n ∧ On (T.probe n).sitesᶜ (N n) ∧ On (T.probe n).sitesᶜ (A n)) :
    ∃ J : Taylor (O.prod B.members) u (T.frame.sys * X), (∀ n, J.source n = (T.probe n).part ⊓ N n ∧ J.kernel n = (T.probe n).kernel ⊔ A n ∧ J.price n = Λ * T.frame.κ n) ∧
      (∀ᶠ n in hyperfilter ℕ, J.unit n = Λ / O.weight B * (T.mass n * (X n).rank)) ∧
      ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, dist ((T.probe n).value (N n) (A n)) (J.ker B.radius n) ≤ ε * J.unit n := by
  have w := T.small.weight_pos
  have p := (Varieties.Growth.vol_nonneg (.cls _)).trans_lt l
  obtain ⟨H, t⟩ := (h.mono fun n h => O.exists_isTaylor (s := B.members) (m := u n) (X := T.frame.sys n * X n) <|
    (sys_mul (T.probe n).on_part (T.probe n).on_kernel h.2.1 h.2.2).symm.trans (by rw [T.eq, h.1]; ac_rfl)).choice
  let J : Taylor (O.prod B.members) u (T.frame.sys * X) := ⟨H, _, _, fun n => minimiser K.S.V.const (Λ * T.frame.κ n) ((T.probe n).part ⊓ N n) ((T.probe n).kernel ⊔ A n),
    (Λ * T.frame.κ ·), T.top, x.rational.over.mono fun n => (T.frame.over n).mul, t, (h.and x.rational.over).mono fun n h =>
      isMinimiser (Class.inf _ (T.probe n).part_mem (Sys.over_sys.1 (h.1.1 ▸ h.2)).1) (mul_pos p (T.frame.isPad.unit_pos n)).le _⟩
  have unit : ∀ᶠ n in hyperfilter ℕ, J.unit n = Λ / O.weight B * (T.mass n * (X n).rank) := h.mono fun n h => by
    simp only [Taylor.unit, J, mass, ← h.1, Sys.rank_sys, excess_inf_sup_of_on_compl₂ (T.probe n).on_part (T.probe n).on_kernel h.2.1 h.2.2]; field_simp
  refine ⟨J, fun _ => ⟨rfl, rfl, rfl⟩, unit, fun ε e => ?_⟩
  filter_upwards [x.dist_value l (ε := ε * (Λ / O.weight B)) (by positivity), h, t, J.isMinimiser, unit] with n d h t i e
  exact (d _ _ _ _ h.1 h.2.1 h.2.2 t.subsystemClassMk_eq₃ i).trans_eq (by rw [e, mul_assoc, ← h.1, Sys.rank_sys])

theorem exists_near (l : T.vol X < Λ) : ∃ (J : Taylor (O.prod B.members) u (T.frame.sys * X)) (A : ℕ → _), (∀ n, J.price n = Λ * T.frame.κ n) ∧
    (∀ᶠ n in hyperfilter ℕ, sys (J.source n) (A n) = T.jets X n) ∧ (∀ C > Λ / O.weight B, ∀ᶠ n in hyperfilter ℕ, J.unit n ≤ C * exc (J.source n) (A n)) ∧
    ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, dist (J.source n ⊓ A n) (J.ker B.radius n) ≤ ε * J.unit n := by
  choose N A S _ d on oa e using fun n => (X n).exists_off (T.probe n).countable
  obtain ⟨J, eq, unit, near⟩ := x.exists_taylor l (.of_forall fun n => ⟨e n, On.compl (on n) (d n), On.compl (oa n) (d n)⟩)
  have c : ∀ᶠ n in hyperfilter ℕ, K.S.V.const (N n) := x.rational.over.mono fun n h => (Sys.over_sys.1 (e n ▸ h)).1
  have jets : ∀ᶠ n in hyperfilter ℕ, sys (J.source n) ((T.probe n).value (N n) (A n)) = T.jets X n := c.mono fun n c => by
    rw [MovingFatPoint.jets, ← e, Probe.jets_sys _ c (On.compl (on n) (d n)) (On.compl (oa n) (d n)), (eq n).1]
  refine ⟨J, _, fun n => (eq n).2.2, jets, fun C b => ?_, fun ε p => ?_⟩
  · have p := (div_pos ((Varieties.Growth.vol_nonneg (.cls _)).trans_lt l) T.small.weight_pos).trans b
    filter_upwards [x.rank.eventually_const_lt ((div_lt_one p).2 b), jets, unit, x.rational.over] with n r j u o
    rw [div_lt_div_iff₀ p (mul_pos (T.mass_pos n) o.pos), ← j, Sys.rank_sys] at r
    linarith
  · filter_upwards [near ε p, c] with n h c
    rwa [(eq n).1, inf_of_le_right (Probe.value_le _ c _)]

theorem vol_le : T.vol X ≤ ∏ i, (1 + (K.S.cls (O.prod B.members)).1 i + (K.scaled u).deg X i) := by
  have v : (K.scaled u).Even (O.power B.members u) _ := Varieties.Rational.fixed_ray (O.fixed_prod B.members) T.top (t := 1)
    (tendsto_const_nhds.congr' ((T.top.eventually_gt_atTop 0).mono fun n p => by simp [p.ne']))
  have e := T.frame.isPad.box.even.mul (v.mul x.line.even)
  refine (Varieties.Nef.cls _).vol_le.trans_eq (Finset.prod_congr rfl fun i _ => ?_)
  rw [Varieties.degree_cls e.rational, e.deg_eq]
  simp [Surf.cls, Surf.degrees, Varieties.degree_cls (O.fixed_prod _), add_assoc]

theorem slopes {C : ℝ} (l : T.vol X / O.weight B < C) : (K.scaled u).Rational (T.jets X) ∧ (∀ i, (K.scaled u).deg (T.jets X) i ≤ C * (K.S.cls (O.prod B.members)).1 i) ∧
    ∀ i, ∀ v > (K.S.cls (O.prod B.members)).1 i, (K.scaled u).lower (T.jets X) i v ≤ 0 := by
  obtain ⟨Λ, l, l'⟩ := exists_between ((div_lt_iff₀ T.small.weight_pos).1 l)
  obtain ⟨J, A, -, e, b, d⟩ := x.exists_near l
  have := J.slopes (O.fixed_prod _) ((e.and x.over_jets).mono fun _ h => (h.1 ▸ h.2 : (sys _ _).Over _ _)) (b C ((div_lt_iff₀ T.small.weight_pos).2 l')) d
  rw [← Varieties.deg_congr (𝓕 := K.scaled u) e, ← Varieties.lower_congr (𝓕 := K.scaled u) e]
  exact ⟨this.1.congr e, this.2⟩

theorem rational_jets : (K.scaled u).Rational (T.jets X) := (x.slopes (lt_add_one _)).1

theorem deg_jets_le (i) : (K.scaled u).deg (T.jets X) i ≤ T.vol X / O.weight B * (K.S.cls (O.prod B.members)).1 i :=
  Degree.le_of_small (fun ε => (T.vol X / O.weight B + ε) * (K.S.cls (O.prod B.members)).1 i) fun _ p => (x.slopes (lt_add_of_pos_right _ p)).2.1 i

theorem lower_jets {i} (l : (K.S.cls (O.prod B.members)).1 i < v) : (K.scaled u).lower (T.jets X) i v ≤ 0 := (x.slopes (lt_add_one _)).2.2 i v l

theorem variation_jets (l : B ≤ B') (r : B'.radius < B.radius) : O.variation B' u (T.jets X) ≤
    Surf.dot (K.S.cls (O.prod B.members)) (K.S.cls (O.prod B.members)) / (B.radius * O.weight B) * B'.radius := by
  obtain ⟨Λ, big⟩ := exists_gt (T.vol X)
  have p := (Varieties.Growth.vol_nonneg (.cls _)).trans_lt big
  obtain ⟨J, A, price, e, b, d⟩ := x.exists_near big
  let D : Ball := ⟨B.members, _, sub_pos.2 r⟩
  have small : O.Small D := T.small.mono ⟨le_rfl, sub_le_self _ B'.pos.le⟩
  have w := T.small.weight_pos
  have c : T.frame.Counts (O.power B.members u * X) := by simpa using x.counts 1
  have t := J.tendsto_rank₃ T.small x.line c big price
  have t' := J.tendsto_rank₃ (B := D) small x.line c big price
  have mem := J.ker_mem (Taylor.over_prod₃ O _)
  have ov {β a} (t : Tendsto (fun n => exc (J.source n) (J.ker β n) / J.unit n) (hyperfilter ℕ) (𝓝 (a / Λ))) (w : 0 < a) : K.S.V.family.Over fun n => sys (J.source n) (J.ker β n) := by
    filter_upwards [t.eventually_const_lt (div_pos w p), mem, J.isMinimiser] with n h m i
    exact Sys.over_sys.2 ⟨i.source, (m β).1, (exc_nonneg ..).lt_of_ne' fun z => by rw [z] at h; simp at h⟩
  have o := ov t w
  have o' := ov t' small.weight_pos
  have same : O.variation B' u (T.jets X) ≤ O.variation B' u fun n => sys (J.source n) (J.ker B.radius n) := by
    rw [← O.variation_congr B' u e, ← sub_nonpos]
    refine Degree.le_of_small (fun ε => 2 * (ε * (Λ / O.weight B + 1))) fun ε p => le_of_abs_le (O.variation_le_add B' u ((e.and x.over_jets).mono fun _ h => (h.1 ▸ h.2 : (sys _ _).Over _ _)) o ?_)
    filter_upwards [d ε p, b _ (lt_add_one _), mem] with n d b m
    rw [inf_of_le_right (m _).2, mul_assoc]; exact d.trans (by gcongr)
  obtain ⟨L, ⟨z⟩⟩ : ∃ L, Nonempty (Centre K L) := ⟨_, ⟨K.centre⟩⟩
  have zero := J.error_ker₃ (β := B.radius) (β' := D.radius) (C := (O.weight D / Λ / 2)⁻¹) (T.small.mono l) z l.1 D.pos.le (sub_add_cancel ..).le o' (by
    have q := div_pos small.weight_pos p
    filter_upwards [t'.eventually_const_le (half_lt_self q), J.unit_nonneg] with n h u using (le_inv_mul_iff₀ (half_pos q)).2 (mul_le_of_le_div₀ (exc_nonneg ..) u h))
    fun ε e => J.unit_nonneg.mono fun _ u => by rw [excess_self₃]; positivity
  have f := J.over_freeze₃ z o B.radius
  have f' := J.over_freeze₃ z o' B.radius
  have move (ε) (p : 0 < ε) := O.abs_error_sub_le z B' u (θ := 1 - O.weight D / O.weight B + ε) (f.mono fun _ h => h.2) (f'.mono fun _ h => h.2) <| by
    filter_upwards [(t.sub t').eventually_lt (t.const_mul (1 - O.weight D / O.weight B + ε)) (by field_simp; nlinarith), mem, J.isTaylor, J.unit_nonneg] with n h m t u
    rw [← sub_div, ← mul_div_assoc] at h
    replace h := (lt_of_mul_lt_mul_right h (inv_nonneg.2 u)).le
    rw [← Hom.map_inf, ← Hom.map_inf, Emb.dist_eq, Emb.excess_hom_eq, inf_of_le_right (m _).2, inf_of_le_right (m _).2, 
      dist_of_le (a := J.ker _ n) (b := J.ker _ n) (sup_le_sup_right (t.anti (by gcongr; exact sub_le_self _ B'.pos.le)) _)]
    exact le_trans (by rw [excess_of_ge₂ (m _).2, excess_of_ge₂ (m _).2]; simp [Taylor.ker]) h
  rw [← O.error_congr z B' u (f'.mono fun _ h => h.1), zero, sub_zero] at move
  rw [← (T.small.mono l).error_vanishing z T.top o, O.error_congr z B' u ((mem.and J.isMinimiser).mono fun n h => by
    rw [z.vanishing_sys (K.S.V.le h.2.source) (h.1 _).1, inf_of_le_right (h.1 _).2])] at same
  refine same.trans ((le_of_forall_pos_le_add fun ε p => le_of_abs_le (move ε p)).trans ?_)
  have := B.pos
  rw [one_sub_div w.ne', div_le_iff₀ w]
  exact (T.small.weight_sub_mem z (B' := D) rfl (sub_le_self _ B'.pos.le)).2.trans_eq (by simp only [D]; field_simp; ring)

end MovingFatPoint.Line
end RankTwoForms
