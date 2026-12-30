import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Comparison.FiniteDegree
import Gln.GaussianModel.MaassForms.Variety.RiemannRoch.LineBundles

noncomputable section
namespace SteinbergRankThree.Descent.Compare
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety Filter Topology
open RankTwoForms (Fun Surf)
variable {G : HaarGroup} {B : Base G} {T : Surf B.k} {u : ℕ → ℕ} (top : Tendsto u (hyperfilter ℕ) atTop) {X : ℕ → Sys B.Ω} {Y Z : Sys B.Ω} {c Λ : ℝ}

variable (B) in
def scaled : Family B.V := ⟨hyperfilter ℕ, fun n => 1 * max (u n : ℝ) 1, fun _ => by positivity,
  tendsto_atTop_mono (by simp) (tendsto_natCast_atTop_atTop.comp top), Nat.hyperfilter_le_atTop, by simp, inferInstance⟩

theorem scaled_unit : ∀ᶠ n in hyperfilter ℕ, (scaled B top).unit n = u n := (top.eventually_ge_atTop 1).mono (by simp [scaled])

theorem hull_powers (y : B.V.Finite Y) (l : 0 ≤ Λ) : (scaled B top).hull (Y ^ u ·) Λ = min (B.V.cls Y ⬝ B.V.cls Y) Λ := by
  obtain ⟨p, v⟩ := Family.pure_pow (𝓕 := scaled B top) (m := u) (t := 1) y (hasVolume y) <| tendsto_const_nhds.congr' <|
    (scaled_unit (B := B) top).mono fun n e => by simp [← e, ((scaled B top).unit_pos n).ne']
  simp [p.hull_eq l, v]

include top in
theorem _root_.RankTwoForms.Surf.Fixed.hull_powers {k : Lin} [Tensor k] [Complete k] {T : Surf k} {Y} (y : T.Fixed Y) (l : 0 ≤ Λ) :
    (T.V.family.scale u).hull (Y ^ u ·) Λ = min (Surf.dot (T.cls Y) (T.cls Y) / 2) Λ := by
  have v := Varieties.hasVolume y
  rw [Varieties.volume_eq_vol (.cls _), Varieties.vol, Fintype.card_fin, sq, ← Surf.dot_cls] at v
  have t := (Varieties.tendsto_hullAt (𝓕 := T.V.family.scale u) (X := (Y ^ u ·)) (.of_forall fun _ => y.isOver.pow _) l).comp <|
    show Tendsto (fun (η : ℝ) (_ : Fin 2) => η) (𝓝[>] 0) _ from
      (continuous_pi fun _ => continuous_id).continuousWithinAt.tendsto_nhdsWithin fun _ p _ => p
  refine eq_of_forall_dist_le fun ε e => Metric.isClosed_closedBall.mem_of_tendsto t <| (v Λ l ε e).mono fun η h => ?_
  rw [Real.closedBall_eq_Icc]
  refine Varieties.lim_mem _ ?_
  filter_upwards [top.eventually h, top.eventually_ge_atTop 1] with n h p
  rw [← Real.closedBall_eq_Icc, show (T.V.family.scale u).unit n = u n by simpa]
  exact T.V.hullAt_family (Y ^ u n) .. ▸ h

theorem hull_congr {I ι : Type} [Fintype ι] {Ω : I → Lin} [∀ n, Tensor (Ω n)] {𝓕 : Varieties Ω ι} {X Y : ∀ n, Sys (Ω n)} (e : ∀ᶠ n in 𝓕.𝒰, X n = Y n) :
    𝓕.hull X = 𝓕.hull Y := funext fun _ => iInf_congr fun _ => 𝓕.lim_congr (e.mono fun _ e => by rw [e])

theorem isStable (𝓕 : Family B.V) : IsStable B.V.const B.V.field 𝓕.𝒰 𝓕.Null 𝓕.hull where
  mul n := n.mul_hull
  base X Λ x l := by
    obtain ⟨p, b, t⟩ := 𝓕.exists_base x
    refine ⟨_, fun n => (p n).2 * 𝓕.unit n ^ 2, b.null, b.over.and (b.pos.mono fun n p => mul_pos p (𝓕.sq_unit_pos n)), fun j => ?_⟩
    rw [← (t j).hull_eq (l j)]; exact Family.tendsto_hullIn (b.over.mul (x j)) b.pos (l j)

namespace Link
variable (σ : Link B T)

theorem rational_of_width : ∃ C > 0, ∀ {u} {X : ℕ → Sys B.Ω} {b}, (∀ᶠ n in hyperfilter ℕ, B.V.Width (X n) (b / C * (T.V.family.scale u).unit n)) →
    (T.V.family.scale u).Rational (σ.sys <| X ·) ∧ ∀ i, (T.V.family.scale u).deg (σ.sys <| X ·) i ≤ b := by
  obtain ⟨C, c⟩ := B.V.exists_norm_cls_le
  refine ⟨max ‖σ.N‖ 1 * max C 1, by positivity, fun {u X b} x => ?_⟩
  have o : (T.V.family.scale u).Over (σ.sys <| X ·) := x.mono fun _ w => σ.over (B.V.width_over w)
  refine o.rational fun i Λ => o.tilt_le Λ.cast_nonneg <| x.mono fun n w => ((σ.fixed (.of_width w)).tilt_le_cls i (Varieties.mul_unit_nonneg_for_price _ Λ.cast_nonneg n)).trans ?_
  have := (c _ _ w).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (B.V.width_nonneg w))
  grw [σ.degree (σ.width w), le_abs_self (_ ⬝ _), abs_dot_le, (norm_le_pi_norm σ.N _).trans (le_max_left _ 1), this]
  exact le_of_eq (by field)

theorem isStable : IsStable B.V.const B.V.field (hyperfilter ℕ) (scaled B top).Null fun X => (T.V.family.scale u).hull (σ.sys <| X ·) where
  mul {P X Λ} p x l := by
    have op : (T.V.family.scale u).Over (σ.sys <| P ·) := Eventually.mono p.over fun _ => σ.over
    have ox : (T.V.family.scale u).Over (σ.sys <| X ·) := x.mono fun _ => σ.over
    rw [hull_congr (𝓕 := T.V.family.scale u) (X := fun n => σ.sys ((P * X) n)) (Y := (σ.sys <| P ·) * (σ.sys <| X ·))
      ((p.over.and x).mono fun _ h => σ.sys_mul h.1 h.2)]
    refine le_antisymm (Degree.le_of_small (fun ε => (T.V.family.scale u).hull (σ.sys <| X ·) Λ + ε + ε * Λ) fun ε e => ?_)
      (mul_comm (σ.sys <| X ·) _ ▸ (Varieties.covers_mul ox op).hull_le (ox.mul op) ox l)
    obtain ⟨δ, d, h⟩ := Varieties.hull_mul_le ox l e
    obtain ⟨θ, t, C, c, k⟩ := Fixed.exists_covers_map B.V.toPolarised σ.emb (fun _ => σ.const) T.rich e
    obtain ⟨D, z, r⟩ := σ.rational_of_width
    obtain ⟨W, w⟩ := Eventually.choice <| (p (min θ (δ / D / C)) (by positivity)).mono fun n p =>
      have := (scaled B top).unit_pos n
      k _ (δ / D / C * (scaled B top).unit n) (by positivity) (p.mono (by gcongr; simp) (min_le_left ..))
    obtain ⟨r, deg⟩ := @r u W δ (w.mono fun _ w => by have := w.1; rwa [← mul_assoc, mul_div_cancel₀ _ c.ne'] at this)
    grw [Varieties.Growth.hull_le_of_covers (𝓕 := T.V.family.scale u) (w.mono fun _ w => w.2) r.over op ox l, mul_comm, h _ r deg]
  base X Λ x l := by
    have o (j) : (T.V.family.scale u).Over (σ.sys <| X j ·) := (x j).mono fun _ => σ.over
    choose P κ p h using fun m : ℕ => Varieties.exists_isPad o fun _ => Nat.one_div_pos_of_nat (n := m)
    have z := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    obtain ⟨k, b, t⟩ := ((Varieties.Stable.box_diag (.of_forall fun m => (p m).box) fun _ => z).and <| eventually_all.2 fun j =>
      Varieties.Stable.tendsto_diag (fun m => (h m j).2 _ (l j) ▸ Varieties.tendsto_hullIn ((p m).box.even.over.mul (o j)) (p m).unit_pos (l j)) <|
        (Varieties.tendsto_hullAt (o j) (l j)).comp <|
          tendsto_nhdsWithin_iff.2 ⟨tendsto_pi_nhds.2 fun _ => z, .of_forall fun _ _ => Nat.one_div_pos_of_nat⟩).exists
    choose Q q using fun n => σ.exists_sys (P (k n) n)
    replace q := Eventually.mono b.even.over q
    replace b := b.even.congr (q.mono fun _ q => q.2.symm)
    refine ⟨Q, fun n => κ (k n) n, fun ε e => ?_, q.mono fun n q => ⟨q.1, (p _).unit_pos n⟩, fun j => (t j).congr' ?_⟩
    · obtain ⟨C, h⟩ := σ.narrow e
      obtain ⟨δ, d, i⟩ := exists_pos_mul_lt e C
      exact (h (q.mono fun _ q => q.1) b.rational d (by simp [b.deg_eq, d.le])).mono fun n h =>
        h.mono (mul_le_mul_of_nonneg_right i.le ((scaled B top).unit_pos n).le) le_rfl
    filter_upwards [q, x j] with n q x
    rw [← σ.hull (q.1.mul x), σ.sys_mul q.1 x, q.2, mul_comm (κ ..)]; rfl

theorem hull_le_of_sq (z : B.V.Finite Z) (v : 0 < B.V.cls Z ⬝ B.V.cls Z) (p : 0 < c)
    (e : Surf.dot (T.cls (σ.sys Z)) (T.cls (σ.sys Z)) = 2 * c * (B.V.cls Z ⬝ B.V.cls Z)) (x : (scaled B top).Over X) (l : 0 ≤ Λ) :
    (T.V.family.scale u).hull (σ.sys <| X ·) (c * Λ) / c ≤ (scaled B top).hull (fun n => Z ^ u n * X n) Λ ∧
      (scaled B top).hull X Λ ≤ (T.V.family.scale u).hull (fun n => σ.sys (Z ^ u n * X n)) (c * Λ) / c := by
  have s := Compare.isStable (scaled B top)
  have s' := (σ.isStable top).scale p
  have o : ∀ᶠ n in hyperfilter ℕ, (Z ^ u n).Over B.V.const B.V.field := .of_forall fun _ => z.over.pow _
  have a (m : ℕ) {Λ} (l : 0 ≤ Λ) : (scaled B top).hull ((Z ^ u ·) ^ m) Λ = min (m ^ 2 * (B.V.cls Z ⬝ B.V.cls Z)) Λ := by
    simp [Pi.pow_def, pow_right_comm Z _ m, hull_powers top (z.pow m) l, cls_pow z, sq, mul_assoc]
  have b (m : ℕ) {Λ} (l : 0 ≤ Λ) : (T.V.family.scale u).hull (fun n => σ.sys ((Z ^ u n) ^ m)) (c * Λ) / c = min (m ^ 2 * (B.V.cls Z ⬝ B.V.cls Z)) Λ := by
    simp only [pow_right_comm Z _ m, σ.sys_pow (z.over.pow m)]
    rw [(σ.fixed (z.pow m)).hull_powers top (by positivity), σ.sys_pow z.over, Surf.cls_pow (σ.fixed z), ← min_div_div_right p.le,
      Surf.dot_smul_left, Surf.dot_smul_right, e]
    congr 1 <;> field
  exact ⟨s.le s' B.V.polarised_const_rich o x v a b l, s'.le s B.V.polarised_const_rich o x v b a l⟩

theorem sq_eq (z : B.V.Finite Z) (v : 0 < B.V.cls Z ⬝ B.V.cls Z) (p : 0 < c)
    (e : Surf.dot (T.cls (σ.sys Z)) (T.cls (σ.sys Z)) = 2 * c * (B.V.cls Z ⬝ B.V.cls Z)) (y : B.V.Finite Y) :
    Surf.dot (T.cls (σ.sys Y)) (T.cls (σ.sys Y)) = 2 * c * (B.V.cls Y ⬝ B.V.cls Y) := by
  have min {a b : ℝ} (h : ∀ Λ ≥ 0, min a Λ ≤ min b Λ) : a ≤ b := by simpa using h (max a 0) (by simp)
  have k {Y} (y : B.V.Finite Y) : Surf.dot (T.cls (σ.sys Y)) (T.cls (σ.sys Y)) / 2 / c ≤ B.V.cls (Z * Y) ⬝ B.V.cls (Z * Y) ∧
      B.V.cls Y ⬝ B.V.cls Y ≤ Surf.dot (T.cls (σ.sys (Z * Y))) (T.cls (σ.sys (Z * Y))) / 2 / c := by
    refine (forall₂_and.1 fun Λ l => ?_).imp min min
    have top : Tendsto (fun n : ℕ => n) (hyperfilter ℕ) atTop := Nat.hyperfilter_le_atTop
    have l' := mul_nonneg p.le l
    simpa only [← mul_pow, σ.sys_pow y.over, σ.sys_pow (z.mul y).over, (σ.fixed y).hull_powers top l', (σ.fixed (z.mul y)).hull_powers top l',
      hull_powers top y l, hull_powers top (z.mul y) l, ← min_div_div_right p.le, mul_div_cancel_left₀ _ p.ne'] using
      σ.hull_le_of_sq top (X := (Y ^ ·)) z v p e (.of_forall y.over.pow) l
  have lead {a b : ℝ} (c d : ℝ) (h : ∀ m : ℕ, m ^ 2 * a ≤ m ^ 2 * b + m * c + d) : a ≤ b := by
    refine ge_of_tendsto (x := atTop) (f := fun m : ℕ => b + (m : ℝ)⁻¹ * c + (m : ℝ)⁻¹ ^ 2 * d)
      ((Continuous.tendsto' (f := fun t => b + t * c + t ^ 2 * d) (by fun_prop) 0 _ (by simp)).comp tendsto_inv_atTop_nhds_zero_nat) ?_
    filter_upwards [eventually_gt_atTop 0] with m z
    field_simp; linarith [h m]
  replace k (m) := k (y.pow m)
  simp only [σ.sys_mul z.over (y.pow _).over, σ.sys_pow y.over, Surf.cls_mul (σ.fixed z) ((σ.fixed y).pow _), Surf.cls_pow (σ.fixed y),
    cls_mul z (y.pow _), cls_pow y, dot_add, add_dot, smul_dot, dot_smul, Surf.dot_add_left, Surf.dot_add_right, Surf.dot_smul_left,
    Surf.dot_smul_right, dot_comm (B.V.cls Y) (B.V.cls Z), Surf.dot_comm (T.cls (σ.sys Y)) (T.cls (σ.sys Z))] at k
  rw [mul_comm (2 * c), ← div_eq_iff (by positivity), ← div_div]
  exact (lead (2 * (B.V.cls Z ⬝ B.V.cls Y)) (B.V.cls Z ⬝ B.V.cls Z) fun m => by linear_combination (k m).1).antisymm <|
    lead (Surf.dot (T.cls (σ.sys Z)) (T.cls (σ.sys Y)) / c) (Surf.dot (T.cls (σ.sys Z)) (T.cls (σ.sys Z)) / 2 / c) fun m => by linear_combination (k m).2

end Link
end SteinbergRankThree.Descent.Compare
