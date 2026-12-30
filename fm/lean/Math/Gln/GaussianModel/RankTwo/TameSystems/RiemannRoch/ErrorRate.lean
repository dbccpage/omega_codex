import Gln.GaussianModel.RankTwo.TameSystems.RiemannRoch.Growth
import Gln.GaussianModel.RankTwo.TameSystems.Quotient.PowerQuotients

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {N V K : ∀ n, Sys (Ω n)} {b t e σ Λ : ℝ} {k : ℕ}

@[irreducible] def rateConst : ℝ := 1300 + 96 * quotientConst
@[irreducible] def rateExp : ℝ := 1 / 2

theorem rateConst_pos : 0 < rateConst := by rw [rateConst]; linarith [quotientConst_pos]
theorem rateExp_pos : 0 < rateExp := by norm_num [rateExp]

namespace Rate

theorem cls_sub_le {M} (x : 𝓕.NormLe N b) (m : 𝓕.Rational M) (sub : ∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (N n ^ k * M n))
    (share : Tendsto (fun n => (K n).rank / (N n ^ k * M n).rank) 𝓕.𝒰 (𝓝 σ)) (s : 0 < σ) :
    𝓕.Rational K ∧ σ • 𝓕.cls K ≼ (σ * k) • 𝓕.cls N + 𝓕.cls M + (2 * quotientConst * b * √k) • 𝓕.rulings := by
  choose S A e using fun n => (N n ^ k * M n).exists_rep
  simp only [← e, Sys.isSub_sys_iff, skolem] at sub
  obtain ⟨C, c⟩ := sub
  replace share : Tendsto (fun n => exc (C n) (A n) / exc (S n) (A n)) 𝓕.𝒰 (𝓝 σ) := share.congr' (c.mono fun n h => by simp only [← e, ← h.2.2, Sys.rank_sys])
  have eq : (fun n => sys (S n) (A n)) = N ^ k * M := funext e
  have r : 𝓕.Rational fun n => sys (S n) (A n) := eq ▸ (x.rational.pow k).mul m
  have c' := c.mono fun _ h => h.imp_right And.left
  have le := cls_pieces r c' share
  have ⟨r₁, r₂, _⟩ := r.pieces c' share
  rw [cls_congr (c.mono fun _ h => h.2.2), eq, cls_mul (x.rational.pow k) m, cls_pow x.rational] at le
  refine ⟨r₁ s |>.congr (c.mono fun _ h => h.2.2), numLe_add_rulings.2 fun α a => ?_⟩
  replace le := a.dot_mono le
  simp only [map_add, map_smul, smul_eq_mul] at le ⊢
  have d := a.total_nonneg
  have q := quotientConst_pos
  have b0 := x.nonneg
  obtain rfl | lt := (le_of_tendsto share (c.mono fun n h => div_le_one_of_le₀ (by gcongr; exact h.2.1) (exc_nonneg ..))).eq_or_lt
  · linarith [show 0 ≤ 2 * quotientConst * b * √k * 𝓕.dot 𝓕.rulings α by positivity]
  have p := sub_pos.2 lt
  have h := numLe_add_rulings.1 (x.cls_le_quotient (k := k) m.over (r₂ lt) (σ := ((1 - σ) / 2) ^ 2) (by positivity) (by
    filter_upwards [c, r.over, share.eventually_le_const (show σ < 1 - ((1 - σ) / 2) ^ 2 by nlinarith)] with n c o h
    refine ⟨⟨_, _, _, inf_le_right.trans le_sup_left, rfl, e n⟩, ?_⟩
    rw [div_le_iff₀ (Sys.over_sys.1 o).2.2] at h
    rw [← e, Sys.rank_sys, Sys.rank_sys, Hulls.exc_sup_eq_sub_of_le c.2.1]
    linarith)) α a
  rw [Real.sqrt_div k.cast_nonneg, Real.sqrt_sq (by positivity), map_smul, smul_eq_mul] at h
  linarith [mul_le_mul_of_nonneg_left h p.le,
    show (1 - σ) * (quotientConst * b * (√k / ((1 - σ) / 2)) * 𝓕.dot 𝓕.rulings α) = 2 * quotientConst * b * √k * 𝓕.dot 𝓕.rulings α by field_simp]

variable (x : 𝓕.NormLe N b) (v : 𝓕.Box V fun _ => t) (b0 : 0 < b) (e0 : 0 < e) (e1 : e ≤ 1) (lo : b ≤ e ^ 2 * t) (hi : t ≤ e ^ 2 * (k * b))
include x v b0 e0 lo

theorem le_dim_pow (k : ℕ) : k * (k - 1) * (𝓕.vol (𝓕.cls N) - 1120 * e * b ^ 2) ≤ 𝓕.dim (V * N ^ k) := by
  induction k with
  | zero => simpa using v.mild.dim_nonneg
  | succ k ih =>
    have := x.le_growth (k := k) x v b0 e0 lo (v.mild.mul (x.mild.pow k)) zero_le_one (by simp)
    rw [pow_succ N, ← mul_assoc]
    push_cast [vol_eq_dot] at ih ⊢
    linarith

include e1 hi

theorem dim_le_hull_vol : 𝓕.dim (V * N ^ k) ≤ 𝓕.hull (V * N ^ k) (k ^ 2 * 𝓕.vol (𝓕.cls N)) + (99 + 96 * quotientConst) * e * (k * b) ^ 2 := by
  have q := quotientConst_pos
  have v0 := (Nef.cls (𝓕 := 𝓕) N).vol_nonneg
  have bK : b ≤ e ^ 2 * (e ^ 2 * (k * b)) := by grw [← hi, ← lo]
  have K0 : 0 < k * b := pos_of_mul_pos_right (pos_of_mul_pos_right (b0.trans_le bK) (sq_nonneg e)) (sq_nonneg e)
  have root : b * √k ≤ e ^ 2 * (k * b) := (abs_le_of_sq_le_sq' (by rw [mul_pow, Real.sq_sqrt k.cast_nonneg]; nlinarith) (by positivity)).2
  have o := (v.mild.mul (x.mild.pow k)).over
  have l : 0 < k ^ 2 * 𝓕.vol (𝓕.cls N) + e * (k * b) ^ 2 := by positivity
  obtain ⟨T, small, near⟩ := ((eventually_width_le_of_mem (𝓕 := 𝓕) .univ (by positivity : 0 < e ^ 2 * (k * b))).and
    ((tendsto_hullOver .univ o l.le).eventually_le_const (lt_add_of_pos_right _ (by positivity : 0 < e ^ 3 * (k * b) ^ 2 / 2)))).exists
  obtain ⟨K, σ, m⟩ := T.exists_minimises .univ o l.le
  have R0 := sq_nonneg (4 * (k * b))
  have σ0 : 0 ≤ σ := ge_of_tendsto' m.share fun _ => div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _)
  have share : σ * 𝓕.hullOver .univ K ((4 * (k * b)) ^ 2) ≤ 6 * (1 + quotientConst) * e * (4 * (k * b)) ^ 2 := by
    obtain rfl | s := σ0.eq_or_lt
    · rw [zero_mul]; positivity
    have comm (n) : N n ^ k * (T.sys * V) n = T.sys n * (V * N ^ k) n := by simp only [Pi.mul_apply, Pi.pow_apply]; ac_rfl
    have ⟨r, le⟩ := cls_sub_le (k := k) (K := K) x (T.rational.mul v.even.rational) (by simpa only [comm] using m.isSub) (by simpa only [comm] using m.share) s
    grw [price_hullOver_le_of_nonneg r.over R0]
    gcongr
    obtain ⟨C, c⟩ : ∃ C, C = 2 + 2 * quotientConst := ⟨_, rfl⟩
    have C0 : 0 < C := by linarith
    replace le : σ • 𝓕.cls K ≼ (σ * k) • 𝓕.cls N + (C * e ^ 2 * (k * b)) • 𝓕.rulings := numLe_add_rulings.2 fun α a => by
      have h := numLe_add_rulings.1 le α a
      have : 𝓕.cls (T.sys * V) ≤ (2 * (e ^ 2 * (k * b))) • 𝓕.rulings := by
        rw [(T.box.mul v).cls_eq, rulings, Finset.smul_sum]
        exact Finset.sum_le_sum fun i h => smul_le_smul_of_nonneg_right (by rw [Pi.add_apply]; linarith [small i h]) (𝓕.nef_ruling i).nonneg
      replace this := a.dot_mono this
      simp only [map_add, map_smul, smul_eq_mul, dot_comm α 𝓕.rulings, c] at h this ⊢
      linarith [mul_le_mul_of_nonneg_left root (mul_nonneg q.le a.total_nonneg)]
    have vol := (le ((Nef.cls K).smul s.le)).trans ((dot_comm ..).trans_le (le (((Nef.cls N).smul (by positivity)).add (𝓕.nef_rulings.smul (by positivity)))))
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, dot_comm (𝓕.cls N) 𝓕.rulings, dot_rulings_self, dot_rulings_cls x.rational] at vol
    grw [x.upperLe.deg_le, x.upperLe.deg_le] at vol
    have bog := hull_pow_le r l.le
    rw [← hullOver_univ r.over l.le, volume_eq_vol (.cls K), Fintype.card_fin] at bog
    have full := m.deficit_le o l.le
    have s1 : σ ≤ 1 := le_of_tendsto m.share (m.isSub.mono fun _ h => div_le_one_of_le₀ h.rank_le (Sys.rank_nonneg _))
    generalize 𝓕.hullOver .univ K _ = H at bog full
    obtain ⟨Λ, eΛ⟩ : ∃ Λ, k ^ 2 * 𝓕.vol (𝓕.cls N) + e * (k * b) ^ 2 = Λ := ⟨_, rfl⟩
    rw [eΛ] at bog full near l
    replace bog : 2 * H - Λ ≤ 𝓕.vol (𝓕.cls K) := le_of_mul_le_mul_right (by norm_num at bog; linarith [sq_nonneg (H - Λ)]) l
    replace full : σ * (σ * (Λ - H)) ≤ 1 * (e ^ 3 * (k * b) ^ 2 / 2) := by grw [← s1]; gcongr; linarith
    replace bog := mul_le_mul_of_nonneg_left bog (sq_nonneg σ)
    subst eΛ
    simp only [vol_eq_dot] at bog full
    have : σ ^ 2 ≤ 2 * C * σ * e + C ^ 2 * e ^ 2 * e + e ^ 2 := le_of_mul_le_mul_right (by linarith) (by positivity : 0 < e * (k * b) ^ 2)
    have a := mul_le_mul_of_nonneg_left e1 (sq_nonneg (C * e))
    have b := mul_le_mul_of_nonneg_left (by nlinarith only [c, q] : 1 ≤ C ^ 2) (sq_nonneg e)
    have := (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (C * e)] : (σ - C * e) ^ 2 ≤ (2 * C * e) ^ 2) (by positivity)).2
    subst c
    linarith
  have a := m.hullOver_le o l.le R0
  have c := hullOver_le_add (s := .univ) o (by positivity : 0 ≤ k ^ 2 * 𝓕.vol (𝓕.cls N)) (le_add_of_nonneg_right (by positivity : 0 ≤ e * (k * b) ^ 2))
  have d := (v.even.spread.mul (x.upperLe.spread.pow k)).dim_le_hull (r := 4 * (k * b)) fun i => by
    grw [deg_mul v.even.rational (x.rational.pow k), deg_pow x.rational, x.upperLe.deg_le, show 𝓕.deg V i = t from congrFun v.even.deg_eq i, hi, e1]; linarith
  rw [← hullOver_univ o (by positivity)] at d ⊢
  have p (n : ℕ) (h : n ≠ 0) := mul_le_mul_of_nonneg_right (pow_le_of_le_one e0.le e1 h) (sq_nonneg (k * b))
  linarith [p 3 (by simp), p 4 (by simp), mul_le_mul_of_nonneg_left bK K0.le, mul_nonneg σ0 l.le, mul_nonneg e0.le (sq_nonneg (k * b))]

theorem vol_le_dim : k ^ 2 * 𝓕.vol (𝓕.cls N) ≤ 𝓕.dim (V * N ^ k) + 1122 * e * (k * b) ^ 2 := by
  have bK : b ≤ e * (k * b) := by nth_grw 1 [lo, hi, ← mul_assoc, ← pow_add, pow_le_of_le_one e0.le e1 (by simp)]
  have := le_dim_pow x v b0 e0 lo k
  rw [vol_eq_dot] at this ⊢
  linarith [mul_le_mul_of_nonneg_left bK (by positivity : 0 ≤ k * b), mul_le_mul_of_nonneg_left (dot_le_sq x x) k.cast_nonneg, show 0 ≤ k * e * b ^ 2 by positivity]

end Rate

theorem NormLe.abs_dim_pow_sub_le (x : 𝓕.NormLe N b) (v : 𝓕.Box V fun _ => t) (b0 : 0 < b) (e0 : 0 < e) (e1 : e ≤ 1) (lo : b ≤ e ^ 2 * t)
    (hi : t ≤ e ^ 2 * (k * b)) : |𝓕.dim (V * N ^ k) - k ^ 2 * 𝓕.vol (𝓕.cls N)| ≤ rateConst * e * (k * b) ^ 2 := by
  have p : 0 ≤ e * (k * b) ^ 2 := by positivity
  have := price_hull_le_parameter₂ (v.mild.mul (x.mild.pow k)).over (mul_nonneg (sq_nonneg (k : ℝ)) (Nef.cls (𝓕 := 𝓕) N).vol_nonneg)
  rw [rateConst, abs_le]
  constructor <;> linarith [Rate.dim_le_hull_vol x v b0 e0 e1 lo hi, Rate.vol_le_dim x v b0 e0 e1 lo hi, mul_nonneg quotientConst_pos.le p]

theorem NormLe.abs_hull_pow_sub_le' (x : 𝓕.NormLe N b) (v : 𝓕.Box V fun _ => t) (b0 : 0 < b) (e0 : 0 < e) (e1 : e ≤ 1) (lo : b ≤ e ^ 2 * t)
    (hi : t ≤ e ^ 2 * (k * b)) (l : 0 ≤ Λ) : |𝓕.hull (V * N ^ k) Λ - min (k ^ 2 * 𝓕.vol (𝓕.cls N)) Λ| ≤ rateConst * e * (k * b) ^ 2 := by
  have p : 0 ≤ e * (k * b) ^ 2 := by positivity
  have m := v.mild.mul (x.mild.pow k)
  have v0 := mul_nonneg (sq_nonneg (k : ℝ)) (Nef.cls (𝓕 := 𝓕) N).vol_nonneg
  have := Rate.dim_le_hull_vol x v b0 e0 e1 lo hi
  have := Rate.vol_le_dim x v b0 e0 e1 lo hi
  have := mul_nonneg quotientConst_pos.le p
  rw [rateConst, abs_le]
  obtain h | h := le_total (k ^ 2 * 𝓕.vol (𝓕.cls N)) Λ
  · rw [min_eq_left h]
    constructor <;> linarith [price_hull_le_parameter₂ m.over v0, hull_mono m.over v0 h, m.hull_le l]
  · have a := hullOver_le_add (s := .univ) m.over l h
    rw [hullOver_univ m.over l, hullOver_univ m.over v0] at a
    rw [min_eq_right h]
    constructor <;> linarith [price_hull_le_parameter₂ m.over l]

theorem NormLe.abs_hull_pow_sub_le (x : 𝓕.NormLe N b) (v : 𝓕.Box V fun _ => t) (p : 0 < b) (lo : b ≤ t) (hi : t ≤ k * b) (l : 0 ≤ Λ) :
    |𝓕.hull (V * N ^ k) Λ - min (k ^ 2 * 𝓕.vol (𝓕.cls N)) Λ| ≤ rateConst * (k * b) ^ 2 * ((b / t) ^ rateExp + (t / (k * b)) ^ rateExp) := by
  have t0 := p.trans_le lo
  have K0 := t0.trans_le hi
  have := rateConst_pos
  simp only [rateExp, ← Real.sqrt_eq_rpow]
  grw [x.abs_hull_pow_sub_le' (e := max √(b / t) √(t / (k * b))) v p (by positivity) (by simp only [max_le_iff, Real.sqrt_le_one, div_le_one, and_self, *])
    ((div_le_iff₀ t0).1 (Real.sqrt_le_iff.1 (le_max_left ..)).2) ((div_le_iff₀ K0).1 (Real.sqrt_le_iff.1 (le_max_right ..)).2) l,
    max_le_add_of_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), mul_right_comm]

end
end Maass.Varieties
