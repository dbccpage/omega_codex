import Gln.GaussianModel.RankTwo.Descent.Pairing.QuotientDegrees
import Gln.GaussianModel.RankTwo.Descent.Frames.GenericSurface

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {X Y Z P P' V : ∀ n, Sys (Ω n)} {a c : Fin 2 → ℝ} {b d e t w θ Λ : ℝ}

theorem SlopesAbove.liesIn (h : 𝓕.SlopesAbove Z b e) (z : 𝓕.Rational Z) (e0 : 0 ≤ e) (i : 𝓕.LiesIn Y Z w t) :
    w * 𝓕.dot 𝓕.rulings (𝓕.cls Y) + (1 - w) * b ≤ 𝓕.dot 𝓕.rulings (𝓕.cls Z) + e + t := by
  obtain ⟨T, r, l, sub, share⟩ := i
  obtain ⟨Q, ⟨-, w1⟩, -, q, quot, rest, cl, -⟩ := (r.mul z).exists_quot sub share
  have a := (𝓕.nef_rulings).dot_mono cl
  simp only [cls_mul r z, map_add, map_smul, smul_eq_mul] at a
  suffices (1 - w) * (b - 𝓕.dot 𝓕.rulings (𝓕.cls Q)) ≤ e by linarith
  obtain rfl | lt := w1.eq_or_lt
  · simpa
  refine le_of_tendsto (x := 𝓝[<] (1 - w)) ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _) ?_
  filter_upwards [Ioo_mem_nhdsLT (sub_pos.2 lt)] with σ ⟨σ0, σ1⟩
  refine (le_div_iff₀' σ0).1 (sub_le_comm.1 (h T Q σ σ0 r.over (q lt) ?_))
  filter_upwards [quot, rest.eventually_const_le σ1, (r.mul z).over] with n a b o using ⟨a, (le_div_iff₀ o.pos).1 b⟩

theorem LiesIn.mul_right (h : 𝓕.LiesIn Y Z w t) (p : 𝓕.Over P) : 𝓕.LiesIn (Y * P) (Z * P) w t := by
  obtain ⟨T, r, l, sub, share⟩ := h
  refine ⟨T, r, l, ?_, share.congr' (p.mono fun n o => by have := o.pos; simp only [Pi.mul_apply, Sys.rank_mul]; field_simp)⟩
  filter_upwards [sub, p] with n s o
  simpa only [Pi.mul_apply, mul_assoc] using s.mul_right o.source

theorem LiesIn.embeds (h : 𝓕.LiesIn Y Z w t) (w0 : 0 < w) (z : 𝓕.Rational Z) (v : 𝓕.Rational V)
    (e : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, Sys.Embeds (𝓕.const n) ε (Z n) (V n)) : ∃ Y', 𝓕.LiesIn Y' V w t ∧ 𝓕.cls Y ≤ 𝓕.cls Y' := by
  obtain ⟨T, r, l, sub, share⟩ := h
  obtain ⟨-, -, y, -⟩ := (r.mul z).exists_quot sub share
  obtain ⟨ε, -, lim, e⟩ := exists_slow_pos e
  have h : ∀ᶠ n in 𝓕.𝒰, ∃ (Q : (Ω n).Sub Unit) (K : Sys (Ω n)), 𝓕.const n Q ∧ Q ≠ ⊥ ∧ K.IsSub (𝓕.const n) (T n * sys Q ⊥ * V n) ∧ 0 < K.rank ∧
      |K.rank / (T n * sys Q ⊥ * V n).rank - (Y n).rank / (T n * Z n).rank| ≤ 3 * ε n ∧ Sys.Covers (𝓕.const n) (8 * ε n / (w / 2)) K (Y n) := by
    filter_upwards [e, (r.mul z).over, (r.mul v).over, sub, share.eventually_const_le (half_lt_self w0),
      lim.eventually_lt_const (show 0 < w / 8 by positivity)] with n e z v sub low small
    simp only [mul_right_comm (T n) _ (V n)]
    exact (mul_comm (Z n) _ ▸ mul_comm (V n) _ ▸ e.mul_right (T n)).sub (𝓕.term n).rich z v sub ((le_div_iff₀ z.pos).1 low) (by linarith)
  obtain ⟨Q, h⟩ := Filter.skolem.1 h
  obtain ⟨K, h⟩ := Filter.skolem.1 h
  have o : 𝓕.Over fun n => sys (Q n) ⊥ := h.mono fun n h => Sys.over_const h.1 h.2.1
  obtain ⟨q, zero⟩ := o.rational (a := 0) fun i Λ => o.tilt_le Λ.cast_nonneg <| h.mono fun n h => by
    simp [Height.tilt_const _ h.1 (Class.bot _) (𝓕.mul_unit_nonneg_for_price Λ.cast_nonneg n)]
  have share' : Tendsto (fun n => (K n).rank / (T n * sys (Q n) ⊥ * V n).rank) 𝓕.𝒰 (𝓝 w) := share.congr_dist <|
    squeeze_zero' (.of_forall fun _ => dist_nonneg) (h.mono fun n h => (abs_sub_comm ..).trans_le h.2.2.2.2.1) (by simpa using lim.const_mul 3)
  have sub' := h.mono fun _ h => h.2.2.1
  obtain ⟨-, -, k, -⟩ := ((r.mul q).mul v).exists_quot sub' share'
  refine ⟨K, ⟨_, r.mul q, ?_, sub', share'⟩, Covers.cls_le (fun δ p => ?_) (k w0) (y w0)⟩
  · rw [cls_mul r q, map_add, dot_rulings_cls q]; simp only [Pi.zero_apply] at zero; linarith [zero 0, zero 1]
  · filter_upwards [h, ((lim.const_mul 8).div_const (w / 2)).eventually_le_const (u := δ) (by simpa)] with n h l using h.2.2.2.2.2.mono l

theorem Extremal.hull_mul_le_vol (x : 𝓕.Extremal X θ) (p : 𝓕.Rational P) (p' : 𝓕.Rational P') (v : 𝓕.Box V a)
    (e : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, Sys.Embeds (𝓕.const n) ε (P n * P' n) (V n)) (tight : a 0 + a 1 ≤ 𝓕.dot 𝓕.rulings (𝓕.cls P + 𝓕.cls P'))
    {η : 𝓕.Cl} (nef : Nef η) (l : ∀ ρ, 𝓕.dot ρ (𝓕.cls P) = 𝓕.dot ρ (η + ∑ i, c i • 𝓕.ruling i)) (dη : 𝓕.dot 𝓕.rulings η + 2 ≤ d)
    (low : ∀ i, b ≤ c i) (b1 : 1 ≤ b) (big : (c 0 + d) * (c 1 + d) ≤ b * (c 0 + c 1 - 1)) (Λ0 : 0 ≤ Λ) :
    𝓕.hull (X * P) Λ ≤ 𝓕.vol (𝓕.cls X + η + ∑ i, c i • 𝓕.ruling i) + (4 + 10 * Λ) * θ ^ 2 := by
  have r := x.rational; have θ0 := x.pos
  obtain ⟨lower, upper⟩ := x.slopesAbove
  have total := upper 1 X 1 one_pos (by simp) r (.of_forall fun n => by simpa using ⟨_, _, _, inf_le_right, (X n).sys_source, (X n).sys_source⟩)
  have n := (Nef.cls X).add nef
  have eq (ρ) : 𝓕.dot ρ (𝓕.cls (X * P)) = 𝓕.dot ρ (𝓕.cls X + η + ∑ i, c i • 𝓕.ruling i) := by rw [cls_mul r p, map_add, l, ← map_add, add_assoc]
  replace dη : 𝓕.dot 𝓕.rulings (𝓕.cls X + η) ≤ d := by rw [map_add]; linarith [x.deg]
  generalize 𝓕.cls X + η = ξ at n eq dη ⊢
  have vol : 𝓕.vol (𝓕.cls (X * P)) = 𝓕.vol (ξ + ∑ i, c i • 𝓕.ruling i) := by rw [vol_eq_dot, eq, dot_comm, eq, vol_eq_dot]
  have pos {ξ : 𝓕.Cl} (h : 0 ≤ ξ) (i) : 0 ≤ 𝓕.degree i ξ := by simpa using degree_mono i h
  have deg (i) : 𝓕.degree i (ξ + ∑ i, c i • 𝓕.ruling i) = c i + 𝓕.degree i ξ := by fin_cases i <;> simp [degree_ruling, add_comm]
  have p0 := pos n.nonneg 0; have p1 := pos n.nonneg 1; have l0 := low 0; have l1 := low 1
  have D : c 0 + c 1 - 1 ≤ 𝓕.dot 𝓕.rulings (𝓕.cls (X * P)) - 2 * θ := by rw [eq, dot_rulings, deg, deg]; linarith [x.small]
  rw [dot_rulings] at dη
  refine ((r.mul p).hull_le_vol (θ := 2 * θ) (E := 10 * θ ^ 2) (by positivity) (by linarith) (fun ρ z => ?_) (fun Y w t w0 i => ?_) Λ0).trans_eq (by rw [vol]; ring)
  · have q0 := pos z 0; have q1 := pos z 1
    refine le_trans (b := b * 𝓕.dot 𝓕.rulings ρ) (mul_le_mul_of_nonneg_right ((div_le_iff₀ (by linarith)).2 ?_) (by rw [dot_rulings]; positivity)) ?_
    · grw [← D, ← big, vol, vol_eq_dot, dot_self_le_degrees, deg, deg, mul_div_cancel_left₀ _ two_ne_zero]
      gcongr <;> linarith
    have := n.dot_mono z
    rw [dot_comm (𝓕.cls _), eq, dot_comm ρ]
    simp [dot_ruling, dot_rulings] at this ⊢
    linear_combination this + 𝓕.degree 1 ρ * l0 + 𝓕.degree 0 ρ * l1
  have ⟨T, rt, _, sub, share⟩ := i
  obtain ⟨-, ⟨-, w1⟩, y, -⟩ := (rt.mul (r.mul p)).exists_quot sub share
  obtain ⟨Y', i, le⟩ := (i.mul_right p'.over).embeds w0 ((r.mul p).mul p') (r.mul v.even.rational) fun ε p => (e ε p).mono fun n e => by
    simpa only [Pi.mul_apply, mul_comm _ (X n), mul_assoc (X n)] using e.mul_right (X n)
  have h₁ := (lower.mul_box r.over v).liesIn (r.mul v.even.rational) (by positivity) i
  have h₂ := (upper.mul_box r.over v).liesIn (r.mul v.even.rational) (by positivity) i
  have h := (𝓕.nef_rulings).dot_mono le
  simp only [cls_mul r v.even.rational, cls_mul (y w0) p', cls_mul r p, map_add, map_sub, dot_rulings_cls v.even.rational, v.even.deg_eq] at h₁ h₂ h tight ⊢
  obtain m | m := min_choice w (1 - w) <;> rw [m]
  · linear_combination h₂ + x.deg + w * (h + tight + total) + 5 * θ ^ 2 * w1
  · linear_combination h₁ + x.deg + w * (h + tight + total) + 5 * θ ^ 2 * w1 + sq_nonneg θ

end Maass.Varieties
