import Gln.GaussianModel.MaassForms.Variety.Roof.IteratedCuts

namespace Maass.Roofs
open GaussianFoundations GaussianFoundations.Galois Filter Topology Varieties Set

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  [Nonempty ι] {X Y B : ∀ n, Sys (Ω n)} {ξ η : 𝓕.Cl} {ε δ v w c T : ℝ}

local notation "d" => Fintype.card ι

theorem one_le_power_rulings : 1 ≤ power 𝓕.rulings := by
  simpa [inter_prod_ruling, power] using inter_prod_mono (s := .univ) (fun i _ => 𝓕.nef_ruling i) (fun _ _ => 𝓕.nef_rulings)
    fun _ => Finset.single_le_sum fun i _ => (𝓕.nef_ruling i).nonneg

theorem le_power_box (b : 𝓕.Box B fun _ => ε) (e : 0 < ε) : ε ^ d ≤ power (𝓕.cls B) := by
  grw [cls_box b, power_smul, ← one_le_power_rulings, mul_one]

theorem reaches_of_moving (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (h : ∀ᶠ k in 𝓕.slow, ∀ ξ, Nef ξ → 0 ≤ along ξ (𝓕.up k (𝓕.cls Y - 𝓕.cls X)))
    (e : 0 < ε) : Reaches 𝓕 ε X Y := by
  obtain ⟨B, b⟩ := 𝓕.exists_box fun _ => (half_pos e).le
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ > 0, δ < ε / 2 ∧ δ < (ε / 2) ^ d := exists_small ((small_lt (half_pos e)).and (small_lt (by positivity)))
  exact (((flow (φ := fun t => (ε / 2) ^ d - t * δ) (ψ := fun _ => -δ) b.even.rational x y (fun t => (hasDerivAt_mul_const δ).const_sub _) (by fun_prop)
    (fun t m => by grw [m.2]; linarith) (by simpa using le_power_box b (half_pos e)) d0
    fun _ _ => h.mono fun k h ξ n _ _ => (neg_add_cancel δ).trans_le (mul_nonneg (by simp) (h ξ n))).trans
      (roof_mul_of_cls_le_smul_rulings y b.even.rational (cls_box b).le) x (y.mul b.even.rational) y).mono (by linarith) le_rfl).reaches x.over

theorem precedes_of_along (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (h : ∀ᶠ k in 𝓕.slow, ∀ ξ, Nef ξ → 0 ≤ along ξ (𝓕.up k (𝓕.cls Y - 𝓕.cls X))) :
    𝓕.Precedes X Y := by
  refine precedes_iff.2 fun ε e => ?_
  filter_upwards [eventually_scale (𝓕 := 𝓕) (fun 𝓖 k => ∀ ξ, Nef ξ → 0 ≤ along ξ (𝓖.cls (bundle k Y) - 𝓖.cls (bundle k X))) (by
    filter_upwards [h, lifts x, lifts y] with k h x y; rwa [x.cls, y.cls, ← map_sub]), lifts x, lifts y] with k h x y
  refine reaches_of_moving x.rational y.rational ?_ e
  filter_upwards [h, lifts x.rational, lifts y.rational] with l h x y
  rwa [bundle_mul, bundle_mul, x.cls, y.cls, ← map_sub] at h

theorem _root_.Maass.Varieties.precedes_of_cls_le (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (h : 𝓕.cls X ≤ 𝓕.cls Y) : 𝓕.Precedes X Y :=
  precedes_of_along x y ((up_mono h).mono fun _ l _ n => by simpa using along_mono_right n l)

theorem HasResidualClass.exact (h : HasResidualClass 𝓕 ε Y (X * B) v) (b : 𝓕.Box B fun _ => ε) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) :
    ∃ᶠ k in 𝓕.slow, ∃ Z, (𝓕.scale k).Rational Z ∧ (𝓕.scale k).Precedes (bundle k X * Z) (bundle k Y) ∧ v ≤ power ((𝓕.scale k).cls Z) := by
  refine h.mp ?_
  filter_upwards [lifts x, lifts y, b.slow] with k x y b ⟨Z, z, r, p⟩
  rw [bundle_def] at b
  rw [map_mul, mul_right_comm] at r
  have := r.cls_le ((x.rational.mul z).over.mul b.even.over)
  rw [cls_mul (x.rational.mul z) b.even.rational, cls_box b] at this
  exact ⟨Z, z, precedes_of_cls_le (x.rational.mul z) y.rational (le_of_add_le_add_right this), p⟩

theorem exact_of_surplus (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (v0 : 0 < v) (h : ∀ w ∈ Ioo 0 v, ∀ ε > 0, HasResidualClass 𝓕 ε Y X w) (e : 0 < ε) :
    ∃ᶠ k in 𝓕.slow, ∃ Z, (𝓕.scale k).Rational Z ∧ (𝓕.scale k).Precedes (bundle k X * Z) (bundle k Y) ∧ v - ε ≤ power ((𝓕.scale k).cls Z) := by
  obtain ⟨w, lo, hi⟩ := exists_between (max_lt v0 (sub_lt_self v e))
  obtain ⟨w0, lo⟩ := max_lt_iff.1 lo
  obtain ⟨C, below⟩ := exists_below (𝓕.cls Y + (1 : ℝ) • 𝓕.rulings)
  obtain ⟨s, s0, sub, s1, small⟩ : ∃ s > 0, Subtracts ι C w 2⁻¹ s ∧ s < 1 ∧ v - ε < w - d * (s * bound ι C) - 2⁻¹ * s :=
    exists_small ((eventually_subtracts ι C w0 (by simp)).and ((small_lt one_pos).and (small_lt (by simpa))))
  obtain ⟨B, b⟩ := 𝓕.exists_box fun _ => s0.le
  refine HasResidualClass.exact (.of_frequently ((h w ⟨w0, hi⟩ _ (half_pos s0)).mp ?_)) b x y
  filter_upwards [below, lifts x, lifts y, lifts b.even.rational, lift_rulings 𝓕] with k below x y b' o ⟨Z, z, r, p⟩
  have bz := below _ (.cls Z) (by
    rw [map_add, map_smul, o, ← y.cls]
    exact (((mul_comm _ Z ▸ r).of_mul_left z.over x.even.over).mono (by linarith)).cls_le z.over)
  have bb := below_cls (C := s) b'.rational (by simp [b'.deg, b.even.deg_eq])
  rw [map_mul]
  exact ((sub z b'.rational bz p bb).after r x.rational b'.rational y.rational z).mono (by linarith) (by grw [bz.along_le bb s0, ← p]; exact small.le)

theorem hasResidualClass_of_lt_power_sub_along (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (w0 : 0 < w) (h : w < power (𝓕.cls Y) - d * along (𝓕.cls Y) (𝓕.cls X)) (e : 0 < ε) :
    HasResidualClass 𝓕 ε Y X w := by
  have := continuous_along (𝓕.cls Y) 𝓕.rulings (𝓕.cls X)
  obtain ⟨δ, d0, d1, small⟩ : ∃ δ > 0, δ < ε ∧ w < power (𝓕.cls Y) - (d * along (𝓕.cls Y + δ • 𝓕.rulings) (𝓕.cls X) + δ) :=
    exists_small ((small_lt e).and (small_lt (by simpa) continuous_const (continuous_const.sub ((this.const_mul _).add continuous_id))))
  have nef := (Nef.cls Y).add (𝓕.nef_rulings.smul d0.le)
  have a0 := along_nonneg nef (.cls X)
  refine one_mul Y ▸ (flow (φ := fun t => power (𝓕.cls Y) - t * (d * along (𝓕.cls Y + δ • 𝓕.rulings) (𝓕.cls X) + δ)) y x .one
    (fun t => (hasDerivAt_mul_const _).const_sub _) continuous_const (fun t m => by grw [m.2]; linarith) (by simp) d0 fun t m => ?_).mono d1.le (by linarith)
  rw [cls_one, zero_sub, smul_neg, ← sub_eq_add_neg]
  filter_upwards [nef.up, (Nef.cls (𝓕 := 𝓕) X).up, lift_along (𝓕.cls Y + δ • 𝓕.rulings) (𝓕.cls X),
    up_mono (add_le_add (sub_le_self (𝓕.cls Y) ((Nef.cls X).smul m.1).nonneg) (le_refl (δ • 𝓕.rulings)))] with k a b e l ξ n l' _
  rw [map_neg, map_neg, ← e]
  linear_combination (d : ℝ) * along_mono n a (l'.trans l) b

theorem surplus_of_moving (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (p : 0 < c)
    (h : ∀ᶠ k in 𝓕.slow, ∀ ξ, Nef ξ → c * power ξ ^ (1 - (d : ℝ)⁻¹) ≤ along ξ (𝓕.up k (𝓕.cls Y - 𝓕.cls X))) (m : w ∈ Ioo 0 (c ^ d)) (e : 0 < ε) :
    HasResidualClass 𝓕 ε Y X w := by
  obtain ⟨a, a0, rfl⟩ : ∃ a > 0, a ^ d = w := ⟨_, Real.rpow_pos_of_pos m.1 _, Real.rpow_inv_natCast_pow m.1.le Fintype.card_ne_zero⟩
  have gap := sub_pos.2 (lt_of_pow_lt_pow_left₀ _ p.le m.2)
  have n0 : 0 < d := Fintype.card_pos
  obtain ⟨B, b⟩ := 𝓕.exists_box fun _ => (half_pos e).le
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ > 0, δ < ε / 2 ∧ δ < d * (c - a) * (ε / 2) ^ (d - 1) := exists_small ((small_lt (half_pos e)).and (small_lt (by positivity)))
  refine ((flow (φ := fun t => (ε / 2 + t * a) ^ d) b.even.rational x y (fun t => ((hasDerivAt_mul_const a).const_add _).fun_pow _) (by fun_prop)
    (fun t ⟨_, _⟩ => by positivity) (by simpa using le_power_box b (half_pos e)) d0 fun t ⟨_, _⟩ => h.mono fun k h ξ n _ l => ?_).trans
      (roof_mul_of_cls_le_smul_rulings y b.even.rational (cls_box b).le) x (y.mul b.even.rational) y).mono (by linarith) (by gcongr; linarith)
  have u := Real.rpow_le_rpow (by positivity) l (sub_nonneg.2 (Nat.cast_inv_le_one d))
  rw [← Real.rpow_natCast_mul (by positivity), show d * (1 - (d : ℝ)⁻¹) = (d - 1 : ℕ) by rw [Nat.cast_pred n0]; field_simp, Real.rpow_natCast] at u
  have : d * (c - a) * (ε / 2) ^ (d - 1) ≤ d * (c - a) * (ε / 2 + t * a) ^ (d - 1) := by gcongr; exact le_add_of_nonneg_right (by positivity)
  linear_combination d2 + this + d * c * u + (d : ℝ) * h ξ n

theorem reaches_diskant (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (n : Nef η) (cx : 𝓕.cls X = T • η) (l : 𝓕.cls Y ≤ η) (t0 : 0 ≤ T) (t1 : T < 1)
    (h : power η - power (𝓕.cls Y) < (1 - T) ^ d * power η) (pos : 0 < ε) : Reaches 𝓕 ε X Y := by
  obtain ⟨e, e0, room⟩ := exists_between (sub_pos.2 h)
  obtain ⟨δ, d0, d1, small⟩ : ∃ δ > 0, δ < ε ∧ d * T * along (η + δ • 𝓕.rulings) η + δ < d * T * power η + e :=
    exists_small ((small_lt pos).and (small_lt (by simpa [along_self]) (((continuous_along ..).const_mul _).add continuous_id)))
  have p0 := power_nonneg n
  have gap := sub_pos.2 t1
  have nef := n.add (𝓕.nef_rulings.smul d0.le)
  refine one_mul Y ▸ ((flow (φ := fun t => power (𝓕.cls Y) - power η + ((1 - t * T) ^ d * power η - t * e)) y x .one
    (fun t => (((((hasDerivAt_mul_const T).const_sub 1).fun_pow _).mul_const _).fun_sub (hasDerivAt_mul_const e)).const_add _) (by fun_prop)
    (fun t m => ?_) (by simp) (mul_pos gap d0) fun t m => ?_).mono (by nlinarith) le_rfl).reaches x.over
  all_goals have lo : 1 - T ≤ 1 - t * T := by grw [m.2, one_mul]
  · linear_combination room + power η * pow_le_pow_left₀ gap.le lo d + e * m.2
  have z := gap.le.trans lo
  have le : 𝓕.cls Y + t • (𝓕.cls 1 - 𝓕.cls X) + ((1 - T) * δ) • 𝓕.rulings ≤ (1 - t * T) • (η + δ • 𝓕.rulings) :=
    (add_le_add (add_le_add l le_rfl) (smul_rulings_le (mul_le_mul_of_nonneg_right lo d0.le))).trans_eq (by rw [cls_one, cx]; module)
  filter_upwards [(nef.smul z).up, n.up, lift_along ((1 - t * T) • (η + δ • 𝓕.rulings)) η, up_mono le] with k a b eq l ξ x l' _
  have u := along_mono x a (l'.trans l) b
  have v := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := d - 1) z (sub_le_self _ (mul_nonneg m.1 t0)))
    (sub_nonneg.2 (along_mono n nef (le_add_of_nonneg_right (𝓕.nef_rulings.smul d0.le).nonneg) n))
  rw [eq, along_smul] at u
  rw [along_self] at v
  simp only [cls_one, cx, zero_sub, map_neg, map_smul, smul_eq_mul]
  linear_combination d * T * (u + v) + small + δ * t0

theorem sqrt_le_along (two : d = 2) (p : 0 ≤ 𝓕.inter (ξ * 𝓕.rulings)) (q : 0 ≤ 𝓕.inter (ξ * ξ)) (n : Nef η) :
    √(𝓕.inter (ξ * ξ)) * √(power η) ≤ along η ξ := by
  have hodge := hodge (c := 1) 𝓕.nef_rulings 0 ∅ (by simp)
  simp only [mul_one] at hodge
  have o := one_le_power_rulings (𝓕 := 𝓕)
  simp only [along_apply, power, two, sq, Nat.add_one_sub_one, pow_one, mul_comm (η : 𝓕.Chow) ξ] at o ⊢
  rw [← Real.sqrt_mul q, Real.sqrt_le_iff]
  refine ⟨not_lt.1 fun neg => ?_, hodge ξ η q⟩
  obtain ⟨ζ, pos, orth⟩ : ∃ ζ : 𝓕.Cl, 0 < 𝓕.inter (ζ * ζ) ∧ 𝓕.inter (ξ * ζ) = 0 := by
    refine ⟨𝓕.inter (ξ * 𝓕.rulings) • η + (-𝓕.inter (ξ * η)) • 𝓕.rulings, ?_, by simp [mul_add, mul_comm]⟩
    have r := 𝓕.nef_rulings.smul (neg_pos.2 neg).le
    have := power_mono r ((n.smul p).add r) (le_add_of_nonneg_left (n.smul p).nonneg)
    rw [power_smul] at this
    simp only [power, two, sq] at this
    exact (mul_pos (mul_self_pos.2 (neg_pos.2 neg).ne') (by linarith)).trans_le this
  obtain ⟨t, t0, small⟩ := exists_pos_mul_lt (mul_pos pos (neg_pos.2 neg)) (𝓕.inter (ζ * η) ^ 2)
  have := hodge ζ (ξ - t • η) pos.le
  have e0 := ((Moving.of n).mul (.of n)).inter_nonneg
  simp only [Cl.coe_sub, Cl.coe_smul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, map_sub, map_smul, smul_eq_mul, mul_comm _ (ξ : 𝓕.Chow), orth] at this
  linarith [mul_lt_mul_of_pos_left small t0, mul_pos t0 (mul_pos pos (neg_pos.2 neg)), show 0 ≤ 𝓕.inter (ζ * ζ) * (𝓕.inter (ξ * ξ) + t ^ 2 * 𝓕.inter (η * η)) by positivity]

end Maass.Roofs
