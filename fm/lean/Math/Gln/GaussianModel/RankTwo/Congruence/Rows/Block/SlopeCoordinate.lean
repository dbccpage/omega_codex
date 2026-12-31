import Gln.GaussianModel.RankTwo.Congruence.Rows.Block.Polynomials
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length

noncomputable section
namespace RankTwoForms.Congruence.Rows.Block.Polys
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Polynomial
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {K : Lin} [Tensor K] [ValuedField K] {p : RayPrime} (𝒜 : Polys τ K p) {s t e v ϱ : ℝ} {a w : Fld}

def toSlope (a : Fld) : K.Map Unit Unit := 𝒜.affine Unit (intEmb p.gen)⁻¹ (-datum.emb a / intEmb p.gen)

theorem act_le_sub {f : K.Map Unit Unit} {A B : K.Sub Unit} (h : ∀ x ∈ A, f x ∈ B) : f.act (sub A) ≤ sub B := by
  rw [act_sub, sub_le_sub_iff_le, Lin.Map.image_le_iff]; exact fun x m => Lin.Map.mem_preimage.2 (h x m)

theorem oper_integral {T} (h : IsOper (𝒜.Order 0) T) : (𝒜.oper Unit Unit T).act (ball s) ≤ ball s := by
  simpa using 𝒜.oper_ball (s := s) fun _ k => (h.poly (.X_pow k)).coeffs

theorem toSlope_kernel (z : 0 ≤ ϱ) : (𝒜.toSlope a).act (sub (𝒜.kernel Unit 1 (datum.emb w) ϱ)) ≤ sub (𝒜.kernel Unit 1 (datum.emb (a + p.gen * w)) ϱ) := act_le_sub fun x m => by
  have n : datum.emb p.gen ≠ 0 := by simp
  have q (c) := IsMonic.root (Q := .N τ) (.adm c) z
  simp only [𝒜.kernel_eq (.adm _) z, Acts.multiples, 𝒜.polys_eq_top (κ := Unit) (v := 1) (by simp), top_inf_eq, Lin.Map.mem_preimage, Lin.Sub.mem_bot] at m ⊢
  have := 𝒜.oper_rem (κ' := Unit) ((q (datum.emb (a + p.gen * w))).rem.comp (.affine (.adm (intEmb p.gen)⁻¹) (.adm (-datum.emb a / intEmb p.gen)))) (q (datum.emb w)) x
  rw [m, _root_.map_zero] at this
  rw [this, toSlope, Acts.rem, 𝒜.oper_affine (q _).rem (.adm _) (.adm _)]
  refine 𝒜.oper_ext fun i f => modByMonic_eq_of_dvd_sub ((q _).monic i) ?_
  rw [← sub_comp, modByMonic_eq_sub_mul_div, sub_sub_cancel, mul_comp, Width.root, Width.root, pow_comp]
  refine (pow_dvd_pow_of_dvd (dvd_iff_isRoot.2 ?_) _).mul_right _
  simp [intEmb]; field

theorem len_le_excMod {S} {Z A I : K.Sub Unit} {Y} (he : 0 < e) (oZ : On S Z) (oA : On Sᶜ A) (oI : On Sᶜ I) (a : Y ≤ ball t ⊔ sub Z)
    (b : Y ≤ ball (e + t) ⊔ sub (Z ⊔ A)) : len Y (ball (e + t) ⊔ sub (I ⊔ Z)) ≤ e * (1 - rk Z) * excMod e A I := by
  have l : Y ≤ twist t (lat A) ⊔ (ball (e + t) ⊔ sub Z) := by
    refine (le_inf b a).trans ?_
    rw [sup_inf_assoc_of_le _ (le_sup_of_le_left (ball_le_ball (by linarith))), ← inf_sup_assoc_of_le _ (sub_le_sub_iff_le.2 le_sup_left), ← twist_lat,
      lat_sup (ValuedField.red.map_sup_of_indep ⟨_, oZ, oA⟩), Hom.map_sup, twist_lat t Z]; order
  refine (len_mono_left l _ (by rw [Hom.map_sup]; within)).trans ?_
  have m := len_mul_right (lat ⊤ ⊔ sub Z) (lat A) (sub I ⊔ ball e)
  rw [lat_sup_sub, ← mul_excMod _ _, sup_mul_eq, sup_mul_eq, len_sup_of_le (le_sup_of_le_right (by simp))] at m
  rw [len_sup_of_le (by gcongr; simp), len_twist_left ..]
  convert m.le using 1 <;> simp [exc, twist_zero] <;> ac_rfl

variable (ha : p.abv a ≤ 1)
include ha

theorem toSlope_polys (z : 0 ≤ v) {M : K.Mod Unit} (l : M ≤ ball s) (h : M ≤ sub (𝒜.polys Unit v)) : (𝒜.toSlope a).act M ≤ ball (s - v) := by
  have o : (1 : ℝ) < p := mod_cast p.2.one_lt
  rw [act_congr (b := 𝒜.oper Unit Unit fun i f => (taylor 0 f %ₘ X ^ (Width.N τ).len v i).comp (C (intEmb p.gen)⁻¹ * X + C (-datum.emb a / intEmb p.gen))) fun x m => by
    have := 𝒜.oper_jet (κ' := Unit) (.affine (.adm (intEmb p.gen)⁻¹) (.adm (-datum.emb a / intEmb p.gen))) .zero v x
    rw [𝒜.mem_polys.1 (span_le_iff.2 h m)] at this; simpa [sub_eq_zero] using! this]
  grw [l]
  refine 𝒜.oper_ball fun j k => (τ.𝒰.em fun i => j i < (Width.N τ).len v i).elim (fun h n => ?_) fun h => Coeffs.zero.congr (h.mono fun i h => ?_)
  · have c := (IsPoly.pow (sub_mem X_mem_powerRing (𝒜.powers ha).mem) k).coeffs n
    refine SumClosed.congr (P := 𝒜.Order _) ⟨RingClosed.mul (Powers.adm (intEmb p.gen)⁻¹ k) c.1, ?_⟩ (h.mono fun i h => ?_)
    · filter_upwards [h, c.2] with i h c
      grw [_root_.map_mul, c]; simp [𝒜.abs_gen, ← Real.rpow_natCast, Real.rpow_le_rpow_left_iff o]
      exact (Nat.le_floor_iff (by positivity)).1 h.le
    · simp only [taylor_zero]
      rw [cut_eq_self (by simpa), ← coeff_C_mul, C_pow, ← mul_pow]; congr 1; simp [div_eq_mul_inv]; ring
  · simp [(modByMonic_eq_zero_iff_dvd (monic_X_pow _)).2 (pow_dvd_pow (X : Qbar[X]) (not_lt.1 h))]

theorem toSlope_ball (hw : p.abv w ≤ 1) (z : 0 ≤ ϱ) : (𝒜.toSlope a).act (ball s) ≤ ball (s - ϱ) ⊔ sub (𝒜.kernel Unit 1 (datum.emb (a + p.gen * w)) ϱ) := by
  have q := IsMonic.root (Q := .N τ) (.adm (datum.emb w)) z
  let r := 𝒜.rem Unit ((Width.N τ).root (datum.emb w) ϱ)
  have := act_add_le r (1 - r) (ball s)
  rw [add_sub_cancel, ValuedField.act_one] at this
  grw [this, act_sup, ← 𝒜.toSlope_kernel z]
  refine sup_le_sup (𝒜.toSlope_polys ha z (𝒜.oper_integral (IsMonic.root (𝒜.powers hw) z).rem) ?_) (act_mono _ ?_) <;>
    refine (act_mono (N := sub ⊤) _ (by simp)).trans (act_le_sub fun x _ => ?_)
  · exact 𝒜.rem_mem_polys q x
  · simp [r, 𝒜.kernel_eq (.adm _) z, Acts.multiples, 𝒜.polys_eq_top, 𝒜.rem_rem q q]

theorem le_toSlope : ball 0 ≤ (𝒜.toSlope a).act (ball 0) := by
  have e : 𝒜.toSlope a * 𝒜.affine Unit (intEmb p.gen) (datum.emb a) = 1 := DFunLike.ext _ _ fun x => by
    simp [toSlope, 𝒜.affine_affine, mul_div_cancel₀, intEmb]
  have i : (𝒜.affine Unit (intEmb p.gen) (datum.emb a)).act (ball 0) ≤ ball 0 := 𝒜.oper_integral (.affine (𝒜.powers (p.norm_int_le _)) (𝒜.powers ha))
  simpa only [← ValuedField.act_mul, e, ValuedField.act_one] using act_mono (𝒜.toSlope a) i

theorem exists_lift {V : (K.Red e).Sub Unit} (l : V ≤ redMod e (𝒜.polys Unit t)) (he : 0 < e) (ht : 0 ≤ t) (z : 0 ≤ ϱ) (o : ϱ ≤ 1) :
    ∃ Y ≤ (ball 0 : K.Mod Unit), ∀ w, p.abv w ≤ 1 →
      let Z := 𝒜.kernel Unit 1 (datum.emb (a + p.gen * w)) ϱ
      Y ≤ ball t ⊔ sub Z ∧ len (ball t) (Y ⊔ ball (e + t) ⊔ sub Z) ≤ ϱ * ϱ + e * exc ⊤ (V ⊔ redMod e (𝒜.kernel Unit 1 (datum.emb w) ϱ)) ∧
      ∀ A I, On 𝒜.sitesᶜ A → On 𝒜.sitesᶜ I → V ≤ redMod e (𝒜.kernel Unit 1 (datum.emb w) ϱ ⊔ A) → len Y (ball (e + t) ⊔ sub (I ⊔ Z)) ≤ e * ϱ * excMod e A I := by
  obtain ⟨U, low, int, eq⟩ : ∃ U, U ≤ sub (𝒜.polys Unit t) ∧ U ≤ ball 0 ∧ U ⊔ ball e = raiseMod V := by
    refine ⟨raiseMod V ⊓ lat (𝒜.polys Unit t), inf_le_right.trans (by simp), inf_le_right.trans (by simp), ?_⟩
    rw [inf_sup_assoc_of_le _ (ball_le_raiseMod V), ← raiseMod_redMod _]; simpa
  refine ⟨twist (t + ϱ) ((𝒜.toSlope a).act U), by grw [𝒜.toSlope_polys ha ht int low, twist_ball]; gcongr; linarith, fun w hw => ?_⟩
  intro Z
  have b s : twist (t + ϱ) ((𝒜.toSlope a).act (ball s)) ≤ ball (s + t) ⊔ sub Z := by
    grw [𝒜.toSlope_ball ha hw z, Hom.map_sup, twist_ball, twist_sub]; exact sup_le_sup_right (ball_le_ball (by linarith)) _
  have k : twist (t + ϱ) ((𝒜.toSlope a).act (sub (𝒜.kernel Unit 1 (datum.emb w) ϱ))) ≤ sub Z := twist_le_sub.2 (𝒜.toSlope_kernel z)
  have first : twist (t + ϱ) ((𝒜.toSlope a).act U) ≤ ball t ⊔ sub Z := by grw [int, b, zero_add]
  have rank : rk Z = 1 - ϱ := 𝒜.rk_kernel (.adm _) z o (by simp)
  have oZ : On 𝒜.sites Z := 𝒜.on_kernel ..
  clear_value Z
  refine ⟨first, ?_, fun A I oA oI h => len_le_excMod he oZ oA oI first ?_ |>.trans_eq (by rw [rank, sub_sub_cancel])⟩
  · refine (len_triangle _ (ball (t + ϱ) ⊔ sub Z) _).trans (add_le_add ?_ ?_)
    · have := len_twist_eq_fibreRank (twist t (lat ⊤ ⊔ sub Z)) z
      rw [fibreRank_twist, lat_sup_sub] at this
      simpa [exc, rank, len_sup_of_le, add_comm] using this.le
    rw [len_sup_of_le le_sup_right, excess_eq_len _ _, mul_div_cancel₀ _ he.ne', raiseMod_top]
    have := ball_le_raiseMod (V ⊔ redMod e (𝒜.kernel Unit 1 (datum.emb w) ϱ))
    have v := Within.act (ball_within this 0) (𝒜.toSlope a)
    refine le_trans ?_ (len_act_le (𝒜.toSlope a) ..)
    rw [← len_twist (t + ϱ) _ _ v]
    refine len_mono (by grw [← 𝒜.le_toSlope ha]; simp) ?_ (twist_within_iff.2 (within_twist_iff.2 v))
    grw [raiseMod_sup, raiseMod_redMod _, ← eq, lat_le_sub]; simp only [act_sup, Hom.map_sup]; grw [b, k]; exact le_of_eq (by ac_rfl)
  · have s : twist (t + ϱ) ((𝒜.toSlope a).act (sub A)) ≤ sub A := twist_le_sub.2 <| act_le_sub fun x m => by
      simpa using! 𝒜.oper_mem (κ' := Unit) (x := x) (.affine (.adm (intEmb p.gen)⁻¹) (.adm (-datum.emb a / intEmb p.gen))) (𝒜.stable oA) (by simpa)
    grw [le_sup_left.trans eq.le, h, raiseMod_redMod _, lat_le_sub]; simp only [act_sup, Hom.map_sup]; grw [b, k, s]; simp [le_sup_of_le_right]

end RankTwoForms.Congruence.Rows.Block.Polys
