import Gln.GaussianModel.QuaternionForms.ValuedField.Splitting.Results

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal

variable {E E' R : Type} [VField E] [VField E'] [NRing R] {a b e f : E} {a' : E'} {s s' r ε : ℝ} {n : ℕ} {ι : Type*}

namespace Valued.LengthLaw

theorem le_rks_of_lt (h : ∀ r, s < r → ε ≤ rks r a) : ε ≤ rks s a :=
  ge_of_tendsto ((tendsto_rks_right s a).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)) (eventually_nhdsWithin_of_forall h)

theorem rks_one_mono (h : rks s a = 1) (l : s ≤ r) : rks r a = 1 := (rks_le_one ..).antisymm (h.ge.trans (rks_mono a l))
theorem integrable_rks (a : E) (s r : ℝ) : IntervalIntegrable (rks · a) volume s r := (monotone_rks a).intervalIntegrable

def area (s r : ℝ) (a : E) : ℝ := ∫ x in s..r, rks x a

theorem area_add (s r t : ℝ) (a : E) : area s r a + area r t a = area s t a :=
  intervalIntegral.integral_add_adjacent_intervals (integrable_rks ..) (integrable_rks ..)

theorem area_symm (s r : ℝ) (a : E) : area s r a = -area r s a := intervalIntegral.integral_symm ..

theorem le_area (s r : ℝ) (a : E) : (r - s) * rks s a ≤ area s r a := by
  rcases le_total s r with l | l
  · simpa [area] using intervalIntegral.integral_mono_on l intervalIntegrable_const (integrable_rks a s r) fun x m => rks_mono a m.1
  · have : area r s a ≤ (s - r) * rks s a := by
      simpa [area] using intervalIntegral.integral_mono_on l (integrable_rks a r s) intervalIntegrable_const fun x m => rks_mono a m.2
    linarith [area_symm s r a]

theorem area_le (s r : ℝ) (a : E) : area s r a ≤ (r - s) * rks r a := by linarith [le_area r s a, area_symm s r a]
theorem area_nonneg (l : s ≤ r) (a : E) : 0 ≤ area s r a := (mul_nonneg (sub_nonneg.2 l) (rks_nonneg ..)).trans (le_area ..)
theorem area_le_sub (l : s ≤ r) (a : E) : area s r a ≤ r - s := (area_le ..).trans (mul_le_of_le_one_right (sub_nonneg.2 l) (rks_le_one ..))

theorem rks_eq_one_of_area (l : s < r) (h : r - s ≤ area s r a) : rks s a = 1 := by
  refine (rks_le_one ..).antisymm (le_rks_of_lt fun x k => le_trans ?_ (rks_mono a (min_le_left x r)))
  nlinarith [area_add s (min x r) r a, area_le s (min x r) a, area_le_sub (min_le_right x r) a, lt_min k l]

theorem lenTo_eq (p : 0 ≤ s) (a : E) : lenTo s a = s - area 0 s a := by
  rw [lenTo, ← intervalIntegral.integral_of_le p, intervalIntegral.integral_sub intervalIntegrable_const (integrable_rks ..)]
  simp [area]

theorem lenTo_sub (p : 0 ≤ s) (q : 0 ≤ r) (a : E) : lenTo r a - lenTo s a = r - s - area s r a := by
  linarith [lenTo_eq p a, lenTo_eq q a, area_add 0 s r a]

end Valued.LengthLaw
open Valued.LengthLaw

theorem v_le_v_of_rks (h : ∀ s, rks s a' ≤ rks s a) : v a ≤ v a' :=
  EReal.ge_of_forall_gt_iff_ge.1 fun s l => le_v_of_rks (((h s).trans (rks_eq_zero l).le).antisymm (rks_nonneg ..))

theorem rank_le_of_rks (h : ∀ s, rks s a' ≤ rks s a) : ‖a'‖ ≤ ‖a‖ := le_of_tendsto_of_tendsto' (tendsto_rks_atTop _) (tendsto_rks_atTop _) h
@[simp] theorem lenTo_nonneg (s : ℝ) (a : E) : 0 ≤ lenTo s a := integral_nonneg fun _ => by simp
theorem lenTo_of_nonpos (p : s ≤ 0) (a : E) : lenTo s a = 0 := by simp [lenTo, Ioc_eq_empty_of_le p]

theorem lenTo_le_of_rks (h : ∀ r, 0 < r → r < s → rks r a' ≤ rks r a) : lenTo s a ≤ lenTo s a' := by
  rcases le_total s 0 with p | p
  · simp [lenTo_of_nonpos p]
  rw [lenTo_eq p, lenTo_eq p]
  exact sub_le_sub_left (intervalIntegral.integral_mono_on_of_le_Ioo p (integrable_rks ..) (integrable_rks ..) fun x m => h x m.1 m.2) _

theorem Divides.lenTo_le (h : a ∣ᵥ b) (s : ℝ) : lenTo s a ≤ lenTo s b := lenTo_le_of_rks fun r _ _ => h.rks_le r
@[simp] theorem lenTo_smul (g : 𝔖) : lenTo s (g • a) = lenTo s a := by simp [lenTo]
@[simp] theorem lenTo_neg : lenTo s (-a) = lenTo s a := by simp [lenTo]
@[simp] theorem ValuedFieldHom.lenTo_map (φ : E →ᵥ E') : lenTo s (φ a) = lenTo s a := by simp [lenTo]
@[simp] theorem ValuedFieldHom.pt_comp (φ : E →ᵥ E') (x : R →ᵣ 𝒪 E) : (φ.int.comp x).pt = x.pt := by ext; simp
theorem lenTo_le (p : 0 ≤ s) (a : E) : lenTo s a ≤ s := by linarith [lenTo_eq p a, area_nonneg p a]

@[gcongr] theorem lenTo_mono (a : E) (l : s ≤ r) : lenTo s a ≤ lenTo r a := by
  rcases le_total s 0 with p | p
  · simp [lenTo_of_nonpos p]
  linarith [lenTo_sub p (p.trans l) a, area_le_sub l a]

theorem Valued.LengthLaw.lenTo_le_add (a : E) (l : s ≤ r) : lenTo r a ≤ lenTo s a + (r - s) := by
  rcases le_total r 0 with q | q
  · linarith [lenTo_of_nonpos q a, lenTo_nonneg s a]
  rcases le_total s 0 with p | p
  · linarith [lenTo_le q a, lenTo_nonneg s a]
  · linarith [lenTo_sub p q a, area_nonneg l a]

theorem lipschitz_lenTo (a : E) : LipschitzWith 1 (lenTo · a) := .of_le_add fun r s => by
  rcases le_total r s with l | l
  · exact le_add_of_le_of_nonneg (lenTo_mono a l) dist_nonneg
  · linarith [lenTo_le_add a l, Real.sub_le_dist r s]

theorem concaveOn_lenTo (a : E) : ConcaveOn ℝ (Ici 0) (lenTo · a) := by
  refine ⟨convex_Ici _, fun x hx y hy t u p q e => ?_⟩
  have m := convex_Ici (0 : ℝ) hx hy p q e
  have h {z w : ℝ} (p : 0 ≤ z) (q : 0 ≤ w) : lenTo w a ≤ lenTo z a + (w - z) * (1 - rks z a) := by linarith [lenTo_sub p q a, le_area z w a]
  obtain rfl := eq_sub_of_add_eq e
  simp only [smul_eq_mul] at m ⊢
  linarith [mul_le_mul_of_nonneg_left (h m hx) p, mul_le_mul_of_nonneg_left (h m hy) q]

theorem lenTo_sub_le (p : 0 ≤ s) (l : s ≤ r) (a : E) : lenTo r a - lenTo s a ≤ (r - s) * (1 - rks s a) := by
  linarith [lenTo_sub p (p.trans l) a, le_area s r a]

theorem le_lenTo_sub (p : 0 ≤ s) (l : s ≤ r) (a : E) : (r - s) * (1 - rks r a) ≤ lenTo r a - lenTo s a := by
  linarith [lenTo_sub p (p.trans l) a, area_le s r a]

theorem lenTo_le_mul (p : 0 ≤ s) (a : E) : lenTo s a ≤ s * (1 - rks 0 a) := by linarith [lenTo_eq p a, le_area 0 s a]

theorem mul_le_lenTo (s : ℝ) (a : E) : s * (1 - rks s a) ≤ lenTo s a := by
  rcases le_total s 0 with p | p
  · nlinarith [lenTo_nonneg s a, rks_le_one s a]
  · linarith [lenTo_eq p a, area_le 0 s a]

theorem abs_lenTo_sub_le (p : 0 ≤ s) (a b : E) : |lenTo s a - lenTo s b| ≤ s * rks s (a - b) := by
  rw [lenTo_eq p, lenTo_eq p, sub_sub_sub_cancel_left, abs_sub_comm, area, area,
    ← intervalIntegral.integral_sub (integrable_rks ..) (integrable_rks ..), ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := rks s (a - b)) fun x m => ?_).trans (by simp [abs_of_nonneg p, mul_comm])
  exact (abs_rks_sub_le x a b).trans (rks_mono _ (uIoc_of_le p ▸ m).2)

@[fun_prop] theorem continuous_lenTo (s : ℝ) : Continuous (lenTo s : E → ℝ) := by
  rcases le_total s 0 with p | p
  · exact continuous_const.congr fun a => (lenTo_of_nonpos p a).symm
  refine (LipschitzWith.of_dist_le' (K := s) fun a b => (abs_lenTo_sub_le p a b).trans ?_).continuous
  grw [dist_eq_norm, rks_le_rank]

@[simp] theorem lenTo_zero : lenTo s (0 : E) = max s 0 := by simp [lenTo]

theorem lenTo_eq_self (p : 0 ≤ s) (h : s ≤ v a) : lenTo s a = s := (lenTo_le p a).antisymm <| by
  simpa [p] using lenTo_le_of_rks (a := (0 : E)) (a' := a) (s := s) fun r _ l => by simp [rks_eq_zero_of_le h l]

theorem le_v_iff_lenTo (p : 0 < s) : s ≤ v a ↔ lenTo s a = s := by
  refine ⟨lenTo_eq_self p.le, fun h => le_v_iff_rks.2 fun r l => ((rks_mono a (le_max_left r 0)).trans ?_).antisymm (rks_nonneg ..)⟩
  nlinarith [lenTo_sub_le (le_max_right r 0) (max_lt l p).le a, lenTo_le (le_max_right r 0) a, max_lt l p]

theorem rks_eq_one_iff_lenTo (p : 0 ≤ s) (l : s < r) : rks s a = 1 ↔ lenTo r a = lenTo s a :=
  ⟨fun h => le_antisymm (by simpa [h] using lenTo_sub_le p l.le a) (lenTo_mono a l.le),
    fun h => rks_eq_one_of_area l (by linarith [lenTo_sub p (p.trans l.le) a])⟩

theorem lenTo_of_regular (h : 0 ≤ v b) (q : a * b * a = a) (p : 0 ≤ s) : lenTo s a = s * (1 - ‖a‖) :=
  le_antisymm (rks_of_regular h q le_rfl ▸ lenTo_le_mul p a) (rks_of_regular h q p ▸ mul_le_lenTo s a)

@[simp] theorem lenTo_one : lenTo s (1 : E) = 0 :=
  (le_total s 0).elim (lenTo_of_nonpos · _) fun p => by simpa using lenTo_of_regular (a := (1 : E)) v_one.ge (by simp) p

theorem tendsto_lenTo_div_atTop (a : E) : Tendsto (fun s => lenTo s a / s) atTop (𝓝 (1 - ‖a‖)) := by
  refine tendsto_order.2 ⟨fun x l => ?_, fun x l => ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with s p
    linarith [(le_div_iff₀' p).2 (mul_le_lenTo s a), rks_le_rank s a]
  obtain ⟨r, k, q⟩ := ((((tendsto_rks_atTop a).const_sub 1).eventually_lt_const l).and (eventually_gt_atTop 0)).exists
  filter_upwards [eventually_gt_atTop r, eventually_gt_atTop (r / (x - (1 - rks r a)))] with s p w
  rw [div_lt_iff₀ (by linarith)] at w ⊢
  nlinarith [lenTo_sub_le q.le p.le a, lenTo_le q.le a, rks_le_one r a]

theorem tendsto_lenTo_div_zero (a : E) : Tendsto (fun s => lenTo s a / s) (𝓝[>] 0) (𝓝 (1 - rks 0 a)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (((tendsto_rks_right 0 a).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).const_sub 1)
    tendsto_const_nhds (eventually_nhdsWithin_of_forall fun s p => (le_div_iff₀' p).2 (mul_le_lenTo s a))
    (eventually_nhdsWithin_of_forall fun _ p => (div_le_iff₀' p).2 (lenTo_le_mul (le_of_lt p) a))

theorem rks_eq_of_lenTo (h : 0 ≤ v a) (k : 0 ≤ v a') (e : ∀ s, 0 < s → lenTo s a = lenTo s a') (s : ℝ) : rks s a = rks s a' := by
  rcases lt_or_ge s 0 with p | p
  · rw [rks_eq_zero_of_le h p, rks_eq_zero_of_le k p]
  have e s : lenTo s a = lenTo s a' := (lt_or_ge 0 s).elim (e s) fun p => by simp [lenTo_of_nonpos p]
  refine le_antisymm (le_rks_of_lt fun r l => ?_) (le_rks_of_lt fun r l => ?_)
  · nlinarith [e r, e s, lenTo_sub_le p l.le a, le_lenTo_sub p l.le a']
  · nlinarith [e r, e s, lenTo_sub_le p l.le a', le_lenTo_sub p l.le a]

end QuaternionForms
