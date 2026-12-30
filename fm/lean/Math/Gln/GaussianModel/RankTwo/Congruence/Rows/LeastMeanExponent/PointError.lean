import Gln.GaussianModel.RankTwo.Congruence.Rows.LeastMeanExponent.LatticeSumPower
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.ArtinReesKrull

noncomputable section
namespace RankTwoForms.Congruence.Rows.Power
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology

def error (n : ℕ) (C h y : ℝ) : ℝ := |6 * y ^ (n + 1) * (√((n + 1 : ℕ) * C ^ 2) / (n + 1 : ℕ)) + |y ^ n - 1| * (y * h) + 2 * (|y - 1| * h)|

theorem exists_error_lt (C h : ℝ) {ε : ℝ} (e : 0 < ε) : ∃ n, error n C h 1 < ε := by
  have := ((((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)).inv_tendsto_atTop.mul_const
    √(C ^ 2)).const_mul 6).abs
  refine (this.eventually_lt_const (u := ε) (by simpa)).exists.imp fun n l => ?_
  rw [error, Real.sqrt_mul (by positivity), mul_div_right_comm, Real.sqrt_div_self]
  simpa using l

theorem abs_sub_min_le {W y ε h : ℝ} {s o x m : Bool → ℝ} (n : ℕ) (y0 : 0 ≤ y) (x0 : y * x false = 0)
    (hb : ∀ b, 0 ≤ o b ∧ |s b| + o b ≤ h ∧ 0 ≤ y * m b ∧ y * o b + y * m b ≤ y * h)
    (hW : |W - max (min (o true + (m true + (s true + x true))) (o false + (m false + (s false + x false))) -
      min (s true + x true) (s false + x false)) 0 * y ^ (n + 1)| ≤ ε) :
    |W - (min (y * x true + s true - s false + (o true + y * m true)) (o false + y * m false) - min (y * x true + s true - s false) 0)| ≤
      ε + |y ^ n - 1| * (y * h) + 2 * (|y - 1| * h) := by
  generalize e : max (_ : ℝ) 0 = Z at hW
  replace e := congrArg (y * ·) e
  simp only [mul_max_of_nonneg _ _ y0, mul_min_of_nonneg _ _ y0, mul_add, mul_sub, mul_zero, x0] at e
  have near (y : ℝ) {t h} (l : |t| ≤ h) : |y * t - t| ≤ |y - 1| * h := by rw [← sub_one_mul, abs_mul]; gcongr
  have a b := abs_le.1 (near y (t := s b) (h := h) (by linarith [(hb b).1, (hb b).2.1]))
  have c b := abs_le.1 (near y (t := s b + o b) (h := h) (by grw [abs_add_le, abs_of_nonneg (hb b).1, (hb b).2.1]))
  have z b := mul_nonneg y0 (hb b).1
  have l : |y * Z| ≤ y * h := by
    have := z true; have := z false; have := (hb true).2.2; have := (hb false).2.2
    clear hW a c near hb z; grind only [abs, max_def, min_def]
  refine (abs_sub_le _ (y * Z) _).trans (add_le_add ((abs_sub_le _ _ _).trans (add_le_add hW ((near (y ^ n) l).trans_eq' (by ring_nf)))) ?_)
  have := a true; have := a false; have := c true; have := c false; have := z true; have := z false; have := (hb true).2.2.1; have := (hb false).2.2.1
  clear hW a c near hb z l
  rw [abs_le, ← e]
  simp only [max_def, min_def]
  constructor <;> split_ifs <;> linarith

variable {K : Lin} [Tensor K] [ValuedField K] {S T : Set Site} {N a κ : K.Sub Unit} {C r ϱ θ h : ℝ} {g : ℕ → Equiv.Perm Site}

theorem abs_sub_le_error (n : ℕ) (cp : Copies ∅ (T ∪ S) g) (d : Disjoint T S) {M X Y : Bool → K.Mod Unit} (s o : Bool → ℝ)
    (lies : ∀ b, Lies T (M b)) (ha : On T a) (hκ : On S κ) (rank : rk κ = 1 - ϱ) (r0 : 0 < r) (ϱ0 : 0 < ϱ) (w : ∀ b, M b ≲ ball 0)
    (sp : ∀ b, span (M b) = N) (near : ∀ b b', twist C (M b) ≤ M b') (le : ∀ b, X b ≤ twist (s b) (M b))
    (ge : ∀ b, twist θ (twist (s b) (M b)) ≤ X b) (pw : ∀ b, IsPower (T ∪ S) g (n + 1) (X b) (Y b)) (θ0 : 0 ≤ θ) (θC : θ ≤ C)
    (hb : ∀ b, 0 ≤ o b ∧ |s b| + θ + o b ≤ h) :
    let x := (len (M false) (M true ⊔ sub a) - len (M true) (M false ⊔ sub a)) / r + s true - s false
    let u b := o b + len (twist (s b) (M b)) (X b ⊔ sub (a ⊔ κ)) / (r * ϱ)
    abs (len (univ.sup fun b => twist ((n + 1 : ℕ) * s b) (power g (n + 1) (M b)))
      ((univ.sup fun b => twist ((n + 1 : ℕ) * o b) (Y b)) ⊔ sub (kernel g (n + 1) (a ⊔ κ))) / (r ^ (n + 1) * ϱ ^ (n + 1)) / (n + 1 : ℕ) -
        (min (x + u true) (u false) - min x 0)) ≤ error n C h (exc N a / r) := by
  obtain ⟨x, m, ex, em, H⟩ := abs_len_power (n + 1) cp (c := a ⊔ κ) s o (fun b => Lies.inl (lies b)) (by sites) w sp near le
    (fun b => (twist_le_twist θC le_rfl).trans (ge b)) pw (θ0.trans θC)
  have fr : frk (ball 0 ⊔ sub κ) = ϱ := by rw [fibreRank_sup_sub _ _ .rfl]; simp [excess_of_ge₂ le_top, rank]
  have el b b' : len (M b) (M b' ⊔ sub (a ⊔ κ)) = ϱ * len (M b) (M b' ⊔ sub a) := by
    simpa only [ball_mul_eq, twist_zero, fr, sup_comm κ] using len_mul_target (ball 0) κ (M b) (M b') a (by within [near b b'])
  have ee : exc N (a ⊔ κ) = exc N a * ϱ := by
    simpa only [mul_ball_eq, twist_zero, fr, fibreRank_sup_sub _ _ (w true), sp] using fibreRank_mul_target (N := M true) (N' := ball 0) (A := a) (A' := κ)
  simp only [ee, el] at ex em H
  replace ex b : (len (M false) (M b ⊔ sub a) - len (M b) (M false ⊔ sub a)) / r = exc N a / r * x b := by
    rw [div_mul_eq_mul_div]; congr 1; exact mul_left_cancel₀ ϱ0.ne' (by linarith [ex b])
  replace em b : len (twist (s b) (M b)) (X b ⊔ sub (a ⊔ κ)) / (r * ϱ) = exc N a / r * m b := by rw [← em]; field_simp
  have y0 : 0 ≤ exc N a / r := div_nonneg (exc_nonneg ..) r0.le
  simp only [ex, em]
  refine (abs_sub_min_le n y0 (by simp [← ex, len_of_le]) (fun b => ⟨(hb b).1, by linarith [(hb b).2], ?_, ?_⟩) ?_).trans (le_abs_self _)
  · exact em b ▸ div_nonneg (len_nonneg ..) (by positivity)
  · have := len_le_mul_excess (A := a ⊔ κ) θ0 (le_sup_of_le_left (ge b)) (le_sup_of_le_right inf_le_right) (by simpa using w b)
    have : exc N a / r * m b ≤ exc N a / r * θ := by grw [← em, this, span_twist, sp, ee]; field_simp; rfl
    grw [this, ← mul_add]; gcongr; linarith [(hb b).2, abs_nonneg (s b)]
  · have z : 0 < r ^ (n + 1) * ϱ ^ (n + 1) * (n + 1 : ℕ) := by positivity
    rw [← div_le_div_iff_of_pos_right z] at H
    nth_rw 1 [← abs_of_pos z, ← abs_div] at H
    generalize max (_ : ℝ) 0 = Z at H ⊢
    refine le_of_eq_of_le (congrArg _ ?_) (H.trans_eq ?_) <;> rw [div_pow, mul_pow] <;> field_simp

end RankTwoForms.Congruence.Rows.Power
