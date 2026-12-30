import Gln.GaussianModel.Foundations.Flag.Main

noncomputable section
namespace Maass.HardSubspace₂.Charges
open GaussianFoundations GaussianFoundations.Flag MeasureTheory Set
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
  {x y z w : GaussianFoundations.Flag α} {a B C ε : ℝ}

def beyond (y z : GaussianFoundations.Flag α) (a : ℝ) : ℝ := ∫ p, max (p.1 - p.2 - a) 0 ∂joint y z

theorem integrates_beyond (y z : GaussianFoundations.Flag α) (a b : ℝ) : Integrates (fun t => exc (y (t + b + a)) (z (t + b))) (beyond y z a) :=
  have h := integrates_excess_shift y z a
  ⟨h.1.comp_add_right b, (integral_add_right_eq_self (fun t => exc (y (t + a)) (z t)) b).trans h.2⟩

theorem beyond_nonneg : 0 ≤ beyond y z a := integral_nonneg fun _ => le_max_right ..

theorem beyond_zero : beyond y 0 a = ∫ x, max (x - a) 0 ∂y.law := by simpa [beyond] using y.integral_joint_const 0 fun p => max (p.1 - p.2 - a) 0

theorem zero_beyond : beyond 0 y a = ∫ x, max (-x - a) 0 ∂y.law := by
  rw [beyond, Flag.integral_swap]; simpa using y.integral_joint_const 0 fun p => max (p.2 - p.1 - a) 0

theorem beyond_eq_dist : 2 * beyond y z a = dist (y.shift (-a)) z + ((y.shift (-a)).mean - z.mean) :=
  ((integrates_beyond y z a 0).mul 2).unique ((integrates_dist ..).add (integrates_rk_sub ..)) fun t => by simp [dist_eq_two_mul_excess]

theorem d2_sq_le_of_beyond {u v : GaussianFoundations.Flag β} (h : ∀ a, beyond u v a ≤ beyond y z a) (k : ∀ a, beyond v u a ≤ beyond z y a) : d2 u v ^ 2 ≤ d2 y z ^ 2 := by
  have a := integral_sq_eq (by fun_prop) (memLp_sub u v)
  have b := integral_sq_eq (by fun_prop) (memLp_sub y z)
  rw [d2_sq_eq_integral, d2_sq_eq_integral, a.2, b.2]
  refine mul_le_mul_of_nonneg_left (integral_mono a.1 b.1 fun t => add_le_add (h t) ?_) two_pos.le
  have := k t; rw [beyond, beyond, Flag.integral_swap u, Flag.integral_swap y] at this; simpa using this

theorem d2_le_of_shift (one : rk (⊤ : α) = 1) (p : 0 ≤ ε) (h : y ≤ z.shift ε) (k : z ≤ y.shift ε) : d2 y z ≤ ε := by
  have e {y z : GaussianFoundations.Flag α} (h : y ≤ z.shift ε) : ∀ᵐ p ∂joint y z, p.1 ≤ p.2 + ε := by
    rw [← y.comp_id .id, le_iff_ae, shift, joint_comp] at h; exact ae_of_ae_map (by fun_prop) h
  have k := e k; rw [joint_swap] at k
  refine le_of_sq_le_sq ?_ p
  rw [d2_sq_eq_integral]
  refine (integral_mono_ae (memLp_sub y z).integrable_sq (integrable_const (ε ^ 2)) ?_).trans (by simp [one])
  filter_upwards [e h, ae_of_ae_map (by fun_prop) k] with p a b
  simp only [Prod.fst_swap, Prod.snd_swap] at b; nlinarith

def Under (B : ℝ) (y z : GaussianFoundations.Flag α) : Prop := ∀ a > 0, beyond y z a ≤ B / a ^ 4

namespace Under

theorem mono (h : Under B y z) (l : B ≤ C) : Under C y z := fun a p => (h a p).trans (by gcongr)

theorem le (h : Under B y z) (l : x ≤ y) (k : z ≤ w) : Under B x w := fun a p =>
  ((integrates_beyond x w a 0).le (integrates_beyond y z a 0) fun _ => excess_mono₃ (l _) (k _)).trans (h a p)

theorem trans (h : Under B x y) (k : Under C y z) : Under (16 * (B + C)) x z := fun a p =>
  ((integrates_beyond x z a 0).le ((integrates_beyond x y (a / 2) (a / 2)).add (integrates_beyond y z (a / 2) 0))
    fun t => by simpa [add_assoc] using excess_triangle₄ ..).trans <| (add_le_add (h _ (half_pos p)) (k _ (half_pos p))).trans_eq (by field_simp; ring)

theorem inf (h : Under B x y) (k : Under C x z) : Under (B + C) x (y ⊓ z) := fun a p =>
  ((integrates_beyond _ _ a 0).le ((integrates_beyond x y a 0).add (integrates_beyond x z a 0)) fun _ => excess_inf_le₂ ..).trans <|
    (add_le_add (h a p) (k a p)).trans_eq (add_div ..).symm

theorem sup (h : Under B y x) (k : Under C z x) : Under (B + C) (y ⊔ z) x := fun a p =>
  ((integrates_beyond _ _ a 0).le ((integrates_beyond y x a 0).add (integrates_beyond z x a 0)) fun _ => excess_sup_le₂ ..).trans <|
    (add_le_add (h a p) (k a p)).trans_eq (add_div ..).symm

theorem add [CompleteSpace α] (h : Under B y z) (w) : Under B (y + w) (z + w) := fun a p => by
  have e := beyond_eq_dist (y := y + w) (z := z + w) (a := a)
  rw [← shift_add, mean_add, mean_add] at e
  linarith [h a p, beyond_eq_dist (y := y) (z := z) (a := a), dist_add_le (y.shift (-a)) z w]

theorem of_one (one : rk (⊤ : α) = 1) (h : ∀ a ≥ 1, beyond y z a ≤ B / a ^ 4) : Under (B + 1) y z := fun a p => by
  obtain l | l := le_total 1 a; exact (h a l).trans (by gcongr; simp)
  have b : beyond y z 1 ≤ B := by simpa using h 1 le_rfl
  have i c : Integrable (fun p => max (p.1 - p.2 - c) 0) (joint y z) := (((memLp_sub y z).integrable one_le_two).sub (integrable_const c)).pos_part
  have : beyond y z a ≤ beyond y z 1 + 1 :=
    (integral_mono (i a) ((i 1).add (integrable_const 1)) fun q => by simp only [Pi.add_apply]; grind).trans (by simp [integral_add (i 1), one, beyond])
  exact le_trans (by linarith) (le_div_self (by linarith [beyond_nonneg.trans b]) (by positivity) (pow_le_one₀ p.le l))

theorem of_shift (one : rk (⊤ : α) = 1) (h : y ≤ z.shift ε) (l : ε ≤ 1) : Under 1 y z := zero_add (1 : ℝ) ▸ of_one one fun a p =>
  ((integrates_beyond y z a 0).unique .zero fun t => excess_eq_zero₂.2 ((h _).trans (by simpa using z.antitone (by linarith)))).trans_le (by simp)

theorem fourth (h : Under B y 0) (k : Under B 0 y) : Integrable (· ^ 4) y.law ∧ ∫ x, x ^ 4 ∂y.law ≤ 16 * rk (⊤ : α) + 1024 * B := by
  have pos : 0 ≤ B := by simpa using beyond_nonneg.trans (h 1 one_pos)
  let f (n : ℕ) (x : ℝ) := 256 * (2 ^ n) ^ 3 * (max (x - 2 ^ n) 0 + max (-x - 2 ^ n) 0)
  have le x : ENNReal.ofReal (x ^ 4) ≤ .ofReal 16 + ∑' n, .ofReal (f n x) := by
    rw [← Even.pow_abs (by decide)]
    obtain l | l := le_total |x| 2; exact le_add_right (ENNReal.ofReal_le_ofReal (by grw [l]; norm_num))
    obtain ⟨n, a, b⟩ := exists_nat_pow_near (x := |x| / 2) (by linarith) one_lt_two
    refine le_add_left (le_trans (ENNReal.ofReal_le_ofReal ?_) (ENNReal.le_tsum (f := fun n => .ofReal (f n x)) n))
    calc _ ≤ (4 * 2 ^ n : ℝ) ^ 4 := by gcongr; rw [pow_succ] at b; linarith
      _ = 256 * (2 ^ n) ^ 3 * 2 ^ n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by grind) (by positivity)
  have term n : ∫⁻ x, .ofReal (f n x) ∂y.law ≤ .ofReal (512 * B * (1 / 2) ^ n) := by
    have i : Integrable (fun x => max (x - 2 ^ n) 0) y.law := (y.integrable.sub (integrable_const _)).pos_part
    have j : Integrable (fun x => max (-x - 2 ^ n) 0) y.law := (y.integrable.neg.sub (integrable_const _)).pos_part
    rw [← ofReal_integral_eq_lintegral_ofReal (f := f n) ((i.add j).const_mul _) (.of_forall fun x => by simp only [f, Pi.zero_apply]; positivity)]
    gcongr 1; simp only [f]
    grw [integral_const_mul, integral_add i j, ← beyond_zero, ← zero_beyond, h _ (by positivity), k _ (by positivity)]
    rw [one_div_pow]; exact le_of_eq (by field_simp; ring)
  have s := hasSum_geometric_two.mul_left (512 * B)
  have r := rk_nonneg (⊤ : α)
  have : ∫⁻ x, .ofReal (x ^ 4) ∂y.law ≤ .ofReal (16 * rk (⊤ : α) + 1024 * B) := by
    grw [lintegral_mono le, lintegral_add_left measurable_const, lintegral_tsum (by fun_prop), ENNReal.tsum_le_tsum term,
      ← ENNReal.ofReal_tsum_of_nonneg (by intro; positivity) s.summable, s.tsum_eq, lintegral_const, ← ofReal_measureReal, law_univ,
      ← ENNReal.ofReal_mul (by simp), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have n : 0 ≤ᵐ[y.law] fun x : ℝ => x ^ 4 := .of_forall fun x => by simp only [Pi.zero_apply]; positivity
  exact ⟨⟨by fun_prop, (hasFiniteIntegral_iff_ofReal n).2 (this.trans_lt ENNReal.ofReal_lt_top)⟩,
    (integral_eq_lintegral_of_nonneg_ae n (by fun_prop)).trans_le (ENNReal.toReal_le_of_le_ofReal (by positivity) this)⟩

end Under
end Maass.HardSubspace₂.Charges
