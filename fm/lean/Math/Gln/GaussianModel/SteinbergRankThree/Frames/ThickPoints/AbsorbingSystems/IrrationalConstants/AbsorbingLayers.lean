import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.AbsorbingSystems.Weight
import Gln.GaussianModel.SteinbergRankThree.Surface.Polarisation.LayerGrowth

namespace SteinbergRankThree.Pads.Shares
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Stars Filter MeasureTheory

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {X : Sys Ω} {V : Ω.Sub Unit} {θ a b Λ : ℝ} {T : Set Site}

theorem integrable_hull (X : Sys Ω) (p : 0 ≤ a) (q : 0 ≤ b) : IntervalIntegrable (fun τ => X.hull k τ⁻¹) volume a b := by
  have m : Antitone fun τ : ℝ => if 0 < τ then X.hull k τ⁻¹ else X.size / X.rank := fun s t l => by
    dsimp only
    split_ifs
    exacts [by gcongr, Sys.hull_le_size (by positivity), by linarith, le_rfl]
  exact m.intervalIntegrable.congr fun τ h => by simp only [(le_min p q).trans_lt h.1, ite_true]

theorem le_gain (l : Layer k θ) (p : 0 < θ) (le : l.price / θ ≤ Λ) (h : (1 + 2 * θ) * l.price ≤ (sys l.top l.ker * X).hull k (l.price / θ)) :
    θ * l.price * exc l.top l.ker ≤ gain k X Λ l.top l.ker := by
  have z := (div_pos l.layerConstantPricePos p).le
  grw [gain, rawHull_le (z.trans le) l.bot_mem, excess_eq_zero₂.2 l.le_ker, l.tight]
  linear_combination mul_le_mul_of_nonneg_left (h.trans (Sys.hull_mono z le)) (exc_nonneg l.top l.ker)

theorem exists_layer [Complete Ω] (r : k.Rich) (x : X.Over k ⊤) (p : 0 < θ) (one : θ ≤ 1) (c : T.Countable) (on : On T V) (pos : 0 < exc ⊤ V)
    (e : Ω.Sub Unit → ℝ) (mono : MonotoneOn e {Y | k Y ∧ On T Y}) (small : e ⊤ - e ⊥ ≤ θ ^ 3 / 4 * exc ⊤ V)
    (h : ent k (sys ⊤ V * X) ≤ ent k (sys ⊤ V) + θ ^ 3 / 8) : ∃ l : Layer k θ, l.sites = T ∧ l.ker = V ⊔ l.bot ∧
      e l.top - e l.bot ≤ θ ^ 2 * exc l.top l.ker ∧ (sys l.top l.ker * X).hull k (l.price / θ) ≤ (1 + 2 * θ) * l.price := by
  by_contra! bad
  have q (j : ℕ) : 0 < (1 + θ) ^ j := by positivity
  let K (j : ℕ) := minimiser k ((1 + θ) ^ j) ⊤ V
  have m j : IsMinimiser k _ ⊤ V (K j) := isMinimiser k.top (q j).le V
  have o j : On T (K j) := on_minimiser (q j).le (Class.top _) on
  let g (τ : ℝ) := gain k X τ⁻¹ ⊤ V
  have eq : g = fun τ => exc ⊤ V * ((sys ⊤ V * X).hull k τ⁻¹ - (sys ⊤ V).hull k τ⁻¹) := funext fun τ => by
    rw [mul_sub, Sys.hull_sys, mul_div_cancel₀ _ pos.ne']; rfl
  have int {a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) : IntervalIntegrable g volume a b := eq ▸ ((integrable_hull _ p q).sub (integrable_hull _ p q)).const_mul _
  have nonneg {a b : ℝ} (p : 0 ≤ a) (l : a ≤ b) : 0 ≤ ∫ τ in a..b, g τ :=
    intervalIntegral.integral_nonneg l fun τ h => gain_nonneg r x (inv_nonneg.2 (p.trans h.1)) k.top V
  have split {a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) := intervalIntegral.integral_interval_sub_left (int le_rfl q) (int le_rfl p)
  have t j := div_pos p (q j)
  have anti : Antitone fun j : ℕ => (∫ τ in 0..θ / (1 + θ) ^ j, g τ) + e (K j) - θ ^ 3 / 2 * exc (K j) V := antitone_nat_of_succ_le fun j => by
    have up := pow_le_pow_right₀ (by linarith : 1 ≤ 1 + θ) (j.le_add_right 1)
    have down := div_le_div_of_nonneg_left p.le (q j) up
    have le : K (j + 1) ≤ K j := minimiser_mono k.top k.top (q j).le up le_rfl le_rfl
    suffices θ ^ 3 / 2 * exc (K j) (V ⊔ K (j + 1)) ≤ (∫ τ in θ / (1 + θ) ^ (j + 1)..θ / (1 + θ) ^ j, g τ) + (e (K j) - e (K (j + 1))) by
      rw [exc_sup_eq_sub_of_le le, ← split (t _).le (t _).le] at this; linarith
    have a := mono ⟨(m _).mem, o _⟩ ⟨(m _).mem, o _⟩ le
    have b := nonneg (t _).le down
    obtain s | s := (exc_nonneg (K j) (V ⊔ K (j + 1))).eq_or_lt
    · rw [← s]; linarith
    let l : Layer k θ := ⟨_, _, _, _, T, c, o _, o _, Class.sup _ on (o _), (m _).mem, (m _).mem, le, le_sup_right, q j, s,
      (m j).unnormalisedHull_self (q j).le le_rfl le_sup_left, by simpa only [pow_succ'] using (m (j + 1)).exc_le_mul_exc_sup (m j).mem (m j).le⟩
    obtain u | u := lt_or_ge (θ ^ 2 * exc (K j) (V ⊔ K (j + 1))) (e (K j) - e (K (j + 1)))
    · linear_combination u + b + θ ^ 2 / 2 * exc (K j) (V ⊔ K (j + 1)) * one.trans one_le_two
    have i := intervalIntegral.integral_mono_on down intervalIntegrable_const (int (t _).le (t _).le) fun τ h =>
      have z := (t _).trans_le h.1
      (le_gain l p (by rw [← inv_div]; exact inv_anti₀ z h.2) (bad l rfl rfl u).le).trans <|
        (gain_le r x (inv_pos.2 z).le ((m (j + 1)).restrict (m j).mem le (m j).le)).2.trans (gain_le r x (inv_pos.2 z).le (m j)).1
    refine le_add_of_le_of_nonneg (le_trans ?_ i) (sub_nonneg.2 a)
    calc _ ≤ θ ^ 3 / (1 + θ) * exc (K j) (V ⊔ K (j + 1)) := by gcongr; linarith
      _ = _ := by simp only [intervalIntegral.integral_const, smul_eq_mul, l, pow_succ]; field_simp; ring
  obtain ⟨n, large⟩ := pow_unbounded_of_one_lt (4 / exc ⊤ V) (lt_add_of_pos_right 1 p)
  have last : exc (K n) V < exc ⊤ V / 4 := lt_of_mul_lt_mul_left (by
    linarith [(m n).mul_share_le.trans ((unnormalisedHull_le_rk (q n).le).trans (rk_le_one _)), (div_lt_iff₀ pos).1 large]) (q n).le
  have all := anti n.zero_le
  simp only [pow_zero, div_one, show K 0 = ⊤ from minimiser_of_le_one k.top (q 0).le (pow_zero _).le] at all
  have total : ∫ τ in 0..1, g τ = exc ⊤ V * (ent k (sys ⊤ V * X) - ent k (sys ⊤ V)) := by
    rw [eq, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (integrable_hull _ le_rfl zero_le_one) (integrable_hull _ le_rfl zero_le_one)]; rfl
  linarith [split p.le zero_le_one, nonneg p.le one, nonneg le_rfl (t n).le, mono ⟨k.bot, Class.bot _⟩ ⟨(m n).mem, o n⟩ bot_le,
    mul_le_mul_of_nonneg_left h pos.le, mul_lt_mul_of_pos_left last (pow_pos p 3)]

end SteinbergRankThree.Pads.Shares
