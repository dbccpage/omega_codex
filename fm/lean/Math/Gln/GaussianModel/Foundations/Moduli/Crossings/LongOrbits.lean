import Gln.GaussianModel.Foundations.Moduli.Crossings.CrossingRule
import Gln.GaussianModel.Foundations.Moduli.Crossings.ShortPeriods
import Gln.GaussianModel.Foundations.Moduli.Crossings.LowerBound

noncomputable section
namespace GaussianFoundations.Moduli.Crossings
open Filter Topology Set MeasureTheory Real
open _root_.GaussianFoundations.Flow (line)
open scoped ENNReal Pointwise
variable {L : Lin} [World L] [Sheaves L] [Places L] {c : SmoothCurve L} {v : L.Place} {Λ t ℓ : ℝ} {n : ℕ}

theorem exists_length {Ω : Lin} [Tensor Ω] {x : c.Valued Ω} (f : c.Free Λ x) (Λ₀ : 0 < Λ) (p : 0 < t) (m : line.real t ∈ c.periods x) :
    ∃ ℓ > Λ, line.HasLength (c.periods x) ℓ := by
  let H : AddSubgroup ℝ := Subgroup.toAddSubgroup' (c.periods x)
  obtain ⟨ℓ, least⟩ := H.exists_isLeast_pos (fun e => p.ne' (H.eq_bot_iff_forall.1 e t m)) Λ₀
    (disjoint_right.2 fun ξ i => f ξ (Ioo_subset_Ioc_self i))
  refine ⟨ℓ, not_le.1 fun l => f ℓ ⟨least.1.2, l⟩ least.1.1, least.1.2, ⟨line.real ℓ, least.1.1, rfl⟩, fun u (m : line.pos u ∈ H) => ?_⟩
  simpa [AddSubgroup.cyclic_of_min least, AddSubgroup.mem_closure_singleton, eq_comm] using m

theorem exists_power [PrimePowers] (l : line.HasLength (c.stab v) ℓ) (p : 0 < t) (m : line.real t ∈ c.stab v) :
    ∃ p i j : ℕ, c.HasChar p ∧ ℓ = log (p ^ i : ℕ) ∧ t = log ((p ^ i) ^ j : ℕ) := by
  obtain ⟨q, i, hq, e⟩ := PrimePowers.out c (x := c.place v) (fun _ _ _ _ h => h.2 v) l
  obtain ⟨j, k : t = _⟩ := l.dvd _ m
  lift j to ℕ using Int.cast_nonneg_iff.1 (pos_of_mul_pos_left (k ▸ p) l.pos.le).le
  exact ⟨q, i, j, ⟨hq, v, i, e ▸ l⟩, by simp [e], by simp [k, e]⟩

variable (c) in
def weight (Λ : ℝ) (n : ℕ) : ℝ := ∫ v, atom c Λ (log n) v

theorem atom_nonneg : 0 ≤ atom c Λ t := indicator_nonneg (by simp)

variable (c) [LocalCrossings c.toCurve]

theorem multiplies : ∀ᵐ v, Multiplies ((c.κ v).map line.pos) := by
  filter_upwards [c.isLocal, c.κ_mul fun _ _ => c.smooth] with v h mul
  constructor <;> simp only [Measure.map_apply line.measurable_pos measurableSet_Icc]
  · intro a b a' b' p n q
    have sub : line.pos ⁻¹' Icc a b * line.pos ⁻¹' Icc a' b' ⊆ line.pos ⁻¹' Icc (a + a') (b + b') :=
      mul_subset_iff.2 fun _ i _ j => ⟨add_le_add i.1 j.1, add_le_add i.2 j.2⟩
    grw [← sub, mul _ _ (exp a) (line.isCompact_preimage_pos isCompact_Icc) (line.isCompact_preimage_pos isCompact_Icc) (fun m => p.not_ge m.1) n
      (fun m => q.not_ge (sub m).1) fun _ m => exp_le_exp.2 m.1]
    rw [ENNReal.mul_inv (by simp [exp_pos]) (by simp), exp_neg, ENNReal.ofReal_inv_of_pos (exp_pos a)]
  · intro a b
    have m := line.measurable_pos (measurableSet_Icc (a := a) (b := b))
    rw [inv_le_mul_inv (by simp [exp_pos]) (by simp), show line.pos ⁻¹' Icc (-b) (-a) = (·⁻¹) ⁻¹' (line.pos ⁻¹' Icc a b) by ext; simp; grind,
      ← Measure.map_apply measurable_inv m, h.inv, withDensity_apply _ m, ← lintegral_const_mul _ (by fun_prop), ← setLIntegral_one]
    refine setLIntegral_mono' m fun z i => ?_
    rw [← ENNReal.ofReal_mul (exp_nonneg _), ENNReal.one_le_ofReal]
    exact (one_le_div (line.exp_pos z)).2 (exp_le_exp.2 i.2)

theorem κ_one (v) : c.κ v {1} = 0 := by simpa using (c.radon_κ v).null

theorem integrable_atom (Λ) (n : ℕ) : Integrable (atom c Λ (log n)) := by
  obtain e | p := (log_natCast_nonneg n).eq_or_lt
  exacts [by simp [← e, atom, Measure.real, κ_one], (isAtom c Λ p).regular.integrable]

variable [PrimePowers] (Λ₀ : 0 < Λ)
include Λ₀

theorem exists_place (ne : weight c Λ n ≠ 0) : 1 < n ∧ ∃ (v : L.Place) (p i j : ℕ), c.HasChar p ∧ n = (p ^ i) ^ j ∧ Λ < log (p ^ i : ℕ) ∧
    line.HasLength (c.stab v) (log (p ^ i : ℕ)) ∧ line.real (log n) ∈ c.stab v := by
  obtain ⟨v, ne, h⟩ := ((frequently_ae_ne_zero_of_integral_ne_zero ne).and_eventually c.isLocal).exists
  obtain ⟨l, ne⟩ := indicator_apply_ne_zero.1 ne
  have pos : 0 < log n := (log_natCast_nonneg n).lt_of_ne fun e => by simp [← e, Measure.real, κ_one] at ne
  obtain ⟨_, rfl, m⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (ENNReal.toReal_ne_zero.1 ne).1 (ae_restrict_of_ae (ae_stab h))
  obtain ⟨ℓ, lt, l⟩ := exists_length (free_of_long h l) Λ₀ pos m
  obtain ⟨p, i, j, hp, rfl, e⟩ := exists_power l pos m
  have one := (log_pos_iff n.cast_nonneg).1 pos
  have := hp.1.pos
  exact ⟨mod_cast one, v, p, i, j, hp, Nat.cast_injective (log_injOn_pos (one_pos.trans one) (mem_Ioi.2 (by positivity)) e), lt, l, m⟩

theorem lintegral_le (N : ℕ) : ∃ K ≠ ∞, ∀ x ≥ (2 : ℝ), ∀ (g : ℝ → ℝ≥0∞) (M), Measurable g → g ≤ (Icc x (x + N + 1)).indicator (fun _ => M) →
    ∫⁻ z, g (line.pos z) ∂c.κTotal ≤ M * K + ∑' n : ℕ, .ofReal (weight c Λ n) * g (log n) := by
  have m {a b} := line.measurable_pos (measurableSet_Icc (a := a) (b := b))
  have := total_ne_top c (b := Λ + 5 + 3) one_pos subset_rfl
  refine ⟨(N + 1) * (3 * c.κTotal (line.pos ⁻¹' Icc 1 (Λ + 5 + 3))), by finiteness, fun x two g M mg le => ?_⟩
  have a n := (integrable_atom c Λ n).aemeasurable.ennreal_ofReal
  simp only [weight, ofReal_integral_eq_lintegral_ofReal (integrable_atom c Λ _) (.of_forall atom_nonneg), ← lintegral_mul_const'' _ (a _), ← mul_assoc]
  rw [← lintegral_tsum fun n => (a n).mul_const _, total_apply c m, ← lintegral_const_mul _ (measurable_κ_apply c m),
    ← lintegral_add_left ((measurable_κ_apply c m).const_mul _)]
  refine (Measure.lintegral_bind_le _ _ c.measurable_κ.aemeasurable).trans (lintegral_mono_ae ?_)
  filter_upwards [c.isLocal, multiplies c] with v h mul
  by_cases l : v ∈ long c Λ
  · have fin z : c.κ v {z} ≠ ∞ := by
      obtain rfl | n := eq_or_ne z 1
      exacts [by simp [κ_one], (h.radon.finite isCompact_singleton (singleton_subset_iff.2 n)).ne]
    simp only [atom, indicator_of_mem l, ofReal_measureReal (fin _), mul_comm _ (g _), ← lintegral_indicator_const (.singleton _)]
    rw [← lintegral_tsum fun _ => aemeasurable_const.indicator (.singleton _)]
    refine le_add_left (lintegral_mono_ae ((ae_stab h).mono fun z m => ?_))
    obtain o | pos := le_or_gt (line.pos z) 0
    · exact (le _).trans ((indicator_of_notMem (fun i => by linarith [i.1]) _).trans_le bot_le)
    obtain ⟨ℓ, -, l⟩ := exists_length (free_of_long h l) Λ₀ pos m
    obtain ⟨p, i, j, -, -, e⟩ := exists_power l pos m
    exact le_trans (by rw [← e]; simp) (ENNReal.le_tsum ((p ^ i) ^ j))
  · obtain ⟨z, i, s⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae l (ae_restrict_of_ae (ae_stab h))
    have := mul.long (ξ := x) (t := line.pos z) (Ioo_subset_Icc_self i)
    simp only [Measure.map_apply line.measurable_pos measurableSet_Icc] at this
    refine le_add_right ((lintegral_mono fun z => le (line.pos z)).trans ?_)
    grw [lintegral_indicator_const_comp line.measurable_pos measurableSet_Icc,
      this (ne_zero_of_period (t := line.pos z) h s (four_pos.trans i.1) (Icc_mem_nhds (by simp) (by simp))) two, mul_assoc, mul_assoc]

theorem plenty_weight : Plenty (weight c Λ) := fun δ δ₀ => by
  obtain ⟨f, C, t, low⟩ := lower c.crosses_total δ₀
  obtain ⟨M, M₀, top⟩ := t.exists_le
  obtain ⟨K, fin, le⟩ := lintegral_le c Λ₀ ⌈2 * δ⌉₊
  have := t.smooth.continuous
  refine ⟨f, C + M * K.toReal, t, ?_⟩
  filter_upwards [low, eventually_ge_atTop (δ + 2)] with x low far
  replace le := le (x - δ) (by linarith) (fun ξ => .ofReal (f (ξ - x))) (.ofReal M) (by fun_prop) <|
    le_indicator (fun _ _ => ENNReal.ofReal_le_ofReal (top _)) fun ξ m => by
      rw [not_imp_comm.1 t.near fun i => m ⟨by linarith [i.1], by linarith [i.2, Nat.le_ceil (2 * δ)]⟩, ENNReal.ofReal_zero]
  have w n : 0 ≤ weight c Λ n := integral_nonneg atom_nonneg
  have w' (n : ℕ) := mul_nonneg (w n) (t.nonneg (log n - x))
  simp only [← ENNReal.ofReal_mul (w _), ← ENNReal.ofReal_tsum_of_nonneg w' (t.hasSum (.inr (by linarith))).summable] at le
  replace le := ENNReal.toReal_le_add le (by finiteness) (by finiteness)
  rw [← integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => t.nonneg _) (this.comp' (line.continuous_pos.fun_sub continuous_const)).aestronglyMeasurable,
    ENNReal.toReal_ofReal_mul _ _ M₀.le, ENNReal.toReal_ofReal (tsum_nonneg w'), ← window] at le
  linarith [le_mul_of_one_le_right (mul_nonneg M₀.le K.toReal_nonneg) (one_le_exp (x := x / 2) (by linarith))]

theorem atom_le : ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, c.κTotal {z | line.pos z = log n} ≤ .ofReal (K + weight c Λ n) := by
  obtain ⟨K, fin, le⟩ := lintegral_le c Λ₀ 0
  refine ⟨K.toReal, ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2).mono fun n (two : 2 ≤ log n) => ?_⟩
  replace le := le _ two (({log n} : Set ℝ).indicator fun _ => 1) 1 (measurable_const.indicator (.singleton _))
    (indicator_le_indicator_of_subset (by simp) (by simp))
  have pos {m : ℕ} (l : 2 ≤ log m) : (0 : ℝ) < m := one_pos.trans ((log_pos_iff m.cast_nonneg).1 (by linarith))
  rw [lintegral_indicator_const_comp line.measurable_pos (.singleton _), tsum_eq_single n fun m ne => by
    rw [indicator_of_notMem (s := {log n}) fun e : log m = log n => ne (Nat.cast_injective (log_injOn_pos (pos (e ▸ two)) (pos two) e)), mul_zero]] at le
  rw [weight, ENNReal.ofReal_add K.toReal_nonneg (integral_nonneg atom_nonneg), ENNReal.ofReal_toReal fin]
  simpa [preimage, weight] using le

omit Λ₀

theorem infinite : {p | c.HasChar p}.Infinite := (plenty_weight c one_pos).infinite fun _ ne =>
  let ⟨_, _, p, i, j, hp, e, _⟩ := exists_place c one_pos ne
  ⟨p, hp, hp.1, i * j, pow_mul p i j ▸ e⟩

end GaussianFoundations.Moduli.Crossings
