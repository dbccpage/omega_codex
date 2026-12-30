import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
namespace Maass.Descent.Counting
open MeasureTheory Set Real Filter Topology intervalIntegral

structure Profile (h : ℝ → ℝ) : Prop where
  mono {u v} : 0 ≤ u → u ≤ v → h u ≤ h v
  nonneg {u} : 0 ≤ u → 0 ≤ h u
  le_self {u} : 0 ≤ u → h u ≤ u
  bounded : ∃ B, ∀ u, 0 ≤ u → h u ≤ B

def area (h : ℝ → ℝ) : ℝ := ∫ x in 0..1, h x⁻¹

def harm (h : ℝ → ℝ) : ℝ := ∫ x in 0..1, 2 * (1 - x * h x⁻¹)

variable {h f g : ℝ → ℝ} {a b m y z ε : ℝ}

theorem Profile.integrable (p : Profile h) (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable (fun x => h x⁻¹) volume a b := by
  obtain ⟨B, l⟩ := p.bounded
  have o : Monotone fun u => h (max u 0) := fun u v l => p.mono (by simp) (by gcongr)
  have s : ∀ᵐ x ∂volume.restrict (uIoc a b), 0 ≤ x⁻¹ :=
    ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => inv_nonneg.2 ((le_min ha hb).trans hx.1.le)
  exact (intervalIntegrable_const (c := B)).mono_fun' ((o.measurable.comp measurable_inv).aestronglyMeasurable.congr
    (s.mono fun x hx => by simp only [Function.comp, max_eq_left hx])) (s.mono fun x hx => (abs_of_nonneg (p.nonneg hx)).trans_le (l _ hx))

theorem profile_min (l : 0 ≤ m) : Profile (min m) :=
  ⟨fun _ l => by gcongr, le_min l, fun _ => min_le_right .., m, fun _ _ => min_le_left ..⟩

theorem area_min (l : 1 ≤ m) : area (min m) = 1 + log m := by
  have p : 0 < m := by linarith
  have q : 0 < m⁻¹ := by positivity
  rw [area, ← integral_add_adjacent_intervals ((profile_min p.le).integrable le_rfl q.le) ((profile_min p.le).integrable q.le zero_le_one)]
  congr 1
  · rw [intervalIntegral.integral_congr_ae (g := fun _ => m) (.of_forall fun x hx => ?_)]
    · simp [p.ne']
    rw [uIoc_of_le q.le] at hx; exact min_eq_left (le_inv_of_le_inv₀ hx.1 hx.2)
  · rw [integral_congr (g := fun x => x⁻¹) fun x hx => ?_, integral_inv_of_pos q one_pos]
    · simp
    rw [uIcc_of_le (inv_le_one_of_one_le₀ l)] at hx; exact min_eq_right (inv_le_of_inv_le₀ p hx.1)

theorem area_congr (e : ∀ u, 0 ≤ u → f u = g u) : area f = area g :=
  integral_congr fun x hx => e _ (by simp_all)

theorem area_linear (pf : Profile f) (pg : Profile g) (ph : Profile h) (a b c : ℝ) (l : ∀ u, 1 ≤ u → a * f u ≤ b * g u + c * h u) :
    a * area f ≤ b * area g + c * area h := by
  have i {f} (p : Profile f) (a : ℝ) := (p.integrable le_rfl zero_le_one).const_mul a
  simp only [area, ← intervalIntegral.integral_const_mul]
  rw [← integral_add (i pg b) (i ph c)]
  exact integral_mono_on_of_le_Ioo zero_le_one (i pf a) ((i pg b).add (i ph c)) fun x hx => l _ ((one_le_inv₀ hx.1).2 hx.2.le)

def harmTo (h : ℝ → ℝ) (y : ℝ) : ℝ := (∫ x in 0..y, 2 * (1 - x * h x⁻¹)) - y * (1 - y * h y⁻¹)

namespace Profile
variable (p : Profile h)
include p

theorem integrable_harm (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable (fun x => 2 * (1 - x * h x⁻¹)) volume a b :=
  (intervalIntegrable_const.sub ((p.integrable ha hb).continuousOn_mul continuousOn_id)).const_mul 2

theorem harmTo_le (hy : 0 < y) : harmTo h y ≤ 2 * y := by
  have a := integral_mono_on hy.le (p.integrable_harm le_rfl hy.le) (intervalIntegrable_const (c := 2)) fun x hx => by
    nlinarith [mul_nonneg hx.1 (p.nonneg (inv_nonneg.2 hx.1))]
  have b : y * h y⁻¹ ≤ 1 := (mul_le_mul_of_nonneg_left (p.le_self (by positivity)) hy.le).trans mul_inv_le_one
  rw [intervalIntegral.integral_const, smul_eq_mul] at a
  unfold harmTo; nlinarith

theorem harmTo_le_add (hz : 0 < z) (l : z ≤ y) (s : ∀ u, y⁻¹ ≤ u → u ≤ z⁻¹ → h y⁻¹ + (1 - a) * (u - y⁻¹) ≤ h u) :
    harmTo h y ≤ harmTo h z + a * (y - z) := by
  have hy := hz.trans_le l
  have k (x) (hx : x ∈ Icc z y) : 2 * (1 - x * h x⁻¹) ≤ 2 * a + 2 * ((1 - a) * y⁻¹ - h y⁻¹) * x := by
    have x0 := hz.trans_le hx.1
    have := mul_le_mul_of_nonneg_left (s x⁻¹ (inv_anti₀ x0 hx.2) (inv_anti₀ hz hx.1)) x0.le
    linear_combination 2 * this - 2 * (1 - a) * mul_inv_cancel₀ x0.ne'
  have i := integral_mono_on l (p.integrable_harm hz.le hy.le) (Continuous.intervalIntegrable (by fun_prop) _ _) k
  rw [intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul _ fun x => x, integral_id, smul_eq_mul] at i
  rw [harmTo, harmTo, ← integral_add_adjacent_intervals (p.integrable_harm le_rfl hz.le) (p.integrable_harm hz.le hy.le)]
  linear_combination i + mul_le_mul_of_nonneg_left (k z ⟨le_rfl, l⟩) hz.le / 2 + (1 - a) * y * mul_inv_cancel₀ hy.ne'

theorem harm_le {α : Type*} {P : α → Prop} {φ c : α → ℝ} {ν σ : ℝ} (hν : 1 ≤ ν) (hσ : 0 ≤ σ) (low : ∀ u, 0 ≤ u → u ≤ ν → h u = u)
    (pos : ∀ X, P X → 0 ≤ φ X ∧ 0 ≤ c X)
    (cut : ∀ X, P X → ∀ Λ > 0, ∃ Y, P Y ∧ φ Y + c Y / Λ ≤ φ X + c X / Λ ∧
      ∀ u v, 0 ≤ u → u ≤ v → v ≤ Λ → h u + (1 - (σ + c Y)) * (v - u) ≤ h v) {X : α} (x : P X) : harm h ≤ φ X + (σ + c X) / ν := by
  have ν0 : 0 < ν := by linarith
  have e : harm h ≤ harmTo h ν⁻¹ := by
    simpa [harmTo, harm, low 1 zero_le_one hν] using p.harmTo_le_add (a := 0) (inv_pos.2 ν0) (inv_le_one_of_one_le₀ hν) fun u l l' => by
      simp only [inv_one, inv_inv] at l l' ⊢; rw [low 1 zero_le_one hν, low u (by linarith) l']; linarith
  have key (r : ℝ) (hr : 1 < r) (n : ℕ) : ∀ y > 0, ∀ X, P X → harmTo h y ≤ r * φ X + (σ + c X) * y + 2 * y / r ^ n := by
    have r0 : 0 < r := by linarith
    induction n with intro y hy X x
    | zero => obtain ⟨_, _⟩ := pos X x; exact (p.harmTo_le hy).trans (by simp; positivity)
    | succ n ih =>
      obtain ⟨z, rfl⟩ : ∃ z, y = r * z := ⟨y / r, by field_simp⟩
      have hz : 0 < z := (mul_pos_iff_of_pos_left r0).1 hy
      obtain ⟨Y, hY, l, s⟩ := cut X x z⁻¹ (by positivity)
      have a := p.harmTo_le_add hz (le_mul_of_one_le_left hz.le hr.le) fun u => s _ u (by positivity)
      simp only [div_inv_eq_mul] at l
      rw [show 2 * (r * z) / r ^ (n + 1) = 2 * z / r ^ n by rw [pow_succ]; field_simp]
      linear_combination a + ih z hz Y hY + mul_le_mul_of_nonneg_left l r0.le
  have lim (r : ℝ) (hr : 1 < r) : harm h ≤ r * φ X + (σ + c X) / ν + 0 :=
    ge_of_tendsto' (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hr)))
      fun n => e.trans (key r hr n _ (inv_pos.2 ν0) X x)
  simpa using ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 1))
    (eventually_nhdsWithin_of_forall (s := Ioi (1 : ℝ)) lim)

theorem jensen (hm : 1 ≤ m) : 2 + log m ≤ area h + m * harm h ∧ ∀ ε, 2 ≤ m → 0 < ε → ε ≤ 1 →
    area h + m * harm h < 2 + log m + ε ^ 2 / 16 → (1 - ε) * m ≤ h m ∧ h (2 * m) ≤ (1 + ε) * m := by
  have m0 : 0 < m := by linarith
  have q : 0 < m⁻¹ := by positivity
  have q1 := inv_le_one_of_one_le₀ hm
  have mq := mul_inv_cancel₀ m0.ne'
  have w : Continuous fun x : ℝ => 1 - 2 * m * x := by fun_prop
  have i {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) := (p.integrable ha hb).mul_continuousOn w.continuousOn
  have inv : IntervalIntegrable (fun x : ℝ => x⁻¹) volume m⁻¹ 1 :=
    intervalIntegrable_inv (fun x hx => ((lt_min q one_pos).trans_le hx.1).ne') continuousOn_id
  have i₁ := (i le_rfl q.le).sub ((w.intervalIntegrable _ _).const_mul (h (2 * m)))
  have i₂ := (i q.le zero_le_one).sub (inv.sub (intervalIntegrable_const (c := 2 * m)))
  set F := fun x => h x⁻¹ * (1 - 2 * m * x) - h (2 * m) * (1 - 2 * m * x)
  set G := fun x => h x⁻¹ * (1 - 2 * m * x) - (x⁻¹ - 2 * m)
  have total : (∫ x in 0..m⁻¹, F x) + ∫ x in m⁻¹..1, G x = area h + m * harm h - (2 + log m) := by
    have a : area h + m * harm h = (∫ x in 0..1, h x⁻¹ * (1 - 2 * m * x)) + ∫ _ in 0..1, 2 * m := by
      rw [area, harm, ← intervalIntegral.integral_const_mul, ← integral_add (i le_rfl zero_le_one) intervalIntegrable_const,
        ← integral_add (p.integrable le_rfl zero_le_one) ((p.integrable_harm le_rfl zero_le_one).const_mul m)]
      exact integral_congr fun x _ => by ring
    have b : ∫ x in 0..m⁻¹, 1 - 2 * m * x = 0 := by
      rw [intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul _ fun x => x]
      simp; field_simp; ring
    rw [a, ← integral_add_adjacent_intervals (i le_rfl q.le) (i q.le zero_le_one)]
    rw [integral_sub (i le_rfl q.le) ((w.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul, b,
      integral_sub (i q.le zero_le_one) (inv.sub intervalIntegrable_const), integral_sub inv intervalIntegrable_const,
      integral_inv_of_pos q one_pos]
    simp only [intervalIntegral.integral_const, smul_eq_mul, one_div, inv_inv]
    linarith
  have nF (x) (hx : x ∈ Ioc 0 m⁻¹) : 0 ≤ F x := by
    have x0 := hx.1
    have e := mul_inv_cancel₀ x0.ne'
    simp only [F, ← sub_mul]
    rcases le_total x⁻¹ (2 * m) with l | l
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (p.mono (by positivity) l)) (by nlinarith)
    · exact mul_nonneg (sub_nonneg.2 (p.mono (by positivity) l)) (by nlinarith)
  have lG (x) (hx : m⁻¹ ≤ x) : x⁻¹ - h x⁻¹ ≤ G x := by
    have x0 := q.trans_le hx
    have := mul_nonneg (sub_nonneg.2 (p.le_self (inv_pos.2 x0).le)) (show 0 ≤ m * x - 1 by nlinarith)
    simp only [G]; linear_combination 2 * this + 2 * m * mul_inv_cancel₀ x0.ne'
  have nG (x) (hx : x ∈ Ioc m⁻¹ 1) : 0 ≤ G x := (sub_nonneg.2 (p.le_self (inv_pos.2 (q.trans hx.1)).le)).trans (lG x hx.1.le)
  have part {f : ℝ → ℝ} {a b c d k : ℝ} (i : IntervalIntegrable f volume c d) (n : ∀ x ∈ Ioc c d, 0 ≤ f x) (l : c ≤ a) (l' : a ≤ b)
      (l'' : b ≤ d) (H : ∀ x ∈ Ioo a b, k ≤ f x) : (b - a) * k ≤ ∫ x in c..d, f x := by
    refine le_trans ?_ (integral_mono_interval l l' l'' (ae_restrict_of_forall_mem measurableSet_Ioc n) i)
    simpa using integral_mono_on_of_le_Ioo l' intervalIntegrable_const
      (i.mono_set (by rw [uIcc_of_le l', uIcc_of_le (by linarith)]; gcongr)) H
  have pF := part (k := 0) i₁ nF le_rfl le_rfl q.le (by simp)
  have pG := part (k := 0) i₂ nG le_rfl le_rfl q1 (by simp)
  refine ⟨by linarith, fun ε m2 hε ε1 s => ?_⟩
  have q2 : m⁻¹ ≤ 2⁻¹ := by gcongr
  have εq := mul_pos hε q
  constructor <;> by_contra! n
  · have b := part (k := ε / 2 * m) (b := (1 + ε / 2) * m⁻¹) i₂ nG le_rfl (by linarith) (by nlinarith only [q, q2, ε1]) fun x hx => by
      have x0 := q.trans hx.1
      have := p.mono (inv_pos.2 x0).le (inv_le_of_inv_le₀ m0 hx.1.le)
      have : (1 - ε / 2) * m ≤ x⁻¹ := by
        rw [← one_div, le_div_iff₀ x0]; nlinarith only [(lt_mul_inv_iff₀ m0).1 hx.2, hε, ε1]
      linarith [lG x hx.1.le]
    linarith [congr(ε ^ 2 * $mq), sq_nonneg ε]
  · have l : 0 ≤ (1 - ε / 4) * m⁻¹ := mul_nonneg (by linarith) q.le
    have b := part (k := ε / 4 * m) i₁ nF l (by linarith) le_rfl fun x hx => by
      have x0 := l.trans_lt hx.1
      have u := (mul_inv_lt_iff₀ m0).1 hx.1
      have : x⁻¹ ≤ (1 + ε / 2) * m := by rw [← one_div, div_le_iff₀ x0]; nlinarith only [u, hε, ε1]
      have v : ε / 2 * m ≤ h (2 * m) - h x⁻¹ := by linarith [p.le_self (inv_pos.2 x0).le]
      have := mul_le_mul v (show 1 / 2 ≤ 2 * m * x - 1 by linarith) (by norm_num) (le_trans (by positivity) v)
      simp only [F]; linarith
    linarith [congr(ε ^ 2 * $mq)]

end Maass.Descent.Counting.Profile
