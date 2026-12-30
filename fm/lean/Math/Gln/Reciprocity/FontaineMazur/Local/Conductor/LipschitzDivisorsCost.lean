import Gln.Reciprocity.FontaineMazur.Local.Conductor.PlacesDeterminePairing
import Gln.Reciprocity.FontaineMazur.Local.Conductor.Lengths

noncomputable section

open Set Filter Topology
open Real hiding pi

namespace FontaineMazurTheory.Local.Conductor

open Cover

variable {K K₁ K₂ : Type} [Group K] [TowerGroup K] [Group K₁] [SheetGroup K₁] [Group K₂] [SheetGroup K₂] {Λ : DepthSpace}
  {G : Ground Λ} {law₁ : FrobeniusLaw K₁} {law₂ : FrobeniusLaw K₂} {π₁ : K →* K₁} {π₂ : K →* K₂} {Q₁ : Form K₁} {Q₂ : Form K₂}
  {r a a' b b' : ℝ} {f f' t t' : Pt K → ℝ} {β : ℝ → ℝ} {T : Sites K Λ}
  {V₁ : Cover.Places T.primes law₁} {V₂ : Cover.Places T.primes law₂}

def HasTestDivisorMajorantCost (π₁ : K →* K₁) (Q₁ : Form K₁) (r : ℝ) (f : Pt K → ℝ) (a : ℝ) : Prop :=
  ∃ Θ, IsTestDivisor Θ ∧ Θ 1 = 0 ∧ (∀ x : Pt K, |x.u| ≤ r → f x ≤ Θ (project π₁ x)) ∧ Q₁ Θ 1 ≤ a

theorem HasTestDivisorMajorantCost.mono (h : HasTestDivisorMajorantCost π₁ Q₁ r f a) (le : ∀ x : Pt K, |x.u| ≤ r → f' x ≤ f x) (le' : a ≤ a') : HasTestDivisorMajorantCost π₁ Q₁ r f' a' :=
  h.imp fun _ ⟨d, z, l, c⟩ => ⟨d, z, fun x hx => (le x hx).trans (l x hx), c.trans le'⟩

theorem HasTestDivisorMajorantCost.add (h : HasTestDivisorMajorantCost π₁ Q₁ r f a) (h' : HasTestDivisorMajorantCost π₁ Q₁ r f' a') : HasTestDivisorMajorantCost π₁ Q₁ r (fun x => f x + f' x) (a + a') := by
  obtain ⟨Θ, d, z, l, c⟩ := h
  obtain ⟨Θ', d', z', l', c'⟩ := h'
  exact ⟨_, d.add d', by simp [z, z'], fun x hx => add_le_add (l x hx) (l' x hx), (Q₁.map_add d.1 d'.1 1).trans_le (add_le_add c c')⟩

theorem HasTestDivisorMajorantCost.smul (h : HasTestDivisorMajorantCost π₁ Q₁ r f a) (b0 : 0 ≤ b) : HasTestDivisorMajorantCost π₁ Q₁ r (fun x => b * f x) (b * a) := by
  obtain ⟨Θ, d, z, l, c⟩ := h
  exact ⟨_, d.smul b0, by simp [z], fun x hx => mul_le_mul_of_nonneg_left (l x hx) b0, (Q₁.map_smul d.1 b 1).trans_le (by gcongr)⟩

structure LogCostLinearBound (π₁ : K →* K₁) (Q₁ : Form K₁) (r : ℝ) (t : Pt K → ℝ) (a b : ℝ) : Prop where
  first : 0 ≤ a
  second : 0 ≤ b
  hasTestDivisorMajorant₂Cost : ∀ n : ℕ, HasTestDivisorMajorantCost π₁ Q₁ r (fun x => min 1 ((2 ^ n * t x) ^ 2)) (a + b * n)

namespace LogCostLinearBound

protected theorem zero (z : ∀ x, t x = 0) : LogCostLinearBound π₁ Q₁ r t 0 0 :=
  ⟨le_rfl, le_rfl, fun _ => ⟨0, .zero, rfl, by simp [z], by simp [Kernel.form_zero]⟩⟩

theorem pullback (h : LogCostLinearBound π₂ Q₂ r t a b) (c₁ : T.IsCover G π₁ V₁ Q₁) (c₂ : T.IsCover G π₂ V₂ Q₂) (le : ∀ k, π₁ k = 1 → π₂ k = 1) :
    LogCostLinearBound π₁ Q₁ r t a b := by
  refine ⟨h.1, h.2, fun n => ?_⟩
  obtain ⟨Θ, d, z, l, c⟩ := h.hasTestDivisorMajorant₂Cost n
  obtain ⟨E, hE, e, form⟩ := c₁.exists_pullback c₂ le d.1
  exact ⟨E, ⟨hE, c₁.surjective_project.forall.2 fun x => (d.nonneg _).trans (e x).ge⟩, by simpa only [map_one, z] using e 1,
    fun x hx => (l x hx).trans (e x).ge, le_trans (by simpa only [map_one] using (form 1).le) c⟩

variable (h : LogCostLinearBound π₁ Q₁ r t a b)
include h

protected theorem add (h' : LogCostLinearBound π₁ Q₁ r t' a' b') : LogCostLinearBound π₁ Q₁ r (fun x => t x + t' x) (2 * (a + a')) (2 * (b + b')) := by
  refine ⟨by linarith [h.1, h'.1], by linarith [h.2, h'.2], fun n => (((h.hasTestDivisorMajorant₂Cost n).add (h'.hasTestDivisorMajorant₂Cost n)).smul zero_le_two).mono (fun x _ => ?_) (by linarith)⟩
  rw [mul_add]
  generalize 2 ^ n * t x = p, 2 ^ n * t' x = q
  rcases min_choice 1 (p ^ 2) with e | e <;> rcases min_choice 1 (q ^ 2) with e' | e' <;>
    linarith [min_le_left 1 ((p + q) ^ 2), min_le_right 1 ((p + q) ^ 2), sq_nonneg p, sq_nonneg q, sq_nonneg (p - q)]

theorem scale {A : ℝ} (one : 1 ≤ A) (t0 : ∀ x, 0 ≤ t' x) (le : ∀ x, t' x ≤ A * t x) : LogCostLinearBound π₁ Q₁ r t' (a + b * (2 * log A + 1)) b := by
  obtain ⟨k, lo, hi⟩ := exists_nat_pow_near one one_lt_two
  have hk : k ≤ 2 * log A := by
    have := log_le_log (by positivity) lo
    rw [log_pow] at this
    nlinarith [log_two_gt_d9, k.cast_nonneg (α := ℝ)]
  refine ⟨by nlinarith [h.1, h.2, log_nonneg one], h.2, fun n => (h.hasTestDivisorMajorant₂Cost (n + (k + 1))).mono (fun x _ => ?_) (by push_cast; nlinarith [h.2])⟩
  have := t0 x
  rw [pow_add, mul_assoc]
  gcongr
  exact (le x).trans (mul_le_mul_of_nonneg_right hi.le (by nlinarith [le x]))

theorem dyadic (t0 : ∀ x, 0 ≤ t x) (n : ℕ) : HasTestDivisorMajorantCost π₁ Q₁ r (fun x => min 1 (min (t x) (2 ^ n * t x ^ 2))) (4 * (a + b)) := by
  have ⟨a0, b0, _⟩ := h
  refine HasTestDivisorMajorantCost.mono (a := 4 * (a + b) - 2 * (a + (n + 2) * b) / 2 ^ n) ?_ (fun _ _ => le_rfl) (sub_le_self _ (by positivity))
  induction n with
  | zero => exact (h.hasTestDivisorMajorant₂Cost 0).mono (fun x _ => min_le_min le_rfl (by simp)) (by simp; linarith)
  | succ n ih =>
    refine (ih.add ((h.hasTestDivisorMajorant₂Cost (n + 1)).smul (b := (2 ^ n)⁻¹) (by positivity))).mono (fun x _ => ?_) (le_of_eq (by push_cast; field_simp; ring))
    have := t0 x
    rcases le_total 1 (2 ^ n * t x) with large | small
    · exact le_add_of_le_of_nonneg (min_le_min le_rfl ((min_le_left ..).trans (le_min le_rfl (by nlinarith)))) (by positivity)
    · refine le_add_of_nonneg_of_le (by positivity) ((min_le_right ..).trans ?_)
      rw [le_inv_mul_iff₀ (by positivity), mul_min_of_nonneg _ _ (by positivity), pow_succ 2 n]
      exact min_le_min small (by linarith [sq_nonneg (2 ^ n * t x)])

end LogCostLinearBound

structure IsPlateau (r : ℝ) (β : ℝ → ℝ) : Prop where
  isTest : Weil.IsTest β
  nonneg : ∀ u, 0 ≤ β u
  le_one : ∀ u, β u ≤ 1
  eq_one : ∀ u, |u| ≤ r / 2 → β u = 1
  eq_zero : ∀ u, r ≤ |u| → β u = 0

theorem len_sheet_mul (g : Gauge K) (a b : K) : g.len ⟨0, a * b⟩ ≤ g.len ⟨0, a⟩ + g.len ⟨0, b⟩ := by
  rw [show (⟨0, a * b⟩ : Pt K) = ⟨0, a⟩ * ⟨0, b⟩ by ext <;> simp]
  exact g.len_mul _ _

theorem exists_isPlateau (pos : 0 < r) : ∃ β, IsPlateau r β :=
  let β : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos pos, half_lt_self pos⟩
  ⟨β, ⟨β.contDiff, β.hasCompactSupport⟩, β.nonneg', fun _ => β.le_one, fun _ h => β.one_of_mem_closedBall (by simpa using h),
    fun _ h => β.zero_of_le_dist (by simpa using h)⟩

theorem LogCostLinearBound.le_pairing {g : Gauge K} (h : LogCostLinearBound π₁ Q₁ r g.len a b) (c : T.IsCover G π₁ V₁ Q₁) (hβ : IsPlateau r β) (r0 : 0 < r)
    (r1 : r ≤ 1) (sheet : ∀ x, g.len ⟨0, x.sheet⟩ ≤ g.len x) (ker : ∀ k, g.len ⟨0, k⟩ = 0 → π₁ k = 1) {D : Pt K₁ → ℝ}
    (hD : IsTest D) (D0 : ∀ x, 0 ≤ D (project π₁ x)) (D1 : D 1 ≤ 1) (lip : ∀ x, D 1 - D (project π₁ x) ≤ g.len x) :
    -(|Weil.pairing β 0| + 8 * (a + b)) ≤ Q₁ D 1 := by
  have g0 x : 0 ≤ g.len x := (abs_nonneg _).trans (g.abs_u_le x)
  have pos : 0 ≤ D 1 := by simpa only [map_one] using D0 1
  obtain ⟨C, C0, hC⟩ := exists_dist_le (ℓ := fun k : K => g.len ⟨0, k⟩) (g.continuous.comp (by fun_prop)) (fun _ => g0 _) g.len_one
    (len_sheet_mul g)
    (X := Fin _ → Fin _ → ℝ) ⟨⟨fun M i j => M i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩ (SheetGroup.rep.comp π₁)
    (SheetGroup.continuous_rep.comp c.continuous) fun k z => by simp [ker k z]
  have coord x : ‖(project π₁ x).coord - Pt.coord (1 : Pt K₁)‖ ≤ (C + 1) * g.len x := by
    rw [← dist_eq_norm, ← map_one (project π₁)]
    exact max_le ((Real.dist_0_eq_abs _).trans_le ((g.abs_u_le x).trans (by nlinarith [g0 x]))) ((hC x.sheet).trans (by nlinarith [g0 x, sheet x]))
  have hB := isTest_base (K := K₁) hβ.isTest
  have hE := hD.sub (hB.smul (D 1))
  have form : Q₁ (D - D 1 • base β) 1 = Q₁ D 1 - D 1 * Weil.pairing β 0 := by
    rw [Kernel.form_sub Q₁ hD (hB.smul _), Q₁.map_smul hB, Q₁.map_base hβ.isTest]; rfl
  have value x : (D - D 1 • base β : Pt K₁ → ℝ) (project π₁ x) = D (project π₁ x) - D 1 * β x.u := rfl
  generalize (D - D 1 • base β : Pt K₁ → ℝ) = E at hE form value
  have zero : E 1 = 0 := by simpa [hβ.eq_one 0 (by simp; positivity)] using value 1
  have turn x : reflect E (project π₁ x) = exp (-x.u) * E (project π₁ x⁻¹) := by rw [reflect_apply, map_inv, exp_neg]; rfl
  obtain ⟨A, second⟩ := exists_second_order hE zero
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max A 4 * (C + 1) ^ 2 / 4) one_lt_two
  obtain ⟨Θ, hΘ, Θ1, above, cost⟩ := (h.dyadic g0 n).smul zero_le_four
  have key := Kernel.form_nonneg c.hasCurve (x := 1) ⟨(hE.add hE.reflect).add hΘ.1, c.surjective_project.forall.2 fun x => ?_⟩ (by simp [zero, Θ1])
  · rw [Q₁.map_add (hE.add hE.reflect) hΘ.1, Q₁.map_add hE hE.reflect, Zeros.pairing_reflect Q₁ hE, inv_one, Pt.frequency_one, form] at key
    nlinarith [neg_abs_le (Weil.pairing β 0), abs_nonneg (Weil.pairing β 0)]
  simp only [Pi.add_apply, Pi.zero_apply]
  rcases le_total r |x.u| with far | near
  · simp only [turn, value, hβ.eq_zero _ far, hβ.eq_zero x⁻¹.u (by simpa using far), mul_zero, sub_zero]
    exact add_nonneg (add_nonneg (D0 _) (mul_nonneg (exp_pos _).le (D0 _))) (hΘ.nonneg _)
  have low y : -E (project π₁ y) ≤ min 1 (g.len y) := by
    rw [value]; exact le_min (by nlinarith [D0 y, hβ.le_one y.u]) (by nlinarith [lip y, hβ.le_one y.u])
  have first : -(E (project π₁ x) + reflect E (project π₁ x)) ≤ 4 * min 1 (g.len x) := by
    have three : exp (-x.u) ≤ 3 := (exp_le_exp.2 ((neg_le_abs _).trans (near.trans r1))).trans (by linarith [exp_one_lt_d9])
    rw [turn]
    nlinarith [low x, g.len_inv x ▸ low x⁻¹, exp_pos (-x.u), le_min zero_le_one (g0 x)]
  have square : -(E (project π₁ x) + reflect E (project π₁ x)) ≤ max A 4 * ((C + 1) * g.len x) ^ 2 := by
    rcases le_total ((C + 1) * g.len x) 1 with small | large
    · grw [← le_max_left]
      exact second _ _ small (coord x) (by simpa only [map_inv, g.len_inv] using coord x⁻¹)
    · grw [← le_max_right, first, min_le_left, ← large]; norm_num
  have top := above x near
  simp only [← min_assoc] at top
  rcases min_choice (min 1 (g.len x)) (2 ^ n * g.len x ^ 2) with e | e <;> linarith [mul_le_mul_of_nonneg_right hn.le (sq_nonneg (g.len x))]

end FontaineMazurTheory.Local.Conductor
