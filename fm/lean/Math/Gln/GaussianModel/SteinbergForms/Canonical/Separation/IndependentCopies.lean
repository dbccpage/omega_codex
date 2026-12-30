import Gln.GaussianModel.SteinbergForms.Canonical.Separation.Defs
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Independence

noncomputable section
namespace SteinbergForms.Canonical.FunctionFieldWithConstants
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub PairedFactors Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓐 : FunctionFieldWithConstants K P} {w : Weight P} {f g : P → ℝ → ℝ} {S T : Set P} {θ η d : ℝ} {I : K.Mod Unit}

theorem dep_le_lead (i : I ≤ ball 0) (p : 0 ≤ θ) : dep θ I ⊥ ≤ θ * rk (lead θ I) := by rw [dep_eq i, sup_bot_eq]; exact len_ball_le_lead i p

theorem dep_add_dep (i : I ≤ ball 0) (p : 0 ≤ θ) : dep θ (ball 0) I + dep θ I ⊥ = θ := by
  simpa [dep_eq le_rfl ⊥, len_ball_ball p] using (dep_split (θ := θ) i i ⊥).symm

theorem dep_sub_dep (i : I ≤ ball 0) {s t : ℝ} (l : s ≤ t) : dep t I ⊥ - dep s I ⊥ ∈ Set.Icc ((t - s) * rk (lead s I)) ((t - s) * rk (lead t I)) := by
  rw [dep_eq i, dep_eq i, sup_bot_eq, sup_bot_eq, len_ball_add I l i.within, add_sub_cancel_left, ← len_inf_ball_eq_integral I l]
  exact ⟨mul_rk_lead_le I l, le_mul_rk_lead I l⟩

variable (𝓐) in
def IsLaw (f : P → ℝ → ℝ) : Prop := ∃ I : P → K.Mod Unit, 𝓐.Lat I ∧ (∀ y, I y ≤ ball 0) ∧ f = fun y t => rk (lead t (I y))

namespace IsLaw
variable (h : 𝓐.IsLaw f)
include h

theorem nonneg (y t) : 0 ≤ f y t := by obtain ⟨_, -, -, rfl⟩ := h; exact rk_nonneg _

theorem le_one (y t) : f y t ≤ 1 := by obtain ⟨_, -, -, rfl⟩ := h; exact rk_le_one _

theorem mono (y) : Monotone (f y) := by obtain ⟨_, -, -, rfl⟩ := h; exact monotone_rk_lead _

theorem shift (s) : ∃ g, 𝓐.IsLaw g ∧ ∀ y, ∀ t ≥ 0, g y t = f y (s + t) := by
  obtain ⟨I, i, -, rfl⟩ := h
  exact ⟨_, ⟨_, (i.twist (-s)).inf (.const (ball 0)), fun _ => inf_le_right, rfl⟩, fun y t p => by simp [lead_inf_ball _ p, add_comm]⟩

theorem join (h' : 𝓐.IsLaw g) : 𝓐.IsLaw (fun y t => f y t * g y t) ∧ 𝓐.IsLaw (fun y t => 1 - (1 - f y t) * (1 - g y t)) ∧
    ∃ e, 𝓐.IsLaw e ∧ ∀ y s t, f y s * g y t ≤ e y (s + t) ∧ e y (s + t) ≤ f y s + g y t := by
  obtain ⟨J, j, v, rfl⟩ := h'
  obtain ⟨κ, _, A, m, e⟩ := id j
  obtain ⟨T, t, o⟩ := 𝓐.exists_on m
  obtain ⟨I, i, u, l, rfl⟩ : ∃ I : P → K.Mod Unit, 𝓐.Lat I ∧ (∀ y, I y ≤ ball 0) ∧ (∀ y, Lies Tᶜ (I y)) ∧ f = fun y t => rk (lead t (I y)) := by
    obtain ⟨I, i, u, rfl⟩ := h
    obtain ⟨S, c, l⟩ := i.exists_lies
    obtain ⟨g, -, d⟩ := exists_perm_disjoint Set.countable_empty c t (by simp)
    exact ⟨_, i.move g, fun y => move_le_ball.2 (u y), fun y => by have := l y; sites, by simp⟩
  have a (y) : Apart (I y) (J y) := by have := o y; have := l y; subst e; sites
  have r (y s t) : rk (lead s (I y) ⊓ lead t (J y)) = rk (lead s (I y)) * rk (lead t (J y)) := Indep.rk_inf (by have := a y; sites)
  have k (y) := mul_le_inf (u y) (v y) (a y)
  refine ⟨⟨_, i.inf j, fun y => inf_le_left.trans (u y), by simp only [(a _).lead_inf, r]⟩, ⟨_, i.sup j, fun y => sup_le (u y) (v y), ?_⟩,
    _, ⟨fun y => I y * J y, ?_, fun y => (k y).trans (inf_le_left.trans (u y)), rfl⟩,
      fun y s t => ⟨(r ..).ge.trans (rk_mono (inf_le_lead_mul s t (a y))), (rk_mono (lead_mul_le s t (a y))).trans (rk_sup_le ..)⟩⟩
  · ext y t; rw [(a y).lead_sup]; linarith [rk_sup_add_inf (lead t (I y)) (lead t (J y)), r y t t]
  convert (i.pow.relImage m.lat).inf i using 2 with y
  have := o y; have := l y
  rw [← inf_eq_left.2 ((k y).trans inf_le_left), ← e, mul_eq_smul, smul_relImage, inf_assoc]
  simp [inf_eq_right.2 (le_sub_span (I y))]

theorem sum (N : ℕ) : 𝓐.IsLaw fun y t => 1 - (1 - f y t) ^ N := by
  induction N with
  | zero => exact ⟨_, .const ⊥, fun _ => bot_le, by simp⟩
  | succ N i => simpa [pow_succ] using (i.join h).2.1

theorem pow (N : ℕ) : 𝓐.IsLaw fun y t => f y t ^ (N + 1) := by
  induction N with
  | zero => simpa
  | succ N i => exact (i.join h).1

omit h in
theorem spread (e : 0 < η) : ∃ κ > 0, ∀ δ ∈ Set.Ioc 0 1, ∀ f, 𝓐.IsLaw f → ∃ g, 𝓐.IsLaw g ∧ ∀ y t, (δ ≤ f y t → 1 - g y t ≤ η) ∧ (f y t ≤ κ * δ → g y t ≤ η) := by
  obtain ⟨C, c, q⟩ := ((Real.tendsto_exp_neg_atTop_nhds_zero.eventually_le_const e).and (eventually_ge_atTop 0)).exists
  refine ⟨η / (C + 1), by positivity, fun δ ⟨p, l⟩ f h => ⟨_, h.sum ⌈C / δ⌉₊, fun y t => ⟨fun u => ?_, fun u => ?_⟩⟩⟩
  · refine (sub_sub_cancel ..).trans_le ((pow_le_pow_left₀ (sub_nonneg.2 (h.le_one ..)) (Real.one_sub_le_exp_neg _) _).trans (le_trans ?_ c))
    rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_neg, neg_le_neg_iff]
    grw [← u, ← Nat.le_ceil]; field_simp; rfl
  have : ⌈C / δ⌉₊ * f y t ≤ η := by grw [u, Nat.ceil_lt_add_one (by positivity)]; field_simp; linarith
  linarith [one_add_mul_sub_le_pow (a := 1 - f y t) (by linarith [h.le_one y t]) ⌈C / δ⌉₊]

theorem threshold {p q : ℝ} (l : p < q) (m : q ∈ Set.Ioc 0 1) (e : 0 < η) :
    ∃ g, 𝓐.IsLaw g ∧ ∀ y t, (q ≤ f y t → 1 - g y t ≤ η) ∧ (f y t ≤ p → g y t ≤ η) := by
  obtain ⟨κ, z, s⟩ := spread (𝓐 := 𝓐) e
  have q₀ := m.1
  obtain ⟨N, n⟩ := exists_pow_lt_of_lt_one z ((div_lt_one q₀).2 l)
  obtain ⟨g, a, s⟩ := s (q ^ (N + 1)) ⟨by positivity, pow_le_one₀ q₀.le m.2⟩ _ (h.pow N)
  refine ⟨g, a, fun y t => ⟨fun u => (s y t).1 (by gcongr), fun u => (s y t).2 ?_⟩⟩
  have := h.nonneg y t
  rw [← div_le_iff₀ (by positivity), ← div_pow, pow_succ]
  exact (mul_le_of_le_one_right (by positivity) ((div_le_one q₀).2 (u.trans l.le))).trans (by grw [u, n])

theorem power (N : ℕ) (d : ℝ) : ∃ g, 𝓐.IsLaw g ∧ ∀ y, 1 - g y 0 ≤ (N + 1) * (1 - f y 0) ∧ g y ((N + 1) * d) ≤ (N + 1) * f y d := by
  induction N with
  | zero => exact ⟨f, h, by simp⟩
  | succ N i =>
    obtain ⟨g, l, i⟩ := i
    obtain ⟨e, k, j⟩ := (l.join h).2.2
    refine ⟨e, k, fun y => ?_⟩
    rw [Nat.cast_succ, add_one_mul _ d]
    exact ⟨by nlinarith [add_zero (0 : ℝ) ▸ (j y 0 0).1, l.le_one y 0, h.le_one y 0, i y], by linarith [(j y ((N + 1) * d) d).2, i y]⟩

omit h in
theorem deepen (p : 0 < d) (θ) (e : 0 < η) : ∃ κ > 0, ∀ f s, 𝓐.IsLaw f →
    ∃ g, 𝓐.IsLaw g ∧ ∀ y, (1 - f y s ≤ κ → 1 - g y 0 ≤ η) ∧ (f y (s + d) ≤ κ → g y θ ≤ η) := by
  obtain ⟨N, n⟩ := exists_nat_ge (θ / d)
  refine ⟨η / (N + 1), by positivity, fun f s h => ?_⟩
  obtain ⟨k, h, u⟩ := h.shift s
  obtain ⟨g, l, v⟩ := h.power N d
  refine ⟨g, l, fun y => ⟨fun a => ?_, fun a => (l.mono y (show θ ≤ (N + 1) * d by linarith [(div_le_iff₀ p).1 n])).trans ?_⟩⟩
  · grw [(v y).1, u y 0 le_rfl, add_zero, a]; field_simp; rfl
  · grw [(v y).2, u y d p.le, a]; field_simp; rfl

end IsLaw

variable [w.IsMean]

theorem separates_of (h : ∀ ε > 0, ∃ d > 0, ∀ η > 0, ∃ f s, 𝓐.IsLaw f ∧ w.prob {y | (y ∈ S → 1 - f y s ≤ η) ∧ (y ∉ S → f y (s + d) ≤ η)}ᶜ ≤ ε) :
    𝓐.Separates w S := fun θ p ε _ => by
  obtain ⟨η, e, rfl⟩ : ∃ η > 0, 2 * θ * η = ε := ⟨ε / (2 * θ), by positivity, by field_simp⟩
  obtain ⟨d, d₀, h⟩ := h η e
  obtain ⟨κ, z, k⟩ := IsLaw.deepen (𝓐 := 𝓐) d₀ θ e
  obtain ⟨f, s, l, h⟩ := h κ z
  obtain ⟨_, ⟨I, i, u, rfl⟩, k⟩ := k f s l
  set B := {y | (y ∈ S → 1 - f y s ≤ κ) ∧ (y ∉ S → f y (s + d) ≤ κ)}
  refine ⟨I, i, u, (w.mono (g := fun y => θ * η + Bᶜ.indicator (fun _ => θ) y) fun y => ?_).trans (by simp [Weight.indicator_const]; nlinarith)⟩
  have := dep_add_dep (u y) p.le
  by_cases m : y ∈ B
  · rw [Set.indicator_of_notMem (not_not.2 m)]
    split
    · nlinarith [(k y).1 (m.1 ‹_›), (dep_sub_dep (u y) p.le).1, dep_nonneg 0 (I y) ⊥]
    · nlinarith [(k y).2 (m.2 ‹_›), dep_le_lead (u y) p.le]
  rw [Set.indicator_of_mem m]; split <;> nlinarith [dep_nonneg θ (I y) ⊥, dep_nonneg θ (ball 0) (I y)]

end SteinbergForms.Canonical.FunctionFieldWithConstants
