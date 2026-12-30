import Gln.GaussianModel.Foundations.Motives.GaloisMarks.LipschitzAverages
import Gln.GaussianModel.Foundations.Motives.GaloisMarks.Strips
import Gln.GaussianModel.Foundations.Motives.GaloisMarks.LatticeExpressions
import Gln.GaussianModel.Foundations.Motives.Reductions.Liouville
import Gln.GaussianModel.Foundations.Motives.Reductions.Measurable
import Gln.GaussianModel.Foundations.Motives.Reductions.FlagDistance

noncomputable section
namespace GaussianFoundations.Motives.Marks
open MeasureTheory Set Real Filter Topology
open Integers (PrimePlace placesOver window primesIn log_prime_pos prime_pos weight_pos)
open scoped BigOperators

section
variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ} {a b c : ℝ}

def MeanLE (μ : Measure Ω) (a : ℝ) (f : Ω → ℝ) : Prop := ∃ η, Integrable η μ ∧ ∫ ω, η ω ∂μ ≤ a ∧ ∀ᵐ ω ∂μ, f ω ≤ η ω

namespace MeanLE

theorem of (i : Integrable f μ) : MeanLE μ (∫ ω, f ω ∂μ) f := ⟨f, i, le_rfl, by simp⟩
theorem const (μ : Measure Ω) [IsFiniteMeasure μ] (c : ℝ) : MeanLE μ (μ.real univ * c) fun _ => c := by simpa using of (integrable_const (μ := μ) c)

theorem mono (h : MeanLE μ a f) (l : a ≤ b) (k : ∀ᵐ ω ∂μ, g ω ≤ f ω) : MeanLE μ b g :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, EventuallyLE.trans k h.2.2⟩

theorem le (h : MeanLE μ a f) (l : a ≤ b) : MeanLE μ b f := h.mono l (by simp)

theorem add : MeanLE μ a f → MeanLE μ b g → MeanLE μ (a + b) fun ω => f ω + g ω :=
  fun ⟨_, i, x, h⟩ ⟨_, j, y, k⟩ => ⟨_, i.add j, (integral_add i j).trans_le (add_le_add x y), EventuallyLE.add_le_add h k⟩

theorem mul (h : MeanLE μ a f) (p : 0 ≤ c) : MeanLE μ (c * a) fun ω => c * f ω :=
  let ⟨_, i, x, h⟩ := h; ⟨_, i.const_mul c, by grw [integral_const_mul, x], h.mono fun _ h => mul_le_mul_of_nonneg_left h p⟩

theorem div (h : MeanLE μ a f) (p : 0 ≤ c) : MeanLE μ (a / c) fun ω => f ω / c := by simpa only [inv_mul_eq_div] using h.mul (inv_nonneg.2 p)

theorem sum (s : Finset I) {a : I → ℝ} {f : I → Ω → ℝ} (h : ∀ i, MeanLE μ (a i) (f i)) : MeanLE μ (∑ i ∈ s, a i) fun ω => ∑ i ∈ s, f i ω := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, by simp⟩
  | cons i s _ ih => simpa using (h i).add ih

theorem expect [Fintype I] [Nonempty I] {f : I → Ω → ℝ} (h : ∀ i, MeanLE μ a (f i)) : MeanLE μ a fun ω => 𝔼 i, f i ω := by
  simpa [Fintype.expect_eq_sum_div_card] using (sum .univ h).div (Fintype.card I).cast_nonneg

theorem integral_le (h : MeanLE μ a f) (i : Integrable f μ) : ∫ ω, f ω ∂μ ≤ a := let ⟨_, j, x, h⟩ := h; (integral_mono_ae i j h).trans x

end MeanLE

theorem integrable_expect [Fintype I] {f : I → Ω → ℝ} (h : ∀ i, Integrable (f i) μ) : Integrable (fun ω => 𝔼 i, f i ω) μ := by
  simpa only [Fintype.expect_eq_sum_div_card] using (integrable_finsetSum .univ fun i _ => h i).div_const _

theorem integral_expect [Fintype I] {f : I → Ω → ℝ} (h : ∀ i, Integrable (f i) μ) : ∫ ω, 𝔼 i, f i ω ∂μ = 𝔼 i, ∫ ω, f i ω ∂μ := by
  simp only [Fintype.expect_eq_sum_div_card, integral_div, integral_finsetSum _ fun i _ => h i]

theorem expect_mul_right [Fintype I] [Group I] (f : I → ℝ) (x : I) : 𝔼 g, f (g * x) = 𝔼 g, f g :=
  Fintype.expect_equiv (.mulRight x) _ _ fun _ => rfl

end

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {ℓ P H c h ξ : ℝ} {f : PrimePlace L → ℝ} {p : Nat.Primes}

theorem window_eq_loads : window D ℓ P = loads D (weights ℓ P) := by
  ext S m
  rw [Integers.window_apply, loads, support_weights, Measure.coe_finsetSum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun p h => by rw [weights_of_mem h, Measure.smul_apply, Measure.map_apply (by fun_prop) m]; rfl

theorem real_window : (window D ℓ P).real univ = (weights ℓ P).degree := by rw [window_eq_loads, loads_real_univ (weights_nonneg _ _)]

theorem ae_window {Q : PrimePlace L → Prop} (h : ∀ p : Nat.Primes, log p ∈ Ico P (P + ℓ) → ∀ᵐ v ∂placesOver D p, Q (p, v)) :
    ∀ᵐ ω ∂window D ℓ P, Q ω := by
  rw [window_eq_loads]; exact ae_loads.2 fun p k => h p (Integers.mem_primesIn.1 (support_weights ▸ Finsupp.mem_support_iff.2 k.ne'))

theorem integrable_window (h : ∀ p, Integrable (fun v => f (p, v)) (placesOver D p)) : Integrable f (window D ℓ P) := by
  rw [window_eq_loads]; exact integrable_loads.2 fun p _ => h p

theorem integral_window (i : Integrable f (window D ℓ P)) :
    ∫ ω, f ω ∂window D ℓ P = ∑ p ∈ primesIn ℓ P, log p / p * ∫ v, f (p, v) ∂placesOver D p := by
  rw [window_eq_loads] at i ⊢
  rw [integral_loads (weights_nonneg _ _) support_weights.le i]; exact Finset.sum_congr rfl fun p h => by rw [weights_of_mem h]

theorem integral_split (i : ∀ ℓ P, Integrable f (window D ℓ P)) (p : 0 ≤ ℓ) (P) (n : ℕ) :
    ∫ ω, f ω ∂window D (n * ℓ) P = ∑ k ∈ .range n, ∫ ω, f ω ∂window D ℓ (P + k * ℓ) := by
  induction n with
  | zero => simp [integral_window (i ..), show primesIn 0 P = ∅ by ext; simp]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, ← integral_add_measure (i ..) (i ..)]
    simp only [window_eq_loads, Nat.cast_succ, add_one_mul, weights_add (mul_nonneg n.cast_nonneg p) p, loads_add (weights_nonneg _ _) (weights_nonneg _ _)]

theorem ae_lies : ∀ᵐ ω ∂window D ℓ P, LiesOver D ω.1 ω.2 := ae_window fun p _ => ae_liesOver D p

@[fun_prop] theorem measurable_thick (h ξ) : Measurable (D.thick h ξ) :=
  measurable_from_prod_countable_right fun p => (Places.measurable_order (D.div p)).const_mul (h * log p * exp ξ)

theorem thick_pos {ω : PrimePlace L} (o : LiesOver D ω.1 ω.2) (p : 0 < h) (ξ) : 0 < D.thick h ξ ω := by
  have := o.pos; have := log_prime_pos ω.1; unfold PrimeDivisors.thick; positivity

theorem thick_le {ω : PrimePlace L} {h' ξ'} (o : LiesOver D ω.1 ω.2) (p : 0 ≤ h) (l : h ≤ h') (k : ξ ≤ ξ') : D.thick h ξ ω ≤ D.thick h' ξ' ω := by
  have := o.pos; have := log_prime_pos ω.1; have := p.trans l; unfold PrimeDivisors.thick; gcongr

theorem weight_le_log (l : P ≤ log p) : exp P * (log p / p) ≤ log p := by
  have := weight_pos p; grw [l, exp_log (prime_pos p), mul_div_cancel₀ _ (prime_pos p).ne']

section
variable {f : L.Place → ℝ → ℝ} (k : HasTotalLengthLeCost H f)
include k

theorem mean_over (p) {Δ : ℝ} (d : 0 < Δ) : MeanLE (placesOver D p) (H / Δ) fun v => f v (Δ * D.ord p v) := by
  obtain ⟨δ, i, -, s, l⟩ := k.exists_loss D
  exact (((MeanLE.of (i p)).le (by simpa using s {p})).div d.le).mono le_rfl ((l p).mono fun v l => (le_div_iff₀' d).2 (l Δ d))

theorem cost_exists_meanLE_window (pos : 0 < c) : ∃ u : Nat.Primes → ℝ, 0 ≤ u ∧ (∀ S, ∑ p ∈ S, u p ≤ H) ∧ ∀ ℓ P (Δ : Nat.Primes → ℝ),
    (∀ p : Nat.Primes, P ≤ log p → c * (log p / p) ≤ Δ p) →
      MeanLE (window D ℓ P) ((∑ p ∈ primesIn ℓ P, u p) / c) fun ω => f ω.2 (Δ ω.1 * D.ord ω.1 ω.2) := by
  obtain ⟨δ, i, n, s, l⟩ := k.exists_loss D
  refine ⟨_, fun p => integral_nonneg_of_ae (n p), s, fun ℓ P Δ d => ?_⟩
  have j : Integrable (fun ω => δ ω.1 ω.2 / (c * (log ω.1 / ω.1))) (window D ℓ P) := integrable_window fun p => (i p).div_const (c * (log p / p))
  refine ⟨_, j, ?_, ae_window fun p m => ?_⟩
  · rw [integral_window j, Finset.sum_div]; gcongr with p
    have := log_prime_pos p; have := prime_pos p
    simp only [integral_div]; field_simp; rfl
  · filter_upwards [n p, l p] with v (n : 0 ≤ δ p v) l
    have a := mul_pos pos (weight_pos p); have b := a.trans_le (d p m.1)
    exact ((le_div_iff₀' b).2 (l _ b)).trans (div_le_div_of_nonneg_left n a (d p m.1))

theorem mean_window (pos : 0 < c) (ℓ P) {Δ : Nat.Primes → ℝ} (d : ∀ p : Nat.Primes, P ≤ log p → c * (log p / p) ≤ Δ p) :
    MeanLE (window D ℓ P) (H / c) fun ω => f ω.2 (Δ ω.1 * D.ord ω.1 ω.2) :=
  let ⟨_, _, s, h⟩ := cost_exists_meanLE_window (D := D) k pos; (h ℓ P Δ d).le (by grw [s])

theorem mean_thick (pos : 0 < h) (ξ ℓ P) : MeanLE (window D ℓ P) (H / (h * exp ξ * exp P)) fun ω => f ω.2 (D.thick h ξ ω) :=
  mean_window k (by positivity) ℓ P (Δ := fun p => h * log p * exp ξ) fun p l => by grw [mul_assoc, weight_le_log l, mul_right_comm]

theorem mean_remote (pos : 0 < h) (ξ ℓ) {ε} (e : 0 < ε) : ∀ᶠ P in atTop, MeanLE (window D ℓ P) ε fun ω => f ω.2 (D.thick h (ξ - P) ω) := by
  have c := mul_pos pos (exp_pos ξ)
  obtain ⟨u, n, s, k⟩ := cost_exists_meanLE_window (D := D) k c
  obtain ⟨S, v⟩ := (summable_of_sum_le n s).vanishing (Iic_mem_nhds (mul_pos e c))
  filter_upwards [Integers.eventually_primesIn S.eventually_cofinite_notMem ℓ] with P d
  refine (k ℓ P (fun p => h * log p * exp (ξ - P)) fun p l => ?_).le ((div_le_iff₀ c).2 (v _ (Finset.disjoint_left.2 d)))
  calc _ = h * (exp P * (log p / p)) * exp (ξ - P) := by rw [exp_sub]; field_simp
    _ ≤ _ := by grw [weight_le_log l]

end

theorem meas_eval [Locals L] {I : Type*} {a : PrimePlace L → ℝ} {R : ∀ ω : PrimePlace L, I → (Loc ω.2 (a ω)).Sub Unit}
    (h : ∀ i, Meas Prod.snd a (R · i)) (t : Term I) : Meas Prod.snd a fun ω => t.eval (R ω) := by
  induction t with
  | leaf i => exact h i
  | sup s t a b => exact Families.sup _ a b
  | inf s t a b => exact Families.inf _ a b

theorem integrable_rk [Locals L] {R : ∀ ω : PrimePlace L, (Loc ω.2 (D.thick h ξ ω)).Sub Unit} (m : Meas Prod.snd (D.thick h ξ) R) (p : 0 < h) :
    Integrable (fun ω => rk (R ω)) (window D ℓ P) := Meas.integrable_rk m measurable_snd (by fun_prop) (ae_lies.mono fun _ o => thick_pos o p _)

namespace Strips
variable {G : Type} [Group G] [Fintype G] (A : Strips D G)

omit [Fintype G] in
theorem measurableSet_F (U : Set G) : MeasurableSet (A.F ⁻¹' U) :=
  measurableSet_setOfPred.2 (A.marks.measurable (fun g _ => g ∈ U) fun _ => measurable_const)

theorem eventually_colour (p : 0 < ℓ) (g) : ∀ᶠ P in atTop, ℓ / Fintype.card G / 2 ≤ (window D ℓ P).real (A.F ⁻¹' {g}) := by
  have o := A.isOpenProfile A.t ℓ g zero_le_one
  obtain ⟨φ, k, m, -⟩ := o.exists_within (ε := ℓ / Fintype.card G / 2) (by positivity)
  rw [A.mass_eq _ _ _ p.le, one_mul, sub_half] at m
  filter_upwards [(A.C.equidistributed φ k.continuous k.isOpen.compact).eventually_const_le m, Integers.eventually_primesIn A.C.eventually_good ℓ] with P l good
  have i := (integrable_const (μ := window D ℓ P) (1 : ℝ)).indicator (A.measurableSet_F {g})
  rw [← integral_indicator_one (A.measurableSet_F _), integral_window (by exact i)]
  rw [tsum_eq_sum (s := primesIn ℓ P) fun q n => ?_] at l
  · refine l.trans (Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (.of_forall fun _ => k.isOpen.nonneg _)
      ((integrable_const 1).indicator (measurable_prodMk_left (A.measurableSet_F {g}))) ((A.col_frob (good q hq)).mono fun v e => ?_)) (weight_pos q).le)
    classical
    refine (k.le o _).trans ?_
    simp only [strip, constIndicatorProfile, indicator_apply]; split_ifs <;> simp_all
  · suffices ∀ v, φ (A.Z.real (-P) * A.C.frob (q, v)) = 0 by simp [this]
    refine fun v => le_antisymm ((k.le o _).trans (not_lt.1 fun m => n ?_)) (k.isOpen.nonneg _)
    replace m := mem_of_constIndicatorProfile_pos m
    simp [A.C.pos_frob] at m ⊢; constructor <;> linarith [m.1.1, m.1.2]

variable {A} {w : ℕ} {ω : PrimePlace L} {a d ξ' ℓ' h' : ℝ}

variable (A) in
structure Fine (ω : PrimePlace L) : Prop extends LiesOver D ω.1 ω.2 where
  crosses : A.Crosses ω

theorem ae_fine (g : p ∈ A.C.good) : ∀ᵐ v ∂placesOver D p, A.Fine (p, v) := by
  filter_upwards [ae_liesOver D p, A.crosses g] with v a b using ⟨a, b⟩

omit [Fintype G] in
theorem Fine.iterate [Locals L] (o : A.Fine ω) (f : Fits w ℓ h) (p : 0 < d) (l : 2 * d < h) (ξ g) (k : ℕ) :
    ReductionLE ω.2 (D.thick d (ξ - A.t) ω) (A.K w ξ ℓ h g) (A.K w (ξ + k * log ω.1) ℓ (h - 2 * d + 2 * (d / 2 ^ k)) (g * A.F ω ^ k)) := by
  have pos := thick_pos o.1 p (ξ - A.t)
  induction k with
  | zero => simp [o.regular.reductionLE_iff_redAt_le pos]
  | succ k ih =>
    have a : 0 < d / 2 ^ k := by positivity
    have b : d / 2 ^ k ≤ d := div_le_self p.le (one_le_pow₀ one_le_two)
    rw [pow_succ, pow_succ, ← div_div, ← mul_assoc]
    refine ih.trans ((o.crosses _ ⟨f.pos, f.le, by linarith, by linarith [f.thin]⟩ (by linarith) a (by linarith) (by push_cast; linarith)
      (by push_cast; linarith)).mono ?_) pos
    have := o.pos; have := log_prime_pos ω.1
    unfold PrimeDivisors.thick
    rw [add_sub_right_comm, exp_add, exp_nat_mul, exp_log (prime_pos _)]; field_simp; gcongr; exact_mod_cast ω.1.2.two_le

end Strips
end GaussianFoundations.Motives.Marks
