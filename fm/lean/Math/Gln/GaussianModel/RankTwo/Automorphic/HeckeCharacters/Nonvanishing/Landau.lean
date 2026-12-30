import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Moments
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.DegreeOnePrimes
import Gln.GaussianModel.Foundations.Hecke.Landau
import Gln.GaussianModel.Foundations.Hecke.LFunctions.PrimePowers

noncomputable section
namespace Automorphic.Opposite
open Filter Topology MeasureTheory ComplexConjugate
open GaussianFoundations.HeckeCharacters₂ (laplace Converges isOpen_re)
open Complex (exp)

theorem converges_of_exp {Ω : Type} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {μ : Measure Ω} {X R : Ω → ℝ} {A : ℂ → ℂ}
    (x : ∀ i, 1 / 2 ≤ X i) (p : ∀ i, 0 ≤ R i) (d : DifferentiableOn ℂ A {s | 0 < s.re}) (c : Converges μ X (R ·) 1)
    (e : ∀ s, 1 < s.re → A s = exp (laplace μ X (R ·) s)) : Converges μ X (R ·) 0 := fun s l => by
  by_contra n
  have z i : 0 ≤ X i := one_half_pos.le.trans (x i)
  obtain ⟨β, b⟩ := Real.exists_isGLB (s := {γ | Converges μ X (R ·) γ}) ⟨1, c⟩ ⟨s.re, fun γ k => not_lt.1 fun l => n (k s l)⟩
  replace l := l.trans_le (b.2 fun γ k => not_lt.1 fun l => n (k s l))
  have C : Converges μ X (R ·) β := fun s l => have ⟨_, k, _, l⟩ := b.exists_between l; k s l
  have a := d.analyticOnNhd (isOpen_re 0)
  have E : Set.EqOn A (fun s => exp (laplace μ X (R ·) s)) {s | β < s.re} :=
    (a.mono fun _ => l.trans).eqOn_of_preconnected_of_eventuallyEq (fun s l => (C.analyticAt .of_discrete s l).cexp)
      (convex_halfSpace_re_gt β).isPreconnected (z₀ := 2) ((b.1 c).trans_lt (by simp)) (eventually_of_mem ((isOpen_re 1).mem_nhds (by simp)) e)
  have o : 1 ≤ (A β).re := ge_of_tendsto (x := 𝓝[>] β) (f := fun y : ℝ => (A y).re)
    (ContinuousAt.continuousWithinAt (by have := (a β l).continuousAt; fun_prop)) (eventually_nhdsWithin_of_forall fun y l => by
      simp only [E (x := y) l, GaussianFoundations.HeckeCharacters₂.laplace_ofReal, Complex.exp_ofReal_re]
      exact Real.one_le_exp (integral_nonneg fun i => mul_nonneg (Real.exp_nonneg _) (p i)))
  obtain ⟨γ, u, k⟩ := GaussianFoundations.HeckeCharacters₂.landau (μ := μ) (X := X) (β := β) (R := fun i => X i * R i) .of_discrete (.of_forall z) (fun i => mul_nonneg (z i) (p i))
    (fun s l => by simpa using C.deriv .of_discrete s l) ((a β l).deriv.div (a β l) (Complex.ne_zero_of_re_pos (one_pos.trans_le o))).neg
    (.of_forall fun s l => by
      rw [Pi.neg_apply, Pi.div_apply, E.deriv (isOpen_re β) l, (C.hasDerivAt .of_discrete l).cexp.deriv, E l]
      simp [laplace, integral_neg, neg_div])
  refine u.not_ge (b.1 fun s l => ((k s l).bdd_mul (c := 2) (f := fun i => (X i : ℂ)⁻¹) Measurable.of_discrete.aestronglyMeasurable
    (.of_forall fun i => ?_)).congr (.of_forall fun i => ?_))
  · grw [norm_inv, Complex.norm_of_nonneg (z i), ← x]; simp
  have : (X i : ℂ) ≠ 0 := mod_cast (one_half_pos.trans_le (x i)).ne'
  push_cast; field_simp

theorem hasSum_log {ι : Type} {u : ι → ℂ} (l : ∀ i, ‖u i‖ < 1) (s : Summable (‖u ·‖)) :
    ∃ z, HasSum (fun x : ι × ℕ+ => u x.1 ^ (x.2 : ℕ) / (x.2 : ℕ)) z ∧ HasProd (fun i => (1 - u i)⁻¹) (exp z) := by
  obtain ⟨z, h⟩ : Summable fun x : ι × ℕ => u x.1 ^ (x.2 + 1) / (x.2 + 1 : ℕ) :=
    (summable_prod_geometric (fun _ => norm_nonneg _) l s 0).of_norm_bounded fun x => by
      rw [norm_div, Complex.norm_natCast, norm_pow, pow_zero, one_mul]; exact div_le_self (by positivity) (by simp)
  refine ⟨z, ((Equiv.refl ι).prodCongr Equiv.pnatEquivNat.symm).hasSum_iff.1 h, (h.prod_fiberwise (g := fun i => -Complex.log (1 - u i)) fun i => ?_).cexp.congr_fun fun i => ?_⟩
  · simpa using (hasSum_nat_add_iff' 1).2 (Complex.hasSum_taylorSeries_neg_log (l i))
  rw [Function.comp, Complex.exp_neg, Complex.exp_log (isUnit_one_sub_of_norm_lt_one (l i)).ne_zero]

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} {c d : Place F → ℕ → ℂ} {s a b : ℂ}

def logSeries (S : Finset (Place F)) (c : Place F → ℕ → ℂ) (s : ℂ) (x : {v // v ∉ S} × ℕ+) : ℂ :=
  c x.1 x.2 * ((pnorm x.1.1 : ℂ) ^ (-s)) ^ (x.2 : ℕ) / (x.2 : ℕ)

def HasValue (S : Finset (Place F)) (c : Place F → ℕ → ℂ) (s a : ℂ) : Prop := ∃ z, HasSum (logSeries S c s) z ∧ exp z = a

theorem HasValue.add : HasValue S c s a → HasValue S d s b → HasValue S (fun v k => c v k + d v k) s (a * b)
  | ⟨_, p, q⟩, ⟨_, r, t⟩ => ⟨_, (p.add r).congr_fun fun _ => by simp only [logSeries]; ring, by rw [Complex.exp_add, q, t]⟩

theorem HasValue.star : HasValue S c (conj s) a → HasValue S (fun v k => conj (c v k)) s (conj a)
  | ⟨_, p, q⟩ => ⟨_, p.star.congr_fun fun x => by
    simp [logSeries, Complex.cpow_neg, Complex.cpow_conj _ s (show (pnorm x.1.1 : ℂ).arg ≠ _ by simp [Real.pi_ne_zero.symm])], q ▸ Complex.exp_conj _⟩

theorem hasValue_pow {α : Place F → ℂ} (l : 1 < s.re) (le : ∀ v ∉ S, ‖α v‖ ≤ pnorm v) (h : Summable fun v => ‖α v‖ / (pnorm v : ℝ) ^ s.re) :
    ∃ a, HasValue S (α · ^ ·) s a ∧ HasProd (fun v : {v // v ∉ S} => (1 - α v * (pnorm v.1 : ℂ) ^ (-s))⁻¹) a := by
  have e v : ‖α v * (pnorm v : ℂ) ^ (-s)‖ = ‖α v‖ / (pnorm v : ℝ) ^ s.re := by
    rw [Complex.cpow_neg, norm_mul, norm_inv, Complex.norm_natCast_cpow_of_pos (one_lt_pnorm v).pos]; rfl
  obtain ⟨z, p, q⟩ := hasSum_log (u := fun v : {v // v ∉ S} => α v * (pnorm v.1 : ℂ) ^ (-s))
    (fun v => by rw [e, div_lt_one (Real.rpow_pos_of_pos (pnorm_pos _) _)]; exact (le v v.2).trans_lt (Real.self_lt_rpow_of_one_lt (mod_cast one_lt_pnorm _) l))
    (by simp only [e]; exact h.subtype _)
  exact ⟨_, ⟨z, p.congr_fun fun _ => by rw [mul_pow]; rfl, rfl⟩, q⟩

theorem summable_logSeries {R : Place F → ℕ → ℝ} {A : ℂ → ℂ} (p : ∀ v k, 0 ≤ R v k) (d : DifferentiableOn ℂ A {s | 0 < s.re})
    (h : ∀ s, 1 < s.re → HasValue S (R · ·) s (A s)) (l : 0 < s.re) : Summable (‖logSeries S (R · ·) s ·‖) := by
  let : MeasurableSpace ({v // v ∉ S} × ℕ+) := ⊤
  have e s : logSeries S (R · ·) s = fun x => exp (-s * ((x.2 : ℕ) * Real.log (pnorm x.1.1) : ℝ)) * (R x.1 x.2 / (x.2 : ℕ) : ℝ) := funext fun x => by
    rw [logSeries, Complex.cpow_def_of_ne_zero (mod_cast (one_lt_pnorm _).ne_bot), ← Complex.exp_nat_mul]; push_cast; ring_nf
  simp only [HasValue, e] at h ⊢
  choose z k t using h
  refine integrable_count_iff.1 (converges_of_exp (fun x => ?_) (fun x => div_nonneg (p ..) (Nat.cast_nonneg _)) d
    (fun s l => integrable_count_iff.2 (k s l).summable.norm) (fun s l => ?_) s l)
  · grw [← two_le_pnorm, ← show (1 : ℝ) ≤ (x.2 : ℕ) from mod_cast x.2.pos]; linarith [Real.log_two_gt_d9]
  rw [← t s l, ← (k s l).tsum_eq, laplace, integral_countable (integrable_count_iff.2 (k s l).summable.norm)]; simp

theorem exists_power {α β : ℂ} (h : ‖α * β‖ = 1) : ∃ k : ℕ+, (k : ℕ) ≤ 3 ∧ 1 ≤ ‖α ^ (k : ℕ) + β ^ (k : ℕ) + 1‖ := by
  by_contra! n
  let p (k : ℕ) := α ^ k + β ^ k + 1
  have ⟨a, b, c⟩ : ‖p 1‖ < 1 ∧ ‖p 2‖ < 1 ∧ ‖p 3‖ < 1 := ⟨n 1 (by simp), n 2 (by simp), n 3 le_rfl⟩
  have : ‖6 * (α * β)‖ ≤ ‖p 1 ^ 3 - 3 * (p 1 * p 2) + 2 * p 3‖ := (congrArg _ (by ring)).le
  grw [norm_mul, h, norm_add_le, norm_sub_le, norm_pow, norm_mul, norm_mul, norm_mul, a.le, b.le] at this
  norm_num at this; linarith

theorem not_summable_weight : ¬Summable fun v : Place F => Real.log (pnorm v) / pnorm v := fun h => by
  obtain ⟨S, k⟩ := h.vanishing (Iio_mem_nhds one_half_pos)
  obtain ⟨P, a, b⟩ := (((tendsto_primeSum_one F zero_le_one).eventually_const_lt one_half_lt_one).and
    (eventually_primeWindow (degOne_le S.eventually_cofinite_notMem))).exists
  exact a.not_gt (by simpa [primeSum_eq] using k _ (Finset.disjoint_left.2 (b 1)))

theorem singular {α β : Place F → ℂ} {A : ℂ → ℂ} (u : ∀ v ∉ S, ‖α v * β v‖ = 1) (d : DifferentiableOn ℂ A {s | 0 < s.re}) :
    ¬∀ s, 1 < s.re → HasValue S (fun v k => (‖α v ^ k + β v ^ k + 1‖ ^ 2 : ℝ)) s (A s) := fun h => by
  choose k l o using fun v : {v // v ∉ S} => exists_power (u v v.2)
  have := (summable_logSeries (s := (1 / 6 : ℝ)) (fun _ _ => sq_nonneg _) d h (by simp)).comp_injective (i := fun v => (v, k v)) fun _ _ => congrArg Prod.fst
  refine not_summable_weight (S.summable_compl_iff.1 ((this.mul_left 6).of_nonneg_of_le (fun _ => (weight_pos _).le) fun v => ?_))
  have p := pnorm_pos v.1
  simp only [Function.comp, logSeries, norm_div, norm_mul, norm_pow, Complex.norm_real, norm_norm, Complex.norm_natCast,
    Complex.norm_natCast_cpow_of_pos (one_lt_pnorm _).pos, Complex.neg_re, Complex.ofReal_re]
  grw [← o, ← pow_le_pow_of_le_one (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos (x := pnorm v.1) (z := -(1 / 6)) (mod_cast (one_lt_pnorm _).le) (by simp)) (l v),
    l v, Real.log_le_rpow_div p.le one_half_pos, div_right_comm, ← Real.rpow_sub_one p.ne', ← Real.rpow_mul_natCast p.le]
  norm_num; linarith

end Automorphic.Opposite
