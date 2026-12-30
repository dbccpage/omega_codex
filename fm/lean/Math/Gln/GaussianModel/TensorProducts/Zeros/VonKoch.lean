import Gln.GaussianModel.TensorProducts.Zeros.Defs
import Gln.GaussianModel.TensorProducts.Zeros.Recurrences
import Gln.GaussianModel.Foundations.RiemannHypothesisAndCodes
import Gln.GaussianModel.Foundations.Theta.Rational

noncomputable section
namespace GaussianTensorProducts
open Filter Topology Asymptotics Real Finset NumberField
open Statement (Primes)

theorem val_eq (v : Primes) : v.val = Rat.HeightOneSpectrum.primesEquiv v := GaussianFoundations.Theta.pnorm_rat v
theorem prime_val (v : Primes) : v.val.Prime := val_eq v ▸ Subtype.prop _
@[simp] theorem place_val (v : Primes) : place v.val = v := (Equiv.symm_apply_eq _).2 ((dite_eq_left (prime_val v)).trans (Subtype.ext (val_eq v)))
theorem val_place {p : ℕ} (h : p.Prime) : (place p).val = p := by rw [val_eq, place, Equiv.apply_symm_apply]; exact congrArg Subtype.val (dite_eq_left h)
theorem val_injective : Function.Injective Primes.val := Function.LeftInverse.injective place_val

namespace Zeros
open GaussianFoundations.HeckeCharacters₂ (primed)
open GaussianFoundations.Statement (Hecke)

variable {a b : ℕ → ℂ} {g g' : ℝ → ℂ} {A B α β t : ℝ}

def smoothed (a : ℕ → ℂ) (g : ℝ → ℂ) (t : ℝ) : ℂ := exp (-t) * ∑' m, primed a m * g (t - log m)

def step (α u : ℝ) : ℝ := if α ≤ u then 1 else 0

def sums : (ℕ → ℂ) →ₗ[ℂ] ℝ → ℂ where
  toFun a t := exp (-t) * ∑ p ∈ Nat.primesLE ⌊exp t⌋₊, log p * a p
  map_add' _ _ := by ext; simp [mul_add, sum_add_distrib]
  map_smul' c _ := by ext; simp [mul_sum, mul_left_comm c]

def cheb (t : ℝ) : ℝ := exp (-t) * Chebyshev.theta (exp t)

theorem le_floor_exp {m : ℕ} (h : m ≠ 0) : m ≤ ⌊exp t⌋₊ ↔ log m ≤ t := by rw [Nat.le_floor_iff' h, log_le_iff_le_exp (by positivity)]

theorem hasSum_cut (b : ℕ → ℂ) (h : ∀ u < α, g u = 0) (t) : HasSum (fun m => b m * g (t - log m)) (∑ m ∈ Iic ⌊exp (t - α)⌋₊, b m * g (t - log m)) :=
  hasSum_sum_of_ne_finset_zero fun m o => by
    rw [mem_Iic] at o
    rw [h _ (by linarith [not_le.1 ((le_floor_exp (by omega)).not.1 o)]), mul_zero]

theorem hasSum_step {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (c : ℕ → V) (α t) :
    HasSum (fun m : ℕ => step α (t - log m) • if m.Prime then c m else 0) (∑ p ∈ Nat.primesLE ⌊exp (t - α)⌋₊, c p) :=
  (hasSum_subtype_iff_indicator.1 (Finset.hasSum _ c)).congr_fun fun m => by
    by_cases p : m.Prime
    · simp [Set.indicator, step, p, Nat.mem_primesLE, le_floor_exp p.ne_zero, le_sub_comm]
    simp [p, Nat.mem_primesLE]

theorem smoothed_step (α t) : smoothed a (step α ·) t = exp (-α) * sums a (t - α) := by
  rw [smoothed, ((hasSum_step (fun p => log p * a p) α t).congr_fun fun m => by simp [primed, mul_comm]).tsum_eq]
  simp only [sums, LinearMap.coe_mk, AddHom.coe_mk, ← mul_assoc, ← Complex.ofReal_mul, ← exp_add]; ring_nf

theorem sums_eq : sums a = smoothed a (step 0 ·) := by ext; simp [smoothed_step]

theorem sums_one (t) : sums 1 t = cheb t := by simp [sums, cheb, Chebyshev.theta_eq_sum_primesLE]

theorem smoothed_sub (h : ∀ u < α, g u = 0) (k : ∀ u < β, g' u = 0) (t) : smoothed a (fun u => g u - g' u) t = smoothed a g t - smoothed a g' t := by
  simp only [smoothed, mul_sub, (hasSum_cut _ h t).summable.tsum_sub (hasSum_cut _ k t).summable]

theorem smoothed_shift (h t : ℝ) : smoothed a (fun u => g (u + h)) t = exp h * smoothed a g (t + h) := by
  simp only [smoothed, ← mul_assoc, ← Complex.ofReal_mul, ← exp_add, sub_add_eq_add_sub]; simp

theorem norm_smoothed_le (l : ∀ p, ‖a p‖ ≤ A) {B' : ℝ} (h : ∀ u, ‖g u‖ ≤ B * step α u - B' * step β u) (t) :
    ‖smoothed a g t‖ ≤ A * (B * (exp (-α) * cheb (t - α)) - B' * (exp (-β) * cheb (t - β))) := by
  have s (α) := hasSum_step (fun p : ℕ => log p) α t
  simp only [← Chebyshev.theta_eq_sum_primesLE] at s
  grw [smoothed, norm_mul, tsum_of_norm_bounded ((((s α).mul_left B).sub ((s β).mul_left B')).mul_left A) fun m => ?_]
  · rw [Complex.norm_real, norm_eq_abs, abs_exp]
    simp only [cheb, neg_sub, exp_sub _ t, exp_neg]; apply le_of_eq; field_simp
  by_cases p : m.Prime; swap; · simp [primed, p]
  have := (norm_nonneg _).trans (l 0)
  simp only [primed, p, ite_true, norm_mul, Complex.norm_real, norm_of_nonneg (log_natCast_nonneg m), smul_eq_mul]
  grw [l, h]; apply le_of_eq; ring

theorem cheb_le (t) : cheb t ≤ log 4 := by grw [cheb, Chebyshev.theta_le_log4_mul_x (exp_pos t).le, mul_left_comm, ← exp_add]; simp

theorem norm_smoothed_le_const (l : ∀ p, ‖a p‖ ≤ A) (b : ∀ u, ‖g u‖ ≤ B) (h : ∀ u < α, g u = 0) (t) : ‖smoothed a g t‖ ≤ A * B * exp (-α) * log 4 := by
  have := (norm_nonneg _).trans (l 0)
  have := (norm_nonneg _).trans (b 0)
  grw [norm_smoothed_le l (B := B) (α := α) (B' := 0) (β := 0) fun u => by obtain c | c := le_or_gt α u <;> simp [step, c, not_le.2, b, h], zero_mul, cheb_le]
  apply le_of_eq; ring

theorem coeff_eq (ψ : Hecke ℚ) {p : ℕ} (h : p.Prime) : ψ.coeff p = ψ.χ (place p).asIdeal :=
  sum_eq_single_of_mem _ (Hecke.mem_ofNorm.2 (val_place h)) fun I m ne => by
    rw [Hecke.mem_ofNorm] at m
    subst m
    exact (ne (congrArg (·.asIdeal) (place_val ⟨I, Ideal.isPrime_of_irreducible_absNorm h, mt Ideal.absNorm_eq_zero_iff.2 h.ne_zero⟩)).symm).elim

open Classical in
theorem small_hecke (ψ : Hecke ℚ) (h : ∀ s, ψ.IsPower s → s = 0) : sums (fun p => ψ.χ (place p).asIdeal) - (if ψ.IsPower 0 then 1 else 0 : ℂ) • exponentialCharacter₂ 0 ∈ small := by
  intro κ k
  obtain ⟨C, c⟩ := Hecke.norm_sum_primes_le_of_riemannHypothesis (1 / 2 - κ) (sub_pos.2 k.2)
  refine .of_bound (|C * ψ.logCond 0| + 1) ((eventually_ge_atTop 0).mono fun t pos => ?_)
  replace c := c (GaussianFoundations.Main.hecke ℚ ψ) h ⌊exp t⌋₊
  rw [sum_congr rfl fun p m => by rw [coeff_eq ψ (Nat.mem_primesLE.1 m).2]] at c
  have x : (⌊exp t⌋₊ : ℝ) ^ (1 / 2 + (1 / 2 - κ)) ≤ exp (t + -κ * t) :=
    (rpow_le_rpow (by simp) (Nat.floor_le (exp_pos t).le) (by linarith [k.2])).trans_eq (by rw [← exp_mul]; ring_nf)
  have y : ‖(if ψ.IsPower 0 then (⌊exp t⌋₊ : ℂ) else 0) - exp t * if ψ.IsPower 0 then 1 else 0‖ ≤ exp (t + -κ * t) := by
    refine le_trans ?_ (one_le_exp (by nlinarith [k.2]))
    split_ifs; swap; · simp
    rw [mul_one, ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real]; exact Nat.abs_floor_sub_le (exp_pos t).le
  have := (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add (c.trans (mul_le_mul (le_abs_self _) x (by positivity) (abs_nonneg _))) y)
  refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ (this.trans_eq (by rw [exp_add, norm_eq_abs, abs_exp]; ring))) (exp_pos t)
  rw [← abs_exp t, ← norm_eq_abs, ← Complex.norm_real, ← norm_mul]
  simp [sums, mul_sub, ← mul_assoc, ← Complex.exp_add, -ite_smul]

theorem small_cheb : (fun t => ((cheb t - 1 : ℝ) : ℂ)) ∈ small := by
  convert small_hecke 1 fun s h => h.unique Hecke.isPower_one using 1
  ext; simp [Hecke.isPower_one, Hecke.one_χ (place _).ne_bot, ← sums_one, Pi.one_def]

theorem tendsto_cheb : Tendsto cheb atTop (𝓝 1) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (by simpa only [Complex.norm_real, norm_zero] using (tendsto_of_small small_cheb).norm)

theorem sums_slow (l : ∀ p, ‖a p‖ ≤ A) : sums a ∈ slow := by
  have z (α) : ∀ u < α, (step α u : ℂ) = 0 := fun u h => by simp [step, h]
  have b (t) := sums_eq ▸ norm_smoothed_le_const l (B := 1) (fun u => by unfold step; split_ifs <;> simp) (z 0) t
  refine ⟨.of_bound _ (.of_forall fun t => by simpa using b t), ?_⟩
  have x {φ : ℝ → ℝ} (c : Continuous φ) (e : φ 0 = 0) : Tendsto (fun x : ℝ × ℝ => exp (-φ x.1) * cheb (x.2 - φ x.1)) (𝓝 0 ×ˢ atTop) (𝓝 1) := by
    have := ((c.tendsto' _ _ e).comp (tendsto_fst (g := (atTop : Filter ℝ)))).neg
    simpa [sub_eq_add_neg] using this.rexp.mul (tendsto_cheb.comp (tendsto_snd.atTop_add this))
  have u : Tendsto (fun x : ℝ × ℝ => smoothed a (fun u => step (-x.1) u - step 0 u) x.2) (𝓝 0 ×ˢ atTop) (𝓝 0) :=
    squeeze_zero_norm (fun x => norm_smoothed_le l (B := 1) (B' := 1) (α := -|x.1|) (β := |x.1|) (fun u => by
      rw [← Complex.ofReal_sub, Complex.norm_real, norm_eq_abs]; unfold step; grind) _)
      (by simpa using ((x (φ := (-|·|)) (by fun_prop) (by simp)).sub (x continuous_abs abs_zero)).const_mul A)
  have v : Tendsto (fun x : ℝ × ℝ => (1 - exp x.1 : ℂ) * sums a (x.2 + x.1)) (𝓝 0 ×ˢ atTop) (𝓝 0) :=
    ((Continuous.tendsto' (f := fun h => (1 - exp h : ℂ)) (by fun_prop) 0 0 (by simp)).comp tendsto_fst).zero_mul_isBoundedUnder_le
      (isBoundedUnder_of ⟨_, fun _ => b _⟩)
  exact (add_zero (0 : ℂ) ▸ u.add v).congr fun x => by simp [smoothed_sub (z _) (z _), smoothed_step]; ring

def regular : Submodule ℂ (ℕ → ℂ) := (trigonometricPolynomials₃ ⊔ small).comap sums

theorem regular_of_finite (h : ∀ᶠ p in atTop, p.Prime → a p = 0) : a ∈ regular := Submodule.mem_sup_right fun κ k => by
  obtain ⟨N, h⟩ := h.exists_forall_of_atTop
  refine .of_bound (∑ p ∈ range N, ‖log p * a p‖) ((eventually_ge_atTop 0).mono fun t pos => ?_)
  simp only [sums, LinearMap.coe_mk, AddHom.coe_mk]
  rw [norm_mul, mul_comm, Complex.norm_real, norm_eq_abs, norm_eq_abs, abs_exp, abs_exp]
  gcongr ?_ * exp ?_; swap; · nlinarith [k.2]
  grw [norm_sum_le, ← sum_filter_ne_zero]
  refine sum_le_sum_of_subset_of_nonneg (fun p m => ?_) fun _ _ _ => norm_nonneg _
  rw [mem_filter, Nat.mem_primesLE] at m
  exact mem_range.2 (not_le.1 fun l => m.2 (by simp [h p l m.1.2]))

theorem regular_sub {a b : Primes → ℂ} (e : a =ᶠ[cofinite] b) : a ∘ place - b ∘ place ∈ regular := regular_of_finite <|
  Nat.cofinite_eq_atTop ▸ ((eventually_cofinite.1 e).image Primes.val).eventually_cofinite_notMem.mono fun _ o p => sub_eq_zero.2 (by_contra fun n => o ⟨_, n, val_place p⟩)

end Zeros
end GaussianTensorProducts
