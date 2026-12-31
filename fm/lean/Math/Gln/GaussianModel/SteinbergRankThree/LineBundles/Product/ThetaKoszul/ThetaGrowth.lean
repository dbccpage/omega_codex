import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.ThetaKoszul.GaussianProducts
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.ThetaKoszul.OpenLattices
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.ThetaKoszul.Characters

namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Filter MeasureTheory Torus
open scoped NNReal

theorem exists_dvd_near {e : ℕ} (p : 0 < e) (x : ℝ) : ∃ t : ℤ, (e : ℤ) ∣ t ∧ |t + x| ≤ e := by
  have p : (0 : ℝ) < e := mod_cast p
  refine ⟨-(⌊x / e⌋ * e), by simp, abs_le.2 ?_⟩
  push_cast; constructor <;> linarith [Int.sub_floor_div_mul_nonneg x p, Int.sub_floor_div_mul_lt x p]

variable [Datum] {a b : Cl} {s t : ℝ} {f : Clˣ → Cl} {d : ℕ}

def LogLe (a : Cl) (t : ℝ) : Prop := ‖a‖₊ ≤ (ℓ : ℝ≥0) ^ t

namespace LogLe

theorem mono (h : LogLe a s) (l : s ≤ t) : LogLe a t := le_trans h (rpow_le_iff.2 l)
theorem mul (h : LogLe a s) (k : LogLe b t) : LogLe (a * b) (s + t) := by rw [LogLe, nnnorm_mul, NNReal.rpow_add ell_ne]; exact mul_le_mul' h k
theorem unit (w : Clˣ) : LogLe w (-val w) := (nnnorm_eq w).le
theorem logLe_iff_lg_le (h : a ≠ 0) : LogLe a t ↔ lg a ≤ t := by rw [LogLe, ← rpow_logNorm h, rpow_le_iff]
theorem natCast {n : ℕ} : LogLe a n ↔ ‖a‖₊ ≤ ℓ ^ n := by simp [LogLe]

theorem on_region {C R : ℕ} {w : Clˣ} (h : LogLe a (C * (1 + val w ^ 2))) (m : w ∈ region Clˣ R) : ‖a‖₊ ≤ ℓ ^ (C * (R + 1) ^ 2) := by
  rw [Torus.mem_region, abs_le] at m
  refine natCast.1 (h.mono ?_)
  push_cast; gcongr; nlinarith

end LogLe

theorem IsGaussian.logLe (h : IsGaussian f) : ∀ᶠ D : ℕ in atTop, ∀ w, LogLe (f w) (D * (1 + val w ^ 2)) := by
  obtain ⟨C, l⟩ := h.le
  filter_upwards [eventually_ge_atTop (C * 8)] with D k w
  refine (LogLe.natCast.2 (l _ w (Torus.mem_region.2 (Nat.le_ceil _)))).mono ?_
  grw [← k]; push_cast
  grw [mul_assoc, (Nat.ceil_lt_add_one (abs_nonneg (val w))).le]
  gcongr; nlinarith [sq_abs (val w), sq_nonneg (|val w| - 1)]

variable [TatePeriod]

namespace IsTheta

theorem shift (h : IsTheta d f) : ∃ e : ℕ, 0 < e ∧ ∀ t : ℤ, (e : ℤ) ∣ t → ∀ w, ((tatePeriodUnit ^ t ^ 2 * w ^ (2 * t)) ^ d).1 * f (tatePeriodUnit ^ t * w) = f w := by
  refine h.period.imp fun e h => ⟨h.1, fun t m => ?_⟩
  let G : AddSubgroup ℤ := .ofSub {t | ∀ w, ((tatePeriodUnit ^ t ^ 2 * w ^ (2 * t)) ^ d).1 * f (tatePeriodUnit ^ t * w) = f w} ⟨0, by simp⟩ fun s a t b w => by
    rw [← a w, ← b (tatePeriodUnit ^ (s + -t) * w), ← mul_assoc, ← Units.val_mul]
    refine congrArg₂ (fun a b : Clˣ => a * f b) ?_ ?_ <;> apply Additive.ofMul.injective <;> simp only [ofMul_mul, ofMul_zpow, ofMul_pow] <;> module
  refine AddSubgroup.zmultiples_le_of_mem (H := G) (g := (e : ℤ)) (fun w => Eq.trans ?_ (h.2 w)) (Int.mem_zmultiples_iff.2 m)
  norm_cast

theorem logLe (h : IsTheta d f) : ∃ D : ℕ, ∀ w, LogLe (f w) (D + d * val w ^ 2) := by
  obtain ⟨e, p, s⟩ := h.shift
  refine (h.entire.choose_spec.exists_le e).imp fun D l w => ?_
  obtain ⟨t, m, n⟩ := exists_dvd_near p (val w)
  rw [← s t m w]
  refine ((LogLe.unit _).mul (LogLe.natCast.2 (l _ (Torus.mem_region.2 (by simpa))))).mono ?_
  simp only [val_pow, val_mul, val_zpow, val_nome_eq_one]; push_cast
  linarith [mul_nonneg d.cast_nonneg (sq_nonneg (t + val w))]

theorem isGaussian (h : IsTheta d f) : IsGaussian f := ⟨h.entire, h.logLe.elim fun D l => ⟨D + d, fun _ w => ((l w).mono (by
  push_cast; linarith [mul_nonneg D.cast_nonneg (sq_nonneg (val w)), d.cast_nonneg (α := ℝ)])).on_region⟩⟩

end IsTheta

variable {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsFoliation P Γ H] {k : Cocycle σ P Γ} {τ : σ → H → P → ℝ≥0} {L : Label K P Γ H}

omit [TatePeriod] in
theorem _root_.SteinbergRankThree.Lam.IsNull.orbit [LeafAction P Γ] {f : σ → P → Cl} (h : IsNull f) (k : Cocycle σ P Γ) (γ) : IsNull (k.orbit f γ) :=
  (h.comp (LeafAction.isFn γ⁻¹)).mul_left (k.isMult γ)

omit [TatePeriod] in
theorem _root_.SteinbergRankThree.Lam.Label.raises_times {f : σ → P → Cl} (h : IsNearMult f) (w : IsMetric τ) (e : ∀ γ : Γ, ∀ᶠ i in σ.𝒰, k.orbit f γ i = f i)
    (l : ∀ R, ∀ ε > 0, ∀ᶠ i in σ.𝒰, ∀ g, ∀ z ∈ region P R, ‖f i z‖₊ ≤ size ε i * τ i g z) : L.Raises (L.times f) k τ := by
  lamination_instances P Γ H
  obtain ⟨θ, h, n⟩ := h
  rw [Jets.times_eq h n]
  refine L.raises_mul_of_null h w.1.near (fun γ => (n.sub (n.orbit k γ)).congr ((e γ).mono fun i e => funext fun z => ?_)) fun R ε p => ?_
  · have := congrFun e z
    simp only [Cocycle.orbit] at this ⊢; linear_combination -this
  obtain ⟨t, b⟩ := (w.eventually_ge R L.bounded).exists
  filter_upwards [l R ε p, b, n R t] with i l b n g m z r
  exact (nnnorm_le_of_near ((n z r).trans (le_mul_of_one_le_of_le (one_le_size.2 p.le) (b g (subset_closure m) z r)))).1 (l g z r)

variable (L) in
theorem IsTheta.raises (h : IsTheta d f) (u : Character P Γ) : L.Raises (L.fineMul u f) (u.cocycle d) (u.weight d) := by
  have E : ∀ᶠ i : σ in σ.𝒰, expo d i = d * sqrtN i ^ 2 := by
    filter_upwards [eventually_sqrtN_sq, eventually_exponent_nat_mul d 1] with i a b; simpa [a] using b
  refine L.raises_times (h.isGaussian.near u.isFn) (u.isMetric d) (fun γ => ?_) fun _ ε p => ?_
  · obtain ⟨e, p, s⟩ := h.shift
    filter_upwards [E, eventually_dvd_sqrtN p.ne'] with i E m
    refine funext fun z => Eq.trans ?_ (s (-(u.hom γ).int * sqrtN i) (.mul_left (mod_cast m) _) _)
    simp only [Cocycle.orbit, u.cocycle_apply, E, u.smul, smul_def, map_inv, Period.int_inv]
    refine congrArg₂ (fun a b : Clˣ => a * f b) ?_ ?_ <;> apply Additive.ofMul.injective <;> simp only [ofMul_mul, ofMul_zpow, ofMul_pow] <;> module
  · obtain ⟨D, l⟩ := h.logLe
    filter_upwards [E, const_le_size (ℓ ^ (D : ℝ)) p] with i E c _ z _
    grw [← c, Character.weight, ← NNReal.rpow_add ell_ne]
    exact (l _).mono (le_of_eq (by rw [E, val_pow]; push_cast; ring))

end SteinbergRankThree.Bundles
