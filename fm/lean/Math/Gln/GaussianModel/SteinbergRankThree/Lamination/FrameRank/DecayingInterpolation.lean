import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.BoxInterpolation
import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.FundamentalDomain

noncomputable section

namespace SteinbergRankThree.Lam.Lists

open Half Function Filter Topology Finset Maass
open scoped NNReal

variable [Datum] {σ : Scale} {I : Type} [Fintype I]

variable (σ) in
def Interpolates (Z : Finset Hs) (w a : I → ℝ) : Prop := (∀ p ∈ Z, p ∈ region Hs 0) ∧
  ∃ c > 0, ∀ᶠ 𝕜 in atTop, ∀ᶠ i : σ in σ.𝒰, ∀ h : Hs → Integral 𝕜 (region (I → Hs) 0),
    ∃ f ∈ Sec 𝕜 .univ fun z : I → Hs => (∏ b, canon (z b) ^ expo (w b) i) * ∏ b, (height (z b))⁻¹ ^ expo c i,
      ∀ p ∈ Z, Flat 𝕜 (fun b => expo (a b) i) (fun _ => p) (f - h p)

theorem exists_spike : ∃ M : ℕ, ∀ z, ‖decayingWeightFunction z‖₊ ^ M * height z ≤ canon z ^ (2 * M) := by
  obtain ⟨c, p, h⟩ := spike_decay
  refine ⟨⌈c⁻¹⌉₊, fun z => ?_⟩
  grw [h, mul_pow, ← pow_mul, ← NNReal.rpow_mul_natCast, NNReal.rpow_le_self_of_le_one (inv_le_one_of_one_le₀ (by simp))
    ((inv_le_iff_one_le_mul₀' p).1 (Nat.le_ceil _)), inv_mul_cancel_right₀ (height_pos z).ne']

theorem prod_offset_le [DecidableEq I] {o : I} {n k : I → ℕ} (a : ∀ b ≠ o, n b ≤ k b) (s : ∑ b ∈ {o}ᶜ, k b ≤ k o) (z : I → Hs) :
    ∏ b, (1 ⊔ ‖coord (z b) - coord (z o)‖₊) ^ n b ≤ ∏ b, height (z b) ^ k b := by
  rw [Fintype.prod_eq_mul_prod_compl o, Fintype.prod_eq_mul_prod_compl o, sub_self, nnnorm_zero, max_eq_left zero_le_one, one_pow, one_mul]
  grw [← pow_le_pow_right₀ (one_le_height (z o)) s, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_le_prod fun b m => (pow_le_pow_right₀ le_sup_left (a b (by simpa using m))).trans ?_
  rw [← mul_pow]
  refine pow_le_pow_left' (sup_le (one_le_mul (by simp) (by simp)) (pi_nnnorm_le_iff.2 fun j => ?_)) _
  rw [Pi.sub_apply, sub_eq_add_neg]
  exact (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le (le_mul_of_one_le_of_le (by simp) (coord_le_height ..))
    (le_mul_of_le_of_one_le (by simpa using coord_le_height ..) (by simp)))

variable (σ) in
theorem exists_interpolates : ∃ M > (0 : ℝ), ∀ χ ∈ Set.Ioo 0 chi, ∀ ε > 0, ∃ η ∈ Set.Ioo 0 ε, ∃ Z : Finset Hs, #Z * η ^ 2 = 2 * χ ∧
    ∀ {I : Type} [Fintype I] [DecidableEq I] (o : I) {w a k : I → ℝ}, (∀ b, 0 ≤ a b) → (∀ b ≠ o, a b + a o ≤ k b) → ∑ b ∈ {o}ᶜ, k b ≤ k o →
      (∀ b, M * k b < w b) → a o ≤ η * ∑ b, (w b - M * k b) → Interpolates σ Z w a := by
  obtain ⟨M, sp⟩ := exists_spike
  refine ⟨2 * M + 1, by positivity, fun χ ⟨p, l⟩ ε e => ?_⟩
  obtain ⟨c, pc, h⟩ := packs_chi ((chi - χ) / 2) (by linarith)
  obtain ⟨η, ⟨𝕜₀, Z, u, r, -, n₀, h⟩, q, q'⟩ := (h.and (Ioo_mem_nhdsGT e)).exists
  have z : (0 : ℝ) < #Z := (Nat.cast_nonneg _).lt_of_ne' fun e => by rw [e] at u; linarith
  have lt : √(2 * χ / #Z) < η := by rw [Real.sqrt_lt' q, div_lt_iff₀ z]; linarith
  refine ⟨_, ⟨by positivity, lt.trans q'⟩, Z, by rw [Real.sq_sqrt (by positivity)]; field_simp, fun {I} _ _ o w a k pa ak ko kw ao => ⟨(r · · |>.1), ?_⟩⟩
  have pk (b) : 0 ≤ k b := by
    have (b) (n : b ≠ o) := (add_nonneg (pa b) (pa o)).trans (ak b n)
    exact (eq_or_ne b o).elim (· ▸ (sum_nonneg fun b m => this b (by simpa using m)).trans ko) (this b)
  let v (b) := w b - (2 * M : ℕ) * k b
  have vw (b) : w b - (2 * M + 1) * k b ≤ v b := by simp only [v]; push_cast; linarith [pk b]
  have pv (b) : 0 < v b := (sub_pos.2 (kw b)).trans_le (vw b)
  replace ao : a o < η * ∑ b, v b := ao.trans_lt <| (mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => vw b) (by positivity)).trans_lt <|
    mul_lt_mul_of_pos_right lt (sum_pos (fun b _ => pv b) ⟨o, mem_univ o⟩)
  obtain ⟨d, dv, pd⟩ := ((eventually_all.2 fun b => eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (mul_pos pc (pv b)))).and
    (eventually_mem_nhdsWithin (s := .Ioi 0))).exists
  have T (b) := tendsto_exponent_div (σ := σ) (pv b).le
  refine ⟨d, pd, (eventually_ge_atTop 𝕜₀).mono fun 𝕜 g => ?_⟩
  filter_upwards [eventually_all.2 fun b => (tendsto_exponent_atTop (σ := σ) (pv b)).eventually_ge_atTop n₀,
    eventually_all.2 fun b => (tendsto_exponent_div pd.le).eventually_lt ((T b).const_mul c) (dv b),
    (tendsto_exponent_div (pa o)).eventually_lt ((tendsto_finsetSum _ fun b _ => T b).const_mul η) ao,
    eventually_all.2 fun b => scaledExponent_add (σ := σ) (pv b).le (mul_nonneg (2 * M).cast_nonneg (pk b)),
    eventually_all.2 fun b => eventually_exponent_nat_mul (σ := σ) (2 * M) (k b), eventually_all.2 fun b => scaledExponent_add (σ := σ) (pa b) (pa o),
    eventually_all.2 fun b => eventually_imp_distrib_left.2 fun n => scaledExponent_mono (σ := σ) (ak b n), scaledExponent_mono ko,
    scaledExponent_sum (S := {o}ᶜ) fun b _ => pk b] with i i₁ i₂ i₃ i₄ i₅ i₆ i₇ i₈ i₉ H
  have N : (0 : ℝ) < σ.N i := by exact Nat.cast_pos.2 ((σ.base_pos i).trans_le (σ.base_le i))
  simp only [← sum_div, ← mul_div_assoc, div_lt_div_iff_of_pos_right N] at i₂ i₃
  let Θ (z : I → Hs) := ∏ b, (decayingWeightFunction (z b) ^ M) ^ expo (k b) i
  have m : Θ⁻¹ ∈ Integral 𝕜 (region _ 0) := ⟨by simp only [Θ, Pi.inv_def, ← prod_inv_distrib, ← inv_pow, decayingWeightFunction, inv_inv]; is_fn,
    fun z m => by simp [Θ, nnnorm_spike (mem_region_pi.1 m _)]⟩
  obtain ⟨f, A, B⟩ := exists_flat (a := fun b => expo (a b) i) o (Z := Z) (fun p m => ⟨(r p m).1, fun j => g ((r p m).2 j)⟩)
    (τ := fun b z => (canon z * (height z)⁻¹ ^ c) ^ expo (v b) i)
    (fun b z m => by simp [canon_of_mem_region m, le_antisymm (mem_region_iff_height.1 m) (by simp)])
    (fun A => (h 𝕜 g I _ i₁ A).imp fun f x => ⟨x.1, fun p m d l => x.2 p m d (by push_cast; exact (Nat.cast_lt.2 l).trans i₃)⟩) (H · * ⟨_, m⟩)
  have θ : IsFn 𝕜 Θ := by is_fn
  refine ⟨f * Θ, ⟨A.1.mul θ, fun z _ => ?_⟩, fun p m => ?_⟩
  · grw [Pi.mul_apply, nnnorm_mul, A.2 z trivial]; dsimp only
    grw [prod_offset_le (k := fun b => expo (k b) i) (fun b n => i₆ b ▸ i₇ b n) (i₉ ▸ i₈)]
    simp only [Θ, nnnorm_prod, nnnorm_pow, ← prod_mul_distrib]
    refine prod_le_prod fun b _ => ?_
    grw [mul_assoc, ← mul_pow, mul_comm (height _), sp, mul_pow, ← pow_mul, mul_right_comm, ← pow_add, ← i₅, ← i₄, ← NNReal.rpow_mul_natCast,
      NNReal.rpow_le_rpow_of_exponent_ge (by simp) (inv_le_one_of_one_le₀ (by simp)) (i₂ b).le]
    simp [v]
  · convert (B p m).mul θ using 1; ext z
    have : Θ z ≠ 0 := prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (pow_ne_zero _ (spike_ne_zero _))
    simp [sub_mul, this]

end SteinbergRankThree.Lam.Lists
