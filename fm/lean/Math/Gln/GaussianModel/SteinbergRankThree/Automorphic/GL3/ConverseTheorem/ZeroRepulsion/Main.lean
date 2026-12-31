import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ZeroDensity.Main

noncomputable section
namespace AutomorphicGLn.Converse
open AutomorphicGLn.Statement Filter Real ComplexConjugate Finset
open Complex (I)

variable {k : Type} [Field k] [NumberField k] {F : Forms k}

namespace Zeros
variable {P : F.ImaginaryQuadraticCuspFormHypotheses} {S : Set F.Form} {Y q μ B : ℝ} {σ τ₁ τ : F.Form} {ρ₁ : ℂ}

theorem isNeg_near (σ τ : F.Form) (q0 : 0 ≤ q) (μ0 : 0 ≤ μ) (B0 : 0 ≤ B) (a b : ℂ) (ha : 1 ≤ a.re) (e : b = a + (B * μ : ℝ)) :
    IsNeg q μ B (fun l => pole σ τ * (a⁻¹ ^ (l + 1) - b⁻¹ ^ (l + 1))) 0 := by
  have κ0 := mul_nonneg B0 μ0
  have hb : 1 ≤ b.re := by rw [e, Complex.add_re, Complex.ofReal_re]; linarith
  have one : ‖a⁻¹ - b⁻¹‖ ≤ B * μ := by
    rw [inv_sub_inv' (by rintro rfl; norm_num at ha) (by rintro rfl; norm_num at hb), norm_mul, norm_mul]
    grw [norm_inv_le_one ha, norm_inv_le_one hb]
    rw [e, add_sub_cancel_left, Complex.norm_of_nonneg κ0]; simp
  have all (l : ℕ) : ‖a⁻¹ ^ l - b⁻¹ ^ l‖ ≤ B * μ * l := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [show a⁻¹ ^ (l + 1) - b⁻¹ ^ (l + 1) = (a⁻¹ ^ l - b⁻¹ ^ l) * a⁻¹ + b⁻¹ ^ l * (a⁻¹ - b⁻¹) by ring]
      grw [norm_add_le, norm_mul, norm_mul, norm_pow, norm_inv_le_one ha, norm_inv_le_one hb, ih, one]
      simp [mul_add]
  refine ⟨by simpa, by simp, fun l => ?_⟩
  grw [Multiset.map_zero, Multiset.sum_zero, add_zero, norm_mul, show ‖(pole σ τ : ℂ)‖ ≤ 1 by unfold pole; split_ifs <;> simp, all]
  push_cast; linarith [show 0 ≤ B * q ^ (l + 1) by positivity]

theorem HasPairs.cancel (H : HasPairs P S Y q μ B) (q0 : 0 ≤ q) (μ0 : 0 ≤ μ) (B0 : 0 ≤ B) (hσ : σ ∈ S) (h₁ : τ₁ ∈ S) (hτ : τ ∈ S)
    (z₁ : AreZeros P σ τ₁ {ρ₁}) (γ₁ : |ρ₁.im| ≤ Y) (e : B * μ = 1 - ρ₁.re) {t : ℝ} (ht : |t| ≤ Y) (Z : Multiset ℂ) (one : Z.card ≤ 1)
    (hZ : AreZeros P σ τ Z) (hZ' : τ = τ₁ → AreZeros P σ τ (Z + {ρ₁})) :
    ∃ W, IsNeg q μ (4 * B) (fun l => pair (twisted σ 0 + twisted τ₁ ρ₁.im) (twisted τ t) l +
      (Z.map fun ρ => (2 + t * I - ρ)⁻¹ ^ (l + 1)).sum) W := by
  obtain ⟨_, A⟩ := H.isNeg σ hσ τ hτ 0 t (by simpa using (abs_nonneg _).trans ht) ht (Z + .replicate (pole τ τ₁) ρ₁)
    (by unfold pole; split_ifs <;> simp <;> omega) (by unfold pole; split_ifs with h; exacts [hZ' h, by simpa])
  obtain ⟨_, A'⟩ := H.isNeg τ hτ τ₁ h₁ t ρ₁.im ht γ₁ (.replicate (pole σ τ) ρ₁)
    (by unfold pole; split_ifs <;> simp) (by unfold pole; split_ifs with h; exacts [h ▸ z₁, by simp [AreZeros]])
  have N := isNeg_near σ τ q0 μ0 B0 (2 + t * I - 1) (conj (2 + (ρ₁.im - t : ℝ) * I - ρ₁)) (by norm_num)
    (by rw [e]; simp [Complex.ext_iff])
  have N' := isNeg_near τ τ₁ q0 μ0 B0 (conj (2 + (ρ₁.im - t : ℝ) * I - 1)) (2 + t * I - ρ₁) (by norm_num)
    (by rw [e]; simp [Complex.ext_iff])
  refine ⟨_, ((((A.add A'.star).add N).add N').mono q0 μ0 (by linarith)).congr fun l => ?_⟩
  rw [(H.energy σ hσ _).add_pair (H.energy τ₁ h₁ _) (H.energy τ hτ _)]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, sub_zero,
    map_add, map_sub, map_mul, map_pow, map_inv₀, map_natCast, conj_pair]
  ring

variable (P) in
theorem second_zero [IsImaginaryQuadratic k] (K : ℕ) : ∃ κ₀ > 0, ∃ C > 0, ∀ᶠ Y in atTop, ∀ σ ∈ F.small K Y,
    ∀ τ₁ ∈ F.small K Y, ∀ τ₂ ∈ F.small K Y, ∀ ρ₁ ρ₂ : ℂ, |ρ₁.im| ≤ Y → |ρ₂.im| ≤ Y → AreZeros P σ τ₁ {ρ₁} → AreZeros P σ τ₂ {ρ₂} →
    (τ₂ = τ₁ → AreZeros P σ τ₂ ({ρ₂} + {ρ₁})) → 1 - ρ₂.re ≤ κ₀ → exp (-(1 - ρ₂.re) * (C * log Y)) ≤ C * ((1 - ρ₁.re) * log Y) := by
  obtain ⟨q, ⟨q0, q1⟩, C, C1, H⟩ := exists_hasPairs P K
  have lq := log_neg q0 q1
  obtain ⟨A, A0, rep⟩ := norm_pow_lt_of_zero_repulsion q0.le (q' := exp (log q / 4) ^ 2)
    (by rw [← exp_nat_mul, ← log_lt_iff_lt_exp q0]; push_cast; linarith)
  have C0 : 0 < C := by linarith
  refine ⟨-log q / 4, by linarith, max (2 * (8 * A + 1) * C) ((8 * A + 1) ^ 2 * C), by positivity, ?_⟩
  filter_upwards [H, tendsto_log_atTop.eventually_ge_atTop 1] with Y H Y1 σ hσ τ₁ h₁ τ₂ h₂ ρ₁ ρ₂ γ₁ γ₂ z₁ z₂ z₁₂ near
  have κ₁ : 0 < 1 - ρ₁.re := sub_pos.2 (z₁ ρ₁ (by simp)).1
  have κ₂ : 0 < 1 - ρ₂.re := sub_pos.2 (z₂ ρ₂ (by simp)).1
  have B1 : 1 ≤ C * log Y := one_le_mul_of_one_le_of_one_le C1 Y1
  generalize hB : C * log Y = B at B1 H
  have B0 := one_pos.trans_le B1
  have μ0 := (div_pos κ₁ B0).le
  replace H := H _ μ0
  have cancel {τ t} (hτ) := H.cancel (τ := τ) (t := t) q0.le μ0 B0.le hσ h₁ hτ z₁ γ₁ (mul_div_cancel₀ _ B0.ne')
  have e₀ := H.energy σ hσ 0
  have e₁ := H.energy τ₁ h₁ ρ₁.im
  obtain ⟨_, N₀⟩ := cancel (t := 0) hσ (by simpa using (abs_nonneg _).trans γ₁) 0 (by simp) (by simp [AreZeros]) (by rintro rfl; exact z₁)
  obtain ⟨_, N₁⟩ := cancel h₁ γ₁ 0 (by simp) (by simp [AreZeros]) fun _ => z₁
  obtain ⟨_, N₂⟩ := cancel h₂ γ₂ {ρ₂} le_rfl z₂ z₁₂
  obtain ⟨_, N₃⟩ := H.isNeg τ₂ h₂ τ₂ h₂ _ _ γ₂ γ₂ 0 (by simp) (by simp [AreZeros])
  set z := (2 + ρ₂.im * I - ρ₂)⁻¹ with hz
  have Nz : IsNeg q ((1 - ρ₁.re) / B) B (fun l => -z ^ (l + 1)) {z} :=
    ⟨by simpa, fun y h => Multiset.mem_singleton.1 h ▸ norm_inv_le_one (by simp; linarith), fun l => by simp; positivity⟩
  have big : exp (-(1 - ρ₂.re)) ≤ ‖z‖ := by
    rw [hz, show 2 + ρ₂.im * I - ρ₂ = (2 - ρ₂.re : ℝ) by simp [Complex.ext_iff], norm_inv, Complex.norm_of_nonneg (by linarith), exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [add_one_le_exp (1 - ρ₂.re)])
  obtain ⟨T, lo, hi⟩ : ∃ T : ℕ, A * (8 * B) < T ∧ T ≤ (8 * A + 1) * B :=
    ⟨⌊A * (8 * B)⌋₊ + 1, mod_cast Nat.lt_floor_add_one _, by push_cast; linarith [Nat.floor_le (show 0 ≤ A * (8 * B) by positivity)]⟩
  have lt := rep _ (8 * B) T (energy (twisted σ 0 + twisted τ₁ ρ₁.im)) (energy (twisted τ₂ ρ₂.im)) _ _ _ _ z μ0 lo (energy_nonneg _)
    ((e₀.add e₁).norm_pair_le (H.energy τ₂ h₂ _))
    (((N₀.add N₁).mono q0.le μ0 (by linarith)).congr fun l => by simp [← pair_self, e₀.pair_add e₁ (e₀.add e₁)])
    (((N₂.add Nz).mono q0.le μ0 (by linarith)).congr fun l => by simp [hz])
    ((N₃.mono q0.le μ0 (by linarith)).congr fun l => by norm_num [pair_self]) (by simp)
    (by grw [← big]; gcongr; linarith)
  refine le_trans ?_ (lt.le.trans ?_)
  · grw [← big, ← pow_mul, ← exp_nat_mul, exp_le_exp, neg_mul, mul_neg, neg_le_neg_iff, Nat.cast_mul, hi, ← le_max_left]
    exact le_of_eq (by rw [← hB]; push_cast; ring)
  · grw [hi, ← le_max_right]
    exact le_of_eq (by rw [← hB]; field_simp)

theorem sum_le_of_density {ι : Type} (Z : Finset ι) (m : ι → ℕ) (κ : ι → ℝ) {c L : ℝ} (c0 : 0 ≤ c) (L0 : 0 < L)
    (hκ : ∀ z ∈ Z, κ z ∈ Set.Icc 0 (1 / 2)) (h : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), ∑ z ∈ Z with κ z ≤ x, (m z : ℝ) ≤ c * exp (L * (c * x))) :
    ∑ z ∈ Z, m z * exp (-κ z * ((c + 1) * L)) ≤ c * exp c * ∑' j : ℕ, exp (-j) := by
  classical
  rw [← sum_fiberwise_of_maps_to fun z => mem_image_of_mem fun z => ⌊κ z * L⌋₊]
  grw [← summable_exp_neg_nat.sum_le_tsum (Z.image fun z => ⌊κ z * L⌋₊) fun _ _ => by positivity, mul_sum]
  refine sum_le_sum fun j _ => ?_
  calc _ ≤ (∑ z ∈ Z with ⌊κ z * L⌋₊ = j, (m z : ℝ)) * exp (-j * (c + 1)) := by
        rw [sum_mul]
        refine sum_le_sum fun z mem => mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
        obtain ⟨hz, rfl⟩ := mem_filter.1 mem
        nlinarith [Nat.floor_le (mul_nonneg (hκ z hz).1 L0.le)]
    _ ≤ c * exp (L * (c * ((j + 1) / L))) * exp (-j * (c + 1)) := by
        gcongr ?_ * _
        refine le_trans ?_ ((h (min ((j + 1) / L) (1 / 2)) ⟨by positivity, min_le_right _ _⟩).trans (by gcongr; exact min_le_left _ _))
        refine sum_le_sum_of_subset_of_nonneg (fun z mem => ?_) fun _ _ _ => by positivity
        obtain ⟨hz, rfl⟩ := mem_filter.1 mem
        exact mem_filter.2 ⟨hz, le_min ((le_div_iff₀ L0).2 (Nat.lt_floor_add_one _).le) (hκ z hz).2⟩
    _ = _ := by rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add]; congr 2; field_simp; ring

theorem sum_le_of_repulsion {ι : Type} (Z : Finset ι) (m : ι → ℕ) (κ : ι → ℝ) {A C L x x₀ ε : ℝ} (A1 : 1 ≤ A) (C1 : 1 ≤ C) (L1 : 1 ≤ L)
    (x0 : 0 ≤ x₀) (ε0 : 0 < ε) (ε1 : ε ≤ 1) (hκ : ∀ z ∈ Z, m z ≠ 0 → ε ≤ κ z) (hA : ∑ z ∈ Z, m z * exp (-κ z * x₀) ≤ A)
    (rep : ∀ y ∈ Z, ∀ z ∈ Z, m y ≠ 0 → m z ≠ 0 → (z = y → 2 ≤ m z) → exp (-κ z * (C * L)) ≤ C * (κ y * L))
    (hx : x₀ + 8 * A ^ 2 * C ^ 2 * L ≤ x) : ∑ z ∈ Z, m z * exp (-κ z * x) ≤ 1 - ε / 4 := by
  classical
  obtain e | ne := (Z.filter (m · ≠ 0)).eq_empty_or_nonempty
  · rw [sum_eq_zero fun z hz => by simp [not_not.1 (filter_eq_empty_iff.1 e hz)]]; linarith
  obtain ⟨y, hy, least⟩ := exists_min_image _ κ ne
  simp only [mem_filter, and_imp] at hy least
  have le := hκ y hy.1 hy.2
  have κ0 := ε0.trans_le le
  have part (m' : ι → ℕ) (le : ∀ z, m' z ≤ m z) (b : ℝ) (b0 : 0 ≤ b) (h : ∀ z ∈ Z, m' z ≠ 0 → exp (-κ z * (x - x₀)) ≤ b) :
      ∑ z ∈ Z, m' z * exp (-κ z * x) ≤ A * b := by
    grw [← hA, sum_mul]
    refine sum_le_sum fun z hz => ?_
    by_cases e : m' z = 0
    · rw [e, Nat.cast_zero, zero_mul]; positivity
    · grw [← h z hz e, le z, mul_assoc, ← exp_add, ← mul_add, add_sub_cancel]
  have AC : 1 ≤ A * C ^ 2 := one_le_mul_of_one_le_of_one_le A1 (one_le_pow₀ C1)
  have inv (u : ℝ) (hu : 0 ≤ u) : exp (-u) ≤ (u + 1)⁻¹ := exp_neg u ▸ inv_anti₀ (by positivity) (add_one_le_exp u)
  obtain far | near := le_total 1 (4 * (A * C ^ 2) * (κ y * L))
  · refine (part m (fun _ => le_rfl) _ (by positivity) fun z hz n => le_trans (exp_le_exp.2 ?_) (inv (2 * A) (by positivity))).trans ?_
    · have : κ y * (8 * A ^ 2 * C ^ 2 * L) ≤ κ z * (x - x₀) :=
        mul_le_mul (least z hz n) (by linarith) (by positivity) (κ0.le.trans (least z hz n))
      nlinarith
    · rw [mul_inv_le_iff₀ (by positivity)]; nlinarith
  have gap : 2 * (C * L) ≤ x - x₀ := by
    have : 2 * 1 ^ 2 * C ^ 1 * L ≤ 8 * A ^ 2 * C ^ 2 * L := by gcongr <;> norm_num
    linarith
  have rest := part (fun z => m z - if z = y then 1 else 0) (fun _ => Nat.sub_le _ _) ((C * (κ y * L)) ^ 2) (sq_nonneg _) fun z hz n => by
    have n' : m z ≠ 0 := by omega
    grw [← rep y hy.1 z hz hy.2 n' (by rintro rfl; simp at n; omega), ← exp_nat_mul, exp_le_exp]
    push_cast; nlinarith [least z hz n']
  have split : ∑ z ∈ Z, m z * exp (-κ z * x) = exp (-κ y * x) + ∑ z ∈ Z, (m z - if z = y then 1 else 0 : ℕ) * exp (-κ z * x) := by
    rw [← sum_ite_eq_of_mem' Z y (fun z => exp (-κ z * x)) hy.1, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    split_ifs with e
    · rw [e, Nat.cast_pred (Nat.pos_of_ne_zero hy.2)]; ring
    · simp
  have first : exp (-κ y * x) ≤ exp (-(κ y * L)) := by rw [neg_mul]; gcongr; nlinarith
  have lo : ε ≤ κ y * L := by nlinarith
  generalize κ y * L = u at lo first rest near
  have u0 := ε0.trans_le lo
  have u1 : u ≤ 1 := by nlinarith only [near, AC, u0]
  have : (u + 1)⁻¹ ≤ 1 - u / 2 := by rw [inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith only [u0, u1]
  linarith [inv u u0.le, mul_le_mul_of_nonneg_right near u0.le]

end Zeros

open Zeros in
theorem repels [IsImaginaryQuadratic k] (P : F.ImaginaryQuadraticCuspFormHypotheses) : ZeroRepulsion P := fun K => by
  obtain ⟨κ₀, κ0, C₀, C0, second⟩ := second_zero P K
  obtain ⟨b, free⟩ := P.zeroFree K
  obtain ⟨d, dense⟩ := P.density K
  obtain ⟨A, A1, hA⟩ := exists_ge_ge 1 (|d| * exp |d| * ∑' j : ℕ, exp (-j))
  obtain ⟨C, C1, hC⟩ := exists_ge_ge 1 (max C₀ (|b| / κ₀))
  rw [max_le_iff, div_le_iff₀ κ0] at hC
  refine ⟨max (|d| + 1 + 8 * A ^ 2 * C ^ 2) (|b| + 1), ?_⟩
  filter_upwards [second, free, dense, eventually_ge_atTop 4, tendsto_log_atTop.eventually_ge_atTop 1]
    with Y second free dense Y4 L1 σ hσ x hx Z hZ
  have Y1 : 1 ≤ Y := by linarith
  have Y0 : 0 < Y := by linarith
  have low (z) (hz : z ∈ Z) (n : analyticOrderNatAt (P.L σ z.1) z.2 ≠ 0) : Y ^ (-|b|) ≤ 1 - z.2.re := by
    obtain ⟨s, -, lt, γ⟩ := hZ z hz
    refine (rpow_le_rpow_of_exponent_le Y1 (neg_le_neg (le_abs_self b))).trans (not_lt.1 fun h => ?_)
    exact free σ hσ _ s z.2 (by linarith) γ (.inr fun e => by simp [e] at lt) (apply_eq_zero_of_analyticOrderNatAt_ne_zero n)
  refine (sum_le_of_repulsion Z (fun z => analyticOrderNatAt (P.L σ z.1) z.2) (fun z => 1 - z.2.re) (x₀ := (|d| + 1) * log Y) A1 C1 L1
    (by positivity) (by positivity) (rpow_le_one_of_one_le_of_nonpos Y1 (by simp)) low ?_ ?_ ?_).trans ?_
  · refine (sum_le_of_density Z _ _ (abs_nonneg d) (by linarith) (fun z hz => ?_) fun κ hκ => ?_).trans hA
    · obtain ⟨-, lo, hi, -⟩ := hZ z hz
      constructor <;> linarith
    · rw [← Nat.cast_sum, ← rpow_def_of_pos Y0]
      refine (dense σ hσ κ hκ _ fun z hz => ?_).trans (by have := hκ.1; gcongr <;> exact le_abs_self d)
      obtain ⟨hz, le⟩ := mem_filter.1 hz
      exact ⟨(hZ z hz).1, by linarith, (hZ z hz).2.2⟩
  · intro y hy z hz ny nz two
    obtain ⟨sy, -, ly, γy⟩ := hZ y hy
    obtain ⟨sz, -, lz, γz⟩ := hZ z hz
    have := sub_pos.2 ly
    have := sub_pos.2 lz
    obtain near | far := le_total (1 - z.2.re) κ₀
    · refine le_trans ?_ ((second σ hσ _ sy _ sz _ _ γy γz (by simp [AreZeros, ly]; omega) (by simp [AreZeros, lz]; omega)
        (fun e => ?_) near).trans (by gcongr; exact hC.1))
      · rw [neg_mul, neg_mul]; gcongr; exact hC.1
      · by_cases e' : z.2 = y.2
        · simpa [AreZeros, ← e', lz] using two (Prod.ext e e')
        · rw [← e] at ny; simp [AreZeros, e', Ne.symm e', ly, lz]; omega
    · calc _ ≤ Y ^ (-|b|) := by
            rw [rpow_def_of_pos Y0, exp_le_exp, neg_mul, mul_neg, neg_le_neg_iff]
            grw [hC.2, far]; exact le_of_eq (by ring)
        _ ≤ 1 * ((1 - y.2.re) * 1) := by simpa using low y hy ny
        _ ≤ _ := by gcongr
  · rw [← add_mul]; exact le_trans (by gcongr; exact le_max_left _ _) hx
  · refine sub_le_sub_left ((rpow_le_rpow_of_exponent_le Y1 (neg_le_neg (le_max_right _ _))).trans ?_) 1
    rw [neg_add', rpow_sub_one Y0.ne']; gcongr

end AutomorphicGLn.Converse
