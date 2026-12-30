import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.NumericalClasses.Basic
import Gln.GaussianModel.MaassForms.Variety.Volume.Main

noncomputable section
namespace RankTwoForms.Hybrid.Growth
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset
open Cyc (deg Moving)
open scoped Nat

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι} {ξ η : NS 𝓕} {c t v β : ℝ} {X : ∀ n, Sys (Ω n)}

local notation "d" => Fintype.card ι

def slope (ξ : NS 𝓕) : NS 𝓕 →ₗ[ℝ] ℝ := ((d - 1)! : ℝ)⁻¹ • deg 𝓕 ∘ₗ LinearMap.mulLeft ℝ ((ξ : Cyc 𝓕) ^ (d - 1)) ∘ₗ NS.toCyc

theorem slope_apply : slope ξ η = deg 𝓕 ((ξ : Cyc 𝓕) ^ (d - 1) * η) / (d - 1)! := (div_eq_inv_mul ..).symm

theorem deg_eq_slope : deg 𝓕 ((ξ : Cyc 𝓕) ^ (d - 1) * η) = (d - 1)! * slope ξ η := by rw [slope_apply]; field_simp

theorem slope_smul : slope (t • ξ) η = t ^ (d - 1) * slope ξ η := by simp [slope_apply, smul_pow, mul_div_assoc]

variable [Nonempty ι]

theorem deg_eq_vol (ξ : NS 𝓕) : deg 𝓕 ((ξ : Cyc 𝓕) ^ d) = (d - 1)! * (d * ξ.vol) := by
  rw [NS.vol, ← Nat.mul_factorial_pred Fintype.card_ne_zero]; push_cast; field_simp

theorem slope_self : slope ξ ξ = d * ξ.vol := by rw [slope_apply, pow_sub_one_mul Fintype.card_ne_zero, deg_eq_vol]; field_simp

variable [∀ n, Complete (Ω n)]

theorem slope_mono (x : ξ.Nef) : Monotone (slope ξ) := fun _ _ l => by
  simp only [slope_apply, mul_comm (_ ^ _)]
  gcongr
  exact Cyc.deg_mul_mono l ((Moving.of x).pow _)

theorem slope_nonneg (x : ξ.Nef) (y : η.Nef) : 0 ≤ slope ξ η := by simpa using slope_mono x y.nonneg

theorem le_smul (x : ξ.Nef) (y : η.Nef) (p : 0 < c) (h : slope ξ η < c * ξ.vol) : η ≤ c • ξ := NS.siu_theorem y (x.smul p.le) <| by
  rw [deg_eq_slope, deg_eq_vol, slope_smul, NS.vol_smul, ← pow_sub_one_mul (Fintype.card_ne_zero (α := ι)) c]
  linear_combination (d * (d - 1)! * c ^ (d - 1)) * h

theorem vol_add (ξ η : NS 𝓕) : ((ξ + η).vol - ξ.vol) * (d * (d - 1)!) =
    ∑ i ∈ range d, deg 𝓕 (((ξ + η : NS 𝓕) : Cyc 𝓕) ^ i * ((ξ : Cyc 𝓕) ^ (d - 1 - i) * η)) := by
  have := congrArg (deg 𝓕) (geom_sum₂_mul_add (η : Cyc 𝓕) ξ d)
  simp only [← NS.coe_add, add_comm η, map_add, sum_mul, map_sum, deg_eq_vol, mul_assoc] at this
  linarith

theorem le_vol_add (x : ξ.Nef) (y : η.Nef) : slope ξ η ≤ (ξ + η).vol - ξ.vol := by
  refine le_of_mul_le_mul_right (le_trans ?_ ((sum_le_sum (f := fun _ => (d - 1)! * slope ξ η) fun i m => ?_).trans (vol_add ξ η).ge)) (by positivity)
  · simp; linarith
  · refine le_trans ?_ (Cyc.deg_pow_mul_mono x (x.add y) (le_add_of_nonneg_right y.nonneg) i (((Moving.of x).pow _).mul (.of y)))
    rw [← mul_assoc, pow_mul_pow_sub _ (Nat.le_sub_one_of_lt (mem_range.1 m)), deg_eq_slope]

theorem vol_add_le (x : ξ.Nef) (y : η.Nef) (p : 0 ≤ t) (c0 : 0 ≤ c) (l : η ≤ c • ξ) : (t • ξ + η).vol - (t • ξ).vol ≤ (t + c) ^ (d - 1) * slope ξ η := by
  have z := x.smul p
  have w := x.smul (add_nonneg p c0)
  refine le_of_mul_le_mul_right (((vol_add ..).le.trans (sum_le_sum (g := fun _ => (d - 1)! * slope ((t + c) • ξ) η) fun i m => ?_)).trans ?_) (by positivity)
  · refine (Cyc.deg_pow_mul_mono (z.add y) w (by rw [add_smul]; gcongr) i (((Moving.of z).pow _).mul (.of y))).trans ?_
    rw [mul_left_comm]
    refine (Cyc.deg_pow_mul_mono z w (smul_le_smul_of_nonneg_right (by linarith) x.nonneg) _ (((Moving.of w).pow _).mul (.of y))).trans ?_
    rw [← mul_assoc, pow_sub_mul_pow _ (Nat.le_sub_one_of_lt (mem_range.1 m)), deg_eq_slope]
  · simp [slope_smul]; linarith

theorem chords {m : ℕ} {b y : ℝ} (m0 : m ≠ 0) (b0 : 0 < b) (y0 : 0 ≤ y) (one : 1 ≤ ∑ i ∈ range m, b ^ i) :
    (∑ i ∈ range m, b ^ i - 1) / b ^ m * min (y ^ m) (b ^ m) + min (y ^ m) 1 ≤ (∑ i ∈ range m, b ^ i) * y := by
  have s := sub_nonneg.2 one
  have g := geom_sum_mul b m
  obtain l | l := le_total y b
  · grw [min_le_left, min_le_left]
    calc _ = (∑ i ∈ range m, b ^ i) * b * (y / b) ^ m := by rw [div_pow]; field_simp; linear_combination (-y ^ m) * g
      _ ≤ (∑ i ∈ range m, b ^ i) * b * (y / b) := by gcongr; exact pow_le_of_le_one (by positivity) ((div_le_one b0).2 l) m0
      _ = _ := by field_simp
  grw [min_le_right _ (b ^ m), div_mul_cancel₀ _ (by positivity)]
  obtain o | o := le_total y 1
  · have : ∑ i ∈ range m, b ^ i ≤ ∑ i ∈ range m, y ^ i := by gcongr
    nlinarith [min_le_left (y ^ m) 1, geom_sum_mul y m]
  · nlinarith [min_le_right (y ^ m) 1]

theorem slope_deficit (x : 𝓕.Rational X) (h : ξ.Nef) (e : ξ.vol = v) (v0 : 0 < v) (b0 : 0 < β) (b1 : β ≤ 1) :
    β * (d * v - slope ξ (NS.cls 𝓕 X)) ≤ d / β * (β * v - 𝓕.hull X (β * v)) + (v - 𝓕.hull X v) := by
  have d0 : d ≠ 0 := Fintype.card_ne_zero
  have root {x : ℝ} (p : 0 < x) : ∃ r > 0, r ^ d = x := ⟨_, Real.rpow_pos_of_pos p _, Real.rpow_inv_natCast_pow p.le d0⟩
  obtain ⟨b, p, rfl⟩ := root b0
  obtain ⟨r, r0, rfl⟩ := root v0
  replace b1 := (pow_le_one_iff_of_nonneg p.le d0).1 b1
  have one : 1 ≤ ∑ i ∈ range d, b ^ i := single_le_sum (f := (b ^ ·)) (fun _ _ => by positivity) (mem_range.2 Fintype.card_pos) |>.trans' (by simp)
  have lo : ∑ _ ∈ range d, b ^ d ≤ ∑ i ∈ range d, b ^ i := sum_le_sum fun _ m => pow_le_pow_of_le_one p.le b1 (mem_range.1 m).le
  have hi : ∑ i ∈ range d, b ^ i ≤ ∑ _ ∈ range d, 1 := sum_le_sum fun _ _ => pow_le_one₀ p.le b1
  have line y (y0 : 0 ≤ y) := chords d0 p y0 one
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at lo hi
  generalize ∑ i ∈ range d, b ^ i = S at *
  have a0 : 0 ≤ (S - 1) / b ^ d := div_nonneg (by linarith) b0.le
  have le : (S - 1) / b ^ d ≤ d / b ^ d := by gcongr; linarith
  have ea := div_mul_cancel₀ (S - 1) b0.ne'
  generalize (S - 1) / b ^ d = a at *
  have bog := Varieties.bogomolov (s := .univ) (c := ![r / (S * r ^ d) * a, r / (S * r ^ d)]) (Λ := ![b ^ d * r ^ d, r ^ d]) x
    (fun j _ => by fin_cases j <;> constructor <;> dsimp <;> positivity) fun s s0 => by
      have := mul_le_mul_of_nonneg_right (line (s / r) (by positivity)) v0.le
      simp only [add_mul, mul_assoc a, min_mul_of_nonneg _ _ v0.le, div_pow, div_mul_cancel₀ _ v0.ne', one_mul] at this
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      grw [mul_assoc _ a, ← mul_add, this]
      exact le_of_eq (by field_simp)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at bog
  have h₁ := Varieties.price_hull_le_parameter₂ x.over (mul_pos b0 v0).le
  have h₂ := Varieties.price_hull_le_parameter₂ x.over v0.le
  generalize 𝓕.hull X (b ^ d * r ^ d) = y, 𝓕.hull X (r ^ d) = z at *
  obtain ⟨s, es⟩ : ∃ s, a * y + z = S * r ^ d * s := ⟨_, (mul_div_cancel₀ _ (by positivity)).symm⟩
  rw [mul_assoc _ a, ← mul_add, es, ← mul_assoc, div_mul_cancel₀ _ (by positivity), Varieties.volume_eq_vol (.cls X), ← NS.vol_mk] at bog
  have t := NS.teissier_inequality₂ h (NS.nef_cls X)
  rw [deg_eq_vol, deg_eq_vol, deg_eq_slope, e] at t
  have : (d - 1)! * (d * r ^ d * s) ≤ (d - 1)! * slope ξ (NS.cls 𝓕 X) :=
    le_of_pow_le_pow_left₀ d0 (mul_nonneg (by positivity) (slope_nonneg h (NS.nef_cls X))) <| by
      grw [← t, ← bog, ← mul_assoc, mul_pow _ s, ← pow_sub_one_mul d0 (_ * _), mul_pow r]
      exact le_of_eq (by ring)
  replace := le_of_mul_le_mul_left this (by positivity)
  rw [← sub_nonneg] at h₁
  grw [← le, ← this]
  have k : a * (b ^ d * r ^ d - y) + (r ^ d - z) = S * (r ^ d * (1 - s)) := by linear_combination r ^ d * ea - es
  have := nonneg_of_mul_nonneg_right ((add_nonneg (mul_nonneg a0 h₁) (sub_nonneg.2 h₂)).trans k.le) (by positivity)
  linarith [mul_le_mul_of_nonneg_right lo this]

end RankTwoForms.Hybrid.Growth
