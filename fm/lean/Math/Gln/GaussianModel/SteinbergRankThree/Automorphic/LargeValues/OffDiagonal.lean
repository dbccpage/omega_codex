import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeValues.DetectingPolynomial

noncomputable section

namespace SteinbergRankThree.Analysis.Detect

open NumberField Filter Finset Real Sieve MeasureTheory
open Automorphic (one_le_absNorm card_ideals_le sum_inv_absNorm_le ideals_mono)
open Automorphic.Adjoint (archSize_add)
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {C M : ℝ}

theorem poly_le (Z c) (ψ : Hecke F) (t) : ‖poly Z c ψ t‖ ≤ mass Z c + #(ideals F Z) := by
  rw [poly_eq, mass, cast_card, ← sum_add_distrib]
  refine norm_sum_le_of_le _ fun 𝔫 _ => ?_
  grw [norm_mul, norm_twistedChar_le, mul_one, show ∀ x : ℂ, ‖x‖ ≤ ‖x‖ ^ 2 + 1 from fun x => by nlinarith]
  simp [div_pow]

theorem detector_le (o : 1 ≤ C) : ∃ K ≥ 0, ∀ {q g s} {ψ : Hecke F} {t a}, Detector C q g s → ψ.Primitive → Sieve.Normal ψ → 1 ≤ a →
    condAt ψ t ≤ q ^ 200 * a → ‖poly (q ^ 350) g ψ t‖ ≤ K * q ^ 2 * a := by
  obtain ⟨K, _, h⟩ := card_ideals_le F
  refine ⟨C + 2 * √(C + K), by positivity, fun {q g s ψ t a} d p n l c => ?_⟩
  have Q := d.one_le
  have : ‖poly (q ^ 4) s ψ t‖ ≤ (C + K) * (q ^ 2) ^ 2 := by
    grw [poly_le, d.mass_le, h _ (by positivity)]; nlinarith [one_le_pow₀ (n := 4) Q]
  grw [d.le p n l c, this, sqrt_mul (by positivity), sqrt_sq (by positivity)]
  calc _ = C * 1 ^ 2 * a + 2 * √(C + K) * q ^ 2 * 1 := by ring
    _ ≤ _ := by rw [add_mul, add_mul]; gcongr

variable [HasHybrid F]

theorem total_le {f f₁ f₂ : Hecke F → ℝ → ℝ} {Y} (a b : ℝ) (p : ∀ ψ t, 0 ≤ f ψ t) (c₁ : ∀ ψ, Continuous (f₁ ψ)) (c₂ : ∀ ψ, Continuous (f₂ ψ))
    (h : ∀ ψ t, ψ.Primitive → Sieve.Normal ψ → condAt ψ t ≤ Y → f ψ t ≤ a * f₁ ψ t + b * f₂ ψ t) : total Y f ≤ a * total Y f₁ + b * total Y f₂ := by
  simp only [total, mul_sum, ← sum_add_distrib, ← integral_const_mul]
  refine sum_le_sum fun ψ m => ?_
  obtain ⟨P, n, -⟩ := HasHybrid.mem_below.1 m
  have i {f : ℝ → ℝ} (c : Continuous f) : IntegrableOn f {t | condAt ψ t ≤ Y} := (c.integrableOn_Icc (a := -Y) (b := Y)).mono_set fun t (m : condAt ψ t ≤ Y) =>
    abs_le.1 (by grw [← m, condAt, ← height_le n, ← one_le_absNorm ψ.ne_bot]; simp)
  rw [← integral_add (i (by fun_prop)) (i (by fun_prop))]
  exact integral_mono_of_nonneg (.of_forall (p ψ)) (i (by fun_prop))
    (ae_restrict_of_forall_mem (isClosed_le (by unfold condAt; fun_prop) continuous_const).measurableSet fun t => h ψ t P n)

theorem total_detector (o : 1 ≤ C) (z : 0 ≤ M) : ∃ K ≥ 0, ∀ {q g s c}, Detector (F := F) C q g s → mass (q ^ 350) c ≤ M → ∀ Y ≥ 1, ∀ V ≥ 1, Y ≤ q ^ 150 * V → ∀ u,
    total Y (fun ψ t => ‖poly (q ^ 350) c ψ t‖ * ‖poly (q ^ 350) g ψ (t + u)‖) ≤ K * q ^ 178 * Y * ((1 + |u|) ^ Module.finrank ℚ F * V ^ 4) := by
  obtain ⟨K, _, h⟩ := detector_le (F := F) o
  obtain ⟨D₀, H⟩ := HasHybrid.total_le (F := F) (150 : ℕ)⁻¹ (by simp)
  obtain ⟨D, _, l⟩ := exists_ge_ge 0 D₀
  refine ⟨K * D * (2 * M + 2), by positivity, fun {q g s c} d m Y y V v b u => ?_⟩
  have Q := d.one_le
  have e : Y ^ ((150 : ℕ) : ℝ)⁻¹ ≤ q * V := by
    grw [rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by simp), rpow_natCast, mul_pow, ← le_self_pow₀ v (by simp), b]
  have H Z (p : 0 ≤ Z) (c : Ideal (𝓞 F) → ℂ) : total Y (fun ψ t => ‖poly Z c ψ t‖ ^ 2) ≤ D * (q * V) * (Z + Y ^ 2) * mass Z c := by
    have := mass_nonneg Z c
    grw [H Y y Z p, l, e]
  let a := V * (1 + |u|) ^ Module.finrank ℚ F
  refine (total_le (f₁ := fun ψ t => ‖poly (q ^ 350) c ψ t‖ ^ 2) (f₂ := fun ψ t => ‖poly 1 1 ψ t‖ ^ 2) (K * q ^ 2 * a * (Y / q ^ 175))
    (K * q ^ 2 * a * (q ^ 175 / Y)) (by intros; positivity) (by fun_prop) (by fun_prop) fun ψ t p n r => ?_).trans ?_
  · grw [h (a := a) d p n (one_le_mul_of_one_le_of_one_le v (one_le_pow₀ (by simp))), poly_one, norm_one]
    · generalize ‖poly (q ^ 350) c ψ t‖ = x
      have : 0 < a := by positivity
      have : x ≤ Y / q ^ 175 * x ^ 2 + q ^ 175 / Y := by field_simp; nlinarith [sq_nonneg (x * Y - q ^ 175), sq_nonneg (x * Y), sq_nonneg (q ^ 175)]
      linear_combination K * q ^ 2 * a * this
    grw [condAt, add_comm t, archSize_add, ← mul_assoc, ← condAt, r, b, mul_assoc, pow_le_pow_right₀ Q (show 150 ≤ 200 by simp)]
  have : q ^ 350 + Y ^ 2 ≤ q ^ 350 * V ^ 2 + q ^ 350 * V ^ 2 := add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ v))
    (by grw [b, mul_pow, ← pow_mul]; gcongr; simp)
  grw [H _ (by positivity), H _ zero_le_one, mass_one, m, this, show 1 + Y ^ 2 ≤ 2 * Y ^ 2 * V ^ 2 by grw [v]; linarith [one_le_pow₀ (n := 2) y]]
  unfold a; field_simp; ring_nf; rfl

theorem off_diagonal [HasSwitch F] {k} {w : ℝ → ℂ} (S : Finset (Place F)) (tk : IsTest k) (tw : IsTest w) (o : 1 ≤ C) (z : 0 ≤ M) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ q : ℝ in atTop, ∀ {g s c}, Detector C q g s → mass (q ^ 350) c ≤ M → ‖∑' 𝔮 : Ideal (𝓞 F), if 𝔮 ≠ ⊥ ∧ ∀ v ∈ S, ¬v.asIdeal ∣ 𝔮 then
      w (log (𝔮.absNorm / q ^ 200)) * (pair k (q ^ 350) c g 𝔮 - pair k (q ^ 350) c g ⊥) else 0‖ ≤ ε * q ^ 200 := by
  obtain ⟨K, _, h⟩ := total_detector (F := F) o z
  obtain ⟨D, _, H⟩ := HasSwitch.out S (Module.finrank ℚ F + 4) tk tw (350 : ℕ)⁻¹ (by simp)
  obtain ⟨E, _, i⟩ := sum_inv_absNorm_le F (ε := (200 : ℕ)⁻¹) (by simp)
  filter_upwards [eventually_ge_atTop D, eventually_ge_atTop (D * K * E ^ 2 / ε)] with q l u g s c d m
  have Q := d.one_le
  have a : D * q ^ 350 / q ^ 200 ≤ q ^ 200 := by grw [l]; field_simp; exact one_le_pow₀ Q
  have b {𝔡} (m : 𝔡 ∈ ideals F (D * q ^ 350 / q ^ 200)) := ideals_mono (F := F) ((div_le_self (by positivity) (one_le_absNorm (mem_ideals.1 m).1)).trans a)
  have := H (q ^ 200) (one_le_pow₀ Q) (q ^ 350) (one_le_pow₀ Q) c g (fun _ _ => K * q ^ 178) (fun 𝔡 x 𝔵 y Y one u => ?_) 1
  · simp only [one_mul] at this
    have i := i (q ^ 200) (one_le_pow₀ Q)
    rw [pow_rpow_inv_natCast (by positivity) (by simp)] at this i
    calc _ ≤ D * q * (K * q ^ 178 * ((∑ 𝔫 ∈ ideals F (q ^ 200), (𝔫.absNorm : ℝ)⁻¹) * ∑ 𝔫 ∈ ideals F (q ^ 200), (𝔫.absNorm : ℝ)⁻¹)) := by
          rw [sum_mul_sum]; simp only [mul_sum _ _ (K * q ^ 178), ← mul_inv]; simp only [← div_eq_mul_inv]
          refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (ideals_mono a) fun _ _ _ => ?_)
          swap; · positivity
          refine sum_le_sum fun 𝔡 m => ?_
          exact sum_le_sum_of_subset_of_nonneg (b m) fun _ _ _ => by positivity
      _ ≤ ε * (q ^ 181 * (D * K * E ^ 2 / ε)) := by grw [i, i]; field_simp; rfl
      _ ≤ _ := by grw [u, ← pow_succ]; gcongr; simp
  obtain rfl | n := eq_or_ne 𝔡 ⊤
  · rw [part_top, d.part_top (b x y), mul_pow]
    refine (h d ((mass_sift_le ..).trans m) Y one (1 + (⊤ : Ideal (𝓞 F)).absNorm * 𝔵.absNorm * Y * q ^ 200 / q ^ 350)
      (le_add_of_nonneg_right (by positivity)) ?_ u).trans ?_
    · grw [Ideal.absNorm_top, Nat.cast_one, ← one_le_absNorm (mem_ideals.1 y).1]; field_simp; exact le_add_of_nonneg_left (by positivity)
    gcongr <;> first | omega | exact le_add_of_nonneg_right (by positivity)
  simp only [d.part_zero (ideals_mono a x) n, total, norm_zero, mul_zero, integral_zero, sum_const_zero]; positivity

end SteinbergRankThree.Analysis.Detect
