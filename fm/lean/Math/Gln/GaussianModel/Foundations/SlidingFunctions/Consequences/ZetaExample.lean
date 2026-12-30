import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.Cancellation
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Calculus

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Systems hiding frobAt
open Filter MeasureTheory Asymptotics Polynomial
open scoped Convolution

theorem exists_window : ∃ η, IsWindow η := by
  let β : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let b (x) := 2 * β.normed volume x
  have s := contDiff_const (c := (2 : ℝ)).mul (β.contDiff_normed (μ := volume) (n := ⊤))
  have k : HasCompactSupport b := β.hasCompactSupport_normed.mul_left
  have even (x) : b (-x) = b x := congrArg (2 * ·) (β.normed_neg x)
  have n (x) : 0 ≤ b x := mul_nonneg zero_le_two (β.nonneg_normed x)
  have c : Continuous b := s.continuous
  have int {f : ℝ → ℝ} (h : Continuous f) : Integrable fun x => b x * f x := (c.mul h).integrable_of_hasCompactSupport k.mul_right
  have sq (γ) : cosine (b ⋆ b) γ = cosine b γ ^ 2 := by
    have C := int (f := fun x => Real.cos (γ * x)) (by fun_prop)
    have S := int (f := fun x => Real.sin (γ * x)) (by fun_prop)
    have odd := integral_neg_eq_self (fun x => b x * Real.sin (γ * x)) volume
    simp only [even, mul_neg, Real.sin_neg, integral_neg, neg_eq_self] at odd
    have := integral_sub (C.integrable_convolution (.lsmul ℝ ℝ) C) (S.integrable_convolution (.lsmul ℝ ℝ) S)
    rw [integral_convolution _ C C, integral_convolution _ S S, odd] at this
    refine Eq.trans (congrArg (integral volume) (funext fun x => ?_)) (this.trans (by simp [cosine, sq]))
    simp only [convolution_lsmul, smul_eq_mul, mul_assoc]
    rw [← integral_mul_const, ← integral_sub (int (by fun_prop)) (int (by fun_prop))]
    congr 1; ext y; rw [show γ * x = γ * y + γ * (x - y) by ring, Real.cos_add]; ring
  refine ⟨b ⋆ b, k.contDiff_convolution_right _ c.locallyIntegrable s, k.convolution _ k, fun _ => convolution_neg_of_neg_eq _ (.of_forall even) (.of_forall even),
    fun _ => integral_nonneg fun _ => mul_nonneg (n _) (n _), fun γ => sq γ ▸ sq_nonneg _, fun {γ} l => sq γ ▸ one_le_pow₀ ?_⟩
  refine le_trans (by simp [b, integral_mul_const, integral_const_mul, β.integral_normed])
    (integral_mono (int (continuous_const (y := 1 / 2))) (int (f := fun x => Real.cos (γ * x)) (by fun_prop)) fun x => ?_)
  by_cases z : β.normed volume x = 0
  · simp [b, z]
  have near : |x| ≤ 1 := (mem_ball_zero_iff.1 (β.support_normed_eq.subset z)).le
  refine mul_le_mul_of_nonneg_left ?_ (n x)
  grw [← Real.one_sub_sq_div_two_le_cos, ← sq_abs, abs_mul, l, near]; norm_num

variable {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ)

theorem exists_power (j : ℕ) : ∃ S : System ⊥ ℓ, S.char ι = cycloPow ι j ∧ ∀ p, S.Good p ↔ p.Prime ∧ p ≠ ℓ := by
  obtain ⟨S, e⟩ := (IsSystem.twist (ι := ι) Operations.one j).exists_rational
  rw [mul_one] at e
  exact ⟨S, e, fun p => ⟨fun g => ⟨g.1, g.2⟩, fun g => (System.isGood_iff (ι := ι) (by rw [← S.dim_char ι, e, dim, map_one]; simp)).1
    (e ▸ (Operations.isGood_cyclo g.1 g.2).comp (· ^ (j : ℤ)))⟩⟩

theorem exists_hasExponent (j : ℕ) : ∃ (r : ℕ) (ρ : GalQ →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ]), HasExponent ρ j ∧ (fun σ => ι (ρ σ).trace) = cyclo ι ^ j ∧
    ∀ p, (IsGoodPrime ρ p ↔ p.Prime ∧ p ≠ ℓ) ∧ ∀ σ, p.Prime → p ≠ ℓ → Motives.IsFrobenius p σ → (ρ σ).trace = (p ^ j : ℤ) := by
  obtain ⟨S, e, good⟩ := exists_power ι j
  let ρ := S.ρ.comp ⟨(MonoidHom.id _).codRestrict _ mem_rational, continuous_id.subtype_mk _⟩
  have tr (σ) : ι (ρ σ).trace = cyclo ι σ ^ j := (congrArg ι (dite_eq_left (mem_rational σ) : S.f σ = _)).symm.trans (congrFun e σ)
  have iff (p) : IsGoodPrime ρ p ↔ p.Prime ∧ p ≠ ℓ := ⟨fun g => ⟨g.1, g.2.1⟩, fun g => ⟨g.1, g.2, fun _ i => (((good p).2 g).unramified i).2⟩⟩
  have val (p σ) (h : Nat.Prime p) (n : p ≠ ℓ) (f : Motives.IsFrobenius p σ) : (ρ σ).trace = (p ^ j : ℤ) :=
    ι.injective (by simp [tr, Operations.cyclo_frob h n f.mod])
  exact ⟨_, ρ, ⟨j.cast_nonneg, (eventually_ne_atTop ℓ).mono fun p n h => ((iff p).2 ⟨h, n⟩).2.2, 1,
    (eventually_ne_atTop ℓ).mono fun p n h σ f => ⟨_, val p σ h n f, by simp⟩⟩, funext tr, fun p => ⟨iff p, val p⟩⟩

include ι in
theorem SquareRootCancellation.zeta (h : SquareRootCancellation) (j : ℕ) :
    (fun x : ℝ => (∑ p ∈ .Iic ⌊x⌋₊ with p.Prime ∧ p ≠ ℓ, (p : ℝ) ^ j * Real.log p) - x ^ (j + 1) / (j + 1))
      =O[atTop] fun x => x ^ (j + 1 / 2 : ℝ) * Real.log x ^ 2 := by
  obtain ⟨r, ρ, exp, tr, val⟩ := exists_hasExponent ι j
  obtain ⟨a, e, O⟩ := h ℓ r ρ j ι exp
  have irr : IsIrr ⊤ (cyclo ι ^ j) := by simpa using! isIrr_hom (H := ⊤) (cycloPow ι j)
  simp only [tr, Nat.floor_natCast, occurrences_single irr.isChar, irr.mult_eq, ite_true, Nat.cast_one, one_mul] at O
  refine O.congr_left fun x => congrArg (· - _) (Finset.sum_congr (by ext p; simp [(val p).1]) fun p m => ?_)
  have g := (Finset.mem_filter.1 m).2
  simp [Int.cast_injective ((e p _ ((val p).1.2 g) (isFrobenius_frobOf g.1)).symm.trans ((val p).2 _ g.1 g.2 (isFrobenius_frobOf g.1)))]

theorem exists_zeta : ∃ (S : System ⊥ ℓ) (U : Motive S ι), U.IsPower ∧ ∀ F, IsLFunction {𝔭 | S.GoodAt 𝔭} (fun 𝔭 => angles (U.ρ (frobAt 𝔭))) U.d 1 F →
    ∀ s : ℂ, 0 < s.re → s ≠ 1 → F s = (s - 1) * (1 - (ℓ : ℂ) ^ (-s)) * riemannZeta s := by
  obtain ⟨S, e, good⟩ := exists_power ι 0
  replace e : S.char ι = unit (⊥ : IntermediateField ℚ Qbar).fixingSubgroup := by ext; simp [e]
  obtain ⟨U, one⟩ := (Links.mem_pieces (S := S) (ι := ι) (u := 1)).1 (by rw [e, isIrr_unit.pieces_eq]; simp)
  refine ⟨S, U, U.isPower_iff.2 ⟨0, by ext; simp [one]⟩, fun F h => ?_⟩
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have factor {p} (prime : Nat.Prime p) (s) :
      factorsOver {𝔭 | S.GoodAt 𝔭} (fun 𝔭 => angles (U.ρ (frobAt 𝔭))) p s = if p = ℓ then 1 else (1 - (p : ℂ) ^ (-s))⁻¹ := by
    obtain ⟨𝔭, all, sel, same⟩ := @Ideals.exists_selects ⊥ inferInstance _ _ _ prime (isFrobenius_frobOf prime) fun _ _ => mem_rational _
    have under := (all _).2 ⟨1, rfl⟩
    have set : {𝔮 ∈ {𝔭 | S.GoodAt 𝔭} | ↑p ∈ 𝔮.asIdeal} = {𝔮 | 𝔮 = 𝔭 1 ∧ p ≠ ℓ} := by
      ext 𝔮; simp only [Set.mem_ofPred_eq, System.goodAt_iff, good, Ideals.natCast_mem prime]
      have := all 𝔮; have (g : GalQ) := (same g 1).2 ⟨0, mem_rational _⟩; grind
    rw [factorsOver, set]; split_ifs with n
    · simp [n]
    simp [n, eulerFactor, angles, ← eigen_char, one, eigen_eq (u := (1 : GalQ → ℂ)) (s := {1}), Ideals.normOf_eq, selects_rational (sel 1), under]
  have right (s : ℂ) (l : 1 < s.re) : F s = (1 - (ℓ : ℂ) ^ (-s)) * riemannZeta₁ s := by
    have ne : s ≠ 1 := by rintro rfl; simp at l
    have zeta : HasProd ({p : ℕ | p.Prime}.mulIndicator fun p => (1 - (p : ℂ) ^ (-s))⁻¹) (riemannZeta s) := by
      rw [← hasProd_subtype_iff_mulIndicator]; exact riemannZeta_eulerProduct_hasProd l
    have := (hasProd_factorsOver (h.hasProd s l)).unique (((hasProd_ite_eq ℓ (1 - (ℓ : ℂ) ^ (-s))).mul zeta).congr_fun fun p => by
      have := Complex.one_sub_prime_cpow_ne_zero (Fact.out : ℓ.Prime) l
      by_cases prime : p.Prime
      · simp only [prime, factor prime, Set.mulIndicator_apply, Set.mem_ofPred_eq, ite_true]; by_cases e : p = ℓ <;> simp [e, this]
      · simp [prime, show p ≠ ℓ from fun e => prime (e ▸ Fact.out)])
    rw [riemannZeta_eq_inv_sub_mul ne] at this
    have := sub_ne_zero.2 ne; grind
  intro s l ne
  have o := Zeros.LFun.isOpen_re
  rw [(h.holomorphic.analyticOnNhd (o 0)).eqOn_of_preconnected_of_eventuallyEq (g := fun s => (1 - (ℓ : ℂ) ^ (-s)) * riemannZeta₁ s)
    (fun _ _ => Differentiable.analyticAt (by fun_prop) _) (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by simp)
    (eventually_of_mem ((o 1).mem_nhds (by simp)) right) l, riemannZeta_eq_inv_sub_mul ne]
  have := sub_ne_zero.2 ne; field_simp

include ι in
theorem RiemannForMotives.zeta (h : RiemannForMotives) {s : ℂ} (l : 0 < s.re) (z : riemannZeta s = 0) : s.re = 1 / 2 := by
  obtain ⟨S, U, power, e⟩ := exists_zeta ι
  obtain ⟨F, h⟩ := h ⊥ ℓ S ι U
  rw [ite_eq_left power] at h
  exact h.riemann s l (by simp [e F h s l fun e => riemannZeta_one_ne_zero (e ▸ z), z])

end GaussianFoundations.SlidingFunctions.Consequences
