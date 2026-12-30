import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.ThetaGroup

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
open ShtukaTheory.Abelian Matrix Complex
open AppellHumbert₂ (E Period lat Theta Principal)
open scoped Real
open LatticeAveraging

namespace Null
variable {g : ℕ} {Ω : Period g} {χ : (HomologyBasisIndex g → ℤ) → ℂ} {φ : E g → ℂ}

theorem root_mul {x y : ℂ} (hx : Root x) (hy : Root y) : Root (x * y) := by
  rcases hx with rfl | ⟨r, hr, hx⟩
  · exact .inl (zero_mul _)
  rcases hy with rfl | ⟨s, hs, hy⟩
  · exact .inl (mul_zero _)
  exact .inr ⟨r * s, mul_pos hr hs, by rw [mul_pow, pow_mul, hx, pow_mul', hy]; simp⟩

theorem root_inv {x : ℂ} (hx : Root x) : Root x⁻¹ := by
  rcases hx with rfl | ⟨r, hr, hx⟩
  · exact .inl inv_zero
  exact .inr ⟨r, hr, by rw [inv_pow, hx, inv_one]⟩

theorem root_four {x : ℂ} (hx : Root x) : Root (x ^ 4) := by
  rw [show x ^ 4 = x * x * (x * x) by ring]
  exact root_mul (root_mul hx hx) (root_mul hx hx)

theorem rat_int (Ω : Period g) (n : HomologyBasisIndex g → ℤ) : (rat Ω fun i => n i) = lat Ω n := by
  rw [rat, lat]; congr 1

theorem val_smul (k : ℕ) (c : ℂ) (f : E g → ℂ) (a : HomologyBasisIndex g → ℚ) : val Ω k (c • f) a = c * val Ω k f a := by
  rw [val, val, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem val_sum {ι : Type} [Fintype ι] (k : ℕ) (f : ι → E g → ℂ) (a : HomologyBasisIndex g → ℚ) :
    val Ω k (∑ i, f i) a = ∑ i, val Ω k (f i) a := by
  simp only [val, Finset.sum_apply, Finset.sum_mul]

theorem val_add_int (hΩ : Principal Ω) (hχ : Tors χ) (h : Theta Ω 1 χ φ) (n : HomologyBasisIndex g → ℤ) (q : HomologyBasisIndex g → ℚ) :
    ∃ ζ, Root ζ ∧ val Ω 1 φ ((fun i => (n i : ℚ)) + q) = ζ * val Ω 1 φ q := by
  obtain ⟨ζ, h0, h1, h2⟩ := (lShift g 1 Ω hΩ).2.1 φ (fun i => n i) q
  have h3 : shift 1 (lat Ω n) φ = χ n • φ := (theta_iff.1 (theta_one.1 h)).2 n
  rw [rat_int, h3, val_smul] at h2
  obtain ⟨r, hr, hχ⟩ := hχ
  exact ⟨ζ⁻¹ * χ n, root_mul (root_inv h1) (.inr ⟨r, hr, hχ n⟩), by rw [mul_assoc, h2, inv_mul_cancel_left₀ h0]⟩

theorem exists_rem {ι : Type} {N : ℕ} (hN : 0 < N) (n : ι → ℤ) :
    ∃ (t : ι → ℤ) (s : ι → Fin N), ∀ i, n i = N * t i + (s i : ℕ) := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  refine ⟨fun i => n i / N, fun i => ⟨(n i % N).toNat, ?_⟩, fun i => ?_⟩
  · have := Int.emod_lt_of_pos (n i) hN'
    omega
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hN'.ne')]
    exact (Int.mul_ediv_add_emod _ _).symm

theorem val_reduce (hΩ : Principal Ω) (hχ : Tors χ) (h : Theta Ω 1 χ φ) {N : ℕ} (hN : 0 < N) (q : HomologyBasisIndex g → ℚ)
    (hq : ∀ i, ∃ n : ℤ, q i * N = n) :
    ∃ (ζ : ℂ) (s : HomologyBasisIndex g → Fin N), Root ζ ∧ val Ω 1 φ q = ζ * val Ω 1 φ fun i => (s i : ℕ) / N := by
  choose n hn using hq
  obtain ⟨t, s, hs⟩ := exists_rem hN n
  obtain ⟨ζ, h1, h2⟩ := val_add_int hΩ hχ h t fun i => (s i : ℕ) / N
  refine ⟨ζ, s, h1, ?_⟩
  rw [← h2]
  congr 1
  funext i
  have h0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h3 := hn i
  rw [hs] at h3
  push_cast at h3
  rw [Pi.add_apply, eq_div_of_mul_eq h0 h3]
  field_simp

theorem sh_mul (w : E g) (f f' : E g → ℂ) : sh 2 w (f * f') = sh 1 w f * sh 1 w f' := by
  funext z
  rw [Pi.mul_apply, sh_apply, sh_apply, sh_apply, Pi.mul_apply, mul_mul_mul_comm, ← exp_add]
  congr 2
  push_cast; ring

theorem theta_mul {χ' : (HomologyBasisIndex g → ℤ) → ℂ} {φ' : E g → ℂ} (h : Theta Ω (((1 : ℕ) : ℂ) • 1) χ φ) (h' : Theta Ω (((1 : ℕ) : ℂ) • 1) χ' φ')
    (h1 : ∀ a, χ a * χ' a = 1) : Theta Ω (((2 : ℕ) : ℂ) • 1) 1 (φ * φ') := by
  rw [theta_iff] at h h' ⊢
  refine ⟨h.1.mul h'.1, fun a => ?_⟩
  rw [sh_mul, h.2, h'.2, smul_mul_smul_comm, h1, Pi.one_apply]

theorem exists_ne (hd : Differentiable ℂ φ) (h0 : φ ≠ 0) : ∃ w, φ w * φ (-w) ≠ 0 := by
  by_contra! H
  obtain ⟨p, hp⟩ := Function.ne_iff.1 h0
  have h1 : Differentiable ℂ fun t : ℂ => φ (t • p) := hd.comp (by fun_prop)
  have h2 : Differentiable ℂ fun t : ℂ => φ (-(t • p)) := hd.comp (by fun_prop)
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (U := Set.univ) (fun t _ => h1.analyticAt t)
    (fun t _ => h2.analyticAt t) (fun t _ => H (t • p)) isPreconnected_univ with h | h
  · exact hp (by simpa using h 1 trivial)
  · exact hp (by simpa using h (-1) trivial)

theorem exists_two (hH : HeisenbergRepresentationIrreducible) (hΩ : Principal Ω) (hχ : ∀ a, χ a ^ 2 = 1) (h0 : φ ≠ 0) (h : Theta Ω 1 χ φ) :
    ∃ a : HomologyBasisIndex g → Fin 2, val Ω 1 φ (fun i => (a i : ℕ) / (2 : ℕ)) ≠ 0 := by
  by_contra! H
  obtain ⟨w, hw⟩ := exists_ne h.diff h0
  rw [theta_one] at h
  have h1 := theta_mul h h fun a => by rw [← sq, hχ]
  have h2 := theta_mul (theta_sh h w) (theta_sh h (-w)) fun a => by
    have : B (lat Ω a) (-w) = -B (lat Ω a) w := by rw [B, B, inner_neg_right, neg_im]
    rw [mul_mul_mul_comm, ← sq, hχ, ← realExpChar_add, this, mul_neg, add_neg_cancel, realExpChar_zero, one_mul]
  have h3 : φ * φ ≠ 0 := fun h3 => h0 (funext fun z => mul_self_eq_zero.1 (congrFun h3 z))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hH g 2 Ω 1 _ _ hΩ two_pos (fun _ => one_ne_zero) h3 h1 h2)
  have h4 := congrFun hc 0
  rw [Finset.sum_apply, Finset.sum_eq_zero, Pi.mul_apply, sh_apply, sh_apply, zero_add w, zero_add (-w), mul_mul_mul_comm] at h4
  · exact mul_ne_zero (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)) hw h4.symm
  · intro a _
    change c a * sh 2 _ (φ * φ) 0 = 0
    rw [sh_mul, Pi.mul_apply, ← val_eq, H, mul_zero, mul_zero]

def halfArgumentFourthPower (φ : E g → ℂ) (z : E g) : ℂ := φ ((2 : ℝ)⁻¹ • z) ^ 4

theorem sh_halfArgumentFourthPower (φ : E g → ℂ) (w : E g) : sh 1 (w + w) (halfArgumentFourthPower φ) = halfArgumentFourthPower (sh 1 w φ) := by
  funext z
  obtain ⟨y, rfl⟩ : ∃ y, z = y + y := ⟨(2 : ℝ)⁻¹ • z, by module⟩
  have h1 : (2 : ℝ)⁻¹ • (y + y) = y := by module
  have h2 : (2 : ℝ)⁻¹ • (y + y + (w + w)) = y + w := by module
  rw [sh_apply, halfArgumentFourthPower, halfArgumentFourthPower, h1, h2, sh_apply, mul_pow, ← exp_nat_mul]
  congr 2
  simp only [inner_add_left, inner_add_right]
  push_cast; ring

theorem val_halfArgumentFourthPower (φ : E g → ℂ) (a : HomologyBasisIndex g → ℚ) : val Ω 1 (halfArgumentFourthPower φ) (a + a) = val Ω 1 φ a ^ 4 := by
  rw [val_eq, val_eq, rat_add, sh_halfArgumentFourthPower, halfArgumentFourthPower, smul_zero]

theorem halfArgumentFourthPower_diff (hd : Differentiable ℂ φ) : Differentiable ℂ (halfArgumentFourthPower φ) := by
  have h : Differentiable ℂ fun z : E g => φ ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • z) := hd.comp (by fun_prop)
  simp only [Complex.coe_smul] at h
  exact h.pow 4

theorem halfArgumentFourthPower_fixed (hχ : ∀ a, χ a ^ 2 = 1) (h : Theta Ω 1 χ φ) (a : HomologyBasisIndex g → ℤ) : sh 1 (lat Ω (a + a)) (halfArgumentFourthPower φ) = halfArgumentFourthPower φ := by
  rw [lat_add, sh_halfArgumentFourthPower, (theta_iff.1 (theta_one.1 h)).2]
  funext z
  rw [halfArgumentFourthPower, halfArgumentFourthPower, Pi.smul_apply, smul_eq_mul, mul_pow, show χ a ^ 4 = (χ a ^ 2) ^ 2 by ring, hχ, one_pow, one_mul]

theorem eq_smul (hH : HeisenbergRepresentationIrreducible) (hΩ : Principal Ω) (hχ : ∀ a, χ a ^ 2 = 1) (h0 : φ ≠ 0) (h : Theta Ω 1 χ φ)
    {χ' : (HomologyBasisIndex g → ℤ) → ℂ} {φ' : E g → ℂ} (h' : Theta Ω 1 χ' φ') (hf : ∀ a, sh 1 (lat Ω (a + a)) φ' = φ') :
    ∃ (c : ℂ) (n : HomologyBasisIndex g → ℤ), φ' = c • shift 1 (rat Ω fun i => n i / (2 : ℕ)) φ := by
  by_cases h0' : φ' = 0
  · exact ⟨0, 0, by rw [h0', zero_smul]⟩
  rw [theta_one] at h h'
  have hχ' : ∀ a, χ' a ^ 2 = 1 := fun a => by
    have h1 : B (lat Ω a) (lat Ω a) = 0 := by have := B_swap (lat Ω a) (lat Ω a); linarith
    have h2 := (theta_iff.1 h').2 (a + a)
    rw [hf] at h2
    rw [sq, semi h' h0', h1, mul_zero, realExpChar_zero, one_mul]
    exact smul_left_injective ℂ h0' (h2.symm.trans (one_smul _ _).symm)
  obtain ⟨ψ, ψ', h1, -, hψ⟩ := form hΩ
  have hne := tors_ne ⟨2, two_pos, hχ⟩
  obtain ⟨n, hn⟩ := char_eq two_pos (fun a => χ' a / χ a) (fun a b => by
    rw [div_mul_div_comm, semi h h0, semi h' h0', mul_div_mul_left _ _ (ee_ne_zero₅ _)]) (fun a => by
    rw [div_pow, hχ, hχ', div_one])
  have h2 := theta_sh h (rat Ω fun i => (ψ' *ᵥ n) i / (2 : ℕ))
  have h3 : (fun a => χ a * ee (2 * (1 : ℕ) * B (lat Ω a) (rat Ω fun i => (ψ' *ᵥ n) i / (2 : ℕ)))) = χ' := by
    funext a
    rw [rat_div, B_smul, hψ, mulVec_mulVec, h1, one_mulVec, (div_eq_iff (hne a)).1 (hn a), mul_comm, en]
    congr 2
    push_cast
    ring
  rw [h3] at h2
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
    (hH g 1 Ω χ' _ _ hΩ one_pos (tors_ne ⟨2, two_pos, hχ'⟩) (sh_ne _ _ h0) h2 h')
  refine ⟨∑ a, c a, ψ' *ᵥ n, ?_⟩
  rw [← hc, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h4 : (rat Ω fun i => ((a i : ℕ) : ℚ) / (1 : ℕ)) = 0 := by
    rw [rat, ← map_zero Ω]; congr 1; funext i; simp
  rw [h4]
  exact congrArg _ (sh_zero _ _)

theorem duplication (hHt : LHt) (hH : HeisenbergRepresentationIrreducible) (hA : LatticeQuotientAveraging) (hΩ : Principal Ω) (hχ : ∀ a, χ a ^ 2 = 1) (h0 : φ ≠ 0) (h : Theta Ω 1 χ φ)
    {b : ℝ} (hb : HasProjectiveHeightLe (fun a : HomologyBasisIndex g → Fin 4 => val Ω 1 φ fun i => (a i : ℕ) / (4 : ℕ)) b) :
    ∃ (c : (HomologyBasisIndex g → Fin 2) → ℂ) (n : (HomologyBasisIndex g → Fin 2) → HomologyBasisIndex g → ℤ), HasProjectiveHeightLe c (4 * b + Real.log (Fintype.card (HomologyBasisIndex g → Fin 2))) ∧
      ∀ q : HomologyBasisIndex g → ℚ, ∃ ζ : (HomologyBasisIndex g → Fin 2) → ℂ, (∀ m, Root (ζ m)) ∧
        val Ω 1 φ q ^ 4 = ∑ m, ζ m * c m * val Ω 1 φ ((fun i => (n m i : ℚ) / (2 : ℕ)) + (q + q)) := by
  have hT : Tors χ := ⟨2, two_pos, hχ⟩
  have hS := (lShift g 1 Ω hΩ).2.1
  obtain ⟨R, hR⟩ := exists_two hH hΩ hχ h0 h
  obtain ⟨χ', ζ, h1, h2⟩ := hA g 2 Ω 1 (halfArgumentFourthPower φ) hΩ two_pos ⟨1, one_pos, fun _ => one_pow _⟩ (halfArgumentFourthPower_diff h.diff) fun a => by
    rw [two_smul, Pi.one_apply, one_smul]; exact halfArgumentFourthPower_fixed hχ h a
  obtain ⟨ψ, -, -, -, hψ⟩ := form hΩ
  choose c n hc using fun m => eq_smul hH hΩ hχ h0 h (h1 m).2.2 fun a => by
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul]
    congr 1
    refine (sh_comm 1 _ _ _).trans ?_
    rw [halfArgumentFourthPower_fixed hχ h, hψ, Nat.cast_one, mul_one, ee_two_mul_eq_one, one_smul]
    rfl
  have hN : (((2 : ℕ) : ℂ) ^ (2 * g)) ≠ 0 := pow_ne_zero _ (by norm_num)
  refine ⟨fun m => (((2 : ℕ) : ℂ) ^ (2 * g))⁻¹ * c m, n, ?_, fun q => ?_⟩
  · let u : (HomologyBasisIndex g → Fin 2) → HomologyBasisIndex g → ℚ := fun m i => ((R i : ℕ) : ℚ) / (2 : ℕ) - (n m i : ℚ) / (2 : ℕ)
    choose ξ hξ0 hξ hξ' using fun m => hS φ (fun i => (n m i : ℚ) / (2 : ℕ)) (u m)
    have h3 := (hHt _ ((HomologyBasisIndex g → Fin 2) × (HomologyBasisIndex g → Fin 2)) _ _ ((hHt _ Unit _ _ hb).2.2.2.2.1 4)).2.2.1
      ((((2 : ℕ) : ℂ) ^ (2 * g))⁻¹ * (val Ω 1 φ fun i => (R i : ℕ) / (2 : ℕ))⁻¹)
      (fun p => (((2 : ℕ) : ℂ) ^ (2 * g))⁻¹ * ((val Ω 1 φ fun i => (R i : ℕ) / (2 : ℕ))⁻¹ * ((ξ p.1)⁻¹ *
        (ζ p.1 p.2 * val Ω 1 (shift 1 (lat Ω fun i => (p.2 i : ℕ)) (halfArgumentFourthPower φ)) (u p.1))))) fun ⟨m, a⟩ => by
        obtain ⟨ε, -, hε, hε'⟩ := hS (halfArgumentFourthPower φ) (fun i => (((a i : ℕ) : ℤ) : ℚ)) (u m)
        obtain ⟨δ, s, hδ, hδ'⟩ := val_reduce hΩ hT h four_pos (fun i => ((a i : ℕ) + u m i) / 2) fun i =>
          ⟨2 * (a i : ℕ) + (R i : ℕ) - n m i, by simp only [u]; push_cast; ring⟩
        have h4 : (fun i => (((a i : ℕ) : ℤ) : ℚ)) + u m =
            (fun i => ((a i : ℕ) + u m i) / 2) + fun i => ((a i : ℕ) + u m i) / 2 := by
          funext i; simp
        rw [rat_int, h4, val_halfArgumentFourthPower, hδ'] at hε'
        refine ⟨(ξ m)⁻¹ * ζ m a * (ε * δ ^ 4), fun _ => s,
          root_mul (root_mul (root_inv (hξ m)) ((h1 m).2.1 a)) (root_mul hε (root_four hδ)), ?_⟩
        simp only [hε', Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring
    have h4 := (hHt _ (HomologyBasisIndex g → Fin 2) _ _ h3).2.2.2.2.2.1 (HomologyBasisIndex g → Fin 2) id
    rw [show ((4 : ℕ) : ℝ) = 4 by norm_num] at h4
    convert h4 using 2 with m
    have h5 := congrArg (fun f => val Ω 1 f (u m)) (hc m)
    have h6 : (fun i => (n m i : ℚ) / (2 : ℕ)) + u m = fun i => ((R i : ℕ) : ℚ) / (2 : ℕ) := by
      funext i; simp [u]
    simp only [val_sum, val_smul, hξ', h6] at h5
    simp only [id, ← Finset.mul_sum, h5]
    have := hξ0 m
    field_simp
  · choose ξ hξ0 hξ hξ' using fun m => hS φ (fun i => (n m i : ℚ) / (2 : ℕ)) (q + q)
    refine ⟨ξ, hξ, ?_⟩
    simp only [hc] at h2
    have h5 := congrArg (fun f => val Ω 1 f (q + q)) h2
    simp only [val_sum, val_smul, hξ', val_halfArgumentFourthPower] at h5
    rw [← inv_mul_cancel_left₀ hN (val Ω 1 φ q ^ 4), ← h5, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring

end Null
open Null

theorem hNull (hHt : LHt) (hTele : TateTelescoping) (hH : HeisenbergRepresentationIrreducible) (hA : LatticeQuotientAveraging) : OrderFourThetaNullHeightBound := by
  intro g Ω χ φ b hΩ hχ h0 h hb
  have hT : Tors χ := ⟨2, two_pos, hχ⟩
  obtain ⟨c, n, hc, hd⟩ := duplication hHt hH hA hΩ hχ h0 h (b := b) (by simpa using hb)
  refine ⟨χ, φ, hT, h0, h, fun m _ a => ?_⟩
  obtain ⟨N, hN, ha⟩ : ∃ N : ℕ, 0 < N ∧ ∀ j i, ∃ z : ℤ, a j i * N = z := by
    refine ⟨∏ p : Fin m × HomologyBasisIndex g, (a p.1 p.2).den, Finset.prod_pos fun p _ => Rat.den_pos _, fun j i => ?_⟩
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun p : Fin m × HomologyBasisIndex g => (a p.1 p.2).den) (Finset.mem_univ (j, i))
    exact ⟨(a j i).num * k, by rw [hk]; push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]⟩
  have hN2 : 0 < 2 * N := by omega
  have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h1 := hTele _ _ (HomologyBasisIndex g → Fin 2) (fun s : HomologyBasisIndex g → Fin (2 * N) => val Ω 1 φ fun i => (s i : ℕ) / (2 * N : ℕ)) c 1 3 _ three_pos hc
    fun s => by
      obtain ⟨ζ, hζ, hζ'⟩ := hd fun i => (s i : ℕ) / (2 * N : ℕ)
      choose ξ t hξ hξ' using fun k => val_reduce hΩ hT h hN2 ((fun i => (n k i : ℚ) / (2 : ℕ)) +
        ((fun i => ((s i : ℕ) : ℚ) / (2 * N : ℕ)) + fun i => ((s i : ℕ) : ℚ) / (2 * N : ℕ))) fun i =>
          ⟨n k i * N + 2 * (s i : ℕ), by simp only [Pi.add_apply]; push_cast; field_simp; ring⟩
      refine ⟨fun k => ζ k * ξ k, id, fun k _ => t k, fun k => root_mul (hζ k) (hξ k), hζ'.trans ?_⟩
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hξ', Fin.prod_univ_one, id]
      ring
  have h2 : Real.log (Fintype.card (HomologyBasisIndex g → Fin 2)) ≤ 2 * g := by
    have h3 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (x := 2) two_pos; linarith
    have h4 : (Fintype.card (HomologyBasisIndex g → Fin 2) : ℝ) = 2 ^ (2 * g) := by simp [two_mul]
    rw [h4, Real.log_pow]
    push_cast
    exact mul_le_of_le_one_right (by positivity) h3
  have h3 := (hHt _ Unit _ _ hb).1
  have h4 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  refine (hHt _ _ _ _ ((hHt _ Unit _ _ h1).2.1 _ (by push_cast; linarith))).2.2.1 1 _ fun j => ?_
  obtain ⟨ζ, s, hζ, hζ'⟩ := val_reduce hΩ hT h hN2 (a j) fun i => by
    obtain ⟨z, hz⟩ := ha j i
    exact ⟨2 * z, by push_cast; rw [← hz]; ring⟩
  exact ⟨ζ, s, hζ, by rw [one_mul]; exact hζ'⟩

end AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
