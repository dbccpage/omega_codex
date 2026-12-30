import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.ThetaHeightStatements
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.ThetaNullValues
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.LatticeAveraging
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.TateTelescoping
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.HeightMachine

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.PeriodTheorem
open ShtukaTheory.Abelian Complex NumberField
open AppellHumbert₂ (E Period lat Theta Principal)
open CanonicalThetaHeight CanonicalThetaHeight.LatticeAveraging CanonicalThetaHeight.Null
open scoped Real

namespace Level
variable {g k : ℕ} {Ω : Period g} {χ : (HomologyBasisIndex g → ℤ) → ℂ} {φ : E g → ℂ}

def pw (k : ℕ) (φ : E g → ℂ) (z : E g) : ℂ := φ ((k : ℂ)⁻¹ • z) ^ k

theorem sh_pw (hk : 0 < k) (φ : E g → ℂ) (w : E g) : sh 1 (k • w) (pw k φ) = pw k (sh k w φ) := by
  have h0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  funext z
  obtain ⟨y, rfl⟩ : ∃ y, z = (k : ℂ) • y := ⟨(k : ℂ)⁻¹ • z, (smul_inv_smul₀ h0 z).symm⟩
  rw [← Nat.cast_smul_eq_nsmul ℂ, sh_apply, pw, pw, ← smul_add, inv_smul_smul₀ h0, inv_smul_smul₀ h0, sh_apply, mul_pow,
    ← exp_nat_mul]
  congr 2
  simp only [inner_smul_left, inner_smul_right, map_natCast]
  push_cast; ring

theorem val_power_eq_val_div_pow (hk : 0 < k) (φ : E g → ℂ) (a : HomologyBasisIndex g → ℚ) : val Ω 1 (pw k φ) a = val Ω k φ (fun i => a i / k) ^ k := by
  have h0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have h : rat Ω a = k • rat Ω fun i => a i / k := by
    rw [rat, rat, ← map_nsmul]
    congr 1
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul]
    push_cast
    field_simp
  rw [val_eq, val_eq, h, sh_pw hk, pw, smul_zero]

theorem ht_of_HT {ι κ : Type} [Fintype κ] {f : ι → E g → ℂ} {b : ℝ} (h : HasThetaValuesHeightLe Ω k f b) (i : κ → ι) (a : κ → HomologyBasisIndex g → ℚ) :
    HasProjectiveHeightLe (fun j => val Ω k (f (i j)) (a j)) b :=
  (lHt _ κ _ _ (h _ (i ∘ (Fintype.equivFin κ).symm) (a ∘ (Fintype.equivFin κ).symm))).2.2.1 1 _ fun j =>
    ⟨1, Fintype.equivFin κ j, .inr ⟨1, one_pos, one_pow _⟩, by simp⟩

theorem val_reduce (hΩ : Principal Ω) (h : Theta Ω ((k : ℂ) • 1) 1 φ) {N : ℕ} (hN : 0 < N) (q : HomologyBasisIndex g → ℚ)
    (hq : ∀ i, ∃ n : ℤ, q i * N = n) :
    ∃ (ζ : ℂ) (s : HomologyBasisIndex g → Fin N), Root ζ ∧ val Ω k φ q = ζ * val Ω k φ fun i => (s i : ℕ) / N := by
  choose n hn using hq
  obtain ⟨t, s, hs⟩ := exists_rem hN n
  obtain ⟨ζ, h0, h1, h2⟩ := (lShift g k Ω hΩ).2.1 φ (fun i => t i) fun i => (s i : ℕ) / N
  have h3 : shift k (lat Ω t) φ = (1 : ℂ) • φ := (theta_iff.1 h).2 t
  rw [rat_int, h3, one_smul] at h2
  refine ⟨ζ⁻¹, s, root_inv h1, ?_⟩
  rw [h2, inv_mul_cancel_left₀ h0]
  congr 1
  funext i
  have h0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h3 := hn i
  rw [hs] at h3
  push_cast at h3
  rw [Pi.add_apply, eq_div_of_mul_eq h0 h3]
  field_simp

end Level
open Level

theorem lLevel : LLevel := by
  intro g k Ω χ φ b hΩ hk hχ h0 h hb
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hd : Differentiable ℂ (pw k φ) := (h.diff.comp (differentiable_id.const_smul (k : ℂ)⁻¹)).pow k
  have hne : pw k φ ≠ 0 := fun h1 => h0 (funext fun z => by
    have h2 := congrFun h1 ((k : ℂ) • z)
    rw [pw, inv_smul_smul₀ hk0] at h2
    exact pow_eq_zero_iff hk.ne' |>.1 h2)
  obtain ⟨χ', ζ, h1, h2⟩ := lAvg g k Ω (fun a => χ a ^ k) (pw k φ) hΩ hk
    (hχ.imp fun r hr => ⟨hr.1, fun a => by rw [← pow_mul, pow_mul', hr.2, one_pow]⟩) hd fun a => by
      have h3 : lat Ω (k • a) = k • lat Ω a := by
        rw [lat, lat, ← map_nsmul]
        congr 1
        funext i
        simp
      refine (congrArg (fun w => sh 1 w (pw k φ)) h3).trans ((sh_pw hk φ _).trans ?_)
      rw [(theta_iff.1 h).2]
      funext z
      rw [pw, Pi.smul_apply, Pi.smul_apply, pw, smul_eq_mul, smul_eq_mul, mul_pow]
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h2 ▸ smul_ne_zero (pow_ne_zero _ hk0) hne)
  refine ⟨χ' m, _, (h1 m).1, hm, (h1 m).2.2, fun n _ q => ?_⟩
  have h3 := ht_of_HT hb (fun _ => ()) fun (p : Fin n × (HomologyBasisIndex g → Fin k)) i => ((((p.2 i : ℕ) : ℤ) : ℚ) + q p.1 i) / k
  have h4 := (lHt _ (Fin n × (HomologyBasisIndex g → Fin k)) _ _ ((lHt _ Unit _ _ h3).2.2.2.2.1 k)).2.2.1 1
    (fun p => ζ m p.2 * val Ω 1 (shift 1 (lat Ω fun i => (p.2 i : ℕ)) (pw k φ)) (q p.1)) fun p => by
      obtain ⟨ε, -, hε, hε'⟩ := (lShift g 1 Ω hΩ).2.1 (pw k φ) (fun i => (((p.2 i : ℕ) : ℤ) : ℚ)) (q p.1)
      rw [rat_int, val_power_eq_val_div_pow hk] at hε'
      refine ⟨ζ m p.2 * ε, fun _ => p, root_mul ((h1 m).2.1 _) hε, ?_⟩
      simp only [hε', Finset.prod_const, Finset.card_univ, Fintype.card_fin, Pi.add_apply]
      ring
  have h5 := (lHt _ (Fin n) _ _ h4).2.2.2.2.2.1 (HomologyBasisIndex g → Fin k) id
  have h6 : (Fintype.card (HomologyBasisIndex g → Fin k) : ℝ) = k ^ (2 * g) := by simp [two_mul]
  rw [h6, Real.log_pow] at h5
  simpa only [val_sum, val_smul, id, Nat.cast_mul, Nat.cast_ofNat] using h5

namespace Family

theorem exists_coeff {σ R : Type} [Fintype σ] [CommRing R] {M : ℕ} {G : MvPolynomial σ R} (h : G.IsHomogeneous M) :
    ∃ c : (Fin M → σ) → R, ∀ (f : R →+* ℂ) (y : σ → ℂ), G.eval₂ f y = ∑ s, f (c s) * ∏ j, y (s j) := by
  have h1 : G ∈ Submodule.span R (Set.range fun s : Fin M → σ => ∏ j, (MvPolynomial.X (s j) : MvPolynomial σ R)) := by
    rw [← MvPolynomial.mem_homogeneousSubmodule, ← MvPolynomial.homogeneousSubmodule_one_pow,
      MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.span_pow] at h
    refine Submodule.span_mono (fun p hp => ?_) h
    obtain ⟨u, hu, rfl⟩ := Set.mem_pow_iff_prod.1 hp
    choose s hs using hu
    exact ⟨s, Finset.prod_congr rfl fun j _ => hs j⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 h1
  refine ⟨c, fun f y => ?_⟩
  simp only [MvPolynomial.smul_eq_C_mul, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_prod, MvPolynomial.eval₂_X]

theorem ht_map {κ : Type} [Fintype κ] (e : Qbar →+* ℂ) (y : κ → Qbar) : HasProjectiveHeightLe (fun i => e (y i)) (∑ i, absLogHeight₁ (y i)) := by
  have h (a : Qbar) : e a ∈ AlgebraicComplexNumbers :=
    mem_algebraicClosure_iff'.2 ((Algebra.IsIntegral.isIntegral (R := ℚ) a).map e.toRatAlgHom)
  refine (ht_iff _ _).2 ⟨1, fun i => ⟨e (y i), h _⟩, fun i => (one_mul _).symm, ?_⟩
  refine ((absLogHeight_le_affineLogHeight _).trans (affineLogHeight_le_sum _)).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [← absLogHeight₁_coe, absLogHeight₁_map]

theorem height_aeval_le {σ : Type} [Fintype σ] (p : MvPolynomial σ ℚ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : σ → Qbar, absLogHeight₁ (MvPolynomial.aeval x p) ≤ C * height x := by
  obtain ⟨C, hC⟩ := height_eval_le (p.map (algebraMap ℚ Qbar))
  refine ⟨|C|, abs_nonneg _, fun x => ?_⟩
  have h := hC x
  rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (zero_le_one.trans (CanonicalThetaHeight.one_le_height x)))

theorem th_mono {g : ℕ} {Ω : Period g} {b b' : ℝ} (h : CanonicalThetaHeightLE Ω b) (hb : b ≤ b') : CanonicalThetaHeightLE Ω b' := by
  obtain ⟨χ, φ, h1, h2, h3, h4⟩ := h
  exact ⟨χ, φ, h1, h2, h3, fun m i a => (lHt _ Unit _ _ (h4 m i a)).2.1 _ hb⟩

theorem theta_six {g : ℕ} {Ω : Period g} {φ : E g → ℂ} (h : IsTheta Ω 1 1 φ) : Theta Ω (((6 : ℕ) : ℂ) • 1) 1 φ := by
  refine theta_iff.2 ⟨h.differentiable, fun a => funext fun z => ?_⟩
  have h1 := h.shift a z
  have h2 : (inner ℂ (lat Ω a) (lat Ω a) : ℂ) = (‖lat Ω a‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
  simp only [Nat.cast_one, one_mul] at h1
  change φ (z + lat Ω a) = exp (6 * π * inner ℂ (lat Ω a) z + 3 * π * ‖lat Ω a‖ ^ 2) * φ z at h1
  rw [sh_apply, h1, h2, ← mul_assoc, ← exp_add, Pi.one_apply, one_smul]
  convert one_mul (φ z)
  rw [← exp_zero]
  congr 1
  push_cast; ring

theorem double {g k M : ℕ} {Ω : Period g} {σ : Type} [Fintype σ] (hΩ : Principal Ω) {θ : σ → E g → ℂ}
    (h : ∀ i, Theta Ω ((k : ℂ) • 1) 1 (θ i)) {c : σ × σ × (Fin M → σ) → ℂ} {b : ℝ} (hc : HasProjectiveHeightLe c b)
    (hd : ∀ i z, θ i z ^ (M + 4) = ∑ l, (∑ s, c (i, l, s) * ∏ j, θ (s j) z) * θ l (2 • z)) :
    HasThetaValuesHeightLe Ω k θ ((b + Real.log (Fintype.card (σ × (Fin M → σ)))) / (3 : ℕ)) := by
  have hv (i) (q : HomologyBasisIndex g → ℚ) : val Ω k (θ i) q ^ (M + 1 + 3) =
      ∑ p : σ × (Fin M → σ), c (i, p) * (val Ω k (θ p.1) (q + q) * ∏ j, val Ω k (θ (p.2 j)) q) := by
    have h1 : Real.exp (-(π * k * ‖2 • rat Ω q‖ ^ 2 / 2)) = Real.exp (-(π * k * ‖rat Ω q‖ ^ 2 / 2)) ^ 4 := by
      rw [← Real.exp_nat_mul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul]
      congr 1
      norm_num
      ring
    simp only [val, rat_add, ← two_nsmul (rat Ω q), h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ofReal_pow]
    rw [mul_pow, add_assoc M 1 3, hd, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  intro m i a
  obtain ⟨N, hN, ha⟩ : ∃ N : ℕ, 0 < N ∧ ∀ j i, ∃ z : ℤ, a j i * N = z := by
    refine ⟨∏ p : Fin m × HomologyBasisIndex g, (a p.1 p.2).den, Finset.prod_pos fun p _ => Rat.den_pos _, fun j i => ?_⟩
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun p : Fin m × HomologyBasisIndex g => (a p.1 p.2).den) (Finset.mem_univ (j, i))
    exact ⟨(a j i).num * k, by rw [hk]; push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]⟩
  have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h1 := lTele _ _ (σ × (Fin M → σ)) (fun p : σ × (HomologyBasisIndex g → Fin N) => val Ω k (θ p.1) fun i => (p.2 i : ℕ) / N) c (M + 1) 3 _
    three_pos hc fun p => by
      choose ξ t hξ hξ' using fun l => Level.val_reduce hΩ (h l) hN
        ((fun i => ((p.2 i : ℕ) : ℚ) / N) + fun i => ((p.2 i : ℕ) : ℚ) / N) fun i =>
          ⟨2 * (p.2 i : ℕ), by simp only [Pi.add_apply]; push_cast; field_simp; ring⟩
      refine ⟨fun u => ξ u.1, fun u => (p.1, u), fun u => Fin.cons (u.1, t u.1) fun j => (u.2 j, p.2), fun u => hξ _,
        (hv _ _).trans (Finset.sum_congr rfl fun u _ => ?_)⟩
      simp only [hξ', Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
  refine (lHt _ _ _ _ h1).2.2.1 1 _ fun j => ?_
  obtain ⟨ζ, s, hζ, hζ'⟩ := Level.val_reduce hΩ (h (i j)) hN (a j) (ha j)
  exact ⟨ζ, (i j, s), hζ, by rw [one_mul]; exact hζ'⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} {X : Family ℓ g}

theorem patch {P : Patch X} (S : P.Standard) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Fin X.m → Qbar) (e : Qbar →+* ℂ), P.In x →
    Principal (X.period (e ∘ x)) → CanonicalThetaHeightLE (X.period (e ∘ x)) (C * height x) := by
  obtain ⟨M, Q, G, -, hG, hT⟩ := S.analytic
  choose c hc using fun i l => exists_coeff (hG i l)
  choose C hC0 hC using fun p : _ × _ × _ => height_aeval_le (c p.1 p.2.1 p.2.2)
  obtain ⟨D, hD0, hD⟩ := height_aeval_le P.f
  set L := Real.log (Fintype.card (Option (Fin (P.r + 1)) × (Fin M → Option (Fin (P.r + 1))))) with hL
  have hL0 : 0 ≤ L := Real.log_natCast_nonneg _
  have h6 : 0 ≤ 2 * g * Real.log (6 : ℕ) := mul_nonneg (by positivity) (Real.log_natCast_nonneg _)
  have hs : 0 ≤ ∑ p, C p := Finset.sum_nonneg fun p _ => hC0 p
  refine ⟨2 * ((∑ p, C p) * (D + 1)) + (2 * L + 2 * g * Real.log (6 : ℕ)), by positivity, fun x e hx hΩ => ?_⟩
  obtain ⟨T, hT⟩ := hT x e hx
  have h1 := double hΩ (fun i => theta_six (T.isTheta i)) (ht_map e fun p => P.ev x (c p.1 p.2.1 p.2.2)) fun i z => by
    have h2 := (hT i z).2
    simp only [hc] at h2
    exact h2
  have h2 := lLevel g 6 _ 1 (T.θ none) _ hΩ (by norm_num) ⟨1, one_pos, fun _ => one_pow _⟩
    (fun h => one_ne_zero (T.θ_zero.symm.trans (congrFun h 0))) (theta_six (T.isTheta none)) fun m _ a => h1 m (fun _ => none) a
  have h3 : height (P.coord x) ≤ (D + 1) * height x := by
    have h4 := hD x
    have h5 : height (P.coord x) = absLogHeight₁ (MvPolynomial.aeval x P.f)⁻¹ + height x := by
      rw [height, height, Fintype.sum_option, add_left_comm]
      rfl
    rw [h5, absLogHeight₁_inv]
    linarith
  have h4 : ∑ p : _ × _ × _, absLogHeight₁ (P.ev x (c p.1 p.2.1 p.2.2)) ≤ (∑ p, C p) * ((D + 1) * height x) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 hs)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun p _ => hC p _
  have h5 := le_mul_of_one_le_right (add_nonneg (mul_nonneg zero_le_two hL0) h6) (CanonicalThetaHeight.one_le_height x)
  refine th_mono h2 ?_
  rw [← hL]
  push_cast at h5 ⊢
  linarith

theorem cover (h : X.HasCurves) : ∃ (n : ℕ) (P : Fin n → Patch X), (∀ k, (P k).Standard) ∧ ∀ x, X.IsPointOfBase x → ∃ k, (P k).In x := by
  obtain ⟨u, hu, v, hv, h1⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 h)
  obtain ⟨n, c, f, rfl⟩ := Submodule.mem_span_set'.1 hv
  choose P S hP using fun k => (f k).2
  refine ⟨n, P, S, fun x hx => ?_⟩
  have h2 := congrArg (MvPolynomial.aeval x) h1
  rw [map_add, hx u hu, zero_add, map_one, map_sum] at h2
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h2 ▸ one_ne_zero)
  rw [smul_eq_mul, map_mul, ← hP] at hk
  exact ⟨k, hx, right_ne_zero_of_mul hk⟩

end Family

theorem hFamily : HFamily := by
  intro ℓ _ g X h hp
  obtain ⟨n, P, S, hP⟩ := Family.cover h
  choose C hC0 hC using fun k => Family.patch (S k)
  refine ⟨∑ k, C k, fun x e hx => ?_⟩
  obtain ⟨k, hk⟩ := hP x hx
  have on : X.IsPointOfBase (e ∘ x) := fun f hf => by
    have := congrArg e (hx f hf)
    rw [map_zero] at this
    rw [← this]
    exact (DFunLike.congr_fun (MvPolynomial.comp_aeval x e.toRatAlgHom) f).symm
  exact Family.th_mono (hC k x e hk (hp _ on)) (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun k _ => hC0 k) (Finset.mem_univ k)) (zero_le_one.trans (CanonicalThetaHeight.one_le_height x)))

end AbelianMotives.ClassicalResults₂.PeriodTheorem
