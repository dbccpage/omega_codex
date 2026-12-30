import Gln.GaussianModel.Foundations.ArtinReciprocity.FrobeniusArtinMap
import Gln.GaussianModel.Foundations.Ideles.FiniteCompletions
import Mathlib.NumberTheory.RamificationInertia.Galois

noncomputable section
namespace SteinbergForms.Hasse
open NumberField IsDedekindDomain Ideal Filter
open GaussianFoundations.Ideles hiding ord
open scoped Pointwise
set_option linter.unusedSectionVars false

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {v : Place F} {a b : F}

def ord (v : Place F) (a : F) : ℤ := -(v.valuation F a).log

@[simp] theorem ord_zero : ord v 0 = 0 := by simp [ord]
@[simp] theorem ord_one : ord v 1 = 0 := by simp [ord]
@[simp] theorem ord_neg : ord v (-a) = ord v a := by simp [ord]
@[simp] theorem ord_inv : ord v a⁻¹ = -ord v a := by simp [ord]
@[simp] theorem ord_pow (k : ℕ) : ord v (a ^ k) = k * ord v a := by simp [ord]
@[simp] theorem ord_zpow (k : ℤ) : ord v (a ^ k) = k * ord v a := by simp [ord]
theorem ord_mul (h : a ≠ 0) (k : b ≠ 0) : ord v (a * b) = ord v a + ord v b := by simp [ord, WithZero.log_mul, h, k, add_comm]
theorem ord_div (h : a ≠ 0) (k : b ≠ 0) : ord v (a / b) = ord v a - ord v b := by rw [div_eq_mul_inv, ord_mul h (inv_ne_zero k), ord_inv]; rfl

theorem valuation_eq (h : a ≠ 0) : v.valuation F a = WithZero.exp (-ord v a) := by simp [ord, h]

theorem norm_eq (h : a ≠ 0) : ‖algebraMap F (v.adicCompletion F) a‖ = (pnorm v : ℝ) ^ (-ord v a) :=
  norm_eq_zpow ((valued_algebraMap v a).trans (valuation_eq h))

theorem norm_eq_iff (h : a ≠ 0) (k : ℤ) : ‖algebraMap F (v.adicCompletion F) a‖ = (pnorm v : ℝ) ^ k ↔ ord v a = -k := by
  rw [norm_eq h, zpow_right_inj₀ (pnorm_pos v) (one_lt_pnorm' v).ne']; omega

theorem ord_eq_of_lt (h : ‖algebraMap F (v.adicCompletion F) a - algebraMap F _ b‖ < ‖algebraMap F (v.adicCompletion F) b‖) : ord v a = ord v b := by
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne
  rw [sub_add_cancel, max_eq_right h.le] at e
  have p := (norm_nonneg _).trans_lt h
  have z : a ≠ 0 := (map_ne_zero _).1 (norm_pos_iff.1 (e ▸ p))
  rwa [norm_eq ((map_ne_zero _).1 (norm_pos_iff.1 p)), norm_eq_iff z, neg_neg] at e

theorem ord_int {a : 𝓞 F} (h : a ≠ 0) : ord v a = multiplicity v.asIdeal (span {a}) := by
  rw [ord, RingOfIntegers.coe_eq_algebraMap, v.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity h]; simp

@[simp] theorem ord_uniformiser : ord v (uniformiser v) = 1 := by
  rw [ord, RingOfIntegers.coe_eq_algebraMap, v.valuation_of_algebraMap, intValuation_uniformiser]; simp

theorem mult_mul {I J : Ideal (𝓞 F)} (i : I ≠ ⊥) (j : J ≠ ⊥) : multiplicity v.asIdeal (I * J) = multiplicity v.asIdeal I + multiplicity v.asIdeal J :=
  multiplicity_mul v.prime (.of_prime_left v.prime (mul_ne_zero i j))

theorem mult_ne {w : Place F} (h : v ≠ w) (k : ℕ) : multiplicity v.asIdeal (w.asIdeal ^ k) = 0 := multiplicity_eq_zero_of_not_dvd fun d =>
  h (HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top (le_of_dvd (v.prime.dvd_of_dvd_pow d))).symm)

theorem norm_nat_lt {N : ℕ} : ‖(N : v.adicCompletion F)‖ < 1 ↔ (N : 𝓞 F) ∈ v.asIdeal := by
  rw [← norm_int_lt_iff, RingOfIntegers.coe_eq_algebraMap, map_natCast, map_natCast]

variable (F) in
theorem finite_over {N : ℕ} (h : N ≠ 0) : {v : Place F | (N : 𝓞 F) ∈ v.asIdeal}.Finite :=
  (eventually_cofinite.1 (eventually_norm_nat F h)).subset fun _ m => (norm_nat_lt.2 m).ne

theorem not_real [IsTotallyComplex F] (φ : F →+* ℝ) : False :=
  IsTotallyComplex.complexEmbedding_not_isReal (Complex.ofRealHom.comp φ) (RingHom.ext fun _ => Complex.conj_ofReal _)

theorem absNorm_smul (τ : Gal(F/ℚ)) (I : Ideal (𝓞 F)) : (τ • I).absNorm = I.absNorm :=
  (Nat.card_congr (quotientEquiv I (τ • I) (MulSemiringAction.toRingEquiv _ _ τ) rfl).toEquiv).symm

scoped instance instMulActionAlgEquivRatPlace : MulAction Gal(F/ℚ) (Place F) where
  smul τ v := ⟨τ • v.asIdeal, inferInstance, (smul_ne_zero_iff_ne τ).2 v.ne_bot⟩
  one_smul v := HeightOneSpectrum.ext (one_smul _ v.asIdeal)
  mul_smul _ _ v := HeightOneSpectrum.ext (mul_smul _ _ v.asIdeal)

theorem asIdeal_smul (τ : Gal(F/ℚ)) : (τ • v).asIdeal = τ • v.asIdeal := rfl

@[simp] theorem nat_mem_smul {τ : Gal(F/ℚ)} {N : ℕ} : (N : 𝓞 F) ∈ (τ • v).asIdeal ↔ (N : 𝓞 F) ∈ v.asIdeal := by
  rw [asIdeal_smul, mem_pointwise_smul_iff_inv_smul_mem, ← MulSemiringAction.toRingHom_apply, map_natCast]

theorem span_smul (τ : Gal(F/ℚ)) (a : 𝓞 F) : span {τ • a} = τ • span {a} := by rw [pointwise_smul_def, map_span, Set.image_singleton]; rfl

theorem mult_smul (τ : Gal(F/ℚ)) (I : Ideal (𝓞 F)) : multiplicity (τ • v).asIdeal (τ • I) = multiplicity v.asIdeal I :=
  multiplicity_map_eq (MulSemiringAction.toRingEquiv _ (Ideal (𝓞 F)) τ)

theorem ord_smul (τ : Gal(F/ℚ)) : ord (τ • v) (τ a) = ord v a := by
  have (x : 𝓞 F) : (τ • v).valuation F (τ (algebraMap _ F x)) = v.valuation F (algebraMap _ F x) := by
    obtain rfl | z := eq_or_ne x 0
    · simp
    change (τ • v).valuation F (algebraMap _ F (τ • x)) = _
    simp only [HeightOneSpectrum.valuation_of_algebraMap]
    rw [v.intValuation_eq_exp_neg_multiplicity z, (τ • v).intValuation_eq_exp_neg_multiplicity ((smul_ne_zero_iff_ne τ).2 z), span_smul, mult_smul]
  obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (𝓞 F) a
  simp only [ord, map_div₀, this]

theorem norm_smul (τ : Gal(F/ℚ)) : ‖algebraMap F ((τ • v).adicCompletion F) (τ a)‖ = ‖algebraMap F (v.adicCompletion F) a‖ := by
  obtain rfl | z := eq_or_ne a 0
  · simp only [map_zero, norm_zero]
  rw [norm_eq z, norm_eq (by simpa), ord_smul, pnorm, asIdeal_smul, absNorm_smul]

variable (K) in
def deg (v : Place F) : ℕ := v.asIdeal.inertiaDegIn (𝓞 K)

variable (K) in
def Unramified (v : Place F) : Prop :=
  ∀ P : Ideal (𝓞 K), P.IsMaximal → P.LiesOver v.asIdeal → ∀ g : Gal(K/F), (∀ x, g • x - x ∈ P) → g = 1

theorem coe_intNorm (x : 𝓞 K) : (Algebra.intNorm (𝓞 F) (𝓞 K) x : F) = Algebra.norm F (x : K) := Algebra.algebraMap_intNorm (L := K) x

variable [IsGalois F K]

variable (F K) in
theorem exists_unramified : ∃ r : ℕ, r ≠ 0 ∧ ∀ v : Place F, (r : 𝓞 F) ∉ v.asIdeal → Unramified K v := by
  have (g : Gal(K/F)) : ∃ r : ℕ, r ≠ 0 ∧ ∀ P : Ideal (𝓞 K), (∀ x, g • x - x ∈ P) → g ≠ 1 → (r : 𝓞 K) ∈ P := by
    by_cases! h : ∀ x : 𝓞 K, g • x = x
    · exact ⟨1, one_ne_zero, fun _ _ n => (n (IsGaloisGroup.faithful (𝓞 F) (B := 𝓞 K) |>.eq_of_smul_eq_smul (by simpa using h))).elim⟩
    obtain ⟨x, n⟩ := h
    exact ⟨(span {g • x - x}).absNorm, by simpa [sub_eq_zero], fun P m _ => P.span_singleton_le_iff_mem.2 (m x) (absNorm_mem _)⟩
  choose r z m using this
  refine ⟨∏ g, r g, Finset.prod_ne_zero_iff.2 fun g _ => z g, fun v n P _ _ g h => by_contra fun e => n ?_⟩
  rw [mem_of_liesOver P, map_natCast, Nat.cast_prod]
  exact P.prod_mem (Finset.mem_univ g) (m g P h e)

theorem deg_eq (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver v.asIdeal] : deg K v = P.inertiaDeg (𝓞 F) := inertiaDegIn_eq_inertiaDeg _ P Gal(K/F)

theorem relNorm_eq (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver v.asIdeal] : relNorm (𝓞 F) P = v.asIdeal ^ deg K v := by
  rw [deg_eq P, relNorm_eq_pow_of_isMaximal P v.asIdeal]

variable (v) in
theorem mult_relNorm {I : Ideal (𝓞 K)} (h : I ≠ ⊥) : deg K v ∣ multiplicity v.asIdeal (relNorm (𝓞 F) I) ∧
    (IsCoprime (v.asIdeal.map (algebraMap _ _)) I → multiplicity v.asIdeal (relNorm (𝓞 F) I) = 0) := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (h rfl).elim
  | h₂ I u => simp [multiplicity_of_isUnit_right (u.map (relNorm (𝓞 F)))]
  | h₃ I P z p ih =>
    have m := (isPrime_of_prime p).isMaximal p.ne_zero
    obtain ⟨w, o⟩ : ∃ w : Place F, P.LiesOver w.asIdeal := ⟨⟨P.under _, inferInstance, NeZero.ne _⟩, ⟨rfl⟩⟩
    rw [map_mul, mult_mul (mt relNorm_eq_bot_iff.1 p.ne_zero) (mt relNorm_eq_bot_iff.1 z), relNorm_eq (v := w) P]
    obtain rfl | n := eq_or_ne v w
    · rw [multiplicity_pow_self_of_prime v.prime]
      exact ⟨dvd_add dvd_rfl (ih z).1, fun c => (m.ne_top ((sup_eq_right.2 (map_le_of_le_comap o.1.le)).symm.trans c.of_mul_right_left.sup_eq)).elim⟩
    · rw [mult_ne n, zero_add]; exact ⟨(ih z).1, fun c => (ih z).2 c.of_mul_right_right⟩

theorem ord_norm {x : 𝓞 K} (h : x ≠ 0) : ord v (Algebra.norm F (x : K)) = multiplicity v.asIdeal (relNorm (𝓞 F) (span {x})) := by
  rw [relNorm_singleton, ← coe_intNorm, ord_int (by simpa)]

variable (v) in
theorem deg_dvd (x : K) : (deg K v : ℤ) ∣ ord v (Algebra.norm F x) := by
  obtain ⟨x, y, m, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  obtain rfl | z := eq_or_ne x 0
  · simp
  have y0 := nonZeroDivisors.ne_zero m
  rw [div_eq_mul_inv, map_mul, Algebra.norm_inv, ord_mul (by simpa) (by simpa), ord_inv, ord_norm z, ord_norm y0]
  exact dvd_sub (mult_relNorm v (by simpa)).1.natCast (mult_relNorm v (by simpa)).1.natCast

variable (K v) in
theorem exists_ord_norm : ∃ x : K, x ≠ 0 ∧ ord v (Algebra.norm F x) = deg K v := by
  obtain ⟨P, m, o⟩ := v.asIdeal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K)
  have p : P ≠ 0 := NeZero.ne P
  obtain ⟨x, e⟩ := IsDedekindDomain.exists_sup_span_eq (le_of_dvd (dvd_mul_right P (v.asIdeal.map (algebraMap _ _))))
    (mul_ne_zero p (map_ne_bot_of_ne_bot v.ne_bot))
  obtain ⟨I, f⟩ := dvd_iff_le.2 (le_sup_right.trans e.le)
  rw [f, ← Ideal.mul_sup, mul_eq_left₀ p, one_eq_top] at e
  have i : I ≠ ⊥ := fun z => m.ne_top (top_unique (e ▸ sup_le (map_le_of_le_comap o.1.le) (z ▸ bot_le)))
  have z : x ≠ 0 := fun z => mul_ne_zero p i (f.symm.trans (by simp [z]))
  refine ⟨x, by simpa, ?_⟩
  rw [ord_norm z, f, map_mul, mult_mul (mt relNorm_eq_bot_iff.1 p) (mt relNorm_eq_bot_iff.1 i), (mult_relNorm v i).2 (isCoprime_iff_sup_eq.2 e),
    relNorm_eq (v := v) P, multiplicity_pow_self_of_prime v.prime, add_zero]

theorem exists_relNorm {t : 𝓞 F} (z : t ≠ 0) (h : ∀ v : Place F, (deg K v : ℤ) ∣ ord v t) : ∃ I : Ideal (𝓞 K), relNorm (𝓞 F) I = span {t} := by
  rw [← finprod_heightOneSpectrum_pow_multiplicity (I := span {t}) (by simpa)]
  refine finprod_induction (fun J => ∃ I : Ideal (𝓞 K), relNorm (𝓞 F) I = J) ⟨1, map_one _⟩ (fun _ _ ⟨I, i⟩ ⟨J, j⟩ => ⟨I * J, by rw [map_mul, i, j]⟩) fun v => ?_
  obtain ⟨P, _, _⟩ := v.asIdeal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K)
  obtain ⟨k, e⟩ := Int.natCast_dvd_natCast.1 (ord_int (v := v) z ▸ h v)
  exact ⟨P ^ k, by rw [map_pow, relNorm_eq (v := v) P, e, pow_mul]⟩

end SteinbergForms.Hasse
