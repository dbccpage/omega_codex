import Gln.GaussianModel.MaassForms.TwoLegs.Ideles.Defs

noncomputable section
namespace Maass.Legs.AutomorphicFormDictionary
open GaussianFoundations Line Adelic NumberField NumberField.mixedEmbedding Matrix Filter Topology
open GaussianFoundations.Ideles (Place Idele Adele arch withArch pnorm inorm)
variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [NormedField E] {Q : Quadratic ℓ E} {F : Type} [Field F] [NumberField F] (D : AutomorphicFormDictionary Q F)

section
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {z : A}

variable (K) in
def combine (z : A) : (Fin 2 → K) →ₗ[K] A where
  toFun a := algebraMap K A (a 0) - z * algebraMap K A (a 1)
  map_add' a b := by simp; ring
  map_smul' c a := by simp [Algebra.smul_def]; ring

theorem combine_mul (h : z ^ 2 = Q.tr * z - Q.nm) (a b) : combine K z (times Q a *ᵥ b) = combine K z a * combine K z b := by
  rw [times_mulVec]; simp [combine]; linear_combination -algebraMap K A (a 1) * algebraMap K A (b 1) * h

theorem combine_conj (h : z ^ 2 = Q.tr * z - Q.nm) (a) : combine K z a * combine K z ![a 0 - Q.tr * a 1, -a 1] = algebraMap K A (times Q a).det := by
  rw [det_times]; simp [combine]; linear_combination -algebraMap K A (a 1) ^ 2 * h

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem det_pos (h : Q.tr ^ 2 < 4 * Q.nm) {a : Fin 2 → K} (n : a ≠ 0) : 0 < (times Q a).det := by
  have h : (Q.tr : K) ^ 2 < 4 * Q.nm := mod_cast h
  rw [det_times]
  by_cases e : a 1 = 0
  · have : a 0 ≠ 0 := fun k => n (funext (Fin.forall_fin_two.2 ⟨k, e⟩))
    simp only [e]; nlinarith [sq_pos_of_ne_zero this]
  · nlinarith [sq_nonneg (2 * a 0 - Q.tr * a 1), mul_pos (sub_pos.2 h) (sq_pos_of_ne_zero e)]

theorem bijective_combine [Nontrivial A] (i : Q.tr ^ 2 < 4 * Q.nm) (h : z ^ 2 = Q.tr * z - Q.nm) (d : Module.finrank K A = 2) :
    Function.Bijective (combine K z) := by
  have : FiniteDimensional K A := .of_finrank_eq_succ d
  have : Function.Injective (combine K z) := (injective_iff_map_eq_zero _).2 fun a e => by_contra fun n =>
    (det_pos i n).ne' ((algebraMap K A).injective (by rw [← combine_conj h, e]; simp))
  exact ⟨this, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [d])).1 this⟩
end

def num : (Fin 2 → ℚ) ≃ₗ[ℚ] F := .ofBijective _ (bijective_combine D.imaginary D.root D.finrank)

theorem num_apply (a) : D.num a = a 0 - D.z * a 1 := by simp [num, combine]
theorem num_mul (a b) : D.num (times Q a *ᵥ b) = D.num a * D.num b := combine_mul D.root a b
@[simp] theorem num_rat (q : ℚ) : D.num ![q, 0] = q := by simp [num_apply]
theorem num_conj (a) : D.num a * D.num ![a 0 - Q.tr * a 1, -a 1] = (times Q a).det := (combine_conj D.root a).trans (eq_ratCast ..)

theorem mixed_root : mixedEmbedding F D.z ^ 2 = Q.tr * mixedEmbedding F D.z - Q.nm := by rw [← map_pow, D.root]; simp

def real : mixedSpace F ≃L[ℝ] (Fin 2 → ℝ) :=
  (LinearEquiv.ofBijective _ (bijective_combine (K := ℝ) D.imaginary D.mixed_root ((mixedEmbedding.finrank F).trans D.finrank))).symm.toContinuousLinearEquiv

theorem real_symm (a) : D.real.symm a = algebraMap ℝ _ (a 0) - mixedEmbedding F D.z * algebraMap ℝ _ (a 1) := rfl

@[simp] theorem real_num (a) : D.real (mixedEmbedding F (D.num a)) = fun i => (a i : ℝ) := by
  have (q : ℚ) : mixedEmbedding F q = algebraMap ℝ _ (q : ℝ) := by ext <;> simp
  rw [← D.real.eq_symm_apply, real_symm, num_apply, map_sub, map_mul, this, this]

@[simp] theorem real_algebraMap (r : ℝ) : D.real (algebraMap ℝ _ r) = ![r, 0] := by rw [← D.real.eq_symm_apply, real_symm]; simp [-Prod.algebraMap_apply]

theorem real_mul (x y) : D.real (x * y) = times Q (D.real x) *ᵥ D.real y := by
  rw [← D.real.eq_symm_apply]
  exact ((combine_mul D.mixed_root _ _).trans (congrArg₂ _ (D.real.symm_apply_apply x) (D.real.symm_apply_apply y))).symm

include D in
theorem isTotallyComplex : IsTotallyComplex F := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.1 fun h => by
  have e := congrArg (InfinitePlace.embedding_of_isReal h) D.root
  have i : (Q.tr : ℝ) ^ 2 < 4 * Q.nm := mod_cast D.imaginary
  simp only [map_pow, map_sub, map_mul, map_intCast] at e
  nlinarith [sq_nonneg (2 * InfinitePlace.embedding_of_isReal h D.z - Q.tr)]⟩

theorem isIntegral_z : IsIntegral ℤ D.z := open Polynomial in ⟨X ^ 2 - C Q.tr * X + C Q.nm, by monicity!, by simp [-eq_intCast, D.root]⟩

variable {v : Place F} {p : ℕ}

variable (v) in
theorem exists_under : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 F) ∈ v.asIdeal := by
  have (n : ℕ) : n ≠ 0 → (n : 𝓞 F) ∈ v.asIdeal → ∃ p : ℕ, p.Prime ∧ (p : 𝓞 F) ∈ v.asIdeal := by
    induction n using induction_on_primes with
    | zero => simp
    | one => exact fun _ h => absurd (by simpa using h) v.isPrime.one_notMem
    | prime_mul p a h ih => exact fun n m => (v.isPrime.mem_or_mem (Nat.cast_mul (α := 𝓞 F) p a ▸ m)).elim (⟨p, h, ·⟩) (ih (right_ne_zero_of_mul n))
  exact this _ (Ideles.one_lt_pnorm v).ne_bot (Ideal.absNorm_mem _)

theorem natCast_mem_iff : (p : 𝓞 F) ∈ v.asIdeal ↔ ‖(p : v.adicCompletion F)‖ < 1 := by simp [← Ideles.norm_int_lt_iff]

theorem norm_coprime (h : (p : 𝓞 F) ∈ v.asIdeal) {n : ℕ} (c : p.Coprime n) : ‖(n : v.adicCompletion F)‖ = 1 :=
  (Ideles.norm_nat_le v n).eq_of_not_lt fun k => by
    obtain ⟨a, b, e⟩ := c.cast (R := 𝓞 F)
    exact v.isPrime.one_notMem (e ▸ add_mem (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ (natCast_mem_iff.2 k)))

theorem under_unique {q : ℕ} (a : p.Prime) (b : q.Prime) (h : (p : 𝓞 F) ∈ v.asIdeal) (k : (q : 𝓞 F) ∈ v.asIdeal) : p = q :=
  by_contra fun n => (natCast_mem_iff.1 k).ne (norm_coprime h ((Nat.coprime_primes a b).2 n))

theorem exists_exponent [P : Fact p.Prime] (h : (p : 𝓞 F) ∈ v.asIdeal) : ∃ e : ℝ, 0 < e ∧ ∀ q : ℚ, ‖(q : v.adicCompletion F)‖ = ‖(q : ℚ_[p])‖ ^ e := by
  have a : 0 < ‖(p : v.adicCompletion F)‖ := norm_pos_iff.2 (mod_cast P.1.ne_zero)
  have b : 0 < ‖(p : ℚ_[p])‖ := norm_pos_iff.2 (mod_cast P.1.ne_zero)
  have c := Real.rpow_logb b Padic.norm_p_lt_one.ne a
  refine ⟨_, Real.logb_pos_of_base_lt_one b Padic.norm_p_lt_one a (natCast_mem_iff.1 h), fun q => ?_⟩
  generalize Real.logb _ _ = e at c
  have (n : ℕ) : n ≠ 0 → ‖(n : v.adicCompletion F)‖ = ‖(n : ℚ_[p])‖ ^ e := by
    induction n using induction_on_primes with
    | zero => simp
    | one => simp
    | prime_mul r a k ih =>
      intro n
      rw [Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul, Real.mul_rpow (_root_.norm_nonneg _) (_root_.norm_nonneg _), ih (right_ne_zero_of_mul n)]
      obtain rfl | d := eq_or_ne p r
      · rw [c]
      · have d := (Nat.coprime_primes P.1 k).2 d
        rw [norm_coprime h d, Padic.norm_natCast_eq_one_iff.2 d, Real.one_rpow]
  obtain rfl | n := eq_or_ne q 0
  · have : e ≠ 0 := by rintro rfl; exact (natCast_mem_iff.1 h).ne (by simpa using c.symm)
    simp [this]
  rw [Rat.cast_def, Rat.cast_def, norm_div, norm_div, Real.div_rpow (_root_.norm_nonneg _) (_root_.norm_nonneg _), this _ q.den_nz, ← norm_natAbs,
    ← norm_natAbs, this _ (by simpa)]

theorem norm_rat_le_iff [Fact p.Prime] (h : (p : 𝓞 F) ∈ v.asIdeal) {q r : ℚ} :
    ‖(q : v.adicCompletion F)‖ ≤ ‖(r : v.adicCompletion F)‖ ↔ ‖(q : ℚ_[p])‖ ≤ ‖(r : ℚ_[p])‖ := by
  obtain ⟨e, a, b⟩ := exists_exponent h
  rw [b, b, Real.rpow_le_rpow_iff (_root_.norm_nonneg _) (_root_.norm_nonneg _) a]

theorem norm_num_le [Fact p.Prime] (h : (p : 𝓞 F) ∈ v.asIdeal) {a} {r : ℚ} (k : ∀ i, ‖((a i : ℚ) : ℚ_[p])‖ ≤ ‖(r : ℚ_[p])‖) :
    ‖algebraMap F (v.adicCompletion F) (D.num a)‖ ≤ ‖(r : v.adicCompletion F)‖ := by
  simp only [← norm_rat_le_iff h] at k
  rw [num_apply, map_sub, map_mul, map_ratCast, map_ratCast]
  exact (Ideles.norm_sub_le_max ..).trans (max_le (k 0) (by simpa only [one_mul] using norm_mul_le_of_le (Ideles.isIntegral_iff.1 D.isIntegral_z v) (k 1)))

theorem max_norm_add (x y : ℚ_[ℓ]) (n : ℤ) : max ‖x + n * y‖ ‖y‖ = max ‖x‖ ‖y‖ := by
  have k (x : ℚ_[ℓ]) (n : ℤ) : max ‖x + n * y‖ ‖y‖ ≤ max ‖x‖ ‖y‖ := max_le ((Padic.nonarchimedean _ _).trans
    (max_le_max le_rfl (by simpa only [one_mul] using norm_mul_le_of_le (Padic.norm_int_le_one n) le_rfl))) (le_max_right ..)
  exact (k x n).antisymm (by simpa only [Int.cast_neg, neg_mul, add_neg_cancel_right] using k (x + n * y) (-n))

variable (Q) in
theorem norm_det (a : Fin 2 → ℚ) : ‖((times Q a).det : ℚ_[ℓ])‖ = max ‖(a 0 : ℚ_[ℓ])‖ ‖(a 1 : ℚ_[ℓ])‖ ^ 2 := by
  have r (q : ℚ) : ‖(q : E)‖ = ‖(q : ℚ_[ℓ])‖ := by
    simpa only [Rat.cast_zero, mul_zero, sub_zero, norm_zero, max_eq_left (_root_.norm_nonneg _)] using Q.norm_eq q 0
  have : CharZero E := charZero_of_inj_zero fun n h => by simpa [h, eq_comm] using r n
  have e : ((times Q a).det : E) = (a 0 - Q.z * a 1) * ((a 0 - Q.tr * a 1 : ℚ) - Q.z * (-a 1 : ℚ)) := by
    rw [det_times]; push_cast; linear_combination (a 1 : E) ^ 2 * Q.root
  rw [← r, e, norm_mul, Q.norm_eq, Q.norm_eq, sq]
  congr 1; push_cast
  simpa only [norm_neg, mul_neg, sub_eq_add_neg] using max_norm_add (a 0 : ℚ_[ℓ]) (-a 1) Q.tr

theorem norm_num_eq (h : (ℓ : 𝓞 F) ∈ v.asIdeal) {a : Fin 2 → ℚ} {r : ℚ} (k : max ‖(a 0 : ℚ_[ℓ])‖ ‖(a 1 : ℚ_[ℓ])‖ = ‖(r : ℚ_[ℓ])‖) :
    ‖algebraMap F (v.adicCompletion F) (D.num a)‖ = ‖(r : v.adicCompletion F)‖ := by
  have d : ‖((times Q a).det : ℚ_[ℓ])‖ = ‖((r ^ 2 : ℚ) : ℚ_[ℓ])‖ := by rw [norm_det, k, Rat.cast_pow, norm_pow]
  have l (b) (e : (times Q b).det = (times Q a).det) := D.norm_num_le h (a := b) (r := r) <| by
    rw [← e, norm_det, Rat.cast_pow, norm_pow, sq_eq_sq₀ (by positivity) (by positivity)] at d
    exact Fin.forall_fin_two.2 (max_le_iff.1 d.le)
  have x := l a rfl
  have y := l ![a 0 - Q.tr * a 1, -a 1] (by simp [det_times]; ring)
  have z := (norm_rat_le_iff h).2 d.ge
  rw [← map_ratCast (algebraMap F _) (det _), ← D.num_conj, map_mul, norm_mul, Rat.cast_pow, norm_pow] at z
  have := _root_.norm_nonneg (algebraMap F (v.adicCompletion F) (D.num a))
  exact x.eq_of_not_lt fun n => by nlinarith [mul_le_mul_of_nonneg_left y this]

variable (F) in
theorem exists_over (h : p.Prime) : ∃ v : Place F, (p : 𝓞 F) ∈ v.asIdeal := by
  obtain ⟨I, m, l⟩ := Ideal.exists_le_maximal (Ideal.span {(p : 𝓞 F)}) fun e => by
    have := Ideal.absNorm_eq_one_iff.2 e
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ _), Algebra.norm_algebraMap] at this
    simp [Int.natAbs_pow, h.ne_one, Module.finrank_pos.ne'] at this
  have l := l (Ideal.mem_span_singleton_self _)
  exact ⟨⟨I, m.isPrime, by rintro rfl; simp [h.ne_zero] at l⟩, l⟩

def place (_ : AutomorphicFormDictionary Q F) : Place F := (exists_over F (Fact.out : ℓ.Prime)).choose

theorem place_mem : (ℓ : 𝓞 F) ∈ D.place.asIdeal := (exists_over F (Fact.out : ℓ.Prime)).choose_spec

include D in
theorem exists_order {x : F} (n : x ≠ 0) : ∃ m : ℤ, ∀ v : Place F, (ℓ : 𝓞 F) ∈ v.asIdeal → ‖algebraMap F (v.adicCompletion F) x‖ = ‖(ℓ : v.adicCompletion F)‖ ^ m := by
  obtain ⟨a, rfl⟩ := D.num.surjective x
  obtain ⟨r, e⟩ : ∃ r : ℚ, max ‖(a 0 : ℚ_[ℓ])‖ ‖(a 1 : ℚ_[ℓ])‖ = ‖(r : ℚ_[ℓ])‖ := (max_choice ..).elim (⟨_, ·⟩) (⟨_, ·⟩)
  obtain ⟨m, k⟩ := Padic.padicNormE.image (q := (r : ℚ_[ℓ])) fun h => n (by simpa [Rat.cast_eq_zero.1 h] using D.norm_num_eq D.place_mem e)
  exact ⟨m, fun v h => by rw [D.norm_num_eq h (r := ℓ ^ m) (by rw [e, k]; simp)]; simp⟩

theorem mem_place : (ℓ : 𝓞 F) ∈ v.asIdeal ↔ v = D.place := by
  refine ⟨fun h => IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x => ?_), fun h => h ▸ D.place_mem⟩
  obtain rfl | n := eq_or_ne x 0
  · simp
  obtain ⟨m, e⟩ := D.exists_order (x := x) (mod_cast n)
  have (v : Place F) (h : (ℓ : 𝓞 F) ∈ v.asIdeal) : x ∈ v.asIdeal ↔ 0 < m := by
    rw [← Ideles.norm_int_lt_iff, e v h, zpow_lt_one_iff_right_of_lt_one₀ (norm_pos_iff.2 (NeZero.ne _)) (natCast_mem_iff.1 h)]
  rw [this v h, this _ D.place_mem]

theorem exists_away (h : v ≠ D.place) : ∃ p : Away ℓ, (p.1 : 𝓞 F) ∈ v.asIdeal :=
  let ⟨p, a, b⟩ := exists_under v; ⟨⟨p, a, fun e => h (D.mem_place.1 (e ▸ b))⟩, b⟩

theorem ne_place {p : Away ℓ} (h : (p.1 : 𝓞 F) ∈ v.asIdeal) : v ≠ D.place := fun e => p.2.2 (under_unique p.2.1 Fact.out h (D.mem_place.2 e))

theorem norm_ell_ne (h : v ≠ D.place) : ‖(ℓ : v.adicCompletion F)‖ = 1 := (Ideles.norm_nat_le v ℓ).eq_of_not_lt (by rwa [← natCast_mem_iff, D.mem_place])

theorem norm_ell : ‖(ℓ : D.place.adicCompletion F)‖ = ((ℓ : ℝ) ^ 2)⁻¹ := by
  have := Ideles.inorm_diag (.mk0 (ℓ : F) (NeZero.ne _))
  rw [Ideles.inorm_eq, Ideles.diag_val, Ideles.arch_algebraMap, norm_eq_norm, finprod_eq_single _ D.place fun v h => by simpa using D.norm_ell_ne h,
    Units.val_mk0, map_natCast (algebraMap F _), ← map_natCast (algebraMap ℚ F), Algebra.norm_algebraMap, D.finrank] at this
  exact eq_inv_of_mul_eq_one_right (by simpa using this)

theorem norm_place (a) : ‖algebraMap F (D.place.adicCompletion F) (D.num a)‖ = max ‖(a 0 : ℚ_[ℓ])‖ ‖(a 1 : ℚ_[ℓ])‖ ^ 2 := by
  obtain ⟨r, e⟩ : ∃ r : ℚ, max ‖(a 0 : ℚ_[ℓ])‖ ‖(a 1 : ℚ_[ℓ])‖ = ‖(r : ℚ_[ℓ])‖ := (max_choice ..).elim (⟨_, ·⟩) (⟨_, ·⟩)
  obtain rfl | n := eq_or_ne r 0
  · rw [D.norm_num_eq D.place_mem e, e]; simp
  obtain ⟨m, k⟩ := Padic.padicNormE.image (q := (r : ℚ_[ℓ])) (mod_cast n)
  rw [D.norm_num_eq D.place_mem (r := ℓ ^ m) (by rw [e, k]; simp), e, k, Rat.cast_zpow, Rat.cast_natCast, norm_zpow, norm_ell, _root_.inv_zpow',
    ← zpow_natCast, zpow_comm, zpow_natCast, Rat.cast_zpow, Rat.cast_natCast]

end Maass.Legs.AutomorphicFormDictionary
