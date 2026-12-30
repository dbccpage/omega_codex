import Gln.GaussianModel.Foundations.Hecke.LFunctions.PrimePowers

noncomputable section
namespace RankTwoForms.Lattices.PrimeSums
open NumberField IsDedekindDomain Finset Real Module GaussianFoundations.HeckeCharacters₂
open ArithmeticFunction (vonMangoldt)
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {R ρ : ℝ} {a c : 𝓞 K} {I : Ideal (𝓞 K)}
local notation "n" => finrank ℚ K

irreducible_def frame : Basis (Fin n) ℤ (𝓞 K) := finBasisOfFinrankEq _ _ (RingOfIntegers.rank K)
def len (a : 𝓞 K) : ℝ := ‖frame.equivFun a‖
theorem len_nonneg (a : 𝓞 K) : 0 ≤ len a := norm_nonneg _
theorem len_add (a b : 𝓞 K) : len (a + b) ≤ len a + len b := by simp only [len, map_add, norm_add_le]
theorem len_sub (a b : 𝓞 K) : len (a - b) ≤ len a + len b := by simp only [len, map_sub, norm_sub_le]
local instance instNeZeroNatFinrankRat : NeZero n := ⟨finrank_pos.ne'⟩

theorem norm_le {E : Type} [SeminormedAddCommGroup E] (f : 𝓞 K →+ E) (a) : ‖f a‖ ≤ len a * ∑ i, ‖f (frame i)‖ := by
  conv_lhs => rw [← frame.sum_equivFun a]
  rw [map_sum, mul_sum]
  exact norm_sum_le_of_le _ fun i _ => by grw [map_zsmul, norm_zsmul_le, norm_le_pi_norm _ i, len]

def cube (c : 𝓞 K) (R : ℝ) : Finset (𝓞 K) := (Fintype.piFinset fun _ => Icc (-⌊R⌋) ⌊R⌋).map ((Equiv.subRight c).trans frame.equivFun.toEquiv).symm.toEmbedding
theorem mem_cube : a ∈ cube c R ↔ len (a - c) ≤ R := by
  simp only [cube, mem_map_equiv, Fintype.mem_piFinset, mem_Icc, ← abs_le]; simp only [Int.le_floor, len, pi_norm_le_iff_of_nonempty, Int.cast_abs]; rfl
theorem card_cube (c : 𝓞 K) (R) : #(cube c R) = max (2 * ⌊R⌋ + 1 : ℝ) 0 ^ n := by
  simp only [cube, card_map, Fintype.card_piFinset_const, Int.card_Icc, Nat.cast_pow]
  rw [← Int.cast_natCast, Int.toNat_eq_max]; push_cast; ring_nf

variable (K) in
theorem exists_reduce : ∃ C ≥ 0, ∀ b : 𝓞 K, b ≠ 0 → ∀ a, ∃ q, len (a - b * q) ≤ C * len b := by
  let m (b : 𝓞 K) := frame.equivFun.toAddMonoidHom.comp (.mulLeft b)
  refine ⟨∑ i, ∑ j, ‖m (frame i) (frame j)‖, by positivity, fun b z a => ?_⟩
  obtain ⟨M, p, c, e⟩ : ∃ M : ℕ, 0 < M ∧ b ∣ M := ⟨_, Nat.pos_of_ne_zero (by simpa), Ideal.mem_span_singleton.1 (Ideal.absNorm_mem _)⟩
  let q := frame.equivFun.symm fun i => frame.equivFun (a * c) i / M
  have l : len (a * c - M • q) ≤ M := (pi_norm_le_iff_of_nonempty _).2 fun i => by
    simp only [q, map_sub, map_nsmul, LinearEquiv.apply_symm_apply]
    rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, ← Int.emod_def, Int.norm_eq_abs, abs_of_nonneg (mod_cast Int.emod_nonneg _ (by omega))]
    exact_mod_cast (Int.emod_lt_of_pos _ (by omega : (0 : ℤ) < M)).le
  have : len (b * (a * c - M • q)) ≤ _ := norm_le (m b) _
  have k i : ‖m b (frame i)‖ ≤ _ := (congrArg len (mul_comm ..)).trans_le (norm_le (m (frame i)) b)
  have s (x : 𝓞 K) : len ((M : ℤ) • x) = M * len x := by rw [len, map_smul, norm_smul, len]; simp
  grw [show b * (a * c - M • q) = (M : ℤ) • (a - b * q) by simp [e]; ring, s, l, sum_le_sum fun i _ => k i, ← mul_sum, mul_comm (len b)] at this
  exact ⟨q, le_of_mul_le_mul_left this (mod_cast p)⟩

variable (K) in
theorem exists_short : ∃ C ≥ 0, ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∀ t ≥ (1 : ℝ), I.absNorm ≤ t ^ n → ∀ x : _ ⧸ I, ∃ a : 𝓞 K, a = x ∧ len a ≤ C * t := by
  obtain ⟨C, p, h⟩ := exists_reduce K
  refine ⟨2 * C, by positivity, fun I z t o l => Ideal.Quotient.mk_surjective.forall.2 fun a => ?_⟩
  have := I.finiteQuotientOfFreeOfNeBot z; have := Fintype.ofFinite (_ ⧸ I)
  have : (I.absNorm : ℝ) < #(cube (0 : 𝓞 K) t) := by
    grw [card_cube, l]; exact pow_lt_pow_left₀ (lt_max_of_lt_left (by linarith [Int.lt_floor_add_one t])) (by positivity) (NeZero.ne _)
  obtain ⟨x, i, y, j, d, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := cube 0 t) (t := univ) (f := Ideal.Quotient.mk I)
    ((Fintype.card_eq_nat_card (α := _ ⧸ I)).trans_lt (Nat.cast_lt.1 this)) fun _ _ => mem_univ _
  obtain ⟨q, h⟩ := h _ (sub_ne_zero.2 d) a
  rw [mem_cube, sub_zero] at i j
  exact ⟨_, by simp [e], h.trans (by grw [len_sub, i, j]; linarith)⟩

theorem sandwich (z : I ≠ ⊥) (h : ∀ x : _ ⧸ I, ∃ a : 𝓞 K, a = x ∧ len a ≤ ρ) (c R) :
    #(cube c (R - ρ)) ≤ I.absNorm * #{a ∈ cube c R | a ∈ I} ∧ I.absNorm * #{a ∈ cube c R | a ∈ I} ≤ #(cube c (R + ρ)) := by
  have := I.finiteQuotientOfFreeOfNeBot z; have := Fintype.ofFinite (_ ⧸ I)
  choose r e l using h
  rw [show I.absNorm = #(univ : Finset (_ ⧸ I)) from Nat.card_eq_fintype_card (α := _ ⧸ I), ← card_product]
  refine ⟨card_le_card_of_surjOn (fun z => z.2 + r z.1) fun a m => ⟨(a, a - r a), mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨?_, ?_⟩⟩, by simp⟩,
    card_le_card_of_injOn (fun z => z.2 + r z.1) (fun z m => mem_cube.2 ?_) fun x i y j k => ?_⟩
  · grw [mem_cube, sub_right_comm, len_sub, mem_cube.1 m, l, sub_add_cancel]
  · exact Ideal.Quotient.eq.1 (e _).symm
  · grw [add_sub_right_comm, len_add, l, mem_cube.1 (mem_filter.1 (mem_product.1 m).2).1]
  have := congrArg (Ideal.Quotient.mk I) k
  simp [← Ideal.Quotient.eq_zero_iff_mem] at i j
  simp only [map_add, i.2, j.2, e, zero_add] at this
  exact Prod.ext this (by simpa [this] using k)

variable (K) in
theorem exists_share (B : ℝ) : ∃ C ≥ 0, ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∀ (c) (k : ℕ), 0 < k → ∀ t ≥ (1 : ℝ), I.absNorm ≤ t ^ n → t ≤ B * k →
    |(I.absNorm * #{a ∈ cube c k | a ∈ I} / #(cube c k) - 1 : ℝ)| ≤ C * (t / k) := by
  obtain ⟨D, p, h⟩ := exists_short K
  obtain ⟨C, lip⟩ := (((contDiff_id (𝕜 := ℝ) (E := ℝ)).pow n).locallyLipschitz.comp (LocallyLipschitz.id.max_const 0)).locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall 1 ((D + 1) * B))
  refine ⟨C * (D + 1), by positivity, fun I z c k k0 t o l b => ?_⟩
  have near (R : ℝ) (d : |R - k| ≤ D * t) : |(#(cube c R) / #(cube c k) - 1 : ℝ)| ≤ C * ((D + 1) * (t / k)) := by
    have u : dist ((2 * ⌊R⌋ + 1) / (2 * k + 1) : ℝ) 1 ≤ (D + 1) * (t / k) := by
      rw [Real.dist_eq, div_sub_one (by positivity), abs_div, ← mul_div_assoc, ← mul_div_mul_left ((D + 1) * t) _ two_ne_zero]
      exact div_le_div₀ (by positivity) (abs_le.2 (by constructor <;> linarith [(abs_le.1 d).1, (abs_le.1 d).2, Int.floor_le R, Int.lt_floor_add_one R]))
        (by positivity) (le_abs.2 (.inl (by simp)))
    have v := u.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).2 b) (by positivity))
    refine le_of_eq_of_le ?_ ((lip.dist_le_mul _ v 1 (Metric.mem_closedBall_self (dist_nonneg.trans v))).trans (by grw [u]))
    have w : (0 : ℝ) ≤ 2 * k + 1 := by positivity
    simp [card_cube, Real.dist_eq, ← div_pow, w, ← max_div_div_right w]
  obtain ⟨x, y⟩ := sandwich z (h I z t o l) c k
  rify at x y
  have q : 0 ≤ D * t := by positivity
  rw [mul_assoc, abs_le]
  exact ⟨(abs_le.1 (near (k - D * t) (by simp [-abs_mul, abs_of_nonneg q]))).1.trans (by grw [x]),
    le_trans (by grw [y]) (abs_le.1 (near (k + D * t) (by simp [-abs_mul, abs_of_nonneg q]))).2⟩

variable (K) in
theorem exists_far : ∃ B > (0 : ℕ), ∀ k : ℕ, ∃ c : 𝓞 K, ∀ a ∈ cube c k, (Ideal.span {a}).absNorm ∈ Icc (k ^ n) ((B * k) ^ n) := by
  obtain ⟨B, h⟩ := Finite.exists_le fun σ : K →ₐ[ℚ] ℂ => ⌈∑ i, ‖σ (frame i : 𝓞 K)‖⌉₊
  refine ⟨2 * B + 1, by simp, fun k => ⟨((B + 1) * k : ℕ), fun a m => ?_⟩⟩
  have e : ((Ideal.span {a}).absNorm : ℝ) = ∏ σ : K →ₐ[ℚ] ℂ, ‖σ a‖ := by
    rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings, ← Algebra.coe_norm_int]; simp
  have b (σ : K →ₐ[ℚ] ℂ) : |‖σ a‖ - ((B + 1) * k : ℕ)| ≤ k * B := by
    have : ‖σ (algebraMap _ K (a - ((B + 1) * k : ℕ)))‖ ≤ len _ * ∑ i, ‖σ (frame i : 𝓞 K)‖ := norm_le (σ.toRingHom.comp (algebraMap (𝓞 K) K)).toAddMonoidHom _
    grw [mem_cube.1 m, Nat.ceil_le.1 (h σ), map_sub, map_sub, map_natCast, map_natCast, ← abs_norm_sub_norm_le, Complex.norm_natCast] at this
    exact this
  rw [mem_Icc]; rify
  simp only [e, ← AlgHom.card ℚ K ℂ, ← card_univ, ← prod_const]
  push_cast at b
  constructor <;> gcongr with σ <;> linarith [(abs_le.1 (b σ)).1, (abs_le.1 (b σ)).2]

theorem log_absNorm (z : I ≠ ⊥) {X : ℕ} (l : I.absNorm ≤ X) :
    log I.absNorm = ∑ m ∈ Ioc 0 X, ∑ x ∈ powers K m, if x.1.asIdeal ^ (x.2 : ℕ) ∣ I then log x.1.asIdeal.absNorm else 0 := by
  have p : 0 < I.absNorm := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 z)
  have f (v : HeightOneSpectrum (𝓞 K)) {k} := (FiniteMultiplicity.of_prime_left v.prime z).pow_dvd_iff_le_multiplicity (k := k)
  rw [← sum_biUnion fun _ _ _ _ _ => by simp_all [Function.onFun, disjoint_left], ← sum_filter]
  generalize e : filter (fun x : Power K => x.1.asIdeal ^ (x.2 : ℕ) ∣ I) _ = T
  have mem x : x ∈ T ↔ (x.2 : ℕ) ≤ multiplicity x.1.asIdeal I := by
    rw [← e, mem_filter, ← f, and_iff_right_iff_imp]
    refine fun d => have d : size x ∣ _ := (map_pow Ideal.absNorm ..).symm.dvd.trans (map_dvd Ideal.absNorm d); ?_
    exact mem_biUnion.2 ⟨_, mem_Ioc.2 ⟨Nat.pos_of_dvd_of_pos d p, (Nat.le_of_dvd p d).trans l⟩, by simp⟩
  rw [sum_finset_product T (T.image Prod.fst) (fun v => (Ioc 0 (multiplicity v.asIdeal I)).subtype (0 < ·)) fun x =>
    ⟨fun m => ⟨mem_image_of_mem _ m, mem_subtype.2 (mem_Ioc.2 ⟨x.2.2, (mem x).1 m⟩)⟩, fun m => (mem x).2 (mem_Ioc.1 (mem_subtype.1 m.2)).2⟩]
  conv_lhs => rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity z]
  rw [finprod_eq_prod_of_mulSupport_subset (s := T.image Prod.fst) _ fun v m =>
    mem_image.2 ⟨(v, 1), (mem _).2 (Nat.pos_of_ne_zero fun e => m (by simp only [e, pow_zero])), rfl⟩, map_prod, Nat.cast_prod,
    log_prod fun v _ => by simp [Ideal.absNorm_eq_zero_iff, v.ne_bot]]
  refine sum_congr rfl fun v _ => ?_
  have : #((Ioc 0 (multiplicity v.asIdeal I)).subtype (0 < ·)) = multiplicity v.asIdeal I := by rw [card_subtype, filter_true_of_mem (by grind)]; simp
  rw [map_pow, Nat.cast_pow, log_pow, ← nsmul_eq_mul]; exact ((sum_const _).trans (congrArg (· • log v.asIdeal.absNorm) this)).symm

theorem sum_rpow_le {θ : ℝ} (p : 0 < θ) : ∃ C ≥ 0, ∀ X : ℕ, ∑ m ∈ Ioc 0 X, vonMangoldt m / m * m ^ θ ≤ C * X ^ θ := by
  have o : 0 < 1 - (2⁻¹ : ℝ) ^ θ := sub_pos.2 (rpow_lt_one (by simp) (by norm_num) p)
  obtain ⟨C, c, e⟩ : ∃ C ≥ 0, C * (1 - 2⁻¹ ^ θ) = 2 * (log 4 + 4) := ⟨_, by positivity, div_mul_cancel₀ _ o.ne'⟩
  refine ⟨C, c, fun X => X.strong_induction_on fun X h => ?_⟩
  rcases X.eq_zero_or_pos with rfl | z
  · simp [p.ne']
  have a : ∑ m ∈ Ioc (X / 2) X, vonMangoldt m ≤ (log 4 + 4) * X := le_trans (sum_le_sum_of_subset_of_nonneg (by simp [Ioc_subset_Ioc_left])
    fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg) (Chebyshev.psi_le_const_mul_self X.cast_nonneg)
  have b m (k : m ∈ Ioc (X / 2) X) : vonMangoldt m / m * m ^ θ ≤ vonMangoldt m / (X / 2) * X ^ θ := by
    have := @ArithmeticFunction.vonMangoldt_nonneg m
    have : X ≤ 2 * m ∧ m ≤ X := by grind
    gcongr; rify at this; linarith; exact this.2
  grw [← sum_Ioc_consecutive _ (X / 2).zero_le (X.div_le_self 2), h (X / 2) (by omega), sum_le_sum b, ← sum_mul, ← sum_div, a, Nat.cast_div_le]
  rw [show (log 4 + 4) * X / (X / 2) = 2 * (log 4 + 4) by field_simp, ← e, div_eq_mul_inv, mul_rpow (by simp) (by simp)]; push_cast; linarith

variable (K)

theorem mertens_pow : ∃ B > (0 : ℕ), ∃ C, ∀ k > 0, |∑ m ∈ Ioc 0 ((B * k) ^ n), (∑ x ∈ powers K m, log x.1.asIdeal.absNorm) / m - n * log (k : ℕ)| ≤ C := by
  obtain ⟨B, p, far⟩ := exists_far K
  obtain ⟨C, c0, share⟩ := exists_share K B
  have n0 : 0 < n := finrank_pos
  obtain ⟨D, d0, abel⟩ := sum_rpow_le (θ := (n : ℝ)⁻¹) (by positivity)
  refine ⟨B, p, C * n * D * B + n * log B, fun k z => ?_⟩
  obtain ⟨c, far⟩ := far k
  have pos : (0 : ℝ) < #(cube c k) := by rw [card_cube]; positivity
  refine (abs_sub_le _ ((∑ a ∈ cube c k, log (Ideal.span {a}).absNorm) / #(cube c k)) _).trans (add_le_add ?_ ?_)
  · rw [sum_congr rfl fun a m => log_absNorm (mt Ideal.absNorm_eq_zero_iff.2 ((pow_pos z _).trans_le (mem_Icc.1 (far a m)).1).ne') (mem_Icc.1 (far a m)).2,
      sum_comm, sum_div, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun m => C * n / k * (vonMangoldt m / m * m ^ (n : ℝ)⁻¹)) fun m i => ?_).trans ?_)
    · obtain ⟨lo, hi⟩ := mem_Ioc.1 i
      have e := rpow_inv_natCast_pow m.cast_nonneg n0.ne'
      rw [sum_comm, sum_div, sum_div, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun x => log x.1.asIdeal.absNorm / m * (C * (m ^ (n : ℝ)⁻¹ / k))) fun x j => ?_).trans ?_)
      · have j : (x.1.asIdeal ^ (x.2 : ℕ)).absNorm = m := (map_pow ..).trans (mem_powers.1 j)
        refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (share _ (pow_ne_zero x.2 x.1.ne_bot) c k z _ (one_le_rpow (mod_cast lo) (by positivity)) (by rw [e, j])
          (le_of_pow_le_pow_left₀ n0.ne' (by positivity) (e.trans_le (mod_cast hi)))) (by positivity))
        conv_rhs => rw [← abs_of_nonneg (a := log _ / m) (by positivity), ← abs_mul, j]
        rw [abs_sub_comm]
        simp only [Ideal.dvd_span_singleton, ← sum_filter, sum_const, nsmul_eq_mul]; congr 1; field_simp
      grw [← sum_mul, ← sum_div, sum_log_le]; exact le_of_eq (by ring)
    grw [← mul_sum, abel, Nat.cast_pow, pow_rpow_inv_natCast (by positivity) n0.ne']; push_cast; exact le_of_eq (by field_simp)
  have b a (m : a ∈ cube c k) : |log (Ideal.span {a}).absNorm - n * log k| ≤ n * log B := by
    obtain ⟨x, y⟩ := mem_Icc.1 (far a m)
    generalize (Ideal.span {a}).absNorm = M at x y
    rify at x y
    replace y := log_le_log (x.trans_lt' (by positivity)) y; replace x := log_le_log (by positivity) x
    rw [log_pow] at x y; rw [log_mul (by positivity) (by positivity)] at y
    rw [abs_of_nonneg] <;> linarith
  rw [div_sub' pos.ne', abs_div, abs_of_pos pos, div_le_iff₀' pos]
  simpa only [sum_sub_distrib, sum_const, nsmul_eq_mul] using (abs_sum_le_sum_abs ..).trans (sum_le_sum b)

theorem mertens_powers : ∃ C, ∀ x ≥ (1 : ℝ), |∑ m ∈ Ioc 0 ⌊x⌋₊, (∑ x ∈ powers K m, log x.1.asIdeal.absNorm) / m - log x| ≤ C := by
  obtain ⟨B, p, C, h⟩ := mertens_pow K
  have n0 : 0 < n := finrank_pos
  have c := (abs_nonneg _).trans (h 1 one_pos)
  refine ⟨C + n * log (2 * B), fun x o => ?_⟩
  obtain ⟨t, t1, rfl⟩ : ∃ t ≥ 1, t ^ n = x := ⟨_, one_le_rpow o (by positivity), rpow_inv_natCast_pow (by positivity) n0.ne'⟩
  have B1 : (1 : ℝ) ≤ B := mod_cast p
  have l {u v : ℝ} (a : 0 < u) (b : 0 < v) (l : u ≤ 2 * B * v) : n * log u ≤ n * log (2 * B) + n * log v := by
    rw [← mul_add, ← log_mul (by positivity) b.ne']; gcongr
  rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_comm]
  constructor
  · refine le_trans ?_ ((sub_le_iff_le_add.1 (le_of_abs_le (h ⌈t⌉₊ (by positivity)))).trans ?_)
    · gcongr; exact Nat.floor_le_of_le (by push_cast; grw [← B1, one_mul, ← Nat.le_ceil])
    linarith [log_pow t n, l (u := ⌈t⌉₊) (v := t) (by positivity) (by positivity) (by nlinarith [Nat.ceil_lt_add_one (zero_le_one.trans t1)])]
  have lt := (div_lt_iff₀ (by positivity)).1 (Nat.lt_floor_add_one (t / B))
  have le := (le_div_iff₀' (by positivity)).1 (Nat.floor_le (a := t / B) (by positivity))
  generalize ⌊t / B⌋₊ = k at lt le
  rcases k.eq_zero_or_pos with rfl | z
  · exact le_trans (b := 0) (by simpa using (l (u := t) (by positivity) one_pos (by simp at lt; linarith)).trans (by simpa)) (by positivity)
  refine le_trans ?_ ((sub_le_comm.1 (abs_sub_le_iff.1 (h k z)).2).trans ?_)
  · have : (1 : ℝ) ≤ k := mod_cast z
    linarith [log_pow t n, l (u := t) (v := k) (by positivity) (by positivity) (by nlinarith)]
  gcongr; exact Nat.le_floor (by push_cast; gcongr)

variable {K}

theorem mertens {ι : Type} {v : ι → HeightOneSpectrum (𝓞 K)} (i : v.Injective) (f : {w | w.asIdeal.absNorm.Prime ∧ w ∉ Set.range v}.Finite)
    {S : ℝ → Finset ι} (s : ∀ x p, p ∈ S x ↔ (v p).asIdeal.absNorm ≤ x) :
    ∃ C > 0, ∀ x ≥ 1, |∑ p ∈ S x, log (v p).asIdeal.absNorm / (v p).asIdeal.absNorm - log x| ≤ C := by
  obtain ⟨C, h⟩ := mertens_powers K
  let e (m : ℕ) := (∑ x ∈ powers K m with ¬∃ p, (v p, 1) = x, log x.1.asIdeal.absNorm) / m
  have e0 m : 0 ≤ e m := by positivity
  have u : Summable e := ((ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)).mul_right (n : ℝ)).of_norm_bounded_eventually <| by
    filter_upwards [(f.image (·.asIdeal.absNorm)).compl_mem_cofinite] with m k
    rw [norm_of_nonneg (e0 m)]; unfold e
    split_ifs with P
    · rw [filter_false_of_mem fun x j => ?_]; simp
      obtain ⟨a, b⟩ := P.pow_eq_iff.1 (mem_powers.1 j)
      exact fun d => k ⟨x.1, ⟨a ▸ P, fun ⟨p, e⟩ => d ⟨p, Prod.ext e (PNat.eq b.symm)⟩⟩, a⟩
    grw [sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => by positivity, sum_log_le]
    simp [ArithmeticFunction.vonMangoldt.residueClass, eq_iff_true_of_subsingleton, mul_div_right_comm]
  refine ⟨max 1 (∑' m, e m + C), by positivity, fun x o => le_max_of_le_right ((abs_sub_le ..).trans (add_le_add ?_ (h x o)))⟩
  have x0 : 0 ≤ x := by positivity
  refine le_of_eq_of_le ?_ (u.sum_le_tsum (Ioc 0 ⌊x⌋₊) fun _ _ => e0 _)
  rw [← abs_of_nonneg (sum_nonneg fun m _ => e0 m), abs_sub_comm, ← sum_fiberwise_of_maps_to (s := S x) (g := fun p => (v p).asIdeal.absNorm) (t := Ioc 0 ⌊x⌋₊)
    fun p m => mem_Ioc.2 ⟨(isPrimePow_absNorm _).pos, Nat.le_floor ((s ..).1 m)⟩, ← sum_sub_distrib]
  refine congrArg _ (sum_congr rfl fun m k => ?_)
  rw [← sum_filter_add_sum_filter_not (powers K m) fun x => ∃ p, (v p, 1) = x, add_div, sub_eq_iff_eq_add', sum_div]
  refine congrArg (· + _) (sum_nbij (fun p => (v p, 1)) (by simp [size]) (fun _ _ _ _ h => i (congrArg Prod.fst h)) ?_ (by simp +contextual)).symm
  intro y j
  obtain ⟨j, p, rfl⟩ := mem_filter.1 j
  obtain rfl : (v p).asIdeal.absNorm = m := by simpa [size] using j
  exact ⟨p, by simpa [s, Nat.le_floor_iff x0] using (mem_Ioc.1 k).2, rfl⟩

end RankTwoForms.Lattices.PrimeSums
