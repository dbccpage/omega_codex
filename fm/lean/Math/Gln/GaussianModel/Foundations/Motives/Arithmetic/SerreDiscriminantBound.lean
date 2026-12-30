import Mathlib

namespace GaussianFoundations.Motives.Arithmetic
open NumberField Module Ideal
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

theorem mem_different {x : 𝓞 K} : x ∈ differentIdeal ℤ (𝓞 K) ↔
    ∀ y : K, (∀ z : 𝓞 K, ∃ n : ℤ, n = Algebra.trace ℚ K (y * z)) → ∃ z : 𝓞 K, z = x * y := by
  simpa [Submodule.mem_div_iff_forall_mul_mem, Submodule.mem_traceDual, IsLocalization.mem_coeSubmodule] using
    SetLike.ext_iff.1 (coeSubmodule_differentIdeal ℤ ℚ (L := K) (B := 𝓞 K)) (x : K)

theorem smul_mem_different {x : 𝓞 K} (h : x ∈ differentIdeal ℤ (𝓞 K)) (g : Gal(K/ℚ)) : g • x ∈ differentIdeal ℤ (𝓞 K) := by
  rw [mem_different] at h ⊢
  refine g.surjective.forall.2 fun y k => ?_
  obtain ⟨z, e⟩ := h y fun z => by rw [← Algebra.trace_eq_of_algEquiv g, _root_.map_mul]; exact k (g • z)
  exact ⟨g • z, (congrArg g e).trans (_root_.map_mul ..)⟩

theorem dvd_finrank {m : ℕ} (n : m ≠ 0) (h : differentIdeal ℤ (𝓞 K) ≤ span {(m : 𝓞 K)}) : m ∣ finrank ℚ K := by
  have : (m : K)⁻¹ ∈ (span {(m : 𝓞 K)} : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by simpa using ⟨1, one_smul ..⟩
  obtain ⟨a, e⟩ := Submodule.mem_one.1 ((differentialIdeal_le_iff (K := ℚ) (L := K) (by simpa)).1 h ⟨_, this, rfl⟩)
  have t := Algebra.trace_algebraMap (S := K) (m : ℚ)⁻¹
  simp at t
  simp [t] at e
  exact Int.natCast_dvd_natCast.1 ⟨a, by qify; rw [e]; field_simp⟩

variable (K) [IsGalois ℚ K]

theorem different_pow : differentIdeal ℤ (𝓞 K) ^ finrank ℚ K = span {((discr K).natAbs : 𝓞 K)} := by
  have : relNorm ℤ (differentIdeal ℤ (𝓞 K)) ≤ (differentIdeal ℤ (𝓞 K) ^ finrank ℚ K).under ℤ := by
    rw [relNorm_apply, span_le]
    rintro _ ⟨x, h, rfl⟩
    have := prod_mem_prod (s := .univ) fun g _ => smul_mem_different h g
    rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank] at this
    refine mem_comap.2 (Eq.subst (RingOfIntegers.ext ?_) this)
    simpa [Algebra.intNorm_eq_norm, ← Algebra.coe_norm_int, algebraMap.smul'] using (Algebra.norm_eq_prod_automorphisms ℚ (x : K)).symm
  rw [relNorm_int, absNorm_differentIdeal K, span_singleton_le_iff_mem, mem_comap, map_natCast] at this
  obtain ⟨J, e⟩ := dvd_span_singleton.2 this
  have := congrArg absNorm e
  rw [_root_.map_mul, _root_.map_pow, absNorm_differentIdeal K, absNorm_span_natCast, RingOfIntegers.rank,
    left_eq_mul₀ (by simp [discr_ne_zero]), absNorm_eq_one_iff] at this
  rw [e, this, mul_top]

theorem discr_dvd (T : Finset ℕ) (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∈ T) :
    (discr K).natAbs ∣ (finrank ℚ K * ∏ p ∈ T, p) ^ finrank ℚ K := (Nat.dvd_iff_prime_pow_dvd_dvd ..).2 fun p k hp d => by
  obtain rfl | k0 := eq_or_ne k 0
  · simp
  have n : 0 < finrank ℚ K := finrank_pos
  have : p ^ (k / finrank ℚ K) ∣ finrank ℚ K := dvd_finrank (pow_ne_zero _ hp.ne_zero) <| le_of_dvd <| by
    rw [← UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd n.ne', different_pow, span_singleton_pow, dvd_span_singleton, mem_span_singleton,
      ← Nat.cast_pow, ← pow_mul]
    exact Nat.cast_dvd_cast ((pow_dvd_pow _ (Nat.div_mul_le_self ..)).trans d)
  refine .trans ?_ (pow_dvd_pow_of_dvd (mul_dvd_mul this (Finset.dvd_prod_of_mem _ (h p hp (Int.natCast_dvd.2 ((dvd_pow_self p k0).trans d))))) _)
  rw [← pow_succ, ← pow_mul']
  exact pow_dvd_pow _ (Nat.lt_mul_div_succ k n).le

theorem rootDiscr_le (T : Finset ℕ) (z : 0 ∉ T) (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∈ T) : rootDiscr K ≤ finrank ℚ K * ∏ p ∈ T, p := by
  have n : 0 < finrank ℚ K := finrank_pos
  rw [rootDiscr_def, Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by positivity), Int.abs_eq_natAbs]
  exact_mod_cast Nat.le_of_dvd (pow_pos (mul_pos n (Finset.prod_pos fun p m => Nat.pos_of_ne_zero fun e => z (e ▸ m))) _) (discr_dvd K T h)

end GaussianFoundations.Motives.Arithmetic
