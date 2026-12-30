import Gln.Results.Clauses.AbelianVarieties.Statements.InfinitePlaces

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open NumberField IsDedekindDomain Filter
open scoped Classical

namespace DeterminantValuation
variable {K N : Type} [Field K] [NumberField K] [Field N] [NumberField N]

theorem residueFieldCard_ne_zero (v : Place K) : ResidueFieldCard₂ v ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot

omit [NumberField K] in
theorem lt_one_iff (τ : K →+* N) (𝔓 : Place N) (x : 𝓞 K) :
    𝔓.valuation N (τ x) < 1 ↔ RingOfIntegers.mapRingHom τ x ∈ 𝔓.asIdeal :=
  𝔓.valuation_lt_one_iff_mem (K := N) (RingOfIntegers.mapRingHom τ x)

omit [NumberField K] in
theorem le_one (τ : K →+* N) (𝔓 : Place N) (x : 𝓞 K) : 𝔓.valuation N (τ x) ≤ 1 :=
  𝔓.valuation_le_one (K := N) (RingOfIntegers.mapRingHom τ x)

def under (τ : K →+* N) (𝔓 : Place N) : Place K where
  asIdeal := 𝔓.asIdeal.comap (RingOfIntegers.mapRingHom τ)
  isPrime := Ideal.comap_isPrime _ _
  ne_bot h := by
    have h₁ : ((ResidueFieldCard₂ 𝔓 : ℕ) : 𝓞 K) ∈ 𝔓.asIdeal.comap (RingOfIntegers.mapRingHom τ) := by
      rw [Ideal.mem_comap, map_natCast]; exact Ideal.absNorm_mem _
    rw [h, Ideal.mem_bot] at h₁
    exact residueFieldCard_ne_zero 𝔓 (Nat.cast_eq_zero.1 h₁)

theorem mem_under (τ : K →+* N) (𝔓 : Place N) (x : 𝓞 K) : x ∈ (under τ 𝔓).asIdeal ↔ 𝔓.valuation N (τ x) < 1 :=
  (lt_one_iff τ 𝔓 x).symm

theorem finite_mem {y : 𝓞 N} (hy : y ≠ 0) : {𝔓 : Place N | y ∈ 𝔓.asIdeal}.Finite := by
  have := Ideal.finite_factors (I := Ideal.span {y}) (by simpa using hy)
  simpa only [Ideal.dvd_span_singleton] using this

theorem tendsto_under (τ : K →+* N) : Tendsto (under τ) cofinite cofinite := by
  refine Tendsto.cofinite_of_finite_preimage_singleton fun v => ?_
  refine (finite_mem (y := ((ResidueFieldCard₂ v : ℕ) : 𝓞 N)) (Nat.cast_ne_zero.2 (residueFieldCard_ne_zero v))).subset fun 𝔓 h => ?_
  have h₁ : ((ResidueFieldCard₂ v : ℕ) : 𝓞 K) ∈ (under τ 𝔓).asIdeal := by
    rw [show under τ 𝔓 = v from h]; exact Ideal.absNorm_mem _
  have h₂ := Ideal.mem_comap.1 h₁
  rwa [map_natCast] at h₂

theorem Nm_under_eq_of_prime (τ : K →+* N) (𝔓 : Place N) (h : (ResidueFieldCard₂ 𝔓).Prime) : ResidueFieldCard₂ (under τ 𝔓) = ResidueFieldCard₂ 𝔓 := by
  have hd : ResidueFieldCard₂ (under τ 𝔓) ∣ ResidueFieldCard₂ 𝔓 := by
    simp only [ResidueFieldCard₂, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact AddSubgroup.card_dvd_of_injective (Ideal.quotientMap 𝔓.asIdeal (RingOfIntegers.mapRingHom τ) le_rfl).toAddMonoidHom
      Ideal.quotientMap_injective
  refine (h.eq_one_or_self_of_dvd _ hd).resolve_left fun h₁ => ?_
  exact (under τ 𝔓).isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h₁)

theorem exists_int (𝔓 : Place N) (h : (ResidueFieldCard₂ 𝔓).Prime) (y : 𝓞 N) : ∃ n : ℤ, y - n ∈ 𝔓.asIdeal := by
  have := Fact.mk h
  have := 𝔓.isPrime
  have hc : Nat.card (𝓞 N ⧸ 𝔓.asIdeal) = ResidueFieldCard₂ 𝔓 := by simp only [ResidueFieldCard₂, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  obtain ⟨n, hn⟩ := mem_zmultiples_of_prime_card (G := 𝓞 N ⧸ 𝔓.asIdeal) hc (g := 1) (g' := Ideal.Quotient.mk _ y) one_ne_zero
  refine ⟨n, Ideal.Quotient.eq.1 ?_⟩
  rw [← hn, map_intCast]; simp

theorem normal_closure (K : Type) [Field K] [NumberField K] : Normal ℚ (IntermediateField.normalClosure ℚ K ℂ) :=
  (Algebra.IsAlgebraic.isNormalClosure_normalClosure (F := ℚ) (K := K) (L := ℂ) fun _ => IsAlgClosed.splits _).normal

theorem exists_generator (v : Place K) : ∃ (x : 𝓞 K) (h : ℕ), 0 < h ∧ Ideal.span {x} = v.asIdeal ^ h := by
  have hv : v.asIdeal ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_iff_ne_zero.2 v.ne_bot
  have h₁ : ClassGroup.mk0 ((⟨v.asIdeal, hv⟩ : nonZeroDivisors (Ideal (𝓞 K))) ^ Fintype.card (ClassGroup (𝓞 K))) = 1 := by
    rw [map_pow, pow_card_eq_one]
  obtain ⟨x, hx⟩ := (ClassGroup.mk0_eq_one_iff (pow_mem hv _)).1 h₁
  exact ⟨x, _, Fintype.card_pos, hx.symm⟩

theorem prod_embeddings (x : 𝓞 K) : ∏ τ : K →+* ℂ, τ x = ((Algebra.norm ℤ x : ℤ) : ℂ) := by
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : K)
  rw [← Algebra.coe_norm_int] at h
  rw [Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun τ : K →+* ℂ => τ x) (fun σ : K →ₐ[ℚ] ℂ => σ x) fun _ => rfl, ← h]
  simp

end DeterminantValuation
open DeterminantValuation

theorem below : St_below := fun _ _ _ _ _ _ τ₀ => ⟨under τ₀, tendsto_under τ₀, fun 𝔓 =>
  ⟨fun _ => ⟨fun h => HeightOneSpectrum.ext (Ideal.ext fun x => (h x).trans (mem_under τ₀ 𝔓 x).symm), fun h x => h ▸ mem_under τ₀ 𝔓 x⟩,
    Nm_under_eq_of_prime τ₀ 𝔓⟩⟩

theorem separate : St_separate := by
  intro K N _ _ _ _ τ τ' hne
  obtain ⟨y, hy⟩ : ∃ y : 𝓞 K, τ y ≠ τ' y := by
    by_contra h
    push Not at h
    exact hne (IsFractionRing.ringHom_ext (A := 𝓞 K) h)
  have hz : RingOfIntegers.mapRingHom τ y - RingOfIntegers.mapRingHom τ' y ≠ 0 := fun h =>
    hy (congrArg (fun z : 𝓞 N => (z : N)) (sub_eq_zero.1 h))
  filter_upwards [(finite_mem hz).compl_mem_cofinite] with 𝔓 h𝔓 hp h
  obtain ⟨n, hn⟩ := exists_int 𝔓 hp (RingOfIntegers.mapRingHom τ y)
  have h₁ := h (y - n)
  rw [lt_one_iff, lt_one_iff, map_sub, map_sub, map_intCast, map_intCast] at h₁
  have h₂ := 𝔓.asIdeal.sub_mem hn (h₁.1 hn)
  rw [sub_sub_sub_cancel_right] at h₂
  exact h𝔓 h₂

theorem closure : St_closure := by
  intro K _ _ E hE
  have := normal_closure K
  have := normal_closure E
  let N : IntermediateField ℚ ℂ := IntermediateField.normalClosure ℚ K ℂ ⊔ IntermediateField.normalClosure ℚ E ℂ
  have : FiniteDimensional ℚ N := IntermediateField.finiteDimensional_sup _ _
  have : Normal ℚ N := IntermediateField.normal_sup ℚ ℂ _ _
  have hK (τ : K →+* ℂ) (x : K) : τ x ∈ N :=
    (le_sup_left : _ ≤ N) (τ.toRatAlgHom.fieldRange_le_normalClosure ⟨x, rfl⟩)
  have hE (x : E) : E.subtype x ∈ N :=
    (le_sup_right : _ ≤ N) (E.subtype.toRatAlgHom.fieldRange_le_normalClosure ⟨x, rfl⟩)
  refine ⟨N, inferInstance, NumberField.mk, IsGalois.mk, N.val.toRingHom, E.subtype.codRestrict N hE, rfl, fun τ τ' h => ?_,
    fun τ => ⟨τ.codRestrict N (hK τ), rfl⟩⟩
  ext x
  exact RingHom.congr_fun h x

theorem valuation : St_valuation := by
  intro K N _ _ _ _ j α k τ₀ hj hα
  have : Finite (K →+* N) := Finite.of_injective _ hj.1
  let : Fintype (K →+* N) := Fintype.ofFinite _
  have hsep : ∀ᶠ 𝔓 : Place N in cofinite, ∀ τ : K →+* N, τ₀ ≠ τ → (ResidueFieldCard₂ 𝔓).Prime →
      ¬ ∀ x : 𝓞 K, 𝔓.valuation N (τ₀ x) < 1 ↔ 𝔓.valuation N (τ x) < 1 := by
    refine eventually_all.2 fun τ => ?_
    by_cases h : τ₀ = τ
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · exact (separate K N τ₀ τ h).mono fun _ h₁ _ => h₁
  filter_upwards [hsep, (tendsto_under τ₀).eventually hα] with 𝔓 hsep hα hp v hv y hy
  obtain rfl : v = under τ₀ 𝔓 := HeightOneSpectrum.ext (Ideal.ext fun x => (hv x).trans (mem_under τ₀ 𝔓 x).symm)
  obtain ⟨x, h, hh, hx⟩ := exists_generator (under τ₀ 𝔓)
  obtain ⟨M, hM, hprod⟩ := hα x h hx
  have hone (τ : K →+* N) (hτ : τ ≠ τ₀) : 𝔓.valuation N (τ x) = 1 := by
    refine (le_one τ 𝔓 x).eq_of_not_lt fun hlt => hsep τ hτ.symm hp fun z => ?_
    have h₁ : (under τ₀ 𝔓).asIdeal ^ h ≤ (under τ 𝔓).asIdeal := by
      rw [← hx, Ideal.span_singleton_le_iff_mem, mem_under]; exact hlt
    have := (under τ 𝔓).isPrime
    have h₂ := (under τ₀ 𝔓).isMaximal.eq_of_le (under τ 𝔓).isPrime.ne_top (Ideal.IsPrime.le_of_pow_le h₁)
    rw [← mem_under, ← mem_under, h₂]
  have htrans (m : (K →+* ℂ) → ℕ) : j (∏ τ : K →+* N, τ x ^ m (j.comp τ)) = ∏ τ : K →+* ℂ, τ x ^ m τ := by
    rw [map_prod]
    exact Fintype.prod_bijective _ hj _ _ fun τ => by simp
  have hval (m : (K →+* ℂ) → ℕ) : 𝔓.valuation N (∏ τ : K →+* N, τ x ^ m (j.comp τ)) = 𝔓.valuation N (τ₀ x) ^ m (j.comp τ₀) := by
    rw [map_prod, Finset.prod_eq_single τ₀ (fun τ _ hτ => by rw [map_pow, hone τ hτ, one_pow]) (by simp), map_pow]
  have hnorm : (Algebra.norm ℤ x).natAbs = ResidueFieldCard₂ 𝔓 ^ h := by
    rw [← Ideal.absNorm_span_singleton, hx, map_pow, ← Nm_under_eq_of_prime τ₀ 𝔓 hp, ResidueFieldCard₂]
  have hτ₀ : 𝔓.valuation N (τ₀ x) = 𝔓.valuation N (ResidueFieldCard₂ 𝔓 : N) ^ h := by
    have h₁ : (∏ τ : K →+* N, τ x ^ 1) = ((Algebra.norm ℤ x : ℤ) : N) := by
      apply j.injective
      rw [htrans fun _ => 1, map_intCast, ← prod_embeddings]
      simp
    have h₂ := hval fun _ => 1
    rw [h₁, pow_one] at h₂
    rw [← h₂, ← map_pow]
    rcases Int.natAbs_eq (Algebra.norm ℤ x) with h₃ | h₃ <;> rw [h₃, hnorm] <;> simp
  have h₃ : y ^ (h * M) = (∏ τ : K →+* N, τ x ^ k (j.comp τ)) ^ M := by
    apply j.injective
    rw [map_pow, map_pow, htrans, hy, hprod]
  have h₄ := congrArg (𝔓.valuation N) h₃
  rw [map_pow, map_pow, hval, hτ₀, ← pow_mul, ← pow_mul, show h * (k (j.comp τ₀) * M) = k (j.comp τ₀) * (h * M) by ring, pow_mul _ (k _)] at h₄
  exact (pow_left_inj₀ zero_le zero_le (Nat.mul_pos hh hM).ne').1 h₄

theorem frobenius_exists (h₁ : MainClauses.IntegralRep.St_frobenius) : St_frobenius_exists := by
  intro K _ _ v
  obtain ⟨⟨𝔓, h𝔓⟩, hσ, -⟩ := h₁ K v
  obtain ⟨σ, hσ⟩ := hσ 𝔓 h𝔓
  exact ⟨σ, 𝔓, h𝔓.1, h𝔓.2, hσ⟩

end MainClauses.AbelianCuspForms
