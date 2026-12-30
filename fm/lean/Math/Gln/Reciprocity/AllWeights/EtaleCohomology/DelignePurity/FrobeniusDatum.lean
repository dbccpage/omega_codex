import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.Defs
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.FrobeniusElements
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.LocalRingDatum

noncomputable section

open NumberField IsDedekindDomain

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

local notation "Qb" => AlgebraicClosure ℚ

variable {ℓ : ℕ} {R K : Type} [CommRing R] [Field K] {φ : R →+* Qb} {res : R →+* K} {g : Gal(Qb/ℚ)}


theorem IsDatumAt.exists_lift {P j} (h : IsDatumAt ℓ φ res g P j) (y : K) :
    ∃ τ : 𝓞 Qb, τ ^ Nat.card K = τ ∧ g • τ = τ ∧ Ideal.Quotient.mk P τ = j y := by
  have := h.finite
  have := h.max
  have hq : 1 < Nat.card K := Finite.one_lt_card
  have key : ∃ τ : 𝓞 Qb, τ ^ Nat.card K = τ ∧ Ideal.Quotient.mk P τ = j y := by
    by_cases hy : y = 0
    · exact ⟨0, zero_pow (by omega), by rw [hy, map_zero, map_zero]⟩
    · have := Fintype.ofFinite K
      have h1 : j y ^ (Nat.card K - 1) = 1 := by
        rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card_sub_one_eq_one y hy, map_one]
      obtain ⟨τ, h2, h3⟩ := FrobeniusRootsLocalRing.exists_root_of_unity h.max.isPrime (by omega) h1
      refine ⟨τ, ?_, h3⟩
      rw [← Nat.sub_add_cancel hq.le, pow_succ, h2, one_mul]
  obtain ⟨τ, h1, h2⟩ := key
  refine ⟨τ, h1, FrobeniusRootsLocalRing.eq_of_pow_eq h.max.ne_top (FrobeniusRootsLocalRing.card_mem j) ?_ h1 ?_, h2⟩
  · rw [← smul_pow', h1]
  · have h3 := h.frobenius τ
    rwa [h1] at h3

theorem IsDatumAt.pow {P j} (h : IsDatumAt ℓ φ res g P j) {n : ℕ} {K' : Type} [Field K'] (e : K →+* K')
    (card : Nat.card K' = Nat.card K ^ n) : ∃ j', j'.comp e = j ∧ IsDatumAt ℓ φ (e.comp res) (g ^ n) P j' := by
  have := h.finite
  have := h.max
  have fin : Finite K' := Nat.finite_of_card_ne_zero (by rw [card]; exact pow_ne_zero _ Nat.card_pos.ne')
  have key : ∃ j' : K' →+* 𝓞 Qb ⧸ P, j'.comp e = j := by
    letI := Ideal.Quotient.field P
    have := isAlgClosed_quotient P
    letI : Algebra K K' := e.toAlgebra
    letI : Algebra K (𝓞 Qb ⧸ P) := j.toAlgebra
    have : Module.Finite K K' := Module.Finite.of_finite
    exact ⟨(IsAlgClosed.lift : K' →ₐ[K] 𝓞 Qb ⧸ P).toRingHom,
      RingHom.ext fun y => (IsAlgClosed.lift : K' →ₐ[K] 𝓞 Qb ⧸ P).commutes y⟩
  obtain ⟨j', rfl⟩ := key
  refine ⟨j', rfl, fin, h.max, h.away, h.number, h.reduces, fun r => ?_, fun x => ?_⟩
  · clear card
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, h.fixes, ih]
  · rw [card, ← Ideal.Quotient.eq]
    clear card
    induction n with
    | zero => rw [pow_zero, pow_zero, one_smul, pow_one]
    | succ n ih => rw [pow_succ', mul_smul, Ideal.Quotient.eq.2 (h.frobenius _), map_pow, ih, ← map_pow, ← pow_mul, ← pow_succ]

theorem IsDatumAt.exists_local {P j} (h : IsDatumAt ℓ φ res g P j) :
    ∃ (k : IntermediateField ℚ Qb) (_ : NumberField k) (w : HeightOneSpectrum (𝓞 k)) (ψ : R →+* Localization.AtPrime w.asIdeal)
      (φ' : Localization.AtPrime w.asIdeal →+* Qb) (res' : Localization.AtPrime w.asIdeal →+* K),
      w.asIdeal = P.comap (algebraMap (𝓞 k) (𝓞 Qb)) ∧ Nat.card (𝓞 k ⧸ w.asIdeal) = Nat.card K ∧ (∀ x ∈ k, g x = x) ∧
      φ'.comp ψ = φ ∧ res'.comp ψ = res ∧ (∀ a : 𝓞 k, φ' (algebraMap (𝓞 k) _ a) = ((a : k) : Qb)) ∧
      RingHom.ker res' = IsLocalRing.maximalIdeal _ ∧ IsDatumAt ℓ φ' res' g P j := by
  have := h.finite
  have := h.max
  obtain ⟨k₀, fin₀, mem₀⟩ := h.number
  choose τ _ hτg hτ using h.exists_lift
  have key : ∃ k : IntermediateField ℚ Qb, FiniteDimensional ℚ k ∧ (∀ r, φ r ∈ k) ∧ (∀ y, (τ y : Qb) ∈ k) ∧ ∀ x ∈ k, g x = x := by
    have fin₁ : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range fun y => (τ y : Qb))) :=
      IntermediateField.finiteDimensional_adjoin fun x hx => by
        obtain ⟨y, rfl⟩ := hx
        exact (RingOfIntegers.isIntegral_coe (τ y)).tower_top
    have hle : IntermediateField.adjoin ℚ (Set.range φ ∪ Set.range fun y => (τ y : Qb)) ≤
        k₀ ⊔ IntermediateField.adjoin ℚ (Set.range fun y => (τ y : Qb)) := by
      rw [IntermediateField.adjoin_union]
      exact sup_le_sup_right (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 mem₀)) _
    refine ⟨IntermediateField.adjoin ℚ (Set.range φ ∪ Set.range fun y => (τ y : Qb)),
      Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap (IntermediateField.inclusion_injective hle),
      fun r => IntermediateField.subset_adjoin _ _ (Or.inl ⟨r, rfl⟩), fun y => IntermediateField.subset_adjoin _ _ (Or.inr ⟨y, rfl⟩),
      fun x hx => ?_⟩
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨r, rfl⟩ | ⟨y, rfl⟩
      · exact h.fixes r
      · exact (FrobeniusRootsLocalRing.coe_smul g (τ y)).symm.trans (congrArg _ (hτg y))
    | algebraMap x => exact g.commutes x
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  obtain ⟨k, fin, mem, memτ, fixes⟩ := key
  have nf : NumberField k := NumberField.of_module_finite ℚ k
  obtain ⟨r₀, hr₀⟩ := FrobeniusRootsLocalRing.exists_factor ((Ideal.Quotient.mk P).comp (algebraMap (𝓞 k) (𝓞 Qb))) j j.injective fun a => by
    apply FrobeniusRootsLocalRing.exists_eq_of_pow_card
    have h1 : g • algebraMap (𝓞 k) (𝓞 Qb) a = algebraMap (𝓞 k) (𝓞 Qb) a := RingOfIntegers.ext (fixes _ (a : k).2)
    rw [RingHom.comp_apply, ← map_pow, ← Ideal.Quotient.eq.2 (h.frobenius _), h1]
  have hr : ∀ a, j (r₀ a) = Ideal.Quotient.mk P (algebraMap (𝓞 k) (𝓞 Qb) a) := fun a => RingHom.congr_fun hr₀ a
  have surj : Function.Surjective r₀ := fun y => by
    have hi : IsIntegral ℤ (⟨τ y, memτ y⟩ : k) :=
      (isIntegral_algHom_iff (algebraMap k Qb).toIntAlgHom (algebraMap k Qb).injective).1 (τ y).2
    exact ⟨⟨_, hi⟩, j.injective ((hr _).trans ((congrArg (Ideal.Quotient.mk P) (RingOfIntegers.ext rfl)).trans (hτ y)))⟩
  have ker : P.comap (algebraMap (𝓞 k) (𝓞 Qb)) = RingHom.ker r₀ := by
    ext a
    rw [Ideal.mem_comap, RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem, ← hr, map_eq_zero]
  have ne : P.comap (algebraMap (𝓞 k) (𝓞 Qb)) ≠ ⊥ := fun e => by
    have h1 : (Nat.card K : 𝓞 k) ∈ P.comap (algebraMap (𝓞 k) (𝓞 Qb)) := by
      rw [Ideal.mem_comap, map_natCast]
      exact FrobeniusRootsLocalRing.card_mem j
    rw [e, Ideal.mem_bot, Nat.cast_eq_zero] at h1
    exact Nat.card_pos.ne' h1
  obtain ⟨w, lies⟩ : ∃ w : HeightOneSpectrum (𝓞 k), w.asIdeal = P.comap (algebraMap (𝓞 k) (𝓞 Qb)) :=
    ⟨⟨_, Ideal.comap_isPrime _ _, ne⟩, rfl⟩
  obtain ⟨φ', hφ'⟩ : ∃ φ' : Localization.AtPrime w.asIdeal →+* Qb, ∀ a : 𝓞 k, φ' (algebraMap (𝓞 k) _ a) = ((a : k) : Qb) :=
    ⟨_, IsLocalization.lift_eq (M := w.asIdeal.primeCompl) (g := (algebraMap k Qb).comp (algebraMap (𝓞 k) k))
      fun s => IsUnit.mk0 _ (FrobeniusRootsLocalRing.coe_ne_zero' s.2)⟩
  obtain ⟨res', hres'⟩ : ∃ res' : Localization.AtPrime w.asIdeal →+* K, ∀ a : 𝓞 k, res' (algebraMap (𝓞 k) _ a) = r₀ a :=
    ⟨_, IsLocalization.lift_eq (M := w.asIdeal.primeCompl) (g := r₀)
      fun s => IsUnit.mk0 _ fun e => s.2 ((lies.trans ker).ge (RingHom.mem_ker.2 e))⟩
  have h' : IsDatumAt ℓ φ' res' g P j :=
    FrobeniusRootsLocalRing.isDatumAt_local h.finite hφ' h.max h.away lies fixes h.frobenius fun a => by rw [hres', hr]
  obtain ⟨ψ, hψ⟩ := FrobeniusRootsLocalRing.exists_factor φ φ' (FrobeniusRootsLocalRing.injective hφ') fun r => by
    obtain ⟨a, b, hb, h1, -⟩ := h.reduces r
    exact FrobeniusRootsLocalRing.exists_eq_of_integral hφ' h.max.isPrime lies (mem r) hb h1
  refine ⟨k, nf, w, ψ, φ', res', lies, ?_, fixes, hψ, RingHom.ext fun r => FrobeniusRootsLocalRing.res_eq h' h (RingHom.congr_fun hψ r), hφ',
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective res' fun y => ?_), h'⟩
  · exact Nat.card_congr ((Ideal.quotEquivOfEq (lies.trans ker)).trans (RingHom.quotientKerEquivOfSurjective surj)).toEquiv
  · obtain ⟨a, rfl⟩ := surj y
    exact ⟨_, hres' a⟩

theorem isDatum_of_frobenius {k : IntermediateField ℚ Qb} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} (away : (ℓ : 𝓞 k) ∉ w.asIdeal)
    {φ : Localization.AtPrime w.asIdeal →+* Qb} (hφ : ∀ a : 𝓞 k, φ (algebraMap (𝓞 k) _ a) = ((a : k) : Qb))
    {P : Ideal (𝓞 Qb)} (max : P.IsMaximal) (lies : w.asIdeal = P.comap (algebraMap (𝓞 k) (𝓞 Qb))) (fixes : ∀ x ∈ k, g x = x)
    (frobenius : ∀ x : 𝓞 Qb, g • x - x ^ Ideal.absNorm w.asIdeal ∈ P) :
    IsDatum ℓ φ (IsLocalRing.residue _) g ∧
      Nat.card (IsLocalRing.ResidueField (Localization.AtPrime w.asIdeal)) = Ideal.absNorm w.asIdeal := by
  have := w.isMaximal
  let e : 𝓞 k ⧸ w.asIdeal ≃+* IsLocalRing.ResidueField (Localization.AtPrime w.asIdeal) :=
    IsLocalization.AtPrime.equivQuotMaximalIdeal w.asIdeal (Localization.AtPrime w.asIdeal)
  have card : Nat.card (IsLocalRing.ResidueField (Localization.AtPrime w.asIdeal)) = Ideal.absNorm w.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact Nat.card_congr e.symm.toEquiv
  have fin : Finite (IsLocalRing.ResidueField (Localization.AtPrime w.asIdeal)) :=
    Nat.finite_of_card_ne_zero (by rw [card]; exact mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot)
  refine ⟨⟨P, (Ideal.quotientMap P (algebraMap (𝓞 k) (𝓞 Qb)) lies.le).comp e.symm.toRingHom,
    FrobeniusRootsLocalRing.isDatumAt_local fin hφ max (fun hP => away (lies.ge (Ideal.mem_comap.2 (by rwa [map_natCast])))) lies fixes
      (by rw [card]; exact frobenius) fun a => ?_⟩, card⟩
  have h1 : e.symm (IsLocalRing.residue _ (algebraMap (𝓞 k) (Localization.AtPrime w.asIdeal) a)) = Ideal.Quotient.mk _ a :=
    e.symm_apply_eq.2 rfl
  change Ideal.quotientMap P (algebraMap (𝓞 k) (𝓞 Qb)) lies.le (e.symm _) = _
  rw [h1, Ideal.quotientMap_mk]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
