import Gln.Reciprocity.FontaineMazur.Character.Reduction.NumberField
import Gln.Reciprocity.FontaineMazur.Character.Trace.Basic
import Gln.Reciprocity.FontaineMazur.Traces.Galois.BaseField

noncomputable section

open NumberField IsDedekindDomain Module FontaineMazurTheory.Traces.Galois

namespace FontaineMazurTheory.Character.Euler

section FiniteField

variable {k : Type} [Field k] [Finite k] {p f : ℕ} [hp : Fact p.Prime] [CharP k p] (card : Nat.card k = p ^ f)
include card

omit [CharP k p] in
theorem finrank_zmod [Module (ZMod p) k] : finrank (ZMod p) k = f :=
  Nat.pow_right_injective hp.out.two_le ((FiniteField.pow_finrank_eq_natCard p k).trans card)

theorem forall_pow_eq_self_iff (i : ℕ) : (∀ x : k, x ^ p ^ i = x) ↔ f ∣ i := by
  let := ZMod.algebra k p
  rw [← finrank_zmod card, ← FiniteField.orderOf_frobeniusAlgHom, orderOf_dvd_iff_pow_eq_one, AlgHom.ext_iff]
  simp [FiniteField.coe_frobeniusAlgHom]

theorem card_le_of_injective_ringHom {L ι : Type} [CommRing L] [IsDomain L] [CharP L p] (g : ι → k →+* L)
    (inj : g.Injective) : Nat.card ι ≤ f := by
  let := ZMod.algebra k p
  let := ZMod.algebra L p
  let g' (i : ι) : k →ₐ[ZMod p] L :=
    ⟨g i, RingHom.congr_fun (Subsingleton.elim ((g i).comp (algebraMap (ZMod p) k)) _)⟩
  exact (Nat.card_le_card_of_injective g' fun _ _ h => inj (congrArg AlgHom.toRingHom h)).trans
    ((card_algHom_le_finrank ..).trans (finrank_zmod card).le)

end FiniteField

theorem charP_quotient {R : Type} [CommRing R] {I : Ideal R} [I.IsPrime] {p : ℕ} (hp : p.Prime)
    (mem : (p : R) ∈ I) : CharP (R ⧸ I) p :=
  (CharP.charP_iff_prime_eq_zero hp).2 <| by
    rwa [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [CharZero Ω] {p : ℕ}
  {𝔭 : HeightOneSpectrum (𝓞 F)} {𝔓 : Ideal (𝓞 Ω)} {φ : Gal(Ω/ℚ)}

variable (𝔭) in
theorem card_residueField : Nat.card (𝓞 F ⧸ 𝔭.asIdeal) = 𝔭.residueChar ^ residueDegree 𝔭 :=
  (pow_residueDegree 𝔭).symm

omit [CharZero Ω] in
theorem exists_eq_comap [𝔓.IsPrime] (hp : p.Prime) (mem : (p : 𝓞 Ω) ∈ 𝔓) (g : 𝓞 F →+* 𝓞 Ω) :
    ∃ 𝔭 : HeightOneSpectrum (𝓞 F), 𝔭.asIdeal = 𝔓.comap g ∧ 𝔭.residueChar = p := by
  have mem' : (p : 𝓞 F) ∈ 𝔓.comap g := by simpa using mem
  exact ⟨⟨𝔓.comap g, inferInstance, fun eq => by simp [eq, hp.ne_zero] at mem'⟩, rfl,
    (HeightOneSpectrum.residueChar_eq_iff _ hp).2 mem'⟩

theorem inv_pow_smul_sub_mem (acts : ∀ x : 𝓞 Ω, φ⁻¹ • x - x ^ p ∈ 𝔓) (i : ℕ) (x : 𝓞 Ω) :
    (φ ^ i)⁻¹ • x - x ^ p ^ i ∈ 𝔓 := by
  simp only [← Ideal.Quotient.eq, map_pow] at acts ⊢
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, mul_inv_rev, mul_smul, acts, ih, ← pow_mul, pow_succ]

theorem card_embeddings [IsAlgClosed Ω] [𝔓.IsPrime] [DecidableEq (HeightOneSpectrum (𝓞 F))] (hp : p.Prime)
    (mem : (p : 𝓞 Ω) ∈ 𝔓) (good : ¬(p : ℤ) ∣ discr F) {q : (F →+* Ω) → HeightOneSpectrum (𝓞 F)}
    (hq : ∀ e, (q e).asIdeal = 𝔓.comap (RingOfIntegers.mapRingHom e)) (char : ∀ e, (q e).residueChar = p) :
    ∀ 𝔭 ∈ primesAbove F {p}, Finset.card {e | q e = 𝔭} = residueDegree 𝔭 := by
  have := charP_quotient hp mem
  have le : ∀ 𝔭 ∈ primesAbove F {p}, Finset.card {e | q e = 𝔭} ≤ residueDegree 𝔭 := by
    intro 𝔭 h
    obtain rfl := mem_primesAbove_singleton.1 h
    let := Ideal.Quotient.field 𝔭.asIdeal
    have := charP_quotient hp (𝔭.natCast_mem_iff.2 dvd_rfl)
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact card_le_of_injective_ringHom (card_residueField 𝔭)
      (fun e => Ideal.quotientMap 𝔓 (RingOfIntegers.mapRingHom e.1) (by rw [← hq, e.2]))
      fun e e' eq => Subtype.ext (ringHom_eq_of_not_dvd_discr (Ideal.Quotient.mk 𝔓) good
        fun a => RingHom.congr_fun eq (Ideal.Quotient.mk _ a))
  refine (Finset.sum_eq_sum_iff_of_le le).1 ((Finset.sum_le_sum le).antisymm ?_)
  rw [← Finset.card_eq_sum_card_fiberwise fun e _ => mem_primesAbove_singleton.2 (char e), Finset.card_univ,
    Embeddings.card]
  exact sum_residueDegree_le F hp

variable [Algebra F Ω]

def IsFrobeniusOver (𝔭 : HeightOneSpectrum (𝓞 F)) (φ : Gal(Ω/ℚ)) : Prop :=
  ∃ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭.asIdeal ∧ ∀ x : 𝓞 Ω, φ⁻¹ • x - x ^ 𝔭.residueChar ∈ 𝔓

omit [NumberField F] [CharZero Ω] in
theorem residueChar_mem (lies : 𝔓.LiesOver 𝔭.asIdeal) : (𝔭.residueChar : 𝓞 Ω) ∈ 𝔓 := by
  simpa using lies.over.le (𝔭.natCast_mem_iff.2 dvd_rfl)

variable (F) in
theorem exists_prime_below (hp : p.Prime) (h : Primes.IsFrobenius p φ) :
    ∃ 𝔭 : HeightOneSpectrum (𝓞 F), 𝔭.residueChar = p ∧ IsFrobeniusOver 𝔭 φ := by
  obtain ⟨𝔓, max, mem, acts⟩ := h
  obtain ⟨𝔭, eq, rfl⟩ := exists_eq_comap hp mem (algebraMap (𝓞 F) _)
  exact ⟨𝔭, rfl, 𝔓, max, ⟨eq⟩, acts⟩

theorem mem_range_inclusion_iff : φ ∈ (inclusion Ω F).range ↔ ∀ x, φ (algebraMap F Ω x) = algebraMap F Ω x :=
  ⟨by rintro ⟨σ, rfl⟩; exact σ.commutes, mem_range_inclusion⟩

theorem IsFrobeniusOver.pow_mem_iff (h : IsFrobeniusOver 𝔭 φ) (good : ¬(𝔭.residueChar : ℤ) ∣ discr F) (i : ℕ) :
    φ ^ i ∈ (inclusion Ω F).range ↔ residueDegree 𝔭 ∣ i := by
  obtain ⟨𝔓, max, lies, acts⟩ := h
  let := Ideal.Quotient.field 𝔭.asIdeal
  have := charP_quotient 𝔭.residueChar_prime (residueChar_mem lies)
  have := charP_quotient 𝔭.residueChar_prime (𝔭.natCast_mem_iff.2 dvd_rfl)
  have key (a : 𝓞 F) : Ideal.Quotient.mk 𝔭.asIdeal a ^ 𝔭.residueChar ^ i = Ideal.Quotient.mk _ a ↔
      Ideal.Quotient.mk 𝔓 ((φ ^ i)⁻¹ • algebraMap _ (𝓞 Ω) a) = Ideal.Quotient.mk 𝔓 (algebraMap _ _ a) := by
    rw [Ideal.Quotient.eq.2 (inv_pow_smul_sub_mem acts i _), ← map_pow, Ideal.Quotient.eq, Ideal.Quotient.eq,
      Ideal.mem_of_liesOver 𝔓, map_sub, map_pow]
  rw [← forall_pow_eq_self_iff (card_residueField 𝔭), Ideal.Quotient.mk_surjective.forall, ← inv_mem_iff,
    mem_range_inclusion_iff]
  exact ⟨fun h a => (key a).2 (congrArg _ (RingOfIntegers.ext (h a))), fun h => RingHom.congr_fun
    (ringHom_eq_of_not_dvd_discr (ι := (φ ^ i)⁻¹.toRingHom.comp (algebraMap F Ω)) (ι' := algebraMap F Ω)
      (Ideal.Quotient.mk 𝔓) good fun a => (key a).1 (h a))⟩

theorem IsFrobeniusOver.exists_pow_eq (h : IsFrobeniusOver 𝔭 φ) (good : ¬(𝔭.residueChar : ℤ) ∣ discr F) :
    ∃ σ : Gal(Ω/F), φ ^ residueDegree 𝔭 = inclusion Ω F σ⁻¹ ∧ ∃ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal ∧
      𝔓.LiesOver 𝔭.asIdeal ∧ ∀ x : 𝓞 Ω, σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓 := by
  obtain ⟨σ, eq⟩ := inv_mem ((h.pow_mem_iff good _).2 dvd_rfl)
  obtain ⟨𝔓, max, lies, acts⟩ := h
  refine ⟨σ, by rw [map_inv, eq, inv_inv], 𝔓, max, lies, fun x => ?_⟩
  have := inv_pow_smul_sub_mem acts (residueDegree 𝔭) x
  rwa [← eq, pow_residueDegree] at this

variable [IsGalois ℚ Ω]

variable (Ω 𝔭) in
theorem exists_isFrobeniusOver : ∃ φ : Gal(Ω/ℚ), IsFrobeniusOver 𝔭 φ := by
  obtain ⟨𝔓, max, lies⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 Ω) 𝔭.asIdeal
  exact (Primes.exists_inv_smul_sub_pow_mem 𝔭.residueChar_prime 𝔓 (residueChar_mem lies)).imp
    fun _ h => ⟨𝔓, max, lies, h⟩

theorem exists_extension (e : F →+* Ω) : ∃ γ : Gal(Ω/ℚ), ∀ a, γ (algebraMap F Ω a) = e a :=
  ⟨.ofBijective (e.toRatAlgHom.liftNormal Ω) (AlgHom.normal_bijective ℚ Ω Ω _),
    e.toRatAlgHom.liftNormal_commutes Ω⟩

theorem ind_pow_eq_sum [IsAlgClosed Ω] {k : Type} [Field k] {τ : Gal(Ω/ℚ) → k}
    (conj : ∀ h ∈ (inclusion Ω F).range, ∀ g, τ (h⁻¹ * g * h) = τ g) (hp : p.Prime) (good : ¬(p : ℤ) ∣ discr F)
    (hφ : Primes.IsFrobenius p φ) {i : ℕ} {c : HeightOneSpectrum (𝓞 F) → k}
    (eq : ∀ 𝔭 ψ, 𝔭.residueChar = p → IsFrobeniusOver 𝔭 ψ → τ (ψ ^ i) = c 𝔭) :
    ind (inclusion Ω F).range τ (φ ^ i) = ∑ 𝔭 ∈ primesAbove F {p}, residueDegree 𝔭 * c 𝔭 := by
  classical
  obtain ⟨𝔓, max, mem, acts⟩ := hφ
  choose x hx using exists_extension (F := F) (Ω := Ω)
  choose q hq char using fun e : F →+* Ω => exists_eq_comap hp mem (RingOfIntegers.mapRingHom e)
  have transversal : IsTransversal (inclusion Ω F).range ⊤ x := by
    refine ⟨le_top, fun _ => trivial, fun g _ => ?_⟩
    have (e : F →+* Ω) : (x e)⁻¹ * g ∈ (inclusion Ω F).range ↔ g.toRingHom.comp (algebraMap F Ω) = e := by
      rw [mem_range_inclusion_iff, RingHom.ext_iff]
      exact forall_congr' fun a => by rw [← hx e]; exact (x e).symm_apply_eq
    simp only [this, existsUnique_eq']
  have value (e) : τ ((x e)⁻¹ * φ ^ i * x e) = c (q e) := by
    have pow := conj_pow (a := (x e)⁻¹) (b := φ) (i := i)
    rw [inv_inv] at pow
    rw [← pow]
    refine eq _ _ (char e) ⟨𝔓.comap (MulSemiringAction.toRingEquiv _ (𝓞 Ω) (x e)), inferInstance,
      ⟨(hq e).trans (Ideal.ext fun a => ?_)⟩, fun y => ?_⟩
    · exact iff_of_eq (congrArg (· ∈ 𝔓) (RingOfIntegers.ext (hx e a).symm))
    · simpa [mul_smul, smul_sub, char] using acts (x e • y)
  simp only [transversal.ind_eq conj, value]
  rw [← Finset.sum_fiberwise_of_maps_to' fun e _ => mem_primesAbove_singleton.2 (char e)]
  refine Finset.sum_congr rfl fun 𝔭 h => ?_
  rw [Finset.sum_const, card_embeddings hp mem good hq char 𝔭 h, nsmul_eq_mul]

end FontaineMazurTheory.Character.Euler
