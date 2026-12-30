import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.Hecke.IdealCharacter
import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.Hecke.AdicCharacter

open NumberField IsDedekindDomain FontaineMazurTheory.Character FontaineMazurTheory.Character.Euler
open FontaineMazurTheory.Traces.Galois (inclusion)
open scoped Pointwise

namespace FontaineMazurTheory.Local.Hodge

namespace ComplexMultiplicationCharacters

variable {F Ω : Type} [Field F] [NumberField F] [IsGalois ℚ F] [Field Ω] [CharZero Ω] [Algebra F Ω] {ℓ : ℕ} [Fact ℓ.Prime]
  {𝔭 : HeightOneSpectrum (𝓞 F)} {φ : Gal(Ω/ℚ)}

theorem conj_mem_iff (γ g : Gal(Ω/ℚ)) : γ * g * γ⁻¹ ∈ (inclusion Ω F).range ↔ g ∈ (inclusion Ω F).range := by
  have iff (g : Gal(Ω/ℚ)) : g ∈ (inclusion Ω F).range ↔ AlgEquiv.restrictNormalHom F g = 1 := by
    simp only [mem_range_inclusion_iff, AlgEquiv.ext_iff, ← g.restrictNormal_commutes, (algebraMap F Ω).injective.eq_iff]
    rfl
  rw [iff, iff, map_mul, map_mul, map_inv, conj_eq_one_iff]

theorem exists_conjugate (h : IsFrobeniusOver 𝔭 φ) (hp : 𝔭.residueChar.Prime) (γ : Gal(Ω/ℚ)) : ∃ 𝔮 : HeightOneSpectrum (𝓞 F),
    𝔮.asIdeal = AlgEquiv.restrictNormalHom F γ • 𝔭.asIdeal ∧ 𝔮.residueChar = 𝔭.residueChar ∧ IsFrobeniusOver 𝔮 (γ * φ * γ⁻¹) := by
  obtain ⟨𝔓, max, lies, acts⟩ := h
  have max' : (γ • 𝔓).IsMaximal := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv _ (𝓞 Ω) γ)
  obtain ⟨𝔮, eq, char⟩ := exists_eq_comap (𝔓 := γ • 𝔓) hp
    (map_natCast (MulSemiringAction.toRingHom _ (𝓞 Ω) γ) _ ▸ Ideal.mem_map_of_mem _ (residueChar_mem lies)) (algebraMap (𝓞 F) (𝓞 Ω))
  refine ⟨𝔮, Ideal.ext fun x => ?_, char, _, max', ⟨eq⟩, fun x => ?_⟩
  · have : algebraMap _ (𝓞 Ω) (AlgEquiv.restrictNormalHom F γ⁻¹ • x) = γ⁻¹ • algebraMap _ (𝓞 Ω) x :=
      RingOfIntegers.ext (γ⁻¹.restrictNormal_commutes F x)
    rw [eq, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem, lies.1, ← this, map_inv]
    rfl
  · simpa [Ideal.mem_pointwise_smul_iff_inv_smul_mem, char, smul_sub, mul_smul] using acts (γ⁻¹ • x)

omit [IsGalois ℚ F] in
theorem eq_one_of_smul_le [IsAlgClosed Ω] (h : IsFrobeniusOver 𝔭 φ) (hp : 𝔭.residueChar.Prime)
    (good : ¬(𝔭.residueChar : ℤ) ∣ discr F) (one : residueDegree 𝔭 = 1) (g : Gal(F/ℚ)) (le : g • 𝔭.asIdeal ≤ 𝔭.asIdeal) : g = 1 := by
  classical
  obtain ⟨𝔓, max, lies, -⟩ := h
  choose q hq char using fun e : F →+* Ω => exists_eq_comap hp (residueChar_mem lies) (RingOfIntegers.mapRingHom e)
  have card := (card_embeddings hp (residueChar_mem lies) good hq char 𝔭 (by simp)).trans one
  have eq (g : Gal(F/ℚ)) (le : g • 𝔭.asIdeal ≤ 𝔭.asIdeal) : q ((algebraMap F Ω).comp g.toRingHom) = 𝔭 :=
    HeightOneSpectrum.ext <| Eq.symm <| 𝔭.isMaximal.eq_of_le (q _).isPrime.ne_top fun x m => by
      rw [hq]; exact lies.1.le (le (Ideal.smul_mem_pointwise_smul g x _ m))
  have := Finset.card_le_one.1 card.le _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, eq g le⟩) _
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, eq 1 (one_smul ..).le⟩)
  exact AlgEquiv.ext fun x => (algebraMap F Ω).injective (DFunLike.congr_fun this x)

theorem eigenvalues_of_one {H g} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} (h : IsTrace H τ) (one : τ 1 = 1) (m : g ∈ H) : eigenvalues τ g = {τ g} := by
  obtain ⟨a, e⟩ := Multiset.card_eq_one.1 (Nat.cast_eq_one.1 ((h.cast_card_eigenvalues m).trans one))
  rw [← h.sum_eigenvalues m, e, Multiset.sum_singleton]

omit [IsGalois ℚ F] in
theorem isIntegral_div_iff (j : F →+* PadicAlgCl ℓ) (a : 𝓞 F) {n : ℕ} (ne : n ≠ 0) : IsIntegral ℤ (j a / n) ↔ (n : 𝓞 F) ∣ a := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨b, e⟩ := exists_integer_eq j ⟨a / n, by simp⟩ h
    rw [div_eq_iff (Nat.cast_ne_zero.2 ne)] at e
    exact ⟨b, RingOfIntegers.ext (j.injective (by simp [e, mul_comm]))⟩
  · rintro ⟨b, rfl⟩
    have : IsIntegral ℤ (j b) := b.isIntegral_coe.map_of_comp_eq (.id ℤ) j (Subsingleton.elim ..)
    simpa [ne] using this

theorem nonempty_hecke [IsGalois ℚ Ω] [IsAlgClosed Ω] {c : Gal(F/ℚ)} (h : IsConjugation c) (j : F →+* PadicAlgCl ℓ)
    (σ₀ : PadicAlgCl ℓ →+* ℂ) : Nonempty (Hecke Ω j.fieldRange σ₀) := by
  obtain ⟨N, ψ, skew⟩ := h.exists_isSkew
  obtain ⟨bad, τ, ar, one, unram, value⟩ := exists_trace Ω skew.congruent j skew.norm_eq
  choose γ hγ using AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := F) Ω
  have ex v : ∃ σ : PadicAlgCl ℓ →+* ℂ, InfinitePlace.mk (σ.comp j) = v ∧ (InfinitePlace.mk (σ₀.comp j) = v → σ = σ₀) := by
    by_cases e : InfinitePlace.mk (σ₀.comp j) = v
    · exact ⟨σ₀, e, fun _ => rfl⟩
    · exact (exists_complexEmbedding j v.embedding).imp fun σ k => ⟨by rw [k, v.mk_embedding], (e · |>.elim)⟩
  choose σ place base using ex
  let χ t g := τ (γ t * g * (γ t)⁻¹)
  have arχ t : IsArithmetic bad (inclusion Ω F).range (2 * N) (χ t) := by
    have := ar.conjugate (γ t)⁻¹
    rwa [inv_inv, show (inclusion Ω F).range.comap (MulAut.conj (γ t)).toMonoidHom = (inclusion Ω F).range from
      SetLike.ext (conj_mem_iff (γ t))] at this
  have oneχ t : χ t 1 = 1 := by simpa [χ] using one
  have values {p φ} {i : ℕ} (hφ : IsGoodFrobenius bad p φ) (m : φ ^ i ∈ (inclusion Ω F).range) : ∃ (𝔭 : HeightOneSpectrum (𝓞 F)) (k : ℕ),
      𝔭.residueChar = p ∧ IsFrobeniusOver 𝔭 φ ∧ residueDegree 𝔭 * k = i ∧ ∀ t, χ t (φ ^ i) = j (ψ (t • 𝔭.asIdeal)) ^ k := by
    obtain ⟨𝔭, rfl, fr⟩ := exists_prime_below (F := F) hφ.prime hφ.isFrobenius
    have iff := fr.pow_mem_iff (unram _ hφ.good)
    refine ⟨𝔭, _, rfl, fr, Nat.mul_div_cancel' ((iff i).1 m), fun t => ?_⟩
    obtain ⟨𝔮, eq, char, fr'⟩ := exists_conjugate fr hφ.prime (γ t)
    have good : 𝔮.residueChar ∉ bad := char ▸ hφ.good
    have degree : residueDegree 𝔮 = residueDegree 𝔭 := Nat.dvd_right_iff_eq.1 fun n => by
      rw [← iff, ← fr'.pow_mem_iff (unram _ good), conj_pow, conj_mem_iff]
    have := value 𝔮 _ good fr' i (degree ▸ (iff i).1 m)
    rwa [conj_pow, eq, hγ, degree] at this
  refine ⟨{
    card_le := h.card_eq.le, σ, base := _, σ_base := base _ rfl, covers := fun σ' => ⟨.mk (σ'.comp j), ?_⟩
    bad, H := _, w := _, χ, arithmetic := arχ, one := oneχ, values := fun t => ⟨bad, fun p φ hφ i => ?_⟩
    conjugate := fun t t' => ⟨(γ t')⁻¹ * γ t, fun g => by simp [χ, mul_assoc]⟩
    not_divides := fun t ⟨bad', dvd⟩ => ?_, divides := fun {t t'} ne => ⟨bad, fun p φ hφ i m α mem => ?_⟩ }⟩
  · refine (InfinitePlace.mk_eq_iff.1 (place (.mk (σ'.comp j)))).imp ?_ ?_ <;> rintro e _ ⟨x, rfl⟩ <;> exact (DFunLike.congr_fun e x).symm
  · by_cases m : φ ^ i ∈ (inclusion Ω F).range
    · obtain ⟨𝔭, k, -, -, -, e⟩ := values hφ m
      rw [e]; exact pow_mem (j.mem_fieldRange_self _) k
    · rw [(arχ t).isTrace.zero _ m]; exact zero_mem _
  · obtain ⟨φ, ⟨p, hφ⟩, m⟩ := (dense_goodFrobenius (Ω := Ω) (bad := bad ∪ bad')).exists_mem_open ar.isOpen ⟨1, one_mem _⟩
    replace m : φ ^ 1 ∈ (inclusion Ω F).range := pow_mem m 1
    obtain ⟨𝔭, k, rfl, fr, degree, e⟩ := values (hφ.anti Finset.subset_union_left) m
    obtain ⟨split, rfl⟩ := mul_eq_one.1 degree
    have int := dvd _ φ (hφ.anti Finset.subset_union_right) 1 m (χ t (φ ^ 1))
      (by rw [eigenvalues_of_one (arχ t).isTrace (oneχ t) m]; exact Multiset.mem_singleton_self _)
    rw [e, mul_one, pow_one, pow_one, isIntegral_div_iff j _ hφ.prime.ne_zero] at int
    refine skew.notMem (t • 𝔭.asIdeal) inferInstance (fun g le => ?_) (Ideal.mem_of_dvd _ int ?_)
    · refine (conj_eq_one_iff (a := t⁻¹)).1 (eq_one_of_smul_le fr hφ.prime (unram _ (hφ.anti Finset.subset_union_left).good) split _ ?_)
      rwa [inv_inv, mul_smul, mul_smul, ← Ideal.subset_pointwise_smul_iff]
    · obtain ⟨𝔓, -, lies, -⟩ := fr
      rw [← map_natCast (MulSemiringAction.toRingHom _ (𝓞 F) t)]
      exact Ideal.mem_map_of_mem _ (lies.1.ge (Ideal.mem_comap.2 (by rw [map_natCast]; exact residueChar_mem lies)))
  · rw [eigenvalues_of_one ((arχ t).isTrace.mul (arχ t').isTrace) (by simp [oneχ]) m, Multiset.mem_singleton] at mem
    obtain ⟨𝔭, k, rfl, -, rfl, e⟩ := values hφ m
    have card : Ideal.absNorm 𝔭.asIdeal = 𝔭.residueChar ^ residueDegree 𝔭 := card_residueField ..
    have := (isIntegral_div_iff j _ (card.trans_ne (pow_ne_zero _ hφ.prime.ne_zero))).2 (skew.dvd 𝔭.asIdeal ne)
    rw [mem, Pi.mul_apply, e, e, mul_one, pow_mul, ← mul_pow, ← div_pow]
    exact .pow (by simpa [card] using this) k

end ComplexMultiplicationCharacters

theorem exists_hecke {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    {s : Set (Gal(Ω/ℚ) → PadicAlgCl ℓ)} (finite : s.Finite) (h : ∀ τ ∈ s, ∃ bad H w, IsArithmetic bad H w τ)
    (σ : PadicAlgCl ℓ →+* ℂ) : ∃ E, (∀ τ ∈ s, HasTracesIn E τ) ∧ (∀ x, x ^ 2 = -1 → x ∈ E) ∧ Nonempty (Hecke Ω E σ) := by
  obtain ⟨F, _, _, _, j, c, hc, traces, gauss⟩ := ComplexMultiplicationCharacters.exists_field finite h
  let := (IsAlgClosed.lift : F →ₐ[ℚ] Ω).toAlgebra
  exact ⟨_, traces, gauss, ComplexMultiplicationCharacters.nonempty_hecke hc j σ⟩

end FontaineMazurTheory.Local.Hodge
