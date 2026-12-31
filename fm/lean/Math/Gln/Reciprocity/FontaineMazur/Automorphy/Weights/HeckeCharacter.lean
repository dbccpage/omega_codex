import Gln.Reciprocity.FontaineMazur.Automorphy.Weights.ExteriorPowers
import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.Hecke

open NumberField IsDedekindDomain FontaineMazurTheory.Character FontaineMazurTheory.Character.Euler FontaineMazurTheory.Local.Hodge FontaineMazurTheory.Local.Hodge.ComplexMultiplicationCharacters
open FontaineMazurTheory.Traces.Galois (inclusion)
open scoped Pointwise

namespace FontaineMazurTheory.Weights

variable {F Ω : Type} [Field F] [NumberField F] [IsGalois ℚ F] [Field Ω] [CharZero Ω] [Algebra F Ω] {ℓ : ℕ} [Fact ℓ.Prime] {c : Gal(F/ℚ)}

def IsPolarised {E : Subfield (PadicAlgCl ℓ)} {σ} (X : Hecke Ω E σ) : Prop := ∀ t (ι : Ω →+* ℂ) (c : Gal(Ω/ℚ)), ComplexEmbedding.IsConj ι c →
  ∃ t', conjugateBy c (X.χ t) = X.χ t' ∧ Divides X.w X.H (X.χ t * X.χ t')

theorem exists_isSkew_dual (h : IsConjugation c) : ∃ N ψ, IsSkew (F := F) N ψ ∧
    ∀ I (g : Gal(F/ℚ)), ψ (g • I) * ψ ((g * c) • I) = Ideal.absNorm I ^ (2 * N) := by
  obtain ⟨N, ψ, skew⟩ := h.exists_isSkew
  obtain ⟨e⟩ : Nonempty (F →+* ℂ) := inferInstance
  have square : c * c = 1 := AlgEquiv.ext fun x => e.injective (by simp [h.apply])
  have central (g : Gal(F/ℚ)) : g * c = c * g := AlgEquiv.ext fun x => e.injective ((h.apply (e.comp g.toRingHom) x).trans (h.apply e _).symm)
  have size (g : Gal(F/ℚ)) (I : Ideal (𝓞 F)) : Ideal.absNorm (g • I) = Ideal.absNorm I :=
    (Nat.card_congr (Ideal.quotientEquiv I (g • I) (MulSemiringAction.toRingEquiv _ (𝓞 F) g) rfl).toEquiv).symm
  have apply (e : F →+* ℂ) (a b : 𝓞 F) : e (a * c • b : 𝓞 F) = e a * starRingEnd ℂ (e b) := (map_mul e (a : F) (c b)).trans (by rw [h.apply])
  have norm I : ψ I * c • ψ I = Ideal.absNorm I ^ (2 * N) := RingOfIntegers.ext <| e.injective <| by
    rw [apply, Complex.mul_conj', skew.norm_eq]
    simp [pow_mul']
  obtain ⟨ψ', value⟩ : ∃ ψ' : Ideal (𝓞 F) →* 𝓞 F, ∀ I, ψ' I = ψ I * c • ψ (c • I) :=
    ⟨ψ * (MulDistribMulAction.toMonoidHom (𝓞 F) c).comp (ψ.comp (MulSemiringAction.toRingHom _ (Ideal (𝓞 F)) c).toMonoidHom), fun _ => rfl⟩
  refine ⟨2 * N, ψ', ⟨fun n a dvd => ?_, fun I e => ?_, fun I g g' ne => ?_, fun I prime free mem => ?_⟩, fun I g => ?_⟩
  · have moved {a : 𝓞 F} (dvd : (n : 𝓞 F) ∣ a - 1) : (n : 𝓞 F) ∣ c • a - 1 := by
      have := map_dvd (MulSemiringAction.toRingHom _ (𝓞 F) c) dvd
      rwa [map_natCast, map_sub, map_one] at this
    rw [value, Ideal.smul_closure, Set.smul_set_singleton]
    simpa using dvd_mul_sub_mul (skew.congruent n a dvd) (moved (skew.congruent n _ (moved dvd)))
  · rw [value, apply, norm_mul, Complex.norm_conj, skew.norm_eq, skew.norm_eq, size, two_mul, pow_add]
  · rw [value, value, mul_mul_mul_comm]
    exact (skew.dvd I ne).mul_right _
  · refine (prime.mem_or_mem (value I ▸ mem)).elim (skew.notMem I prime free) fun mem => skew.notMem (c • I) inferInstance (fun g le => free g ?_) ?_
    · rwa [← mul_smul, central, mul_smul, Ideal.pointwise_smul_le_pointwise_smul_iff] at le
    · rwa [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_eq_of_mul_eq_one_right square]
  · have := congrArg₂ (· * ·) (norm (g • I)) (norm (c • g • I))
    simp only [size] at this
    rw [value, value, central, mul_smul, smul_smul c c, square, one_smul]
    linear_combination this

theorem exists_isPolarised [IsGalois ℚ Ω] [IsAlgClosed Ω] (h : IsConjugation c) (j : F →+* PadicAlgCl ℓ) (σ₀ : PadicAlgCl ℓ →+* ℂ) :
    ∃ X : Hecke Ω j.fieldRange σ₀, IsPolarised X := by
  obtain ⟨N, ψ, skew, dual⟩ := exists_isSkew_dual h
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
      SetLike.ext (ComplexMultiplicationCharacters.conj_mem_iff (γ t))] at this
  have oneχ t : χ t 1 = 1 := by simpa [χ] using one
  have values {p φ} {i : ℕ} (hφ : IsGoodFrobenius bad p φ) (m : φ ^ i ∈ (inclusion Ω F).range) : ∃ (𝔭 : HeightOneSpectrum (𝓞 F)) (k : ℕ),
      𝔭.residueChar = p ∧ IsFrobeniusOver 𝔭 φ ∧ residueDegree 𝔭 * k = i ∧ ∀ t, χ t (φ ^ i) = j (ψ (t • 𝔭.asIdeal)) ^ k := by
    obtain ⟨𝔭, rfl, fr⟩ := exists_prime_below (F := F) hφ.prime hφ.isFrobenius
    have iff := fr.pow_mem_iff (unram _ hφ.good)
    refine ⟨𝔭, _, rfl, fr, Nat.mul_div_cancel' ((iff i).1 m), fun t => ?_⟩
    obtain ⟨𝔮, eq, char, fr'⟩ := exists_conjugate fr hφ.prime (γ t)
    have good : 𝔮.residueChar ∉ bad := char ▸ hφ.good
    have degree : residueDegree 𝔮 = residueDegree 𝔭 := Nat.dvd_right_iff_eq.1 fun n => by
      rw [← iff, ← fr'.pow_mem_iff (unram _ good), conj_pow, ComplexMultiplicationCharacters.conj_mem_iff]
    have := value 𝔮 _ good fr' i (degree ▸ (iff i).1 m)
    rwa [conj_pow, eq, hγ, degree] at this
  have divides {n t t'} (dvd : ∀ I : Ideal (𝓞 F), (Ideal.absNorm I : 𝓞 F) ^ n ∣ ψ (t • I) * ψ (t' • I)) :
      Divides n (inclusion Ω F).range (χ t * χ t') := ⟨bad, fun p φ hφ i m α mem => by
    rw [eigenvalues_of_one ((arχ t).isTrace.mul (arχ t').isTrace) (by simp [oneχ]) m, Multiset.mem_singleton] at mem
    obtain ⟨𝔭, k, rfl, -, rfl, e⟩ := values hφ m
    have card : Ideal.absNorm 𝔭.asIdeal = 𝔭.residueChar ^ residueDegree 𝔭 := card_residueField ..
    have := (isIntegral_div_iff j _ (pow_ne_zero n (card.trans_ne (pow_ne_zero _ hφ.prime.ne_zero)))).2 ((Nat.cast_pow ..).dvd.trans (dvd 𝔭.asIdeal))
    rw [mem, Pi.mul_apply, e, e, mul_right_comm, pow_mul, ← mul_pow, ← div_pow]
    exact .pow (by simpa [card, pow_mul] using this) k⟩
  refine ⟨{
    card_le := h.card_eq.le, σ, base := _, σ_base := base _ rfl, covers := fun σ' => ⟨.mk (σ'.comp j), ?_⟩
    bad, H := _, w := _, χ, arithmetic := arχ, one := oneχ, values := fun t => ⟨bad, fun p φ hφ i => ?_⟩
    conjugate := fun t t' => ⟨(γ t')⁻¹ * γ t, fun g => by simp [χ, mul_assoc]⟩
    not_divides := fun t ⟨bad', dvd⟩ => ?_, divides := fun ne => divides fun I => (pow_one _).dvd.trans (skew.dvd I ne) },
    fun (t : Gal(F/ℚ)) ι δ conj => ⟨t * c⁻¹, funext fun g => ?_, divides fun I => ?_⟩⟩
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
  · have restricts : AlgEquiv.restrictNormalHom F δ = c := AlgEquiv.ext fun x => (ι.comp (algebraMap F Ω)).injective <|
      (congrArg ι (δ.restrictNormal_commutes F x)).trans ((conj.eq _).trans (h.apply (ι.comp (algebraMap F Ω)) x).symm)
    have fixes (g : Gal(Ω/ℚ)) (one : AlgEquiv.restrictNormalHom F g = 1) : g ∈ (inclusion Ω F).range :=
      mem_range_inclusion_iff.2 fun x => (g.restrictNormal_commutes F x).symm.trans (congrArg _ (DFunLike.congr_fun one x))
    exact (congrArg τ (by group)).trans (ar.isTrace.conj _ (fixes (γ (t * c⁻¹) * δ * (γ t)⁻¹) (by simp [hγ, restricts])) _)
  · rw [← dual I (t * c⁻¹), inv_mul_cancel_right, mul_comm]

end FontaineMazurTheory.Weights
