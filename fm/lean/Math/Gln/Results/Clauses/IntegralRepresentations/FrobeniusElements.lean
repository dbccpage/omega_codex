import Gln.Results.Clauses.IntegralRepresentations.IntermediateStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep
open NumberField IsDedekindDomain Polynomial Matrix
open scoped Pointwise

namespace FrobeniusElements
variable {K : Type} [Field K] {𝔓 𝔓' : Ideal (𝓞 (AlgebraicClosure K))} {g σ σ' : Gal K}

def Carries (g : Gal K) (𝔓 𝔓' : Ideal (𝓞 (AlgebraicClosure K))) : Prop := ∀ x, x ∈ 𝔓 ↔ g • x ∈ 𝔓'

theorem Carries.inv (h : Carries g 𝔓 𝔓') : Carries g⁻¹ 𝔓' 𝔓 := fun x => by rw [h, smul_inv_smul]

theorem Carries.inertia (h : Carries g 𝔓 𝔓') (hσ : InInertiaOf 𝔓 σ) : InInertiaOf 𝔓' (g * σ * g⁻¹) := fun x => by
  simpa only [smul_sub, smul_inv_smul, mul_smul] using (h _).1 (hσ (g⁻¹ • x))

theorem smulCommClass : SMulCommClass (Gal K) (𝓞 K) (𝓞 (AlgebraicClosure K)) where
  smul_comm g a x := by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
    congr 1
    exact RingOfIntegers.ext (g.commutes (a : K))

theorem continuousSMul [TopologicalSpace (𝓞 (AlgebraicClosure K))] [DiscreteTopology (𝓞 (AlgebraicClosure K))] :
    ContinuousSMul (Gal K) (𝓞 (AlgebraicClosure K)) := by
  refine continuousSMul_iff_stabilizer_isOpen.2 fun x => ?_
  convert stabilizer_isOpen_of_isIntegral (K := K) (x : AlgebraicClosure K) using 1
  ext g
  exact RingOfIntegers.ext_iff

variable [NumberField K] {v : Place K}

theorem isInvariant : Algebra.IsInvariant (𝓞 K) (𝓞 (AlgebraicClosure K)) (Gal K) where
  isInvariant x hx := by
    obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (x : AlgebraicClosure K)).2
      fun g => congrArg RingOfIntegers.val (hx g)
    have hi : IsIntegral ℤ (algebraMap K (AlgebraicClosure K) a) := ha ▸ x.isIntegral_coe
    exact ⟨⟨a, hi.tower_bot (algebraMap K (AlgebraicClosure K)).injective⟩, RingOfIntegers.ext ha⟩

theorem exists_prime (v : Place K) : ∃ 𝔓, IsPrimeOver 𝔓 v := by
  obtain ⟨𝔓, h, h'⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (AlgebraicClosure K)) v.asIdeal
  exact ⟨𝔓, h.isPrime, h'⟩

theorem exists_carries (h : IsPrimeOver 𝔓 v) (h' : IsPrimeOver 𝔓' v) : ∃ g : Gal K, Carries g 𝔓 𝔓' := by
  let _ : TopologicalSpace (𝓞 (AlgebraicClosure K)) := ⊥
  have : DiscreteTopology (𝓞 (AlgebraicClosure K)) := ⟨rfl⟩
  have := continuousSMul (K := K)
  have := smulCommClass (K := K)
  have := isInvariant (K := K)
  have := h.1
  have := h'.1
  obtain ⟨g, rfl⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := 𝓞 K) (G := Gal K) 𝔓 𝔓'
    (h.2.over.symm.trans h'.2.over)
  exact ⟨g, fun x => Ideal.smul_mem_pointwise_smul_iff.symm⟩

attribute [local instance] Ideal.Quotient.field in
theorem exists_residue_frobenius {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B] (P : Ideal A)
    (Q : Ideal B) [P.IsMaximal] [Q.IsPrime] [Q.LiesOver P] [Finite (A ⧸ P)] :
    ∃ φ : (B ⧸ Q) ≃ₐ[A ⧸ P] B ⧸ Q, ∀ x, φ x = x ^ Nat.card (A ⧸ P) := by
  have : Q.IsMaximal := .of_liesOver_isMaximal Q P
  have := Fintype.ofFinite (A ⧸ P)
  exact ⟨FiniteField.frobeniusAlgEquivOfAlgebraic (A ⧸ P) (B ⧸ Q), fun x => by rw [Nat.card_eq_fintype_card]; rfl⟩

theorem norm_ne_zero (v : Place K) : norm v ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot

theorem exists_frobenius (h : IsPrimeOver 𝔓 v) : ∃ σ, IsFrobeniusOf 𝔓 v σ := by
  let _ : TopologicalSpace (𝓞 (AlgebraicClosure K)) := ⊥
  have : DiscreteTopology (𝓞 (AlgebraicClosure K)) := ⟨rfl⟩
  have := continuousSMul (K := K)
  have := smulCommClass (K := K)
  have := isInvariant (K := K)
  obtain ⟨_, _⟩ := h
  have : Finite (𝓞 K ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero (norm_ne_zero v)
  obtain ⟨φ, hφ⟩ := exists_residue_frobenius v.asIdeal 𝔓
  obtain ⟨σ, rfl⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Gal K) v.asIdeal 𝔓 φ
  refine ⟨σ, fun x => ?_⟩
  rw [← Ideal.Quotient.eq, map_pow]
  exact hφ (Ideal.Quotient.mk 𝔓 x)

theorem Carries.frobenius (h : Carries g 𝔓 𝔓') (hσ : IsFrobeniusOf 𝔓 v σ) : IsFrobeniusOf 𝔓' v (g * σ * g⁻¹) := fun x => by
  simpa only [smul_sub, smul_pow', smul_inv_smul, mul_smul] using (h _).1 (hσ (g⁻¹ • x))

theorem carries_self (h : IsPrimeOver 𝔓 v) (hσ : IsFrobeniusOf 𝔓 v σ) : Carries σ 𝔓 𝔓 := fun x => by
  rw [← h.1.pow_mem_iff_mem (norm v) (norm_ne_zero v).bot_lt (r := x), ← Ideal.Quotient.eq_zero_iff_mem,
    ← Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq.2 (hσ x)]

theorem inertia_mul_inv (hσ : IsFrobeniusOf 𝔓 v σ) (hσ' : IsFrobeniusOf 𝔓 v σ') : InInertiaOf 𝔓 (σ * σ'⁻¹) := fun x => by
  simpa only [mul_smul, smul_inv_smul, sub_sub_sub_cancel_right] using 𝔓.sub_mem (hσ (σ'⁻¹ • x)) (hσ' (σ'⁻¹ • x))

section
omit [NumberField K]
variable {ℓ n : ℕ} [Fact ℓ.Prime] (ρ : Rep K ℓ n)

theorem mat_mulVec (a b : Gal K) (x) : ρ.mat a *ᵥ (ρ.mat b *ᵥ x) = ρ.mat (a * b) *ᵥ x := by
  simp only [Rep.mat, map_mul, Units.val_mul, mulVec_mulVec]

theorem mat_one : ρ.mat 1 = 1 := by simp only [Rep.mat, map_one, Units.val_one]

def coinvariantMap (h : Carries g 𝔓 𝔓') :
    ((Fin n → PadicAlgCl ℓ) ⧸ ρ.augmentation 𝔓) →ₗ[PadicAlgCl ℓ] (Fin n → PadicAlgCl ℓ) ⧸ ρ.augmentation 𝔓' :=
  Submodule.mapQ _ _ (ρ.mat g).mulVecLin <| Submodule.span_le.2 <| by
    rintro _ ⟨τ, x, hτ, rfl⟩
    refine Submodule.mem_comap.2 (Submodule.subset_span ⟨g * τ * g⁻¹, ρ.mat g *ᵥ x, h.inertia hτ, ?_⟩)
    rw [mulVecLin_apply, mulVec_sub, mat_mulVec, mat_mulVec, inv_mul_cancel_right]

theorem coinvariantMap_mkQ (h : Carries g 𝔓 𝔓') (x) :
    coinvariantMap ρ h ((ρ.augmentation 𝔓).mkQ x) = (ρ.augmentation 𝔓').mkQ (ρ.mat g *ᵥ x) := rfl

theorem coinvariantMap_bijective (h : Carries g 𝔓 𝔓') : Function.Bijective (coinvariantMap ρ h) := by
  refine Function.bijective_iff_has_inverse.2 ⟨coinvariantMap ρ h.inv, fun x => ?_, fun x => ?_⟩ <;>
  · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    simp only [coinvariantMap_mkQ, mat_mulVec, inv_mul_cancel, mul_inv_cancel, mat_one, one_mulVec]

end

theorem charpoly_eq_of_comm {k V W : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup W]
    [Module k W] [FiniteDimensional k W] (e : V →ₗ[k] W) (he : Function.Bijective e) {f : Module.End k V} {f' : Module.End k W}
    (h : ∀ x, f' (e x) = e (f x)) : f'.charpoly = f.charpoly := by
  rw [← (LinearEquiv.ofBijective e he).charpoly_conj f]
  congr 1
  ext x
  obtain ⟨x, rfl⟩ := (LinearEquiv.ofBijective e he).surjective x
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact h x

variable {ℓ n : ℕ} [Fact ℓ.Prime] (ρ : Rep K ℓ n)

theorem isLocalPolynomial_iff (h : IsPrimeOver 𝔓 v) (hσ : IsFrobeniusOf 𝔓 v σ) (P) :
    ρ.IsLocalPolynomial v P ↔ P = (coinvariantMap ρ (carries_self h hσ)).charpoly := by
  constructor
  · intro hP
    obtain ⟨f, hf, rfl⟩ := hP 𝔓 σ h hσ
    congr 1
    exact Submodule.linearMap_qext _ (LinearMap.ext hf)
  · rintro rfl 𝔓' σ' h' hσ'
    obtain ⟨g, hg⟩ := exists_carries h h'
    refine ⟨coinvariantMap ρ (carries_self h' hσ'), fun _ => rfl, charpoly_eq_of_comm _ (coinvariantMap_bijective ρ hg) fun x => ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    simp only [coinvariantMap_mkQ, mat_mulVec]
    refine (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨_, ρ.mat (g * σ) *ᵥ x, inertia_mul_inv hσ' (hg.frobenius hσ), ?_⟩)
    rw [mat_mulVec, show σ' * (g * σ * g⁻¹)⁻¹ * (g * σ) = σ' * g by group]

theorem existsUnique_localPolynomial (v : Place K) : ∃! P, ρ.IsLocalPolynomial v P := by
  obtain ⟨𝔓, h⟩ := exists_prime v
  obtain ⟨σ, hσ⟩ := exists_frobenius h
  simp only [isLocalPolynomial_iff ρ h hσ, existsUnique_eq]

theorem isLocalPolynomial (v : Place K) : ρ.IsLocalPolynomial v (ρ.localPolynomial v) :=
  Classical.epsilon_spec (existsUnique_localPolynomial ρ v).exists

theorem localPolynomial_eq (hv : IsUnramifiedAt ρ.toHom v) (hσ : IsFrobenius v σ) : ρ.localPolynomial v = (ρ.mat σ).charpoly := by
  obtain ⟨𝔓, h, hσ⟩ := hσ
  obtain ⟨f, hf, hP⟩ := isLocalPolynomial ρ v 𝔓 σ h hσ
  have h0 : ρ.augmentation 𝔓 = ⊥ := Submodule.span_eq_bot.2 <| by
    rintro _ ⟨τ, x, hτ, rfl⟩
    rw [Rep.mat, hv 𝔓 h τ hτ, Units.val_one, one_mulVec, sub_self]
  rw [← hP, ← charpoly_mulVecLin]
  exact charpoly_eq_of_comm (ρ.augmentation 𝔓).mkQ
    ⟨LinearMap.ker_eq_bot.1 ((Submodule.ker_mkQ _).trans h0), Submodule.mkQ_surjective _⟩ hf

end FrobeniusElements

theorem frobenius : St_frobenius := fun _ _ _ v =>
  ⟨FrobeniusElements.exists_prime v, fun _ => FrobeniusElements.exists_frobenius, fun _ _ => FrobeniusElements.exists_carries⟩

theorem «local» : St_local := fun _ _ _ _ _ _ ρ v =>
  ⟨FrobeniusElements.existsUnique_localPolynomial ρ v, fun _ => FrobeniusElements.localPolynomial_eq ρ⟩

end MainClauses.IntegralRep
