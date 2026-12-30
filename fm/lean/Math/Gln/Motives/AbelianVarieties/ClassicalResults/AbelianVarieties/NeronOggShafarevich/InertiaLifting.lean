import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.RamificationInertia.Unramified

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂.Etale
open scoped Pointwise

theorem exists_smul_of_agree {A B C H : Type} [CommRing A] [CommRing B] [CommRing C] [IsDomain C] [Algebra A B] [Group H] [MulSemiringAction H B]
    [SMulCommClass H A B] [TopologicalSpace H] [CompactSpace H] [TotallyDisconnectedSpace H] [IsTopologicalGroup H] [TopologicalSpace B]
    [DiscreteTopology B] [ContinuousSMul H B] [Algebra.IsInvariant A B H] (ψ ψ' : B →+* C) (hs : Function.Surjective ψ)
    (hs' : Function.Surjective ψ') (h : ∀ a, ψ (algebraMap A B a) = ψ' (algebraMap A B a)) : ∃ g : H, ∀ x, ψ' (g • x) = ψ x := by
  have := RingHom.ker_isPrime ψ
  have := RingHom.ker_isPrime ψ'
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := A) (G := H) (RingHom.ker ψ) (RingHom.ker ψ') (by
    ext p
    simp only [Ideal.under, Ideal.mem_comap, RingHom.mem_ker, h])
  let χ : B →+* C := ψ'.comp (MulSemiringAction.toRingHom H B g)
  have hχ : Function.Surjective χ := hs'.comp (MulAction.surjective g)
  have hk : RingHom.ker ψ = RingHom.ker χ := Ideal.ext fun x => by
    change _ ↔ g • x ∈ RingHom.ker ψ'
    rw [hg, Ideal.smul_mem_pointwise_smul_iff]
  let e₁ := RingHom.quotientKerEquivOfSurjective hs
  let e₂ := (Ideal.quotEquivOfEq hk).trans (RingHom.quotientKerEquivOfSurjective hχ)
  have h₂ (x : B) : e₂ (Ideal.Quotient.mk _ x) = ψ' (g • x) := rfl
  let φ : (B ⧸ RingHom.ker ψ) ≃ₐ[A ⧸ (RingHom.ker ψ).under A] B ⧸ RingHom.ker ψ :=
    { __ := e₁.trans e₂.symm
      commutes' := fun a => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        change e₂.symm (ψ (algebraMap A B a)) = Ideal.Quotient.mk _ (algebraMap A B a)
        rw [RingEquiv.symm_apply_eq, h₂, smul_algebraMap, h] }
  obtain ⟨s, hs⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := H) ((RingHom.ker ψ).under A) (RingHom.ker ψ) φ
  refine ⟨g * s, fun x => ?_⟩
  have h₃ : Ideal.Quotient.mk _ ((s : H) • x) = e₂.symm (ψ x) := DFunLike.congr_fun hs (Ideal.Quotient.mk _ x)
  rw [mul_smul, ← h₂, h₃, RingEquiv.apply_symm_apply]

variable {R K L Ω : Type} [CommRing R] [Field K] [Field L] [Field Ω] [Algebra R K] [Algebra R L] [Algebra R Ω] [Algebra K L] [Algebra K Ω]
  [Algebra L Ω] [IsScalarTower R K L] [IsScalarTower R K Ω] [IsScalarTower K L Ω]

theorem exists_lift [IsGalois K Ω] (Q : Ideal (integralClosure R L)) [Q.IsPrime] (τ : L ≃ₐ[K] L) (hτ : ∀ x, τ • x - x ∈ Q) :
    ∃ (P : Ideal (integralClosure R Ω)) (σ : Ω ≃ₐ[K] Ω), P.IsPrime ∧ P.under R = Q.under R ∧ (∀ x, σ • x - x ∈ P) ∧
      ∀ y, σ (algebraMap L Ω y) = algebraMap L Ω (τ y) := by
  have : IsScalarTower R L Ω := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply R K L, ← IsScalarTower.algebraMap_apply K L, IsScalarTower.algebraMap_apply R K]
  have : IsGalois L Ω := .tower_top_of_isGalois K L Ω
  let i : integralClosure R L →ₐ[R] integralClosure R Ω := (IsScalarTower.toAlgHom R L Ω).mapIntegralClosure
  let := (i : integralClosure R L →+* integralClosure R Ω).toAlgebra
  have hi (x : integralClosure R L) : (algebraMap _ (integralClosure R Ω) x : Ω) = algebraMap L Ω x := rfl
  have : IsScalarTower R (integralClosure R L) (integralClosure R Ω) := .of_algebraMap_eq fun x => (i.commutes x).symm
  have : Algebra.IsIntegral (integralClosure R L) (integralClosure R Ω) := .tower_top R
  have : SMulCommClass (Ω ≃ₐ[L] Ω) (integralClosure R L) (integralClosure R Ω) := ⟨fun g a x => Subtype.ext (by
    change g (algebraMap L Ω a * x) = algebraMap L Ω a * g x
    rw [map_mul, AlgEquiv.commutes])⟩
  let : TopologicalSpace (integralClosure R Ω) := ⊥
  have : DiscreteTopology (integralClosure R Ω) := ⟨rfl⟩
  have : ContinuousSMul (Ω ≃ₐ[L] Ω) (integralClosure R Ω) := continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert stabilizer_isOpen_of_isIntegral (K := L) x.1 using 2
    ext g
    exact Subtype.ext_iff
  have : Algebra.IsInvariant (integralClosure R L) (integralClosure R Ω) (Ω ≃ₐ[L] Ω) := ⟨fun x hx => by
    obtain ⟨k, hk⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) x.1).2 fun g => congrArg Subtype.val (hx g)
    have : IsIntegral R k := by
      rw [← isIntegral_algebraMap_iff (B := Ω), hk]; exact x.2
    exact ⟨⟨k, this⟩, Subtype.ext hk⟩⟩
  obtain ⟨P, hP, hu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := integralClosure R Ω) Q (by
    intro x hx
    have : x = 0 := Subtype.ext ((map_eq_zero (algebraMap L Ω)).1 (congrArg Subtype.val hx))
    exact this ▸ Q.zero_mem)
  let g := τ.liftNormal Ω
  have hg (y : L) : g (algebraMap L Ω y) = algebraMap L Ω (τ y) := τ.liftNormal_commutes Ω y
  obtain ⟨s, hs⟩ := exists_smul_of_agree (A := integralClosure R L) (H := Ω ≃ₐ[L] Ω) (Ideal.Quotient.mk P)
    ((Ideal.Quotient.mk P).comp (MulSemiringAction.toRingHom _ _ g)) Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk_surjective.comp (MulAction.surjective g)) fun a => by
      have h1 : τ • a - a ∈ P.comap (algebraMap _ _) := hu.ge (hτ a)
      rw [Ideal.mem_comap, map_sub, ← Ideal.Quotient.eq] at h1
      rw [← h1]
      exact congrArg (Ideal.Quotient.mk P) (Subtype.ext (hg a).symm)
  refine ⟨P, g * s.restrictScalars K, hP, ?_, fun x => Ideal.Quotient.eq.1 (hs x), fun y => ?_⟩
  · rw [← hu]
    exact (Ideal.under_under _).symm
  · rw [← hg]
    exact congrArg g (s.commutes y)

theorem etale_of_inertia [IsDomain R] [IsDiscreteValuationRing R] [CharZero R] [IsFractionRing R K] [Finite (IsLocalRing.ResidueField R)]
    [FiniteDimensional K L] [IsGalois K L] (h : ∀ (Q : Ideal (integralClosure R L)) (τ : L ≃ₐ[K] L), Q.IsPrime →
      Q.under R = IsLocalRing.maximalIdeal R → (∀ x, τ • x - x ∈ Q) → τ = 1) : Algebra.Etale R (integralClosure R L) := by
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).2 (by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K))
  have : Module.Finite R (integralClosure R L) := IsIntegralClosure.finite R K L _
  have : IsDedekindDomain (integralClosure R L) := integralClosure.isDedekindDomain R K L
  have : IsFractionRing (integralClosure R L) L := integralClosure.isFractionRing_of_finite_extension K L
  have : IsGaloisGroup (L ≃ₐ[K] L) R (integralClosure R L) := .of_isFractionRing _ _ _ K L
  have : Module.Flat R (integralClosure R L) := inferInstance
  have : Algebra.FinitePresentation R (integralClosure R L) := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Algebra.FormallyUnramified R (integralClosure R L) := Algebra.formallyUnramified_iff_forall.2 fun ⟨Q, hQ⟩ => by
    rcases eq_or_ne Q ⊥ with rfl | h0
    · exact Algebra.isUnramifiedAt_bot
    have hm := hQ.isMaximal h0
    have hu : Q.under R = IsLocalRing.maximalIdeal R := IsLocalRing.eq_maximalIdeal inferInstance
    have : Finite (R ⧸ Q.under R) := by rw [hu]; exact ‹Finite (IsLocalRing.ResidueField R)›
    have : Finite (Q.under R).ResidueField := inferInstance
    refine Ideal.ramificationIdx_eq_one_iff.1 ?_
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx (Q.under R) Q (L ≃ₐ[K] L),
      ← Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[K] L) (Q.under R) Q, Subgroup.card_eq_one, Subgroup.eq_bot_iff_forall]
    exact fun τ hτ => h Q τ hQ hu hτ
  exact .of_formallyUnramified_of_flat

end AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂.Etale
