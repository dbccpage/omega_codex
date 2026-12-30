import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Specialisation.SteinitzRelative
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open scoped Pointwise

theorem exists_algHom_extend {C A B : Type} [Field C] [IsAlgClosed C] [CommRing A] [CommRing B] [IsDomain B] [Algebra C A] [Algebra C B]
    (i : A →ₐ[C] B) (hi : Function.Injective i) (hI : (i : A →+* B).IsIntegral) (ev : A →ₐ[C] C) :
    ∃ φ : B →ₐ[C] C, φ.comp i = ev := by
  let := (i : A →+* B).toAlgebra
  have : Algebra.IsIntegral A B := ⟨hI⟩
  have : (RingHom.ker ev).IsPrime := RingHom.ker_isPrime ev
  obtain ⟨Q, hQ, hu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := B) (RingHom.ker ev) (by
    rw [(RingHom.injective_iff_ker_eq_bot (algebraMap A B)).1 hi]; exact bot_le)
  have h (a : A) : algebraMap C (B ⧸ Q) (ev a) = Ideal.Quotient.mk Q (i a) := by
    have : algebraMap C A (ev a) - a ∈ Q.under A := by rw [hu, RingHom.mem_ker]; simp
    have h2 : i (algebraMap C A (ev a) - a) ∈ Q := this
    rw [map_sub, AlgHom.commutes] at h2
    exact Ideal.Quotient.eq.2 h2
  have : Algebra.IsIntegral C (B ⧸ Q) := ⟨fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact IsIntegral.map_of_comp_eq (ev : A →+* C) (Ideal.Quotient.mk Q) (RingHom.ext h) (hI x)⟩
  let l : (B ⧸ Q) →ₐ[C] C := IsAlgClosed.lift
  refine ⟨l.comp (Ideal.Quotient.mkₐ C Q), AlgHom.ext fun a => ?_⟩
  change l (Ideal.Quotient.mk Q (i a)) = _
  rw [← h, AlgHom.commutes]
  rfl

theorem exists_gal_of_agree {P K L C : Type} [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [Field K] [Field L] [Field C]
    [Algebra P K] [IsFractionRing P K] [Algebra K L] [Algebra P L] [IsScalarTower P K L] [IsGalois K L]
    (ψ ψ' : integralClosure P L →+* C) (h : ∀ p, ψ (algebraMap P _ p) = ψ' (algebraMap P _ p))
    (hs : ∀ c, ∃ p, ψ (algebraMap P _ p) = c) :
    ∃ g : L ≃ₐ[K] L, ∀ x y : integralClosure P L, y.1 = g x.1 → ψ y = ψ' x := by
  have fx (g : L ≃ₐ[K] L) (p : P) : g (algebraMap P L p) = algebraMap P L p := by
    rw [IsScalarTower.algebraMap_apply P K L, AlgEquiv.commutes]
  have : SMulCommClass (L ≃ₐ[K] L) P L := ⟨fun g p x => by
    simp only [AlgEquiv.smul_def, Algebra.smul_def, map_mul, fx]⟩
  let : TopologicalSpace (integralClosure P L) := ⊥
  have : DiscreteTopology (integralClosure P L) := ⟨rfl⟩
  have : ContinuousSMul (L ≃ₐ[K] L) (integralClosure P L) := continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert stabilizer_isOpen_of_isIntegral (K := K) x.1 using 2
    ext g
    exact Subtype.ext_iff
  have : Algebra.IsInvariant P (integralClosure P L) (L ≃ₐ[K] L) := ⟨fun x hx => by
    obtain ⟨k, hk⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) x.1).2 fun g => congrArg Subtype.val (hx g)
    have : IsIntegral P k := by
      rw [← isIntegral_algebraMap_iff (B := L), hk]; exact x.2
    obtain ⟨p, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
    exact ⟨p, Subtype.ext ((IsScalarTower.algebraMap_apply P K L p).trans hk)⟩⟩
  have := RingHom.ker_isPrime ψ
  have := RingHom.ker_isPrime ψ'
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := P) (G := L ≃ₐ[K] L)
    (RingHom.ker ψ') (RingHom.ker ψ) (by
      ext p
      simp only [Ideal.under, Ideal.mem_comap, RingHom.mem_ker, h])
  refine ⟨g, fun x y hy => ?_⟩
  obtain ⟨p, hp⟩ := hs (ψ' x)
  have h1 : x - algebraMap P _ p ∈ RingHom.ker ψ' := by rw [RingHom.mem_ker, map_sub, ← h, hp, sub_self]
  have h2 : g • (x - algebraMap P _ p) ∈ RingHom.ker ψ := by rw [hg]; exact Ideal.smul_mem_pointwise_smul _ _ _ h1
  have h3 : g • (x - algebraMap P _ p) = y - algebraMap P _ p := by
    apply Subtype.ext
    change g (x.1 - algebraMap P L p) = y.1 - algebraMap P L p
    rw [map_sub, fx, hy]
  rwa [h3, RingHom.mem_ker, map_sub, hp, sub_eq_zero] at h2

theorem exists_aut_of_agree {P Ω C : Type} [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [CharZero P] [Field Ω] [IsAlgClosed Ω]
    [Field C] [Algebra P Ω] [FaithfulSMul P Ω] (ψ ψ' : integralClosure P Ω →+* C)
    (h : ∀ p, ψ (algebraMap P _ p) = ψ' (algebraMap P _ p)) (hs : ∀ c, ∃ p, ψ (algebraMap P _ p) = c) :
    ∃ g : Ω ≃+* Ω, (∀ p, g (algebraMap P Ω p) = algebraMap P Ω p) ∧
      ∀ x y : integralClosure P Ω, y.1 = g x.1 → ψ y = ψ' x := by
  let := FractionRing.liftAlgebra P Ω
  let L := algebraicClosure (FractionRing P) Ω
  let v : L →ₐ[P] Ω := L.val.restrictScalars P
  let k : integralClosure P L →ₐ[P] integralClosure P Ω :=
    (v.comp (integralClosure P L).val).codRestrict _ fun x => IsIntegral.map v x.2
  have sj (x : integralClosure P Ω) : ∃ x', k x' = x :=
    ⟨⟨⟨x.1, mem_algebraicClosure_iff'.2 (IsIntegral.tower_top x.2)⟩,
      (isIntegral_algHom_iff v Subtype.val_injective).1 x.2⟩, rfl⟩
  obtain ⟨g, hg⟩ := exists_gal_of_agree (K := FractionRing P) (ψ.comp k.toRingHom) (ψ'.comp k.toRingHom)
    (fun p => by simpa using h p) (fun c => (hs c).imp fun p hp => by simpa using hp)
  obtain ⟨Φ, hΦ⟩ := exists_ringAut_extend Ω g.toRingEquiv
  refine ⟨Φ, fun p => ?_, fun x y hy => ?_⟩
  · rw [IsScalarTower.algebraMap_apply P (FractionRing P) Ω, IsScalarTower.algebraMap_apply (FractionRing P) L Ω, hΦ]
    exact congrArg _ (g.commutes _)
  · obtain ⟨x, rfl⟩ := sj x
    obtain ⟨y, rfl⟩ := sj y
    exact hg x y (Subtype.ext (hy.trans (hΦ x.1)))

theorem isIntegral_of_above {P Ω : Type} [CommRing P] [Field Ω] [Algebra P Ω] (τ : P →+* P) (Φ : Ω ≃+* Ω)
    (h : ∀ p, Φ (algebraMap P Ω p) = algebraMap P Ω (τ p)) {x : Ω} (hx : IsIntegral P x) : IsIntegral P (Φ x) :=
  IsIntegral.map_of_comp_eq τ (Φ : Ω →+* Ω) (RingHom.ext fun p => (h p).symm) hx

theorem exists_lift {P Ω C : Type} [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [CharZero P] [Field Ω] [IsAlgClosed Ω]
    [Field C] [Algebra P Ω] [FaithfulSMul P Ω] (φ : integralClosure P Ω →+* C) (hs : ∀ c, ∃ p, φ (algebraMap P _ p) = c)
    (τ : P ≃+* P) (σ : C ≃+* C) (h : ∀ p, φ (algebraMap P _ (τ p)) = σ (φ (algebraMap P _ p))) :
    ∃ Φ : Ω ≃+* Ω, (∀ p, Φ (algebraMap P Ω p) = algebraMap P Ω (τ p)) ∧
      ∀ x y : integralClosure P Ω, y.1 = Φ x.1 → φ y = σ (φ x) := by
  obtain ⟨Φ, hΦ⟩ := exists_ringAut_extend Ω τ
  let k : integralClosure P Ω →+* integralClosure P Ω :=
    ((Φ : Ω →+* Ω).comp (integralClosure P Ω).val.toRingHom).codRestrict _ fun x => isIntegral_of_above (τ : P →+* P) Φ hΦ x.2
  have hk (p : P) : k (algebraMap P _ p) = algebraMap P _ (τ p) := Subtype.ext (hΦ p)
  obtain ⟨g, hg, hg'⟩ := exists_aut_of_agree (φ.comp k) ((σ : C →+* C).comp φ)
    (fun p => by rw [RingHom.comp_apply, hk, h]; rfl) (fun c => by
      obtain ⟨p, hp⟩ := hs c
      exact ⟨τ.symm p, by rw [RingHom.comp_apply, hk, RingEquiv.apply_symm_apply, hp]⟩)
  refine ⟨g.trans Φ, fun p => by rw [RingEquiv.trans_apply, hg, hΦ], fun x y hy => ?_⟩
  have := hg' x ⟨g x.1, isIntegral_of_above (RingHom.id P) g hg x.2⟩ rfl
  exact (congrArg φ (Subtype.ext hy)).trans this

end AbelianMotives.ClassicalResults₂.HalfTwist₂
