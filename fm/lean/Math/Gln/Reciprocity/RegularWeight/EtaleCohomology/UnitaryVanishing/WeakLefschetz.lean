import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.CoverContext
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.GeometricData
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.WeakLefschetz
import Gln.Functoriality.SmallRank.Schemes.Correspondences.Compactification
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.UniformisedVarieties
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.TraceExtension
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace IwahoriModel
namespace AlgebraicClosureValuationRings
open EtaleCohomologyTheory.Van
abbrev RatAlgebraicClosure : Type := AlgebraicClosure ℚ
theorem prime_valuationSubring_eq_bot_or_maximalIdeal (P : Ideal (𝓞 RatAlgebraicClosure)) [P.IsMaximal] (𝔭 : Ideal (Tr.VS P)) (h𝔭 : 𝔭.IsPrime) :
    𝔭 = ⊥ ∨ 𝔭 = maximalIdeal (Tr.VS P) := by
  rcases Tr.two P (𝔭.comap (Tr.eqv P)) (Ideal.comap_isPrime _ _) with h0 | h1
  · left
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    have h : (Tr.eqv P).symm x ∈ 𝔭.comap (Tr.eqv P) := by
      rw [Ideal.mem_comap, RingEquiv.apply_symm_apply]; exact hx
    rw [h0, Ideal.mem_bot] at h
    simpa using h
  · right
    refine le_antisymm (le_maximalIdeal h𝔭.ne_top) fun x hx => ?_
    have h : (Tr.eqv P).symm x ∈ maximalIdeal (UnitarySimilitudeShimura.ClosureValuationRing P) := by
      simpa [mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff] using hx
    rw [← h1, Ideal.mem_comap] at h
    simpa using h
theorem isOpenImmersion_spec_valuationSubring (P : Ideal (𝓞 RatAlgebraicClosure)) [P.IsMaximal] : IsOpenImmersion (specMapOfRingHom₂ (algebraMap (Tr.VS P) RatAlgebraicClosure)) := by
  have hT := trait_OP' P
  have := hT.op
  let e : Tr.VS P ≃+* UnitarySimilitudeShimura.ClosureValuationRing P := (Tr.eqv P).symm
  have hc : algebraMap (Tr.VS P) RatAlgebraicClosure = (algebraMap (UnitarySimilitudeShimura.ClosureValuationRing P) RatAlgebraicClosure).comp (e : Tr.VS P →+* UnitarySimilitudeShimura.ClosureValuationRing P) := by
    ext x
    obtain ⟨y, rfl⟩ := (Tr.eqv P).surjective x
    simp [e]
    rfl
  have hi : IsIso (CommRingCat.ofHom (e : Tr.VS P →+* UnitarySimilitudeShimura.ClosureValuationRing P)) := inferInstanceAs (IsIso e.toCommRingCatIso.hom)
  have hs : specMapOfRingHom₂ (algebraMap (Tr.VS P) RatAlgebraicClosure) =
      specMapOfRingHom₂ (algebraMap (UnitarySimilitudeShimura.ClosureValuationRing P) RatAlgebraicClosure) ≫ specMapOfRingHom₂ (e : Tr.VS P →+* UnitarySimilitudeShimura.ClosureValuationRing P) := by
    rw [hc, specMapOfRingHom₂, specMapOfRingHom₂, specMapOfRingHom₂, ← Spec.map_comp, CommRingCat.ofHom_comp]
  rw [hs]
  infer_instance
theorem trait_valuationSubring (P : Ideal (𝓞 RatAlgebraicClosure)) [P.IsMaximal] : EtaleCohomologyTheory.Trait (Tr.VS P) RatAlgebraicClosure := by
  have hc : IsAlgClosed (ResidueField (Tr.VS P)) := ValuationSubring.isAlgClosed_residueField _
  exact {
    toHenselianLocalRing := ValuationSubring.henselianLocalRing_of_isAlgClosed _
    sep := inferInstance
    dom := inferInstance
    fr := inferInstance
    icl := inferInstance
    cl := inferInstance
    cl' := hc
    two := prime_valuationSubring_eq_bot_or_maximalIdeal P
    op := isOpenImmersion_spec_valuationSubring P }
theorem trait_exists (ℓ : ℕ) (hℓ : ℓ.Prime) : ∃ (𝒪 : ValuationSubring RatAlgebraicClosure) (_ : EtaleCohomologyTheory.Trait 𝒪 RatAlgebraicClosure),
    (ℓ : 𝒪) ∈ maximalIdeal 𝒪 := by
  have hpr : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.1 hℓ
  have hmx : (Ideal.span {(ℓ : ℤ)}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hpr.irreducible
  have hk : RingHom.ker (algebraMap ℤ (𝓞 RatAlgebraicClosure)) ≤ Ideal.span {(ℓ : ℤ)} := by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (RingHom.injective_int (algebraMap ℤ (𝓞 RatAlgebraicClosure)))]
    exact bot_le
  obtain ⟨P, hP, hc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 RatAlgebraicClosure) (Ideal.span {(ℓ : ℤ)}) hk
  have hmem : (ℓ : 𝓞 RatAlgebraicClosure) ∈ P := by
    have h : (ℓ : ℤ) ∈ P.comap (algebraMap ℤ (𝓞 RatAlgebraicClosure)) := hc ▸ Ideal.mem_span_singleton_self _
    simpa [Ideal.mem_comap] using h
  refine ⟨Tr.VS P, trait_valuationSubring P, ?_⟩
  have h1 : algebraMap (𝓞 RatAlgebraicClosure) (UnitarySimilitudeShimura.ClosureValuationRing P) ℓ ∈ maximalIdeal (UnitarySimilitudeShimura.ClosureValuationRing P) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P _).2 hmem
  rw [map_natCast, mem_maximalIdeal, mem_nonunits_iff] at h1
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  refine h1 ?_
  have h2 := hu.map (Tr.eqv P).symm
  rwa [map_natCast] at h2
theorem unit_int (𝒪 : ValuationSubring RatAlgebraicClosure) {ℓ : ℕ} (hℓ : ℓ.Prime) (hm : (ℓ : 𝒪) ∈ maximalIdeal 𝒪) {N : ℤ}
    (hd : ¬ (ℓ : ℤ) ∣ N) : IsUnit (N : 𝒪) := by
  by_contra h
  have hN : (N : 𝒪) ∈ maximalIdeal 𝒪 := (mem_maximalIdeal _).2 h
  obtain ⟨u, v, huv⟩ := (Nat.prime_iff_prime_int.1 hℓ).irreducible.coprime_iff_not_dvd.2 hd
  have h1 := congrArg (Int.cast : ℤ → 𝒪) huv
  push_cast at h1
  exact (maximalIdeal.isMaximal 𝒪).ne_top ((Ideal.eq_top_iff_one _).2
    (h1 ▸ add_mem (Ideal.mul_mem_left _ _ hm) (Ideal.mul_mem_left _ _ hN)))
theorem mem_of_int (𝒪 : ValuationSubring RatAlgebraicClosure) {x : RatAlgebraicClosure} (h : IsIntegral ℤ x) : x ∈ 𝒪 := by
  have h' : IsIntegral 𝒪 x := h.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h'
  exact hy ▸ y.2
theorem exists_den (T : Finset RatAlgebraicClosure) : ∃ N : ℤ, N ≠ 0 ∧ ∀ x ∈ T, IsIntegral ℤ ((N : RatAlgebraicClosure) * x) := by
  have hI : ∀ n : ℤ, IsIntegral ℤ (n : RatAlgebraicClosure) := fun n => by
    simpa using isIntegral_algebraMap (R := ℤ) (A := RatAlgebraicClosure) (x := n)
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert a s _ ih =>
    obtain ⟨N, hN, h⟩ := ih
    obtain ⟨y, hy, hz⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ RatAlgebraicClosure).2
      (Algebra.IsAlgebraic.isAlgebraic a)).exists_integral_multiple
    have hz' : IsIntegral ℤ ((y : RatAlgebraicClosure) * a) := by simpa [zsmul_eq_mul] using hz
    refine ⟨N * y, mul_ne_zero hN hy, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [Int.cast_mul, mul_assoc]
      exact (hI N).mul hz'
    · rw [Int.cast_mul, mul_comm (N : RatAlgebraicClosure), mul_assoc]
      exact (hI y).mul (h x hx)
theorem range_mem {R : Type} [CommRing R] (ψ : R →+* RatAlgebraicClosure) {s : Finset R} (hs : Algebra.adjoin ℤ (s : Set R) = ⊤)
    (𝒪 : ValuationSubring RatAlgebraicClosure) (h : ∀ x ∈ s, ψ x ∈ 𝒪) (r : R) : ψ r ∈ 𝒪 := by
  have hr : r ∈ Algebra.adjoin ℤ (s : Set R) := hs ▸ Algebra.mem_top
  induction hr using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap n => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
theorem unit_almost (R : Type) [CommRing R] [Algebra.FiniteType ℤ R] (ψ : R →+* RatAlgebraicClosure) (r : R) (hr : ψ r ≠ 0) :
    ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → ∀ 𝒪 : ValuationSubring RatAlgebraicClosure, (ℓ : 𝒪) ∈ maximalIdeal 𝒪 →
      ∃ ρ : R →+* 𝒪, 𝒪.subtype.comp ρ = ψ ∧ IsUnit (ρ r) := by
  classical
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℤ R).FG)
  obtain ⟨N, hN, hI⟩ := exists_den (insert (ψ r)⁻¹ (s.image ψ))
  refine ⟨N.natAbs.primeFactors, fun ℓ hℓ hb 𝒪 hm => ?_⟩
  have hd : ¬ (ℓ : ℤ) ∣ N := fun h =>
    hb (Nat.mem_primeFactors.2 ⟨hℓ, Int.natCast_dvd.1 h, Int.natAbs_ne_zero.2 hN⟩)
  obtain ⟨v, hv⟩ := (unit_int 𝒪 hℓ hm hd).exists_left_inv
  have hv' : (v : RatAlgebraicClosure) * (N : RatAlgebraicClosure) = 1 := by simpa using congrArg (Subtype.val) hv
  have hmem : ∀ x ∈ insert (ψ r)⁻¹ (s.image ψ), x ∈ 𝒪 := fun x hx => by
    have h1 := mul_mem v.2 (mem_of_int 𝒪 (hI x hx))
    rwa [← mul_assoc, hv', one_mul] at h1
  have hR := range_mem ψ hs 𝒪 fun x hx => hmem _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ψ hx))
  refine ⟨ψ.codRestrict 𝒪 hR, by ext; rfl, IsUnit.of_mul_eq_one ⟨(ψ r)⁻¹, hmem _ (Finset.mem_insert_self _ _)⟩ ?_⟩
  exact Subtype.ext (mul_inv_cancel₀ hr)
end AlgebraicClosureValuationRings
theorem traitQ : AlgebraicValuationRingsAbovePrime := ⟨AlgebraicClosureValuationRings.trait_exists, fun R _ _ ψ r hr => AlgebraicClosureValuationRings.unit_almost R ψ r hr⟩
theorem injOfOf : InjOfOf := by
  intro p _ hV κ _ _ n Z h _ U₀ hl hC Y₀ i _ hi b hb
  have := _root_.MiddleDegreeVanishing.IdealConjugateAction.coefZMod p
  exact _root_.DerivedPatching.weakLefschetz_holds (ZMod p) p n hV κ hl Z h U₀ hC i hi b hb
end IwahoriModel
