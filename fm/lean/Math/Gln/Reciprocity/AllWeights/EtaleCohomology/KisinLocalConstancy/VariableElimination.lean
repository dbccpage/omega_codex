import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.DiscCyclicCovers
import Gln.Reciprocity.AllWeights.RigidGeometry.BoundedFunctions.MeromorphicAlgebraicFunctions

noncomputable section

open IntermediateField

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {ℓ : ℕ} [Fact ℓ.Prime] {A : Type} [CommRing A] (𝓕 : Family ℓ A)
  {k Ω : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

namespace Trivial

theorem isAlgebraic_of_le {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {K L : IntermediateField k Ω} (le : K ≤ L)
    [Algebra.IsAlgebraic K Ω] : Algebra.IsAlgebraic L Ω := by
  letI := (inclusion le).toRingHom.toAlgebra
  haveI : IsScalarTower K L Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.IsAlgebraic.tower_top (K := K) L

omit [CharZero k] in
theorem exists_of_algebraic [Algebra.IsAlgebraic k Ω] (a : A →+* Ω) :
    ∃ (b : A →+* k) (e : 𝓕.T a ≃ₗ[ℤ_[ℓ]] 𝓕.T b), ∀ (γ : Ω →+* Ω) (γ₀ : k →+* k),
      (∀ x, γ (algebraMap k Ω x) = algebraMap k Ω (γ₀ x)) → 𝓕.Matches e γ γ₀ := by
  let σ : k ≃+* Ω := RingEquiv.ofBijective (algebraMap k Ω) IsAlgClosed.algebraMap_bijective_of_isIntegral
  let b : A →+* k := (σ.symm : Ω →+* k).comp a
  have hb : (algebraMap k Ω).comp b = a := RingHom.ext fun x => σ.apply_symm_apply (a x)
  let e := LinearEquiv.ofBijective _ (𝓕.closed _ hb)
  refine ⟨b, e.symm, fun γ γ₀ comm h => ?_⟩
  have comm' : γ.comp (algebraMap k Ω) = (algebraMap k Ω).comp γ₀ := RingHom.ext comm
  have h₁ : (γ.comp (algebraMap k Ω)).comp b = a := by rw [RingHom.comp_assoc, hb, h]
  have h₂ : ((algebraMap k Ω).comp γ₀).comp b = a := comm' ▸ h₁
  have h₀ : γ₀.comp b = b := RingHom.ext fun x => (algebraMap k Ω).injective
    ((DFunLike.congr_fun h₂ x).trans (DFunLike.congr_fun hb x).symm)
  refine ⟨h₀, fun t => ?_⟩
  obtain ⟨s, rfl⟩ := e.surjective t
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq]
  exact DFunLike.congr_fun
    ((𝓕.map_comp hb h h₁).symm.trans ((map_congr 𝓕 comm' h₁ h₂).trans (𝓕.map_comp h₀ hb h₂))) s

end Trivial

theorem Family.exists_step [Algebra ℚ A] [Algebra.FiniteType ℚ A] (ne : ℓ ≠ p) (ι : Ω →+* 𝕂) {τ : Ω} {τ₀ : ℚ_[p]}
    (rational : ι τ = algebraMap ℚ_[p] 𝕂 τ₀) [Algebra.IsAlgebraic k⟮τ⟯ Ω] (a : A →+* Ω) :
    ∃ (b : A →+* k) (e : 𝓕.T a ≃ₗ[ℤ_[ℓ]] 𝓕.T b), ∀ (g : Gal(𝕂/ℚ_[p])) (γ : Ω ≃+* Ω) (γ₀ : k ≃+* k),
      (∀ x, ι (γ x) = g (ι x)) → (∀ x, γ (algebraMap k Ω x) = algebraMap k Ω (γ₀ x)) →
      𝓕.Matches e (γ : Ω →+* Ω) (γ₀ : k →+* k) := by
  classical
  by_cases out : τ ∈ Set.range (algebraMap k Ω)
  · have : Algebra.IsAlgebraic k k⟮τ⟯ := by
      obtain ⟨x, rfl⟩ := out
      exact isAlgebraic_adjoin_simple isIntegral_algebraMap
    have : Algebra.IsAlgebraic k Ω := Algebra.IsAlgebraic.trans k k⟮τ⟯ Ω
    obtain ⟨b, e, he⟩ := Trivial.exists_of_algebraic (k := k) 𝓕 a
    exact ⟨b, e, fun g γ γ₀ _ comm => he _ _ comm⟩
  obtain ⟨G, hG⟩ := Algebra.FiniteType.out (R := ℚ) (A := A)
  let L : IntermediateField k Ω := adjoin k (insert τ (Set.range a))
  have : Algebra.IsAlgebraic L Ω := Trivial.isAlgebraic_of_le (K := k⟮τ⟯)
    (adjoin_simple_le_iff.2 (subset_adjoin _ _ (Set.mem_insert _ _)))
  obtain ⟨S, hS⟩ := 𝓕.smooth (L := L) a
    (fun x => ⟨⟨a x, subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨x, rfl⟩)⟩, rfl⟩) 1
  obtain ⟨M, I, v, c₀, hτ, bound, kummer, ⟨y, hy⟩, stable⟩ :=
    exists_disc (k := k) Fact.out ne ι rational out (S ∪ G.image a)
  have : Algebra.IsAlgebraic M Ω := Trivial.isAlgebraic_of_le (K := k⟮τ⟯) (adjoin_simple_le_iff.2 hτ)
  have mem (x : A) : ∃ y : M, (y : Ω) = a x ∧ ∀ c, v c y ≤ 1 := by
    refine bound _ ?_
    have hx : x ∈ Algebra.adjoin ℚ (G : Set A) := hG ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem a hx)))
    | algebraMap r =>
      have : a (algebraMap ℚ A r) = algebraMap k Ω (algebraMap ℚ k r) :=
        DFunLike.congr_fun (RingHom.ext_rat (a.comp (algebraMap ℚ A)) ((algebraMap k Ω).comp (algebraMap ℚ k))) r
      exact this ▸ Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => exact map_add a x y ▸ add_mem hx hy
    | mul x y _ _ hx hy => exact map_mul a x y ▸ mul_mem hx hy
  have const (c : I) (x : k) : v c (algebraMap k M x) ≤ 1 := by
    obtain ⟨z, hz, le⟩ := bound _ (Subalgebra.algebraMap_mem _ x)
    have : z = algebraMap k M x := Subtype.ext hz
    exact this ▸ le c
  have le : L ≤ M := adjoin_le_iff.2 (Set.insert_subset hτ (by
    rintro _ ⟨x, rfl⟩
    obtain ⟨z, hz, -⟩ := mem x
    exact hz ▸ z.2))
  have one := oneVariable_of (k := k) τ
  have trivial := 𝓕.map_eq_id one const kummer mem fun η h t => by
    let η' : Gal(Ω/L) := { η.toRingEquiv with commutes' := fun x => η.commutes ⟨x.1, le x.2⟩ }
    have := hS η' (fun s hs => by
      obtain ⟨z, hz, -⟩ := bound s (Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_left _ hs)))
      exact hz ▸ η.commutes z) h t
    rw [pow_one] at this
    exact this
  obtain ⟨b, e, he⟩ := 𝓕.exists_of_trivial one (V := (v c₀).valuationSubring) (const c₀)
    (fun top => hy.not_ge ((Valuation.mem_valuationSubring_iff _ y).1 (top ▸ ValuationSubring.mem_top y)))
    (fun x => (mem x).imp fun z hz => ⟨hz.2 c₀, hz.1⟩) trivial
  refine ⟨b, e, fun g γ γ₀ hg comm => he γ γ₀ comm (stable g γ γ₀ hg comm).1 fun x z hz => ?_⟩
  rw [Valuation.mem_valuationSubring_iff, Valuation.mem_valuationSubring_iff, (stable g γ γ₀ hg comm).2 x z hz]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
