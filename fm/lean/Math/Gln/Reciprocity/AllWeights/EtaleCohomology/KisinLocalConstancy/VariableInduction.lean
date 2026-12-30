import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.AlgebraicElements
import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.MatchingIsomorphisms

noncomputable section

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Induction

variable {ℓ : ℕ} [Fact ℓ.Prime] {A : Type} [CommRing A] (𝓕 : Family ℓ A)

def Step (F K : Type) [Field F] [Field K] [Algebra F K] : Prop :=
  ∀ (k Ω : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (ι : Ω →+* K) (τ : Ω) (τ₀ : F),
    ι τ = algebraMap F K τ₀ → Algebra.IsAlgebraic (IntermediateField.adjoin k {τ}) Ω → ∀ a : A →+* Ω,
    ∃ (b : A →+* k) (e : 𝓕.T a ≃ₗ[ℤ_[ℓ]] 𝓕.T b), ∀ (g : Gal(K/F)) (γ : Ω ≃+* Ω) (γ₀ : k ≃+* k),
      (∀ x, ι (γ x) = g (ι x)) → (∀ x, γ (algebraMap k Ω x) = algebraMap k Ω (γ₀ x)) →
      𝓕.Matches e (γ : Ω →+* Ω) (γ₀ : k →+* k)

variable {F K : Type} [Field F] [Field K] [Algebra F K] [IsAlgClosed K] [CharZero K]

omit [CharZero K] in
theorem exists_model (S : Set K) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (ι : Ω →+* K), ∀ x, x ∈ algOver S ↔ ∃ y, ι y = x :=
  ⟨algOver S, inferInstance, inferInstance, (algOver S).subtype, fun x =>
    ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, h⟩ => h ▸ y.2⟩⟩

omit [CharZero K] [IsAlgClosed K] in
theorem exists_restrict_model {s : Set F} {Ω : Type} [Field Ω] {ι : Ω →+* K}
    (hι : ∀ x, x ∈ algOver (algebraMap F K '' s) ↔ ∃ y, ι y = x) (g : Gal(K/F)) :
    ∃ γ : Ω ≃+* Ω, ∀ x, ι (γ x) = g (ι x) := by
  have key : ∀ (g : Gal(K/F)) (x : Ω), ∃ y, ι y = g.symm (ι x) := fun g x =>
    (hι _).1 (map_mem_algOver g.toRingEquiv (by rintro _ ⟨t, -, rfl⟩; exact g.commutes t) ((hι _).2 ⟨x, rfl⟩))
  exact exists_equiv ι g.toRingEquiv (key g.symm) (key g)

theorem exists_algOver (step : Step 𝓕 F K) {Q : Type} [Field Q] [IsAlgClosed Q] (ε : Q →+* K) (s : Finset F) :
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (ι : Ω →+* K), (∀ x, x ∈ algOver (algebraMap F K '' s) ↔ ∃ y, ι y = x) →
    ∀ a : A →+* Ω, ∃ (b : A →+* Q) (e : 𝓕.T a ≃ₗ[ℤ_[ℓ]] 𝓕.T b), ∀ (g : Gal(K/F)) (σ : Q →+* Q) (γ : Ω ≃+* Ω),
      (∀ x, ε (σ x) = g (ε x)) → (∀ x, ι (γ x) = g (ι x)) → 𝓕.Matches e (γ : Ω →+* Ω) σ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro Ω _ _ ι hι a
    obtain ⟨j, hj⟩ := exists_lift ε ι fun x => by
      letI := ε.toAlgebra
      have hx := (hι _).2 ⟨x, rfl⟩
      rw [Finset.coe_empty, Set.image_empty] at hx
      exact mem_range_of_isAlgebraic (isAlgebraic_of_mem (L := Q) (RingHom.id K) (fun _ h => h.elim) hx)
    obtain ⟨e, he⟩ := exists_closed 𝓕 (rfl : j.comp a = j.comp a)
    refine ⟨_, e, fun g σ γ hσ hγ => (he _ _ (RingHom.ext fun x => ε.injective ?_)).1⟩
    rw [RingHom.comp_apply, RingHom.comp_apply, hσ, hj, hj]
    exact hγ x
  | insert τ₀ s _ ih =>
    intro Ω _ _ ι hι a
    obtain ⟨k, _, _, κ, hκ⟩ := exists_model (algebraMap F K '' s)
    haveI : CharZero k := κ.charZero
    obtain ⟨j, hj⟩ := exists_lift ι κ fun x =>
      (hι _).1 (algOver_mono (Set.image_mono (Finset.coe_subset.2 (Finset.subset_insert τ₀ s))) ((hκ _).2 ⟨x, rfl⟩))
    letI := j.toAlgebra
    obtain ⟨τ, hτ⟩ := (hι _).1 (subset_algOver ⟨τ₀, Finset.mem_coe.2 (Finset.mem_insert_self _ _), rfl⟩)
    have alg : Algebra.IsAlgebraic (IntermediateField.adjoin k {τ}) Ω := by
      refine ⟨fun x => isAlgebraic_of_mem ι ?_ ((hι _).2 ⟨x, rfl⟩)⟩
      rintro _ ⟨t, ht, rfl⟩
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 ht) with rfl | ht
      · exact ⟨⟨τ, IntermediateField.mem_adjoin_simple_self _ τ⟩, hτ⟩
      · obtain ⟨y, hy⟩ := (hκ _).1 (subset_algOver ⟨t, Finset.mem_coe.2 ht, rfl⟩)
        exact ⟨⟨_, IntermediateField.algebraMap_mem _ y⟩, (hj y).trans hy⟩
    obtain ⟨c, e, he⟩ := step k Ω ι τ τ₀ hτ alg a
    obtain ⟨b, e', he'⟩ := ih k κ hκ c
    refine ⟨b, e.trans e', fun g σ γ hσ hγ => ?_⟩
    obtain ⟨γ₀, hγ₀⟩ := exists_restrict_model hκ g
    have sq : ∀ x, γ (j x) = j (γ₀ x) := fun x => ι.injective (by rw [hγ, hj, hj, hγ₀])
    exact matches_trans 𝓕 (he g γ γ₀ hγ sq) (he' g σ γ₀ hσ hγ₀)

theorem exists_algebraic [Algebra ℚ A] [Algebra.FiniteType ℚ A] [Algebra.IsAlgebraic F K] (step : Step 𝓕 F K)
    {Q : Type} [Field Q] [IsAlgClosed Q] (ε : Q →+* K) (a : A →+* K) :
    ∃ (b : A →+* Q) (e : 𝓕.T a ≃ₗ[ℤ_[ℓ]] 𝓕.T b), ∀ (g : Gal(K/F)) (σ : Q →+* Q), (∀ x, ε (σ x) = g (ε x)) →
      𝓕.Matches e (g : K →+* K) σ := by
  obtain ⟨s, hs⟩ := exists_range_le (F := F) a
  obtain ⟨Ω, _, _, ι, hι⟩ := exists_model (algebraMap F K '' s)
  obtain ⟨c, hc⟩ := exists_lift ι a fun x => (hι _).1 (hs x)
  obtain ⟨e, he⟩ := exists_closed 𝓕 (RingHom.ext hc : ι.comp c = a)
  obtain ⟨b, e', he'⟩ := exists_algOver 𝓕 step ε s Ω ι hι c
  refine ⟨b, e.symm.trans e', fun g σ hσ => ?_⟩
  obtain ⟨γ, hγ⟩ := exists_restrict_model hι g
  exact matches_trans 𝓕 (he (γ : Ω →+* Ω) (g : K →+* K) (RingHom.ext hγ)).2 (he' g σ γ hσ hγ)

omit [IsAlgClosed K] in
theorem exists_restrict {Q : Type} [Field Q] [IsAlgClosed Q] [CharZero Q] [Algebra.IsAlgebraic ℚ Q] (ε : Q →+* K)
    (g : Gal(K/F)) : ∃ σ : Q ≃+* Q, ∀ x, ε (σ x) = g (ε x) :=
  exists_equiv ε g.toRingEquiv (range_rat ε ((g : K →+* K).comp ε))
    (range_rat ε ((g.symm : K →+* K).comp ε))

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Induction
