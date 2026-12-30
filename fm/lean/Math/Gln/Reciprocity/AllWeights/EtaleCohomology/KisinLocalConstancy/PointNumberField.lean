import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.AlgebraicPoint

noncomputable section

open scoped TensorProduct

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Constancy

theorem exists_numberField {A Q : Type} [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A] [Field Q] [Algebra ℚ Q]
    [Algebra.IsAlgebraic ℚ Q] (b : A →+* Q) (S : Subfield Q) (mem : ∀ x, b x ∈ S) :
    ∃ (k : IntermediateField ℚ Q) (_ : NumberField k) (b₀ : A →+* k), (algebraMap k Q).comp b₀ = b ∧ ∀ x ∈ k, x ∈ S := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℚ) (A := A)
  have rat : ∀ q : ℚ, b (algebraMap ℚ A q) = algebraMap ℚ Q q := fun q =>
    RingHom.congr_fun (Subsingleton.elim (b.comp (algebraMap ℚ A)) (algebraMap ℚ Q)) q
  have fin : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (b '' (s : Set A))) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have all : ∀ x, b x ∈ IntermediateField.adjoin ℚ (b '' (s : Set A)) := by
    intro x
    have hx : x ∈ Algebra.adjoin ℚ (s : Set A) := hs ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩
    | algebraMap q => rw [rat]; exact IntermediateField.algebraMap_mem _ q
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  refine ⟨IntermediateField.adjoin ℚ (b '' (s : Set A)),
    @NumberField.of_module_finite ℚ _ _ _ _ (IntermediateField.algebra' _) fin, b.codRestrict _ all, RingHom.ext fun _ => rfl, ?_⟩
  have le : IntermediateField.adjoin ℚ (b '' (s : Set A)) ≤ S.toIntermediateField (fun q => rat q ▸ mem _) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨x, _, rfl⟩
    exact mem x
  exact fun x hx => le hx

theorem isAlgebraic : @Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) _ _ DivisionRing.toRatAlgebra :=
  AlgebraicClosure.isAlgebraic ℚ

theorem isGalois : @IsGalois ℚ _ (AlgebraicClosure ℚ) _ DivisionRing.toRatAlgebra :=
  @IsAlgClosure.isGalois ℚ (AlgebraicClosure ℚ) _ _ _ (AlgebraicClosure.instIsAlgClosure ℚ) _

theorem nonempty_embedding (p : ℕ) [Fact p.Prime] : Nonempty (AlgebraicClosure ℚ →+* PadicAlgCl p) :=
  haveI := isAlgebraic
  ⟨(IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure ℚ) (M := PadicAlgCl p)).toRingHom⟩

theorem comp_algebraMap {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (g : Gal(Ω/K)) :
    (g : Ω →+* Ω).comp (algebraMap K Ω) = algebraMap K Ω := RingHom.ext g.commutes

theorem exists_point {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]
    (𝓕 : Family ℓ A) (ne : ℓ ≠ p) (F : IntermediateField ℚ_[p] (PadicAlgCl p)) (ε : AlgebraicClosure ℚ →+* PadicAlgCl p)
    (a : A →+* F) :
    ∃ (k : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField k) (b : A →+* k), (∀ x ∈ k, ε x ∈ F) ∧
      ∃ e : 𝓕.T ((algebraMap F (PadicAlgCl p)).comp a) ≃ₗ[ℤ_[ℓ]] 𝓕.T ((algebraMap k (AlgebraicClosure ℚ)).comp b),
        ∀ (g : Gal(PadicAlgCl p/F)) (σ : Gal(AlgebraicClosure ℚ/k)), (∀ x, ε (σ x) = g (ε x)) →
          𝓕.Matches e (g : PadicAlgCl p →+* PadicAlgCl p) (σ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ) := by
  have alg := isAlgebraic
  obtain ⟨b, e, he⟩ := 𝓕.exists_algebraic ne ε ((algebraMap F (PadicAlgCl p)).comp a)
  have mem : ∀ x, b x ∈ F.toSubfield.comap ε := by
    intro x
    have gal : IsGalois F (PadicAlgCl p) := IsGalois.tower_top_of_isGalois ℚ_[p] F (PadicAlgCl p)
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (ε (b x))).2 fun g => by
      obtain ⟨σ, hσ⟩ := exists_restrict ε (g.restrictScalars ℚ_[p])
      obtain ⟨h₀, -⟩ := he (g.restrictScalars ℚ_[p]) σ hσ (RingHom.ext fun z => g.commutes (a z))
      have fix : σ (b x) = b x := RingHom.congr_fun h₀ x
      exact (hσ (b x)).symm.trans (congrArg ε fix)
    change ε (b x) ∈ F
    rw [← hy]
    exact y.2
  obtain ⟨k, nf, b₀, rfl, hk⟩ := exists_numberField b _ mem
  exact ⟨k, nf, b₀, hk, e, fun g σ h => he (g.restrictScalars ℚ_[p]) _ h⟩

theorem baseChange_eq_conj {R K M N : Type} [CommRing R] [CommRing K] [Algebra R K] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) {u : M →ₗ[R] M} {v : N →ₗ[R] N} (h : ∀ t, e (u t) = v (e t)) :
    v.baseChange K = (e.baseChange R K M N).conj (u.baseChange K) := by
  refine LinearMap.ext fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c n => simp [LinearEquiv.conj_apply_apply, h]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem toMatrix_conj {K M N : Type} [CommRing K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {r : ℕ}
    (c : M ≃ₗ[K] N) (b : Module.Basis (Fin r) K M) (u : M →ₗ[K] M) :
    LinearMap.toMatrix (b.map c) (b.map c) (c.conj u) = LinearMap.toMatrix b b u := by
  ext i j
  simp [LinearMap.toMatrix_apply, LinearEquiv.conj_apply_apply]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Constancy
