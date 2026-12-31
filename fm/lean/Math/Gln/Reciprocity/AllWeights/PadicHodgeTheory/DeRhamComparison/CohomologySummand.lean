import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.PeriodMatrices
import Gln.Reciprocity.AllWeights.Schemes.IntegralModels.BaseChangeRetract
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.StableFreeLattice
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.FinitenessContinuity

set_option maxHeartbeats 200000

noncomputable section

open AlgebraicGeometry CategoryTheory UnitarySimilitudeShimura

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

namespace CohomologyBaseChangeSummand

theorem pull_id (X : Scheme.{0}) (i : ℕ) : (EtaleCohomologyTheory.W p).pull (𝟙 X) i = LinearMap.id := by
  refine (pull_eq _ i).trans ?_
  rw [integralCohomologyPullback_id]
  exact LinearMap.baseChange_id

theorem pull_comp {X Y Z : Scheme.{0}} (g : X ⟶ Y) (g' : Y ⟶ Z) (i : ℕ) :
    (EtaleCohomologyTheory.W p).pull (g ≫ g') i = (EtaleCohomologyTheory.W p).pull g i ∘ₗ (EtaleCohomologyTheory.W p).pull g' i := by
  refine (pull_eq _ i).trans ?_
  rw [integralCohomologyPullback_comp]
  exact LinearMap.baseChange_comp _ _

theorem matrix_comp {X Y Z : Scheme.{0}} (g : X ⟶ Y) (g' : Y ⟶ Z) {i l m n : ℕ} (a : Module.Basis (Fin l) ℚ_[p] ((EtaleCohomologyTheory.W p).H X i))
    (b : Module.Basis (Fin m) ℚ_[p] ((EtaleCohomologyTheory.W p).H Y i)) (c : Module.Basis (Fin n) ℚ_[p] ((EtaleCohomologyTheory.W p).H Z i)) :
    LinearMap.toMatrix b a ((EtaleCohomologyTheory.W p).pull g i) * LinearMap.toMatrix c b ((EtaleCohomologyTheory.W p).pull g' i) =
      LinearMap.toMatrix c a ((EtaleCohomologyTheory.W p).pull (g ≫ g') i) := by
  rw [pull_comp, LinearMap.toMatrix_comp c b a]

theorem matrix_one {X Y : Scheme.{0}} {c : X ⟶ Y} {r : Y ⟶ X} (h : c ≫ r = 𝟙 X) {i l m : ℕ}
    (a : Module.Basis (Fin l) ℚ_[p] ((EtaleCohomologyTheory.W p).H X i)) (b : Module.Basis (Fin m) ℚ_[p] ((EtaleCohomologyTheory.W p).H Y i)) :
    LinearMap.toMatrix b a ((EtaleCohomologyTheory.W p).pull c i) * LinearMap.toMatrix a b ((EtaleCohomologyTheory.W p).pull r i) = 1 := by
  rw [matrix_comp, h, pull_id, LinearMap.toMatrix_id]

theorem matrix_square {X Y : Scheme.{0}} {c : X ⟶ Y} {u : X ⟶ X} {v : Y ⟶ Y} (h : c ≫ v = u ≫ c) {i l m : ℕ}
    (a : Module.Basis (Fin l) ℚ_[p] ((EtaleCohomologyTheory.W p).H X i)) (b : Module.Basis (Fin m) ℚ_[p] ((EtaleCohomologyTheory.W p).H Y i)) :
    LinearMap.toMatrix b a ((EtaleCohomologyTheory.W p).pull c i) * LinearMap.toMatrix b b ((EtaleCohomologyTheory.W p).pull v i) =
      LinearMap.toMatrix a a ((EtaleCohomologyTheory.W p).pull u i) * LinearMap.toMatrix b a ((EtaleCohomologyTheory.W p).pull c i) := by
  rw [matrix_comp, matrix_comp, h]

theorem exists_retraction_galMap {K F Ω : Type} [Field K] [CharZero K] [Field F] [Field Ω] [IsAlgClosed Ω] [Algebra K F]
    [FiniteDimensional K F] [Algebra F Ω] [Algebra K Ω] [IsScalarTower K F Ω] {X : Scheme.{0}} (f : X ⟶ Spec (.of F))
    [LocallyOfFiniteType f] (f₀ : X ⟶ Spec (.of K)) (e : f ≫ Spec.map (CommRingCat.ofHom (algebraMap K F)) = f₀) :
    ∃ (c : bc f (algebraMap F Ω) ⟶ bc f₀ (algebraMap K Ω)) (r : bc f₀ (algebraMap K Ω) ⟶ bc f (algebraMap F Ω)) (S : Finset Ω),
      c ≫ r = 𝟙 _ ∧ ∀ (σ : Gal(Ω/F)) (τ : Ω →+* Ω), τ = σ →
        c ≫ galMap f₀ (algebraMap K Ω) τ = galMap f (algebraMap F Ω) τ ≫ c ∧
          ((∀ s ∈ S, σ s = s) → r ≫ galMap f (algebraMap F Ω) τ = galMap f₀ (algebraMap K Ω) τ ≫ r) := by
  obtain ⟨c, r, S, one, H⟩ := exists_retraction (Ω := Ω) f f₀ e
  refine ⟨c, r, S, one, ?_⟩
  rintro σ _ rfl
  have h : (σ : Ω →+* Ω).comp (algebraMap F Ω) = algebraMap F Ω := Finite.fix σ
  have h₀ : (σ : Ω →+* Ω).comp (algebraMap K Ω) = algebraMap K Ω := RingHom.ext fun x => (σ.restrictScalars K).commutes x
  rw [galMap_eq_along h, galMap_eq_along h₀]
  have := H σ (along f _ h) (along f₀ _ h₀) (Functor.along_fst _ h) (Functor.along_snd _ h) (Functor.along_fst _ h₀)
    (Functor.along_snd _ h₀)
  exact ⟨this.1, fun hS => (this.2 hS).symm⟩

theorem exists_lift {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (F : IntermediateField K Ω) {g : Gal(Ω/K)}
    (hg : g ∈ F.fixingSubgroup) : ∃ σ : Gal(Ω/F), σ.restrictScalars K = g ∧ (g : Ω →+* Ω) = σ ∧ ∀ x, σ x = g x :=
  ⟨F.fixingSubgroupEquiv ⟨g, hg⟩, AlgEquiv.ext fun _ => rfl, RingHom.ext fun _ => rfl, fun _ => rfl⟩

end CohomologyBaseChangeSummand

set_option maxHeartbeats 1600000 in
theorem summand_of_isCohomology {K Ω B : Type} [Field K] [CharZero K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    [Field B] [Algebra ℚ_[p] B] (α : Gal(Ω/K) → B →ₐ[ℚ_[p]] B) (F : IntermediateField K Ω) [FiniteDimensional K F]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of F)) [LocallyOfFiniteType f] (f₀ : X ⟶ Spec (.of K))
    (e : f ≫ Spec.map (CommRingCat.ofHom (algebraMap K F)) = f₀) {i m r : ℕ} (R : Gal(Ω/K) →* Matrix (Fin m) (Fin m) ℚ_[p])
    (b : Module.Basis (Fin m) ℚ_[p] ((EtaleCohomologyTheory.W p).H (bc f₀ (algebraMap K Ω)) i)) (cont : Continuous R) (adm : Adm α Set.univ R)
    (hb : ∀ g : Gal(Ω/K), LinearMap.toMatrix b b ((EtaleCohomologyTheory.W p).pull (galMap f₀ (algebraMap K Ω) (g : Ω →+* Ω)) i) = R g)
    {ρ : Gal(Ω/F) →* GL (Fin r) (PadicAlgCl p)} (h : IsCohomology f i ρ) {L : Gal(Ω/K) → GL (Fin r) (PadicAlgCl p)}
    (hL : ∀ g : Gal(Ω/F), L (g.restrictScalars K) = ρ g) : Summand α (F.fixingSubgroup : Set Gal(Ω/K)) L := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨c, s, S, one, H⟩ := CohomologyBaseChangeSummand.exists_retraction_galMap (Ω := Ω) f f₀ e
  refine ⟨m, R, fun g => LinearMap.toMatrix a a ((EtaleCohomologyTheory.W p).pull (galMap f (algebraMap F Ω) (g : Ω →+* Ω)) i),
    LinearMap.toMatrix b a ((EtaleCohomologyTheory.W p).pull c i), LinearMap.toMatrix a b ((EtaleCohomologyTheory.W p).pull s i), cont, adm,
    CohomologyBaseChangeSummand.matrix_one one a b, fun g hg => ?_, ?_⟩
  · obtain ⟨σ, h₁, h₂, -⟩ := CohomologyBaseChangeSummand.exists_lift F hg
    refine ⟨?_, ?_⟩
    · have h₃ := ha σ
      rw [← hL σ, h₁, ← h₂] at h₃
      exact h₃
    · rw [← hb g]
      exact CohomologyBaseChangeSummand.matrix_square (H σ _ h₂).1 a b
  · filter_upwards [eventually_fixes (K := K) S, F.fixingSubgroup_isOpen.mem_nhds F.fixingSubgroup.one_mem] with g hS hg
    obtain ⟨σ, -, h₂, h₃⟩ := CohomologyBaseChangeSummand.exists_lift F hg
    rw [← hb g]
    have h₄ : ∀ x ∈ S, σ x = x := fun x hx => (h₃ x).trans (hS x hx)
    have h₅ := CohomologyBaseChangeSummand.matrix_square ((H σ _ h₂).2 h₄) b a
    exact h₅.symm

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
