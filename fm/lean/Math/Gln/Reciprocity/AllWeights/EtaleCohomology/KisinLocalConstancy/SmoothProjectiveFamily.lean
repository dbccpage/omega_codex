import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.SmoothProperBaseChange
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.FinitenessContinuity
import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.PointNumberField

set_option maxHeartbeats 200000

noncomputable section

open AlgebraicGeometry CategoryTheory Limits UnitarySimilitudeShimura

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Constancy

variable {ℓ : ℕ} [Fact ℓ.Prime] {A : Type} [CommRing A] {X Y : Scheme.{0}} {f : X ⟶ Spec (.of A)} {d : ℕ}

theorem charZero [Algebra ℚ A] {Ω : Type} [Field Ω] (a : A →+* Ω) : CharZero Ω :=
  charZero_of_injective_ringHom (a.comp (algebraMap ℚ A)).injective

variable (ℓ) in
def family [Algebra ℚ A] (hf : SP d f) (i : ℕ) : Family ℓ A where
  T a := ModuleCat.of ℤ_[ℓ] (EtaleCohomologyTheory.IntegralAdicCohomology ℓ (bc f a) i)
  map j h := integralCohomologyPullback ℓ (along f j h) i
  map_id h := (congrArg (integralCohomologyPullback ℓ · i) (along_id h)).trans (integralCohomologyPullback_id i)
  map_comp h h' h'' := (congrArg (integralCohomologyPullback ℓ · i) (along_comp h h' h'')).trans (integralCohomologyPullback_comp _ _ i)
  closed j h := bijective_closed hf j h i
  generic hO _ _ h := bijective_generic hf hO h i
  special hO _ _ h := bijective_special hf hO h i
  finite a := haveI := charZero a; EtaleCohomologyTheory.AllFin.fg (allFin hf a) i
  smooth a mem n := haveI := charZero a; exists_level hf a mem i n

variable (ℓ) in
def pullIso (e : X ≅ Y) (i : ℕ) : EtaleCohomologyTheory.IntegralAdicCohomology ℓ Y i ≃ₗ[ℤ_[ℓ]] EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i :=
  LinearEquiv.ofLinear (integralCohomologyPullback ℓ e.hom i) (integralCohomologyPullback ℓ e.inv i) (by rw [← integralCohomologyPullback_comp, e.hom_inv_id, integralCohomologyPullback_id])
    (by rw [← integralCohomologyPullback_comp, e.inv_hom_id, integralCohomologyPullback_id])

theorem exists_equiv {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {a : A →+* K} {g : Y ⟶ X} {f' : Y ⟶ Spec (.of K)}
    (square : IsPullback g f' f (spectrumMap₂ a)) (i : ℕ) :
    ∃ c : EtaleCohomologyTheory.IntegralAdicCohomology ℓ (bc f ((algebraMap K Ω).comp a)) i ≃ₗ[ℤ_[ℓ]] EtaleCohomologyTheory.IntegralAdicCohomology ℓ (bc f' (algebraMap K Ω)) i,
      ∀ (σ : Gal(Ω/K)) (h : (σ : Ω →+* Ω).comp ((algebraMap K Ω).comp a) = (algebraMap K Ω).comp a) t,
        c (integralCohomologyPullback ℓ (along f (σ : Ω →+* Ω) h) i t) = integralCohomologyPullback ℓ (galMap f' (algebraMap K Ω) (σ : Ω →+* Ω)) i (c t) := by
  obtain ⟨e, he⟩ := exists_iso square (φ := algebraMap K Ω) rfl
  refine ⟨pullIso ℓ e i, fun σ h t => ?_⟩
  have key := congrArg (integralCohomologyPullback ℓ · i) (he (σ : Ω →+* Ω) (comp_algebraMap σ) h)
  simp only [integralCohomologyPullback_comp] at key
  rw [galMap_eq_along (comp_algebraMap σ)]
  exact (LinearMap.congr_fun key t).symm

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Constancy
