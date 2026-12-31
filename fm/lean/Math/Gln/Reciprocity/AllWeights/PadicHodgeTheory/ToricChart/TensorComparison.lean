import Gln.Reciprocity.AllWeights.PadicHodgeTheory.TorusCohomology.KummerClassTwist
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.ToricChart.UnderlyingFunctor
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.ToricChart.ModuleStructures

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

open TensorProduct

variable (R : Type) [CommRing R] [Algebra ℤ_[p] R]

theorem exists_torus_bridge (q n : ℕ) : ∃ b : FunctorExtGroup (ZZ (TestObjectOver (io p) R)) (RelativeModPowFunctor (io p) R n) q ≃+ (PointsCohomology p R q n).X,
    (∀ (a : Ainf p) x, b (algebraMap (Ainf p) (IntegralBaseChange (io p) R) a • x) = a • b x) ∧
      ∀ g x, b (pull ((padicAlgebraPoints p R).tw g) (twistReductionIdentity R g n) q x) = (PointsCohomology p R q n).act g (b x) := by
  obtain ⟨b, h₁, h₂⟩ := Torus.exists_bridge' (F := RelativeModPowFunctor (io p) R n) (F' := ((cO p n).on (padicAlgebraPoints p R)).F) (Torus.eqv R n)
    (Torus.eqv_nat R n) q
  exact ⟨b, fun a => h₁ _ a (Torus.eqv_smul R n a), fun g => h₂ ((padicAlgebraPoints p R).tw g) (twistReductionIdentity R g n) ((AinfSetting p).σ g)
    (((cO p n).on (padicAlgebraPoints p R)).a g) (((cO p n).on (padicAlgebraPoints p R)).nat g) fun _ x => ⟨x, rfl, rfl⟩⟩

theorem exists_torus_tensor (ι : Type) [Fintype ι] (n : ℕ) :
    ∃ e : (Ainf p ⧸ (AinfSetting p).I) ⊗[ℤ_[p]] (ι → R ⧸ Ideal.span {(p : R) ^ n}) ≃+ (ι → IntegralBaseChange (io p) R ⧸ Ideal.span {(p : IntegralBaseChange (io p) R) ^ n}),
      (∀ (a : Ainf p) x, e (a • x) = algebraMap (Ainf p) (IntegralBaseChange (io p) R) a • e x) ∧
        ∀ (r : ι → R) J, e (1 ⊗ₜ fun J => Ideal.Quotient.mk _ (r J)) J = Ideal.Quotient.mk _ (IntegralBaseChange.r (io p) (r J)) :=
  Torus.torus_tensor R ι n

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
