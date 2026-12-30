import Gln.Reciprocity.AllWeights.PadicHodgeTheory.ToricChart.BaseChange
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.CompletedStructureSheaf
import Gln.Functoriality.SmallRank.PadicHodgeTheory.ToricTower.RootSystems

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory PadicHodge PerfectRingCohomology TensorProduct

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Torus

variable {p : ℕ} [Fact p.Prime] (R : Type) [CommRing R] [Algebra ℤ_[p] R]

def eqv (n : ℕ) (c : TestObjectOver (io p) R) : RelativeTestRingModPow (io p) c n ≃+ TestRingModPrimePow c.1 n := AddEquiv.refl (c.1.A ⧸ Ideal.span {(p : c.1.A) ^ n})

theorem eqv_nat (n : ℕ) {c c' : TestObjectOver (io p) R} (u : c ⟶ c') (x : RelativeTestRingModPow (io p) c n) :
    eqv R n c' (RelativeTestRingModPow.map (io p) u n x) = TestRingModPrimePow.map u.1 n (eqv R n c x) := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (rfl : TestRingModPrimePow.mk c'.1 n (u.1.g y) = TestRingModPrimePow.mk c'.1 n (u.1.g y))

theorem eqv_smul (n : ℕ) (a : Ainf p) (c : TestObjectOver (io p) R) (x : RelativeTestRingModPow (io p) c n) :
    eqv R n c (algebraMap (Ainf p) (IntegralBaseChange (io p) R) a • x) = a • eqv R n c x := by
  have e : c.ro (algebraMap (Ainf p) (IntegralBaseChange (io p) R) a) = c.1.o (θ p a) := by rw [IntegralBaseChange.alg, TestObjectOver.ro_apply_o]
  exact congrArg (fun y => TestRingModPrimePow.mk c.1 n y * eqv R n c x) e

theorem torus_tensor (ι : Type) [Fintype ι] (n : ℕ) :
    ∃ e : (Ainf p ⧸ (AinfSetting p).I) ⊗[ℤ_[p]] (ι → R ⧸ Ideal.span {(p : R) ^ n}) ≃+ (ι → IntegralBaseChange (io p) R ⧸ Ideal.span {(p : IntegralBaseChange (io p) R) ^ n}),
      (∀ (a : Ainf p) x, e (a • x) = algebraMap (Ainf p) (IntegralBaseChange (io p) R) a • e x) ∧
        ∀ (r : ι → R) J, e (1 ⊗ₜ fun J => Ideal.Quotient.mk _ (r J)) J = Ideal.Quotient.mk _ (IntegralBaseChange.r (io p) (r J)) :=
  exists_tensor' (O := Oι (io p)) (R := R) (θ p) padicIntEmbedding_apply θ_surj (AinfSetting p).I rfl _ (IntegralBaseChange.alg (io p)) p n ι

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Torus
