import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.CohomologyWithOperators
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.TorusCohomology.KummerRootSystems
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TopClass.AlternatingForms
import Gln.Functoriality.SmallRank.PadicHodgeTheory.ToricTower.Main

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

variable {d : ℕ} {R : Type} [CommRing R] [Algebra ℤ_[p] R] {T : Fin d → R}

theorem Kummer.χ_eq (g : Γ p) : (AinfSetting p).χ g = cyclotomicCharacter (Qp p) p g.toRingEquiv := rfl

theorem σF_eps (g : Γ p) (a : ℤ_[p]) : σF g (eps a) = eps (((AinfSetting p).χ g : ℤ_[p]) * a) := by
  rw [Kummer.χ_eq, Kummer.σF_eps]

variable (R) in
def twistReductionIdentity (g : Γ p) (n : ℕ) : (padicAlgebraPoints p R).tw g ⋙ (ab (IntegralBaseChange (io p) R)).obj (RelativeModPowFunctor (io p) R n) ⟶ (ab (IntegralBaseChange (io p) R)).obj (RelativeModPowFunctor (io p) R n) where
  app := fun c : TestObjectOver (io p) R => AddCommGrpCat.ofHom (AddMonoidHom.id (ULift.{1} (RelativeTestRingModPow (io p) c n)))
  naturality _ _ _ := rfl

variable (T) in
def twistRoots (g : Γ p) : compatibleRootsFunctor (io p) T ⟶ (padicAlgebraPoints p R).tw g ⋙ compatibleRootsFunctor (io p) T where
  app _ := TypeCat.ofHom fun τ => ⟨τ.1, τ.2⟩
  naturality _ _ _ := rfl

theorem ev_twist (unit : ∀ j, IsUnit (T j)) {n q : ℕ} {j} (hj : (toricTowerModPowData (io p) T n).IsEvaluationCochainMap j) (x : (ToricTowerModPow.sm (io p) T n).HomogeneousLocallyConstantCochains q)
    (f : (Fin (q + 1) → Gam p d) → R) (hx : ∀ γ, x.1 γ = Ideal.Quotient.mk _ (ToricTowerRing.r (io p) T (f γ)))
    (hom : ∀ (t : ℤ_[p]) γ, f (t • γ) = t ^ q • f γ) (g : Γ p) (c : TestObjectOver (io p) R) (y : (cechNerveTuples (compatibleRootsFunctor.u (io p) T) q).obj c)
    (y' : (cechNerveTuples (compatibleRootsFunctor.u (io p) T) q).obj (((padicAlgebraPoints p R).tw g).obj c)) (same : ∀ i, y'.1 i = (twistRoots T g).app c (y.1 i)) :
    (twistReductionIdentity R g n).app c ⟨FunctorExtGroup.ev (h := cechNerveTuples (compatibleRootsFunctor.u (io p) T) q ⋙ uliftFunctor.{1}) (F := RelativeModPowFunctor (io p) R n) _ ⟨y'⟩ (j.f q x)⟩ =
      ⟨algebraMap (Ainf p) (IntegralBaseChange (io p) R) ((AinfSetting p).c g (-q)) •
        FunctorExtGroup.ev (h := cechNerveTuples (compatibleRootsFunctor.u (io p) T) q ⋙ uliftFunctor.{1}) (F := RelativeModPowFunctor (io p) R n) c ⟨y⟩ (j.f q x)⟩ := by
  have e : algebraMap (Ainf p) (IntegralBaseChange (io p) R) ((AinfSetting p).c g (-q)) =
      IntegralBaseChange.o (io p) R (io p ((cyclotomicCharacter (Qp p) p g.toRingEquiv)⁻¹.val ^ q)) := by
    rw [IntegralBaseChange.alg, padicIntEmbedding_apply, Setting.c, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, Kummer.χ_eq]
  have h := Kummer.ev_twist (mem_fix g) (L.torAll (io p) T unit) hj x f hx hom c y y' same
  rw [e]
  exact (congrArg ULift.up.{1} h :)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
