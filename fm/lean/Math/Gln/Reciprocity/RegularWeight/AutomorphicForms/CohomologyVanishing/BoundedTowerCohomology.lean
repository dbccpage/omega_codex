import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ResidueFields.RootResidues
import Gln.Reciprocity.RegularWeight.Families.Classicality.LiftingCochains
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.InducedModules.LevelChangedAtSplitPlaces
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.LevelAnnihilation

open ChangeOfWeight Filter IsLocalRing
open IwahoriModel (Rank)
open LocalLiftingRing (OE)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
open Classicality
namespace PointTowerBoundedCohomology

section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ}

theorem cone_bdd (T : ComplexTower₂ R) (θ : ∀ n, R n) (h : T.Bdd U) : (T.cone θ).Bdd U := by
  intro i j
  cases j with
  | zero =>
    obtain ⟨c, hc⟩ := h i 0
    refine ⟨c, hc.mono fun n hn => ?_⟩
    have : Finite ((T.X n i).H 0) := hn.1
    exact ⟨(ChangeOfWeight.Pk.cone_fin0 (T.X n i) (mulC _ (θ n))).1, (ChangeOfWeight.Pk.cone_fin0 (T.X n i) (mulC _ (θ n))).2.trans hn.2⟩
  | succ k =>
    obtain ⟨c₁, h₁⟩ := h i k
    obtain ⟨c₂, h₂⟩ := h i (k + 1)
    refine ⟨c₁ * c₂, (h₁.and h₂).mono fun n hn => ?_⟩
    have : Finite ((T.X n i).H k) := hn.1.1
    have : Finite ((T.X n i).H (k + 1)) := hn.2.1
    exact ⟨(ChangeOfWeight.Pk.cone_fin (T.X n i) (mulC _ (θ n)) k).1,
      (ChangeOfWeight.Pk.cone_fin (T.X n i) (mulC _ (θ n)) k).2.trans (Nat.mul_le_mul hn.1.2 hn.2.2)⟩
end

theorem cone_kill {S : Type} [CommRing S] (C : NonnegCochainComplex S) (φ : NonnegCochainMap C C) (b : S) (h : ∀ j (v : C.X j), b • v = 0) (j : ℕ)
    (v : (C.cone φ).X j) : b • v = 0 := by
  obtain ⟨a, c⟩ := v
  refine Prod.ext (h j a) ?_
  cases j with
  | zero => exact Subsingleton.elim (α := PUnit) _ _
  | succ k => exact h k c

theorem coch_kill {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (𝒜 ℬ : InvariantDownwardFamily Γ Y) (N : Rep.{0} T Γ) (b : T)
    (h : ∀ w : N.V, b • w = 0) (j : ℕ) (v : coch 𝒜 ℬ N j) : b • v = 0 :=
  Subtype.ext (funext fun y => h (v.1 y))

theorem ind_kill {A Γ 𝒢 σ : Type} [CommRing A] [Group Γ] [Group 𝒢] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
    (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (n : ℕ) (M : FiniteCoefficientModule A P.Δ) (a : A) (h : ∀ w : M.X, a • w = 0)
    (f : (indRep P (𝒳.F n) M).V) : (MvPolynomial.C (𝒳.s n a) : MvPolynomial σ (R n)) • f = 0 := by
  have := 𝒳.add n
  have e0 : (a • LinearMap.id : M.X →ₗ[A] M.X) = 0 := LinearMap.ext fun w => h w
  have key : ∀ g : IndS P (𝒳.F n) M, indA P (𝒳.F n) M (MvPolynomial.C (𝒳.s n a)) g = 0 := fun g => by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply]
    refine Subtype.ext (funext fun x => ?_)
    show 𝒳.s n a • g.1 x = 0
    rw [← 𝒳.smul n M.X a (g.1 x), e0]
    exact CoefficientFunctorKernelLift.functorMap_zero₂ _ _
  exact key f

theorem mono_mem {B₀ B Δ Mo : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] [Monoid Δ] {ϖ : B₀} {deg : Mo → ℕ} {C : ℕ}
    {𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C} {f : B₀ →+* B} {S : Set Mo} {M : ProfiniteCoefficientModule B Δ} (h : IsMono 𝔞 f S M) (i : ℕ) (x : B)
    (hx : x ∈ maximalIdeal B ^ i) (μ : M.X) : x • μ ∈ M.F i := by
  obtain ⟨e, he, -⟩ := h
  rw [he]
  intro j
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  exact Ideal.pow_le_pow_right ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)) (Ideal.mul_mem_right _ _ hx)

end PointTowerBoundedCohomology

theorem pointTowerBoundedNilpotent_holds : Classicality.T.PointTowerBoundedNilpotent := by
  intro _ l _ L _ _ J₀ E q U _ Λ 𝒬 X S ix hr hOk hGLd hGood hw hκ C η₀ 𝔟 M₀ hPts hMono
  have hϖ : maximalIdeal (OE E) = Ideal.span {X.ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 hOk.coefficientConditions.irr
  have hl : ((l : ℕ) : OE E) ∈ Ideal.span {X.ϖ} := hϖ ▸ hOk.coefficientConditions.pm
  have heta : ∀ a, X.η a ∈ Ideal.span {X.ϖ} := fun a => Ideal.mem_span_singleton.2 (hOk.eta a)
  have hF := (IntegralDuality.generalLinearCohomologyBounds_holds L Rank.r l q q U Λ 𝒬 J₀ S ix (OE E) (OE E) _ _ (Ideal.span {X.ϖ}) X.η (cStd (OE E) q Rank.r)
    X.Pk X.PG X.Gl.jG hr hGLd hGood hOk.generalLinearAtP₂ heta hl).1
  have hSees : X.Pk.𝒟.Sees M₀ := fun i => ⟨i, fun x hx v => by
    rw [GeneralLinearInducedModel.dIdeal X.Pk, ← hϖ] at hx
    exact PointTowerBoundedCohomology.mono_mem hMono i x hx v⟩
  have hB := (CoefficientCohomologyEquiv.c4 _ _ _ _ _ U _ X.Pk.𝒟 X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp _ hF M₀ hSees).1
  refine ⟨PointTowerBoundedCohomology.cone_bdd _ _ hB, fun x hx i => ⟨i, Filter.Eventually.of_forall fun n j v => ?_⟩⟩
  refine PointTowerBoundedCohomology.cone_kill _ _ _ (fun j' w => PointTowerBoundedCohomology.coch_kill _ _ _ _ (fun f => ?_) j' w) j v
  show (MvPolynomial.C (X.Pk.𝒟.s n x)) ^ i • f = 0
  rw [← map_pow, ← map_pow]
  refine PointTowerBoundedCohomology.ind_kill X.Pk.𝒟 X.PG n (M₀.q i) (x ^ i) (fun w => ?_) f
  induction w using Submodule.Quotient.induction_on with
  | H w =>
    show (Submodule.Quotient.mk (x ^ i • w) : M₀.X ⧸ M₀.F i) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact PointTowerBoundedCohomology.mono_mem hMono i (x ^ i) (Ideal.pow_mem_pow hx i) w

end IntegralDuality
