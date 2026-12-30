import Gln.Reciprocity.RegularWeight.AutomorphicForms.CohomologyVanishing.IntegersDiscreteValuation
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.GaloisStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryCohomology.InducedPolynomialModule
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.StandardParabolics
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.SphericalOperators
import Gln.Reciprocity.RegularWeight.RepresentationTheory.HighestWeight.PolynomialDecomposition
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.UnitaryOperators.Projection
import Mathlib.GroupTheory.DoubleCoset
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.LocalHeckeOperators
import Gln.Reciprocity.RegularWeight.Heights.UnitaryReduction.MajorantBlocks
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryCohomology.LevelDescent
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.ChainComplexComparison
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.SquareZeroRing
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryAnnihilator.IwahoriLevel
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryAnnihilator.Main
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TraceRelations.CommutationModuloLevel
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.InducedModules.GeneralLinearInduction
section

open LocalLiftingRing (Cf OE)
open AutomorphyLiftingStatement (Ol Ql)
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace TorsionModuleCogenerator
variable {l : ℕ} [Fact l.Prime] (E : Cf l) (k : ℕ)

def toTorsionQuotient : OE E →+* WeightedShifting.Ok l k := (Ideal.Quotient.mk _).comp (WeightedShifting.integersInclusion E)
theorem integersInclusion_inj : Function.Injective (WeightedShifting.integersInclusion E) := fun a b h => Subtype.ext (congrArg (fun x : Ol l => (x : Ql l)) h)
theorem integersInclusion_l : WeightedShifting.integersInclusion E ((l : OE E) ^ k) = (l : Ol l) ^ k := by simp
theorem toOk_pow_eq_zero : toTorsionQuotient E k ((l : OE E) ^ k) = 0 := by
  rw [toTorsionQuotient, RingHom.comp_apply, integersInclusion_l]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
abbrev IntegersModPrimePower₂ : Type := OE E ⧸ Ideal.span {((l : OE E)) ^ k}
def quotientToOk : IntegersModPrimePower₂ E k →+* WeightedShifting.Ok l k := Ideal.Quotient.lift _ (toTorsionQuotient E k) fun a ha => by
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  rw [map_mul, toOk_pow_eq_zero, mul_zero]
theorem qOk_mk (c : OE E) : quotientToOk E k (Ideal.Quotient.mk _ c) = toTorsionQuotient E k c := rfl
theorem l_ne : (l : OE E) ^ k ≠ 0 := by
  intro h
  have : ((WeightedShifting.integersInclusion E ((l : OE E) ^ k) : Ol l) : Ql l) = 0 := by rw [h, map_zero]; rfl
  rw [integersInclusion_l] at this
  push_cast at this
  exact pow_ne_zero _ LocalLiftingRing.l_ne this
theorem div_step {a b : OE E} (hab : a * b = (l : OE E) ^ k) (y : Ol l) (h : toTorsionQuotient E k b * Ideal.Quotient.mk _ y = 0) :
    ∃ w : Ol l, y = w * WeightedShifting.integersInclusion E a := by
  have hb : b ≠ 0 := fun hb => l_ne E k (by rw [← hab, hb, mul_zero])
  rw [toTorsionQuotient, RingHom.comp_apply, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 h
  refine ⟨w, ?_⟩
  have hb' : WeightedShifting.integersInclusion E b ≠ 0 := fun e => hb (integersInclusion_inj E (by rw [e, map_zero]))
  apply mul_left_cancel₀ hb'
  rw [← hw, ← integersInclusion_l, ← hab, map_mul]
  ring
end TorsionModuleCogenerator
end AutomorphicCohomology

namespace AutomorphicCohomology
namespace TorsionModuleCogenerator
variable {l : ℕ} [Fact l.Prime] (E : Cf l) (k : ℕ)
open Ideal.Quotient (mk)
theorem norm_le (w : Ol l) : ‖(w : Ql l)‖ ≤ 1 := by
  have := w.2
  rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe] at this
  exact this
theorem baer (hE : FiniteDimensional ℚ_[l] E) : letI := (quotientToOk E k).toModule; Module.Baer (IntegersModPrimePower₂ E k) (WeightedShifting.Ok l k) := by
  letI := (quotientToOk E k).toModule
  haveI := IntegralDuality.integersIsDVR_holds l E hE
  intro I g
  set I₀ := I.comap (mk (Ideal.span {((l : OE E)) ^ k})) with hI₀
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal I₀).principal
  have hl : (l : OE E) ^ k ∈ I₀ := by
    show mk _ _ ∈ I
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _))]
    exact zero_mem _
  rw [ha] at hl
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hl
  have haI : mk _ a ∈ I := by
    show a ∈ I₀
    rw [ha]
    exact Submodule.mem_span_singleton_self a
  obtain ⟨yy, hy⟩ := Ideal.Quotient.mk_surjective (g ⟨_, haI⟩)
  have h0 : toTorsionQuotient E k b * mk _ yy = 0 := by
    rw [hy]
    have e : (mk _ b : IntegersModPrimePower₂ E k) • (⟨_, haI⟩ : I) = 0 := Subtype.ext (by
      show mk _ b * mk _ a = 0
      rw [← map_mul, hb, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl)
    have := congrArg g e
    rw [map_smul, map_zero] at this
    exact this
  obtain ⟨w, hw⟩ := div_step E k (a := a) (b := b) (by rw [mul_comm]; exact hb) yy h0
  refine ⟨LinearMap.toSpanSingleton (IntegersModPrimePower₂ E k) (WeightedShifting.Ok l k) (mk _ w), fun x hx => ?_⟩
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hc : c ∈ I₀ := hx
  rw [ha] at hc
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hc
  have e1 : (⟨mk _ (d * a), hx⟩ : I) = (mk _ d : IntegersModPrimePower₂ E k) • (⟨_, haI⟩ : I) := Subtype.ext (map_mul _ _ _)
  rw [e1, map_smul, LinearMap.toSpanSingleton_apply, ← hy, hw]
  show quotientToOk E k (mk _ (d * a)) * mk _ w = quotientToOk E k (mk _ d) * mk _ (w * WeightedShifting.integersInclusion E a)
  rw [qOk_mk, qOk_mk, toTorsionQuotient, RingHom.comp_apply, RingHom.comp_apply, map_mul, map_mul, map_mul]
  ring
theorem torsionQuotient_cogenerates (hE : FiniteDimensional ℚ_[l] E) (N : Type) [AddCommGroup N] [Module (OE E) N]
    (hN : ∀ v : N, ((l : OE E)) ^ k • v = 0) (v : N) (hv : v ≠ 0) :
    ∃ φ : N →+ WeightedShifting.Ok l k, (∀ (c : OE E) x, φ (c • x) = toTorsionQuotient E k c * φ x) ∧ φ v ≠ 0 := by
  haveI := IntegralDuality.integersIsDVR_holds l E hE
  have hT : Module.IsTorsionBySet (OE E) N (Ideal.span {((l : OE E)) ^ k} : Ideal (OE E)) := by
    rw [Ideal.span, Module.isTorsionBySet_span_singleton_iff]; exact hN
  letI : Module (IntegersModPrimePower₂ E k) N := hT.module
  letI := (quotientToOk E k).toModule
  have hsm : ∀ (c : OE E) (x : N), (mk _ c : IntegersModPrimePower₂ E k) • x = c • x := hT.mk_smul
  set A₀ : Ideal (OE E) := LinearMap.ker (LinearMap.toSpanSingleton (OE E) N v) with hA₀
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal A₀).principal
  have hl : (l : OE E) ^ k ∈ A₀ := hN v
  rw [ha] at hl
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hl
  let π : IntegersModPrimePower₂ E k →ₗ[IntegersModPrimePower₂ E k] N := LinearMap.toSpanSingleton _ N v
  let ψ : IntegersModPrimePower₂ E k →ₗ[IntegersModPrimePower₂ E k] WeightedShifting.Ok l k := LinearMap.toSpanSingleton _ _ (toTorsionQuotient E k b)
  have hle : LinearMap.ker π ≤ LinearMap.ker ψ := by
    intro r hr
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hc : c ∈ A₀ := by
      show c • v = 0
      rw [← hsm]
      exact hr
    rw [ha] at hc
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hc
    show quotientToOk E k (mk _ (d * a)) * toTorsionQuotient E k b = 0
    rw [qOk_mk, ← map_mul, mul_assoc, mul_comm a, hb, map_mul, toOk_pow_eq_zero, mul_zero]
  let i₀ := (LinearMap.ker π).liftQ π le_rfl
  let f₀ := (LinearMap.ker π).liftQ ψ hle
  have hi : Function.Injective i₀ := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
  obtain ⟨h, hh⟩ := (baer E k hE).extension_property i₀ hi f₀
  have hv1 : h v = toTorsionQuotient E k b := by
    have := LinearMap.congr_fun hh (Submodule.Quotient.mk 1)
    simp only [LinearMap.comp_apply, i₀, f₀, Submodule.liftQ_apply, π, ψ, LinearMap.toSpanSingleton_apply,
      one_smul] at this
    exact this
  refine ⟨h.toAddMonoidHom, fun c x => ?_, ?_⟩
  · show h (c • x) = toTorsionQuotient E k c * h x
    rw [← hsm, h.map_smul]
    rfl
  · show h v ≠ 0
    rw [hv1]
    intro h0
    obtain ⟨w, hw⟩ := div_step E k (a := a) (b := b) (by rw [mul_comm]; exact hb) 1 (by rw [map_one, mul_one]; exact h0)
    have hn : (1 : ℝ) = ‖(w : Ql l)‖ * ‖(a : Ql l)‖ := by
      have := congrArg (fun x : Ol l => ‖(x : Ql l)‖) hw
      simp only [OneMemClass.coe_one, norm_one, MulMemClass.coe_mul] at this
      rw [this, norm_mul]
      rfl
    have hu : IsUnit a := LocalLiftingRing.unit_iff.2 fun hlt => by
      nlinarith [norm_le w, norm_nonneg (w : Ql l), norm_nonneg (a : Ql l)]
    apply hv
    have hav : a • v = 0 := by
      have : a ∈ A₀ := by rw [ha]; exact Submodule.mem_span_singleton_self a
      exact this
    obtain ⟨u, rfl⟩ := hu
    have := congrArg (fun x => ((u⁻¹ : (OE E)ˣ) : OE E) • x) hav
    simpa [smul_smul] using this
end TorsionModuleCogenerator
end AutomorphicCohomology

end
end
section

open NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open AutomorphyLiftingStatement (Ol Ql)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl transl)
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace HeckeTranslationMatching
open LevelAnnihilationClasses IwasawaOrbitShapiro

theorem mem_triv (S : Type) [CommRing S] {G P : Type} [Group G] [AddCommGroup P] [Module S P] (K : Subgroup G) (f : G → P) :
    f ∈ (Level.triv S K).sub P ↔ ∀ k ∈ K, ∀ g, f (g * k) = f g := by
  constructor
  · intro h k hk g
    exact (h ⟨k, hk⟩ g).trans (one_smul S _)
  · intro h k g
    exact (h k.1 k.2 g).trans (one_smul S _).symm

theorem transl_dbl (S : Type) [CommRing S] {G H P : Type} [Group G] [Group H] [AddCommGroup P] [Module S P] (j : H →* G)
    (K : Subgroup H) (δ : H) (hf : (MulAction.orbit K (δ : H ⧸ K)).Finite) (f : G → P) (g : G) :
    transl P (dbl S j K δ) f g = ∑ h ∈ hf.toFinset, f (g * j h.out) := by
  rw [dbl, finsum_mem_eq_finite_toFinset_sum _ hf, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [ArithmeticGroupCohomology.transl_single, one_smul]

section
variable {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] {E : Cf l} {Sn : Finset (Pl L)}
  {P : Type} [AddCommGroup P] [Module (Ol l) P] [Module (OE E) P]

theorem sub_iff (f : GLa L m → P) :
    f ∈ (Level.triv (OE E) (kS m Sn)).sub P ↔ f ∈ (WeightedShifting.hyperspecialAwayLevel l m Sn).sub P := by
  rw [mem_triv]
  exact (mem_triv (Ol l) (kS m Sn) f).symm

theorem diag_x (x : WeightedShifting.IxG m Sn) : ∀ i j, i ≠ j →
    (if x.2.2 then UnitaryTraceFormula.tk x.1.1 m x.2.1 else (UnitaryTraceFormula.tk x.1.1 m x.2.1)⁻¹).val i j = 0 := by
  split_ifs
  · exact SphericalOperatorsAllLevels.tk_apply_eq_zero_of_ne₂ _ _
  · exact SphericalHeckeIntegral.inv_diag _ (SphericalOperatorsAllLevels.tk_apply_eq_zero_of_ne₂ _ _)

theorem transl_alg (S : Type) [CommRing S] {G Q : Type} [Group G] [AddCommGroup Q] [Module S Q] (c : S) (f : G → Q) :
    transl Q (algebraMap S (MonoidAlgebra S G) c) f = c • f := by
  rw [AlgHom.commutes]
  rfl
theorem matchA (hPs : ∀ (c : OE E) (x : P), c • x = WeightedShifting.integersInclusion E c • x)
    (a : (Level.triv (OE E) (kS m Sn)).Act (SphericalOperatorRing m Sn E)) (ha : IsDblA a)
    (Ac : (WeightedShifting.hyperspecialAwayLevel l m Sn).Act (WeightedShifting.HeckeRingGLAwayS l m Sn)) (hAc : WeightedShifting.IsSphG l Ac) (r : SphericalOperatorRing m Sn E) :
    ∀ f ∈ (Level.triv (OE E) (kS m Sn)).sub P, transl P (a.op r) f = transl P (Ac.op (r.map (WeightedShifting.integersInclusion E))) f := by
  induction r using MvPolynomial.induction_on with
  | C c =>
    intro f hf
    have e2 : Ac.op ((C c : SphericalOperatorRing m Sn E).map (WeightedShifting.integersInclusion E)) - algebraMap (Ol l) _ (WeightedShifting.integersInclusion E c) ∈ (WeightedShifting.hyperspecialAwayLevel l m Sn).ideal := by
      rw [MvPolynomial.map_C]
      exact Ac.alg _
    refine (ArithmeticGroupCohomology.Level.Act.congr P (a.alg c) hf).trans (Eq.trans ?_ (ArithmeticGroupCohomology.Level.Act.congr P e2 ((sub_iff f).1 hf)).symm)
    rw [transl_alg, transl_alg]
    funext g
    exact hPs c (f g)
  | add p q hp hq =>
    intro f hf
    have e2 : Ac.op ((p + q).map (WeightedShifting.integersInclusion E)) - (Ac.op (p.map (WeightedShifting.integersInclusion E)) + Ac.op (q.map (WeightedShifting.integersInclusion E))) ∈
        (WeightedShifting.hyperspecialAwayLevel l m Sn).ideal := by
      rw [map_add]
      exact Ac.add _ _
    refine (ArithmeticGroupCohomology.Level.Act.congr P (a.add p q) hf).trans (Eq.trans ?_ (ArithmeticGroupCohomology.Level.Act.congr P e2 ((sub_iff f).1 hf)).symm)
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hp f hf, hq f hf]
  | mul_X p x hp =>
    intro f hf
    have hf' := (sub_iff f).1 hf
    have h1 : transl P (a.op (X x)) f = transl P (Ac.op (X x)) f := by
      rw [ArithmeticGroupCohomology.Level.Act.congr P (ha x) hf, ArithmeticGroupCohomology.Level.Act.congr P (hAc x) hf']
      funext g
      rw [transl_dbl _ _ _ _ (SphericalOperatorsAllLevels.orb_fin _ _ (diag_x x)), transl_dbl _ _ _ _ (SphericalOperatorsAllLevels.orb_fin _ _ (diag_x x))]
    have hm : transl P (a.op (X x)) f ∈ (Level.triv (OE E) (kS m Sn)).sub P := ArithmeticGroupCohomology.Level.transl_mem _ (a.mem _) hf
    have e2 : Ac.op ((p * X x).map (WeightedShifting.integersInclusion E)) - Ac.op (p.map (WeightedShifting.integersInclusion E)) * Ac.op (X x) ∈ (WeightedShifting.hyperspecialAwayLevel l m Sn).ideal := by
      rw [map_mul, MvPolynomial.map_X]
      exact Ac.mul _ _
    refine (ArithmeticGroupCohomology.Level.Act.congr P (a.mul p (X x)) hf).trans (Eq.trans ?_ (ArithmeticGroupCohomology.Level.Act.congr P e2 hf').symm)
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hp _ hm, h1]
end
end HeckeTranslationMatching
end AutomorphicCohomology
end
end
section

open NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open AutomorphyLiftingStatement (Ol Ql)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl transl)
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace HeckeAnnihilation
open LevelAnnihilationClasses IwasawaOrbitShapiro HeckeTranslationMatching
variable {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] {E : Cf l} {Sn : Finset (Pl L)}
  {Γ : Subgroup (GLq L m)}

def eqv {P : Type} [AddCommGroup P] [Module (Ol l) P] [Module (OE E) P]
    (a : (Level.triv (OE E) (kS m Sn)).Act (SphericalOperatorRing m Sn E)) (Ac : (WeightedShifting.hyperspecialAwayLevel l m Sn).Act (WeightedShifting.HeckeRingGLAwayS l m Sn)) :
    (LevelFunctionModule a Γ P).V ≃+ (coefficientModule Ac (1 : Representation (Ol l) Γ P) ((rationalToAdelicGL₅ L m).comp Γ.subtype)).V where
  toFun f := (⟨(f : ArithmeticGroupCohomology.Fn a P).1, (sub_iff _).1 (f : ArithmeticGroupCohomology.Fn a P).2⟩ : ArithmeticGroupCohomology.Fn Ac P)
  invFun f := (⟨(f : ArithmeticGroupCohomology.Fn Ac P).1, (sub_iff _).2 (f : ArithmeticGroupCohomology.Fn Ac P).2⟩ : ArithmeticGroupCohomology.Fn a P)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem smul_groupCohomology_eq_zero_transfer {P : Type} [AddCommGroup P] [Module (Ol l) P] [Module (OE E) P] (hPs : ∀ (c : OE E) (x : P), c • x = WeightedShifting.integersInclusion E c • x)
    (a : (Level.triv (OE E) (kS m Sn)).Act (SphericalOperatorRing m Sn E)) (ha : IsDblA a)
    (Ac : (WeightedShifting.hyperspecialAwayLevel l m Sn).Act (WeightedShifting.HeckeRingGLAwayS l m Sn)) (hAc : WeightedShifting.IsSphG l Ac) (t : SphericalOperatorRing m Sn E) (j : ℕ)
    (h : ∀ x : groupCohomology (coefficientModule Ac (1 : Representation (Ol l) Γ P) ((rationalToAdelicGL₅ L m).comp Γ.subtype)) j,
      t.map (WeightedShifting.integersInclusion E) • x = 0) :
    ∀ x : groupCohomology (LevelFunctionModule a Γ P) j, t • x = 0 := by
  obtain ⟨F, hF⟩ := CohomologyRestrictScalars.cohomologyRestrictScalars_holds _ _ _ (MvPolynomial.map (WeightedShifting.integersInclusion E)) (LevelFunctionModule a Γ P) _ (eqv a Ac) (fun g v => rfl)
    (fun r v => Subtype.ext (matchA hPs a ha Ac hAc r _ (v : ArithmeticGroupCohomology.Fn a P).2)) j
  intro x
  apply F.injective
  rw [hF, map_zero]
  exact h _

theorem prodKill (Ac : (WeightedShifting.hyperspecialAwayLevel l m Sn).Act (WeightedShifting.HeckeRingGLAwayS l m Sn)) (t : SphericalOperatorRing m Sn E) (k j : ℕ) (Y : Type)
    (ht : t.map (WeightedShifting.integersInclusion E) ∈ Module.annihilator (WeightedShifting.HeckeRingGLAwayS l m Sn) (WeightedShifting.HeckeCohomologyGL l Ac Γ k j)) :
    ∀ x : groupCohomology (coefficientModule Ac (1 : Representation (Ol l) Γ (Y → WeightedShifting.Ok l k)) ((rationalToAdelicGL₅ L m).comp Γ.subtype)) j,
      t.map (WeightedShifting.integersInclusion E) • x = 0 := by
  let p : ∀ y : Y, coefficientModule Ac (1 : Representation (Ol l) Γ (Y → WeightedShifting.Ok l k)) ((rationalToAdelicGL₅ L m).comp Γ.subtype) ⟶
      coefficientModule Ac (1 : Representation (Ol l) Γ (WeightedShifting.Ok l k)) ((rationalToAdelicGL₅ L m).comp Γ.subtype) := fun y =>
    FunctionModuleMaps.fnHom Ac _ 1 1 (LinearMap.proj y) (fun _ _ => rfl)
  have hbij : Function.Bijective fun x y => (p y).hom x := by
    constructor
    · intro F F' h
      refine ArithmeticGroupCohomology.Fn.ext (a := Ac) (N := Y → WeightedShifting.Ok l k) fun g => funext fun y => ?_
      have := congrArg (fun G : ArithmeticGroupCohomology.Fn Ac (WeightedShifting.Ok l k) => G.val g) (congrFun h y)
      exact this
    · intro G
      refine ⟨(⟨fun (g : GLa L m) (y : Y) => ArithmeticGroupCohomology.Fn.val (a := Ac) (N := WeightedShifting.Ok l k) (G y) g, ?_⟩ : ArithmeticGroupCohomology.Fn Ac (Y → WeightedShifting.Ok l k)), ?_⟩
      · refine (mem_triv (Ol l) (kS m Sn) _).2 fun κ hκ g => funext fun y => ?_
        exact (mem_triv (Ol l) (kS m Sn) _).1 (show ArithmeticGroupCohomology.Fn Ac (WeightedShifting.Ok l k) from G y).2 κ hκ g
      · funext y
        exact ArithmeticGroupCohomology.Fn.ext (a := Ac) (N := WeightedShifting.Ok l k) fun g => rfl
  obtain ⟨e⟩ := cohIso_holds.2.2 (WeightedShifting.HeckeRingGLAwayS l m Sn) Γ Y _ _ p hbij j
  intro x
  apply e.injective
  rw [map_smul, map_zero]
  funext y
  rw [Pi.smul_apply, Pi.zero_apply]
  exact (Module.mem_annihilator.1 ht) (e x y)

theorem integersInclusion_smul_eq_toOk_mul (E : Cf l) (k : ℕ) (c : OE E) (z : WeightedShifting.Ok l k) : WeightedShifting.integersInclusion E c • z = TorsionModuleCogenerator.toTorsionQuotient E k c * z := by
  rw [Algebra.smul_def]
  rfl

theorem hKill_holds : HKill := by
  intro L _ _ m l _ E Sn Γ D k hm hE Ac hAc a ha t ht N _ _ hN j hj x
  let _ : Module (OE E) (WeightedShifting.Ok l k) := Module.compHom _ (WeightedShifting.integersInclusion E)
  let 𝒦 : Rep.{0} (SphericalOperatorRing m Sn E) Γ → Prop := fun M => ∃ (N' : Type) (_ : AddCommGroup N') (_ : Module (OE E) N'),
    (∀ v : N', ((l : OE E)) ^ k • v = 0) ∧ M = LevelFunctionModule a Γ N'
  refine DimensionShiftLower.shiftLo t D 𝒦 ?_ j hj (LevelFunctionModule a Γ N) ⟨N, _, _, hN, rfl⟩ x
  rintro M ⟨N', _, _, hN', rfl⟩
  let Y : Type := {φ : N' →+ WeightedShifting.Ok l k // ∀ (c : OE E) v, φ (c • v) = TorsionModuleCogenerator.toTorsionQuotient E k c * φ v}
  let ι' : N' →ₗ[OE E] (Y → WeightedShifting.Ok l k) :=
    { toFun := fun v φ => φ.1 v
      map_add' := fun v v' => funext fun φ => φ.1.map_add v v'
      map_smul' := fun c v => funext fun φ => by
        show φ.1 (c • v) = WeightedShifting.integersInclusion E c • φ.1 v
        rw [φ.2, integersInclusion_smul_eq_toOk_mul] }
  have hi : Function.Injective ι' := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hne
    obtain ⟨φ, hφ, hφv⟩ := TorsionModuleCogenerator.torsionQuotient_cogenerates E k hE N' hN' v hne
    exact hφv (congrFun hv ⟨φ, hφ⟩)
  let C := (Y → WeightedShifting.Ok l k) ⧸ LinearMap.range ι'
  let π := (LinearMap.range ι').mkQ
  have hC : ∀ z : C, ((l : OE E)) ^ k • z = 0 := by
    intro z
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [← Submodule.Quotient.mk_smul]
    have h0 : ((l : OE E)) ^ k • p = 0 := funext fun y => by
      show WeightedShifting.integersInclusion E ((l : OE E) ^ k) • p y = 0
      rw [integersInclusion_smul_eq_toOk_mul, TorsionModuleCogenerator.toOk_pow_eq_zero, zero_mul]
    rw [h0, Submodule.Quotient.mk_zero]
  have hPs : ∀ (c : OE E) (z : Y → WeightedShifting.Ok l k), c • z = WeightedShifting.integersInclusion E c • z := fun c z => rfl
  have w := CoefficientShortComplex.comp_zero a ((rationalToAdelicGL₅ L m).comp Γ.subtype) 1 1 1 ι' π (fun _ _ => rfl) (fun _ _ => rfl)
    (fun v => (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ _))
  refine ⟨LevelFunctionModule a Γ (Y → WeightedShifting.Ok l k), LevelFunctionModule a Γ C, _, _, w, ?_, ⟨C, _, _, hC, rfl⟩, fun j' hj' y =>
    smul_groupCohomology_eq_zero_transfer hPs a ha Ac hAc t j' (prodKill Ac t k j' Y (ht j' hj')) y⟩
  exact CoefficientShortComplex.sc_exact a _ 1 1 1 ι' π (fun _ _ => rfl) (fun _ _ => rfl)
    (fun v => (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ _)) hi
    (fun y => by rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range])
    (Submodule.mkQ_surjective _)
end HeckeAnnihilation
end AutomorphicCohomology
end
end
section

noncomputable section
namespace AutomorphicCohomology
namespace CohomologyAnnihilation
theorem killC_of_iwasawa_of_shapiro (hI : IwasawaOrbitShapiro.AdelicIwasawaApproximation) (hO : IwasawaOrbitShapiro.OrbSh) (hC : LevelAnnihilationClasses.ClsV) : ClassKillingTop.HeckePowerAnnihilatesCohomology :=
  AnnihilationScalarChange.killC_of_annihilatesAfterScalarChange (AnnihilationScalarChangeProof.annihilatesAfterScalarChange_of SphericalHeckeIntegral.sphericalHeckeOverIntegers_holds
    (SphericalHeckeRestriction.vKill_of SphericalHeckeRestriction.sphK_holds HeckeAnnihilation.hKill_holds hI hO) hC)
end CohomologyAnnihilation
end AutomorphicCohomology
end
end
section

open scoped Classical
open ArithmeticGroupCohomology (Level)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace FixedVectorRestriction
open HeckeProjectionAwayFactor

variable {S T G N : Type} [CommRing S] [CommRing T] [Algebra S T] [Group G] [AddCommGroup N] [Module S N]

theorem fix_val {L : Subgroup G} {a : (Level.triv S L).Act T} (f : ArithmeticGroupCohomology.Fn a N) {k : G} (hk : k ∈ L) (g : G) :
    f.val (g * k) = f.val g :=
  (f.2 ⟨k, hk⟩ g).trans (one_smul S _)

theorem rho_val {P : Type} [Group P] {L : Subgroup G} {a : (Level.triv S L).Act T} (jP : P →* G) (p : P)
    (f : ArithmeticGroupCohomology.Fn a N) (g : G) : ArithmeticGroupCohomology.Fn.val (a := a) ((coefficientModule a (1 : Representation S P N) jP).ρ p f) g = f.val ((jP p)⁻¹ * g) := rfl

variable {e : G →* G} (he : Idem e) {K K' : Subgroup G}
include he

def twistedRestriction₂ (a' : (Level.triv S K).Act T) (a : (Level.triv S K').Act T) (hK : ∀ k ∈ K', e k ∈ K) (κ : G)
    (hκ : e κ = 1) (f : ArithmeticGroupCohomology.Fn a' N) : ArithmeticGroupCohomology.Fn a N :=
  ⟨fun g => f.val (e g * κ), fun k g => by
    show f.val (e (g * k.1) * κ) = ((Level.triv S K').χ k).val • f.val (e g * κ)
    rw [triv_chi, one_smul, map_mul, mul_assoc, he.comm k.1 κ hκ, ← mul_assoc]
    exact fix_val f (hK _ k.2) _⟩

theorem twistedRestriction_val (a' : (Level.triv S K).Act T) (a : (Level.triv S K').Act T) (hK : ∀ k ∈ K', e k ∈ K) (κ : G)
    (hκ : e κ = 1) (f : ArithmeticGroupCohomology.Fn a' N) (g : G) : (twistedRestriction₂ he a' a hK κ hκ f).val g = f.val (e g * κ) := rfl

omit he in
variable (e N) in
def CommutesWithTwistedRestriction (y : MonoidAlgebra S G) : Prop :=
  ∀ (f : G → N) (κ : G), e κ = 1 → ∀ g, ArithmeticGroupCohomology.transl N y (fun x => f (e x * κ)) g = ArithmeticGroupCohomology.transl N y f (e g * κ)

theorem commutesWithTwistedRestriction_single (h : G) (hh : e h = h) (c : S) : CommutesWithTwistedRestriction N e (MonoidAlgebra.single h c) := by
  intro f κ hκ g
  simp only [ArithmeticGroupCohomology.transl_single, map_mul]
  rw [mul_assoc, he.comm h κ hκ, hh, mul_assoc]

omit he in
theorem commutesWithTwistedRestriction_zero : CommutesWithTwistedRestriction N e (0 : MonoidAlgebra S G) := fun f κ hκ g => by simp

omit he in
theorem commutesWithTwistedRestriction_add {x y : MonoidAlgebra S G} (hx : CommutesWithTwistedRestriction N e x) (hy : CommutesWithTwistedRestriction N e y) : CommutesWithTwistedRestriction N e (x + y) :=
  fun f κ hκ g => by simp only [map_add, LinearMap.add_apply, Pi.add_apply, hx f κ hκ g, hy f κ hκ g]

omit he in
theorem commutesWithTwistedRestriction_finsum {α : Type} (s : Set α) (F : α → MonoidAlgebra S G) (h : ∀ x ∈ s, CommutesWithTwistedRestriction N e (F x)) :
    CommutesWithTwistedRestriction N e (∑ᶠ x ∈ s, F x) :=
  finsum_mem_induction _ commutesWithTwistedRestriction_zero (fun _ _ => commutesWithTwistedRestriction_add) h


theorem twistedRestriction_X_smul {σ : Type} (a' : (Level.triv S K).Act (MvPolynomial σ S)) (a : (Level.triv S K').Act (MvPolynomial σ S))
    (hK : ∀ k ∈ K', e k ∈ K) (κ : G) (hκ : e κ = 1) (x : σ) (y : MonoidAlgebra S G) (hy : CommutesWithTwistedRestriction N e y)
    (h1 : a'.op (MvPolynomial.X x) - y ∈ (Level.triv S K).ideal) (h2 : a.op (MvPolynomial.X x) - y ∈ (Level.triv S K').ideal)
    (f : ArithmeticGroupCohomology.Fn a' N) : twistedRestriction₂ he a' a hK κ hκ ((MvPolynomial.X x : MvPolynomial σ S) • f) =
      (MvPolynomial.X x : MvPolynomial σ S) • twistedRestriction₂ he a' a hK κ hκ f :=
  ArithmeticGroupCohomology.Fn.ext fun g => (congrFun (ArithmeticGroupCohomology.Level.Act.congr N h1 f.2) (e g * κ)).trans ((hy f.val κ hκ g).symm.trans
    (congrFun (ArithmeticGroupCohomology.Level.Act.congr N h2 (twistedRestriction₂ he a' a hK κ hκ f).2) g).symm)

def HeckeGeneratorCompatibility {σ : Type} (a' : (Level.triv S K).Act (MvPolynomial σ S)) (a : (Level.triv S K').Act (MvPolynomial σ S)) : Prop :=
  ∀ x : σ, ∃ y, CommutesWithTwistedRestriction N e y ∧ a'.op (MvPolynomial.X x) - y ∈ (Level.triv S K).ideal ∧
    a.op (MvPolynomial.X x) - y ∈ (Level.triv S K').ideal

theorem twistedRestriction_smul {σ : Type} (a' : (Level.triv S K).Act (MvPolynomial σ S)) (a : (Level.triv S K').Act (MvPolynomial σ S))
    (hK : ∀ k ∈ K', e k ∈ K) (κ : G) (hκ : e κ = 1) (hX : HeckeGeneratorCompatibility (N := N) (e := e) a' a) (t : MvPolynomial σ S) :
    ∀ f : ArithmeticGroupCohomology.Fn a' N, twistedRestriction₂ he a' a hK κ hκ (t • f) = t • twistedRestriction₂ he a' a hK κ hκ f := by
  induction t using MvPolynomial.induction_on with
  | C s =>
    intro f
    rw [← MvPolynomial.algebraMap_eq, algebraMap_smul, algebraMap_smul]
    rfl
  | add p q hp hq =>
    intro f
    rw [add_smul, add_smul, ← hp, ← hq]
    rfl
  | mul_X p x hp =>
    intro f
    obtain ⟨y, hy, h1, h2⟩ := hX x
    rw [mul_comm, mul_smul, mul_smul, ← hp, twistedRestriction_X_smul he a' a hK κ hκ x y hy h1 h2]

def twistedRestrictionLinear {σ P Γ : Type} [Group P] [Group Γ] (jP : P →* G) (jΓ : Γ →* G) (a' : (Level.triv S K).Act (MvPolynomial σ S))
    (a : (Level.triv S K').Act (MvPolynomial σ S)) (hK : ∀ k ∈ K', e k ∈ K) (κ : G) (hκ : e κ = 1) (hX : HeckeGeneratorCompatibility (N := N) (e := e) a' a) :
    (coefficientModule a' (1 : Representation S P N) jP).V →ₗ[MvPolynomial σ S] (coefficientModule a (1 : Representation S Γ N) jΓ).V where
  toFun := twistedRestriction₂ he a' a hK κ hκ
  map_add' _ _ := rfl
  map_smul' t f := twistedRestriction_smul he a' a hK κ hκ hX t f

theorem twistedRestrictionLinear_val {σ P Γ : Type} [Group P] [Group Γ] (jP : P →* G) (jΓ : Γ →* G) (a' : (Level.triv S K).Act (MvPolynomial σ S))
    (a : (Level.triv S K').Act (MvPolynomial σ S)) (hK : ∀ k ∈ K', e k ∈ K) (κ : G) (hκ : e κ = 1) (hX : HeckeGeneratorCompatibility (N := N) (e := e) a' a)
    (f : (coefficientModule a' (1 : Representation S P N) jP).V) (g : G) :
    ArithmeticGroupCohomology.Fn.val (a := a) (twistedRestrictionLinear he jP jΓ a' a hK κ hκ hX f) g = ArithmeticGroupCohomology.Fn.val (a := a') f (e g * κ) := rfl

theorem twistedRestrictionLinear_equivariant {σ P Γ : Type} [Group P] [Group Γ] (jP : P →* G) (jΓ : Γ →* G) (ι : Γ →* P) (hj : ∀ γ, jΓ γ = jP (ι γ))
    (a' : (Level.triv S K).Act (MvPolynomial σ S)) (a : (Level.triv S K').Act (MvPolynomial σ S)) (hK : ∀ k ∈ K', e k ∈ K)
    (κ : G) (hκ : e κ = 1) (hX : HeckeGeneratorCompatibility (N := N) (e := e) a' a) (h4 : ∀ γ, κ⁻¹ * proj he (jΓ γ) * κ ∈ K) (γ : Γ)
    (f : (coefficientModule a' (1 : Representation S P N) jP).V) :
    twistedRestrictionLinear he jP jΓ a' a hK κ hκ hX ((coefficientModule a' (1 : Representation S P N) jP).ρ (ι γ) f) =
      (coefficientModule a (1 : Representation S Γ N) jΓ).ρ γ (twistedRestrictionLinear he jP jΓ a' a hK κ hκ hX f) := by
  apply ArithmeticGroupCohomology.Fn.ext (a := a); intro g
  show ArithmeticGroupCohomology.Fn.val (a := a') f ((jP (ι γ))⁻¹ * (e g * κ)) = ArithmeticGroupCohomology.Fn.val (a := a') f (e ((jΓ γ)⁻¹ * g) * κ)
  rw [← hj]
  have hc := he.comm g (proj he (jΓ γ)⁻¹) (e_proj he _)
  have key : (jΓ γ)⁻¹ * (e g * κ) = e ((jΓ γ)⁻¹ * g) * κ * (κ⁻¹ * proj he (jΓ γ) * κ)⁻¹ := by
    calc (jΓ γ)⁻¹ * (e g * κ) = e (jΓ γ)⁻¹ * proj he (jΓ γ)⁻¹ * e g * κ := by rw [e_mul he]; group
      _ = e (jΓ γ)⁻¹ * (e g * proj he (jΓ γ)⁻¹) * κ := by rw [hc]; group
      _ = _ := by simp only [map_mul, map_inv]; group
  rw [key]
  exact fix_val (a := a') f (inv_mem (h4 γ)) _

end FixedVectorRestriction
end AutomorphicCohomology
end
end
section

open scoped Classical
open ArithmeticGroupCohomology (Level)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace AbstractOrbitDecomposition
open HeckeProjectionAwayFactor FixedVectorRestriction

variable {S G N : Type} [CommRing S] [Group G] [AddCommGroup N] [Module S N]
  {e : G →* G} (he : Idem e) {K K' : Subgroup G}
include he

theorem orb_abs {σ P Γ I : Type} [Group P] [Group Γ] (jP : P →* G) (jΓ : Γ →* G) (ι : Γ →* P) (hj : ∀ γ, jΓ γ = jP (ι γ))
    (a' : (Level.triv S K).Act (MvPolynomial σ S)) (a : (Level.triv S K').Act (MvPolynomial σ S))
    (hK : ∀ k ∈ K', e k ∈ K) (hKK : K ≤ K') (hpK : ∀ g, proj he g ∈ K') (hX : HeckeGeneratorCompatibility (N := N) (e := e) a' a)
    (κ : I → G) (hκ : ∀ i, e (κ i) = 1) (h4 : ∀ i γ, (κ i)⁻¹ * proj he (jΓ γ) * κ i ∈ K)
    (hcov : ∀ g, ∃ z : I × P × G, ∃ k ∈ K, g = (jP z.2.1)⁻¹ * e z.2.2 * κ z.1 * k)
    (huniq : ∀ i i' q q' h h', ∀ k ∈ K, ∀ k' ∈ K, (jP q)⁻¹ * e h * κ i * k = (jP q')⁻¹ * e h' * κ i' * k' →
      i = i' ∧ ∃ γ, ι γ = q' * q⁻¹) :
    ∃ φ : I → ((coefficientModule a' (1 : Representation S P N) jP).V →ₗ[MvPolynomial σ S] (coefficientModule a (1 : Representation S Γ N) jΓ).V),
      (∀ i γ v, φ i ((coefficientModule a' (1 : Representation S P N) jP).ρ (ι γ) v) =
        (coefficientModule a (1 : Representation S Γ N) jΓ).ρ γ (φ i v)) ∧
      Function.Injective (fun v i (p : P) => φ i ((coefficientModule a' (1 : Representation S P N) jP).ρ p v)) ∧
      ∀ F : I → P → (coefficientModule a (1 : Representation S Γ N) jΓ).V,
        (∀ i γ p, F i (ι γ * p) = (coefficientModule a (1 : Representation S Γ N) jΓ).ρ γ (F i p)) →
        ∃ v, ∀ i p, φ i ((coefficientModule a' (1 : Representation S P N) jP).ρ p v) = F i p := by
  refine ⟨fun i => twistedRestrictionLinear he jP jΓ a' a hK (κ i) (hκ i) hX,
    fun i γ v => twistedRestrictionLinear_equivariant he jP jΓ ι hj a' a hK (κ i) (hκ i) hX (h4 i) γ v, ?_, ?_⟩
  · intro v v' hvv
    apply ArithmeticGroupCohomology.Fn.ext (a := a'); intro g
    obtain ⟨⟨i, q, h⟩, k, hk, rfl⟩ := hcov g
    rw [fix_val (a := a') v hk, fix_val (a := a') v' hk]
    have := congrArg (fun F => ArithmeticGroupCohomology.Fn.val (a := a) (F i q) h) hvv
    change ArithmeticGroupCohomology.Fn.val (a := a') v ((jP q)⁻¹ * (e h * κ i)) = ArithmeticGroupCohomology.Fn.val (a := a') v' ((jP q)⁻¹ * (e h * κ i)) at this
    simpa only [mul_assoc] using this
  · intro F hF
    choose z k hk hz using hcov
    let vf : G → N := fun g => ArithmeticGroupCohomology.Fn.val (a := a) (F (z g).1 (z g).2.1) (e (z g).2.2)
    have key : ∀ i q h k0, k0 ∈ K → vf ((jP q)⁻¹ * e h * κ i * k0) = ArithmeticGroupCohomology.Fn.val (a := a) (F i q) (e h) := by
      intro i q h k0 hk0
      have E := hz ((jP q)⁻¹ * e h * κ i * k0)
      have hkk := hk ((jP q)⁻¹ * e h * κ i * k0)
      show ArithmeticGroupCohomology.Fn.val (a := a) (F (z ((jP q)⁻¹ * e h * κ i * k0)).1 (z ((jP q)⁻¹ * e h * κ i * k0)).2.1)
        (e (z ((jP q)⁻¹ * e h * κ i * k0)).2.2) = _
      generalize z ((jP q)⁻¹ * e h * κ i * k0) = zz at E ⊢
      generalize k ((jP q)⁻¹ * e h * κ i * k0) = kk at E hkk
      obtain ⟨i', q', h'⟩ := zz
      obtain ⟨rfl, γ, hγ⟩ := huniq i i' q q' h h' k0 hk0 kk hkk E
      have hq : q' = ι γ * q := by rw [hγ]; group
      rw [hq, hF]
      show ArithmeticGroupCohomology.Fn.val (a := a) (F i q) ((jΓ γ)⁻¹ * e h') = _
      have E3 : e h' = jP q' * ((jP q)⁻¹ * e h * κ i * k0) * kk⁻¹ * (κ i)⁻¹ := by rw [E]; group
      have E2 : (jΓ γ)⁻¹ * e h' = e h * (κ i * (k0 * kk⁻¹) * (κ i)⁻¹) := by
        rw [hj, hγ, map_mul, map_inv, E3]; group
      have hκ' : κ i ∈ K' := by have := hpK (κ i); rwa [proj_fix he (hκ i)] at this
      rw [E2]
      exact fix_val (a := a) (F i q) (mul_mem (mul_mem hκ' (hKK (mul_mem hk0 (inv_mem hkk)))) (inv_mem hκ')) _
    let v : ArithmeticGroupCohomology.Fn a' N := ⟨vf, fun k0 g => by
      show vf (g * k0.1) = ((Level.triv S K).χ k0).val • vf g
      rw [triv_chi, one_smul]
      have h1 := key (z g).1 (z g).2.1 (z g).2.2 (k g * k0.1) (mul_mem (hk g) k0.2)
      have h2 := key (z g).1 (z g).2.1 (z g).2.2 (k g) (hk g)
      rw [← mul_assoc, ← hz g] at h1
      rw [← hz g] at h2
      rw [h1, h2]⟩
    refine ⟨v, fun i p => ?_⟩
    apply ArithmeticGroupCohomology.Fn.ext (a := a); intro g
    show vf ((jP p)⁻¹ * (e g * κ i)) = ArithmeticGroupCohomology.Fn.val (a := a) (F i p) g
    rw [show (jP p)⁻¹ * (e g * κ i) = (jP p)⁻¹ * e g * κ i * 1 by group, key i p g 1 (one_mem _)]
    exact (fix_val (a := a) (F i p) (hpK g) (e g)).symm.trans (by rw [e_mul he])

end AbstractOrbitDecomposition
end AutomorphicCohomology
end
end
section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace OrbitRepresentatives
open HeckeProjectionAwayFactor

variable {G : Type} [Group G] {e : G →* G} (he : Idem e)
include he

theorem reps {P Γ : Type} [Group P] [Group Γ] (jP : P →* G) (ι : Γ →* P) (K C : Subgroup G)
    (hC : ∀ c ∈ C, e c = 1) (hKe : ∀ k ∈ K, proj he k ∈ K)
    (hn : ∀ c ∈ C, ∀ k ∈ K, e k = 1 → c⁻¹ * k * c ∈ K)
    (hΓ : ∀ p, proj he (jP p) ∈ K ↔ ∃ γ, ι γ = p)
    (hI : ∀ g, ∃ p, proj he (jP p * g) ∈ C) :
    ∃ (I : Type) (κ : I → G), (∀ i, e (κ i) = 1) ∧ (∀ i γ, (κ i)⁻¹ * proj he (jP (ι γ)) * κ i ∈ K) ∧
      (∀ g, ∃ z : I × P × G, ∃ k ∈ K, g = (jP z.2.1)⁻¹ * e z.2.2 * κ z.1 * k) ∧
      ∀ i i' q q' h h', ∀ k ∈ K, ∀ k' ∈ K, (jP q)⁻¹ * e h * κ i * k = (jP q')⁻¹ * e h' * κ i' * k' →
        i = i' ∧ ∃ γ, ι γ = q' * q⁻¹ := by
  let H : Subgroup G := ((proj he).comp jP).range
  let s : Setoid C := (DoubleCoset.setoid (H : Set G) (K : Set G)).comap Subtype.val
  have hs : ∀ a b : C, s a b ↔ ∃ p, ∃ k ∈ K, (b : G) = proj he (jP p) * a * k := fun a b => by
    show DoubleCoset.setoid (H : Set G) (K : Set G) a b ↔ _
    rw [DoubleCoset.rel_iff]
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, k, hk, h⟩; exact ⟨p, k, hk, h⟩
    · rintro ⟨p, k, hk, h⟩; exact ⟨_, ⟨p, rfl⟩, k, hk, h⟩
  refine ⟨Quotient s, fun i => (i.out : G), fun i => hC _ i.out.2,
    fun i γ => hn _ i.out.2 _ ((hΓ _).2 ⟨γ, rfl⟩) (e_proj he _), fun g => ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hI g
    obtain ⟨q, k, hk, h⟩ := (hs _ _).1 (Quotient.mk_out (s := s) ⟨_, hp⟩)
    refine ⟨(Quotient.mk s ⟨_, hp⟩, q⁻¹ * p, (jP q)⁻¹ * (jP p * g)), k, hk, ?_⟩
    show g = (jP (q⁻¹ * p))⁻¹ * e ((jP q)⁻¹ * (jP p * g)) * ((Quotient.mk s ⟨_, hp⟩).out : G) * k
    generalize ((Quotient.mk s ⟨_, hp⟩).out : G) = κ at h ⊢
    change proj he (jP p * g) = _ at h
    have h1 := e_mul he (jP p * g)
    have h2 := mul_e he (jP q)
    have h3 := he.comm (jP p * g) _ (e_proj he (jP q))
    rw [map_mul e, map_inv e, map_mul jP, map_inv jP]
    rw [h] at h1
    generalize e (jP p * g) = x at *
    generalize proj he (jP q) = y at *
    calc g = (jP p)⁻¹ * (jP p * g) := by group
      _ = (jP p)⁻¹ * (x * y) * κ * k := by rw [← h1]; group
      _ = (jP p)⁻¹ * (y * e (jP q) * (e (jP q))⁻¹ * x) * κ * k := by rw [h3]; group
      _ = _ := by rw [h2]; group
  · intro i i' q q' h h' k hk k' hk' E
    have E' := congrArg (proj he) E
    simp only [map_mul, map_inv, proj_e he, mul_one, proj_fix he (hC _ i.out.2), proj_fix he (hC _ i'.out.2)] at E'
    have F : (i'.out : G) = proj he (jP (q' * q⁻¹)) * i.out * (proj he k * (proj he k')⁻¹) := by
      simp only [map_mul, map_inv]
      calc (i'.out : G) = proj he (jP q') * ((proj he (jP q'))⁻¹ * i'.out * proj he k') * (proj he k')⁻¹ := by group
        _ = _ := by rw [← E']; group
    have hkk := mul_mem (hKe k hk) (inv_mem (hKe k' hk'))
    obtain rfl : i = i' := Quotient.out_equiv_out.1 ((hs _ _).2 ⟨_, _, hkk, F⟩)
    refine ⟨rfl, (hΓ _).1 ?_⟩
    have := hn _ (inv_mem i.out.2) _ (inv_mem hkk) (by rw [map_inv, map_mul, map_inv, e_proj, e_proj]; simp)
    convert this using 1
    calc proj he (jP (q' * q⁻¹)) = (proj he (jP (q' * q⁻¹)) * i.out * (proj he k * (proj he k')⁻¹)) *
          (proj he k * (proj he k')⁻¹)⁻¹ * (i.out : G)⁻¹ := by group
      _ = _ := by rw [← F]; group

end OrbitRepresentatives
end AutomorphicCohomology
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace OrbitDecomposition
namespace OrbitRepresentativesGL
open LevelAnnihilationClasses IwasawaOrbitShapiro HeckeProjectionAwayFactor FixedVectorRestriction
variable {L : Fld} [NumberField L] [IsCMField L] {m : ℕ}

theorem mem_prodGL_iff {J : ∀ w : Pl L, Subgroup (GL (Fin m) (Fv L w))} {g : GLa L m} : g ∈ prodGL J ↔ ∀ w, localComponentGL w g ∈ J w := by
  simp only [prodGL, Subgroup.mem_iInf, Subgroup.mem_comap]

theorem ex_off (Sn : Finset (Pl L)) : ∃ (e : GLa L m →* GLa L m) (he : Idem e),
    (∀ g w, w ∈ Sn → localComponentGL w (e g) = 1) ∧ (∀ g w, w ∉ Sn → localComponentGL w (e g) = localComponentGL w g) := by
  obtain ⟨e, h0, h1, h2, -⟩ := UnitaryCusps.UnitarySymmetricSpace₂.partGL L m Sn
  have he : Idem e := ⟨h1, h2⟩
  have a1 : ∀ g w, w ∈ Sn → localComponentGL w (proj he g) = 1 := fun g w hw => by
    rw [proj_ap, map_mul, map_inv, h0, if_pos hw, inv_mul_cancel]
  have a2 : ∀ g w, w ∉ Sn → localComponentGL w (proj he g) = localComponentGL w g := fun g w hw => by
    rw [proj_ap, map_mul, map_inv, h0, if_neg hw, inv_one, one_mul]
  refine ⟨proj he, ⟨fun g => proj_fix he (e_proj he g), fun g h hh => ?_⟩, a1, a2⟩
  have : e h = h := by have := e_mul he h; rwa [hh, mul_one] at this
  rw [← this]; exact (he.comm h _ (e_proj he g)).symm

section
variable {Sn : Finset (Pl L)} {e : GLa L m →* GLa L m} (he : Idem e)
  (a1 : ∀ g w, w ∈ Sn → localComponentGL w (e g) = 1) (a2 : ∀ g w, w ∉ Sn → localComponentGL w (e g) = localComponentGL w g)
include he a1 a2
theorem localComponentGL_proj_of_mem (g) (w) (hw : w ∈ Sn) : localComponentGL w (proj he g) = localComponentGL w g := by
  rw [proj_ap, map_mul, map_inv, a1 _ _ hw, inv_one, one_mul]
theorem cmpGL_proj_of_notMem (g) (w) (hw : w ∉ Sn) : localComponentGL w (proj he g) = 1 := by
  rw [proj_ap, map_mul, map_inv, a2 _ _ hw, inv_mul_cancel]
theorem proj_mem₂ {J : ∀ w : Pl L, Subgroup (GL (Fin m) (Fv L w))} (g) :
    proj he g ∈ prodGL J ↔ ∀ w ∈ Sn, localComponentGL w g ∈ J w := by
  rw [mem_prodGL_iff]
  refine ⟨fun h w hw => by rw [← localComponentGL_proj_of_mem he a1 a2 g w hw]; exact h w, fun h w => ?_⟩
  by_cases hw : w ∈ Sn
  · rw [localComponentGL_proj_of_mem he a1 a2 g w hw]; exact h w hw
  · rw [cmpGL_proj_of_notMem he a1 a2 g w hw]; exact one_mem _
theorem e_loc {w : Pl L} (hw : w ∉ Sn) (x) : e (localToAdelicGL w x) = localToAdelicGL w x :=
  WeightedShifting.LocalHeckeOperators.gl_ext fun u => by
    by_cases hu : u ∈ Sn
    · rw [a1 _ _ hu, WeightedShifting.LocalHeckeOperators.cmp_loc_ne (fun h : u = w => hw (h ▸ hu))]
    · exact a2 _ _ hu
theorem map_mem_kmm_of_mem_kS (mm : Pl L → ℕ) : ∀ k ∈ kS m Sn, e k ∈ kmm m Sn mm := fun k hk => mem_prodGL_iff.2 fun w => by
  by_cases hw : w ∈ Sn
  · rw [a1 _ _ hw]; exact one_mem _
  · have := mem_prodGL_iff.1 hk w
    simp only [if_neg hw] at this ⊢
    rwa [a2 _ _ hw]
theorem proj_mem_kS (g) : proj he g ∈ kS m Sn := (proj_mem₂ he a1 a2 g).2 fun w hw => by simp only [if_pos hw, Subgroup.mem_top]
theorem reps_GL (mm : Pl L → ℕ) (s : Finset ℕ) (hm : 0 < m) (hI : AdelicIwasawaApproximation) :
    ∃ (I : Type) (κ : I → GLa L m), (∀ i, e (κ i) = 1) ∧
      (∀ i (γ : ↥(WeightedShifting.cong m Sn mm ⊓ AutomorphicCohomology.standardParabolic L m s)), (κ i)⁻¹ * proj he (((rationalToAdelicGL₅ L m).comp (AutomorphicCohomology.standardParabolic L m s).subtype)
        (Subgroup.inclusion inf_le_right γ)) * κ i ∈ kmm m Sn mm) ∧
      (∀ g, ∃ z : I × AutomorphicCohomology.standardParabolic L m s × GLa L m, ∃ k ∈ kmm m Sn mm,
        g = (((rationalToAdelicGL₅ L m).comp (AutomorphicCohomology.standardParabolic L m s).subtype) z.2.1)⁻¹ * e z.2.2 * κ z.1 * k) ∧
      ∀ i i' q q' h h', ∀ k ∈ kmm m Sn mm, ∀ k' ∈ kmm m Sn mm,
        (((rationalToAdelicGL₅ L m).comp (AutomorphicCohomology.standardParabolic L m s).subtype) q)⁻¹ * e h * κ i * k =
          (((rationalToAdelicGL₅ L m).comp (AutomorphicCohomology.standardParabolic L m s).subtype) q')⁻¹ * e h' * κ i' * k' →
        i = i' ∧ ∃ γ : ↥(WeightedShifting.cong m Sn mm ⊓ AutomorphicCohomology.standardParabolic L m s), Subgroup.inclusion inf_le_right γ = q' * q⁻¹ := by
  refine OrbitRepresentatives.reps he _ _ (kmm m Sn mm) (prodGL fun w => if w ∈ Sn then SymplecticTransfer.IntegralGLSubgroup w (Fin m) else ⊥) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    refine WeightedShifting.LocalHeckeOperators.gl_ext fun u => ?_
    rw [map_one]
    by_cases hu : u ∈ Sn
    · exact a1 _ _ hu
    · have := mem_prodGL_iff.1 hc u
      simp only [if_neg hu, Subgroup.mem_bot] at this
      rw [a2 _ _ hu, this]
  · exact fun k hk => (proj_mem₂ he a1 a2 k).2 fun w _ => mem_prodGL_iff.1 hk w
  · intro c hc k hk _
    refine mem_prodGL_iff.2 fun w => ?_
    have h1 := mem_prodGL_iff.1 hc w
    have h2 := mem_prodGL_iff.1 hk w
    rw [map_mul, map_mul, map_inv]
    by_cases hw : w ∈ Sn
    · simp only [if_pos hw] at h1 h2 ⊢
      have := ((UnitaryTraceFormula.os0 L w m).2.2.2.2.2.1 (mm w)).2.2.2 _ (inv_mem h1) _ h2
      rwa [inv_inv] at this
    · simp only [if_neg hw, Subgroup.mem_bot] at h1 h2 ⊢
      rw [h1, inv_one, one_mul, mul_one]; exact h2
  · intro p
    have key : proj he (((rationalToAdelicGL₅ L m).comp (AutomorphicCohomology.standardParabolic L m s).subtype) p) ∈ kmm m Sn mm ↔ p.1 ∈ WeightedShifting.cong m Sn mm := by
      refine (proj_mem₂ he a1 a2 _).trans ?_
      simp only [WeightedShifting.cong, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.comp_apply, Subgroup.coe_subtype]
      exact forall_congr' fun w => forall_congr' fun hw => by rw [if_pos hw]
    rw [key]
    exact ⟨fun h => ⟨⟨p.1, h, p.2⟩, rfl⟩, by rintro ⟨γ, rfl⟩; exact γ.2.1⟩
  · intro g
    obtain ⟨γ, hγ, h⟩ := hI L m s Sn g hm
    refine ⟨⟨γ, hγ⟩⁻¹, (proj_mem₂ he a1 a2 _).2 fun w hw => ?_⟩
    rw [if_pos hw, map_inv]
    exact h w hw
end

theorem kmm_le_kS (Sn : Finset (Pl L)) (mm : Pl L → ℕ) : kmm m Sn mm ≤ kS m Sn := fun k hk => mem_prodGL_iff.2 fun w => by
  have := mem_prodGL_iff.1 hk w
  by_cases hw : w ∈ Sn
  · simp only [if_pos hw, Subgroup.mem_top]
  · simp only [if_neg hw] at this ⊢
    exact this

end OrbitRepresentativesGL
open LevelAnnihilationClasses IwasawaOrbitShapiro OrbitRepresentativesGL

theorem orbCon_holds : OrbCon := by
  intro L _ _ m l _ E Sn mm s hm hI a' ha' a ha N _ _
  obtain ⟨e, he, a1, a2⟩ := ex_off (m := m) Sn
  obtain ⟨I, κ, h1, h2, h3, h4⟩ := reps_GL he a1 a2 mm s hm hI
  have hX : FixedVectorRestriction.HeckeGeneratorCompatibility (N := N) (e := e) a' a := fun x =>
    ⟨_, FixedVectorRestriction.commutesWithTwistedRestriction_finsum _ _ fun h _ => FixedVectorRestriction.commutesWithTwistedRestriction_single he _ (e_loc he a1 a2 x.1.2.1 _) _, ha' x, ha x⟩
  exact ⟨I, AbstractOrbitDecomposition.orb_abs he ((rationalToAdelicGL₅ L m).comp (AutomorphicCohomology.standardParabolic L m s).subtype)
    ((rationalToAdelicGL₅ L m).comp (WeightedShifting.cong m Sn mm ⊓ AutomorphicCohomology.standardParabolic L m s).subtype) (Subgroup.inclusion inf_le_right) (fun _ => rfl) a' a
    (map_mem_kmm_of_mem_kS he a1 a2 mm) (kmm_le_kS Sn mm) (proj_mem_kS he a1 a2) hX κ h1 h2 h3 h4⟩

end OrbitDecomposition
end AutomorphicCohomology
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅)
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
theorem neatLevelCohomologicalDimension_holds : CohomologicalDimensionGL.NeatLevelCohomologicalDimension := by
  intro E _ _ _ N K hN hLev hyp226 g Γ₀ hΓ T _ M j hj x
  have hg : ∀ γ : Γ₀, g⁻¹ * rationalToAdelicGL₅ E N γ.1 * g ∈ K := fun γ => hΓ γ.1 γ.2
  obtain ⟨h1, h2, -⟩ := cohIso_holds
  have hgeo := IntegralDuality.generalLinear_geometricData E N K hN hLev hyp226
  have hW : Subsingleton (coefficientCohomology (InvariantQuotientAction.trivialLevelAction K (T := T)) (Representation.coind Γ₀.subtype M.ρ) (rationalToAdelicGL₅ E N) j) :=
    ((IntegralDuality.finTop_holds T T (GLq E N) (GLa E N) _ _ (ArithmeticGroupCohomology.Level.triv T K) (InvariantQuotientAction.trivialLevelAction K (T := T))
      (Representation.coind Γ₀.subtype M.ρ) (rationalToAdelicGL₅ E N) _ _ hgeo rfl j).1 hj).1
  obtain ⟨e2⟩ := h1 T (GLq E N) (GLq E N) (MulEquiv.refl _)
    (coefficientModule (InvariantQuotientAction.trivialLevelAction K (T := T)) (Representation.coind Γ₀.subtype M.ρ) (rationalToAdelicGL₅ E N))
    (Rep.coind Γ₀.subtype (InvariantQuotientAction.rightInvariantFunctionsRep (rationalToAdelicGL₅ E N) K M)) (InvariantQuotientAction.equ (rationalToAdelicGL₅ E N) K M)
    (fun γ f => InvariantQuotientAction.levelDescent_equiv_comm_action (rationalToAdelicGL₅ E N) K M γ f) j
  have hC : Subsingleton (groupCohomology (Rep.coind Γ₀.subtype (InvariantQuotientAction.rightInvariantFunctionsRep (rationalToAdelicGL₅ E N) K M)) j) :=
    e2.symm.toEquiv.subsingleton
  have hP : Subsingleton (groupCohomology (InvariantQuotientAction.rightInvariantFunctionsRep (rationalToAdelicGL₅ E N) K M) j) :=
    (groupCohomology.coindIso (InvariantQuotientAction.rightInvariantFunctionsRep (rationalToAdelicGL₅ E N) K M) j).toLinearEquiv.symm.toEquiv.subsingleton
  obtain ⟨f, hf⟩ := h2 T Γ₀ Unit M (fun _ => InvariantQuotientAction.rightInvariantFunctionsRep (rationalToAdelicGL₅ E N) K M)
    (fun _ => (Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap M.ρ (InvariantQuotientAction.rhoP (rationalToAdelicGL₅ E N) K M)
      (InvariantQuotientAction.pL M g) (InvariantQuotientAction.pL_equivariant (rationalToAdelicGL₅ E N) M g hg)) : M ⟶ InvariantQuotientAction.rightInvariantFunctionsRep (rationalToAdelicGL₅ E N) K M))
    (fun _ => (Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap (InvariantQuotientAction.rhoP (rationalToAdelicGL₅ E N) K M) M.ρ
      (InvariantQuotientAction.sL M g) (InvariantQuotientAction.sL_comm (rationalToAdelicGL₅ E N) M g hg)) : InvariantQuotientAction.rightInvariantFunctionsRep (rationalToAdelicGL₅ E N) K M ⟶ M))
    (fun m => by rw [Fintype.sum_unique]; exact InvariantQuotientAction.levelMap_comp_apply M g m) j
  exact hf (by rw [map_zero]; funext u; exact Subsingleton.elim _ _)
end AutomorphicCohomology
end
end
section
noncomputable section
namespace IntegralDuality
namespace CohomologyClassBasics
variable {Γ Y' Λ : Type} [Group Γ] [CommRing Λ] [MulAction Γ Y'] {𝒜 ℬ : InvariantDownwardFamily Γ Y'} {M : Rep.{0} Λ Γ} {q : ℕ}
theorem cls_ex (f : coch 𝒜 ℬ M q) (h : dCo 𝒜 ℬ M q f = 0) : ∃ x, IsCls f x := ProductRepNaturality.cls_ex f h
theorem cls_eq_iff {f f' : coch 𝒜 ℬ M q} {x x'} (h : IsCls f x) (h' : IsCls f' x') : x = x' ↔ f - f' ∈ boundary₂ 𝒜 ℬ M q :=
  ProductRepNaturality.cls_eq_iff h h'
theorem cls_zero : IsCls (0 : coch 𝒜 ℬ M q) 0 := ProductRepNaturality.cls_zero
end CohomologyClassBasics
end IntegralDuality
end
end
section

open CategoryTheory
noncomputable section
namespace AutomorphicCohomology
namespace CohomologyClassScalars
open IntegralDuality Classicality ChangeOfWeight
theorem isCls_smul {Γ Y T : Type} [Group Γ] [MulAction Γ Y] [CommRing T] {𝒜 ℬ : InvariantDownwardFamily Γ Y} {M : Rep.{0} T Γ} {n : ℕ}
    {f : coch 𝒜 ℬ M n} {x : Hy 𝒜 ℬ M n} (t : T) (h : IsCls f x) : IsCls (t • f) (t • x) := by
  obtain ⟨z, h1, h2⟩ := h
  exact ⟨t • z, by rw [map_smul, h1]; try rfl, by rw [map_smul, h2]; try rfl⟩
theorem relativeAnnihilatorKillsComplex_holds : HypercohomologyNormStatements.RelativeAnnihilatorKillsComplex := by
  intro T Γ Y _ _ _ 𝒜 ℬ N I j hK t ht x
  change (cyC 𝒜 ℬ N).H j at x
  obtain ⟨⟨f, hf⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨c, hc⟩ := CohomologyClassBasics.cls_ex (𝒜 := 𝒜.fr) (ℬ := ℬ.fr) (M := N) f hf
  have h0 : t • c = 0 := hK t ht c
  have hb := (CohomologyClassBasics.cls_eq_iff (isCls_smul t hc) CohomologyClassBasics.cls_zero).1 h0
  rw [sub_zero] at hb
  change Submodule.Quotient.mk (t • (⟨f, hf⟩ : LinearMap.ker ((cyC 𝒜 ℬ N).d j))) = 0
  rw [Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf, Submodule.mem_comap]
  cases j with
  | zero => exact hb
  | succ j => exact hb
end CohomologyClassScalars
end AutomorphicCohomology
end
end
section

noncomputable section
namespace AutomorphicCohomology
namespace BoundaryAnnihilator
theorem bdAnn_of_flagK (h : HypercohomologyNormStatements.FlagStabiliserAnnihilation) : Classicality.T.BdAnn :=
  BoundaryAnnihilatorAssembly.asm CohomologyClassScalars.relativeAnnihilatorKillsComplex_holds EigenvalueNormBound₂.normBd_holds h
end BoundaryAnnihilator
end AutomorphicCohomology
end
end
section

namespace AutomorphicCohomology
namespace InducedModuleCommutation
theorem indM_holds : IndM := AutomorphicCohomology.ModuleCommutationModuloLevel.inducedCommutation_of_indG IntegralDuality.generalLinearInducedModule_holds
end InducedModuleCommutation
end AutomorphicCohomology
end
section
namespace AutomorphicCohomology
theorem bdAnn_of_indM (h : InducedModuleCommutation.IndM) : Classicality.T.BdAnn :=
  BoundaryAnnihilator.bdAnn_of_flagK (FlagKillingConjugation.flagK_of_standardParabolicAnnihilation (ParabolicKillingOfEmbedding.standardParabolicAnnihilation_of_embedding (EmbeddingExistence.parabolicInducedEmbedding_of_annihilation_of_vanishing
    (CohomologyAnnihilation.killC_of_iwasawa_of_shapiro adelicIwasawaApproximation_holds (orbSh_of_con OrbitDecomposition.orbCon_holds) (InducedClassVanishing.clsV_of_indM h))
    (CohomologicalDimensionGL.topC_of_cohomologicalDimension_of_inducedVanishing neatLevelCohomologicalDimension_holds inducedCohomologyVanishing_holds))))
theorem bdAnn_holds : Classicality.T.BdAnn := bdAnn_of_indM InducedModuleCommutation.indM_holds
end AutomorphicCohomology
end
