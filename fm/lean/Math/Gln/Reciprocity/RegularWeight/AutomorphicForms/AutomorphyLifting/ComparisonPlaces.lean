import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.EigensystemFrobeniusTraces
import Gln.Reciprocity.RegularWeight.Algebra.Patching.LimitOfModels
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.ProductGroup
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.InvariantsModuloIdeals
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.ChangeOfRing
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.PointIdeals
import Gln.Reciprocity.RegularWeight.Algebra.Patching.Ultrapatching
import Gln.Reciprocity.RegularWeight.Algebra.Patching.UltrafilterPoints
import Gln.Reciprocity.RegularWeight.Algebra.Patching.FirstOrderDeterminant
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.TorsionToGalois
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.CMFieldStatements
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.ProductLevels
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.TorsionPointLimits
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.HodgeTateWeightComparison
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.FirstLifting
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PreliminaryField.QuadraticStep
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.GaloisSide
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.CrystallineLocalFamily
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.SemisimpleLimit
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Main
import Gln.Reciprocity.RegularWeight.GroupTheory.Characters.Division
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.BoundedMatrixGroups
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.ChainComplexComparison
section

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
open DerivedPatching (cc)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup BlockMatrix₃ GlobalLiftingData BlockLocalCondition OPt)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.CoE
variable {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] {J : LvJ L m} {S : Finset (Pl L)}
  {E : Cf l} {q : ℕ} (Y : ∀ n, TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J) (sphericalHeckeMultiset m S))

def frobeniusPlaceIndex (hm : 0 < m) (c : ℕ) (E₀ : Fld) (γ : G) (h : γ ∈ frobS L (heckeComparisonPlaces₂ l c E₀ L \ ↑S)) : IxS m S :=
  (⟨h.choose, h.choose_spec.1.2⟩, ⟨0, hm⟩)

def DnSet (hm : 0 < m) (c : ℕ) (E₀ : Fld) (n : ℕ) : Set G :=
  {γ | ∃ h : γ ∈ frobS L (heckeComparisonPlaces₂ l c E₀ L \ ↑S), frobeniusPlaceIndex hm c E₀ γ h ∈ Set.range (Y n).inj}

def frobeniusPlaceOperator (hm : 0 < m) (c : ℕ) (E₀ : Fld) (n : ℕ) (γ : G) : (Y n).PP :=
  if h : γ ∈ frobS L (heckeComparisonPlaces₂ l c E₀ L \ ↑S) then CoD.eventualVariableSeq Y (frobeniusPlaceIndex hm c E₀ γ h) n else 0

theorem frobeniusPlaceOperator_spec (hm : 0 < m) (c : ℕ) (E₀ : Fld) (n : ℕ) (γ : G) (hγ : γ ∈ DnSet Y hm c E₀ n) :
    ∃ a P, frobeniusPlaceOperator Y hm c E₀ n γ = X (Sum.inl a) ∧ ((Y n).inj a).1.1 ∈ heckeComparisonPlaces₂ l c E₀ L ∧ ((Y n).inj a).2.val = 0 ∧ TameTaylorWilesSystems.Ov ((Y n).inj a).1.1 P ∧
      IsFrob L P γ⁻¹ := by
  obtain ⟨h, hr⟩ := hγ
  obtain ⟨P, hP, hφ⟩ := h.choose_spec.2
  refine ⟨hr.choose, P, ?_, ?_, ?_, ?_, hφ⟩
  · rw [frobeniusPlaceOperator, dif_pos h, CoD.eventualVariableSeq, dif_pos hr]
  · rw [hr.choose_spec]; exact h.choose_spec.1.1
  · rw [hr.choose_spec]; rfl
  · rw [hr.choose_spec]; exact hP

theorem beta_frobeniusPlaceOperator (hm : 0 < m) (c : ℕ) (E₀ : Fld) (n : ℕ) (γ : G) (hγ : γ ∈ DnSet Y hm c E₀ n) :
    (Y n).β (frobeniusPlaceOperator Y hm c E₀ n γ) = X (frobeniusPlaceIndex hm c E₀ γ hγ.1) := by
  rw [frobeniusPlaceOperator, dif_pos hγ.1]; exact CoD.beta_eventualVariableSeq Y _ n hγ.2

theorem frobeniusPlaceIndex_frob (hm : 0 < m) (c : ℕ) (E₀ : Fld) (γ : G) (h : γ ∈ frobS L (heckeComparisonPlaces₂ l c E₀ L \ ↑S)) :
    (frobeniusPlaceIndex hm c E₀ γ h).1.1 ∈ heckeComparisonPlaces₂ l c E₀ L \ ↑S ∧ ∃ P, TameTaylorWilesSystems.Ov (frobeniusPlaceIndex hm c E₀ γ h).1.1 P ∧ IsFrob L P γ⁻¹ :=
  h.choose_spec

theorem frob_gal {γ : G} {A : Set (Pl L)} (h : γ ∈ frobS L A) : γ ∈ Gal L := by
  obtain ⟨w, -, P, -, hφ⟩ := h
  simpa using (Gal L).inv_mem hφ.1

theorem dn_gal (hm : 0 < m) (c : ℕ) (E₀ : Fld) (n : ℕ) : DnSet Y hm c E₀ n ⊆ Gal L := fun γ hγ => frob_gal hγ.1

theorem dn_den (hm : 0 < m) (c : ℕ) (E₀ L₁ : Fld) (hPsi : IsCyclotomicCongruenceField l m c L E₀ L₁) (hell : ∀ w ∈ UnitaryTraceFormula.ovP L l, w ∈ S)
    (hrng : ∀ n x, x ∈ Set.range (Y n).inj ↔ x.1.1 ∈ placesOverSplitPrimes E₀ L ∧ ∀ i, x.1.1 ≠ (Y n).w i)
    (hnm : ∀ n i, Ideal.absNorm (UnitaryLift.cP ((Y n).w i)).asIdeal = Ideal.absNorm ((Y n).w i).asIdeal) (n : ℕ) :
    (Gal L : Set G) \ Gal L₁ ⊆ closure (DnSet Y hm c E₀ n) := by
  let Z : Set (Pl L) := ↑S ∪ ⋃ i, {v | Ideal.absNorm v.asIdeal = Ideal.absNorm ((Y n).w i).asIdeal}
  have hZ : Z.Finite := S.finite_toSet.union (Set.finite_iUnion fun i => IrreducibleSpanTraces.fin_norm L _)
  refine (hPsi.den Z hZ).trans (closure_mono ?_)
  rintro γ ⟨w, ⟨hw, hwZ⟩, P, hP, hφ⟩
  have hwS : w ∉ S := fun h => hwZ (Or.inl h)
  have h : γ ∈ frobS L (heckeComparisonPlaces₂ l c E₀ L \ ↑S) := ⟨w, ⟨hw, hwS⟩, P, hP, hφ⟩
  refine ⟨h, (hrng n _).2 ⟨(frobeniusPlaceIndex_frob hm c E₀ γ h).1.1.1, fun i => ?_⟩⟩
  obtain ⟨⟨-, hw'S⟩, P', hP', hφ'⟩ := frobeniusPlaceIndex_frob hm c E₀ γ h
  have e := IrreducibleSpanTraces.absNorm_eq_of_common_frobenius hP hP' (fun h' => hwS (hell w h')) (fun h' => hw'S (hell _ h')) hφ hφ'
  intro e'
  exact hwZ (Or.inr (Set.mem_iUnion.2 ⟨i, by rw [Set.mem_ofPred_eq, e, e']⟩))

theorem ne_I (hm : 0 < m) (c : ℕ) (E₀ L₁ : Fld) (hPsi : IsCyclotomicCongruenceField l m c L E₀ L₁)
    (hden : ∀ n, (Gal L : Set G) \ Gal L₁ ⊆ closure (DnSet Y hm c E₀ n)) (n : ℕ) : Nonempty (Y n).I := by
  obtain ⟨σ, hσ, hσ1, -⟩ := hPsi.three 1 (Gal L).one_mem
  have hne : (DnSet Y hm c E₀ n).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have := hden n ⟨hσ, hσ1⟩
    rw [h, closure_empty] at this
    exact this
  obtain ⟨γ, hγ⟩ := hne
  exact ⟨hγ.2.choose⟩

end NormFunctor.CoE

namespace NormFunctor.CoF
variable {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] {J : LvJ L m} {S : Finset (Pl L)}
  {E : Cf l} {q : ℕ} (Y : ∀ n, TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J) (sphericalHeckeMultiset m S))

theorem tr_coe {n : Type} [Fintype n] (M : Matrix n n (OE E)) :
    ((M.trace : OE E) : Ql l) = (M.map ((↑) : OE E → Ql l)).trace := by
  rw [Matrix.trace, Matrix.trace]; exact map_sum (OE E).subtype _ _

theorem X_mem_of_forall_etaV_mem (P : Ideal (PS E (q * 1))) (h : ∀ i, etaVariable E i ∈ P) (k : Fin (q * 1)) :
    (MvPowerSeries.X k : PS E (q * 1)) ∈ P := by
  obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective k
  rw [Subsingleton.elim b 0]; exact h i

theorem autInW (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ) (Q : ℕ → TaylorWilesPrimes q) (L₁ : Fld) (hm : 0 < m) (c : ℕ) (E₀ : Fld)
    (R' : Rep m (Ol l)) (θ' : IxS m S → OE E) (y' : (∀ n, (Y n).PP) →+* OE E) (B₀ : CompleteNoetherianLocalAlgebra E)
    (π : (∀ n, (Y n).PP) →+* B₀.R) (z₀ : OPt B₀) (x 𝔓 : Ideal (∀ n, (Y n).PP)) {s : ℕ}
    (g : ∀ n, MvPolynomial (Y n).I (OE E)) (𝔍 : ∀ n, Fin (s + 1) → Ideal (Y n).T₁)
    (hU : (U : Filter ℕ) ≤ atTop) (hDL : D.L = L) (hPsi : IsCyclotomicCongruenceField l m c L E₀ L₁)
    (hblk : ∀ g ∈ Gal L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val)
    (hspR' : Submodule.span (Ql l) ((fun g => (gen R' g).val) '' CyclotomicTowerGroup l L) = ⊤)
    (hden : ∀ n, (Gal L : Set G) \ Gal L₁ ⊆ closure (CoE.DnSet Y hm c E₀ n))
    (hθ' : ∀ x, IsHeckeEigenvalueOfRep R' x.1.1 (x.2.val + 1) (θ' x : Ql l))
    (ht : ∀ f, Tendsto (fun n => ((aeval θ' ((Y n).β (f n)) : OE E) : Ql l)) (U : Filter ℕ) (nhds (y' f : Ql l)))
    (hx : x.IsPrime) (hdim : ((q * 1 - AutomorphicCohomology.lz L m + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim ((∀ n, (Y n).PP) ⧸ x))
    (hπs : Function.Surjective π) (hπk : RingHom.ker π = x)
    (hπC : ∀ o : OE E, π (constantLevelPolyPiHom Y (MvPowerSeries.C o)) = algebraMap _ _ o) (hz₀ : ∀ f, z₀ (π f) = y' f)
    (hfin : Module.Finite (OE E) (B₀.R ⧸ Ideal.span (Set.range fun i => π (constantLevelPolyPiHom Y (MvPowerSeries.X i)))))
    (haug : AugPt (constantLevelPolyPiHom Y) ((OE E).subtype.comp y')) (h𝔓 : 𝔓 ≤ x)
    (hTor : ∀ z : (∀ n, (Y n).PP) →+* Ql l, (∀ o : OE E, z (constantLevelPolyPiHom Y (MvPowerSeries.C o)) = o) → 𝔓 ≤ RingHom.ker z →
      z (fun n => (Y n).up (g n)) ≠ 0 → ∃ i, TorPt Y U (fun n => 𝔍 n i) z)
    (hgal : ∀ ε > (0 : ℝ), ∃ ε₁ > (0 : ℝ), ∀ z : (∀ n, (Y n).PP) →+* Ql l,
      (∀ o : OE E, z (constantLevelPolyPiHom Y (MvPowerSeries.C o)) = o) → (∀ f, y' f = 0 → ‖z f‖ ≤ ε₁) →
        z (fun n => (Y n).up (g n)) ≠ 0 ∧ ∀ i, TorPt Y U (fun n => 𝔍 n i) z →
          FramedDeformation.GalPt D U (fun _ : Fin 1 => 1) Q (CoE.DnSet Y hm c E₀) ε (fun i _ => z (constantLevelPolyPiHom Y (etaVariable E i)))
            fun γ => z fun n => CoE.frobeniusPlaceOperator Y hm c E₀ n (γ n)) :
    AutInW D U (fun _ : Fin 1 => 1) Q L₁ (CoE.DnSet Y hm c E₀) B₀ (fun i _ => π (constantLevelPolyPiHom Y (etaVariable E i)))
      (fun γ => π fun n => CoE.frobeniusPlaceOperator Y hm c E₀ n (γ n)) z₀ (q * 1 - AutomorphicCohomology.lz L m) where
  free := hU
  fin := hPsi.fin
  norm := by rw [hDL]; exact hPsi.norm
  three := by rw [hDL]; exact hPsi.three
  irr := by
    rw [eq_top_iff, ← hspR']
    refine Submodule.span_mono ?_
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨g, hPsi.inf hg, (hblk g (Subgroup.mem_inf.1 hg).1).symm⟩
  den n := by
    rw [hDL]; exact ⟨CoE.dn_gal Y hm c E₀ n, hden n⟩
  dom := CoB.dom_of π hπs x hx hπk
  dim := by
    unfold quotientKrullDim; rw [CoB.dim_of π hπs x hπk]; exact hdim
  eta i b := by
    rw [hz₀]
    apply Subtype.ext
    have := haug (etaVariable E i)
    simp only [RingHom.comp_apply, Subring.coe_subtype] at this
    rw [this]; simp [DerivedPatching.cc]
  seed γ hγ := by
    have e : (fun n => ((aeval θ' ((Y n).β (CoE.frobeniusPlaceOperator Y hm c E₀ n (γ n))) : OE E) : Ql l)) =
        fun n => (((D.R' (γ n)).toBlocks₁₁.trace : OE E) : Ql l) := by
      funext n
      rw [CoE.beta_frobeniusPlaceOperator Y hm c E₀ n (γ n) (hγ n), aeval_X, tr_coe, hblk _ (CoE.dn_gal Y hm c E₀ n (hγ n))]
      obtain ⟨-, P, hP, hφ⟩ := CoE.frobeniusPlaceIndex_frob hm c E₀ (γ n) (hγ n).1
      have h1 : IsHeckeEigenvalueOfRep R' (CoE.frobeniusPlaceIndex hm c E₀ (γ n) (hγ n).1).1.1 1 (θ' (CoE.frobeniusPlaceIndex hm c E₀ (γ n) (hγ n).1) : Ql l) :=
        hθ' (CoE.frobeniusPlaceIndex hm c E₀ (γ n) (hγ n).1)
      rw [IrreducibleSpanTraces.eq_trace_frobenius_inv_of_tVal hm h1 hP hφ, inv_inv]
    have := ht fun n => CoE.frobeniusPlaceOperator Y hm c E₀ n (γ n)
    rw [e] at this
    show Tendsto _ _ (nhds ((z₀ (π _) : OE E) : Ql l))
    rwa [hz₀]
  iso P hP hPz hη := by
    refine CoB.iso_of (O := OE E) _ P _ hfin ?_ hPz ?_
    · rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      exact X_mem_of_forall_etaV_mem (P.comap (π.comp (constantLevelPolyPiHom Y))) (fun i => hη i 0) k
    · rw [eq_bot_iff]; intro o ho
      rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.commutes] at ho
      exact ho
  gal ε hε := by
    obtain ⟨ε₁, hε₁, h⟩ := hgal ε hε
    refine ⟨ε₁, hε₁, fun z hz => ?_⟩
    let zz : (∀ n, (Y n).PP) →+* Ql l := (z : B₀.R →+* Ql l).comp π
    have hC : ∀ o : OE E, zz (constantLevelPolyPiHom Y (MvPowerSeries.C o)) = o := fun o => by
      simp only [zz, RingHom.comp_apply, hπC]; exact z.commutes o
    have hn : ∀ f, y' f = 0 → ‖zz f‖ ≤ ε₁ := fun f hf => hz (π f) (by rw [hz₀]; exact hf)
    obtain ⟨hg, hT⟩ := h zz hC hn
    obtain ⟨i, hi⟩ := hTor zz hC (fun f hf => by
      show z (π f) = 0
      rw [(RingHom.mem_ker).1 (hπk ▸ h𝔓 hf : f ∈ RingHom.ker π), map_zero]) hg
    exact hT i hi

end NormFunctor.CoF

end
end
section

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
open DerivedPatching (cc)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup BlockMatrix₃ GlobalLiftingData BlockLocalCondition OPt)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.ComparisonPlaceLimit
variable {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] {J : LvJ L m} {S : Finset (Pl L)}
  {E : Cf l} {q : ℕ} (Y : ∀ n, TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J) (sphericalHeckeMultiset m S))

def powerSeriesAlgHomOfProjection (B₀ : CompleteNoetherianLocalAlgebra E) (π : (∀ n, (Y n).PP) →+* B₀.R)
    (hπC : ∀ o : OE E, π (constantLevelPolyPiHom Y (MvPowerSeries.C o)) = algebraMap _ _ o) : PS E (q * 1) →ₐ[OE E] B₀.R :=
  { π.comp (constantLevelPolyPiHom Y) with commutes' := hπC }

def xLim (fd : FiniteDimensional ℚ_[l] E) (U : Ultrafilter ℕ) (r : G → BlockMatrix₃ m (OE E)) (γ : ℕ → G) : OE E :=
  (IrreducibleSpanTraces.ex_lim fd U fun n => (r (γ n)).toBlocks₁₁.trace).choose

theorem xLim_spec (fd : FiniteDimensional ℚ_[l] E) (U : Ultrafilter ℕ) (r : G → BlockMatrix₃ m (OE E)) (γ : ℕ → G) :
    Tendsto (fun n => (((r (γ n)).toBlocks₁₁.trace : OE E) : Ql l)) (U : Filter ℕ) (nhds (xLim fd U r γ : Ql l)) :=
  (IrreducibleSpanTraces.ex_lim fd U fun n => (r (γ n)).toBlocks₁₁.trace).choose_spec

theorem finalY (h6 : NormFunctor.C.TracesExistOnDilation) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ) (Q : ℕ → TaylorWilesPrimes q) (L₁ : Fld) (DnSet : ℕ → Set G)
    (B₀ : CompleteNoetherianLocalAlgebra E) (π : (∀ n, (Y n).PP) →+* B₀.R) (z₀ : OPt B₀) (Xf : (ℕ → G) → B₀.R) (r : G → BlockMatrix₃ m (OE E))
    (fd : FiniteDimensional ℚ_[l] E) (hok : D.Ok) (hmax : ∀ n i, ((Q n).P i).IsMaximal)
    (hRel : RelAll D Q r (AutomorphicCohomology.lz L m)) (hπC : ∀ o : OE E, π (constantLevelPolyPiHom Y (MvPowerSeries.C o)) = algebraMap _ _ o)
    (hfin : (π.comp (constantLevelPolyPiHom Y)).Finite) (hDn : ∀ n, DnSet n ⊆ Gal D.L)
    (hW : AutInW D U (fun _ : Fin 1 => 1) Q L₁ DnSet B₀ (fun i _ => π (constantLevelPolyPiHom Y (etaVariable E i))) Xf z₀ (q * 1 - AutomorphicCohomology.lz L m)) :
    ∃ y : B₀.R →+* Ql l, (∀ a, y (π (constantLevelPolyPiHom Y a)) = (cc E (q * 1) a : OE E)) ∧
      ∀ γ : ℕ → G, (∀ n, γ n ∈ DnSet n) →
        Tendsto (fun n => (((r (γ n)).toBlocks₁₁.trace : OE E) : Ql l)) (U : Filter ℕ) (nhds (y (Xf γ))) := by
  obtain ⟨B, ι, X', z', hAut, hX'⟩ := h6 l E m q 1 D U (fun _ => 1) Q L₁ DnSet B₀ _ Xf z₀ _ hok hmax hW
  let σ : PS E (q * 1) →ₐ[OE E] B.R := ι.comp (powerSeriesAlgHomOfProjection Y B₀ π hπC)
  have hσ : ∀ i b, σ (MvPowerSeries.X (finProdFinEquiv (i, b))) = ι (π (constantLevelPolyPiHom Y (etaVariable E i))) := by
    intro i b; rw [Subsingleton.elim b 0]; rfl
  have hx : FramedDeformation.TrLim U (fun _ => Gal D.L) r (xLim fd U r) := fun γ _ => xLim_spec fd U r γ
  have hrel := hRel U (fun _ => Gal D.L) B (fun i b => ι (π (constantLevelPolyPiHom Y (etaVariable E i)))) X' z' hAut σ (xLim fd U r) hσ hx
  let f : {γ : ℕ → G // ∀ n, γ n ∈ DnSet n} → {γ : ℕ → G // ∀ n, γ n ∈ Gal D.L} := fun γ =>
    ⟨γ.1, fun n => hDn n (γ.2 n)⟩
  let ψ : MvPolynomial {γ : ℕ → G // ∀ n, γ n ∈ DnSet n} (PS E (q * 1)) →+* B₀.R :=
    eval₂Hom (π.comp (constantLevelPolyPiHom Y)) fun γ => Xf γ.1
  let y₀ : MvPolynomial {γ : ℕ → G // ∀ n, γ n ∈ DnSet n} (PS E (q * 1)) →+* Ql l :=
    eval₂Hom ((OE E).subtype.comp MvPowerSeries.constantCoeff) fun γ => (xLim fd U r γ.1 : Ql l)
  have hk : RingHom.ker ψ ≤ RingHom.ker y₀ := by
    intro p hp
    rw [RingHom.mem_ker] at hp ⊢
    have e1 : eval₂ (σ : PS E (q * 1) →+* B.R) (fun γ => X' γ.1) (rename f p) = ι (ψ p) := by
      rw [eval₂_rename]
      have : (fun γ => X' γ.1) ∘ f = fun γ => ι (Xf γ.1) := funext fun γ => hX' γ.1 γ.2
      rw [this]
      show _ = (ι : B₀.R →+* B.R) (eval₂ (π.comp (constantLevelPolyPiHom Y)) (fun γ => Xf γ.1) p)
      rw [eval₂_comp_left]; rfl
    have e2 := hrel (rename f p) (e1.trans (by rw [hp, map_zero]))
    rw [eval₂_rename] at e2
    show eval₂ ((OE E).subtype.comp MvPowerSeries.constantCoeff) _ p = 0
    have e3 := congrArg (OE E).subtype e2
    rw [map_zero, eval₂_comp_left] at e3
    exact e3
  have hint : ψ.IsIntegral := CoB.int_top C ψ (by
    have : ψ.comp C = π.comp (constantLevelPolyPiHom Y) := by ext a; simp [ψ]
    rw [this]; exact hfin.to_isIntegral)
  obtain ⟨y, hy⟩ := CoB.ext_y ψ hint y₀ hk
  refine ⟨y, fun a => ?_, fun γ hγ => ?_⟩
  · have := congrArg (fun φ : MvPolynomial {γ : ℕ → G // ∀ n, γ n ∈ DnSet n} (PS E (q * 1)) →+* Ql l => φ (C a)) hy
    simp only [RingHom.comp_apply, ψ, y₀, coe_eval₂Hom, eval₂_C] at this
    rw [this]; rfl
  · have := congrArg (fun φ : MvPolynomial {γ : ℕ → G // ∀ n, γ n ∈ DnSet n} (PS E (q * 1)) →+* Ql l => φ (X ⟨γ, hγ⟩)) hy
    simp only [RingHom.comp_apply, ψ, y₀, coe_eval₂Hom, eval₂_X] at this
    rw [this]; exact xLim_spec fd U r γ

end NormFunctor.ComparisonPlaceLimit

namespace NormFunctor.CoH
variable {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] {J : LvJ L m} {S : Finset (Pl L)}
  {E : Cf l} {q : ℕ} (Y : ∀ n, TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J) (sphericalHeckeMultiset m S))

theorem frobeniusPlaceIndex_congr (hm : 0 < m) (c : ℕ) (E₀ : Fld) {γ₁ γ₂ : G} (e : γ₁ = γ₂)
    (h₁ : γ₁ ∈ frobS L (heckeComparisonPlaces₂ l c E₀ L \ ↑S)) (h₂ : γ₂ ∈ frobS L (heckeComparisonPlaces₂ l c E₀ L \ ↑S)) :
    CoE.frobeniusPlaceIndex hm c E₀ γ₁ h₁ = CoE.frobeniusPlaceIndex hm c E₀ γ₂ h₂ := by
  subst e; rfl

theorem frobR (hm : 0 < m) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (c : ℕ) (E₀ : Fld) (R : Rep m (Ol l))
    (r : G → BlockMatrix₃ m (OE E)) (hblk : ∀ g ∈ Gal L, (r g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R g).val)
    (hrng : ∀ n x, x ∈ Set.range (Y n).inj ↔ x.1.1 ∈ placesOverSplitPrimes E₀ L ∧ ∀ i, x.1.1 ≠ (Y n).w i)
    (hnm : ∀ n i, l ^ n ∣ Ideal.absNorm ((Y n).w i).asIdeal - 1 ∧
      Ideal.absNorm (UnitaryLift.cP ((Y n).w i)).asIdeal = Ideal.absNorm ((Y n).w i).asIdeal)
    (hne : ∀ n, (CoE.DnSet Y hm c E₀ n).Nonempty) (yy : (∀ n, (Y n).PP) →+* Ql l)
    (hy : ∀ γ : ℕ → G, (∀ n, γ n ∈ CoE.DnSet Y hm c E₀ n) → Tendsto (fun n => (((r (γ n)).toBlocks₁₁.trace : OE E) : Ql l))
      (U : Filter ℕ) (nhds (yy fun n => CoE.frobeniusPlaceOperator Y hm c E₀ n (γ n))))
    (θ : MvPolynomial (IxS m S) (OE E) →+* Ql l)
    (hθ : ∀ f t, (∀ᶠ n in (U : Filter ℕ), (Y n).β (f n) = t) → θ t = yy f) :
    ∀ w ∈ heckeComparisonPlaces₂ l c E₀ L, w ∉ S → ∀ P φ, TameTaylorWilesSystems.Ov w P → IsFrob L P φ →
      ∃ (i : IxS m S) (P' : Ideal Zb), i.2.val = 0 ∧ TameTaylorWilesSystems.Ov i.1.1 P' ∧ IsFrob L P' φ ∧
        (gen R φ⁻¹).val.trace = θ (X i) := by
  intro w hw hwS P φ hP hφ
  have h : φ⁻¹ ∈ frobS L (heckeComparisonPlaces₂ l c E₀ L \ ↑S) := ⟨w, ⟨hw, hwS⟩, P, hP, by rw [inv_inv]; exact hφ⟩
  obtain ⟨⟨hi1, hiS⟩, P', hP', hφ'⟩ := CoE.frobeniusPlaceIndex_frob hm c E₀ φ⁻¹ h
  refine ⟨CoE.frobeniusPlaceIndex hm c E₀ φ⁻¹ h, P', rfl, hP', by rwa [inv_inv] at hφ', ?_⟩
  have hin : ∀ n, Ideal.absNorm (CoE.frobeniusPlaceIndex hm c E₀ φ⁻¹ h).1.1.asIdeal ≤ n → φ⁻¹ ∈ CoE.DnSet Y hm c E₀ n :=
    fun n hn => ⟨h, (hrng n _).2 ⟨hi1.1, fun a => (EigensystemFrobeniusTraces.ne_tw (Y n).w n (hnm n) _ hn a).1⟩⟩
  let γ' : ℕ → G := fun n => if φ⁻¹ ∈ CoE.DnSet Y hm c E₀ n then φ⁻¹ else (hne n).some
  have hγ' : ∀ n, γ' n ∈ CoE.DnSet Y hm c E₀ n := by
    intro n
    by_cases hc : φ⁻¹ ∈ CoE.DnSet Y hm c E₀ n
    · simp only [γ', if_pos hc]; exact hc
    · simp only [γ', if_neg hc]; exact (hne n).some_mem
  have hev : ∀ᶠ n in (U : Filter ℕ), γ' n = φ⁻¹ :=
    hU (Filter.eventually_atTop.2 ⟨_, fun n hn => if_pos (hin n hn)⟩)
  have hβ : ∀ᶠ n in (U : Filter ℕ), (Y n).β (CoE.frobeniusPlaceOperator Y hm c E₀ n (γ' n)) = X (CoE.frobeniusPlaceIndex hm c E₀ φ⁻¹ h) :=
    hev.mono fun n hn => by
      rw [CoE.beta_frobeniusPlaceOperator Y hm c E₀ n (γ' n) (hγ' n), frobeniusPlaceIndex_congr hm c E₀ hn]
  rw [hθ _ _ hβ]
  have t2 : Tendsto (fun n => (((r (γ' n)).toBlocks₁₁.trace : OE E) : Ql l)) (U : Filter ℕ)
      (nhds (gen R φ⁻¹).val.trace) :=
    tendsto_const_nhds.congr' (hev.mono fun n hn => by
      simp only []
      rw [hn, CoF.tr_coe, hblk _ (CoE.frob_gal h)])
  exact tendsto_nhds_unique t2 (hy γ' hγ')

theorem dn_ne (hm : 0 < m) (c : ℕ) (E₀ L₁ : Fld) (hPsi : IsCyclotomicCongruenceField l m c L E₀ L₁)
    (hden : ∀ n, (Gal L : Set G) \ Gal L₁ ⊆ closure (CoE.DnSet Y hm c E₀ n)) (n : ℕ) :
    (CoE.DnSet Y hm c E₀ n).Nonempty := by
  obtain ⟨σ, hσ, hσ1, -⟩ := hPsi.three 1 (Gal L).one_mem
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have := hden n ⟨hσ, hσ1⟩
  rw [h, closure_empty] at this
  exact this

end NormFunctor.CoH

end
end
section

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
open DerivedPatching (cc)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup BlockMatrix₃ GlobalLiftingData BlockLocalCondition OPt)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.AutomorphyLiftingConclusion
variable {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] {J : LvJ L m} {S : Finset (Pl L)}
  {E : Cf l} {q : ℕ} (Y : ∀ n, TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J) (sphericalHeckeMultiset m S))

theorem tail (hC : NormFunctor.TorsionSystemsToEigenclasses) (h2 : NormFunctor.C.LimitHeckeSystemsComparison) (h5 : NormFunctor.C.GalStep) (h5a : NormFunctor.C.GrInd) (h5b : NormFunctor.C.GalOf)
    (h6 : NormFunctor.C.TracesExistOnDilation) (h8 : NormFunctor.C.IrreducibleEigenclassIsCuspidal) (hO : AutomorphicCohomology.A2o) (hG : NormFunctor.GalAe) (ι : Ql l ≃+* ℂ) (D : GlobalLiftingData l E m)
    (r : G → BlockMatrix₃ m (OE E)) (R R' : Rep m (Ol l)) (𝒯 : TorsionLocalCondition l (Fin m)) (C₀ : BlockLocalCondition l m)
    (wt : (L →+* ℂ) → Fin m → ℤ) (E₀ L₁ : Fld) (c d : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρC : Representation ℂ (GLq L m) V) (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (Q : ℕ → TaylorWilesPrimes q) (δ₀ : ℝ)
    (a₀ : (Level.triv (OE E) (levelAwayFromPrime l J)).Act (MvPolynomial (IxS m S) (OE E)))
    (aC : (Level.triv ℂ (prodGL J)).Act (MvPolynomial (IxS m S) ℂ)) (θ' : IxS m S → OE E) (s N₁ cg : ℕ)
    (ε' : ℝ → ℝ) (Kf : ℝ → ℕ → ℕ) (b : ℕ → ℕ) (g : ∀ n, MvPolynomial (Y n).I (OE E))
    (𝔍 : ∀ n, Fin (s + 1) → Ideal (Y n).T₁) (U : Ultrafilter ℕ) (𝔓 x : Ideal (∀ n, (Y n).PP))
    (y' : (∀ n, (Y n).PP) →+* OE E) (B₀ : CompleteNoetherianLocalAlgebra E) (π : (∀ n, (Y n).PP) →+* B₀.R) (z₀ : OPt B₀) (Dt : ℕ)
    (hm : 0 < m) (fd : FiniteDimensional ℚ_[l] E) (hgood : IsHyperspecialOutsideLevel l J S) (hok : D.Ok) (polarization_condition : ¬ D.pol)
    (hDL : D.L = L) (hDF : D.F = kp L)
    (hblk : ∀ g ∈ Gal L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val ∧
      (r g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R g).val) (hRrep : IsRep (Gal L) R)
    (hspR : Submodule.span (Ql l) ((fun g => (gen R g).val) '' CyclotomicTowerGroup l L) = ⊤)
    (hspR' : Submodule.span (Ql l) ((fun g => (gen R' g).val) '' CyclotomicTowerGroup l L) = ⊤) (hTrT : TrT 𝒯)
    (hExistsGaloisClosureFrobenius : LimitClosureCondition (bothBlocksCondition 𝒯) C₀ False D.F D.L (fun g => D.a g))
    (hVJ : ∀ y : Pt D.R₀, y ∈ PolarisedDeformation.V D.R₀ D.J ↔ ∀ P : D.T, (l : Zb) ∈ P.1 → C₀ D.L P.1 fun g => (D.ρ (Sum.inl P) g).map y)
    (hPsi : IsCyclotomicCongruenceField l m c L E₀ L₁) (hwt : AutomorphicCohomology.IsWt wt ρC) (hlat : LatOf ι ρC W) (hδ : 0 < δ₀)
    (hQ : ∀ n, (Q n).Ok l n D.F D.L D.T ∧ ∀ i, δ₀ ≤ ‖(gen R' ((Q n).φ i)).val.charpoly.discr‖)
    (hRel : RelAll D Q r (AutomorphicCohomology.lz L m)) (ha₀ : IsSys a₀ (sphericalHeckeMultiset m S)) (haC : IsSys aC (sphericalHeckeMultiset m S))
    (hsph : ∀ x : IxS m S, AutomorphicCohomology.ActsAsSphericalHeckeOperator aC x.1.1 (x.2.val + 1) (X x))
    (hθ' : ∀ x, IsHeckeEigenvalueOfRep R' x.1.1 (x.2.val + 1) (θ' x : Ql l)) (hYtw : ∀ n, TwOf (Y n) (Q n) (placesOverSplitPrimes E₀ L))
    (hYnm : ∀ n i, l ^ n ∣ Ideal.absNorm ((Y n).w i).asIdeal - 1 ∧ IsFrob L ((Q n).P i) ((Q n).φ i) ∧
      Ideal.absNorm (UnitaryLift.cP ((Y n).w i)).asIdeal = Ideal.absNorm ((Y n).w i).asIdeal)
    (hgb : ∀ n, DegreeShiftingLevel W θ' D.T 𝒯 R' N₁ cg ε' Kf (heckeComparisonPlaces₂ l c E₀ L) (b n) (Q n) (Y n) (g n) (𝔍 n))
    (hU : (U : Filter ℕ) ≤ atTop) (hb : Tendsto b atTop atTop) (hε' : ∀ ε > 0, 0 < ε' ε)
    (hFK : FinAt E (arithmeticSubgroupEmbedding l J) W (levelAwayFromPrime l J) Dt)
    (hfin : RingHom.Finite (A := PS E (q * 1)) (B := (∀ n, (Y n).PP) ⧸ 𝔓) ((Ideal.Quotient.mk 𝔓).comp (constantLevelPolyPiHom Y)))
    (hocc : ∀ y, AugPt (constantLevelPolyPiHom Y) y → 𝔓 ≤ RingHom.ker y → ∃ j, OccursInLevelCohomology Y a₀ (arithmeticSubgroupEmbedding l J) W U y j)
    (htor : ∀ z : (∀ n, (Y n).PP) →+* Ql l, (∀ o : OE E, z (constantLevelPolyPiHom Y (MvPowerSeries.C o)) = o) → 𝔓 ≤ RingHom.ker z →
      z (fun n => (Y n).up (g n)) ≠ 0 → ∃ i, TorPt Y U (fun n => 𝔍 n i) z)
    (ht' : ∀ f, Tendsto (fun n => ((aeval θ' ((Y n).β (f n)) : OE E) : Ql l)) (U : Filter ℕ) (nhds (y' f : Ql l)))
    (haug : AugPt (constantLevelPolyPiHom Y) ((OE E).subtype.comp y')) (hxp : x.IsPrime)
    (hxdim : ((q * 1 - AutomorphicCohomology.lz L m + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim ((∀ n, (Y n).PP) ⧸ x)) (h𝔓x : 𝔓 ≤ x)
    (hπs : Function.Surjective π) (hπk : RingHom.ker π = x)
    (hπC : ∀ o : OE E, π (constantLevelPolyPiHom Y (MvPowerSeries.C o)) = algebraMap _ _ o) (hz₀ : ∀ f, z₀ (π f) = y' f)
    (hB₀fin : Module.Finite (OE E) (B₀.R ⧸ Ideal.span (Set.range fun i => π (constantLevelPolyPiHom Y (MvPowerSeries.X i))))) :
    ∃ π : Cusp L (Fin m), π.Wt wt ∧ HasLocalFixedVectors π J ∧ IsAttachedHalfExponent π ι (hf m) R := by
  have hrng := fun n => (hYtw n).rng
  have hden := CoE.dn_den Y hm c E₀ L₁ hPsi hgood.ell hrng (fun n i => (hYnm n i).2.2)
  have hgal := h5 h5a h5b L m l E D R' 𝒯 C₀ J S d q s N₁ cg W θ' ε' Kf b Q Y g 𝔍 (placesOverSplitPrimes E₀ L) (heckeComparisonPlaces₂ l c E₀ L) U δ₀
    y' (CoE.DnSet Y hm c E₀) (CoE.frobeniusPlaceOperator Y hm c E₀) hok polarization_condition hDL hDF (fun g hg => (hblk g hg).1) hTrT hExistsGaloisClosureFrobenius hVJ hU hb hε'
    hδ hθ' (fun n => ⟨(hQ n).1, hYtw n, hgb n, fun i => ⟨(hYnm n i).1, (hYnm n i).2.1, (hQ n).2 i⟩⟩) ht'
    (fun n γ hγ => CoE.frobeniusPlaceOperator_spec Y hm c E₀ n γ hγ) (CoE.ne_I Y hm c E₀ L₁ hPsi hden)
  have hW := CoF.autInW Y D U Q L₁ hm c E₀ R' θ' y' B₀ π z₀ x 𝔓 g 𝔍 hU hDL hPsi (fun g hg => (hblk g hg).1) hspR'
    hden hθ' ht' hxp hxdim hπs hπk hπC hz₀ hB₀fin haug h𝔓x htor hgal
  have hπfin : (π.comp (constantLevelPolyPiHom Y)).Finite := by
    have h0 : ∀ a ∈ 𝔓, π a = 0 := fun a ha => by
      have : a ∈ RingHom.ker π := by rw [hπk]; exact h𝔓x ha
      exact this
    exact CoB.fin_comp (constantLevelPolyPiHom Y) 𝔓 hfin π (fun a ha => h0 a ha) hπs
  obtain ⟨y, hyC, hyT⟩ := ComparisonPlaceLimit.finalY Y h6 D U Q L₁ (CoE.DnSet Y hm c E₀) B₀ π z₀ _ r fd hok (fun n i => (hQ n).1.max i)
    hRel hπC hπfin (fun n => hDL ▸ CoE.dn_gal Y hm c E₀ n) hW
  have haugy : AugPt (constantLevelPolyPiHom Y) (y.comp π) := fun a => hyC a
  obtain ⟨j, hj⟩ := hocc (y.comp π) haugy (fun f hf => by
    rw [RingHom.mem_ker, RingHom.comp_apply, (RingHom.mem_ker).1 (hπk ▸ h𝔓x hf : f ∈ RingHom.ker π), map_zero])
  obtain ⟨θ, hθC, hθk, hθe⟩ := (h2 l E L m q _ (GLa L m) (levelArithmeticSubgroup l J) (levelAwayFromPrime l J) (IxS m S) (sphericalHeckeMultiset m S) Y a₀
    (arithmeticSubgroupEmbedding l J) d W U j fd hFK).1 _ haugy hj
  exact (EigensystemFrobeniusTraces.endStep hC h8 hO hG ι hm W ρC a₀ aC wt R E₀ L₁ c j θ hgood fd hlat ha₀ haC hsph hwt hPsi hRrep
    (IrreducibleSpanTraces.irr_span R (fun g hg => (Subgroup.mem_inf.1 hg).1) hspR) hθC hθk
    (CoH.frobR Y hm U hU c E₀ R r (fun g hg => (hblk g hg).2) hrng (fun n i => ⟨(hYnm n i).1, (hYnm n i).2.2⟩)
      (CoH.dn_ne Y hm c E₀ L₁ hPsi hden) (y.comp π) hyT θ hθe)).2

end NormFunctor.AutomorphyLiftingConclusion

end

theorem NormFunctor.C.automorphy_over_final_field (hF : NormFunctor.TopFin) (hC : NormFunctor.TorsionSystemsToEigenclasses) (h1 : NormFunctor.C.Mid) (h2 : NormFunctor.C.LimitHeckeSystemsComparison) (h3 : NormFunctor.C.SysEx)
    (h4 : NormFunctor.C.TLevEx) (h5 : NormFunctor.C.GalStep) (h5a : NormFunctor.C.GrInd) (h5b : NormFunctor.C.GalOf) (h6 : NormFunctor.C.TracesExistOnDilation) (h7 : NormFunctor.C.EigenclassOfCuspForm)
    (h8 : NormFunctor.C.IrreducibleEigenclassIsCuspidal) (hA : AutomorphicCohomology.A2i) (hO : AutomorphicCohomology.A2o) (hG : NormFunctor.GalAe) : NormFunctor.C.CoreF := by
  intro L _ _ m l _ ι E D r R R' 𝒯 C₀ wt π' J S E₀ L₁ c d q V _ _ ρC W Q δ₀ hL hok polarization_condition hDL hDF hblk hRrep hspR
    hspR' hTrT hExistsGaloisClosureFrobenius hVJ hseed hOut hPsi hwt hlat hδ hQ hDS hRel
  have fd := hok.fd
  have hm := hok.pos
  have hgood := hseed.good
  obtain ⟨hsys, aC, haC, hsph⟩ := h3 L m l ι hm J S hgood
  obtain ⟨a₀, ha₀⟩ := hsys (OE E)
  obtain ⟨θ', hθ', j₀, x₀, hx₀, hx₀e⟩ := h7 hA L m l ι hm wt π' J S R' E V ρC aC hseed hwt hsph (fun g hg i j => by
    rw [← hblk g hg |>.1]; exact ((D.R' g).toBlocks₁₁ i j).2)
  have hQ' : ∀ n, (Q n).Ok l n (kp L) L D.T := fun n => by have := (hQ n).1; rwa [hDF, hDL] at this
  choose Y hYtw hYlev hYnm using fun n => h4 L m l ι hm J S E q n (Q n) D.T (placesOverSplitPrimes E₀ L) hL hgood (hQ' n) hOut
  obtain ⟨s, N₁, cg, ε', Kf, hε', hds⟩ := hDS θ' hθ'
  have hds' : ∀ n b, ∃ (gg : MvPolynomial (Y n).I (OE E)) (JJ : Fin (s + 1) → Ideal (Y n).T₁),
      b ≤ n → DegreeShiftingLevel W θ' D.T 𝒯 R' N₁ cg ε' Kf (heckeComparisonPlaces₂ l c E₀ L) b (Q n) (Y n) gg JJ := by
    intro n b
    by_cases hb : b ≤ n
    · obtain ⟨gg, JJ, h⟩ := hds n b (Y n) hb (hYtw n); exact ⟨gg, JJ, fun _ => h⟩
    · exact ⟨0, fun _ => ⊥, fun h => absurd h hb⟩
  choose g 𝔍 hg using hds'
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite
  have hFK := hF L m l ι hm J S E d W (levelAwayFromPrime l J) hgood fd le_rfl ⟨J, hgood.lev, le_rfl⟩
  have hFn : ∀ n, FinAt E (arithmeticSubgroupEmbedding l J) W ((Y n).D.lev (IwQ (Y n).w m)) (Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1) :=
    fun n => hF L m l ι hm J S E d W _ hgood fd inf_le_left (hYlev n)
  obtain ⟨b, 𝔓, hb, hbn, hfin, hocc, hdim, -, htor⟩ := h1 l E L m q _ N₁ (GLa L m) (levelArithmeticSubgroup l J) (levelAwayFromPrime l J)
    (IxS m S) (sphericalHeckeMultiset m S) Y a₀ (arithmeticSubgroupEmbedding l J) d W U (Fin (s + 1)) g (fun i n b => 𝔍 n b i) fd hm hU ha₀ hFK hFn
    (fun n b hb f hf j => (hg n b hb).2.1 f hf j)
  let θa : MvPolynomial (IxS m S) (OE E) →+* OE E := (aeval θ').toRingHom
  have hkill0 : ∀ f, (∀ r', AnnihilatesLatticeCohomology a₀ (arithmeticSubgroupEmbedding l J) W (IntegersModMaximalPow E r') j₀ f) → aeval θ' f = 0 := by
    intro f hf
    have h0 := (hC L m l ι hm J S E d W V ρC a₀ aC (fun i => (θ' i : Ql l)) j₀ hgood fd hlat ha₀ haC).2
      ⟨x₀, hx₀, hx₀e⟩ f hf
    have e := EigensystemFrobeniusTraces.aeval_eq ((OE E).subtype.comp θa) (fun o => by simp [θa]) f
    have e2 : (fun i => ((OE E).subtype.comp θa) (X i)) = fun i => (θ' i : Ql l) := by
      funext i; simp [θa]
    rw [e2, h0] at e
    exact Subtype.ext e.symm
  obtain ⟨y', ht, hocc'⟩ := (h2 l E L m q _ (GLa L m) (levelArithmeticSubgroup l J) (levelAwayFromPrime l J) (IxS m S) (sphericalHeckeMultiset m S) Y a₀ (arithmeticSubgroupEmbedding l J) d W U
    j₀ fd hFK).2 θa (fun o => by simp [θa]) hkill0
  have ht' : ∀ f, Tendsto (fun n => ((aeval θ' ((Y n).β (f n)) : OE E) : Ql l)) (U : Filter ℕ) (nhds (y' f : Ql l)) :=
    ht
  have haug := CoD.augPt Y U θ' y' ht'
  have hrng := fun n => (hYtw n).rng
  have hnm : ∀ n i, l ^ n ∣ Ideal.absNorm ((Y n).w i).asIdeal - 1 ∧
      Ideal.absNorm (UnitaryLift.cP ((Y n).w i)).asIdeal = Ideal.absNorm ((Y n).w i).asIdeal :=
    fun n i => ⟨(hYnm n i).1, (hYnm n i).2.2⟩
  have hirr' := IrreducibleSpanTraces.irr_span R' (fun g hg => (Subgroup.mem_inf.1 hg).1) hspR'
  have hrange : ∀ j, OccursInLevelCohomology Y a₀ (arithmeticSubgroupEmbedding l J) W U ((OE E).subtype.comp y') j →
      AutomorphicCohomology.cohomologyBottomDegree L m ≤ j ∧ j ≤ AutomorphicCohomology.cohomologyBottomDegree L m + AutomorphicCohomology.lz L m := by
    intro j hj
    obtain ⟨θ, hθC, hθk, hθe⟩ := (h2 l E L m q _ (GLa L m) (levelArithmeticSubgroup l J) (levelAwayFromPrime l J) (IxS m S) (sphericalHeckeMultiset m S) Y a₀
      (arithmeticSubgroupEmbedding l J) d W U j fd hFK).1 _ haug hj
    exact (EigensystemFrobeniusTraces.endStep hC h8 hO hG ι hm W ρC a₀ aC wt R' E₀ L₁ c j θ hgood fd hlat ha₀ haC hsph hwt hPsi hseed.rep
      hirr' hθC hθk (CoD.exists_index_frobenius_outside Y hm U hU c E₀ R' θ' hθ' y' ht' hrng hnm θ hθe)).1
  obtain ⟨x, hxp, hxy, h𝔓x, hxdim⟩ := hdim _ (AutomorphicCohomology.cohomologyBottomDegree L m) (AutomorphicCohomology.lz L m) haug ⟨j₀, hocc'⟩ hrange
  have hy'ker : x ≤ RingHom.ker y' := fun f hf => by
    have h0 := hxy hf
    rw [RingHom.mem_ker] at h0 ⊢
    exact Subtype.ext h0
  have hfinx : RingHom.Finite (A := PS E (q * 1)) (B := (∀ n, (Y n).PP) ⧸ x)
      ((Ideal.Quotient.mk x).comp (constantLevelPolyPiHom Y)) := by
    have e : (Ideal.Quotient.mk x).comp (constantLevelPolyPiHom Y) =
        (Ideal.Quotient.factor h𝔓x).comp ((Ideal.Quotient.mk 𝔓).comp (constantLevelPolyPiHom Y)) := RingHom.ext fun a => rfl
    rw [e]; exact (RingHom.Finite.of_surjective _ (Ideal.Quotient.factor_surjective h𝔓x)).comp hfin
  obtain ⟨B₀, π, z₀, hπs, hπk, hπC, hz₀, hB₀fin⟩ :=
    NormFunctor.C.complete_noetherian_local_of_finite_domain l E (q * 1) _ (constantLevelPolyPiHom Y) x y' fd hxp hfinx hy'ker (fun a => Subtype.ext (haug a))
  exact AutomorphyLiftingConclusion.tail Y hC h2 h5 h5a h5b h6 h8 hO hG ι D r R R' 𝒯 C₀ wt E₀ L₁ c d ρC W Q δ₀ a₀ aC θ' s N₁ cg ε' Kf b
    (fun n => g n (b n)) (fun n => 𝔍 n (b n)) U 𝔓 x y' B₀ π z₀ _ hm fd hgood hok polarization_condition hDL hDF hblk hRrep hspR hspR'
    hTrT hExistsGaloisClosureFrobenius hVJ hPsi hwt hlat hδ hQ hRel ha₀ haC hsph hθ' hYtw hYnm (fun n => hg n (b n) (hbn n)) hU hb hε' hFK
    hfin hocc (fun z hz h𝔓z hz0 => htor z hz h𝔓z hz0) ht' haug hxp hxdim h𝔓x hπs hπk hπC hz₀ hB₀fin
end
section

namespace NormFunctor
open C
theorem autA_holds : AbstractAutomorphicPatching := automorphy_of_patching_nakayama (patched_limit_complex minimal_model_over_finite_local_quotient) operatorsModHomotopyFiniteArtinRees_holds integralTorsionOccurrence_holds (depthM operatorsModHomotopyFiniteArtinRees_holds) (nakayama_ring_of_operators operatorsModHomotopyFiniteArtinRees_holds)
theorem oneLev_holds : OneLev := oneLevM hAsm_holds invariantsModuloIdeals_holds hCoind_holds hExactM
theorem mid_holds : Mid := midM oneLev_holds autA_holds pts2_holds
theorem galOf_holds : GalOf := galOfM tame_commutation_holds twLinM
theorem redW_holds : TracesExistOnDilation := reduction_of_approximation apprM
theorem coreF_of_topFin_of_topC_of_galAe (hF : TopFin) (hC : TorsionSystemsToEigenclasses) (hA : AutomorphicCohomology.A2i) (hO : AutomorphicCohomology.A2o) (hG : GalAe) : CoreF :=
  automorphy_over_final_field hF hC mid_holds occurrence_limit_holds sysExM tLevExM galStepM grIndM galOf_holds redW_holds seedG_holds endG_holds₂ hA hO hG
theorem pOneC_of (hT : FramedDeformation.T.StrongGlobalData) (hF : TopFin) (hC : TorsionSystemsToEigenclasses) (hA : AutomorphicCohomology.A2i) (hO : AutomorphicCohomology.A2o) (hM : RegularReciprocity.W0.GaloisRepOfForms False)
    (hD : WeightedShifting.TraceEqOfEqOffCharacterKernel) : POneC := pOneCM hT (coreF_of_topFin_of_topC_of_galAe hF hC hA hO (galAeM hM)) latExM psiExM hD
theorem liftX_of (T : Prop) (hT : FramedDeformation.T.StrongGlobalData) (hF : TopFin) (hC : TorsionSystemsToEigenclasses) (hA : AutomorphicCohomology.A2i) (hO : AutomorphicCohomology.A2o)
    (hM : RegularReciprocity.W0.GaloisRepOfForms False) (hD : WeightedShifting.TraceEqOfEqOffCharacterKernel) (hS : DegreeShiftingLocalGlobal) (a1 : FramedDeformation.CrystallineBox.AlgBox) (a2 : FramedDeformation.T.BoxLaw) (a3 : FramedDeformation.T.CrystallineLinks)
    (b1 : DeRhamReciprocity.BcX) (b2 : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) (b3 : DeRhamReciprocity.AvoidFieldsAndWitnesses) (b4 : DeRhamReciprocity.CrystallineOverP₂) (b5 : DeRhamReciprocity.PotentiallyCrystallineLaws) (g : UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms) :
    DeRhamReciprocity.AutomorphyLiftingStatement₂ DeRhamReciprocity.potCrystallineLocalTheory False T :=
  automorphy_lifting_crystalline T (pOneC_of hT hF hC hA hO hM hD) hS preFldM fldUpM grExM levExM autWtM crystallineBoxClosure_holds a1 a2 a3 b1 b2 b3 b4 b5 g
theorem liftPhi_of (hT : FramedDeformation.T.StrongGlobalData) (hF : TopFin) (hC : TorsionSystemsToEigenclasses) (hA : AutomorphicCohomology.A2i) (hO : AutomorphicCohomology.A2o)
    (hM : RegularReciprocity.W0.GaloisRepOfForms False) (hD : WeightedShifting.TraceEqOfEqOffCharacterKernel) (a1 : FramedDeformation.CrystallineBox.AlgBox) (a2 : FramedDeformation.T.BoxLaw) (a3 : FramedDeformation.T.CrystallineLinks)
    (b1 : DeRhamReciprocity.BcX) (b2 : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) (b3 : DeRhamReciprocity.AvoidFieldsAndWitnesses) (b4 : DeRhamReciprocity.CrystallineOverP₂) (g : UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms) : LiftPhi :=
  liftPhiM (pOneC_of hT hF hC hA hO hM hD) preFldM fldUpM grExM autWtM crystallineBoxClosure_holds a1 a2 a3 b1 b2 b3 b4 g
end NormFunctor
end
section

namespace NormFunctor
theorem pOneC (hF : TopFin) (hC : TorsionSystemsToEigenclasses) (hM : RegularReciprocity.W0.GaloisRepOfForms False) : C.POneC :=
  pOneC_of FramedDeformation.gTop2_holds hF hC AutomorphicCohomology.a2i_holds AutomorphicCohomology.a2o_holds hM WeightedShifting.traceEqOfEqOffCharacterKernel_holds
theorem liftPhi (hF : TopFin) (hC : TorsionSystemsToEigenclasses) (hM : RegularReciprocity.W0.GaloisRepOfForms False) : C.LiftPhi :=
  liftPhi_of FramedDeformation.gTop2_holds hF hC AutomorphicCohomology.a2i_holds AutomorphicCohomology.a2o_holds hM WeightedShifting.traceEqOfEqOffCharacterKernel_holds FramedDeformation.CrystallineBox.algBox FramedDeformation.boxLaw_holds FramedDeformation.crystallineLinks_holds
    DeRhamReciprocity.sharedTransferHypotheses_holds.bc DeRhamReciprocity.sharedTransferHypotheses_holds.frattiniAvoidField₂ DeRhamReciprocity.sharedTransferHypotheses_holds.avoidFieldsTransfer DeRhamReciprocity.crBox UnitaryTraceFormula.Top.galW
theorem liftX (T : Prop) (hF : TopFin) (hC : TorsionSystemsToEigenclasses) (hM : RegularReciprocity.W0.GaloisRepOfForms False) (hS : DegreeShiftingLocalGlobal) : DeRhamReciprocity.AutomorphyLiftingStatement₂ DeRhamReciprocity.potCrystallineLocalTheory False T :=
  liftX_of T FramedDeformation.gTop2_holds hF hC AutomorphicCohomology.a2i_holds AutomorphicCohomology.a2o_holds hM WeightedShifting.traceEqOfEqOffCharacterKernel_holds hS FramedDeformation.CrystallineBox.algBox FramedDeformation.boxLaw_holds FramedDeformation.crystallineLinks_holds
    DeRhamReciprocity.sharedTransferHypotheses_holds.bc DeRhamReciprocity.sharedTransferHypotheses_holds.frattiniAvoidField₂ DeRhamReciprocity.sharedTransferHypotheses_holds.avoidFieldsTransfer DeRhamReciprocity.crBox DeRhamReciprocity.sharedTransferHypotheses_holds.relT UnitaryTraceFormula.Top.galW
end NormFunctor
end
section

namespace NormFunctor
theorem pOne (hM : RegularReciprocity.W0.GaloisRepOfForms False) : C.POneC := pOneC IntegralDuality.topFin_holds IntegralDuality.topC_holds hM
theorem liftPhi' (hM : RegularReciprocity.W0.GaloisRepOfForms False) : C.LiftPhi := liftPhi IntegralDuality.topFin_holds IntegralDuality.topC_holds hM
theorem liftOne (T : Prop) (hM : RegularReciprocity.W0.GaloisRepOfForms False) (hS : DegreeShiftingLocalGlobal) : DeRhamReciprocity.AutomorphyLiftingStatement₂ DeRhamReciprocity.potCrystallineLocalTheory False T :=
  liftX T IntegralDuality.topFin_holds IntegralDuality.topC_holds hM hS
end NormFunctor
end
