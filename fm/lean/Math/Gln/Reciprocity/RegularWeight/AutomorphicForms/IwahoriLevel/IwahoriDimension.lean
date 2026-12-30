import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.ConjugateIwahori
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Vandermonde
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.HeckePolynomialLimits
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.CompatibleSystems
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.IntegralEigenvalues
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.LevelFixedVector
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.ShuffledRefinement
import Gln.Reciprocity.RegularWeight.RepresentationTheory.Semisimple.CharacterSplitting
import Gln.Functoriality.SmallRank.Assembly.SimpleTraceFormula.BaseChangeIdentity
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.RestrictedProduct
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace PlaceSubsetDecomposition
variable [Rank]
theorem levelShape_self_of_levelShape {E : Fld} [NumberField E] [IsCMField E] {p : ℕ} {S₀ S : Finset (Pl E)} {J : AutomorphicCohomology.LocalLevelFamily E}
    (hJ : AutomorphicCohomology.LevelShape p S₀ S J) : AutomorphicCohomology.LevelShape p S S J :=
  ⟨hJ.lev, hJ.off, hJ.split, subset_refl _, fun w => ⟨fun h => by
    have := (hJ.split _ h).2
    have e : cP (cP w) = w := AutomorphyLiftingStatement.cPl_cPl w
    rwa [e] at this, fun h => (hJ.split w h).2⟩, hJ.ov.trans hJ.sub, hJ.neat⟩
theorem crDec : IwahoriLiftingStatements.DecompositionForSubsetOfPlaces := by
  intro hPart hloc E _ _ p _ S₀ S J ι k r₀ w₀ lam X lam' ρ hJ hw₀ hF hc hlam hρ
  have hw0 : w₀ ∈ S₀ := hJ.ov hw₀
  have hwS : w₀ ∈ S := hJ.sub hw0
  have hcP : cP w₀ ≠ w₀ := (hJ.split w₀ hwS).1
  obtain ⟨r₁, hr₁⟩ := hF.deep
  refine ⟨Fin (p ^ k - 1), inferInstance, fun _ => AutomorphicCohomology.WeightZeroAndLevelComponent.wt0 E,
    fun i => AutomorphicCohomology.WeightZeroAndLevelComponent.lev J w₀ lam (AutomorphicCohomology.CyclotomicBaseChangeEquivariance.psi p k i), fun i => AutomorphicCohomology.CyclotomicBaseChangeEquivariance.uu p ι k (∀ c : AutomorphicRepresentationsGL.CP E, Fin 1) i,
    ⟨fun i => rfl, fun i => ⟨AutomorphicCohomology.LocalTypeLevel.isUnitaryLevel_characterLevel (levelShape_self_of_levelShape hJ) hwS lam _ r₁ hr₁, w₀, hwS,
      AutomorphicCohomology.LocalTypeLevel.typeAt_lev hloc hcP hc lam _ (AutomorphicCohomology.CyclotomicBaseChangeEquivariance.psi_ne p k i) hF.cusp⟩, ?_, ?_, ?_⟩, fun i => rfl⟩
  · intro i x hx
    show AutomorphicCohomology.CyclotomicBaseChangeEquivariance.psi p k i (lam (AutomorphicCohomology.WeightZeroAndLevelComponent.prj J w₀ x)) = 1
    have : AutomorphicCohomology.WeightZeroAndLevelComponent.prj J w₀ x = 1 := Subtype.ext (hx w₀ hw0)
    rw [this, map_one, map_one]
  · intro i γ x hx v
    have hm : unitaryLocalComponent w₀ (rationalToAdelicUnitary₂ E γ.1) ∈ J w₀ := hx w₀ hw0 ▸ (AutomorphicCohomology.WeightZeroAndLevelComponent.prj J w₀ x).2
    have hl : lam (AutomorphicCohomology.WeightZeroAndLevelComponent.prj J w₀ x) = lam' γ := by
      rw [hlam γ hm]; exact congrArg lam (Subtype.ext (hx w₀ hw0))
    show AutomorphicCohomology.CyclotomicBaseChangeEquivariance.uu p ι k _ i (ρ γ v) = ((AutomorphicCohomology.CyclotomicBaseChangeEquivariance.psi p k i (lam (AutomorphicCohomology.WeightZeroAndLevelComponent.prj J w₀ x)))⁻¹ : ℂˣ) •
      ((AutomorphicCohomology.WeightZeroAndLevelComponent.wt0 E).ρ γ.1 *ᵥ AutomorphicCohomology.CyclotomicBaseChangeEquivariance.uu p ι k _ i v)
    rw [AutomorphicCohomology.WeightZeroAndLevelComponent.trivialWeight_mulVec, hρ γ v, hl]
    exact AutomorphicCohomology.CyclotomicBaseChangeEquivariance.uu_root_pow_mul p ι k _ i _ v
  · intro m b
    exact AutomorphicCohomology.CyclotomicBaseChangeEquivariance.uu_linearIndependent_span_top p ι k _ b
end PlaceSubsetDecomposition
end WeightedShifting
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace IsotypicFixedVectors₂
variable [Rank]
theorem crIso : IwahoriLiftingStatements.IsotypicVectorsLevelFixed := by
  intro E _ _ S₀ J L w e σ y hK hχ hw hcw hne hc he hy z hz
  have m0 : e z ∈ unitaryProductLevel₂ J := Subgroup.mem_iInf.2 fun t => by
    show unitaryLocalComponent t (e z) ∈ J t
    by_cases h1 : t = w
    · rw [h1, he.self]; exact hz
    by_cases h2 : t = cP w
    · rw [h2]; exact hc z hz
    rw [he.other z t h1 h2]; exact one_mem _
  have m1 : e z ∈ L.K := hK ▸ m0
  have h3 : ∀ u ∈ S₀, unitaryLocalComponent u (e z) = 1 := fun u hu =>
    he.other z u (fun h => hw (by rw [← h]; exact hu)) (fun h => hcw (by rw [← h]; exact hu))
  rw [hy z m1, hχ ⟨e z, m1⟩ h3]
  simp
end IsotypicFixedVectors₂
end WeightedShifting
end
end
section
open scoped NumberField Classical
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace UnitPrimePowerFactorisation
theorem unit_of_coprime {p : ℕ} [Fact p.Prime] (m : ℕ) (hm : ¬ p ∣ m) : IsUnit ((m : ℕ) : Ol p) := by
  refine (IsLocalRing.residue_ne_zero_iff_isUnit _).1 ?_
  rw [map_natCast]; intro h0
  have := AutomorphicRepresentationsGL.LB.char_kl (l := p)
  exact hm ((CharP.cast_eq_zero_iff (AutomorphyLiftingStatement.kl p) p _).1 h0)
theorem sat_main (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : n ≠ 0) :
    ∃ (u : (Ol p)ˣ) (a : ℕ), (n : Ol p) = u * (p : Ol p) ^ a := by
  obtain ⟨a, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p (Fact.out : p.Prime).ne_one
  refine ⟨(unit_of_coprime m hm).unit, a, ?_⟩
  rw [IsUnit.unit_spec, e]; push_cast; ring
theorem exists_over_isFrobenius (E : Fld) [NumberField E] [IsCMField E] (w : Pl E) : ∃ o : UnitarySimilitudeShimura.Over E w, ∃ φ, CharactersWithLocalConditions.IsFrob E o.P φ := by
  obtain ⟨v⟩ := UnitaryTraceFormula.HeckePolynomialLimits.ex_v (k := E) w
  exact ⟨v, CharactersWithLocalConditions.exists_frob E v.P⟩
end UnitPrimePowerFactorisation
theorem crSat_holds [IwahoriModel.Rank] : IwahoriLiftingStatements.NatEqUnitMulPrimePow := fun p _ n hn => UnitPrimePowerFactorisation.sat_main p n hn
theorem placeOverAndFrobeniusExist_holds [IwahoriModel.Rank] : IwahoriLiftingStatements.PlaceOverAndFrobeniusExist := fun E _ _ w => UnitPrimePowerFactorisation.exists_over_isFrobenius E w
end WeightedShifting
end
end
section
open scoped NumberField Classical
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace HeckePolynomialFibreFiniteness
theorem fin_main (E : Fld) [NumberField E] [IsCMField E] (w : Pl E) (N : ℕ) (f : ℂ[X]) :
    {α : Fin N → ℂ | UnitaryTraceFormula.NormalizedHeckePolynomial N w (Finset.univ.val.map α) = f}.Finite := by
  set c : ℂ := (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) with hc
  have c0 : c ≠ 0 := by
    rw [hc]; intro h
    have := (Complex.cpow_eq_zero_iff _ _).1 h
    exact SymplecticTransfer.residueCard_ne_zero₄ w (by exact_mod_cast this.1)
  refine (Set.Finite.pi (t := fun _ : Fin N => {a : ℂ | a ∈ f.roots.map (c⁻¹ * ·)})
    (fun _ => (f.roots.map (c⁻¹ * ·)).finite_toSet)).subset ?_
  intro α hα i _
  change UnitaryTraceFormula.NormalizedHeckePolynomial N w (Finset.univ.val.map α) = f at hα
  change α i ∈ f.roots.map (c⁻¹ * ·)
  rw [UnitaryTraceFormula.HeckePolynomialLimits.HP_map] at hα
  rw [← hα, roots_multiset_prod_X_sub_C, Multiset.map_map, Multiset.map_map]
  refine Multiset.mem_map.2 ⟨i, Finset.mem_univ_val _, ?_⟩
  simp only [Function.comp_apply, ← hc, ← mul_assoc, inv_mul_cancel₀ c0, one_mul]
end HeckePolynomialFibreFiniteness
theorem finitelyManyRefinements_holds [IwahoriModel.Rank] : IwahoriLiftingStatements.FinitelyManyRefinements := fun E _ _ w N f => HeckePolynomialFibreFiniteness.fin_main E w N f
end WeightedShifting
end
end
section
open scoped NumberField Classical
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql Rep)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace RefinementEigenvalueIntegrality
variable {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
def InO (z : ℂ) : Prop := ∃ b : Ol p, ι (b : Ql p) = z
theorem padicIntegral_mul {z z' : ℂ} (h : InO ι z) (h' : InO ι z') : InO ι (z * z') := by
  obtain ⟨b, rfl⟩ := h; obtain ⟨b', rfl⟩ := h'
  exact ⟨b * b', by push_cast; rw [map_mul]⟩
theorem padicIntegral_one : InO ι 1 := ⟨1, by simp⟩
theorem padicIntegral_prod {J : Type} (s : Finset J) (f : J → ℂ) (hf : ∀ j ∈ s, InO ι (f j)) : InO ι (∏ j ∈ s, f j) :=
  Finset.prod_induction _ _ (fun _ _ => padicIntegral_mul ι) (padicIntegral_one ι) hf
theorem padicIntegral_pow {z : ℂ} (h : InO ι z) (n : ℕ) : InO ι (z ^ n) := by
  induction n with
  | zero => simpa using padicIntegral_one ι
  | succ n ih => rw [pow_succ]; exact padicIntegral_mul ι ih h
theorem padicIntegral_of_isRoot_monic (P : (Ol p)[X]) (hP : P.Monic) (z : ℂ)
    (hz : (P.map (ι.toRingHom.comp (algebraMap (Ol p) (Ql p)))).IsRoot z) : InO ι z := by
  have hi : IsIntegral (Ol p) (ι.symm z) := by
    refine ⟨P, hP, ι.injective ?_⟩
    rw [map_zero, ← hz.eq_zero, eval_map]
    have := Polynomial.hom_eval₂ P (algebraMap (Ol p) (Ql p)) ι.toRingHom (ι.symm z)
    simpa using this
  have hm := (Valuation.valuationSubring.integers (Valued.v : Valuation (Ql p) NNReal)).mem_of_integral hi
  exact ⟨⟨ι.symm z, hm⟩, by simp⟩
theorem inO_qv_inv {E : Fld} [NumberField E] {w : Pl E} (hw : w ∉ UnitaryTraceFormula.ovP E p) : InO ι ((SymplecticTransfer.qv w : ℂ)⁻¹) := by
  have hu := AutomorphicCohomology.HeckeEigenvalueIntegrality.isUnit_qw_of_not_mem_ovP (p := p) hw
  have e : (UnitarySimilitudeShimura.qw w : ℝ) = SymplecticTransfer.qv w := by simp [UnitarySimilitudeShimura.qw, SymplecticTransfer.qv, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have e2 : ι (((UnitarySimilitudeShimura.qw w : ℕ) : Ol p) : Ql p) = (SymplecticTransfer.qv w : ℂ) := by
    rw [← e]; push_cast; rw [map_natCast]
  have h1 : ι (((UnitarySimilitudeShimura.qw w : ℕ) : Ol p) : Ql p) * ι ((↑hu.unit⁻¹ : Ol p) : Ql p) = 1 := by
    rw [← map_mul, ← Subring.coe_mul, IsUnit.mul_val_inv]; simp
  refine ⟨↑hu.unit⁻¹, ?_⟩
  rw [e2] at h1
  exact eq_inv_of_mul_eq_one_right h1
theorem factor {E : Fld} [NumberField E] (w : Pl E) (N : ℕ) (α : Fin N → ℂ) (j : Fin N) :
    (SymplecticTransfer.qv w : ℂ) ^ AutomorphicRepresentationsGL.rhoB N j * α j = ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α j) * ((SymplecticTransfer.qv w : ℂ)⁻¹) ^ (j : ℕ) := by
  have q0 : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ w).ne'
  unfold AutomorphicRepresentationsGL.rhoB
  rw [Complex.cpow_sub _ _ q0]
  have : (SymplecticTransfer.qv w : ℂ) ^ ((j : ℕ) : ℂ) = (SymplecticTransfer.qv w : ℂ) ^ (j : ℕ) := Complex.cpow_natCast _ _
  rw [this, inv_pow]; ring
theorem int_main (E : Fld) [NumberField E] [IsCMField E] (N : ℕ)
    (r : Rep N (Ol p)) (w : Pl E) (o : UnitarySimilitudeShimura.Over E w) φ (α : Fin N → ℂ) (hw : w ∉ UnitaryTraceFormula.ovP E p) (hφ : CharactersWithLocalConditions.IsFrob E o.P φ)
    (e : (AutomorphyLiftingStatement.gen r φ⁻¹).val.charpoly.map ι.toRingHom = UnitaryTraceFormula.NormalizedHeckePolynomial N w (Finset.univ.val.map α)) (k : ℕ) (hk : k ≤ N) :
    ∃ b : Ol p, ι (b : Ql p) = NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight N k) := by
  have hg : (AutomorphyLiftingStatement.gen r φ⁻¹).val = (r φ⁻¹).val.map (algebraMap (Ol p) (Ql p)) := rfl
  rw [hg, Matrix.charpoly_map, Polynomial.map_map, UnitaryTraceFormula.HeckePolynomialLimits.HP_map] at e
  have hP : (r φ⁻¹).val.charpoly.Monic := Matrix.charpoly_monic _
  have root : ∀ j, InO ι ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α j) := fun j => by
    refine padicIntegral_of_isRoot_monic ι _ hP _ (isRoot_of_mem_roots ?_)
    rw [e, roots_multiset_prod_X_sub_C, Multiset.map_map]
    exact Multiset.mem_map.2 ⟨j, Finset.mem_univ_val _, rfl⟩
  rw [NonPolarizableAndCovers.RatioClosenessIdentity.iwahoriEigenvalue_fundamentalCoweight]
  exact padicIntegral_prod ι _ _ fun j _ => by
    rw [factor]; exact padicIntegral_mul ι (root j) (padicIntegral_pow ι (inO_qv_inv ι hw) _)
end RefinementEigenvalueIntegrality
theorem refinementEigenvaluesIntegral_holds [IwahoriModel.Rank] : IwahoriLiftingStatements.RefinementEigenvaluesIntegral := fun E _ _ p _ ι N r w o φ α hw hφ e k hk =>
  RefinementEigenvalueIntegrality.int_main ι E N r w o φ α hw hφ e k hk
end WeightedShifting
end
end
section
open MeasureTheory SymplecticTransfer
open AutomorphicComparison (GLv)
open scoped TensorProduct
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace WeightedShifting
namespace IwahoriFixedDimension

theorem fix_span {H X : Type} [Group H] [AddCommGroup X] [Module ℂ X] (J : Set H) (S : Set (H → X))
    (hS : ∀ f ∈ S, ∀ k ∈ J, rt k f = f) : ∀ f ∈ Submodule.span ℂ S, ∀ k ∈ J, rt k f = f := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem f h => exact hS f h
  | zero => intro k _; rfl
  | add f g _ _ hf hg =>
    intro k hk
    change rt k f + rt k g = f + g
    rw [hf k hk, hg k hk]
  | smul c f _ hf =>
    intro k hk
    change c • rt k f = c • f
    rw [hf k hk]

theorem iwahoriFixedDimensionBound₃_aux : IwahoriFixedDimensionBound₃ := by
  intro E _ _ w N ρ hN hgood n y hfix hli
  obtain ⟨W, hWfd, hW⟩ := (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL w ρ.π hgood.1 hgood.2).2 (AutomorphicRepresentationsGL.Iw w N) SimpleTraceFormula.Iw.I_open
  letI : MeasurableSpace (GLv (Fin N) w) := borel _
  haveI : BorelSpace (GLv (Fin N) w) := ⟨rfl⟩
  haveI : SimpleTraceFormula.LG (GLv (Fin N) w) := SimpleTraceFormula.locallyCompactGroup_generalLinear
  haveI : SimpleTraceFormula.IsTwoSidedHaarMeasure (Measure.haar : Measure (GLv (Fin N) w)) := SimpleTraceFormula.Soft.isTwoSidedHaarMeasure_localGL w _
  obtain ⟨M, hM, hcard, -⟩ := SimpleTraceFormula.iwahoriDoubleCosetTrace_holds E w N Measure.haar hN ρ hgood
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  have hInvW : Representation.invariants (ρ.π.comp (AutomorphicRepresentationsGL.Iw w N).subtype) ≤ W :=
    fun x hx => hW x fun j hj => hx ⟨j, hj⟩
  haveI : FiniteDimensional ℂ (Representation.invariants (ρ.π.comp (AutomorphicRepresentationsGL.Iw w N).subtype)) :=
    Submodule.finiteDimensional_of_le hInvW
  have hyI : ∀ i, y i ∈ Representation.invariants (ρ.π.comp (AutomorphicRepresentationsGL.Iw w N).subtype) :=
    fun i g => hfix i g.1 g.2
  have hli' : LinearIndependent ℂ
      (fun i => (⟨y i, hyI i⟩ : Representation.invariants (ρ.π.comp (AutomorphicRepresentationsGL.Iw w N).subtype))) :=
    LinearIndependent.of_comp (Representation.invariants (ρ.π.comp (AutomorphicRepresentationsGL.Iw w N).subtype)).subtype hli
  have hle := hli'.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  obtain ⟨α, hα⟩ : ∃ α, α ∈ M := Multiset.card_pos_iff_exists_mem.1 (by omega)
  obtain ⟨z, -, A, hAP, hAR, T, hTsurj, hTeq⟩ := hM α hα
  have hsm : ∀ f ∈ A, FSmooth f := fun f hf => InducedFixedVectors.smooth_span _ (fun φ hφ => hφ.1) f (hAP hf)
  have hlift : ∀ i, ∃ f ∈ A, (∀ j ∈ AutomorphicRepresentationsGL.Iw w N, rt j f = f) ∧ T f = y i := fun i =>
    AveragingFixedVectors.lift_fix hAR hsm ρ.π T hTeq (AutomorphicRepresentationsGL.Iw w N) SimpleTraceFormula.Iw.I_cpt (y i) (by rw [hTsurj]; trivial) (hfix i)
  choose f hfA hffix hfT using hlift
  have hfli : LinearIndependent ℂ f := by
    have e : T ∘ f = y := funext hfT
    rw [← e] at hli
    exact LinearIndependent.of_comp T hli
  haveI := InducedFixedVectors.tens_fin (v := w) N
  let L : (GLv (Fin N) w → (⨂[ℂ] i : Fin (AutomorphicRepresentationsGL.borel N).r, (AutomorphicRepresentationsGL.triv (GLv ((AutomorphicRepresentationsGL.borel N).B i) w)).Y)) →ₗ[ℂ]
      (Equiv.Perm (Fin N) → ⨂[ℂ] i : Fin (AutomorphicRepresentationsGL.borel N).r, (AutomorphicRepresentationsGL.triv (GLv ((AutomorphicRepresentationsGL.borel N).B i) w)).Y) :=
    LinearMap.pi fun σ => LinearMap.proj (TameTaylorWilesSystems.ParahoricHeckeTheory.pw σ)
  have hdis : Disjoint (Submodule.span ℂ (Set.range f)) (LinearMap.ker L) := by
    rw [Submodule.disjoint_def]
    intro φ hφ hker
    have hφA : φ ∈ A := Submodule.span_le.2 (Set.range_subset_iff.2 hfA) hφ
    have hφfix := fix_span (AutomorphicRepresentationsGL.Iw w N : Set _) (Set.range f) (Set.forall_mem_range.2 hffix) φ hφ
    refine InducedFixedVectors.fix_zero z φ (hAP hφA) hφfix fun σ => ?_
    have h0 := congrFun (LinearMap.mem_ker.1 hker) σ
    simpa [L] using h0
  have hle2 := (hfli.map hdis).fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_pi_fintype] at hle2
  simp only [InducedFixedVectors.tens_finrank, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    smul_eq_mul, mul_one] at hle2
  exact hle2

end IwahoriFixedDimension

theorem iwDim_holds : IwahoriFixedDimensionBound₃ := IwahoriFixedDimension.iwahoriFixedDimensionBound₃_aux

theorem polZ_holds : SaturatedIdealPolarisation := fun _ _ I A M hA hI => PolynomialVanishingIntegers.pow_le_of_forall_pow_mem I A M hA hI

end WeightedShifting

end
end
