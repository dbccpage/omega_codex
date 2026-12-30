import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryAnnihilator.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryAnnihilator.IwahoriLevel
import Gln.Reciprocity.RegularWeight.Heights.UnitaryReduction.MajorantBlocks
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.ConjugatePlaces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.EigensystemUniqueness
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.LatticeStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.SplitComponents
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.StandardParabolics
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.SphericalOperators
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FiniteDifferences
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.DoubleCosetFunctions
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryCohomology.LevelDescent
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.GeometricData
section
open scoped NumberField Matrix Classical
open NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace InducedModuleKernel
open VectorRepresentationStatements
variable [Rank]
theorem cond {E : Fld} [NumberField E] [IsCMField E] {p : ℕ} [Fact p.Prime] {Λ : Type} [CommRing Λ] [Algebra Λ (Ol p)]
    {v : Pl E} {d : ℕ} (W : GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p)) {w : Pl E}
    (z : MonoidAlgebra (Ql p) (GLv (Fin (2 * Rank.r)) w)) {j : GLv (Fin (2 * Rank.r)) w →* UUa E} (hj : IsLocalUnitaryEmbedding w j)
    (A : GLv (Fin (2 * Rank.r)) w → Matrix (Fin d) (Fin d) Λ)
    (hA : ∀ x ∈ z.coeff.support, (A x).map (toQ (p := p)) = z.coeff x • W (unitaryLocalComponent v (j x))) (g : UUa E) :
    ((∑ x ∈ z.coeff.support, Finsupp.single (j x) (A x)) g).map (toQ (p := p)) =
      (MonoidAlgebra.mapDomain j z).coeff g • W (unitaryLocalComponent v g) := by
  classical
  have jinj : Function.Injective j := fun a b e => by rw [← hj.self a, ← hj.self b, e]
  by_cases hg : ∃ a, j a = g
  · obtain ⟨a, rfl⟩ := hg
    have e1 : (∑ x ∈ z.coeff.support, Finsupp.single (j x) (A x)) (j a) = if a ∈ z.coeff.support then A a else 0 := by
      rw [Finsupp.finsetSum_apply]
      simp only [Finsupp.single_apply, jinj.eq_iff]
      exact Finset.sum_ite_eq' _ _ _
    have e2 : (MonoidAlgebra.mapDomain j z).coeff (j a) = z.coeff a := by
      simp only [MonoidAlgebra.mapDomain, MonoidAlgebra.coeff_ofCoeff]
      exact Finsupp.mapDomain_apply_of_injective jinj _ _
    rw [e1, e2]
    split_ifs with ha
    · exact hA a ha
    · rw [Finsupp.notMem_support_iff.1 ha, zero_smul]
      ext; simp [toQ]
  · simp only [not_exists] at hg
    have e1 : (∑ x ∈ z.coeff.support, Finsupp.single (j x) (A x)) g = 0 := by
      rw [Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun x _ => by simp [hg x]
    have e2 : (MonoidAlgebra.mapDomain j z).coeff g = 0 := by
      simp only [MonoidAlgebra.mapDomain, MonoidAlgebra.coeff_ofCoeff]
      exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨a, rfl⟩; exact hg a rfl)
    rw [e1, e2, zero_smul]
    ext; simp [toQ]
theorem kern {E : Fld} [NumberField E] [IsCMField E] {Λ T N : Type} [CommRing Λ] [CommRing T] [AddCommGroup N] [Module Λ N]
    {d : ℕ} {w : Pl E} (𝓜 : Rep.{0} T (UUq E)) (ev : 𝓜.V →+ (UUa E → Fin d → N)) (t : T)
    (s : Finset (GLv (Fin (2 * Rank.r)) w)) (j : GLv (Fin (2 * Rank.r)) w →* UUa E)
    (A : GLv (Fin (2 * Rank.r)) w → Matrix (Fin d) (Fin d) Λ)
    (hZ : ActsByMatrixKernel 𝓜 ev t (∑ x ∈ s, Finsupp.single (j x) (A x))) :
    KerOp 𝓜 ev t (∑ x ∈ s, Finsupp.single (j x) (matrixActionEnd (M' := N) (A x))) := by
  intro x g
  rw [hZ x g, ← Finsupp.sum_finsetSum_index (h := fun h (A : Module.End Λ (Fin d → N)) => A (ev x (g * h)))
      (fun _ => LinearMap.zero_apply _) (fun _ _ _ => LinearMap.add_apply _ _ _),
      ← Finsupp.sum_finsetSum_index (h := fun h (B : Matrix (Fin d) (Fin d) Λ) => matrixActionEnd (M' := N) B (ev x (g * h)))
      (fun _ => IntegralMatrixOperators.matrixActionEnd_zero (Λ := Λ) _) (fun _ B C => IntegralMatrixOperators.matrixActionEnd_add B C _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finsupp.sum_single_index (h := fun h (B : Module.End Λ (Fin d → N)) => B (ev x (g * h))) (LinearMap.zero_apply _),
    Finsupp.sum_single_index (h := fun h (B : Matrix (Fin d) (Fin d) Λ) => matrixActionEnd (M' := N) B (ev x (g * h))) (IntegralMatrixOperators.matrixActionEnd_zero (Λ := Λ) _)]
end InducedModuleKernel
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
open Classicality (IwahoriHeckeIdentityData scQ cfT offDiagonalThetaProduct ApH scaledHeckeEigenvalues)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace InducedPolynomialModule
open IwahoriHyperspecialStatements HyperspecialHeckeStatements HyperspecialModuleStatements VectorRepresentationStatements
variable [Rank]
theorem inducedPolynomialModule_holds : InducedHyperspecialModule := by
  intro N₁ E _ _ p _ S₀ S J ℓ x1 x2 x3 x4 x5 ι v w₀ l d k W E' M' T _ _ _ _ _ W₀ κ' κ 𝓜 ev s z ξ a eK r h h' e c c' y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 h8 h9 M'K i1 i2 W₀K κ'K κK k1 k2 k2' k3 kt
  classical
  set R : Finset (Pl E) := S₀.filter (fun w => w ≠ v ∧ w ≠ cP v) with hRdef
  have hR : ∀ w, cP w ∈ R ↔ w ∈ R := fun w => by
    have q1 : cP w = v ↔ w = cP v := ⟨fun q => by rw [← q, UnitaryLift.conjPlace_conjPlace₆], fun q => by rw [q, UnitaryLift.conjPlace_conjPlace₆]⟩
    have q2 : cP w = cP v ↔ w = v := ⟨fun q => by rw [← UnitaryLift.conjPlace_conjPlace₆ w, q, UnitaryLift.conjPlace_conjPlace₆], fun q => by rw [q]⟩
    simp only [hRdef, Finset.mem_filter, x4.cj, ne_eq, q1, q2]
    tauto
  obtain ⟨ee, he, hee1, hee2, -⟩ := UnitaryCusps.UnitarySymmetricSpace₂.unitarySPartExists_holds₂ E R hR
  have hvR : v ∉ R := fun q => (Finset.mem_filter.1 q).2.1 rfl
  have hOld : ∀ x : UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ, ∃ t, OpV (Λ := LocalLiftingRing.OE E') W 𝓜 ev (plK v x) (heckeOperatorFamily₂ v c a x) t := by
    rintro (y | i)
    · exact ⟨s y, y22 y⟩
    · exact ⟨z i, y23 i⟩
  choose t hq1 hq2 j hj A hA hK using hOld
  have hne : ∀ x : UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ, ∀ w ∈ R, w ≠ plK v x ∧ w ≠ cP (plK v x) := by
    rintro (y | i) w hw
    · obtain ⟨hw0, -, -⟩ := Finset.mem_filter.1 hw
      have hy : y.1.1 ∉ S := y.1.2.1
      refine ⟨fun q => hy ?_, fun q => hy (x4.sub ?_)⟩
      · have q' : w = y.1.1 := q
        exact q' ▸ x4.sub hw0
      · have q' : w = cP y.1.1 := q
        rw [← x4.cj, ← q']; exact hw0
    · exact (Finset.mem_filter.1 hw).2
  let A' : ∀ x, GLv (Fin (2 * Rank.r)) (plK v x) → Matrix (Fin d) (Fin d) (Ol p) := fun x g =>
    (A x g).map (algebraMap (LocalLiftingRing.OE E') (Ol p))
  have hA' : ∀ x, ∀ g ∈ (heckeOperatorFamily₂ v c a x).coeff.support, (A' x g).map (toQ (p := p)) = (heckeOperatorFamily₂ v c a x).coeff g • W (unitaryLocalComponent v (j x g)) :=
    fun x g hg => by
      rw [← hA x g hg]
      ext; rfl
  let Z : UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ → UUa E →₀ Matrix (Fin d) (Fin d) (Ol p) := fun x =>
    ∑ g ∈ (heckeOperatorFamily₂ v c a x).coeff.support, Finsupp.single (j x g) (A' x g)
  obtain ⟨𝓜K, evK, hM⟩ := ModelExistence.modelExistence_holds (Ol p) (Ql p) (UUq E) (UUa E) M'K (UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) d
    (algebraMap (Ol p) (Ql p)) (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ (lvK J v)) ee (W.comp (unitaryLocalComponent v)) W₀K κ'K
    (fun x => MonoidAlgebra.mapDomain (j x) (heckeOperatorFamily₂ v c a x)) Z Subtype.val_injective hee1 hee2
    (fun g hg => (CongruenceLevelGeometry.mem_prod _).2 fun w => by
      rw [he]
      split_ifs
      · exact (CongruenceLevelGeometry.mem_prod _).1 hg w
      · exact one_mem _)
    (fun g => by rw [MonoidHom.comp_apply, he, if_neg hvR, map_one])
    (fun u => k1 u)
    (fun u hu => k2' u fun w hw q1 q2 => by
      have := he u.1 w
      rw [hu, map_one, if_pos (Finset.mem_filter.2 ⟨hw, q1, q2⟩)] at this
      exact this.symm)
    (fun x g hg => by
      obtain ⟨b, rfl⟩ := HeckeSupportLevel.support_mapDomain_subset_range (j x) _ g hg
      refine SplitPairComponents.adelicUnitary_ext₂ fun w => ?_
      rw [he, map_one]
      split_ifs with hw
      · exact (hj x).other _ _ (hne x w hw).1 (hne x w hw).2
      · rfl)
    (fun x => (h9 x _ (hj x)).1) (fun x x' => (h9 x _ (hj x)).2 x' _ (hj x'))
    (fun x g => InducedModuleKernel.cond W (heckeOperatorFamily₂ v c a x) (hj x) (A' x) (hA' x) g)
  have hκ : κK = vectorTensorRep W₀K κ'K := MonoidHom.ext fun u => LinearMap.ext fun y => k3 u y
  have hop : ∀ x, OpV (Λ := Ol p) W 𝓜K evK (plK v x) (heckeOperatorFamily₂ v c a x) (MvPolynomial.X x) := fun x =>
    ⟨hq1 x, hq2 x, j x, hj x, A' x, hA' x, InducedModuleKernel.kern 𝓜K evK _ _ (j x) (A' x) (hM.ops x)⟩
  refine ⟨𝓜K, evK, hκ ▸ hM.ind, fun w hw i hi1 hi2 => ?_, hop⟩
  have hc : cP w ≠ w := splitC_ne E ℓ x1 x3 w hw
  let y : UnitaryTraceFormula.Ix (2 * Rank.r) S := (⟨w, y12 w hw, hc⟩, ⟨i, by omega⟩)
  have ht : MvPolynomial.rename Sum.inl (WeightedShifting.tu p (2 * Rank.r) S w i) = (MvPolynomial.X (Sum.inl y : UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) : MvPolynomial _ (Ol p)) := by
    have hi0 : i ≠ 0 := by omega
    have hh : w ∉ S ∧ cP w ≠ w ∧ i ≤ 2 * Rank.r := ⟨y12 w hw, hc, hi2⟩
    simp only [WeightedShifting.tu, hi0, if_false, dif_pos hh, MvPolynomial.rename_X]
    rfl
  rw [ht]
  exact hop (Sum.inl y)
end InducedPolynomialModule
end AutomorphicCohomology
end
end
section

open CategoryTheory

noncomputable section
namespace AutomorphicCohomology
namespace DimensionShiftLower

theorem shiftLo {k G : Type} [CommRing k] [Group G] (c : k) (D : ℕ) (𝒦 : Rep.{0} k G → Prop)
    (h : ∀ M, 𝒦 M → ∃ (V Q₀ : Rep.{0} k G) (f : M ⟶ V) (g : V ⟶ Q₀) (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact ∧
      𝒦 Q₀ ∧ ∀ j ≤ D, ∀ x : groupCohomology V j, c • x = 0) :
    ∀ j ≤ D, ∀ M, 𝒦 M → ∀ x : groupCohomology M j, c ^ (j + 1) • x = 0 := by
  intro j
  induction j with
  | zero =>
    intro _ M hM x
    obtain ⟨V, Q₀, f, g, w, hX, hC, hlo⟩ := h M hM
    haveI : Mono f := hX.mono_f
    have hinj : Function.Injective (groupCohomology.map (MonoidHom.id G) f 0).hom :=
      (ModuleCat.mono_iff_injective _).1 inferInstance
    apply hinj
    rw [map_smul, map_zero, zero_add, pow_one]
    exact hlo 0 (Nat.zero_le _) _
  | succ j ih =>
    intro hj M hM x
    obtain ⟨V, Q₀, f, g, w, hX, hC, hlo⟩ := h M hM
    have hE := (groupCohomology.mapShortComplex₁_exact hX (i := j) (j := j + 1) rfl)
    rw [ShortComplex.moduleCat_exact_iff] at hE
    let F : groupCohomology Q₀ j →ₗ[k] groupCohomology M (j + 1) :=
      (groupCohomology.mapShortComplex₁ hX (i := j) (j := j + 1) rfl).f.hom
    let Gm : groupCohomology M (j + 1) →ₗ[k] groupCohomology V (j + 1) :=
      (groupCohomology.mapShortComplex₁ hX (i := j) (j := j + 1) rfl).g.hom
    have hE' : ∀ y, Gm y = 0 → ∃ z, F z = y := hE
    have h0 : Gm (c • x) = 0 := by rw [map_smul]; exact hlo (j + 1) hj _
    obtain ⟨z, hz⟩ := hE' _ h0
    rw [pow_succ, mul_smul, ← hz, ← map_smul, ih (by omega) Q₀ hC z, map_zero]

end DimensionShiftLower
end AutomorphicCohomology
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open NormFunctor (LvJ levelAwayFromPrime opS IsHyperspecialOutsideLevel IwahoriPowerSubgroupPi piQ diamondElementPi)
open Classicality Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace AnnihilationScalarChange
def AnnihilatesAfterScalarChange : Prop := ∀ m q D : ℕ, ∃ N₁ : ℕ, ForallGLData fun L _ _ m' l q' h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => m' = m → q' = q →
  Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1 ≤ D → ∀ (E : Cf l) [Algebra (OE E) A] (Sn : ℕ → Finset (Pl L)) (e : ∀ n, WeightedShifting.IxG m' (Sn n) → 𝒬.I n),
  FiniteDimensional ℚ_[l] E → (∀ n x, ix n (e n x) = (x.1.1, x.2.1.val, x.2.2)) → (∀ n, S ⊆ Sn n ∧ ∀ i, Λ.w n i ∈ Sn n) →
  ∀ a : FiniteCoefficientModule A P.Δ, ∃ (k₀ : ℕ) (mm₀ : Pl L → ℕ), ∀ n, (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥ → ∀ k ≥ k₀, ∀ mm : Pl L → ℕ,
    (∀ w ∈ S, mm₀ w ≤ mm w) → (∀ i, 1 ≤ mm (Λ.w n i)) → ∀ (Ac : (WeightedShifting.hyperspecialAwayLevel l m' (Sn n)).Act (WeightedShifting.HeckeRingGLAwayS l m' (Sn n))), WeightedShifting.IsSphG l Ac →
    ∀ t : MvPolynomial (WeightedShifting.IxG m' (Sn n)) (OE E), (∀ s : Finset ℕ, s.Nonempty → (∀ j ∈ s, 0 < j ∧ j < m') → ∀ j ≤ D,
      t.map (WeightedShifting.integersInclusion E) ∈ Module.annihilator (WeightedShifting.HeckeRingGLAwayS l m' (Sn n)) (WeightedShifting.HeckeCohomologyGL l Ac (WeightedShifting.cong m' (Sn n) mm ⊓ AutomorphicCohomology.standardParabolic L m' s) k j)) →
    ∀ s : Finset ℕ, s.Nonempty → (∀ j ∈ s, 0 < j ∧ j < m') →
    ∃ (k' : Type) (_ : CommRing k') (f : k' →+* MvPolynomial σ (𝒬.R J n)) (c₀ : k') (𝒦 : Rep.{0} k' (AutomorphicCohomology.standardParabolic L m' s) → Prop),
      f c₀ = C (algebraMap (𝒬.T J n) (𝒬.R J n) (eval₂ (C.comp ((Ideal.Quotient.mk _).comp (algebraMap (OE E) A)))
        (fun x => X (e n x)) t ^ N₁)) ∧
      (∃ (M₀ : Rep.{0} k' (AutomorphicCohomology.standardParabolic L m' s)) (ε : M₀.V ≃+ (Rep.res (AutomorphicCohomology.standardParabolic L m' s).subtype (indRep P (Pk.𝒞.F n) a)).V),
        (∀ g v, ε (M₀.ρ g v) = (Rep.res (AutomorphicCohomology.standardParabolic L m' s).subtype (indRep P (Pk.𝒞.F n) a)).ρ g (ε v)) ∧
        (∀ r v, ε (r • v) = f r • ε v) ∧ 𝒦 M₀) ∧
      ∀ M, 𝒦 M → ∃ (V Q₀ : Rep.{0} k' (AutomorphicCohomology.standardParabolic L m' s)) (φ : M ⟶ V) (ψ : V ⟶ Q₀) (w : φ ≫ ψ = 0),
        (ShortComplex.mk φ ψ w).ShortExact ∧ 𝒦 Q₀ ∧ ∀ j ≤ D, ∀ x : groupCohomology V j, c₀ • x = 0
theorem killC_of_annihilatesAfterScalarChange (hK : AnnihilatesAfterScalarChange) : ClassKillingTop.HeckePowerAnnihilatesCohomology := by
  intro m q D
  obtain ⟨N₁, hK⟩ := hK m q D
  refine ⟨N₁ * (D + 1), ?_⟩
  intro L _ _ m' l q' h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp h1 h2 h3 h4 h5 h6 hm hq hD E _ Sn e hE he hS a
  obtain ⟨k₀, mm₀, H⟩ := hK L m' l q' h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp h1 h2 h3 h4 h5 h6 hm hq hD E Sn e hE he hS a
  refine ⟨k₀, mm₀, fun n hn k hk mm hmm hmw Ac hAc t ht s hs hs' j hj x => ?_⟩
  obtain ⟨k', _, f, c₀, 𝒦, hf, ⟨M₀, ε, hρ, hsm, h𝒦⟩, hcl⟩ := H n hn k hk mm hmm hmw Ac hAc t ht s hs hs'
  obtain ⟨Eq, hEq⟩ := CohomologyRestrictScalars.cohomologyRestrictScalars_holds k' _ _ f M₀ _ ε hρ hsm j
  have hy := DimensionShiftLower.shiftLo c₀ D 𝒦 hcl j hj M₀ h𝒦 (Eq.symm x)
  have key : (C (algebraMap (𝒬.T J n) (𝒬.R J n) (eval₂ (C.comp ((Ideal.Quotient.mk _).comp (algebraMap (OE E) A)))
      (fun x => X (e n x)) t ^ (N₁ * (D + 1)))) : MvPolynomial σ (𝒬.R J n)) = f (c₀ ^ (D + 1)) := by
    rw [map_pow f, hf]; simp only [map_pow, ← pow_mul]
  rw [key, ← Eq.apply_symm_apply x, ← hEq, show D + 1 = (D - j) + (j + 1) by omega, pow_add, mul_smul, hy, smul_zero, map_zero]
end AnnihilationScalarChange
end AutomorphicCohomology
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open NormFunctor (LvJ levelAwayFromPrime opS IsHyperspecialOutsideLevel IwahoriPowerSubgroupPi piQ diamondElementPi)
open Classicality Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace LevelAnnihilationClasses
def kmm {L : Fld} [NumberField L] (m : ℕ) (Sn : Finset (Pl L)) (mm : Pl L → ℕ) : Subgroup (GLa L m) :=
  prodGL fun w => if w ∈ Sn then UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m (mm w) else SymplecticTransfer.IntegralGLSubgroup w (Fin m)
abbrev SphericalOperatorRing {L : Fld} [NumberField L] [IsCMField L] (m : ℕ) (Sn : Finset (Pl L)) {l : ℕ} [Fact l.Prime] (E : Cf l) : Type :=
  MvPolynomial (WeightedShifting.IxG m Sn) (OE E)
def IsDblA {L : Fld} [NumberField L] [IsCMField L] {m : ℕ} {Sn : Finset (Pl L)} {l : ℕ} [Fact l.Prime] {E : Cf l} {K : Subgroup (GLa L m)}
    (a' : (Level.triv (OE E) K).Act (SphericalOperatorRing m Sn E)) : Prop :=
  ∀ x : WeightedShifting.IxG m Sn, a'.op (X x) - dbl (OE E) (localToAdelicGL x.1.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin m))
    (if x.2.2 then UnitaryTraceFormula.tk x.1.1 m x.2.1 else (UnitaryTraceFormula.tk x.1.1 m x.2.1)⁻¹) ∈ (Level.triv (OE E) K).ideal
abbrev ParabolicLevelFunctions {L : Fld} [NumberField L] [IsCMField L] {m : ℕ} {Sn : Finset (Pl L)} {mm : Pl L → ℕ} {l : ℕ} [Fact l.Prime] {E : Cf l}
    (a' : (Level.triv (OE E) (kmm m Sn mm)).Act (SphericalOperatorRing m Sn E)) (s : Finset ℕ) (N : Type) [AddCommGroup N] [Module (OE E) N] :
    Rep.{0} (SphericalOperatorRing m Sn E) (AutomorphicCohomology.standardParabolic L m s) :=
  coefficientModule a' (1 : Representation (OE E) (AutomorphicCohomology.standardParabolic L m s) N) ((rationalToAdelicGL₅ L m).comp (AutomorphicCohomology.standardParabolic L m s).subtype)
def fK {L : Fld} [NumberField L] [IsCMField L] {l q m : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {ℋ : Type} [Group ℋ]
    (𝒬 : GlobalLevelData Λ m ℋ) {A : Type} [CommRing A] (J : Ideal A) (σ : Type) (E : Cf l) [Algebra (OE E) A] (Sn : Finset (Pl L)) (n : ℕ)
    (e : WeightedShifting.IxG m Sn → 𝒬.I n) : SphericalOperatorRing m Sn E →+* MvPolynomial σ (𝒬.R J n) :=
  C.comp ((algebraMap (𝒬.T J n) (𝒬.R J n)).comp (eval₂Hom (C.comp ((Ideal.Quotient.mk _).comp (algebraMap (OE E) A))) fun x => X (e x)))
def SphericalHeckeOverIntegers : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (m l : ℕ) [Fact l.Prime] (E : Cf l) (Sn : Finset (Pl L)) (mm : Pl L → ℕ),
  0 < m → ∃ a' : (Level.triv (OE E) (kmm m Sn mm)).Act (SphericalOperatorRing m Sn E), IsDblA a'
def VKill : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (m l : ℕ) [Fact l.Prime] (E : Cf l) (Sn : Finset (Pl L)) (mm : Pl L → ℕ)
  (s : Finset ℕ) (D k : ℕ), 0 < m → FiniteDimensional ℚ_[l] E → (∀ j ∈ s, 0 < j ∧ j < m) →
  ∀ Ac : (WeightedShifting.hyperspecialAwayLevel l m Sn).Act (WeightedShifting.HeckeRingGLAwayS l m Sn), WeightedShifting.IsSphG l Ac →
  ∀ a' : (Level.triv (OE E) (kmm m Sn mm)).Act (SphericalOperatorRing m Sn E), IsDblA a' →
  ∀ t : SphericalOperatorRing m Sn E, (∀ j ≤ D, t.map (WeightedShifting.integersInclusion E) ∈ Module.annihilator (WeightedShifting.HeckeRingGLAwayS l m Sn) (WeightedShifting.HeckeCohomologyGL l Ac (WeightedShifting.cong m Sn mm ⊓ AutomorphicCohomology.standardParabolic L m s) k j)) →
  ∀ (N : Type) [AddCommGroup N] [Module (OE E) N], (∀ v : N, (l : OE E) ^ k • v = 0) →
  ∀ j ≤ D, ∀ x : groupCohomology (ParabolicLevelFunctions a' s N) j, t ^ (D + 1) • x = 0
def ClsV : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp =>
  ∀ (E : Cf l) [Algebra (OE E) A] (Sn : ℕ → Finset (Pl L)) (e : ∀ n, WeightedShifting.IxG m (Sn n) → 𝒬.I n),
  FiniteDimensional ℚ_[l] E → (∀ n x, ix n (e n x) = (x.1.1, x.2.1.val, x.2.2)) → (∀ n, S ⊆ Sn n ∧ ∀ i, Λ.w n i ∈ Sn n) →
  ∀ a : FiniteCoefficientModule A P.Δ, ∃ (k₀ : ℕ) (mm₀ : Pl L → ℕ), ∀ n, (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥ → ∀ mm : Pl L → ℕ,
    (∀ w ∈ S, mm₀ w ≤ mm w) → (∀ i, 1 ≤ mm (Λ.w n i)) →
    ∀ a' : (Level.triv (OE E) (kmm m (Sn n) mm)).Act (SphericalOperatorRing m (Sn n) E), IsDblA a' →
    ∀ s : Finset ℕ, s.Nonempty → (∀ j ∈ s, 0 < j ∧ j < m) →
    ∃ 𝒦 : Rep.{0} (SphericalOperatorRing m (Sn n) E) (AutomorphicCohomology.standardParabolic L m s) → Prop,
      (∃ (M₀ : Rep.{0} (SphericalOperatorRing m (Sn n) E) (AutomorphicCohomology.standardParabolic L m s)) (ε : M₀.V ≃+ (Rep.res (AutomorphicCohomology.standardParabolic L m s).subtype (indRep P (Pk.𝒞.F n) a)).V),
        (∀ g v, ε (M₀.ρ g v) = (Rep.res (AutomorphicCohomology.standardParabolic L m s).subtype (indRep P (Pk.𝒞.F n) a)).ρ g (ε v)) ∧
        (∀ r v, ε (r • v) = fK 𝒬 J σ E (Sn n) n (e n) r • ε v) ∧ 𝒦 M₀) ∧
      ∀ M, 𝒦 M → ∃ (N : Type) (_ : AddCommGroup N) (_ : Module (OE E) N) (Q₀ : Rep.{0} (SphericalOperatorRing m (Sn n) E) (AutomorphicCohomology.standardParabolic L m s))
        (φ : M ⟶ ParabolicLevelFunctions a' s N) (ψ : ParabolicLevelFunctions a' s N ⟶ Q₀) (w : φ ≫ ψ = 0),
        (∀ v : N, (l : OE E) ^ k₀ • v = 0) ∧ (ShortComplex.mk φ ψ w).ShortExact ∧ 𝒦 Q₀
end LevelAnnihilationClasses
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
noncomputable section
namespace AutomorphicCohomology
namespace IwasawaOrbitShapiro
open LevelAnnihilationClasses
def kS {L : Fld} [NumberField L] (m : ℕ) (Sn : Finset (Pl L)) : Subgroup (GLa L m) :=
  prodGL fun w => if w ∈ Sn then ⊤ else SymplecticTransfer.IntegralGLSubgroup w (Fin m)
abbrev LevelFunctionModule {L : Fld} [NumberField L] [IsCMField L] {m : ℕ} {Sn : Finset (Pl L)} {l : ℕ} [Fact l.Prime] {E : Cf l}
    (a : (Level.triv (OE E) (kS m Sn)).Act (SphericalOperatorRing m Sn E)) (Γ : Subgroup (GLq L m)) (N : Type) [AddCommGroup N] [Module (OE E) N] :
    Rep.{0} (SphericalOperatorRing m Sn E) Γ :=
  coefficientModule a (1 : Representation (OE E) Γ N) ((rationalToAdelicGL₅ L m).comp Γ.subtype)
def SphK : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (m l : ℕ) [Fact l.Prime] (E : Cf l) (Sn : Finset (Pl L))
  (J : ∀ w : Pl L, Subgroup (GL (Fin m) (Fv L w))), (∀ w ∉ Sn, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin m)) →
  ∃ a : (Level.triv (OE E) (prodGL J)).Act (SphericalOperatorRing m Sn E), IsDblA a
def HKill : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (m l : ℕ) [Fact l.Prime] (E : Cf l) (Sn : Finset (Pl L))
  (Γ : Subgroup (GLq L m)) (D k : ℕ), 0 < m → FiniteDimensional ℚ_[l] E →
  ∀ Ac : (WeightedShifting.hyperspecialAwayLevel l m Sn).Act (WeightedShifting.HeckeRingGLAwayS l m Sn), WeightedShifting.IsSphG l Ac →
  ∀ a : (Level.triv (OE E) (kS m Sn)).Act (SphericalOperatorRing m Sn E), IsDblA a →
  ∀ t : SphericalOperatorRing m Sn E, (∀ j ≤ D, t.map (WeightedShifting.integersInclusion E) ∈ Module.annihilator (WeightedShifting.HeckeRingGLAwayS l m Sn) (WeightedShifting.HeckeCohomologyGL l Ac Γ k j)) →
  ∀ (N : Type) [AddCommGroup N] [Module (OE E) N], (∀ v : N, (l : OE E) ^ k • v = 0) →
  ∀ j ≤ D, ∀ x : groupCohomology (LevelFunctionModule a Γ N) j, t ^ (j + 1) • x = 0
def AdelicIwasawaApproximation : Prop := ∀ (L : Fld) [NumberField L] (m : ℕ) (s : Finset ℕ) (Sn : Finset (Pl L)) (g : GLa L m), 0 < m →
  ∃ γ ∈ AutomorphicCohomology.standardParabolic L m s, ∀ w ∈ Sn, localComponentGL w ((rationalToAdelicGL₅ L m γ)⁻¹ * g) ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m)
def OrbSh : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (m l : ℕ) [Fact l.Prime] (E : Cf l) (Sn : Finset (Pl L))
  (mm : Pl L → ℕ) (s : Finset ℕ), 0 < m → AdelicIwasawaApproximation →
  ∀ a' : (Level.triv (OE E) (kmm m Sn mm)).Act (SphericalOperatorRing m Sn E), IsDblA a' →
  ∀ a : (Level.triv (OE E) (kS m Sn)).Act (SphericalOperatorRing m Sn E), IsDblA a →
  ∀ (N : Type) [AddCommGroup N] [Module (OE E) N] (j : ℕ), ∃ (I : Type) (F : groupCohomology (ParabolicLevelFunctions a' s N) j →+
    (I → groupCohomology (LevelFunctionModule a (WeightedShifting.cong m Sn mm ⊓ AutomorphicCohomology.standardParabolic L m s) N) j)), Function.Injective F ∧ ∀ (r : SphericalOperatorRing m Sn E) x, F (r • x) = r • F x
end IwasawaOrbitShapiro
end AutomorphicCohomology
end
end
section

open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL dbl)
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace SphericalHeckeIntegral
open SphericalOperatorsAllLevels (cmp_loc cmp_loc_ne loc_comm mem_prod loc_mem fac ideal_hecke comm_congr level_eq orb_fin mapDomain_mul_comm₂ tk_apply_eq_zero_of_ne₂)
variable {E : Fld} [NumberField E] [IsCMField E] {N : ℕ}

theorem dbl_eq_mapDomain_dbl_id (S : Type) [CommRing S] {G H : Type} [Group G] [Group H] (j : H →* G) (K : Subgroup H) (δ : H)
    (hf : (MulAction.orbit K (δ : H ⧸ K)).Finite) :
    dbl S j K δ = MonoidAlgebra.mapDomain j (dbl S (MonoidHom.id H) K δ) := by
  rw [dbl, dbl, finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf]
  have := map_sum (MonoidAlgebra.mapDomainRingHom S j) (fun h : H ⧸ K => MonoidAlgebra.single ((MonoidHom.id H) h.out) (1 : S)) hf.toFinset
  refine Eq.trans ?_ this.symm
  refine Finset.sum_congr rfl fun h _ => ?_
  show _ = MonoidAlgebra.mapDomain j _
  simp [MonoidAlgebra.mapDomain_single]

theorem placeS (S : Type) [CommRing S] (L : Level S (GLa E N)) (v : Pl E)
    (hf : ∀ x ∈ L.K, ∃ k, localToAdelicGL v k ∈ L.K ∧ ∀ h, Commute (x * (localToAdelicGL v k)⁻¹) (localToAdelicGL v h))
    (hres : L.res (localToAdelicGL v) = Level.triv S (SymplecticTransfer.IntegralGLSubgroup v (Fin N))) (δ δ' : GL (Fin N) (Fv E v))
    (hd : ∀ i j, i ≠ j → δ.val i j = 0) (hd' : ∀ i j, i ≠ j → δ'.val i j = 0) :
    dbl S (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) δ ∈ L.hecke ∧
    dbl S (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) δ * dbl S (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) δ' -
      dbl S (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) δ' * dbl S (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) δ ∈ L.ideal := by
  obtain ⟨g1, g2, -⟩ := ArithmeticGroupCohomology.locGlob S _ _ L (localToAdelicGL v) hf
  rw [hres] at g1 g2
  set Lk : Level S (GL (Fin N) (Fv E v)) := Level.triv S (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) with hLk
  have hl : ArithmeticGroupCohomology.IsLocLev Lk (fun _ _ => 0) := Or.inl ⟨ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm, rfl⟩
  have dm : ∀ t : GL (Fin N) (Fv E v), (∀ i j, i ≠ j → t.val i j = 0) → ArithmeticGroupCohomology.IsDom Lk t := fun t ht =>
    ⟨ht, Or.inl ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm⟩
  obtain ⟨f1, m1, c1, -, -, k1⟩ := ArithmeticGroupCohomology.locComm E v N S Lk _ hl δ δ' (dm _ hd) (dm _ hd')
  obtain ⟨f2, m2, -, -, -, k2⟩ := ArithmeticGroupCohomology.locComm E v N S Lk _ hl δ' δ (dm _ hd') (dm _ hd)
  have e1 := k1 ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm rfl
  have e2 := k2 ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm rfl
  have o1 := orb_fin (N := N) v δ hd
  have o2 := orb_fin (N := N) v δ' hd'
  rw [dbl_eq_mapDomain_dbl_id S _ _ _ o1, dbl_eq_mapDomain_dbl_id S _ _ _ o2]
  have md : dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) δ ∈ Lk.hecke := by
    have := sub_mem m1 (ideal_hecke Lk e1)
    rwa [sub_sub_cancel] at this
  refine ⟨g2 _ md, ?_⟩
  have c := comm_congr Lk m1 m2 c1 e1 e2
  have : MonoidAlgebra.mapDomainRingHom S (localToAdelicGL v) _ ∈ L.ideal := g1 _ c
  rw [map_sub, map_mul, map_mul] at this
  exact this

theorem inv_diag {K : Type} [Field K] (δ : GL (Fin N) K) (hd : ∀ i j, i ≠ j → δ.val i j = 0) :
    ∀ i j, i ≠ j → (δ⁻¹).val i j = 0 := by
  have h1 : δ.val = Matrix.diagonal fun i => δ.val i i := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · rw [Matrix.diagonal_apply_ne _ h, hd i j h]
  intro i j hij
  rw [Matrix.coe_units_inv, h1, Matrix.inv_diagonal, Matrix.diagonal_apply_ne _ hij]

theorem res_triv_kmm_of_notMem (S : Type) [CommRing S] (m : ℕ) (Sn : Finset (Pl E)) (mm : Pl E → ℕ) {v : Pl E} (hv : v ∉ Sn) :
    (Level.triv S (LevelAnnihilationClasses.kmm m Sn mm)).res (localToAdelicGL v) = Level.triv S (SymplecticTransfer.IntegralGLSubgroup v (Fin m)) := by
  refine level_eq _ _ (Subgroup.ext fun x => ?_) fun k => rfl
  show localToAdelicGL v x ∈ LevelAnnihilationClasses.kmm m Sn mm ↔ _
  constructor
  · intro h
    have := mem_prod.1 h v
    rwa [cmp_loc, if_neg hv] at this
  · intro h
    exact loc_mem (by rw [if_neg hv]; exact h)
end SphericalHeckeIntegral
end AutomorphicCohomology

namespace AutomorphicCohomology
namespace SphericalHeckeIntegral
open SphericalOperatorsAllLevels (cmp_loc cmp_loc_ne loc_comm mem_prod loc_mem fac ideal_hecke comm_congr level_eq orb_fin mapDomain_mul_comm₂ tk_apply_eq_zero_of_ne₂)
theorem sphericalHeckeOverIntegers_holds : LevelAnnihilationClasses.SphericalHeckeOverIntegers := by
  intro L _ _ m l _ E Sn mm hm
  set Lv := Level.triv (OE E) (LevelAnnihilationClasses.kmm m Sn mm) with hLv
  let δ : WeightedShifting.IxG m Sn → ∀ v : Pl L, GL (Fin m) (Fv L v) := fun x v =>
    if x.2.2 then UnitaryTraceFormula.tk v m x.2.1 else (UnitaryTraceFormula.tk v m x.2.1)⁻¹
  have hdg : ∀ x v, ∀ i j, i ≠ j → (δ x v).val i j = 0 := by
    intro x v
    by_cases hb : x.2.2
    · simp only [δ, hb, if_true]; exact tk_apply_eq_zero_of_ne₂ _ _
    · simp only [δ, hb]; exact inv_diag _ (tk_apply_eq_zero_of_ne₂ _ _)
  have pl : ∀ v (hv : v ∉ Sn) (d d' : GL (Fin m) (Fv L v)), (∀ i j, i ≠ j → d.val i j = 0) → (∀ i j, i ≠ j → d'.val i j = 0) → _ :=
    fun v hv d d' hd hd' => placeS (OE E) Lv v (fac v) (res_triv_kmm_of_notMem _ m Sn mm hv) d d' hd hd'
  let o : WeightedShifting.IxG m Sn → MonoidAlgebra (OE E) (GLa L m) := fun x =>
    dbl (OE E) (localToAdelicGL x.1.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin m)) (δ x x.1.1)
  have mem : ∀ x, o x ∈ Lv.hecke := fun x => (pl x.1.1 x.1.2.1 _ _ (hdg x _) (hdg x _)).1
  have comm : ∀ x y, o x * o y - o y * o x ∈ Lv.ideal := fun x y => by
    by_cases e : x.1.1 = y.1.1
    · show dbl _ (localToAdelicGL x.1.1) _ (δ x x.1.1) * dbl _ (localToAdelicGL y.1.1) _ (δ y y.1.1) -
        dbl _ (localToAdelicGL y.1.1) _ (δ y y.1.1) * dbl _ (localToAdelicGL x.1.1) _ (δ x x.1.1) ∈ Lv.ideal
      have hdy : ∀ i j, i ≠ j → (δ y x.1.1).val i j = 0 := hdg y _
      rw [← e]
      exact (pl x.1.1 x.1.2.1 _ _ (hdg x _) hdy).2
    · show dbl _ (localToAdelicGL x.1.1) _ (δ x x.1.1) * dbl _ (localToAdelicGL y.1.1) _ (δ y y.1.1) -
        dbl _ (localToAdelicGL y.1.1) _ (δ y y.1.1) * dbl _ (localToAdelicGL x.1.1) _ (δ x x.1.1) ∈ Lv.ideal
      rw [dbl_eq_mapDomain_dbl_id _ _ _ _ (orb_fin x.1.1 _ (hdg x _)), dbl_eq_mapDomain_dbl_id _ _ _ _ (orb_fin y.1.1 _ (hdg y _)),
        mapDomain_mul_comm₂ _ _ (fun a b => loc_comm (Ne.symm e) a b), sub_self]
      exact zero_mem _
  obtain ⟨a, -, ha⟩ := (ArithmeticGroupCohomology.actMk (OE E) (GLa L m) _ Lv).1 o mem comm
  refine ⟨a, fun x => ?_⟩
  show a.op (X x) - o x ∈ Lv.ideal
  rw [ha x, sub_self]
  exact zero_mem _
end SphericalHeckeIntegral
end AutomorphicCohomology

end
end
section

open NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL dbl)
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace SphericalHeckeRestriction
open SphericalOperatorsAllLevels (cmp_loc cmp_loc_ne loc_comm mem_prod loc_mem fac ideal_hecke comm_congr level_eq orb_fin mapDomain_mul_comm₂ tk_apply_eq_zero_of_ne₂)
open SphericalHeckeIntegral (placeS dbl_eq_mapDomain_dbl_id inv_diag)
theorem res_J {E : Fld} [NumberField E] [IsCMField E] {m : ℕ} (S : Type) [CommRing S] {Sn : Finset (Pl E)}
    {J : ∀ w : Pl E, Subgroup (GL (Fin m) (Fv E w))} (hJ : ∀ w ∉ Sn, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin m)) {v : Pl E} (hv : v ∉ Sn) :
    (Level.triv S (prodGL J)).res (localToAdelicGL v) = Level.triv S (SymplecticTransfer.IntegralGLSubgroup v (Fin m)) := by
  refine level_eq _ _ (Subgroup.ext fun x => ?_) fun k => rfl
  show localToAdelicGL v x ∈ prodGL J ↔ _
  constructor
  · intro h
    have := mem_prod.1 h v
    rwa [cmp_loc, hJ v hv] at this
  · intro h
    exact loc_mem (by rw [hJ v hv]; exact h)
theorem sphK_holds : IwasawaOrbitShapiro.SphK := by
  intro L _ _ m l _ E Sn J hJ
  set Lv := Level.triv (OE E) (prodGL J) with hLv
  let δ : WeightedShifting.IxG m Sn → ∀ v : Pl L, GL (Fin m) (Fv L v) := fun x v =>
    if x.2.2 then UnitaryTraceFormula.tk v m x.2.1 else (UnitaryTraceFormula.tk v m x.2.1)⁻¹
  have hdg : ∀ x v, ∀ i j, i ≠ j → (δ x v).val i j = 0 := by
    intro x v
    by_cases hb : x.2.2
    · simp only [δ, hb, if_true]; exact tk_apply_eq_zero_of_ne₂ _ _
    · simp only [δ, hb]; exact inv_diag _ (tk_apply_eq_zero_of_ne₂ _ _)
  have pl : ∀ v (hv : v ∉ Sn) (d d' : GL (Fin m) (Fv L v)), (∀ i j, i ≠ j → d.val i j = 0) → (∀ i j, i ≠ j → d'.val i j = 0) → _ :=
    fun v hv d d' hd hd' => placeS (OE E) Lv v (fac v) (res_J _ hJ hv) d d' hd hd'
  let o : WeightedShifting.IxG m Sn → MonoidAlgebra (OE E) (GLa L m) := fun x =>
    dbl (OE E) (localToAdelicGL x.1.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin m)) (δ x x.1.1)
  have mem : ∀ x, o x ∈ Lv.hecke := fun x => (pl x.1.1 x.1.2.1 _ _ (hdg x _) (hdg x _)).1
  have comm : ∀ x y, o x * o y - o y * o x ∈ Lv.ideal := fun x y => by
    by_cases e : x.1.1 = y.1.1
    · show dbl _ (localToAdelicGL x.1.1) _ (δ x x.1.1) * dbl _ (localToAdelicGL y.1.1) _ (δ y y.1.1) -
        dbl _ (localToAdelicGL y.1.1) _ (δ y y.1.1) * dbl _ (localToAdelicGL x.1.1) _ (δ x x.1.1) ∈ Lv.ideal
      have hdy : ∀ i j, i ≠ j → (δ y x.1.1).val i j = 0 := hdg y _
      rw [← e]
      exact (pl x.1.1 x.1.2.1 _ _ (hdg x _) hdy).2
    · show dbl _ (localToAdelicGL x.1.1) _ (δ x x.1.1) * dbl _ (localToAdelicGL y.1.1) _ (δ y y.1.1) -
        dbl _ (localToAdelicGL y.1.1) _ (δ y y.1.1) * dbl _ (localToAdelicGL x.1.1) _ (δ x x.1.1) ∈ Lv.ideal
      rw [dbl_eq_mapDomain_dbl_id _ _ _ _ (orb_fin x.1.1 _ (hdg x _)), dbl_eq_mapDomain_dbl_id _ _ _ _ (orb_fin y.1.1 _ (hdg y _)),
        mapDomain_mul_comm₂ _ _ (fun a b => loc_comm (Ne.symm e) a b), sub_self]
      exact zero_mem _
  obtain ⟨a, -, ha⟩ := (ArithmeticGroupCohomology.actMk (OE E) (GLa L m) _ Lv).1 o mem comm
  refine ⟨a, fun x => ?_⟩
  show a.op (X x) - o x ∈ Lv.ideal
  rw [ha x, sub_self]
  exact zero_mem _

theorem vKill_of (hS : IwasawaOrbitShapiro.SphK) (hH : IwasawaOrbitShapiro.HKill) (hI : IwasawaOrbitShapiro.AdelicIwasawaApproximation) (hO : IwasawaOrbitShapiro.OrbSh) : LevelAnnihilationClasses.VKill := by
  intro L _ _ m l _ E Sn mm s D k hm hE hs Ac hAc a' ha' t ht N _ _ hN j hj x
  obtain ⟨a, ha⟩ := hS L m l E Sn (fun w => if w ∈ Sn then ⊤ else SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (fun w hw => if_neg hw)
  obtain ⟨I, F, hF, hFs⟩ := hO L m l E Sn mm s hm hI a' ha' a ha N j
  apply hF
  rw [hFs, map_zero]
  funext i
  rw [Pi.smul_apply, Pi.zero_apply, show D + 1 = (D - j) + (j + 1) by omega, pow_add, mul_smul,
    hH L m l E Sn _ D k hm hE Ac hAc a ha t ht N hN j hj (F x i), smul_zero]
end SphericalHeckeRestriction
end AutomorphicCohomology
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open Classicality Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace AnnihilationScalarChangeProof
open LevelAnnihilationClasses
theorem annihilatesAfterScalarChange_of (hS : SphericalHeckeOverIntegers) (hV : VKill) (hC : ClsV) : AnnihilationScalarChange.AnnihilatesAfterScalarChange := by
  intro m q D
  refine ⟨D + 1, ?_⟩
  intro L _ _ m' l q' h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp h1 h2 h3 h4 h5 h6 hm hq hD E _ Sn e hE he hS' a
  obtain ⟨k₀, mm₀, H⟩ := hC L m' l q' h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp h1 h2 h3 h4 h5 h6 E Sn e hE he hS' a
  refine ⟨k₀, mm₀, fun n hn k hk mm hmm hmw Ac hAc t ht s hs hs' => ?_⟩
  obtain ⟨a', ha'⟩ := hS L m' l E (Sn n) mm h1
  obtain ⟨𝒦, h0, hcl⟩ := H n hn mm hmm hmw a' ha' s hs hs'
  refine ⟨SphericalOperatorRing m' (Sn n) E, inferInstance, fK 𝒬 J σ E (Sn n) n (e n), t ^ (D + 1), 𝒦, ?_, h0, ?_⟩
  · simp only [fK, RingHom.comp_apply, map_pow, coe_eval₂Hom]
  · intro M hM
    obtain ⟨N, _, _, Q₀, φ, ψ, w, hN, hex, hQ⟩ := hcl M hM
    refine ⟨_, Q₀, φ, ψ, w, hex, hQ, fun j hj x => hV L m' l E (Sn n) mm s D k h1 hE hs' Ac hAc a' ha' t (ht s hs hs') N
      (fun v => ?_) j hj x⟩
    rw [show k = (k - k₀) + k₀ by omega, pow_add, mul_smul, hN, smul_zero]
end AnnihilationScalarChangeProof
end AutomorphicCohomology
end
end
section

open NumberField Matrix Filter
open AdelicSymplecticBasics (Pl Fv toV)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)

set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace UpperTriangularParabolic

theorem upper_inv {R : Type} [CommRing R] {m : ℕ} (g : GL (Fin m) R) (hg : g.val.BlockTriangular id) :
    (g⁻¹).val.BlockTriangular id := by
  have : Invertible g.val := ⟨(g⁻¹).val, g.inv_mul, g.mul_inv⟩
  rw [Matrix.coe_units_inv]
  exact Matrix.blockTriangular_inv_of_blockTriangular hg

theorem blockTriangular_decide_le_of_blockTriangular_id {R : Type} [CommRing R] {m : ℕ} {M : Matrix (Fin m) (Fin m) R} (hM : M.BlockTriangular id) (j : ℕ) :
    M.BlockTriangular (fun x : Fin m => decide (j ≤ x.val)) := fun a b hab => by
  have key : decide (j ≤ b.val) = false ∧ decide (j ≤ a.val) = true := by
    change decide (j ≤ b.val) < decide (j ≤ a.val) at hab
    revert hab; cases decide (j ≤ b.val) <;> cases decide (j ≤ a.val) <;> decide
  simp only [decide_eq_false_iff_not, decide_eq_true_eq] at key
  obtain ⟨hb, ha⟩ := key
  exact hM (show b < a from Fin.lt_def.2 (by omega))

theorem mem_parS_of_blockTriangular {R : Type} [CommRing R] {m : ℕ} (g : GL (Fin m) R) (hg : g.val.BlockTriangular id)
    (s : Finset ℕ) : g ∈ AutomorphicCohomology.standardParabolic R m s :=
  Subgroup.mem_iInf.2 fun j => Subgroup.mem_iInf.2 fun _ => ⟨blockTriangular_decide_le_of_blockTriangular_id hg j, blockTriangular_decide_le_of_blockTriangular_id (upper_inv g hg) j⟩

end UpperTriangularParabolic
end AutomorphicCohomology
end
end
section

open NumberField Matrix Filter
open AdelicSymplecticBasics (Pl Fv toV)

noncomputable section
namespace AutomorphicCohomology
namespace LocalCompactSubgroup

variable {F : Type} [Field F] [NumberField F] {w : Pl F} {m : ℕ}

theorem norm_one_add {x : Fv F w} (hx : ‖x‖ ≤ 1 / 2) : ‖1 + x‖ = 1 := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; intro h; linarith), norm_one]
  exact max_eq_left (by linarith)

theorem local_K (b : GL (Fin m) (Fv F w)) (hb : b.val.BlockTriangular id) {C : ℝ} (hC1 : 1 ≤ C)
    (hC : ∀ i k, ‖(b⁻¹).val i k‖ ≤ C) (G : Matrix (Fin m) (Fin m) (Fv F w)) (hG : G.BlockTriangular id)
    (hε : ∀ k j, ‖G k j - b.val k j‖ ≤ 1 / (2 * C)) :
    SymplecticTransfer.IsIntegralMatrix₃ w ((b⁻¹).val * G) ∧ ‖((b⁻¹).val * G).det‖ = 1 := by
  have hC0 : C ≠ 0 := (lt_of_lt_of_le one_pos hC1).ne'
  have hX : (b⁻¹).val * G = 1 + (b⁻¹).val * (G - b.val) := by
    rw [Matrix.mul_sub, Units.inv_mul]; abel
  have hE : ∀ i j, ‖((b⁻¹).val * (G - b.val)) i j‖ ≤ 1 / 2 := fun i j => by
    rw [Matrix.mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by norm_num) fun k _ => ?_
    rw [norm_mul, Matrix.sub_apply]
    calc ‖(b⁻¹).val i k‖ * ‖G k j - b.val k j‖ ≤ C * (1 / (2 * C)) :=
          mul_le_mul (hC i k) (hε k j) (norm_nonneg _) (by linarith)
      _ = 1 / 2 := by field_simp
  refine ⟨?_, ?_⟩
  · rw [hX]; exact SymplecticTransfer.IsIntegralMatrix₃.one.add fun i j => (hE i j).trans (by norm_num)
  · have ht : ((b⁻¹).val * G).BlockTriangular id := (UpperTriangularParabolic.upper_inv b hb).mul hG
    rw [Matrix.det_of_upperTriangular ht, norm_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [hX, Matrix.add_apply, Matrix.one_apply_eq]
    exact norm_one_add (hE i i)

end LocalCompactSubgroup
end AutomorphicCohomology
end
end
section

open NumberField Matrix Filter
open AdelicSymplecticBasics (Pl Fv toV)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)

noncomputable section
namespace AutomorphicCohomology
namespace IwasawaWeakApproximation

variable {F : Type} [Field F] [NumberField F] {m : ℕ}

theorem iwasawa_borel_blockTriangular {w : Pl F} {u : GL (Fin m) (Fv F w)} (hu : SymplecticTransfer.UniT u) (μ : Fin m → ℤ) :
    (u * SymplecticTransfer.tμ m w μ).val.BlockTriangular id := by
  rw [Units.val_mul, SymplecticTransfer.tμ, SymplecticTransfer.diagonalGL_val]
  refine Matrix.BlockTriangular.mul (fun i j hij => ?_) (Matrix.blockTriangular_diagonal _)
  rw [hu i j hij.le, Matrix.one_apply_ne (show i ≠ j from ne_of_gt hij)]

theorem approx (Sn : Finset (Pl F)) (y : ∀ v : Pl F, Fv F v) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : F, ∀ v ∈ Sn, ‖toV v q - y v‖ ≤ ε := by
  classical
  obtain ⟨q, hq, -⟩ := SymplecticTransfer.IteratedFiniteDifferences.strong_approx (fun v => if v ∈ Sn then y v else 0)
    (by
      filter_upwards [Sn.finite_toSet.compl_mem_cofinite] with v hv
      rw [if_neg (show v ∉ Sn from hv), norm_zero]; exact zero_le_one) Sn hε
  exact ⟨q, fun v hv => by rw [norm_sub_rev]; simpa [hv] using hq v hv⟩

end IwasawaWeakApproximation

theorem adelicIwasawaApproximation_holds : IwasawaOrbitShapiro.AdelicIwasawaApproximation := by
  intro L _ m s Sn g hm
  classical
  choose u μ k hk hu e using fun w : Pl L => SymplecticTransfer.iwasawa_GL (localComponentGL w g)
  let b : ∀ w : Pl L, GL (Fin m) (Fv L w) := fun w => u w * SymplecticTransfer.tμ m w (μ w)
  have hb : ∀ w, (b w).val.BlockTriangular id := fun w => IwasawaWeakApproximation.iwasawa_borel_blockTriangular (hu w) (μ w)
  by_cases hS : Sn = ∅
  · exact ⟨1, one_mem _, fun w hw => by simp [hS] at hw⟩
  let C : ℝ := 1 + ∑ w ∈ Sn, ∑ i, ∑ j, ‖((b w)⁻¹).val i j‖
  have hC1 : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hC : ∀ w ∈ Sn, ∀ i j, ‖((b w)⁻¹).val i j‖ ≤ C := fun w hw i j => by
    have h1 := Finset.single_le_sum (f := fun j => ‖((b w)⁻¹).val i j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun i => ∑ j, ‖((b w)⁻¹).val i j‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    have h3 := Finset.single_le_sum (f := fun w => ∑ i, ∑ j, ‖((b w)⁻¹).val i j‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hw
    linarith
  have hε : (0 : ℝ) < 1 / (2 * C) := div_pos one_pos (by linarith)
  choose q hq using fun p : Fin m × Fin m => IwasawaWeakApproximation.approx Sn (fun w => (b w).val p.1 p.2) hε
  let Gm : Matrix (Fin m) (Fin m) L := Matrix.of fun i j => if i ≤ j then q (i, j) else 0
  have hGm : Gm.BlockTriangular id := fun i j hij => by
    show (if i ≤ j then q (i, j) else 0) = 0
    rw [if_neg (show ¬ i ≤ j from not_le.2 hij)]
  have hloc : ∀ w ∈ Sn, SymplecticTransfer.IsIntegralMatrix₃ w (((b w)⁻¹).val * Gm.map (toV w)) ∧
      ‖(((b w)⁻¹).val * Gm.map (toV w)).det‖ = 1 := fun w hw =>
    LocalCompactSubgroup.local_K (b w) (hb w) hC1 (hC w hw) _ (fun i j hij => by
      show toV w (if i ≤ j then q (i, j) else 0) = 0
      rw [if_neg (show ¬ i ≤ j from not_le.2 hij), map_zero]) fun i j => by
      by_cases h : i ≤ j
      · show ‖toV w (if i ≤ j then q (i, j) else 0) - _‖ ≤ _
        rw [if_pos h]; exact hq (i, j) w hw
      · have h0 : (b w).val i j = 0 := hb w (show j < i from not_le.1 h)
        show ‖toV w (if i ≤ j then q (i, j) else 0) - _‖ ≤ _
        rw [if_neg h, map_zero, h0, sub_zero, norm_zero]; exact hε.le
  obtain ⟨w0, hw0⟩ := Finset.nonempty_iff_ne_empty.2 hS
  have hdet : Gm.det ≠ 0 := fun h0 => by
    have h := (hloc w0 hw0).2
    rw [Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero, mul_zero,
      norm_zero] at h
    exact zero_ne_one h
  let γ : GL (Fin m) L := Matrix.GeneralLinearGroup.mkOfDetNeZero Gm hdet
  refine ⟨γ, UpperTriangularParabolic.mem_parS_of_blockTriangular γ hGm s, fun w hw => ?_⟩
  have hval : (localComponentGL w (rationalToAdelicGL₅ L m γ)).val = Gm.map (toV w) := rfl
  have hκ : (b w)⁻¹ * localComponentGL w (rationalToAdelicGL₅ L m γ) ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m) := by
    rw [SymplecticTransfer.mem_integralGL_iff_norm_det, Units.val_mul, hval]; exact hloc w hw
  have e2 : (localComponentGL w (rationalToAdelicGL₅ L m γ))⁻¹ * localComponentGL w g = ((b w)⁻¹ * localComponentGL w (rationalToAdelicGL₅ L m γ))⁻¹ * k w := by
    rw [e w]
    show _ = ((u w * SymplecticTransfer.tμ m w (μ w))⁻¹ * _)⁻¹ * _
    group
  rw [map_mul, map_inv, e2]
  exact mul_mem (inv_mem hκ) (hk w)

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
noncomputable section
namespace AutomorphicCohomology
namespace OrbitDecomposition
open LevelAnnihilationClasses IwasawaOrbitShapiro
def OrbAbs : Prop := ∀ (T P Γ I : Type) [CommRing T] [Group P] [Group Γ] (ι : Γ →* P) (M : Rep.{0} T P) (W : Rep.{0} T Γ)
  (φ : I → (M.V →ₗ[T] W.V)), Function.Injective ι →
  (∀ i (γ : Γ) v, φ i (M.ρ (ι γ) v) = W.ρ γ (φ i v)) →
  Function.Injective (fun v i (p : P) => φ i (M.ρ p v)) →
  (∀ F : I → P → W.V, (∀ i γ p, F i (ι γ * p) = W.ρ γ (F i p)) → ∃ v, ∀ i p, φ i (M.ρ p v) = F i p) →
  ∀ j, ∃ F : groupCohomology M j →+ (I → groupCohomology W j), Function.Injective F ∧ ∀ (r : T) x, F (r • x) = r • F x
def OrbCon : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (m l : ℕ) [Fact l.Prime] (E : Cf l) (Sn : Finset (Pl L))
  (mm : Pl L → ℕ) (s : Finset ℕ), 0 < m → AdelicIwasawaApproximation →
  ∀ a' : (Level.triv (OE E) (kmm m Sn mm)).Act (SphericalOperatorRing m Sn E), IsDblA a' →
  ∀ a : (Level.triv (OE E) (kS m Sn)).Act (SphericalOperatorRing m Sn E), IsDblA a →
  ∀ (N : Type) [AddCommGroup N] [Module (OE E) N], ∃ (I : Type)
    (φ : I → ((ParabolicLevelFunctions a' s N).V →ₗ[SphericalOperatorRing m Sn E] (LevelFunctionModule a (WeightedShifting.cong m Sn mm ⊓ AutomorphicCohomology.standardParabolic L m s) N).V)),
    (∀ i γ v, φ i ((ParabolicLevelFunctions a' s N).ρ (Subgroup.inclusion inf_le_right γ) v) = (LevelFunctionModule a (WeightedShifting.cong m Sn mm ⊓ AutomorphicCohomology.standardParabolic L m s) N).ρ γ (φ i v)) ∧
    Function.Injective (fun v i (p : AutomorphicCohomology.standardParabolic L m s) => φ i ((ParabolicLevelFunctions a' s N).ρ p v)) ∧
    ∀ F : I → AutomorphicCohomology.standardParabolic L m s → (LevelFunctionModule a (WeightedShifting.cong m Sn mm ⊓ AutomorphicCohomology.standardParabolic L m s) N).V,
      (∀ i γ p, F i (Subgroup.inclusion inf_le_right γ * p) = (LevelFunctionModule a (WeightedShifting.cong m Sn mm ⊓ AutomorphicCohomology.standardParabolic L m s) N).ρ γ (F i p)) →
      ∃ v, ∀ i p, φ i ((ParabolicLevelFunctions a' s N).ρ p v) = F i p
end OrbitDecomposition
end AutomorphicCohomology
end
end
section

open CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace OrbitProductMap
variable {T P Γ I : Type} [CommRing T] [Group P] [Group Γ] {ι : Γ →* P} (hι : Function.Injective ι) (M : Rep.{0} T P)
  (W : Rep.{0} T Γ) (φ : I → (M.V →ₗ[T] W.V)) (heq : ∀ i (γ : Γ) v, φ i (M.ρ (ι γ) v) = W.ρ γ (φ i v))
abbrev eI : Γ ≃* ι.range := MonoidHom.ofInjective hι
theorem apply_eI_symm (s : ι.range) : ι ((eI hι).symm s) = (s : P) := by
  rw [← MonoidHom.ofInjective_apply hι, MulEquiv.apply_symm_apply]
abbrev RepOfRange : Rep.{0} T ι.range := Rep.of (W.ρ.comp (eI hι).symm.toMonoidHom)
def pl (i : I) : M.V →ₗ[T] Representation.coindV ι.range.subtype (RepOfRange hι W).ρ where
  toFun v := ⟨fun p => φ i (M.ρ p v), fun g h => by
    show φ i (M.ρ ((g : P) * h) v) = W.ρ ((eI hι).symm g) (φ i (M.ρ h v))
    rw [← apply_eI_symm hι g, map_mul, Module.End.mul_apply, heq]⟩
  map_add' _ _ := Subtype.ext (funext fun p => by simp only [map_add]; rfl)
  map_smul' _ _ := Subtype.ext (funext fun p => by simp only [map_smul, RingHom.id_apply]; rfl)
def pmap (i : I) : M ⟶ Rep.coind ι.range.subtype (RepOfRange hι W) :=
  Rep.ofHom { toLinearMap := pl hι M W φ heq i, isIntertwining' := fun q => LinearMap.ext fun v => Subtype.ext (funext fun p => by
    show φ i (M.ρ p (M.ρ q v)) = φ i (M.ρ (p * q) v)
    rw [map_mul, Module.End.mul_apply]) }
theorem pmap_apply (i : I) (v : M.V) (p : P) : ((pmap hι M W φ heq i).hom v).1 p = φ i (M.ρ p v) := rfl
end OrbitProductMap
end AutomorphicCohomology
end
end
section

open CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace OrbitProductBijection
open OrbitProductMap
variable {T P Γ I : Type} [CommRing T] [Group P] [Group Γ] {ι : Γ →* P} (hι : Function.Injective ι) (M : Rep.{0} T P)
  (W : Rep.{0} T Γ) (φ : I → (M.V →ₗ[T] W.V)) (heq : ∀ i (γ : Γ) v, φ i (M.ρ (ι γ) v) = W.ρ γ (φ i v))
theorem bij (hinj : Function.Injective (fun v i (p : P) => φ i (M.ρ p v)))
    (hsurj : ∀ F : I → P → W.V, (∀ i γ p, F i (ι γ * p) = W.ρ γ (F i p)) → ∃ v, ∀ i p, φ i (M.ρ p v) = F i p) :
    Function.Bijective fun v i => (pmap hι M W φ heq i).hom v := by
  refine ⟨fun v v' e => hinj (funext fun i => funext fun p => ?_), fun G => ?_⟩
  · have := congrArg (fun G => (G i).1 p) e
    exact this
  · obtain ⟨v, hv⟩ := hsurj (fun i p => (G i).1 p) (fun i γ p => by
      have h := (G i).2 (eI hι γ) p
      rw [Subgroup.coe_subtype, MonoidHom.ofInjective_apply] at h
      rw [h]
      show W.ρ ((eI hι).symm (eI hι γ)) _ = _
      rw [MulEquiv.symm_apply_apply])
    exact ⟨v, funext fun i => Subtype.ext (funext fun p => (pmap_apply hι M W φ heq i v p).trans (hv i p))⟩
end OrbitProductBijection
theorem OrbitDecomposition.orbAbs_holds : OrbitDecomposition.OrbAbs := by
  intro T P Γ I _ _ _ ι M W φ hι heq hinj hsurj j
  obtain ⟨e1⟩ := AutomorphicCohomology.cohIso_holds.2.2 T P I M (fun _ => Rep.coind ι.range.subtype (OrbitProductMap.RepOfRange hι W))
    (OrbitProductMap.pmap hι M W φ heq) (OrbitProductBijection.bij hι M W φ heq hinj hsurj) j
  obtain ⟨e3⟩ := AutomorphicCohomology.cohIso_holds.1 T ι.range Γ (OrbitProductMap.eI hι).symm (OrbitProductMap.RepOfRange hι W) W (LinearEquiv.refl T W.V) (fun γ x => rfl) j
  let e : groupCohomology M j ≃ₗ[T] (I → groupCohomology W j) :=
    e1.trans (LinearEquiv.piCongrRight fun _ => (groupCohomology.coindIso (OrbitProductMap.RepOfRange hι W) j).toLinearEquiv.trans e3)
  exact ⟨e.toLinearMap.toAddMonoidHom, e.injective, fun r x => e.map_smul r x⟩
end AutomorphicCohomology
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace OrbitShapiro
open OrbitDecomposition
theorem orbSh_of (h1 : OrbAbs) (h2 : OrbCon) : IwasawaOrbitShapiro.OrbSh := by
  intro L _ _ m l _ E Sn mm s hm hiwa a' ha' a ha N _ _ j
  obtain ⟨I, φ, heq, hinj, hsurj⟩ := h2 L m l E Sn mm s hm hiwa a' ha' a ha N
  obtain ⟨F, hF, hlin⟩ := h1 _ _ _ I (Subgroup.inclusion inf_le_right) _ _ φ (Subgroup.inclusion_injective _) heq hinj hsurj j
  exact ⟨I, F, hF, hlin⟩
end OrbitShapiro
end AutomorphicCohomology
end
end
section

noncomputable section
namespace AutomorphicCohomology
theorem orbAbs_holds : OrbitDecomposition.OrbAbs := OrbitDecomposition.orbAbs_holds
theorem orbSh_of_con (h : OrbitDecomposition.OrbCon) : IwasawaOrbitShapiro.OrbSh := OrbitShapiro.orbSh_of orbAbs_holds h
end AutomorphicCohomology
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open NormFunctor (LvJ levelAwayFromPrime opS IsHyperspecialOutsideLevel IwahoriPowerSubgroupPi piQ diamondElementPi)
open Classicality Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace InducedModuleCommutation
def IndM : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp =>
  ∀ (E : Cf l) [Algebra (OE E) A] (Sn : ℕ → Finset (Pl L)) (e : ∀ n, WeightedShifting.IxG m (Sn n) → 𝒬.I n),
  FiniteDimensional ℚ_[l] E → (∀ n x, ix n (e n x) = (x.1.1, x.2.1.val, x.2.2)) → (∀ n, S ⊆ Sn n ∧ ∀ i, Λ.w n i ∈ Sn n) →
  ∀ a : FiniteCoefficientModule A P.Δ, ∃ (k₀ : ℕ) (mm₀ : Pl L → ℕ), ∀ n, (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥ → ∀ mm : Pl L → ℕ,
    (∀ w ∈ S, mm₀ w ≤ mm w) → (∀ i, 1 ≤ mm (Λ.w n i)) →
    ∀ a' : (Level.triv (OE E) (LevelAnnihilationClasses.kmm m (Sn n) mm)).Act (LevelAnnihilationClasses.SphericalOperatorRing m (Sn n) E), LevelAnnihilationClasses.IsDblA a' →
    ∃ (K : Subgroup (GLa L m)) (Δ : Type) (_ : Group Δ) (π : K →* Δ) (D : MiddleDegreeVanishing.FunctionModuleTranslation.Datum a' π) (N : Rep.{0} (OE E) Δ),
      (∀ v : N.V, (l : OE E) ^ k₀ • v = 0) ∧ ∀ s : Finset ℕ, s.Nonempty → (∀ j ∈ s, 0 < j ∧ j < m) →
      ∃ ε : (MiddleDegreeVanishing.FunctionModuleTranslation.equivariantFunctionRep D ((rationalToAdelicGL₅ L m).comp (AutomorphicCohomology.standardParabolic L m s).subtype) N).V ≃+
          (Rep.res (AutomorphicCohomology.standardParabolic L m s).subtype (indRep P (Pk.𝒞.F n) a)).V,
        (∀ g v, ε ((MiddleDegreeVanishing.FunctionModuleTranslation.equivariantFunctionRep D ((rationalToAdelicGL₅ L m).comp (AutomorphicCohomology.standardParabolic L m s).subtype) N).ρ g v) =
          (Rep.res (AutomorphicCohomology.standardParabolic L m s).subtype (indRep P (Pk.𝒞.F n) a)).ρ g (ε v)) ∧
        (∀ r v, ε (r • v) = LevelAnnihilationClasses.fK 𝒬 J σ E (Sn n) n (e n) r • ε v)
def OperatorsCommuteModIdeal : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (m l : ℕ) [Fact l.Prime] (E : Cf l) (Sn : Finset (Pl L)) (mm : Pl L → ℕ)
  (K : Subgroup (GLa L m)), LevelAnnihilationClasses.kmm m Sn mm ≤ K → (∀ k ∈ K, ∀ w ∉ Sn, localComponentGL w k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m)) →
  (∀ k ∈ K, ∀ x ∈ LevelAnnihilationClasses.kmm m Sn mm, k⁻¹ * x * k ∈ LevelAnnihilationClasses.kmm m Sn mm) →
  ∀ a' : (Level.triv (OE E) (LevelAnnihilationClasses.kmm m Sn mm)).Act (LevelAnnihilationClasses.SphericalOperatorRing m Sn E), LevelAnnihilationClasses.IsDblA a' →
  ∀ s, ∀ k ∈ K, MonoidAlgebra.single k (1 : OE E) * a'.op s - a'.op s * MonoidAlgebra.single k 1 ∈
    (Level.triv (OE E) (LevelAnnihilationClasses.kmm m Sn mm)).ideal
end InducedModuleCommutation
end AutomorphicCohomology
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open NormFunctor (LvJ levelAwayFromPrime opS IsHyperspecialOutsideLevel IwahoriPowerSubgroupPi piQ diamondElementPi)
open Classicality Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace InducedClassVanishing
open MiddleDegreeVanishing.FunctionModuleTranslation ArithmeticGroupCohomology.HochschildSerrePairMaps in
theorem clsV_of_indM (hI : InducedModuleCommutation.IndM) : LevelAnnihilationClasses.ClsV := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp h0 hG hJ hA hη hl E _ Sn e hfd hix hSn a
  obtain ⟨k₀, mm₀, H⟩ := hI L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp h0 hG hJ hA hη hl E Sn e hfd hix hSn a
  refine ⟨k₀, mm₀, fun n hn mm h1 h2 a' ha' s hs hs' => ?_⟩
  obtain ⟨K, Δ, _, π, D, N, hN, Hs⟩ := H n hn mm h1 h2 a' ha'
  obtain ⟨ε, hε1, hε2⟩ := Hs s hs hs'
  refine ⟨fun M => ∃ N' : Rep.{0} (OE E) Δ, (∀ v : N'.V, (l : OE E) ^ k₀ • v = 0) ∧
    Nonempty (M ≅ equivariantFunctionRep D ((rationalToAdelicGL₅ L m).comp (AutomorphicCohomology.standardParabolic L m s).subtype) N'), ⟨_, ε, hε1, hε2, N, hN, ⟨Iso.refl _⟩⟩, ?_⟩
  rintro M ⟨N', hN', ⟨iso⟩⟩
  let Ex := LevelDescentEmbedding.shiftShortExact D ((rationalToAdelicGL₅ L m).comp (AutomorphicCohomology.standardParabolic L m s).subtype) N'
  have hw : (iso.hom ≫ Ex.i.hom) ≫ Ex.p.hom = 0 := by
    have hz : Ex.i.hom ≫ Ex.p.hom = 0 := Ex.sc.zero
    rw [Category.assoc, hz, Limits.comp_zero]
  refine ⟨N'.V, inferInstance, inferInstance, _, iso.hom ≫ Ex.i.hom, Ex.p.hom, hw, hN', ?_,
    shift N', LevelDescentEmbedding.shift_tors N' _ hN', ⟨Iso.refl _⟩⟩
  refine ShortComplex.shortExact_of_iso ?_ Ex.se
  exact ShortComplex.isoMk iso.symm (Iso.refl _) (Iso.refl _) (by simp [Ex, RepShortExact.sc]) (by simp [Ex, RepShortExact.sc])
end InducedClassVanishing
end AutomorphicCohomology
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open NormFunctor (LvJ levelAwayFromPrime opS IsHyperspecialOutsideLevel IwahoriPowerSubgroupPi piQ diamondElementPi)
open Classicality Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CohomologicalDimensionGL
def NeatLevelCohomologicalDimension : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (K : Subgroup (GLa E N)), 0 < N → IntegralDuality.IsGeneralLinearLevel K →
  ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicGL₅ E N) K → ∀ (g : GLa E N) (Γ₀ : Subgroup (GLq E N)), (∀ γ ∈ Γ₀, g⁻¹ * rationalToAdelicGL₅ E N γ * g ∈ K) →
  ∀ (T : Type) [CommRing T] (M : Rep.{0} T Γ₀) (j : ℕ), Fintype.card (AutomorphicRepresentationsGL.CP E) * N ^ 2 - 1 < j →
  ∀ x : groupCohomology M j, x = 0
def InducedCohomologyVanishing : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp =>
  ∀ (n : ℕ) (a : FiniteCoefficientModule A P.Δ), (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥ → ∀ (H : Subgroup (GLq L m)) (j : ℕ),
  (∀ H₀ : Subgroup (GLq L m), H₀ ≤ H → (∃ g : GLa L m, ∀ γ ∈ H₀, g⁻¹ * rationalToAdelicGL₅ L m γ * g ∈ prodGL Jl) →
    ∀ (N : Rep.{0} (MvPolynomial σ (𝒬.R J n)) H₀) (y : groupCohomology N j), y = 0) →
  ∀ x : groupCohomology (Rep.res H.subtype (indRep P (Pk.𝒞.F n) a)) j, x = 0
end CohomologicalDimensionGL
end AutomorphicCohomology
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ prodGL IsLev)
open NormFunctor (LvJ levelAwayFromPrime IsHyperspecialOutsideLevel)
open Classicality Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ProductLevelGL
theorem levGL_prodGL_of_isLev {E : Type} [Field E] [NumberField E] {N : ℕ} (J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w)))
    (hJ : IsLev J) : IntegralDuality.IsGeneralLinearLevel (prodGL J) :=
  ⟨iInf_mono fun w => Subgroup.comap_mono (hJ.1 w).2, J, hJ, le_rfl⟩
end ProductLevelGL
theorem CohomologicalDimensionGL.topC_of_cohomologicalDimension_of_inducedVanishing (hCd : CohomologicalDimensionGL.NeatLevelCohomologicalDimension) (hDec : CohomologicalDimensionGL.InducedCohomologyVanishing) : ClassKillingTop.ParabolicCohomologyVanishingAbove := by
  intro D L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hGLd hGood hAtG hη hl hD n a ha s j hj x
  refine hDec L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hGLd hGood hAtG hη hl n a ha (AutomorphicCohomology.standardParabolic L m s) j ?_ x
  rintro H₀ - ⟨g, hg⟩ N y
  exact hCd L m (prodGL Jl) hm (ProductLevelGL.levGL_prodGL_of_isLev Jl hGood.lev) hGood.neat g H₀ hg _ N j (lt_of_le_of_lt hD hj) y
end AutomorphicCohomology
end
end
section

open CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa localComponentGL)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CohomologyDecomposition
section
variable {k Q Y V : Type} [CommRing k] [Group Q] [MulAction Q Y] [AddCommGroup V] [Module k V] (θ : Representation k Q V)
def eqV : Submodule k (Y → V) where
  carrier := {Φ | ∀ (q : Q) (y : Y), Φ (q • y) = θ q (Φ y)}
  add_mem' := fun {a b} ha hb q y => by simp [ha q y, hb q y]
  zero_mem' := fun q y => by simp
  smul_mem' := fun c Φ h q y => by simp [h q y]
variable {G : Type} [Group G] [MulAction G Y] [SMulCommClass G Q Y]
def eqRho : Representation k G (eqV (Y := Y) θ) where
  toFun γ :=
    { toFun := fun Φ => ⟨fun y => Φ.1 (γ⁻¹ • y), fun q y => by show Φ.1 (γ⁻¹ • q • y) = _; rw [smul_comm]; exact Φ.2 q _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext Φ y; simp
  map_mul' a b := by ext Φ y; simp [mul_smul]
abbrev eqRep : Rep.{0} k G := Rep.of (eqRho (G := G) (Y := Y) θ)
end
def CohAdd : Prop := ∀ (k k' G : Type) [CommRing k] [CommRing k'] [Group G] (N : Rep.{0} k G) (N' : Rep.{0} k' G) (φ : N.V ≃+ N'.V),
  (∀ γ x, φ (N.ρ γ x) = N'.ρ γ (φ x)) → ∀ j, (∀ x : groupCohomology N j, x = 0) → ∀ x : groupCohomology N' j, x = 0
def DecCoh : Prop := ∀ (k G Q Y V : Type) [CommRing k] [Group G] [Group Q] [MulAction G Y] [MulAction Q Y] [SMulCommClass G Q Y]
  [AddCommGroup V] [Module k V] (θ : Representation k Q V) (H : Subgroup G) (j : ℕ), (∀ (q : Q) (y : Y), q • y = y → q = 1) →
  (∀ (y : Y) (S : Subgroup G) (κ : S →* Q), (∀ h, h ∈ S ↔ h ∈ H ∧ ∃ q : Q, h • y = q • y) → (∀ s : S, (s : G) • y = (κ s)⁻¹ • y) →
    ∀ x : groupCohomology (Rep.of (θ.comp κ)) j, x = 0) →
  ∀ x : groupCohomology (Rep.res H.subtype (eqRep (G := G) (Y := Y) θ)) j, x = 0
def ExistsAdelicPartAtL : Prop := ∀ (L : Fld) [NumberField L] (m l : ℕ) [Fact l.Prime] (v : GLa L m),
  ∃ u : GLa L m, (∀ w ∈ UnitaryTraceFormula.ovP L l, localComponentGL w u = localComponentGL w v) ∧ ∀ w ∉ UnitaryTraceFormula.ovP L l, localComponentGL w u = 1
end CohomologyDecomposition
end AutomorphicCohomology
end
end
section

open CategoryTheory Classicality ChangeOfWeight
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace CohomologyTransfer
section
variable {A R Γ 𝒢 σ Z ℋ B : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [Group ℋ] [MulAction Γ Z] [MulAction ℋ Z]
  [CommRing B]
def GroupTimesSpace (P : HeckeMonoidDatum Γ 𝒢 σ) (Z : Type) : Type := 𝒢 × Z
instance (P : HeckeMonoidDatum Γ 𝒢 σ) : MulAction Γ (GroupTimesSpace P Z) where
  smul γ y := ((P.ι γ * y.1 : 𝒢), (γ • y.2 : Z))
  one_smul y := Prod.ext (by show P.ι 1 * y.1 = y.1; rw [map_one, one_mul]) (one_smul Γ y.2)
  mul_smul a b y := Prod.ext (by show P.ι (a * b) * y.1 = P.ι a * (P.ι b * y.1); rw [map_mul, mul_assoc]) (mul_smul a b y.2)
instance (P : HeckeMonoidDatum Γ 𝒢 σ) (K' : Subgroup ℋ) : MulAction (P.K × K') (GroupTimesSpace P Z) where
  smul q y := ((y.1 * (q.1 : 𝒢)⁻¹ : 𝒢), ((q.2 : ℋ) • y.2 : Z))
  one_smul y := Prod.ext (by show y.1 * ((1 : P.K) : 𝒢)⁻¹ = y.1; simp) (one_smul ℋ y.2)
  mul_smul a b y := Prod.ext (by show y.1 * ((a.1 * b.1 : P.K) : 𝒢)⁻¹ = y.1 * ((b.1 : 𝒢))⁻¹ * (a.1 : 𝒢)⁻¹; simp [mul_assoc])
    (by show ((a.2 * b.2 : K') : ℋ) • y.2 = (a.2 : ℋ) • (b.2 : ℋ) • y.2; rw [Subgroup.coe_mul, mul_smul])
def mkY (P : HeckeMonoidDatum Γ 𝒢 σ) (g : 𝒢) (z : Z) : GroupTimesSpace P Z := (g, z)
theorem groupTimesSpace_smul_def (P : HeckeMonoidDatum Γ 𝒢 σ) (γ : Γ) (y : GroupTimesSpace P Z) : γ • y = ((P.ι γ * y.1 : 𝒢), (γ • y.2 : Z)) := rfl
theorem groupTimesSpace_prod_smul_def (P : HeckeMonoidDatum Γ 𝒢 σ) (K' : Subgroup ℋ) (q : P.K × K') (y : GroupTimesSpace P Z) :
    q • y = ((y.1 * (q.1 : 𝒢)⁻¹ : 𝒢), ((q.2 : ℋ) • y.2 : Z)) := rfl
instance (P : HeckeMonoidDatum Γ 𝒢 σ) (K' : Subgroup ℋ) [SMulCommClass Γ ℋ Z] : SMulCommClass Γ (P.K × K') (GroupTimesSpace P Z) where
  smul_comm γ q y := Prod.ext (by show P.ι γ * (y.1 * _) = P.ι γ * y.1 * _; rw [mul_assoc])
    (by show γ • (q.2 : ℋ) • y.2 = (q.2 : ℋ) • γ • y.2; exact smul_comm _ _ _)
theorem prod_smul_mkY (P : HeckeMonoidDatum Γ 𝒢 σ) (K' : Subgroup ℋ) (q : P.K × K') (g : 𝒢) (z : Z) :
    q • mkY P g z = mkY P (g * (q.1 : 𝒢)⁻¹) ((q.2 : ℋ) • z) := rfl
theorem eq_one_of_prod_smul_eq (P : HeckeMonoidDatum Γ 𝒢 σ) (K' : Subgroup ℋ) (hfree : ∀ (h : ℋ) (z : Z), h • z = z → h = 1) (q : P.K × K') (y : GroupTimesSpace P Z)
    (h : q • y = y) : q = 1 := by
  rw [groupTimesSpace_prod_smul_def] at h
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  simp only at h1 h2
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (hfree _ _ h2))
  have : ((q.1 : 𝒢))⁻¹ = 1 := mul_eq_left.1 h1
  simpa using this
def thQ (P : HeckeMonoidDatum Γ 𝒢 σ) (K' : Subgroup ℋ) (M : FiniteCoefficientModule A P.Δ) (G' : ModuleCat.{0} A ⥤ ModuleCat.{0} B) :
    Representation B (P.K × K') (G'.obj (ModuleCat.of A M.X)) where
  toFun q := (G'.map (ModuleCat.ofHom (M.act ⟨q.1, P.le _ q.1.2⟩))).hom
  map_one' := by
    have : (⟨((1 : P.K × K').1 : 𝒢), P.le _ (1 : P.K × K').1.2⟩ : P.Δ) = 1 := Subtype.ext rfl
    rw [this, map_one]
    show (G'.map (ModuleCat.ofHom LinearMap.id)).hom = _
    rw [ModuleCat.ofHom_id, G'.map_id]; rfl
  map_mul' a b := by
    have : (⟨((a * b).1 : 𝒢), P.le _ (a * b).1.2⟩ : P.Δ) = ⟨(a.1 : 𝒢), P.le _ a.1.2⟩ * ⟨(b.1 : 𝒢), P.le _ b.1.2⟩ := Subtype.ext rfl
    rw [this, map_mul, Module.End.mul_eq_comp, ModuleCat.ofHom_comp, G'.map_comp]; rfl
theorem thQ_apply (P : HeckeMonoidDatum Γ 𝒢 σ) (K' : Subgroup ℋ) (M : FiniteCoefficientModule A P.Δ) (G' : ModuleCat.{0} A ⥤ ModuleCat.{0} B) (q : P.K × K') x :
    thQ P K' M G' q x = (G'.map (ModuleCat.ofHom (M.act ⟨q.1, P.le _ q.1.2⟩))).hom x := rfl
theorem thQ_one_left (P : HeckeMonoidDatum Γ 𝒢 σ) (K' : Subgroup ℋ) (M : FiniteCoefficientModule A P.Δ) (G' : ModuleCat.{0} A ⥤ ModuleCat.{0} B) (k' : K') :
    thQ P K' M G' ((1 : P.K), k') = 1 := by
  show thQ P K' M G' 1 = 1
  exact map_one _
variable (P : HeckeMonoidDatum Γ 𝒢 σ) (K' : Subgroup ℋ) (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (M : FiniteCoefficientModule A P.Δ) (G' : ModuleCat.{0} A ⥤ ModuleCat.{0} B)
  (e : (F.obj (ModuleCat.of A M.X)).V →+ (Z → G'.obj (ModuleCat.of A M.X)))
  (rng : ∀ f, f ∈ Set.range e ↔ ∀ k ∈ K', ∀ z, f (k • z) = f z)
  (nat : ∀ (φ : ModuleCat.of A M.X ⟶ ModuleCat.of A M.X) x z, e ((F.map φ).hom x) z = (G'.map φ).hom (e x z))
include rng nat
theorem toE_mem_eqV (f : IndS P F M) : (fun y : GroupTimesSpace P Z => e (f.1 y.1) y.2) ∈ CohomologyDecomposition.eqV (thQ P K' M G') := by
  intro q y
  show e (f.1 (y.1 * (q.1 : 𝒢)⁻¹)) ((q.2 : ℋ) • y.2) = _
  rw [(rng _).1 ⟨_, rfl⟩ _ q.2.2, thQ_apply, ← nat]
  have h := f.2 _ q.1.2 (y.1 * (q.1 : 𝒢)⁻¹)
  rw [inv_mul_cancel_right] at h
  exact congrArg (fun v => e v y.2) h.symm
def toE : IndS P F M →+ CohomologyDecomposition.eqV (Y := GroupTimesSpace P Z) (thQ P K' M G') where
  toFun f := ⟨_, toE_mem_eqV P K' F M G' e rng nat f⟩
  map_zero' := Subtype.ext (funext fun y => by show e 0 y.2 = 0; rw [map_zero]; rfl)
  map_add' f f' := Subtype.ext (funext fun y => by show e (f.1 y.1 + f'.1 y.1) y.2 = e (f.1 y.1) y.2 + e (f'.1 y.1) y.2; rw [map_add]; rfl)
theorem toE_apply (f : IndS P F M) (y : GroupTimesSpace P Z) : (toE P K' F M G' e rng nat f).1 y = e (f.1 y.1) y.2 := rfl
theorem toE_bijective (inj : Function.Injective e) : Function.Bijective (toE P K' F M G' e rng nat) := by
  refine ⟨fun f f' h => Subtype.ext (funext fun g => inj (funext fun z => ?_)), fun Φ => ?_⟩
  · exact congrFun (congrArg Subtype.val h) (mkY P g z)
  have hK : ∀ g, ∀ k ∈ K', ∀ z : Z, Φ.1 (mkY P g (k • z)) = Φ.1 (mkY P g z) := fun g k hk z => by
    have h := Φ.2 ((1 : P.K), (⟨k, hk⟩ : K')) (mkY P g z)
    rw [thQ_one_left] at h
    have e1 : ((1 : P.K), (⟨k, hk⟩ : K')) • (mkY P g z) = (mkY P g (k • z)) := by rw [prod_smul_mkY]; simp
    rw [e1] at h; exact h
  choose v hv using fun g => (rng (fun z : Z => Φ.1 (mkY P g z))).2 (fun k hk z => hK g k hk z)
  refine ⟨⟨v, fun k hk g => inj (funext fun z => ?_)⟩, Subtype.ext (funext fun y => ?_)⟩
  · show e ((F.map (ModuleCat.ofHom (M.act ⟨k, P.le k hk⟩))).hom (v (g * k))) z = e (v g) z
    rw [nat, hv, hv]
    have h := Φ.2 ((⟨k, hk⟩ : P.K), (1 : K')) (mkY P (g * k) z)
    have e1 : ((⟨k, hk⟩ : P.K), (1 : K')) • (mkY P (g * k) z) = (mkY P g z) := by rw [prod_smul_mkY]; simp
    rw [e1, thQ_apply] at h
    exact h.symm
  · show e (v y.1) y.2 = Φ.1 y
    rw [hv]; rfl
variable (act : ∀ γ x z, e ((F.obj (ModuleCat.of A M.X)).ρ γ x) z = e x (γ⁻¹ • z))
include act
theorem toE_indG [SMulCommClass Γ ℋ Z] (γ : Γ) (f : IndS P F M) :
    toE P K' F M G' e rng nat (inducedLeftTranslation P F M γ f) = CohomologyDecomposition.eqRho (thQ P K' M G') γ (toE P K' F M G' e rng nat f) := by
  refine Subtype.ext (funext fun y => ?_)
  show e ((F.obj (ModuleCat.of A M.X)).ρ γ (f.1 (P.ι γ⁻¹ * y.1))) y.2 = e (f.1 (P.ι γ⁻¹ * y.1)) (γ⁻¹ • y.2)
  rw [act]
theorem transfer [SMulCommClass Γ ℋ Z] (hAdd : CohomologyDecomposition.CohAdd) (inj : Function.Injective e) (H : Subgroup Γ) (j : ℕ)
    (h0 : ∀ x : groupCohomology (Rep.res H.subtype (CohomologyDecomposition.eqRep (G := Γ) (Y := GroupTimesSpace P Z) (thQ P K' M G'))) j, x = 0) :
    ∀ x : groupCohomology (Rep.res H.subtype (indRep P F M)) j, x = 0 := by
  let iso := AddEquiv.ofBijective _ (toE_bijective P K' F M G' e rng nat inj)
  refine hAdd _ _ _ (Rep.res H.subtype (CohomologyDecomposition.eqRep (G := Γ) (Y := GroupTimesSpace P Z) (thQ P K' M G'))) _ iso.symm ?_ j h0
  intro γ x
  refine (AddEquiv.symm_apply_eq iso).2 ?_
  show _ = toE P K' F M G' e rng nat (inducedLeftTranslation P F M (γ : Γ) (iso.symm x))
  rw [toE_indG P K' F M G' e rng nat act]
  show _ = CohomologyDecomposition.eqRho _ _ (iso (iso.symm x))
  rw [AddEquiv.apply_symm_apply]; rfl
end
end CohomologyTransfer
end AutomorphicCohomology
end
end
section

open CategoryTheory Classicality ChangeOfWeight
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL prodGL)
open NormFunctor (LvJ)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace AugmentedConjugatePiece
def laurentAugmentation (T : Type) [CommRing T] (q m M : ℕ) : LevelLaurentRing T q m M →+* T :=
  (AddMonoidAlgebra.lift T T (NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) 1).toRingHom
theorem exists_conj_stabilizer_mem_prodGL (hLP : CohomologyDecomposition.ExistsAdelicPartAtL) {L : Fld} [NumberField L] {m l : ℕ} [Fact l.Prime] {𝒢 σ : Type} [Group 𝒢] {Jl : LvJ L m}
    {P : HeckeMonoidDatum (GLq L m) 𝒢 σ} {jp : GLa L m →* 𝒢} (hAtG : GeneralLinearAtP l jp Jl P) (K' : Subgroup (GLa L m)) (hK' : K' ≤ NormFunctor.levelAwayFromPrime l Jl)
    (g₀ : 𝒢) (z₀ : GLa L m) (S : Subgroup (GLq L m))
    (hS : ∀ γ ∈ S, z₀⁻¹ * rationalToAdelicGL₅ L m γ * z₀ ∈ K' ∧ g₀⁻¹ * P.ι γ * g₀ ∈ P.K) :
    ∃ g : GLa L m, ∀ γ ∈ S, g⁻¹ * rationalToAdelicGL₅ L m γ * g ∈ prodGL Jl := by
  obtain ⟨v, hv⟩ := hAtG.sur ((jp z₀)⁻¹ * g₀)
  obtain ⟨u, hu1, hu2⟩ := hLP L m l v
  have hj : jp u = jp v := by
    have h1 : jp (u⁻¹ * v) = 1 := (hAtG.ker _).2 fun w hw => by rw [map_mul, map_inv, hu1 w hw, inv_mul_cancel]
    rw [map_mul, map_inv, inv_mul_eq_one] at h1; exact h1
  refine ⟨z₀ * u, fun γ hγ => ?_⟩
  obtain ⟨hk', hk⟩ := hS γ hγ
  have hι : P.ι γ = jp (rationalToAdelicGL₅ L m γ) := by rw [hAtG.iot]; rfl
  rw [hAtG.lev]
  constructor
  · have e1 : (z₀ * u)⁻¹ * rationalToAdelicGL₅ L m γ * (z₀ * u) = u⁻¹ * (z₀⁻¹ * rationalToAdelicGL₅ L m γ * z₀) * u := by group
    rw [e1]
    have hl := hK' hk'
    unfold NormFunctor.levelAwayFromPrime prodGL at hl ⊢
    rw [Subgroup.mem_iInf] at hl ⊢
    intro w
    have hw := hl w
    rw [Subgroup.mem_comap] at hw ⊢
    dsimp only at hw ⊢
    by_cases hwl : w ∈ UnitaryTraceFormula.ovP L l
    · rw [if_pos hwl]; exact Subgroup.mem_top _
    · rw [if_neg hwl] at hw ⊢
      rw [map_mul, map_mul, map_inv, hu2 w hwl, inv_one, one_mul, mul_one]; exact hw
  · have e2 : jp ((z₀ * u)⁻¹ * rationalToAdelicGL₅ L m γ * (z₀ * u)) = g₀⁻¹ * P.ι γ * g₀ := by
      rw [map_mul, map_mul, map_inv, map_mul, hj, hv, hι]; group
    rw [e2]; exact hk
section
variable {B T G Q V : Type} [CommRing B] [CommRing T] [Group G] [Group Q] [AddCommGroup V] [Module B V]
def repAlongRingHom (θ : Representation B Q V) (S : Subgroup G) (κ : S →* Q) (τ : T →+* B) : Rep.{0} T S :=
  letI : Module T V := Module.compHom V τ
  Rep.of ({ toFun := fun s => { toFun := θ (κ s), map_add' := map_add _, map_smul' := fun t v => (θ (κ s)).map_smul (τ t) v }
            map_one' := LinearMap.ext fun v => by simp
            map_mul' := fun s s' => LinearMap.ext fun v => by simp } : Representation T S V)
theorem piece (hAdd : CohomologyDecomposition.CohAdd) (θ : Representation B Q V) (S : Subgroup G) (κ : S →* Q) (τ : T →+* B) (j : ℕ)
    (hN : ∀ (N : Rep.{0} T S) (y : groupCohomology N j), y = 0) : ∀ x : groupCohomology (Rep.of (θ.comp κ)) j, x = 0 :=
  hAdd T B S (repAlongRingHom θ S κ τ) (Rep.of (θ.comp κ)) (AddEquiv.refl V) (fun γ x => rfl) j (hN _)
end
end AugmentedConjugatePiece
end AutomorphicCohomology
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL prodGL)
open NormFunctor (LvJ IwahoriPowerSubgroupPi)
open Classicality Classicality.T
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
theorem CohomologyDecomposition.inducedCohomologyVanishing_of_additivity (hAdd : CohomologyDecomposition.CohAdd) (hDec : CohomologyDecomposition.DecCoh) (hLP : CohomologyDecomposition.ExistsAdelicPartAtL) : CohomologicalDimensionGL.InducedCohomologyVanishing := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hGLd hGood hAtG hη hl n a ha H j hyp
  have : SMulCommClass (GLq L m) (GLa L m) (AdelicGLBiSet L m) := ⟨fun γ k z => (mul_assoc (rationalToAdelicGL₅ L m γ) _ _).symm⟩
  have hfree : ∀ (k : GLa L m) (z : AdelicGLBiSet L m), k • z = z → k = 1 := fun k z hz => inv_eq_one.1 (mul_eq_left.1 hz)
  have hK' : (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) ≤ NormFunctor.levelAwayFromPrime l Jl := fun k hk => hGLd.K ▸ (Subgroup.mem_inf.1 hk).1
  refine CohomologyTransfer.transfer P ((𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n))) (Pk.𝒞.F n) a (moduleReductionFunctor (J ^ Λ.κ n)) (Pk.e n (ModuleCat.of A a.X))
    (Pk.hC.rng n _) (fun φ x z => Pk.hC.nat n φ x z) (Pk.hC.act n _) hAdd (Pk.hC.inj n _) H j ?_
  refine hDec _ _ _ _ _ _ H j (CohomologyTransfer.eq_one_of_prod_smul_eq P _ hfree) ?_
  intro y S' κ hS hκ
  have c1 : ∀ s : S', P.ι s * y.1 = y.1 * ((κ s).1 : 𝒢) := fun s => by
    have := congrArg Prod.fst (hκ s)
    simpa [CohomologyTransfer.groupTimesSpace_smul_def, CohomologyTransfer.groupTimesSpace_prod_smul_def] using this
  have c2 : ∀ s : S', rationalToAdelicGL₅ L m s * @id (GLa L m) y.2 = @id (GLa L m) y.2 * ((κ s).2 : GLa L m) := fun s => by
    have h2 : rationalToAdelicGL₅ L m s * @id (GLa L m) y.2 = @id (GLa L m) y.2 * ((((κ s)⁻¹).2 : GLa L m))⁻¹ := congrArg Prod.snd (hκ s)
    rw [h2, Prod.snd_inv, Subgroup.coe_inv, inv_inv]
  obtain ⟨g, hg⟩ := AugmentedConjugatePiece.exists_conj_stabilizer_mem_prodGL hLP hAtG _ hK' y.1 (@id (GLa L m) y.2) S' fun γ hγ => by
    refine ⟨?_, ?_⟩
    · rw [mul_assoc, c2 ⟨γ, hγ⟩, ← mul_assoc, inv_mul_cancel, one_mul]; exact (κ ⟨γ, hγ⟩).2.2
    · rw [mul_assoc, c1 ⟨γ, hγ⟩, ← mul_assoc, inv_mul_cancel, one_mul]; exact (κ ⟨γ, hγ⟩).1.2
  refine AugmentedConjugatePiece.piece hAdd _ S' κ ((MvPolynomial.eval (fun _ => 0)).comp ((AugmentedConjugatePiece.laurentAugmentation (𝒬.T J n) q m (l ^ n)).comp
    (MvPolynomial.eval (σ := σ) (fun _ => (0 : 𝒬.R J n))))) j ?_
  exact hyp S' (fun s hs => ((hS s).1 hs).1) ⟨g, hg⟩
end AutomorphicCohomology
end
end
section

open CategoryTheory groupCohomology

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace CohomologyVanishingTransport
variable {k G : Type} [CommRing k] [Group G]
theorem van_succ (A : Rep.{0} k G) (j : ℕ) : (∀ x : groupCohomology A (j + 1), x = 0) ↔
    ∀ f : (Fin (j + 1) → G) → A, (inhomogeneousCochains.d A (j + 1)).hom f = 0 →
      ∃ g, (inhomogeneousCochains.d A j).hom g = f := by
  have e1 : (∀ x : groupCohomology A (j + 1), x = 0) ↔ Limits.IsZero (groupCohomology A (j + 1)) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    exact ⟨fun h => ⟨fun a b => (h a).trans (h b).symm⟩, fun h x => Subsingleton.elim _ _⟩
  rw [e1]
  change Limits.IsZero ((groupCohomology.inhomogeneousCochains A).homology (j + 1)) ↔ _
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ j (j + 1) (j + 1 + 1) (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
  have hf : (HomologicalComplex.sc' (inhomogeneousCochains A) j (j + 1) (j + 1 + 1)).f = inhomogeneousCochains.d A j :=
    inhomogeneousCochains.d_def A j
  have hg : (HomologicalComplex.sc' (inhomogeneousCochains A) j (j + 1) (j + 1 + 1)).g = inhomogeneousCochains.d A (j + 1) :=
    inhomogeneousCochains.d_def A (j + 1)
  rw [hf, hg]; rfl
theorem van_zero (A : Rep.{0} k G) : (∀ x : groupCohomology A 0, x = 0) ↔
    ∀ f : (Fin 0 → G) → A, (inhomogeneousCochains.d A 0).hom f = 0 → f = 0 := by
  have e1 : (∀ x : groupCohomology A 0, x = 0) ↔ Limits.IsZero (groupCohomology A 0) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    exact ⟨fun h => ⟨fun a b => (h a).trans (h b).symm⟩, fun h x => Subsingleton.elim _ _⟩
  rw [e1]
  change Limits.IsZero ((groupCohomology.inhomogeneousCochains A).homology 0) ↔ _
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ 0 0 1 (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
  have hf : (HomologicalComplex.sc' (inhomogeneousCochains A) 0 0 1).f = 0 :=
    (inhomogeneousCochains A).shape 0 0 (by simp)
  have hg : (HomologicalComplex.sc' (inhomogeneousCochains A) 0 0 1).g = inhomogeneousCochains.d A 0 :=
    inhomogeneousCochains.d_def A 0
  rw [hf, hg]
  refine ⟨fun h f hf0 => ?_, fun h f hf0 => ⟨0, ?_⟩⟩
  · obtain ⟨x, hx⟩ := h f hf0
    rw [← hx]; rfl
  · rw [h f hf0]; rfl
theorem sgn (R M : Type) [Ring R] [AddCommGroup M] [Module R M] (e : ℕ) (v : M) : (-1 : R) ^ e • v = ((-1 : ℤ) ^ e) • v := by
  rw [← Int.cast_smul_eq_zsmul R]; push_cast; rfl
theorem sgnMap {k' : Type} [CommRing k'] (M M' : Type) [AddCommGroup M] [AddCommGroup M'] [Module k M] [Module k' M']
    (φ : M ≃+ M') (e : ℕ) (v : M) : φ ((-1 : k) ^ e • v) = (-1 : k') ^ e • φ v := by
  rw [sgn k M, sgn k' M', map_zsmul]
theorem dmap {k' : Type} [CommRing k'] (N : Rep.{0} k G) (N' : Rep.{0} k' G) (φ : N.V ≃+ N'.V)
    (hφ : ∀ γ x, φ (N.ρ γ x) = N'.ρ γ (φ x)) (i : ℕ) (f : (Fin i → G) → N) :
    (inhomogeneousCochains.d N' i).hom (fun x => φ (f x)) = fun g => φ ((inhomogeneousCochains.d N i).hom f g) := by
  funext g
  show N'.ρ (g 0) (φ (f _)) + Finset.univ.sum (fun j : Fin (i + 1) => (-1 : k') ^ ((j : ℕ) + 1) • φ (f (Fin.contractNth j (· * ·) g))) =
    φ (N.ρ (g 0) (f _) + Finset.univ.sum (fun j : Fin (i + 1) => (-1 : k) ^ ((j : ℕ) + 1) • f (Fin.contractNth j (· * ·) g)))
  rw [map_add, map_sum, hφ]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (sgnMap _ _ φ _ _).symm
end CohomologyVanishingTransport
theorem CohomologyDecomposition.cohAdd_holds : CohomologyDecomposition.CohAdd := by
  intro k k' G _ _ _ N N' φ hφ j h
  cases j with
  | zero =>
    rw [CohomologyVanishingTransport.van_zero] at h ⊢
    intro f' hf'
    have h0 := h (fun x => φ.symm (f' x)) (by
      funext y; apply φ.injective
      have := congrFun (CohomologyVanishingTransport.dmap N N' φ hφ 0 (fun x => φ.symm (f' x))) y
      simp only [AddEquiv.apply_symm_apply] at this
      rw [← this, hf']
      exact (map_zero φ).symm)
    funext x
    have := congrFun h0 x
    simp only [Pi.zero_apply] at this ⊢
    rw [← φ.apply_symm_apply (f' x), this, map_zero]
  | succ j =>
    rw [CohomologyVanishingTransport.van_succ] at h ⊢
    intro f' hf'
    obtain ⟨g, hg⟩ := h (fun x => φ.symm (f' x)) (by
      funext y; apply φ.injective
      have := congrFun (CohomologyVanishingTransport.dmap N N' φ hφ (j + 1) (fun x => φ.symm (f' x))) y
      simp only [AddEquiv.apply_symm_apply] at this
      rw [← this, hf']
      exact (map_zero φ).symm)
    refine ⟨fun x => φ (g x), ?_⟩
    rw [CohomologyVanishingTransport.dmap N N' φ hφ j g]
    funext y; rw [hg]; simp
end AutomorphicCohomology
end
end
section

open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa localComponentGL)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace IdempotentMatrixProjection
def eS {L : Fld} [NumberField L] (l : ℕ) : AutomorphicRepresentationsGL.FiniteAdeles₄ L := ⟨fun w => if w ∈ UnitaryTraceFormula.ovP L l then 1 else 0, Filter.Eventually.of_forall fun w => by
  show (if w ∈ UnitaryTraceFormula.ovP L l then (1 : Fv L w) else 0) ∈ _
  split_ifs
  · exact one_mem _
  · exact zero_mem _⟩
theorem eval_adelicElement {L : Fld} [NumberField L] (l : ℕ) (w : Pl L) : AutomorphicRepresentationsGL.ev w (eS l (L := L)) = if w ∈ UnitaryTraceFormula.ovP L l then 1 else 0 := rfl
def phi {L : Fld} [NumberField L] (m l : ℕ) (M : Matrix (Fin m) (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) : Matrix (Fin m) (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ L) := (eS l : AutomorphicRepresentationsGL.FiniteAdeles₄ L) • M + (1 - (eS l : AutomorphicRepresentationsGL.FiniteAdeles₄ L)) • 1
theorem phi_map {L : Fld} [NumberField L] (m l : ℕ) (M : Matrix (Fin m) (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) (w : Pl L) :
    (phi m l M).map (AutomorphicRepresentationsGL.ev w) = if w ∈ UnitaryTraceFormula.ovP L l then M.map (AutomorphicRepresentationsGL.ev w) else 1 := by
  ext a b
  simp only [phi, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, map_sub, map_one, eval_adelicElement]
  split_ifs with hw
  · simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w)]
  · simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w)]
theorem matExt {L : Fld} [NumberField L] (m : ℕ) {M M' : Matrix (Fin m) (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ L)} (h : ∀ w, M.map (AutomorphicRepresentationsGL.ev w) = M'.map (AutomorphicRepresentationsGL.ev w)) : M = M' :=
  Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun w => congrFun (congrFun (h w) a) b
def phiMonoidHom {L : Fld} [NumberField L] (m l : ℕ) : Matrix (Fin m) (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* Matrix (Fin m) (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ L) where
  toFun := phi m l
  map_one' := matExt m fun w => by
    rw [phi_map, Matrix.map_one _ (map_zero _) (map_one _)]; split_ifs <;> rfl
  map_mul' M N := matExt m fun w => by
    rw [Matrix.map_mul (f := AutomorphicRepresentationsGL.ev w), phi_map, phi_map, phi_map]
    split_ifs
    · exact Matrix.map_mul (f := AutomorphicRepresentationsGL.ev w)
    · exact (mul_one 1).symm
end IdempotentMatrixProjection
theorem CohomologyDecomposition.lPart_holds : CohomologyDecomposition.ExistsAdelicPartAtL := by
  intro L _ m l _ v
  refine ⟨Units.map (IdempotentMatrixProjection.phiMonoidHom m l) v, fun w hw => Units.ext ?_, fun w hw => Units.ext ?_⟩
  · show (IdempotentMatrixProjection.phi m l (v : Matrix (Fin m) (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ L))).map (AutomorphicRepresentationsGL.ev w) = (v : Matrix (Fin m) (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ L)).map (AutomorphicRepresentationsGL.ev w)
    rw [IdempotentMatrixProjection.phi_map, if_pos hw]
  · show (IdempotentMatrixProjection.phi m l (v : Matrix (Fin m) (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ L))).map (AutomorphicRepresentationsGL.ev w) = 1
    rw [IdempotentMatrixProjection.phi_map, if_neg hw]
end AutomorphicCohomology
end
end
section

open CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace DoubleCosetRepresentatives
variable {G Q Y : Type} [Group G] [Group Q] [MulAction G Y] [MulAction Q Y] [SMulCommClass G Q Y] (H : Subgroup G)
def rel : Setoid Y where
  r y y' := ∃ h ∈ H, ∃ q : Q, y' = q • h • y
  iseqv := ⟨fun y => ⟨1, H.one_mem, 1, by simp⟩,
    fun {y y'} ⟨h, hh, q, e⟩ => ⟨h⁻¹, H.inv_mem hh, q⁻¹, by rw [e, smul_comm h⁻¹ q, inv_smul_smul, inv_smul_smul]⟩,
    fun {y y' y''} ⟨h, hh, q, e⟩ ⟨h', hh', q', e'⟩ => ⟨h' * h, H.mul_mem hh' hh, q' * q, by
      rw [e', e, smul_comm h' q, mul_smul q' q, mul_smul h' h]⟩⟩
def rep (o : Quotient (rel (Y := Y) (Q := Q) H)) : Y := o.out
theorem rep_rel (y : Y) : ∃ h ∈ H, ∃ q : Q, y = q • h • rep H (Q := Q) ⟦y⟧ := Quotient.mk_out (s := rel (Q := Q) H) y
theorem mk_eq (o : Quotient (rel (Y := Y) (Q := Q) H)) {h : G} (hh : h ∈ H) (q : Q) :
    (⟦q • h • rep H o⟧ : Quotient (rel (Y := Y) (Q := Q) H)) = o := by
  exact (Quotient.sound (show (rel (Y := Y) (Q := Q) H).r (rep H o) (q • h • rep H o) from ⟨h, hh, q, rfl⟩)).symm.trans
    (Quotient.out_eq o)
variable (hfree : ∀ (q : Q) (y : Y), q • y = y → q = 1)
include hfree in
theorem uniq {q q' : Q} {y : Y} (h : q • y = q' • y) : q = q' := by
  have : (q'⁻¹ * q) • y = y := by rw [mul_smul, h, inv_smul_smul]
  exact (inv_mul_eq_one.1 (hfree _ _ this)).symm
def stab (y : Y) : Subgroup G where
  carrier := {g | g ∈ H ∧ ∃ q : Q, g • y = q • y}
  mul_mem' := fun {a b} ⟨ha, qa, ea⟩ ⟨hb, qb, eb⟩ => ⟨H.mul_mem ha hb, qb * qa, by rw [mul_smul, eb, smul_comm, ea, mul_smul]⟩
  one_mem' := ⟨H.one_mem, 1, by simp⟩
  inv_mem' := fun {a} ⟨ha, qa, ea⟩ => ⟨H.inv_mem ha, qa⁻¹, by
    have : qa • a⁻¹ • y = y := by rw [← smul_comm, ← ea, inv_smul_smul]
    exact eq_inv_smul_iff.2 this⟩
theorem stab_le (y : Y) : stab (Q := Q) H y ≤ H := fun g hg => hg.1
def kq (y : Y) (s : stab (Q := Q) H y) : Q := Classical.choose s.2.2
theorem kq_stabilizer_spec (y : Y) (s : stab (Q := Q) H y) : (s : G) • y = kq (Q := Q) H y s • y := Classical.choose_spec s.2.2
include hfree in
def kap (y : Y) : stab (Q := Q) H y →* Q where
  toFun s := (kq H y s)⁻¹
  map_one' := by
    have h1 := kq_stabilizer_spec (Q := Q) H y 1
    rw [OneMemClass.coe_one, one_smul] at h1
    rw [inv_eq_one]; exact uniq hfree (y := y) (by rw [← h1, one_smul])
  map_mul' s t := by
    have hs := kq_stabilizer_spec (Q := Q) H y s
    have ht := kq_stabilizer_spec (Q := Q) H y t
    have hst := kq_stabilizer_spec (Q := Q) H y (s * t)
    rw [← mul_inv_rev, inv_inj]
    refine uniq hfree (y := y) ?_
    rw [← hst, mul_smul, Subgroup.coe_mul, mul_smul, ht, smul_comm, hs]
include hfree in
theorem kap_spec (y : Y) (s : stab (Q := Q) H y) : (s : G) • y = (kap H hfree y s)⁻¹ • y := by
  rw [show kap H hfree y s = (kq H y s)⁻¹ from rfl, inv_inv]
  exact kq_stabilizer_spec H y s
include hfree in
theorem kap_inv (y : Y) (s : stab (Q := Q) H y) : (s : G)⁻¹ • y = kap H hfree y s • y := by
  rw [inv_smul_eq_iff, smul_comm, kap_spec H hfree y s, smul_inv_smul]
end DoubleCosetRepresentatives
end AutomorphicCohomology
end
end
section

open CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace DecompositionMapInjective
open DoubleCosetRepresentatives
variable {k G Q Y V : Type} [CommRing k] [Group G] [Group Q] [MulAction G Y] [MulAction Q Y] [SMulCommClass G Q Y]
  [AddCommGroup V] [Module k V] (θ : Representation k Q V) (H : Subgroup G) (hfree : ∀ (q : Q) (y : Y), q • y = y → q = 1)
abbrev OrbitStabilizerSubgroup (o : Quotient (rel (Y := Y) (Q := Q) H)) : Subgroup H := (stab (Q := Q) H (rep H o)).subgroupOf H
abbrev eS (o : Quotient (rel (Y := Y) (Q := Q) H)) : OrbitStabilizerSubgroup H o ≃* stab (Q := Q) H (rep H o) :=
  Subgroup.subgroupOfEquivOfLe (stab_le H _)
abbrev Ap (o : Quotient (rel (Y := Y) (Q := Q) H)) : Rep.{0} k (OrbitStabilizerSubgroup H o) :=
  Rep.of ((θ.comp (kap H hfree (rep H o))).comp (eS H o).toMonoidHom)
abbrev OrbitCoinducedModule (o : Quotient (rel (Y := Y) (Q := Q) H)) : Rep.{0} k H := Rep.coind (OrbitStabilizerSubgroup H o).subtype (Ap θ H hfree o)
theorem eS_coe_orbit (o : Quotient (rel (Y := Y) (Q := Q) H)) (g : OrbitStabilizerSubgroup H o) : ((eS H o g : stab (Q := Q) H (rep H o)) : G) = ((g : H) : G) :=
  Subgroup.subgroupOfEquivOfLe_apply_coe _ _
def pl (o : Quotient (rel (Y := Y) (Q := Q) H)) :
    CohomologyDecomposition.eqV (Y := Y) θ →ₗ[k] Representation.coindV (OrbitStabilizerSubgroup H o).subtype (Ap θ H hfree o).ρ where
  toFun Φ := ⟨fun x : H => Φ.1 ((x : G)⁻¹ • rep H o), fun g h => by
    show Φ.1 ((((g : H) * h : H) : G)⁻¹ • rep H o) = θ (kap H hfree (rep H o) (eS H o g)) (Φ.1 (((h : H) : G)⁻¹ • rep H o))
    rw [Subgroup.coe_mul, mul_inv_rev, mul_smul, ← eS_coe_orbit, kap_inv H hfree, smul_comm]
    exact Φ.2 _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem auxMap_apply (o : Quotient (rel (Y := Y) (Q := Q) H)) (Φ : CohomologyDecomposition.eqV (Y := Y) θ) (x : H) :
    (pl θ H hfree o Φ).1 x = Φ.1 ((x : G)⁻¹ • rep H o) := rfl
def pmap (o : Quotient (rel (Y := Y) (Q := Q) H)) : Rep.res H.subtype (CohomologyDecomposition.eqRep (G := G) (Y := Y) θ) ⟶ OrbitCoinducedModule θ H hfree o :=
  Rep.ofHom { toLinearMap := pl θ H hfree o, isIntertwining' := fun γ => LinearMap.ext fun Φ => Subtype.ext (funext fun x => by
    show Φ.1 (((γ : H) : G)⁻¹ • ((x : H) : G)⁻¹ • rep H o) = Φ.1 ((((x * γ : H)) : G)⁻¹ • rep H o)
    rw [Subgroup.coe_mul, mul_inv_rev, mul_smul]) }
theorem pmap_apply (o : Quotient (rel (Y := Y) (Q := Q) H)) (Φ : CohomologyDecomposition.eqV (Y := Y) θ) (x : H) :
    ((pmap θ H hfree o).hom Φ).1 x = Φ.1 ((x : G)⁻¹ • rep H o) := rfl
theorem val_eq (Φ : CohomologyDecomposition.eqV (Y := Y) θ) (o : Quotient (rel (Y := Y) (Q := Q) H)) {h : G} (hh : h ∈ H) (q : Q) :
    Φ.1 (q • h • rep H o) = θ q (((pmap θ H hfree o).hom Φ).1 ⟨h⁻¹, H.inv_mem hh⟩) := by
  rw [Φ.2, pmap_apply]
  show _ = θ q (Φ.1 (h⁻¹⁻¹ • rep H o))
  rw [inv_inv]
theorem pmap_inj : Function.Injective fun (Φ : CohomologyDecomposition.eqV (Y := Y) θ) (o : Quotient (rel (Y := Y) (Q := Q) H)) =>
    (pmap θ H hfree o).hom Φ := by
  intro Φ Φ' e
  refine Subtype.ext (funext fun y => ?_)
  obtain ⟨h, hh, q, hy⟩ := rep_rel H (Q := Q) y
  have e' : (pmap θ H hfree ⟦y⟧).hom Φ = (pmap θ H hfree ⟦y⟧).hom Φ' := congrFun e ⟦y⟧
  rw [hy, val_eq θ H hfree Φ _ hh, val_eq θ H hfree Φ' _ hh, e']
end DecompositionMapInjective
end AutomorphicCohomology
end
end
section

open CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace DecompositionMapInverse
open DoubleCosetRepresentatives DecompositionMapInjective
variable {k G Q Y V : Type} [CommRing k] [Group G] [Group Q] [MulAction G Y] [MulAction Q Y] [SMulCommClass G Q Y]
  [AddCommGroup V] [Module k V] (θ : Representation k Q V) (H : Subgroup G) (hfree : ∀ (q : Q) (y : Y), q • y = y → q = 1)
  (F : ∀ o : Quotient (rel (Y := Y) (Q := Q) H), Representation.coindV (OrbitStabilizerSubgroup H o).subtype (Ap θ H hfree o).ρ)
theorem wd (o : Quotient (rel (Y := Y) (Q := Q) H)) {h h' : G} (hh : h ∈ H) (hh' : h' ∈ H) (q q' : Q)
    (e : q • h • rep H o = q' • h' • rep H o) :
    θ q ((F o).1 ⟨h⁻¹, H.inv_mem hh⟩) = θ q' ((F o).1 ⟨h'⁻¹, H.inv_mem hh'⟩) := by
  have hs : (h'⁻¹ * h) • rep H o = (q⁻¹ * q') • rep H o := by
    have e1 : h • rep H o = (q⁻¹ * q') • h' • rep H o := by rw [mul_smul, ← e, inv_smul_smul]
    rw [mul_smul, e1, smul_comm h'⁻¹ (q⁻¹ * q'), inv_smul_smul]
  let sS : stab (Q := Q) H (rep H o) := ⟨h'⁻¹ * h, H.mul_mem (H.inv_mem hh') hh, q⁻¹ * q', hs⟩
  have hk : kap H hfree (rep H o) sS = q'⁻¹ * q := by
    have h1 := kap_spec H hfree (rep H o) sS
    have h2 := uniq hfree (h1.symm.trans hs)
    rw [← inv_inv (kap H hfree (rep H o) sS), h2, mul_inv_rev, inv_inv]
  let g : OrbitStabilizerSubgroup H o := (eS H o).symm sS⁻¹
  have hF := (F o).2 g ⟨h'⁻¹, H.inv_mem hh'⟩
  have e2 : (OrbitStabilizerSubgroup H o).subtype g * (⟨h'⁻¹, H.inv_mem hh'⟩ : H) = ⟨h⁻¹, H.inv_mem hh⟩ := Subtype.ext (by
    show (((eS H o).symm sS⁻¹ : H) : G) * h'⁻¹ = h⁻¹
    rw [← eS_coe_orbit, MulEquiv.apply_symm_apply]
    show (h'⁻¹ * h)⁻¹ * h'⁻¹ = h⁻¹
    group)
  rw [e2] at hF
  have hρ : (Ap θ H hfree o).ρ g = θ (kap H hfree (rep H o) sS⁻¹) := by
    show θ (kap H hfree (rep H o) ((eS H o) ((eS H o).symm sS⁻¹))) = _
    rw [MulEquiv.apply_symm_apply]
  rw [hF, hρ, map_inv, hk, ← Module.End.mul_apply, ← map_mul]
  congr 2; group
def val (o : Quotient (rel (Y := Y) (Q := Q) H)) (y : Y) : V :=
  if hy : ∃ h ∈ H, ∃ q : Q, y = q • h • rep H o then
    θ (Classical.choose (Classical.choose_spec hy).2) ((F o).1 ⟨(Classical.choose hy)⁻¹, H.inv_mem (Classical.choose_spec hy).1⟩)
  else 0
theorem val_spec (o : Quotient (rel (Y := Y) (Q := Q) H)) {h : G} (hh : h ∈ H) (q : Q) :
    val θ H hfree F o (q • h • rep H o) = θ q ((F o).1 ⟨h⁻¹, H.inv_mem hh⟩) := by
  have hy : ∃ h' ∈ H, ∃ q' : Q, q • h • rep H o = q' • h' • rep H o := ⟨h, hh, q, rfl⟩
  rw [val, dif_pos hy]
  exact wd θ H hfree F o (Classical.choose_spec hy).1 hh _ _ (Classical.choose_spec (Classical.choose_spec hy).2).symm
def gluedFunction (y : Y) : V := val θ H hfree F ⟦y⟧ y
theorem gluedFunction_spec (o : Quotient (rel (Y := Y) (Q := Q) H)) {h : G} (hh : h ∈ H) (q : Q) :
    gluedFunction θ H hfree F (q • h • rep H o) = θ q ((F o).1 ⟨h⁻¹, H.inv_mem hh⟩) := by
  unfold gluedFunction; rw [mk_eq H o hh q, val_spec θ H hfree F o hh]
theorem gluedFunction_mem_eqV : gluedFunction θ H hfree F ∈ CohomologyDecomposition.eqV θ := by
  intro q₀ y
  obtain ⟨h, hh, q, hy⟩ := rep_rel H (Q := Q) y
  have key : gluedFunction θ H hfree F (q₀ • q • h • rep (Q := Q) H ⟦y⟧) = θ q₀ (gluedFunction θ H hfree F (q • h • rep (Q := Q) H ⟦y⟧)) := by
    rw [← mul_smul, gluedFunction_spec θ H hfree F _ hh, gluedFunction_spec θ H hfree F _ hh, map_mul, Module.End.mul_apply]
  rw [← hy] at key; exact key
end DecompositionMapInverse
end AutomorphicCohomology
end
end
section

open CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace DecompositionMapSurjective
open DoubleCosetRepresentatives DecompositionMapInjective
variable {k G Q Y V : Type} [CommRing k] [Group G] [Group Q] [MulAction G Y] [MulAction Q Y] [SMulCommClass G Q Y]
  [AddCommGroup V] [Module k V] (θ : Representation k Q V) (H : Subgroup G) (hfree : ∀ (q : Q) (y : Y), q • y = y → q = 1)
theorem pmap_surj : Function.Surjective fun (Φ : CohomologyDecomposition.eqV (Y := Y) θ) (o : Quotient (rel (Y := Y) (Q := Q) H)) =>
    (pmap θ H hfree o).hom Φ := by
  intro F
  refine ⟨⟨DecompositionMapInverse.gluedFunction θ H hfree F, DecompositionMapInverse.gluedFunction_mem_eqV θ H hfree F⟩, funext fun o => Subtype.ext (funext fun x => ?_)⟩
  show DecompositionMapInverse.gluedFunction θ H hfree F (((x : H) : G)⁻¹ • rep H o) = (F o).1 x
  have h1 := DecompositionMapInverse.gluedFunction_spec θ H hfree F o (H.inv_mem x.2) 1
  rw [one_smul, map_one, Module.End.one_apply] at h1
  rw [h1]; exact congrArg (fun u => (F o).1 u) (Subtype.ext (inv_inv ((x : H) : G)))
theorem van (j : ℕ) (o : Quotient (rel (Y := Y) (Q := Q) H))
    (h0 : ∀ x : groupCohomology (Rep.of (θ.comp (kap H hfree (rep H o)))) j, x = 0) :
    ∀ z : groupCohomology (OrbitCoinducedModule θ H hfree o) j, z = 0 := by
  have hA : ∀ z : groupCohomology (Ap θ H hfree o) j, z = 0 := by
    obtain ⟨e1⟩ := AutomorphicCohomology.cohIso_holds.1 k (stab (Q := Q) H (rep H o)) (OrbitStabilizerSubgroup H o) (eS H o).symm
      (Rep.of (θ.comp (kap H hfree (rep H o)))) (Ap θ H hfree o) (LinearEquiv.refl k V) (fun γ x => by
        show θ (kap H hfree (rep H o) γ) x = θ (kap H hfree (rep H o) ((eS H o) ((eS H o).symm γ))) x
        rw [MulEquiv.apply_symm_apply]) j
    intro z
    apply e1.symm.injective
    rw [map_zero]; exact h0 _
  intro z
  apply (ModuleCat.mono_iff_injective (groupCohomology.coindIso (Ap θ H hfree o) j).hom).1 inferInstance
  rw [map_zero]; exact hA _
end DecompositionMapSurjective
theorem CohomologyDecomposition.decCoh_holds : CohomologyDecomposition.DecCoh := by
  intro k G Q Y V _ _ _ _ _ _ _ _ θ H j hfree exists_opens_agree_mem
  have hb : Function.Bijective fun (Φ : CohomologyDecomposition.eqV (Y := Y) θ) (o : Quotient (DoubleCosetRepresentatives.rel (Y := Y) (Q := Q) H)) =>
      (DecompositionMapInjective.pmap θ H hfree o).hom Φ := ⟨DecompositionMapInjective.pmap_inj θ H hfree, DecompositionMapSurjective.pmap_surj θ H hfree⟩
  obtain ⟨e⟩ := AutomorphicCohomology.cohIso_holds.2.2 k H (Quotient (DoubleCosetRepresentatives.rel (Y := Y) (Q := Q) H))
    (Rep.res H.subtype (CohomologyDecomposition.eqRep (G := G) (Y := Y) θ)) (DecompositionMapInjective.OrbitCoinducedModule θ H hfree) (DecompositionMapInjective.pmap θ H hfree) hb j
  intro x
  apply e.injective
  rw [map_zero]
  funext o
  exact DecompositionMapSurjective.van θ H hfree j o (exists_opens_agree_mem _ _ _ (fun h => Iff.rfl) (DoubleCosetRepresentatives.kap_spec H hfree _)) _
end AutomorphicCohomology
end
end
section

namespace AutomorphicCohomology
theorem inducedCohomologyVanishing_holds : CohomologicalDimensionGL.InducedCohomologyVanishing :=
  CohomologyDecomposition.inducedCohomologyVanishing_of_additivity CohomologyDecomposition.cohAdd_holds CohomologyDecomposition.decCoh_holds CohomologyDecomposition.lPart_holds
end AutomorphicCohomology
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev transl)
open NormFunctor (LvJ levelAwayFromPrime opS IsHyperspecialOutsideLevel IwahoriPowerSubgroupPi piQ diamondElementPi)
open Classicality Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace InducedModuleOperators
def InducedPolynomialModule₂ : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp =>
  ∀ (E : Cf l) [Algebra (OE E) A] (Sn : ℕ → Finset (Pl L)) (e : ∀ n, WeightedShifting.IxG m (Sn n) → 𝒬.I n),
  FiniteDimensional ℚ_[l] E → (∀ n x, ix n (e n x) = (x.1.1, x.2.1.val, x.2.2)) → (∀ n, S ⊆ Sn n ∧ ∀ i, Λ.w n i ∈ Sn n) →
  ∀ a : FiniteCoefficientModule A P.Δ, ∃ (k₀ : ℕ) (mm₀ : Pl L → ℕ), ∀ n, (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥ → ∀ mm : Pl L → ℕ,
    (∀ w ∈ S, mm₀ w ≤ mm w) → (∀ i, 1 ≤ mm (Λ.w n i)) →
    ∀ a' : (Level.triv (OE E) (LevelAnnihilationClasses.kmm m (Sn n) mm)).Act (LevelAnnihilationClasses.SphericalOperatorRing m (Sn n) E), LevelAnnihilationClasses.IsDblA a' →
    letI : Module (OE E) a.X := Module.compHom a.X (algebraMap (OE E) A)
    ∃ (K : Subgroup (GLa L m)) (κ : Representation A K a.X) (ev : (indRep P (Pk.𝒞.F n) a).V →+ (GLa L m → a.X)),
      IsInducedFunctionModule (rationalToAdelicGL₅ L m) K κ (indRep P (Pk.𝒞.F n) a) ev ∧ LevelAnnihilationClasses.kmm m (Sn n) mm ≤ K ∧
      (∀ k ∈ K, ∀ x ∈ LevelAnnihilationClasses.kmm m (Sn n) mm, k * x * k⁻¹ ∈ LevelAnnihilationClasses.kmm m (Sn n) mm) ∧
      (∀ k : K, k.1 ∈ LevelAnnihilationClasses.kmm m (Sn n) mm → κ k = 1) ∧ (∀ v : a.X, (l : A) ^ k₀ • v = 0) ∧
      (∀ s, ∀ k ∈ K, MonoidAlgebra.single k (1 : OE E) * a'.op s - a'.op s * MonoidAlgebra.single k 1 ∈
        (Level.triv (OE E) (LevelAnnihilationClasses.kmm m (Sn n) mm)).ideal) ∧
      ∀ r x, ev (LevelAnnihilationClasses.fK 𝒬 J σ E (Sn n) n (e n) r • x) = transl a.X (a'.op r) (ev x)
end InducedModuleOperators
end AutomorphicCohomology
end
end
