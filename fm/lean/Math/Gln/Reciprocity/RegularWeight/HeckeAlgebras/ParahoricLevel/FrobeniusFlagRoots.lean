import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.BlockDiagonalBasis
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.LocalDegree
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.ResidueDegreeElements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.Transport
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.FrobeniusInertiaField
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.PeriodMatrixLaws
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.IsobaricTwists.Ramanujan
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.CrystallineCase
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SplittingModule
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.PlacesOverPrime
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DegreeShifting.PrecisionReduction
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.IntegralCrystallineCharacters
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.LocalToGlobal
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.ConjugatePartition
import Gln.Reciprocity.RegularWeight.Statements.ChangeOfWeight.GaloisDatum
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightChains.GaloisDatum
section

open scoped Matrix Classical
open PadicHodge

namespace SemistableCompatibility.FrobeniusFlagRoots
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem diag_root {n : ℕ} {M : Matrix (Fin n) (Fin n) (Qp p)} (hT : M.BlockTriangular id) (i : Fin n) :
    M.charpoly.IsRoot (M i i) := by
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
  have hS : (Matrix.scalar (Fin n) (M i i) - M).BlockTriangular id := by
    rw [Matrix.scalar_apply]; exact (Matrix.blockTriangular_diagonal _).sub hT
  rw [Matrix.det_of_isUpperTriangular hS]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem root_adm {n : ℕ} {H : Subgroup (Γ p)} {f : ℕ} {ρ : LRep p n} {α : Fin n → Qp p}
    (h : IsStableFlagFrobeniusEigenvalues H f ρ α) {r : Γ p → Matrix (Fin n) (Fin n) (Qp p)} {N : Matrix (Fin n) (Fin n) (Qp p)}
    (hw : IsWeilDeligneRepOf H ρ r N) {g : Γ p} (hg : g ∈ H) (hd : Deg g 0 f) (i : Fin n) : (r g).charpoly.IsRoot (α i) := by
  have h2 := h.2 r N hw
  obtain ⟨-, Y, hY, -⟩ := h2
  obtain ⟨hT, hD⟩ := hY g hg hd
  have hw' : InWeilGroup g := ⟨0, f, hd⟩
  have hu : IsUnit (r g) := ((SemistableCompatibility.A.weilDeligneLaws_holds p).str n H ρ r N hw).2.1 g hg hw'
  set M : Matrix (Fin n) (Fin n) (Qp p) := Y⁻¹.val * r g * Y.val with hM
  have hMu : IsUnit M := ((Units.isUnit Y⁻¹).mul hu).mul (Units.isUnit Y)
  have hdet : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).1 hMu).ne_zero
  have hdet' : (∏ j, M j j) ≠ 0 := by rwa [Matrix.det_of_isUpperTriangular hT] at hdet
  have hne : ∀ j, M j j ≠ 0 := fun j => Finset.prod_ne_zero_iff.1 hdet' j (Finset.mem_univ j)
  have hD' : ∀ j : Fin n, (∏ l : Fin n, if l.val < j.castSucc.val then α l else 1) * M j j =
      ∏ l : Fin n, if l.val < j.succ.val then α l else 1 := fun j => hD j
  have e : α = fun j => M j j := SemistableCompatibility.TupleSwapPath.diag_eq α (fun j => M j j) hne hD'
  have ec : M.charpoly = (r g).charpoly := by
    rw [hM, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  rw [← ec, e]
  exact diag_root hT i

theorem frob_pow {n : ℕ} {H₀ : Subgroup (Γ p)} {ρ₀ : LRep p n} {r₀ : Γ p → Matrix (Fin n) (Fin n) (Qp p)}
    {N₀ : Matrix (Fin n) (Fin n) (Qp p)} (hs : SSt H₀ ρ₀) (hwd : IsWeilDeligneRepOf H₀ ρ₀ r₀ N₀) {φ : Γ p} {f₀ : ℕ}
    (hφ : φ ∈ H₀) (hd₀ : Deg φ 0 f₀) (hf₀ : PeriodModule.RDx H₀ f₀) {h : Γ p} {f : ℕ} (hh : h ∈ H₀) (hd : Deg h 0 f)
    (hf : 0 < f) : ∃ k, 0 < k ∧ r₀ h = r₀ φ ^ k := by
  obtain ⟨hm, hI⟩ := SemistableCompatibility.RankOneWeilDeligne.wd_props (SemistableCompatibility.A.weilDeligneLaws_holds p) hs hwd
  have rd : EichlerShimuraIwahori.ResidueFieldDegreeDivides H₀ f := ⟨hf, fun x hx hn => by
    have := hd x hn
    rwa [hx h hh, pow_zero, pow_one] at this⟩
  obtain ⟨k, rfl⟩ := hf₀.2 f rd
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hf)
  refine ⟨k, hk, ?_⟩
  have d1 : Deg (φ ^ k) (0 * k) (f₀ * k) := PhiModuleTheory.G.DegreeDeterminantNorm.deg_pow hd₀ k
  have d2 := SemistableCompatibility.WeilGroupFrobeniusDegree.deg_inv d1
  have d3 := SemistableCompatibility.WeilGroupFrobeniusDegree.deg_mul hd d2
  have d4 : Deg (h * (φ ^ k)⁻¹) 0 0 := PhiModuleTheory.G.DegreeDeterminantNorm.deg_cancel (f₀ * k) (by simpa using d3)
  have hx : h * (φ ^ k)⁻¹ ∈ H₀ := H₀.mul_mem hh (H₀.inv_mem (H₀.pow_mem hφ k))
  have e : h = h * (φ ^ k)⁻¹ * φ ^ k := by group
  rw [e, hm _ hx _ (H₀.pow_mem hφ k) ⟨0, 0, d4⟩ ⟨_, _, d1⟩, hI _ hx d4, Matrix.one_mul,
    SemistableCompatibility.RankOneWeilDeligne.r_pow' hm hI hφ hd₀ k]

theorem adm_mem {n : ℕ} {H₀ H : Subgroup (Γ p)} {ρ₀ ρ : LRep p n} {r₀ : Γ p → Matrix (Fin n) (Fin n) (Qp p)}
    {N₀ : Matrix (Fin n) (Fin n) (Qp p)} (hs : SSt H₀ ρ₀) (hwd : IsWeilDeligneRepOf H₀ ρ₀ r₀ N₀) {φ : Γ p} {f₀ : ℕ}
    (hφ : φ ∈ H₀) (hd₀ : Deg φ 0 f₀) (hf₀ : PeriodModule.RDx H₀ f₀) {E : PadicCoeffField p}
    (hE : ∀ β, (r₀ φ).charpoly.IsRoot β → β ∈ E) (o : IsOpen (H : Set (Γ p))) (γ : Γ p) (X : GL (Fin n) (Qp p))
    (hc : ∀ g ∈ H, γ⁻¹ * g * γ ∈ H₀) (he : ∀ g ∈ H, ρ g = X * ρ₀ (γ⁻¹ * g * γ) * X⁻¹) :
    SSt H ρ ∧ ∀ f, PeriodModule.RDx H f → ∀ α, IsStableFlagFrobeniusEigenvalues H f ρ α → ∀ i, α i ∈ E := by
  obtain ⟨-, hS, -, -, hW⟩ := (PadicHodge.local_admissibility_laws p).res n H₀ H ρ₀ ρ X γ o hc he
  refine ⟨hS hs, fun f hf α hα i => ?_⟩
  obtain ⟨g, hg, hd⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex o hf
  have hr := root_adm hα (hW r₀ N₀ hwd) hg hd i
  have hd' : Deg (γ⁻¹ * g * γ) 0 f := by
    have := (EichlerShimuraIwahori.LocalPropertyConjugation.deg_conj (s := γ⁻¹) (g := g) (a := 0) (b := f)).2 hd
    rwa [inv_inv] at this
  obtain ⟨k, hk, ek⟩ := frob_pow hs hwd hφ hd₀ hf₀ (hc g hg) hd' hf.1.1
  rw [ek] at hr
  obtain ⟨β, hβ, eβ⟩ := DeRhamReciprocity.F.LocalFrobeniusWeights.CharpolyRootPowers.root_pow (r₀ φ) hk hr
  rw [eβ]
  exact pow_mem (hE β hβ) k

end
end SemistableCompatibility.FrobeniusFlagRoots
end
section
open scoped Classical NumberField
open CharactersWithLocalConditions LocalLiftingRing NumberField Polynomial
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
noncomputable section
namespace SemistableCompatibility
namespace InitialPurity

theorem root_hp {s : Multiset ℂ} {c x : ℂ} (h : ((s.map fun α => X - C (c * α)).prod).IsRoot x) :
    ∃ α ∈ s, x = c * α := by
  rw [IsRoot, eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map] at h
  obtain ⟨α, hα, e⟩ := Multiset.mem_map.1 h
  refine ⟨α, hα, ?_⟩
  simp only [Function.comp, eval_sub, eval_X, eval_C] at e
  exact sub_eq_zero.1 e

theorem sat_one {p N : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {L : Fld} [NumberField L] [IsCMField L] {μ' : HodgeTateWeightFamily p}
    {R' : Rep N (Ol p)} {π : Cusp L (Fin N)} (n0 : 0 < N) (aut : DeRhamReciprocity.IsAttachedToUnitaryCuspForm False L ι (AutomorphyLifting.E.hf N) μ' R' π)
    {w : Pl L} (hs : (π.loc w).Sph) {z : ℂ} (hz : z ∈ AutomorphicTensorProduct.sat (π.loc w)) : ‖z‖ = 1 := by
  obtain ⟨j⟩ : Nonempty (Qb →+* Ql p) := ⟨(IsAlgClosed.lift (R := ℚ) (S := Qb) (M := Ql p)).toRingHom⟩
  refine (UnitaryTraceFormula.TwistInfinitesimalCharacter.mod_one CyclicBaseChange.Top.inn CyclicBaseChange.Top.pInf CyclicBaseChange.Top.exponentDictionary_holds (AutomorphicTensorProduct.cf π n0) aut.uni
    ⟨PolarisedDeformation.rsC L (ι.toRingHom.comp j), fun a ha b hb => ?_⟩).1 w hs z hz
  have e : CyclicBaseChange.exI (PolarisedDeformation.rsC L (ι.toRingHom.comp j)) (AutomorphicTensorProduct.cf π n0) = (π.inf (PolarisedDeformation.rsC L (ι.toRingHom.comp j))).map (·.re) := rfl
  rw [e, aut.inf j, Multiset.map_map] at ha hb
  obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hb
  refine ⟨y - x, ?_⟩
  simp only [Function.comp, Complex.sub_re, Complex.div_re, Complex.intCast_re, Complex.intCast_im]
  push_cast
  ring

theorem seedPure {p N : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {L : Fld} [NumberField L] [IsCMField L]
    {μ' : HodgeTateWeightFamily p} {R' : Rep N (Ol p)} {π : Cusp L (Fin N)} {S : Finset (Pl L)} (n1 : 1 < N)
    (aut : DeRhamReciprocity.IsAttachedToUnitaryCuspForm False L ι (AutomorphyLifting.E.hf N) μ' R' π) (sph : ∀ w ∉ S, (π.loc w).Sph)
    (offp : ∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → (p : Zb) ∉ P)
    (mat : ∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L P R' (UnitaryTraceFormula.NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (π.loc w)))) : ChangeOfWeight.SeedPure ι L S R' := by
  intro w hw P φ hP hφ α hα
  have hr : (UnitaryTraceFormula.NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (π.loc w))).IsRoot (ι α) := by
    rw [← (mat w hw P hP).2 φ hφ]
    exact hα.map
  obtain ⟨z, hz, e⟩ := root_hp hr
  have z1 := sat_one (by omega) aut (sph w hw) hz
  have q0 : (0 : ℝ) < SymplecticTransfer.qv w := by linarith [BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ w]
  rw [e, norm_mul, z1, mul_one, Complex.norm_cpow_eq_rpow_re_of_pos q0]
  have r : (((N : ℂ) - 1) / 2).re = (((N - 1 : ℕ) : ℝ)) / 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    simp
  rw [r, ← Real.rpow_natCast _ 2, ← Real.rpow_mul q0.le, ← Real.rpow_natCast]
  congr 1
  push_cast
  ring

end InitialPurity
end SemistableCompatibility
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions LocalLiftingRing
open AutomorphyLiftingStatement hiding Pl

noncomputable section
namespace SemistableCompatibility.InitialAutomorphicPoint

theorem seedP {p N : ℕ} [Fact p.Prime] {K : Fld} [FiniteDimensional ℚ K] {μ' : HodgeTateWeightFamily p} {R' : Rep N (Ol p)}
    (rep' : IsRep (Gal K) R') (dr : SemistableCompatibility.DrW K μ' R') : ∃ (Z' : Fld) (E₃ : Cf p), FiniteDimensional ℚ Z' ∧
      FiniteDimensional ℚ_[p] E₃ ∧ ∀ L' : Fld, K ≤ L' → FiniteDimensional ℚ L' →
        (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → AutomorphyLiftingStatement.loc L' P ≤ Gal Z') → ChangeOfWeight.IsSemistableInitialPoint L' R' True E₃ := by
  obtain ⟨T, hT1, -, hT3⟩ := EichlerShimuraIwahori.PlacesOverPrimeRepresentatives.places (Fact.out : p.Prime) K inferInstance
  have loc1 : ∀ P₀ : T, ∃ (j₀ : Qb →+* Ql p) (k : Fld), PadicHodge.Ind j₀ P₀ ∧ K ≤ k ∧ FiniteDimensional ℚ k ∧
      PadicHodge.SSt (PadicHodge.localGaloisComap j₀ k P₀) (PadicHodge.localPullbackRep j₀ R') := fun P₀ => by
    obtain ⟨hm, hp⟩ := hT1 P₀ P₀.2
    obtain ⟨j₀, h₀⟩ := LarsenPink.exists_ind hm hp
    have hd := ((show PadicHodge.deRhamWithHodgeTateWeights N p K P₀ R' μ' from dr P₀ hm hp).2 j₀ h₀).1
    obtain ⟨U, hU, hS⟩ := PhiModuleTheory.mono p N _ _ hd
    obtain ⟨k, hk, fk, hkU⟩ := PadicHodge.sub_fld h₀ K hS.1.1
    exact ⟨j₀, k, h₀, hk, fk, (EichlerShimuraIwahori.LocalPropertyRestriction.rs (LarsenPink.isOpen_localGaloisSubgroup h₀ k) hkU).1 hS⟩
  choose j₀ k hj₀ hk fk hSk using loc1
  obtain ⟨Z₀, hZ₀K, hZ₀k, fZ₀⟩ : ∃ Z₀ : Fld, K ≤ Z₀ ∧ (∀ P₀, k P₀ ≤ Z₀) ∧ FiniteDimensional ℚ Z₀ := by
    have := fk
    exact ⟨K ⊔ ⨆ P₀, k P₀, le_sup_left, fun P₀ => le_sup_of_le_right (le_iSup k P₀), inferInstance⟩
  obtain ⟨Z', hZZ, fZ', hZ'⟩ : ∃ Z' : Fld, Z₀ ≤ Z' ∧ FiniteDimensional ℚ Z' ∧ (Gal Z').Normal :=
    ⟨IntermediateField.normalClosure ℚ Z₀ Qb, IntermediateField.le_normalClosure Z₀, inferInstance,
      NormFunctor.TraceCongruenceNearness.normal_gal_normalClosure Z₀⟩
  have loc2 : ∀ P₀ : T, ∃ (r₀ : PadicHodge.Γ p → Matrix (Fin N) (Fin N) (PadicHodge.Qp p)) (N₀ : Matrix (Fin N) (Fin N) (PadicHodge.Qp p))
      (φ : PadicHodge.Γ p) (f₀ : ℕ), PadicHodge.SSt (PadicHodge.localGaloisComap (j₀ P₀) Z' P₀) (PadicHodge.localPullbackRep (j₀ P₀) R') ∧
      PadicHodge.IsWeilDeligneRepOf (PadicHodge.localGaloisComap (j₀ P₀) Z' P₀) (PadicHodge.localPullbackRep (j₀ P₀) R') r₀ N₀ ∧ φ ∈ PadicHodge.localGaloisComap (j₀ P₀) Z' P₀ ∧
      PadicHodge.Deg φ 0 f₀ ∧ PeriodModule.RDx (PadicHodge.localGaloisComap (j₀ P₀) Z' P₀) f₀ := fun P₀ => by
    have o := LarsenPink.isOpen_localGaloisSubgroup (hj₀ P₀) Z'
    have le : PadicHodge.localGaloisComap (j₀ P₀) Z' P₀ ≤ PadicHodge.localGaloisComap (j₀ P₀) (k P₀) P₀ := fun g hg =>
      ⟨hg.1, IntermediateField.fixingSubgroup_le ((hZ₀k P₀).trans hZZ) hg.2⟩
    have hS := (EichlerShimuraIwahori.LocalPropertyRestriction.rs o le).1 (hSk P₀)
    obtain ⟨r₀, J, hw⟩ := (SemistableCompatibility.A.weilDeligneLaws_holds p).ex N _ _ _ hS.1 le_rfl hS
    obtain ⟨f₀, hf₀⟩ := SemistableCompatibility.AdmissibleOrderTwist.exists_residueDegree_of_isOpen₂ o
    obtain ⟨φ, hφ, hd⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex o hf₀
    exact ⟨r₀, _, φ, f₀, hS, hw, hφ, hd, hf₀⟩
  choose r₀ N₀ φ f₀ hS₀ hw₀ hφ hd₀ hf₀ using loc2
  let S : Set (Ql p) := ⋃ P₀ : T, {β | ((r₀ P₀) (φ P₀)).charpoly.IsRoot β}
  have fS : S.Finite := Set.finite_iUnion fun P₀ => Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic _).ne_zero
  have := fS.to_subtype
  refine ⟨Z', IntermediateField.adjoin ℚ_[p] S, fZ',
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x,
    fun L' hKL fL hloc P j f hP hp hj hf => ?_⟩
  obtain ⟨P₀, hP₀T, hsame⟩ := hT3 P hP hp
  let Q : T := ⟨P₀, hP₀T⟩
  obtain ⟨γ, X, hc, he⟩ := SemistableCompatibility.GenericFibreConjugation.move hZ' (hZ₀K.trans hZZ) rep'.1 (hT1 P₀ hP₀T).1 (hj₀ Q) hsame hj
    (hloc P hP hp)
  have o := LarsenPink.isOpen_localGaloisSubgroup hj L'
  obtain ⟨hS, hA⟩ := SemistableCompatibility.FrobeniusFlagRoots.adm_mem (hS₀ Q) (hw₀ Q) (hφ Q) (hd₀ Q) (hf₀ Q)
    (E := IntermediateField.adjoin ℚ_[p] S)
    (fun β hβ => IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.2 ⟨Q, hβ⟩)) o γ X hc he
  exact ⟨hS, fun α hα => ⟨hA f hf α hα, fun h => (h trivial).elim⟩⟩

end SemistableCompatibility.InitialAutomorphicPoint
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
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup BlockMatrix₃ GlobalLiftingData BlockLocalCondition OPt)
open NormFunctor
set_option linter.unusedVariables false

noncomputable section
namespace SemistableCompatibility.ParahoricLifting
open ChangeOfWeight ChangeOfWeight.T
def StepsR {l : ℕ} [Fact l.Prime] {n₀ mC : ℕ} {E : Cf l} (D : GlobalLiftingData l E (n₀ * mC)) (ϖ : OE E) (c Ks : ℕ)
    (yk : Fin (Ks + 1) → OPt D.R₀) (ν ν' : HodgeTateWeightFamily l) (row : Ideal Zb → SymplecticTransfer.Blocks (n₀ * mC)) : Prop :=
  ∃ (c' : ℕ) (W : Type) (_ : Fintype W) (Pw : W → D.T × Bool) (jw : W → Qb →+* Ql l) (H : W → Subgroup (PadicHodge.Γ l))
    (C : W → Fin n₀ → PadicHodge.LRep l mC) (S : W → Fin Ks → SemistableCompatibility.WeightChangeStepData l n₀ mC) (cw : G),
    cw ∈ Gal D.F ∧ cw ∉ Gal D.L ∧
    (∀ w, (l : Zb) ∈ (Pw w).1.1 ∧ PadicHodge.Ind (jw w) (if (Pw w).2 then (Pw w).1.1 else cw • (Pw w).1.1) ∧
      PadicHodge.localGaloisComap (jw w) D.L (if (Pw w).2 then (Pw w).1.1 else cw • (Pw w).1.1) ≤ H w ∧
      SemistableCompatibility.LocalWeightChangeData (H w) (C w) c' Ks (S w)) ∧
    (∀ w, SemistableCompatibility.RowAt (row (if (Pw w).2 then (Pw w).1.1 else cw • (Pw w).1.1)) (S w)) ∧
    (∀ (P : D.T) (s : Bool), (l : Zb) ∈ P.1 → ∃! w, Pw w = (P, s)) ∧
    (∀ w, ∃ β : GL (Fin (n₀ * mC)) (OE E), ∀ (k : Fin Ks) (e : Fin 2), ∀ γ ∈ H w ⊓
        PadicHodge.localGaloisComap (jw w) D.L (if (Pw w).2 then (Pw w).1.1 else cw • (Pw w).1.1),
      (if (Pw w).2 then
        ((D.ρ (Sum.inl (Pw w).1) (PadicHodge.res (jw w) γ)).map (if e = 0 then yk k.castSucc else yk k.succ)).toBlocks₁₁
      else ((D.ρ (Sum.inl (Pw w).1) (cw⁻¹ * PadicHodge.res (jw w) γ * cw)).map
        (if e = 0 then yk k.castSucc else yk k.succ)).toBlocks₂₂).map ((↑) : OE E → Ql l) * β.val.map ((↑) : OE E → Ql l) =
        β.val.map ((↑) : OE E → Ql l) * ((S w k).pt (C w) (if e = 0 then 0 else 1) γ).val) ∧
    (∀ w, PeriodModule.Big (H w ⊓ PadicHodge.localGaloisComap (jw w) D.L (if (Pw w).2 then (Pw w).1.1 else cw • (Pw w).1.1)) E ∧ (∀ (k : Fin Ks) a, (S w k).bθ a ∈ E) ∧ ∀ (k : Fin Ks) i, (S w k).β i ∈ E) ∧
    (∃ d a : ℕ, ‖(l : Ql l)‖ ^ d ≤ ‖(l : Ql l)‖ ^ 2 * ‖(l : Ql l)‖ ^ a ∧ ϖ ^ (c + 2) ∣ (l : OE E) ^ a ∧
      ∀ w (k : Fin Ks), PeriodModule.StepCongruentAtDepth (S w k) (C w) (PadicHodge.localGaloisComap (jw w) D.L (if (Pw w).2 then (Pw w).1.1 else cw • (Pw w).1.1)) E d) ∧
    (∀ w δ, (∀ k : Fin Ks, k.val = 0 → Finset.univ.val.map ((S w k).wt 0 δ) = ν' ((δ : Ql l →+* Ql l).comp (jw w))) ∧
      (∀ k : Fin Ks, k.val + 1 = Ks → Finset.univ.val.map ((S w k).wt 1 δ) = ν ((δ : Ql l →+* Ql l).comp (jw w))) ∧
      ∀ (k k' : Fin Ks), k'.val = k.val + 1 → Finset.univ.val.map ((S w k').wt 0 δ) = Finset.univ.val.map ((S w k).wt 1 δ)) ∧
    ∀ (T : Type) [Fintype T] (v : T → W) (γ : T → G) (P₀ : Ideal Zb) (N : Fld), FiniteDimensional ℚ N →
      P₀.IsMaximal → (l : Zb) ∈ P₀ → (∀ t, (if (Pw (v t)).2 then (Pw (v t)).1.1 else cw • (Pw (v t)).1.1) = γ t • P₀) →
      ∃ g ∈ Dec P₀ ⊓ Gal N, (∀ i : ℕ, 0 < i → eps l g ^ i ≠ 1) ∧
        ∀ t (k : Fin (Ks + 1)), ∃ lam : Fin (n₀ * mC) → Ql l,
          ((if (Pw (v t)).2 then ((D.ρ (Sum.inl (Pw (v t)).1) (γ t * g * (γ t)⁻¹)).map (yk k)).toBlocks₁₁
              else ((D.ρ (Sum.inl (Pw (v t)).1) (cw⁻¹ * (γ t * g * (γ t)⁻¹) * cw)).map (yk k)).toBlocks₂₂).map ((↑) : OE E → Ql l)).charpoly = ∏ a, (Polynomial.X - Polynomial.C (lam a)) ∧
          (∀ a b (e : ℤ), |e| ≤ 2 * (n₀ * mC) + 2 → (a ≠ b ∨ e ≠ 0) → lam a ≠ eps l g ^ e * lam b) ∧
          ∀ a t' x, ((if (Pw (v t')).2 then ((D.ρ (Sum.inl (Pw (v t')).1) (γ t' * g * (γ t')⁻¹)).map (yk k)).toBlocks₁₁
              else ((D.ρ (Sum.inl (Pw (v t')).1) (cw⁻¹ * (γ t' * g * (γ t')⁻¹) * cw)).map (yk k)).toBlocks₂₂).map ((↑) : OE E → Ql l)).charpoly.IsRoot x →
            lam a * x ∉ Set.range (algebraMap ℚ_[l] (Ql l))
namespace T
def GlobalConstructionWithRows : Prop := ∀ (l : ℕ) [Fact l.Prime] (n₀ mC : ℕ) (L : Fld) (B : Finset ℕ) (a : G → Ql l)
  (r r' : G → BlockMatrix₃ (n₀ * mC) (Ql l)) (R R' : Rep (n₀ * mC) (Ol l)) (ν ν' : HodgeTateWeightFamily l) (𝒞 : FramedDeformation.LocalRepCondition l (n₀ * mC)) (Y Z : Fld) (ρ₀ : ℝ → ℝ)
  (row : Ideal Zb → SymplecticTransfer.Blocks (n₀ * mC)), SemistableCompatibility.RowInv L row →
  FramedDeformation.Pair False L B a r r' → FramedDeformation.InertiallyConjugateAwayFromEll L B r r' → FramedDeformation.Ext L r R → FramedDeformation.Ext L r' R' → IsRep (Gal L) R → 𝒞.Inv → 𝒞.Tr → 𝒞.Cut →
  SemistableCompatibility.LocalConditionsWithRows L R' R ν' ν 𝒞 row →
  (∀ (j : Qb →+* Ql l) (g : G), g ∈ Gal L → ν (j.comp (g : Qb →+* Qb)) = ν j ∧ ν' (j.comp (g : Qb →+* Qb)) = ν' j) →
  FiniteDimensional ℚ Y → GalOver (kp L) Y → FiniteDimensional ℚ Z → DeRhamReciprocity.ContainsTwoPRootsOfUnity l L → (∀ x : ℝ, 0 < x → 0 < ρ₀ x) →
  (∃ k₁ : Fld, k₁ ≤ kp L ∧ (n₀ * mC) ^ 2 + 14 ≤ Module.finrank ℚ k₁ ∧
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal k₁) →
  ∃ (L' M : Fld) (_ : NumberField L') (_ : IsCMField L') (u : ℕ) (h : Fin u → G) (δ : ℝ), FieldTower₃ L L' ∧ Fd L' ∧ LinearlyDisjointFromGalois (kp L) (kp L') Y ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → AutomorphyLiftingStatement.loc (kp L') P ≤ Gal L' ⊓ Gal Z) ∧
    FiniteDimensional ℚ M ∧ GalOver (kp L') M ∧ L' ≤ M ∧ (∀ g ∈ Gal M, ∀ i j, ‖(r' g - 1) i j‖ < 1) ∧
    (∀ i, h i ∈ CyclotomicTowerGroup l L') ∧ 0 < u ∧ 0 < δ ∧
    Submodule.span (Ql l) ((fun g => (r g).toBlocks₁₁) '' CyclotomicTowerGroup l L') = ⊤ ∧
    Submodule.span (Ql l) ((fun g => (r' g).toBlocks₁₁) '' CyclotomicTowerGroup l L') = ⊤ ∧
    DeRhamReciprocity.ContainsTwoPRootsOfUnity l L' ∧ UnitaryLift.Unr L' ∧ (∃ k₁ : Fld, k₁ ≤ kp L' ∧ (n₀ * mC) ^ 2 + 14 ≤ Module.finrank ℚ k₁ ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal k₁) ∧
    ∀ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ →
    ∃ (E : Cf l) (D : GlobalLiftingData l E (n₀ * mC)) (rE : G → BlockMatrix₃ (n₀ * mC) (OE E)) (ϖ : OE E) (b c N N₀ dp : ℕ) (A Λ : CompleteNoetherianLocalAlgebra E)
      (t : A.R) (j : Λ.R →ₐ[OE E] A.R ⧸ FramedDeformation.spanAlgebraMapPow ϖ N A.R) (a₀ a₁ : OPt A) (rt : G → BlockMatrix₃ (n₀ * mC) Λ.R) (ε : G → Λ.R)
      (x₀ : D.R₀.R →ₐ[OE E] Λ.R) (y₀ y₁ : OPt D.R₀) (β : Λ.R) (σ₀ : G) (Ks : ℕ) (yk : Fin (Ks + 1) → OPt D.R₀),
      E₁ ≤ E ∧ D.F = kp L' ∧ D.L = L' ∧ (∀ g ∈ Gal (kp L'), (D.a g : Ql l) = a g) ∧
      FramedDeformation.AgreesOn₂ (Gal (kp L')) D.R' r' ∧ FramedDeformation.AgreesOn₂ (Gal (kp L')) rE r ∧
      (∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out D.F D.T P ↔ Off B P)) ∧
      WeightChangeGaloisSetting L' M (fun g => (D.R' g).map ((↑) : OE E → Ql l)) h δ D rE ϖ b c N N₀ dp A Λ t j a₀ a₁ rt ε x₀ y₀ y₁ β σ₀ 𝒞 Ks yk ν ν' ∧
      StepsR D ϖ c Ks yk ν ν' row ∧
      ‖((ϖ : OE E) : Ql l)‖ ^ (c - (Ks + 3) * b) ≤ ρ₀ δ ∧
      ∀ (h' : Fin u → G) (K : ℕ → Fld) (bad : Finset ℕ), (∀ i, h' i ∈ CyclotomicTowerGroup l L' ∧ (h i)⁻¹ * h' i ∈ Gal M) →
        (∀ n, FiniteDimensional ℚ (K n)) → (∀ n, ∀ g ∈ Gal L', ∀ g' ∈ Gal L', g * g' * g⁻¹ * g'⁻¹ ∈ Gal (K n)) →
      ∃ (q : ℕ) (ι : Fin q → Fin u) (Q : ℕ → TaylorWilesPrimes q), AutomorphicCohomology.lz L' (n₀ * mC) ≤ q ∧
        ∀ n, Function.Injective (Q n).φ ∧ (Q n).Ok l (N₀ + n) D.F D.L D.T ∧
        FramedDeformation.DualKill D.F (FramedDeformation.adW D.pol rt) ε D.T (Q n) (fun i => FramedDeformation.eW D.pol (fun _ : Fin 1 => 1) rt ((Q n).φ i))
          ((2 * β) ^ 3) ∧
        ∀ i, (∀ p' ∈ bad, p'.Prime → (p' : Zb) ∉ (Q n).P i) ∧ Dec ((Q n).P i) ≤ Gal L' ∧ (h' (ι i))⁻¹ * (Q n).φ i ∈ Gal M ⊓ Gal (K n) ∧
          δ ≤ ‖(r' ((Q n).φ i)).toBlocks₁₁.charpoly.discr‖
def ParahoricLiftingCore : Prop := ∀ (n₀ mC l : ℕ) [Fact l.Prime] (δ₁ δ₀ : ℝ), 0 < δ₁ → 0 < δ₀ → ∃ ε₁ > (0 : ℝ),
  ∀ (L : Fld) [NumberField L] [IsCMField L] (ι : Ql l ≃+* ℂ) (E : Cf l) (I : PatchingInputRecord L n₀ mC l ι E)
    (row : Ideal Zb → SymplecticTransfer.Blocks (n₀ * mC)), I.iw → SemistableCompatibility.RowInv L row → StepsR I.D I.ϖ I.c I.Ks I.yk I.ν I.ν' row →
  I.δ₁ = δ₁ → I.δ₀ = δ₀ → I.ε₀ ≤ ε₁ → ∃ (π : Cusp L (Fin (n₀ * mC))) (wt : (L →+* ℂ) → Fin (n₀ * mC) → ℤ), π.Wt wt ∧
    WeightMatchesHodgeTate ι L (hf (n₀ * mC)) I.ν wt ∧ HasLocalFixedVectors π I.J ∧ IsAttachedHalfExponent π ι (hf (n₀ * mC)) I.R ∧
    ∀ (P : Ideal Zb) (hP : P.IsMaximal), (l : Zb) ∈ P → AutomorphicRepresentationsGL.Fixes (π.loc (PolarisedDeformation.pt L P hP).v) (AutomorphicTensorProduct.Par _ (row P))
def PTwoCP : Prop := ∀ (l : ℕ) [Fact l.Prime] (n₀ m : ℕ) (ι : Ql l ≃+* ℂ) (L : Fld) (B : Finset ℕ) (a : G → Ql l)
  (r r' : G → BlockMatrix₃ (n₀ * m) (Ql l)) (R R' : Rep (n₀ * m) (Ol l)) (ν ν' : HodgeTateWeightFamily l) (𝒞 : FramedDeformation.LocalRepCondition l (n₀ * m))
  (box : ℕ → TorsionLocalCondition l (Fin (n₀ * m))) (𝒞A : ℕ → FramedDeformation.LocalRepCondition l (n₀ * m)) (row : Ideal Zb → SymplecticTransfer.Blocks (n₀ * m)) (rad : ℝ → ℝ → ℝ) (A₀ : ℕ) (Y Z E₀ : Fld)
  (Φ : ∀ (L' : Fld) [NumberField L'], Cusp L' (Fin (n₀ * m)) → Prop),
  FramedDeformation.Pair False L B a r r' → FramedDeformation.InertiallyConjugateAwayFromEll L B r r' → FramedDeformation.Ext L r R → FramedDeformation.Ext L r' R' → IsRep (Gal L) R → 𝒞.Inv →
  SemistableCompatibility.RowInv L row → SemistableCompatibility.LocalConditionsWithRows L R' R ν' ν 𝒞 row → DworkFamily.IsRegularHodgeTate (n₀ * m) ν → DworkFamily.IsRegularHodgeTate (n₀ * m) ν' → HodgeTateGaloisInvariant L ν → HodgeTateGaloisInvariant L ν' →
  𝒞.Tr → 𝒞.Cut → ConditionImpliesDeRham 𝒞 →
  (∀ (A : ℕ) (k : Fld) (P : Ideal Zb) (σ : Rep (n₀ * m) (Ol l)) (j : Qb →+* Ql l), FiniteDimensional ℚ k →
    PadicHodge.Ind j P → 𝒞A A k P σ → PadicHodge.DeR (PadicHodge.localGaloisComap j k P) (PadicHodge.localPullbackRep j σ)) →
  FiniteDimensional ℚ Y → GalOver (kp L) Y → FiniteDimensional ℚ Z → ImaginaryQuadratic E₀ → E₀ ≤ L → (∀ A, TrT (box A)) →
  (∀ δ₀ ε, 0 < δ₀ → 0 < ε → 0 < rad δ₀ ε) → (∀ A, (𝒞A A).Inv ∧ (𝒞A A).Tr ∧ (𝒞A A).Cut) →
  (∃ aG : ℕ, ∀ L' : Fld, FieldTower₃ L L' → Fd L' → LinearlyDisjointFromGalois (kp L) (kp L') Y → CyclotomicGramBound L' aG R') →
  (∀ A (L' : Fld), FieldTower₃ L L' → Fd L' → LimitClosureCondition (bothBlocksCondition (box A)) (𝒞A A).up2 False (kp L') L' a) →
  (∀ (L' : Fld), FieldTower₃ L L' → Fd L' → LimitClosureCondition (bothBlocksCondition (box A₀)) 𝒞.up2 False (kp L') L' a) →
  1 < n₀ * m → DeRhamReciprocity.ContainsTwoPRootsOfUnity l L → (∃ k₁ : Fld, k₁ ≤ kp L ∧ (n₀ * m) ^ 2 + 14 ≤ Module.finrank ℚ k₁ ∧
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal k₁) →
  (∀ j, ∀ x ∈ ν j, |x| + ((n₀ * m : ℕ) : ℤ) ≤ A₀) → (∀ j, ∀ x ∈ ν' j, |x| + ((n₀ * m : ℕ) : ℤ) ≤ A₀) →
  (∀ (L' : Fld) [NumberField L'] [IsCMField L'], FieldTower₃ L L' → Fd L' →
    Submodule.span (Ql l) ((fun g => (gen R' g).val) '' CyclotomicTowerGroup l L') = ⊤ → LinearlyDisjointFromGalois (kp L) (kp L') Y →
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → AutomorphyLiftingStatement.loc (kp L') P ≤ Gal L' ⊓ Gal Z) →
    ∃ wt' π' J S, SeedAt ι wt' π' J S R' ∧ WeightMatchesHodgeTate ι L' (hf (n₀ * m)) ν' wt' ∧ AdmissibleFieldData l (n₀ * m) L' E₀ S ∧
      IsHyperspecialOutsideLevel l (fun w => if w ∈ UnitaryTraceFormula.ovP L' l then SymplecticTransfer.IntegralGLSubgroup w (Fin (n₀ * m)) else J w) S ∧ SeedPure ι L' S R' ∧ (∃ E₃ : Cf l, FiniteDimensional ℚ_[l] E₃ ∧ IsSemistableInitialPoint L' R' True E₃) ∧
      (∀ τ i, |wt' τ i| ≤ A₀) ∧ (∀ w ∈ UnitaryTraceFormula.ovP L' l, J w = WeightedShifting.iwahoriOrHyperspecialLevel₂ True (n₀ * m) w) ∧
      (∀ w P, TameTaylorWilesSystems.Ov w P → (Off B P ↔ w ∉ S)) ∧ (∀ δ₀ : ℝ, 0 < δ₀ → ChangeOfWeight.DegreeShiftingAllWeights ι J S E₀ box R' δ₀ (rad δ₀)) ∧
      ∀ (wt : (L' →+* ℂ) → Fin (n₀ * m) → ℤ), WeightMatchesHodgeTate ι L' (hf (n₀ * m)) ν wt →
        ∀ π : Cusp L' (Fin (n₀ * m)), π.Wt wt → HasLocalFixedVectors π J →
        (∀ (P : Ideal Zb) (hP : P.IsMaximal), (l : Zb) ∈ P → AutomorphicRepresentationsGL.Fixes (π.loc (PolarisedDeformation.pt L' P hP).v) (AutomorphicTensorProduct.Par _ (row P))) → Φ L' π) →
  ∃ (L' : Fld) (_ : NumberField L') (π : Cusp L' (Fin (n₀ * m))) (wt : (L' →+* ℂ) → Fin (n₀ * m) → ℤ),
    FieldTower₃ L L' ∧ Fd L' ∧ LinearlyDisjointFromGalois (kp L) (kp L') Y ∧ IsAttachedHalfExponent π ι (hf (n₀ * m)) R ∧ π.Wt wt ∧ WeightMatchesHodgeTate ι L' (hf (n₀ * m)) ν wt ∧
    Φ L' π
end T
end SemistableCompatibility.ParahoricLifting
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace SemistableCompatibility
namespace LocalRowStatements
open FramedDeformation FramedDeformation.LiftChainLocalSteps
variable {l : ℕ} [Fact l.Prime] {n₀ mC : ℕ}

def StepsLocR (L' : Fld) {E : Cf l} {ι : Type} (P : ι → Ideal Zb) (Rp : CompleteNoetherianLocalAlgebra E) (ρ : ι → G → BlockMatrix₃ (n₀ * mC) Rp.R)
    (c₁ Ks : ℕ) (yk : Fin (Ks + 1) → OPt Rp) (ν ν' : HodgeTateWeightFamily l)
    (row : Ideal Zb → SymplecticTransfer.Blocks (n₀ * mC)) : Prop :=
  ∃ (c' : ℕ) (W : Type) (_ : Fintype W) (Pw : W → ι × Bool) (jw : W → Qb →+* Ql l) (H : W → Subgroup (PadicHodge.Γ l))
    (C : W → Fin n₀ → PadicHodge.LRep l mC) (S : W → Fin Ks → SemistableCompatibility.WeightChangeStepData l n₀ mC) (cw : G),
    cw ∈ Gal (kp L') ∧ cw ∉ Gal L' ∧
    (∀ w, PadicHodge.Ind (jw w) (if (Pw w).2 then P (Pw w).1 else cw • P (Pw w).1) ∧
      PadicHodge.localGaloisComap (jw w) L' (if (Pw w).2 then P (Pw w).1 else cw • P (Pw w).1) ≤ H w ∧
      SemistableCompatibility.LocalWeightChangeData (H w) (C w) c' Ks (S w)) ∧
    (∀ w, SemistableCompatibility.RowAt (row (if (Pw w).2 then P (Pw w).1 else cw • P (Pw w).1)) (S w)) ∧ ‖(l : Ql l)‖ ^ c' ≤ ‖(l : Ql l)‖ ^ 2 * ‖(l : Ql l)‖ ^ c₁ ∧
    (∀ (i : ι) (s : Bool), ∃! w, Pw w = (i, s)) ∧
    (∀ w, ∃ β : GL (Fin (n₀ * mC)) (OE E), ∀ (k : Fin Ks) (e : Fin 2), ∀ γ ∈ H w ⊓
        PadicHodge.localGaloisComap (jw w) L' (if (Pw w).2 then P (Pw w).1 else cw • P (Pw w).1),
      (if (Pw w).2 then ((ρ (Pw w).1 (PadicHodge.res (jw w) γ)).map (if e = 0 then yk k.castSucc else yk k.succ)).toBlocks₁₁
      else ((ρ (Pw w).1 (cw⁻¹ * PadicHodge.res (jw w) γ * cw)).map
        (if e = 0 then yk k.castSucc else yk k.succ)).toBlocks₂₂).map ((↑) : OE E → Ql l) * β.val.map ((↑) : OE E → Ql l) =
        β.val.map ((↑) : OE E → Ql l) * ((S w k).pt (C w) (if e = 0 then 0 else 1) γ).val) ∧
    (∀ w, PeriodModule.Big (H w ⊓ PadicHodge.localGaloisComap (jw w) L' (if (Pw w).2 then P (Pw w).1 else cw • P (Pw w).1)) E ∧ (∀ (k : Fin Ks) a, (S w k).bθ a ∈ E) ∧
      ∀ (k : Fin Ks) i, (S w k).β i ∈ E) ∧
    (∃ d : ℕ, ‖(l : Ql l)‖ ^ d ≤ ‖(l : Ql l)‖ ^ 2 * ‖(l : Ql l)‖ ^ c₁ ∧
      ∀ w (k : Fin Ks), PeriodModule.StepCongruentAtDepth (S w k) (C w) (PadicHodge.localGaloisComap (jw w) L' (if (Pw w).2 then P (Pw w).1 else cw • P (Pw w).1)) E d) ∧
    (∀ w δ, (∀ k : Fin Ks, k.val = 0 → Finset.univ.val.map ((S w k).wt 0 δ) = ν' ((δ : Ql l →+* Ql l).comp (jw w))) ∧
      (∀ k : Fin Ks, k.val + 1 = Ks → Finset.univ.val.map ((S w k).wt 1 δ) = ν ((δ : Ql l →+* Ql l).comp (jw w))) ∧
      ∀ (k k' : Fin Ks), k'.val = k.val + 1 → Finset.univ.val.map ((S w k').wt 0 δ) = Finset.univ.val.map ((S w k).wt 1 δ)) ∧
    ∀ (T : Type) [Fintype T] (v : T → W) (γ : T → G) (P₀ : Ideal Zb) (N : Fld), FiniteDimensional ℚ N →
      P₀.IsMaximal → (l : Zb) ∈ P₀ → (∀ t, (if (Pw (v t)).2 then P (Pw (v t)).1 else cw • P (Pw (v t)).1) = γ t • P₀) →
      ∃ g ∈ Dec P₀ ⊓ Gal N, (∀ i : ℕ, 0 < i → eps l g ^ i ≠ 1) ∧
        (∀ t, (if (Pw (v t)).2 then γ t * g * (γ t)⁻¹ else cw⁻¹ * (γ t * g * (γ t)⁻¹) * cw) ∈
          AutomorphyLiftingStatement.loc L' (P (Pw (v t)).1)) ∧
        ∀ t (k : Fin (Ks + 1)), ∃ lam : Fin (n₀ * mC) → Ql l,
          ((if (Pw (v t)).2 then ((ρ (Pw (v t)).1 (γ t * g * (γ t)⁻¹)).map (yk k)).toBlocks₁₁
              else ((ρ (Pw (v t)).1 (cw⁻¹ * (γ t * g * (γ t)⁻¹) * cw)).map (yk k)).toBlocks₂₂).map ((↑) : OE E → Ql l)).charpoly = ∏ a, (Polynomial.X - Polynomial.C (lam a)) ∧
          (∀ a b (e : ℤ), |e| ≤ 2 * (n₀ * mC) + 2 → (a ≠ b ∨ e ≠ 0) → lam a ≠ eps l g ^ e * lam b) ∧
          ∀ a t' x, ((if (Pw (v t')).2 then ((ρ (Pw (v t')).1 (γ t' * g * (γ t')⁻¹)).map (yk k)).toBlocks₁₁
              else ((ρ (Pw (v t')).1 (cw⁻¹ * (γ t' * g * (γ t')⁻¹) * cw)).map (yk k)).toBlocks₂₂).map ((↑) : OE E → Ql l)).charpoly.IsRoot x →
            lam a * x ∉ Set.range (algebraMap ℚ_[l] (Ql l))

def LocalDataAtCoefficients (L' : Fld) (a : G → Ql l) (r r' : G → BlockMatrix₃ (n₀ * mC) (Ql l)) (𝒞 : LocalRepCondition l (n₀ * mC)) (ν ν' : HodgeTateWeightFamily l)
    (Ks c₁ : ℕ) (Nf : Fld) (E : Cf l) (row : Ideal Zb → SymplecticTransfer.Blocks (n₀ * mC)) : Prop :=
    ∀ (ι : Type) [Fintype ι] (P : ι → Ideal Zb) (a₀ : G → OE E) (rE rE' : G → BlockMatrix₃ (n₀ * mC) (OE E)) (Rp : CompleteNoetherianLocalAlgebra E)
      (ρ : ι → G → BlockMatrix₃ (n₀ * mC) Rp.R) (y₀ y₁ : OPt Rp),
      (∀ i, (P i).IsMaximal ∧ (l : Zb) ∈ P i ∧ AutomorphyLiftingStatement.loc (kp L') (P i) ≤ Gal L' ⊓ Gal Nf) →
      (∀ i j, Same (kp L') (P i) (P j) → i = j) →
      (∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → ∃ i, Same (kp L') (P i) P') →
      (∀ g ∈ Gal (kp L'), (a₀ g : Ql l) = a g) → AgreesOn₂ (Gal (kp L')) rE r → AgreesOn₂ (Gal (kp L')) rE' r' →
      IsLoc False L' a₀ rE' (fun i => AutomorphyLiftingStatement.loc L' (P i)) Rp ρ →
      (∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), (ρ i g).map y₀ = rE' g ∧ (ρ i g).map y₁ = rE g) →
      ∃ (J : Ideal Rp.R) (yk : Fin (Ks + 1) → OPt Rp) (dp : ℕ),
        (∀ y : Pt Rp, y ∈ V Rp J ↔ ∀ i, 𝒞.up2 L' (P i) fun g => (ρ i g).map y) ∧
        dp = Nat.card (Omg (n₀ * mC) False) * Fintype.card ι +
          ∑ i, 2 * (PerfectRingCohomology.deg l L' (P i) * (n₀ * mC * (n₀ * mC - 1) / 2)) ∧
        TanLe J dp y₀ ∧ (∀ k, TanLe J dp (yk k)) ∧
        FamilyJoiningPoints Rp ρ (fun i => AutomorphyLiftingStatement.loc L' (P i)) J c₁ y₀ (yk 0) ∧
        FamilyJoiningPoints Rp ρ (fun i => AutomorphyLiftingStatement.loc L' (P i)) J c₁ (yk (Fin.last Ks)) y₁ ∧
        StepsLocR L' P Rp ρ c₁ Ks yk ν ν' row ∧
        ∀ k i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), ∀ s t, ((ρ i g).map (yk k) - 1) s t ∈ Ideal.span {(l : OE E) ^ c₁}

def LocalDataAtFinalField (L : Fld) (a : G → Ql l) (r r' : G → BlockMatrix₃ (n₀ * mC) (Ql l)) (𝒞 : LocalRepCondition l (n₀ * mC)) (ν ν' : HodgeTateWeightFamily l)
    (Ks c₁ : ℕ) (Nf : Fld) (row : Ideal Zb → SymplecticTransfer.Blocks (n₀ * mC)) : Prop :=
  ∀ L' : Fld, FieldTower₃ L L' → Fd L' →
    ∃ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ ∧ ∀ E : Cf l, E₁ ≤ E → FiniteDimensional ℚ_[l] E →
    ∀ (ι : Type) [Fintype ι] (P : ι → Ideal Zb) (a₀ : G → OE E) (rE rE' : G → BlockMatrix₃ (n₀ * mC) (OE E)) (Rp : CompleteNoetherianLocalAlgebra E)
      (ρ : ι → G → BlockMatrix₃ (n₀ * mC) Rp.R) (y₀ y₁ : OPt Rp),
      (∀ i, (P i).IsMaximal ∧ (l : Zb) ∈ P i ∧ AutomorphyLiftingStatement.loc (kp L') (P i) ≤ Gal L' ⊓ Gal Nf) →
      (∀ i j, Same (kp L') (P i) (P j) → i = j) →
      (∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → ∃ i, Same (kp L') (P i) P') →
      (∀ g ∈ Gal (kp L'), (a₀ g : Ql l) = a g) → AgreesOn₂ (Gal (kp L')) rE r → AgreesOn₂ (Gal (kp L')) rE' r' →
      IsLoc False L' a₀ rE' (fun i => AutomorphyLiftingStatement.loc L' (P i)) Rp ρ →
      (∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), (ρ i g).map y₀ = rE' g ∧ (ρ i g).map y₁ = rE g) →
      ∃ (J : Ideal Rp.R) (yk : Fin (Ks + 1) → OPt Rp) (dp : ℕ),
        (∀ y : Pt Rp, y ∈ V Rp J ↔ ∀ i, 𝒞.up2 L' (P i) fun g => (ρ i g).map y) ∧
        dp = Nat.card (Omg (n₀ * mC) False) * Fintype.card ι +
          ∑ i, 2 * (PerfectRingCohomology.deg l L' (P i) * (n₀ * mC * (n₀ * mC - 1) / 2)) ∧
        TanLe J dp y₀ ∧ (∀ k, TanLe J dp (yk k)) ∧
        FamilyJoiningPoints Rp ρ (fun i => AutomorphyLiftingStatement.loc L' (P i)) J c₁ y₀ (yk 0) ∧
        FamilyJoiningPoints Rp ρ (fun i => AutomorphyLiftingStatement.loc L' (P i)) J c₁ (yk (Fin.last Ks)) y₁ ∧
        StepsLocR L' P Rp ρ c₁ Ks yk ν ν' row ∧
        ∀ k i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), ∀ s t, ((ρ i g).map (yk k) - 1) s t ∈ Ideal.span {(l : OE E) ^ c₁}


theorem stepsLoc_of (L' : Fld) {E : Cf l} {ι : Type} {P : ι → Ideal Zb} {Rp : CompleteNoetherianLocalAlgebra E} {ρ : ι → G → BlockMatrix₃ (n₀ * mC) Rp.R}
    {c₁ Ks : ℕ} {yk : Fin (Ks + 1) → OPt Rp} {ν ν' : HodgeTateWeightFamily l} {row : Ideal Zb → SymplecticTransfer.Blocks (n₀ * mC)}
    (h : StepsLocR L' P Rp ρ c₁ Ks yk ν ν' row) : StepsLoc L' P Rp ρ c₁ Ks yk ν ν' := by
  obtain ⟨c', W, hW, Pw, jw, H, C, S, cw, h1, h2, h3, -, h4⟩ := h
  exact ⟨c', W, hW, Pw, jw, H, C, S, cw, h1, h2, h3, h4⟩

theorem locK_of_localDataAtFinalField {L : Fld} {a : G → Ql l} {r r' : G → BlockMatrix₃ (n₀ * mC) (Ql l)} {𝒞 : LocalRepCondition l (n₀ * mC)} {ν ν' : HodgeTateWeightFamily l}
    {Ks c₁ : ℕ} {Nf : Fld} {row : Ideal Zb → SymplecticTransfer.Blocks (n₀ * mC)} (h : LocalDataAtFinalField L a r r' 𝒞 ν ν' Ks c₁ Nf row) :
    LocalDataAtFinalField₂ L a r r' 𝒞 ν ν' Ks c₁ Nf := by
  intro L' h1 h2
  obtain ⟨E₁, fE, hE⟩ := h L' h1 h2
  refine ⟨E₁, fE, fun E hE1 fE' ι _ P a₀ rE rE' Rp ρ y₀ y₁ k1 k2 k3 k4 k5 k6 k7 k8 => ?_⟩
  obtain ⟨J, yk, dp, e1, e2, e3, e4, e5, e6, e7, e8⟩ := hE E hE1 fE' ι P a₀ rE rE' Rp ρ y₀ y₁ k1 k2 k3 k4 k5 k6 k7 k8
  exact ⟨J, yk, dp, e1, e2, e3, e4, e5, e6, stepsLoc_of L' e7, e8⟩

namespace T
def LocalDataWithRows : Prop := ∀ (l : ℕ) [Fact l.Prime] (n₀ mC : ℕ) (L : Fld) (B : Finset ℕ) (a : G → Ql l)
  (r r' : G → BlockMatrix₃ (n₀ * mC) (Ql l)) (R R' : Rep (n₀ * mC) (Ol l)) (ν ν' : HodgeTateWeightFamily l) (𝒞 : LocalRepCondition l (n₀ * mC))
  (row : Ideal Zb → SymplecticTransfer.Blocks (n₀ * mC)), SemistableCompatibility.RowInv L row →
  Pair False L B a r r' → Ext L r R → Ext L r' R' → IsRep (Gal L) R → 𝒞.Inv → 𝒞.Tr → 𝒞.Cut →
  SemistableCompatibility.LocalConditionsWithRows L R' R ν' ν 𝒞 row → HodgeTateGaloisInvariant L ν → HodgeTateGaloisInvariant L ν' →
  ∃ Ks : ℕ, ∀ c₁ : ℕ, ∃ Nf : Fld, FiniteDimensional ℚ Nf ∧ LocalDataAtFinalField L a r r' 𝒞 ν ν' Ks c₁ Nf row
end T
end LocalRowStatements
end SemistableCompatibility
end
end
