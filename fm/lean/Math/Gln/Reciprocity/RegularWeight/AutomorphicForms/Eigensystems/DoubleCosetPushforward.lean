import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.SphericalVectors
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.GroupCohomologyStatement
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.LatticeStatements
import Gln.Reciprocity.RegularWeight.PadicGroups.SupercuspidalTypes.Statements
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.ConjugatePlaces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Substatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FixedVectors
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.SpectralExpansions
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.SphericalUniqueness
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FunctionComparison
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.LocalHeckeOperators
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace DoubleCosetOrbitSum

theorem orbit_eq_doubleCoset {H : Type} [Group H] (K : Subgroup H) (t : H) : MulAction.orbit K (t : H ⧸ K) = UnitaryTraceComparison.dc K t := by
  ext c
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, u.2, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩

theorem monoidAlgebra_mapDomain_sum {G H ι S : Type} [CommRing S] [Monoid G] (f : G → H) (s : Finset ι) (g : ι → MonoidAlgebra S G) :
    MonoidAlgebra.mapDomain f (∑ i ∈ s, g i) = ∑ i ∈ s, MonoidAlgebra.mapDomain f (g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.mapDomain_add, ih]

theorem dbl_map {Λ H 𝒢 : Type} [CommRing Λ] [Group H] [Group 𝒢] (j : H →* 𝒢) (K : Subgroup H) (t : H)
    (hf : (UnitaryTraceComparison.dc K t).Finite) : ArithmeticGroupCohomology.dbl Λ j K t = MonoidAlgebra.mapDomain j (ArithmeticGroupCohomology.dbl Λ (MonoidHom.id H) K t) := by
  unfold ArithmeticGroupCohomology.dbl
  rw [orbit_eq_doubleCoset, finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf, monoidAlgebra_mapDomain_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [MonoidAlgebra.mapDomain_single]
  rfl

variable {E : Type} [Field E] [NumberField E] {w : Pl E}

theorem v_unif : Valued.v (SymplecticTransfer.unif w).val = WithZero.exp (-1 : ℤ) := by
  have h0 : Valued.v (SymplecticTransfer.unif w).val ≠ 0 := (Valuation.ne_zero_iff _).2 (SymplecticTransfer.unif w).ne_zero
  have e : Valued.v (SymplecticTransfer.unif w).val = WithZero.exp (WithZero.log (Valued.v (SymplecticTransfer.unif w).val)) :=
    (WithZero.exp_log h0).symm
  have hn := SymplecticTransfer.norm_of_val w e
  rw [SymplecticTransfer.norm_unif] at hn
  have h1 : (SymplecticTransfer.qv w) ^ (WithZero.log (Valued.v (SymplecticTransfer.unif w).val)) = (SymplecticTransfer.qv w) ^ (-1 : ℤ) := by
    rw [← hn, zpow_neg_one]
  have hk := zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ w) (SymplecticTransfer.one_lt_residueCard₇ w).ne' h1
  rw [e, hk]

variable [IwahoriModel.Rank]

theorem isDj_tk_rank (i : ℕ) : IwahoriModel.IsUniformiserDiagonal w i (UnitaryTraceFormula.tk w (2 * IwahoriModel.Rank.r) i) := by
  refine ⟨(SymplecticTransfer.unif w).val, v_unif, ?_⟩
  rw [show (UnitaryTraceFormula.tk w (2 * IwahoriModel.Rank.r) i).val =
    Matrix.diagonal fun r : Fin (2 * IwahoriModel.Rank.r) => ((SymplecticTransfer.unif w) ^ (if (r : ℕ) < i then (1 : ℤ) else 0)).val from rfl]
  congr 1
  funext r
  split_ifs <;> simp
end DoubleCosetOrbitSum
end AutomorphicCohomology
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology

theorem principalCongruenceBasis_holds : DeepLevelLocalStatements.PrincipalCongruenceBasis := fun E _ N w =>
  ⟨fun H hH => PrincipalCongruenceIndex.exists_congruenceSubgroup_le_of_isOpen H hH, fun p hp hpw m hm => PrincipalCongruenceIndex.relIndex_pow hp hpw m hm⟩

variable [IwahoriModel.Rank]

theorem repsProd_holds : DeepLevelLocalStatements.RepsProd := fun E _ _ ℓ hℓ h => by
  obtain ⟨ι, hι, w, hw⟩ := ConjugatePairRepresentatives.reps_of ℓ hℓ h
  exact ⟨ι, hι, w, hw, fun T _ f => ConjugatePairRepresentatives.prod_mul hℓ hw T f⟩

theorem doubleCosetPushforward_holds : DeepLevelLocalStatements.DoubleCosetPushforward := fun E _ _ w i Λ _ j hj =>
  ⟨DoubleCosetOrbitSum.isDj_tk_rank i, (DoubleCosetOrbitSum.dbl_map j _ _ (UnitaryTraceFormula.LocalRepresentationTraces.finite_doubleCoset_maximalCompact _)).symm⟩

end AutomorphicCohomology
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace TypeVectorHeckePoint
variable [Rank]
variable {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
theorem complexify_eq_mapRingHom {G : Type} [Monoid G] (z : MonoidAlgebra (Ol p) G) : zC ι z = MonoidAlgebra.mapRingHom G (toC ι) z := by
  apply MonoidAlgebra.coeffEquiv.injective
  ext m
  show (zC ι z).coeff m = (MonoidAlgebra.mapRingHom G (toC ι) z).coeff m
  rw [MonoidAlgebra.coeff_mapRingHom, zC, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, map_zero]
theorem map_dbl {H : Type} [Group H] (K : Subgroup H) (t : H) (hf : (UnitaryTraceComparison.dc K t).Finite) :
    MonoidAlgebra.mapRingHom H (toC ι) (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id H) K t) = ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id H) K t := by
  unfold ArithmeticGroupCohomology.dbl
  rw [DoubleCosetOrbitIsotypic.orbit_quotient_eq_doubleCoset, finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [MonoidAlgebra.mapRingHom_single, map_one]
theorem galoisPointOfCuspForm_of_charpolyIntegrality (hI : EigenvalueIntegralityStatement.FrobeniusCharpolyIntegrality) : LiftingSubstatements.GaloisPointOfCuspForm := by
  intro hG E _ _ p _ ι E₀ S Pi hp hc hs hsph
  have hN : 0 < 2 * Rank.r := by have := Rank.pos; omega
  have rc : Pi.IsRegularAlgebraicConjSelfDual := ⟨⟨_, hc.2.2⟩, hc.2.1⟩
  obtain ⟨r, h1, h2, -, h4⟩ := hG E p ι (2 * Rank.r) Pi hN rc
  have Lc := fun w (sph : (Pi.loc w).Sph) =>
    (UnitaryTraceFormula.localTraceProperties_holds UnitaryTraceFormula.os0 UnitaryTraceFormula.hL0 E (2 * Rank.r) w hN (Pi.loc w) (LocalHarmonicAnalysis.locAll.1 E _ Pi w).1.1).2.2.2.2.2.2.2 sph
  have nov : ∀ w, w ∉ S → w ∉ UnitaryTraceFormula.ovP E p := fun w hw q => hw (hp q)
  have key : ∀ i : UnitaryTraceFormula.Ix (2 * Rank.r) S, ∃ b : Ol p,
      ι (b : Ql p) = UnitaryTraceFormula.ev i.1.1 (2 * Rank.r) i.2 (AutomorphicTensorProduct.sat (Pi.loc i.1.1)) :=
    fun i => hI E p ι _ r i.1.1 _ (nov _ i.1.2.1) (Lc _ (hsph _ i.1.2.1)).1
      (fun v => h4 i.1.1 v (nov _ i.1.2.1) (hsph _ i.1.2.1)) i.2 (Nat.lt_succ_iff.1 i.2.2)
  choose b hb using key
  refine ⟨⟨b, fun w => AutomorphicTensorProduct.sat (Pi.loc w), r, fun x => ⟨(Lc _ (hsph _ x.1.2.1)).1, hb x⟩,
    ⟨h1, h2, fun w v hw _ => h4 w v (nov w hw) (hsph w hw)⟩⟩, fun i y hy => ?_⟩
  have hf : (UnitaryTraceComparison.dc (SymplecticTransfer.IntegralGLSubgroup i.1.1 (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk i.1.1 (2 * Rank.r) i.2)).Finite :=
    (UnitaryTraceFormula.hL0 UnitaryTraceFormula.os0 E i.1.1 _ (UnitaryTraceFormula.tk i.1.1 _ i.2)).1
  rw [complexify_eq_mapRingHom, map_dbl ι _ _ hf, DoubleCosetOrbitIsotypic.act_dbl _ _ _ hf,
    (Lc _ (hsph _ i.1.2.1)).2.2.2.2.1 y ((Representation.mem_invariants _ _).2 fun u => hy u u.2) i.2
      (Nat.lt_succ_iff.1 i.2.2)]
  show _ = ι (b i : Ql p) • y
  rw [hb i]
end TypeVectorHeckePoint
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL dbl IsLev)
open WeightedShifting (IxG cong)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CongruenceLevelFixedVectors
open SphericalLevelStatements
section act
open WeightedShifting.LocalHeckeOperators WeightedShifting.PlaceHeckeIdeal
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem res_gl (Λ : Type) [CommRing Λ] (n : ℕ) (S : Finset (Pl E)) (v : Pl E) (hv : v ∉ S) :
    (sphericalLevelOverRing Λ n S).res (localToAdelicGL v) = Level.triv Λ (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) := by
  refine level_eq _ _ (Subgroup.ext fun x => ?_) fun k => rfl
  show localToAdelicGL v x ∈ prodGL (fun w => if w ∈ S then ⊤ else SymplecticTransfer.IntegralGLSubgroup w (Fin n)) ↔ _
  constructor
  · intro h
    have := mem_prod.1 h v
    simpa [cmp_loc, hv] using this
  · intro h
    exact loc_mem (J := fun w => if w ∈ S then ⊤ else SymplecticTransfer.IntegralGLSubgroup w (Fin n)) (by simpa [hv] using h)
theorem act_g (Λ : Type) [CommRing Λ] (n : ℕ) (S : Finset (Pl E)) :
    ∃ a : (sphericalLevelOverRing Λ n S).Act (MvPolynomial (IxG n S) Λ), IsSphericalActionOverRing a := by
  let o : IxG n S → MonoidAlgebra Λ (GLa E n) := fun x =>
    dbl Λ (localToAdelicGL x.1.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin n)) (tb x.1.1 n (x.2.1 : ℕ) x.2.2)
  have pl : ∀ (v : WeightedShifting.Spl S) (δ δ' : GL (Fin n) (Fv E v.1)), (∀ i j, i ≠ j → δ.val i j = 0) →
      (∀ i j, i ≠ j → δ'.val i j = 0) → _ := fun v δ δ' hd hd' =>
    WeightedShifting.PlaceHeckeIdeal.place (sphericalLevelOverRing Λ n S) v.1 (localToAdelicGL v.1) (fun x hx => fac v.1 x hx) (res_gl Λ n S v.1 v.2.1) δ δ' hd hd'
  have mem : ∀ x, o x ∈ (sphericalLevelOverRing Λ n S).hecke := fun x =>
    (pl x.1 (tb x.1.1 n (x.2.1 : ℕ) x.2.2) (tb x.1.1 n (x.2.1 : ℕ) x.2.2) (signedMinusculeDiagonal_apply_of_ne x.1.1 _ x.2.2) (signedMinusculeDiagonal_apply_of_ne x.1.1 _ x.2.2)).1
  have comm : ∀ x y, o x * o y - o y * o x ∈ (sphericalLevelOverRing Λ n S).ideal := fun x y => by
    obtain ⟨v, i, b⟩ := x
    obtain ⟨v', i', b'⟩ := y
    by_cases e : v = v'
    · subst e
      exact (pl v (tb v.1 n (i : ℕ) b) (tb v.1 n (i' : ℕ) b') (signedMinusculeDiagonal_apply_of_ne v.1 _ b) (signedMinusculeDiagonal_apply_of_ne v.1 _ b')).2
    · have e' : v.1 ≠ v'.1 := fun h => e (Subtype.ext h)
      show dbl Λ (localToAdelicGL v.1) _ _ * dbl Λ (localToAdelicGL v'.1) _ _ -
        dbl Λ (localToAdelicGL v'.1) _ _ * dbl Λ (localToAdelicGL v.1) _ _ ∈ _
      rw [dbl_map _ _ _ (orb_fin v.1 _ (signedMinusculeDiagonal_apply_of_ne v.1 _ b)), dbl_map _ _ _ (orb_fin v'.1 _ (signedMinusculeDiagonal_apply_of_ne v'.1 _ b')),
        mapDomain_mul_mapDomain_comm₂ _ _ (fun a c => loc_comm (Ne.symm e') a c), sub_self]
      exact zero_mem _
  obtain ⟨a, -, ha⟩ := (ArithmeticGroupCohomology.actMk Λ (GLa E n) _ (sphericalLevelOverRing Λ n S)).1 o mem comm
  refine ⟨a, fun x => ?_⟩
  show a.op (MvPolynomial.X x) - o x ∈ _
  rw [ha x, sub_self]
  exact zero_mem _
end act
theorem actL : SphericalActionExists := fun F _ _ Λ _ n S => act_g Λ n S
theorem congruenceSubgroup_antitone₂ {E : Fld} [NumberField E] (w : Pl E) (n : ℕ) {a b : ℕ} (h : a ≤ b) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n b ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n a := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ((UnitaryTraceFormula.os0 E w n).2.2.2.2.2.1 _).2.1 ih
theorem fixV : LocalFixedVectorsExist := by
  intro F _ _ n P S hn hs
  have good : ∀ w, (P.loc w).Good := fun w => (LocalHarmonicAnalysis.locAll.1 F n P w).1.1
  have : ∀ w, ∃ (m : ℕ) (y : (P.loc w).Y), y ≠ 0 ∧ (∀ z ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n m, (P.loc w).π z y = y) ∧
      (w ∉ S → ∀ z ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n), (P.loc w).π z y = y) := fun w => by
    by_cases hw : w ∈ S
    · obtain ⟨m, y, h0, h1⟩ := UnitaryTraceFormula.LocalRepresentationTraces.fixes_ex UnitaryTraceFormula.os0 (good w)
      exact ⟨m, y, h0, h1, fun h => absurd hw h⟩
    · obtain ⟨y, h0, h1⟩ := hs w hw
      exact ⟨0, y, h0, fun z hz => h1 z (UnitaryTraceFormula.LocalRepresentationTraces.principalCongruenceSubgroup_le_maximalCompact₂ UnitaryTraceFormula.os0 0 hz), fun _ => h1⟩
  choose m y h0 h1 h2 using this
  refine ⟨m, y, fun m' hm => ⟨h0, fun w _ z hz => h1 w z (congruenceSubgroup_antitone₂ w n (hm w) hz), h2, fun x => ?_⟩⟩
  obtain ⟨⟨w, hw, hc⟩, i, b⟩ := x
  rw [DoubleCosetOrbitIsotypic.act_dbl _ _ _ (UnitaryTraceFormula.LocalRepresentationTraces.finite_doubleCoset_maximalCompact _)]
  cases b
  · exact UnitaryTraceFormula.LocalRepresentationTraces.heckeOperator_inv_eq_smul_of_spherical (good w) (hs w hw) (Nat.lt_succ_iff.1 i.2) (h2 w hw)
  · exact UnitaryTraceFormula.LocalRepresentationTraces.hk_tk_eq_ev_sat_smul (good w) (hs w hw) (Nat.lt_succ_iff.1 i.2) (h2 w hw)
end CongruenceLevelFixedVectors
end AutomorphicCohomology
end
end
section
namespace AutomorphicCohomology
namespace EigensystemRepresentation
theorem eigPi_of (h1 : SphericalLevelStatements.IntegralWeightModelExists) (h2 : SphericalLevelStatements.Devis) : EigPiOf :=
  SphericalLevelStatements.asm AbstractCohomologyComparison.bridgeOf h1 CongruenceLevelFixedVectors.fixV CongruenceLevelFixedVectors.actL EigensystemOccurrenceProof.eigBrOf h2 FiniteCoefficientAlgebra.algO FiniteCoefficientAlgebra.algE EigensystemFinalAssembly.final
end EigensystemRepresentation
end AutomorphicCohomology
end
