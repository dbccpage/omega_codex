import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.LatticeDatum
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.SphericalOperators
import Gln.Reciprocity.RegularWeight.PadicGroups.SupercuspidalTypes.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.LatticeStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.HermitianSplitting
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.ConjugatePlaces
section
namespace AutomorphicCohomology

theorem fSEx_holds : FSEx :=
  CuspidalTypeExistence.cuspidalType_exists_of_parts CuspidalTypeGroup.fsGrp_holds CuspidalTypeRadical.fsRad CuspidalTypeCharacter.fsChr_holds fsCusp_holds

end AutomorphicCohomology
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent unitaryProductLevel₂ IsLocalUnitaryEmbedding)
open ArithmeticGroupCohomology (Level polyOp cosetCoef)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
variable [Rank]
namespace PlacesOverPrimeDoubleCosets
open UnitaryHeckeGenerators
variable {E : Fld} [NumberField E] [IsCMField E] {ℓ : ℕ}
theorem overPrime_cP (w : Pl E) : (ℓ : 𝓞 E) ∈ (UnitaryLift.cP w).asIdeal ↔ (ℓ : 𝓞 E) ∈ w.asIdeal := by
  show (ℓ : 𝓞 E) ∈ Ideal.comap _ w.asIdeal ↔ _
  rw [Ideal.mem_comap, map_natCast]
theorem isLocUU_jw {w : Pl E} (hw : UnitaryLift.cP w ≠ w) : IsLocalUnitaryEmbedding w (jw w) := by
  rw [jw, dif_pos hw]
  exact IwahoriModel.VC.UnitaryInvolutionComparison.isLocalUnitaryEmbedding_splitPlace w hw
theorem localEmbedding_unique {w : Pl E} (hw : UnitaryLift.cP w ≠ w) {j : GL (Fin (2 * Rank.r)) (Fv E w) →* UUa E} (hj : IsLocalUnitaryEmbedding w j) : j = jw w :=
  (IwahoriModel.VC.localUnitaryEmbedding_exists E w hw).unique hj (isLocUU_jw hw)
def supportedOverPrime₂ (E : Fld) [NumberField E] [IsCMField E] (ℓ : ℕ) : Subgroup (UUa E) :=
  ⨅ (w : Pl E) (_ : (ℓ : 𝓞 E) ∉ w.asIdeal), (unitaryLocalComponent w).ker
theorem mem_supportedOverPrime {x : UUa E} : x ∈ supportedOverPrime₂ E ℓ ↔ SupportedOverPrime.IsSupportedOver ℓ x := by
  simp only [supportedOverPrime₂, Subgroup.mem_iInf, MonoidHom.mem_ker, SupportedOverPrime.IsSupportedOver]
theorem jw_mem_supportedOverPrime_of_ne {w : Pl E} (hw : UnitaryLift.cP w ≠ w) (hl : (ℓ : 𝓞 E) ∈ w.asIdeal) (h : GL (Fin (2 * Rank.r)) (Fv E w)) :
    jw w h ∈ supportedOverPrime₂ E ℓ := mem_supportedOverPrime.2 fun u hu => (isLocUU_jw hw).other h u (fun e => hu (e ▸ hl))
  (fun e => hu (by rw [e, overPrime_cP]; exact hl))
theorem dbl_fin (w : Pl E) (i : ℕ) :
    (MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) ((UnitaryTraceFormula.tk w (2 * Rank.r) i : GL (Fin (2 * Rank.r)) (Fv E w)) :
      GL (Fin (2 * Rank.r)) (Fv E w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))).Finite :=
  SphericalOperatorsAllLevels.orb_fin w _ (SphericalOperatorsAllLevels.tk_apply_eq_zero_of_ne₂ w i)
variable {S G H : Type} [CommRing S] [Group G] [Group H]
theorem dbl_sum (j : H →* G) (K : Subgroup H) (δ : H) (hf : (MulAction.orbit K (δ : H ⧸ K)).Finite) :
    ArithmeticGroupCohomology.dbl S j K δ = ∑ h ∈ hf.toFinset, MonoidAlgebra.single (j h.out) 1 := by
  rw [ArithmeticGroupCohomology.dbl, finsum_mem_eq_finite_toFinset_sum _ hf]
theorem dbl_map (j : H →* G) (K : Subgroup H) (δ : H) (hf : (MulAction.orbit K (δ : H ⧸ K)).Finite) :
    ArithmeticGroupCohomology.dbl S j K δ = MonoidAlgebra.mapDomain j (ArithmeticGroupCohomology.dbl S (MonoidHom.id H) K δ) := by
  rw [dbl_sum j K δ hf, dbl_sum _ K δ hf]
  have := map_sum (MonoidAlgebra.mapDomainRingHom S j) (fun h : H ⧸ K => MonoidAlgebra.single ((MonoidHom.id H) h.out) (1 : S)) hf.toFinset
  refine Eq.trans ?_ this.symm
  refine Finset.sum_congr rfl fun h _ => ?_
  show _ = MonoidAlgebra.mapDomain j _
  simp [MonoidAlgebra.mapDomain_single]
theorem dbl_cast (j : H →* G) (K : Subgroup H) (δ : H) (hf : (MulAction.orbit K (δ : H ⧸ K)).Finite) :
    ArithmeticGroupCohomology.dbl S j K δ = MonoidAlgebra.mapRingHom G (Int.castRingHom S) (ArithmeticGroupCohomology.dbl ℤ j K δ) := by
  rw [dbl_sum j K δ hf, dbl_sum j K δ hf, map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  ext g
  simp [MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_single]
theorem dbl_supp (j : H →* G) (K : Subgroup H) (δ : H) (hf : (MulAction.orbit K (δ : H ⧸ K)).Finite) (B : Subgroup G)
    (hB : ∀ h, j h ∈ B) : ArithmeticGroupCohomology.dbl S j K δ ∈ (MonoidAlgebra.mapDomainAlgHom S S B.subtype).range := by
  rw [dbl_sum j K δ hf]
  refine Subalgebra.sum_mem _ fun h _ => (ArithmeticGroupCohomology.PolynomialOperatorMap₂.mem_range_iff B _).2 fun g hg => ?_
  rw [MonoidAlgebra.coeff_single] at hg
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hg)]
  exact hB _
end PlacesOverPrimeDoubleCosets
end AutomorphicCohomology
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent unitaryProductLevel₂ IsLocalUnitaryEmbedding)
open ArithmeticGroupCohomology (Level polyOp cosetCoef)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
variable [Rank]
namespace CosetCoefficientsOverPrime
open UnitaryHeckeGenerators PlacesOverPrimeDoubleCosets
variable {E : Fld} [NumberField E] [IsCMField E] {ℓ : ℕ}
theorem unitaryHeckeOperator_eq_map_int (Λ : Type) [CommRing Λ] (p : Pl E × ℕ) :
    opU Λ ℓ p = MonoidAlgebra.mapRingHom (UUa E) (Int.castRingHom Λ) (opU ℤ ℓ p) := by
  unfold opU
  split_ifs with h
  · exact dbl_cast _ _ _ (dbl_fin p.1 p.2)
  · exact (map_one _).symm
theorem jw_mem_supportedOverPrime {w : Pl E} (hl : (ℓ : 𝓞 E) ∈ w.asIdeal) (h : GL (Fin (2 * Rank.r)) (Fv E w)) : jw w h ∈ supportedOverPrime₂ E ℓ := by
  by_cases hw : UnitaryLift.cP w ≠ w
  · exact jw_mem_supportedOverPrime_of_ne hw hl h
  · rw [jw, dif_neg hw]
    exact one_mem _
theorem unitaryHeckeOperator_mem_range (Λ : Type) [CommRing Λ] (p : Pl E × ℕ) :
    opU Λ ℓ p ∈ (MonoidAlgebra.mapDomainAlgHom Λ Λ (supportedOverPrime₂ E ℓ).subtype).range := by
  unfold opU
  split_ifs with h
  · exact dbl_supp _ _ _ (dbl_fin p.1 p.2) _ (jw_mem_supportedOverPrime h.1)
  · exact one_mem _
theorem poly_supp (Λ : Type) [CommRing Λ] (P : MvPolynomial (Pl E × ℕ) Λ) :
    ∀ h ∈ (polyOp (opU Λ ℓ) P).coeff.support, h ∈ supportedOverPrime₂ E ℓ :=
  ArithmeticGroupCohomology.PolynomialOperatorMap₂.polyOp_supp _ _ (fun p => (ArithmeticGroupCohomology.PolynomialOperatorMap₂.mem_range_iff _ _).1 (unitaryHeckeOperator_mem_range Λ p)) P
theorem mem_prodLevel_iff {J : LocalLevelFamily E} {x : UUa E} : x ∈ unitaryProductLevel₂ J ↔ ∀ w, unitaryLocalComponent w x ∈ J w := Subgroup.mem_iInf
theorem mem_iff {J : LocalLevelFamily E} (hJ : ∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))
    {u k h : UUa E} (hu : u ∈ supportedOverPrime₂ E ℓ) (hk : k ∈ unitaryProductLevel₂ J) (hh : h ∈ supportedOverPrime₂ E ℓ) :
    (u * k)⁻¹ * h ∈ unitaryProductLevel₂ J ↔ (u * k)⁻¹ * h ∈ K0 E ℓ := by
  have off : ∀ w, (ℓ : 𝓞 E) ∉ w.asIdeal → unitaryLocalComponent w ((u * k)⁻¹ * h) = (unitaryLocalComponent w k)⁻¹ := fun w hw => by
    rw [map_mul, map_inv, map_mul, mem_supportedOverPrime.1 hu w hw, mem_supportedOverPrime.1 hh w hw]
    group
  rw [K0, mem_prodLevel_iff, mem_prodLevel_iff]
  refine forall_congr' fun w => ?_
  by_cases hw : (ℓ : 𝓞 E) ∈ w.asIdeal
  · rw [if_pos hw, hJ w hw]
  · rw [if_neg hw, off w hw]
    exact iff_of_true (inv_mem (mem_prodLevel_iff.1 hk w)) (Subgroup.mem_top _)
theorem cc_over {Λ : Type} [CommRing Λ] {J : LocalLevelFamily E}
    (hJ : ∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))
    (z : MonoidAlgebra Λ (UUa E)) (hz : ∀ h ∈ z.coeff.support, h ∈ supportedOverPrime₂ E ℓ) (x : UUa E) :
    cosetCoef (unitaryProductLevel₂ J) z x = if SupportedOverPrime.IsSupportedOverMulLevel ℓ (unitaryProductLevel₂ J) x then cosetCoef (K0 E ℓ) z x else 0 := by
  unfold cosetCoef
  rw [Finset.sum_filter]
  split_ifs with hx
  · obtain ⟨u, k, hu, hk, rfl⟩ := hx
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun h hs => ?_
    rw [if_congr (mem_iff hJ (mem_supportedOverPrime.2 hu) hk (hz h hs)) rfl rfl]
  · refine Finset.sum_eq_zero fun h hs => if_neg fun hm => hx ⟨h, (x⁻¹ * h)⁻¹, mem_supportedOverPrime.1 (hz h hs), inv_mem hm, ?_⟩
    group
theorem ringHom_map_genericElement {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (N : ℕ) (t : ℕ → A) :
    f (WeightedShifting.heckeResultantGenericElement N ℓ t) = WeightedShifting.heckeResultantGenericElement N ℓ (f ∘ t) := by
  unfold WeightedShifting.heckeResultantGenericElement
  rw [map_mul, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp
  · show f.toIntAlgHom (MvPolynomial.aeval t _) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
end CosetCoefficientsOverPrime
end AutomorphicCohomology
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent unitaryProductLevel₂ IsLocalUnitaryEmbedding)
open ArithmeticGroupCohomology (Level polyOp cosetCoef)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
variable [Rank]
namespace GenericElementConjugationSwap
open UnitaryHeckeGenerators PlacesOverPrimeDoubleCosets CosetCoefficientsOverPrime
theorem sph_act (hH : HeckeOperatorsCommuteModIdeal) : SphAct := by
  intro E _ _ ℓ hℓ hs hsp Λ _ J L hJ hK hχ
  obtain ⟨hm, hc⟩ := hH E ℓ hℓ hsp Λ J L hJ hK hχ
  obtain ⟨a, ha, hX⟩ := (ArithmeticGroupCohomology.actMk Λ (UUa E) (Pl E × ℕ) L).1 (opU Λ ℓ) hm hc
  let t : Pl E → ℕ → MvPolynomial (Pl E × ℕ) Λ := fun w i => if i = 0 then 1 else MvPolynomial.X (w, i)
  refine ⟨a, ∏ᶠ w ∈ {w : Pl E | (ℓ : 𝓞 E) ∈ w.asIdeal}, WeightedShifting.heckeResultantGenericElement (2 * Rank.r) ℓ (t w),
    ⟨t, rfl, fun w hw => ⟨rfl, fun i h1 h2 => ?_⟩⟩, fun s => ⟨a.op s, by rw [sub_self]; exact zero_mem _, fun h hh => ?_⟩⟩
  · refine ⟨hsp w hw, jw w, isLocUU_jw (hsp w hw), ?_⟩
    have e : t w i = MvPolynomial.X (w, i) := if_neg (by omega)
    rw [e, hX, ← dbl_map _ _ _ (dbl_fin w i)]
    unfold opU
    rw [if_pos ⟨hw, h1, h2⟩, sub_self]
    exact zero_mem _
  · rw [ha] at hh
    exact mem_supportedOverPrime.1 (poly_supp Λ s h hh)
variable {E : Fld} [NumberField E] [IsCMField E] {ℓ : ℕ}
theorem finite_places_dividing (hℓ : ℓ.Prime) : {w : Pl E | (ℓ : 𝓞 E) ∈ w.asIdeal}.Finite :=
  Set.finite_coe_iff.1 (AutomorphicCohomology.ConjugatePlacePairs.finite_over (E := E) hℓ)
def conjugateVariable (p : Pl E × ℕ) : Pl E × ℕ := (UnitaryLift.cP p.1, p.2)
theorem rename_swap_genericPolynomial (hℓ : ℓ.Prime) : MvPolynomial.rename conjugateVariable (genericHeckePolynomial E ℓ) = genericHeckePolynomial E ℓ := by
  unfold genericHeckePolynomial
  have hm := MonoidHom.map_finprod_mem (fun w : Pl E => WeightedShifting.heckeResultantGenericElement (2 * Rank.r) ℓ fun i =>
    if i = 0 then (1 : MvPolynomial (Pl E × ℕ) ℤ) else MvPolynomial.X (w, i))
    (MvPolynomial.rename (R := ℤ) (conjugateVariable (E := E))).toRingHom.toMonoidHom (finite_places_dividing hℓ)
  refine Eq.trans hm ?_
  refine finprod_mem_eq_of_bijOn (fun w => UnitaryLift.cP w) ⟨fun w hw => (overPrime_cP w).2 hw, fun u _ v _ e => ?_, fun w hw => ⟨UnitaryLift.cP w,
    (overPrime_cP w).2 hw, AutomorphyLiftingStatement.cPl_cPl w⟩⟩ fun w hw => ?_
  · have := congrArg UnitaryLift.cP e
    simpa only [UnitaryLift.cP, AutomorphyLiftingStatement.cPl_cPl] using this
  · show (MvPolynomial.rename conjugateVariable).toRingHom (WeightedShifting.heckeResultantGenericElement _ _ _) = _
    rw [ringHom_map_genericElement]
    congr 1
    funext i
    by_cases h : i = 0 <;> simp [h, conjugateVariable]
end GenericElementConjugationSwap
end AutomorphicCohomology
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent unitaryProductLevel₂ IsLocalUnitaryEmbedding)
open ArithmeticGroupCohomology (Level polyOp cosetCoef)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
variable [Rank]
namespace GenericOperatorSymmetry
open UnitaryHeckeGenerators PlacesOverPrimeDoubleCosets CosetCoefficientsOverPrime GenericElementConjugationSwap
variable {E : Fld} [NumberField E] [IsCMField E] {ℓ : ℕ}
def zN (E : Fld) [NumberField E] [IsCMField E] (ℓ n : ℕ) : MonoidAlgebra ℤ (UUa E) :=
  polyOp (opU ℤ ℓ) (genericHeckePolynomial E ℓ ^ n)
theorem sym (hH : HeckeOperatorsCommuteModIdeal) (hT : OpTr) (hℓ : ℓ.Prime) (hsp : ∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → UnitaryLift.cP w ≠ w)
    (J : LocalLevelFamily E) (hJ : ∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (n : ℕ) (x : UUa E) :
    cosetCoef (unitaryProductLevel₂ J) (zN E ℓ n) x⁻¹ = cosetCoef (unitaryProductLevel₂ J) (zN E ℓ n) x := by
  obtain ⟨hm, hc⟩ := hH E ℓ hℓ hsp ℤ J (Level.triv ℤ (unitaryProductLevel₂ J)) hJ rfl (fun _ _ => rfl)
  have tr := ArithmeticGroupCohomology.ReversedDiagonalTranspose.tr_poly (opU ℤ ℓ) (fun p => opU ℤ ℓ (conjugateVariable p)) hm hc
    (fun p => hT E ℓ hℓ hsp J hJ p) (genericHeckePolynomial E ℓ ^ n)
  obtain ⟨c0, hc1, hc2⟩ := (ArithmeticGroupCohomology.actMk ℤ (UUa E) (Pl E × ℕ) (Level.triv ℤ (unitaryProductLevel₂ J))).1 (opU ℤ ℓ) hm hc
  have e := PolynomialOperatorMap.op_poly c0 (fun p => MvPolynomial.X (conjugateVariable p)) (fun p => opU ℤ ℓ (conjugateVariable p)) (fun p => hm _)
    (fun p q => hc _ _) (fun p => by rw [hc2, sub_self]; exact zero_mem _) (genericHeckePolynomial E ℓ ^ n)
  have e2 : MvPolynomial.aeval (fun p => (MvPolynomial.X (conjugateVariable p) : MvPolynomial (Pl E × ℕ) ℤ)) (genericHeckePolynomial E ℓ ^ n) =
      genericHeckePolynomial E ℓ ^ n := by
    have hr : (MvPolynomial.aeval fun p => (MvPolynomial.X (conjugateVariable p) : MvPolynomial (Pl E × ℕ) ℤ)) =
        MvPolynomial.rename conjugateVariable := MvPolynomial.algHom_ext fun p => by simp
    rw [hr, map_pow, rename_swap_genericPolynomial (E := E) hℓ]
  rw [e2, hc1] at e
  have h := tr x⁻¹
  rw [inv_inv, ← ArithmeticGroupCohomology.ReversedDiagonalTranspose.cc_congr e x] at h
  exact h
end GenericOperatorSymmetry
end AutomorphicCohomology
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent unitaryProductLevel₂ IsLocalUnitaryEmbedding)
open ArithmeticGroupCohomology (Level polyOp cosetCoef)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
variable [Rank]
namespace GenericElementCosetCoefficients
open UnitaryHeckeGenerators PlacesOverPrimeDoubleCosets CosetCoefficientsOverPrime GenericElementConjugationSwap GenericOperatorSymmetry
variable {E : Fld} [NumberField E] [IsCMField E] {ℓ : ℕ}
theorem gen_cc (hH : HeckeOperatorsCommuteModIdeal) (hP : ResultantDependsOnInitialTerms) (hℓ : ℓ.Prime) (hsp : ∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → UnitaryLift.cP w ≠ w)
    {Λ T : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] (J : LocalLevelFamily E)
    (hJ : ∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))
    (a : (Level.triv Λ (unitaryProductLevel₂ J)).Act T) (g : T) (hg : IsGen a ℓ g) (n : ℕ) (x : UUa E) :
    cosetCoef (unitaryProductLevel₂ J) (a.op (g ^ n)) x = ((cosetCoef (unitaryProductLevel₂ J) (zN E ℓ n) x : ℤ) : Λ) := by
  obtain ⟨t, rfl, ht⟩ := hg
  obtain ⟨hm, hc⟩ := hH E ℓ hℓ hsp Λ J (Level.triv Λ (unitaryProductLevel₂ J)) hJ rfl (fun _ _ => rfl)
  let s : Pl E × ℕ → T := fun p => if (ℓ : 𝓞 E) ∈ p.1.asIdeal ∧ 1 ≤ p.2 ∧ p.2 ≤ 2 * Rank.r then t p.1 p.2 else 1
  have hs : ∀ p, a.op (s p) - opU Λ ℓ p ∈ (Level.triv Λ (unitaryProductLevel₂ J)).ideal := by
    rintro ⟨w, i⟩
    by_cases h : (ℓ : 𝓞 E) ∈ w.asIdeal ∧ 1 ≤ i ∧ i ≤ 2 * Rank.r
    · obtain ⟨-, j, hj, e⟩ := (ht w h.1).2 i h.2.1 h.2.2
      rw [localEmbedding_unique (hsp w h.1) hj, ← dbl_map _ _ _ (dbl_fin w i)] at e
      simp only [s, opU, if_pos h]
      exact e
    · simp only [s, opU, if_neg h]
      have := a.alg 1
      rwa [map_one, map_one] at this
  have hgen : (∏ᶠ w ∈ {w : Pl E | (ℓ : 𝓞 E) ∈ w.asIdeal}, WeightedShifting.heckeResultantGenericElement (2 * Rank.r) ℓ (t w)) =
      MvPolynomial.aeval s (genericHeckePolynomial E ℓ) := by
    unfold genericHeckePolynomial
    have hm := MonoidHom.map_finprod_mem (fun w : Pl E => WeightedShifting.heckeResultantGenericElement (2 * Rank.r) ℓ fun i =>
      if i = 0 then (1 : MvPolynomial (Pl E × ℕ) ℤ) else MvPolynomial.X (w, i))
      (MvPolynomial.aeval (R := ℤ) s).toRingHom.toMonoidHom (finite_places_dividing hℓ)
    refine Eq.trans ?_ hm.symm
    refine finprod_mem_congr rfl fun w hw => ?_
    show _ = (MvPolynomial.aeval (R := ℤ) s).toRingHom (WeightedShifting.heckeResultantGenericElement _ _ _)
    rw [ringHom_map_genericElement]
    unfold WeightedShifting.heckeResultantGenericElement
    congr 1
    refine hP T _ _ _ _ fun i hi => ?_
    by_cases h0 : i = 0
    · subst h0
      simp [(ht w hw).1]
    · have h1 : 1 ≤ i := Nat.one_le_iff_ne_zero.2 h0
      have hw' : (ℓ : 𝓞 E) ∈ w.asIdeal := hw
      simp [h0, s, hw', h1, hi]
  have key := PolynomialOperatorMap.op_poly a s (opU Λ ℓ) hm hc hs (MvPolynomial.map (Int.castRingHom Λ) (genericHeckePolynomial E ℓ ^ n))
  have e1 : MvPolynomial.aeval s (MvPolynomial.map (Int.castRingHom Λ) (genericHeckePolynomial E ℓ ^ n)) =
      (MvPolynomial.aeval (R := ℤ) s (genericHeckePolynomial E ℓ)) ^ n := by
    rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap, map_pow]
  have e2 : polyOp (opU Λ ℓ) (MvPolynomial.map (Int.castRingHom Λ) (genericHeckePolynomial E ℓ ^ n)) =
      MonoidAlgebra.mapRingHom (UUa E) (Int.castRingHom Λ) (zN E ℓ n) := by
    rw [PolynomialOperatorMap.polyOp_cast, zN, PolynomialOperatorMap.map_polyOp]
    congr 1
    funext p
    exact unitaryHeckeOperator_eq_map_int Λ p
  rw [hgen, ← e1, ArithmeticGroupCohomology.ReversedDiagonalTranspose.cc_congr key x, e2, PolynomialOperatorMap.cc_map]
  rfl
end GenericElementCosetCoefficients
end AutomorphicCohomology
end
end
