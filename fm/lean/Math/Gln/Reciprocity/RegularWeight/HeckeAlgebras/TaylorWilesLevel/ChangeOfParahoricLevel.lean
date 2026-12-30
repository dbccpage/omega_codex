import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.TameSums
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.LevelChangeMap
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.PerfectPairingCharacterModule
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.ChainComplexComparison
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.ResidualCohomologyFinite
import Gln.Reciprocity.RegularWeight.PadicGroups.Parahorics.TaylorWilesParahoric
section

open scoped Classical NumberField
open CharactersWithLocalConditions NumberField
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL IsLev)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.ParahoricLevelChange
variable {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] {J J' : LvJ L m} {S : Finset (Pl L)}

theorem parahoricLevel_mono (hJJ : ∀ w, J w ≤ J' w) : levelAwayFromPrime l J ≤ levelAwayFromPrime l J' := fun g hg => LocalComponentCommutation.mem_prod.2 fun u => by
  have := LocalComponentCommutation.mem_prod.1 hg u
  by_cases hu : u ∈ UnitaryTraceFormula.ovP L l
  · rw [if_pos hu]; exact Subgroup.mem_top _
  · rw [if_neg hu] at this ⊢; exact hJJ u this

theorem levelData_ext {q : ℕ} {w : Fin q → Pl L} {𝒢 : Type} [Group 𝒢] {K : Subgroup 𝒢}
    (D₁ D₂ : HyperspecialFactorData w m 𝒢 K) (hj : D₁.j = D₂.j) (hp : D₁.p = D₂.p) : D₁ = D₂ := by
  cases D₁; cases D₂; simp only at hj hp; subst hj hp; rfl

variable {E : LocalLiftingRing.Cf l} {q n : ℕ} (Y' : TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J') (sphericalHeckeMultiset m S))
  {Q : FramedDeformation.TaylorWilesPrimes q} {Iw : Set (Pl L)}

theorem j_maximalCompact_mem_parahoricLevel (hG : IsHyperspecialOutsideLevel l J S) (hG' : IsHyperspecialOutsideLevel l J' S) (hwS : ∀ i, Y'.w i ∉ S) (hY : TwOf Y' Q Iw) :
    ∀ h ∈ MaximalCompactAtQ Y'.w m, Y'.D.j h ∈ levelAwayFromPrime l J := by
  intro h hh
  have hb := Y'.D.jK h hh
  refine LocalComponentCommutation.mem_prod.2 fun u => ?_
  have hbu := LocalComponentCommutation.mem_prod.1 hb u
  by_cases hu : u ∈ UnitaryTraceFormula.ovP L l
  · rw [if_pos hu]; exact Subgroup.mem_top _
  · rw [if_neg hu] at hbu ⊢
    by_cases hr : ∃ i, u = Y'.w i
    · obtain ⟨i, rfl⟩ := hr
      rw [hG.off _ (hwS i)]; rw [hG'.off _ (hwS i)] at hbu; exact hbu
    · simp only [not_exists] at hr
      rw [hY.emb h u hr]; exact one_mem _

def levelDataEnlarge (hG : IsHyperspecialOutsideLevel l J S) (hG' : IsHyperspecialOutsideLevel l J' S) (hJJ : ∀ w, J w ≤ J' w) (hwS : ∀ i, Y'.w i ∉ S)
    (hY : TwOf Y' Q Iw) : HyperspecialFactorData Y'.w m (GLa L m) (levelAwayFromPrime l J) where
  j := Y'.D.j
  p := Y'.D.p
  pj := Y'.D.pj
  cm := Y'.D.cm
  pK u hu := Y'.D.pK u (parahoricLevel_mono hJJ hu)
  jK := j_maximalCompact_mem_parahoricLevel Y' hG hG' hwS hY

theorem levelDataEnlarge_eq (hG : IsHyperspecialOutsideLevel l J S) (hG' : IsHyperspecialOutsideLevel l J' S) (hJJ : ∀ w, J w ≤ J' w) (hwS : ∀ i, Y'.w i ∉ S)
    (hY : TwOf Y' Q Iw) (hw : Function.Injective Y'.w) : levelDataEnlarge Y' hG hG' hJJ hwS hY = FullLevelAbovePrime.levelTopAboveFactors hG hw hwS := by
  refine levelData_ext _ _ (MonoidHom.ext fun h => LocalComponentCommutation.gl_ext fun u => ?_) (MonoidHom.ext fun g => funext fun i => ?_)
  · show localComponentGL u (Y'.D.j h) = localComponentGL u (LocalProductEmbedding.localProductEmbeddingGL hw h)
    by_cases hr : ∃ i, u = Y'.w i
    · obtain ⟨i, rfl⟩ := hr
      rw [← hY.proj (Y'.D.j h) i, Y'.D.pj, LocalProductEmbedding.cmpGL_localProductEmbedding]
    · simp only [not_exists] at hr
      rw [hY.emb h u hr, LocalProductEmbedding.cmpGL_localProductEmbedding_of_ne hw hr h]
  · exact hY.proj g i

end NormFunctor.ParahoricLevelChange
end
end
section

open scoped Classical NumberField
open CharactersWithLocalConditions NumberField
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL IsLev)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.SmallLevelSystem
open NormFunctor.ParahoricLevelChange
variable {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] {J J' : LvJ L m} {S : Finset (Pl L)}
variable {E : LocalLiftingRing.Cf l} {q n : ℕ} (Y' : TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J') (sphericalHeckeMultiset m S))
  {Q : FramedDeformation.TaylorWilesPrimes q} {Iw : Set (Pl L)}

theorem hI_of (hY : TwOf Y' Q Iw) : ∀ x i, (Y'.inj x).1.1 ≠ Y'.w i := fun x i => ((hY.rng (Y'.inj x)).1 ⟨x, rfl⟩).2 i

section mk
variable (hG : IsHyperspecialOutsideLevel l J S) (hG' : IsHyperspecialOutsideLevel l J' S) (hJJ : ∀ w, J w ≤ J' w) (hwS : ∀ i, Y'.w i ∉ S)
  (hY : TwOf Y' Q Iw) (hw : Function.Injective Y'.w) (hm : 0 < m)

include hw in
theorem sysSmall (A : Type) [CommRing A] : ∃ a : (Level.triv A ((levelDataEnlarge Y' hG hG' hJJ hwS hY).lev ⊥)).Act
    (MvPolynomial Y'.I A), IsSys a (sphericalHeckeMultiset m S ∘ Y'.inj) := by
  rw [levelDataEnlarge_eq Y' hG hG' hJJ hwS hY hw]
  exact BottomLevelSystem.sysBot hw (FullLevelAbovePrime.levelTopAbove l J) (FullLevelAbovePrime.levelTopAbove_eq_Kx hG hwS) (FullLevelAbovePrime.levelTopAbove_eq_integralGL_of_notMem hG) Y'.inj (hI_of Y' hY) A

abbrev opsOne : Y'.I ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) → Multiset (GLa L m) :=
  Sum.elim (sphericalHeckeMultiset m S ∘ Y'.inj) (Sum.elim (fun z => {Y'.D.j (diamondElementPi Y'.u z)}) Y'.XU)

include hw hm in
theorem oneSmall : ∃ a : (Level.triv (LocalLiftingRing.OE E) ((levelDataEnlarge Y' hG hG' hJJ hwS hY).lev (IwahoriPowerSubgroupPi Y'.w m (l ^ n)))).Act
    (MvPolynomial (Y'.I ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m)) (LocalLiftingRing.OE E)), IsSys a (opsOne Y') := by
  have hU' : ∀ z, (levelDataEnlarge Y' hG hG' hJJ hwS hY).IsDoubleCosetList (IwahoriPowerSubgroupPi Y'.w m (l ^ n))
      (piQ Y'.ϖ z.1 (TameTaylorWilesSystems.firstS m (z.2.val + 1))) (Y'.XU z) := Y'.hU
  change ∃ a : (Level.triv (LocalLiftingRing.OE E) ((levelDataEnlarge Y' hG hG' hJJ hwS hY).lev (IwahoriPowerSubgroupPi Y'.w m (l ^ n)))).Act _,
    IsSys a (Sum.elim (sphericalHeckeMultiset m S ∘ Y'.inj) (Sum.elim (fun z => {(levelDataEnlarge Y' hG hG' hJJ hwS hY).j (diamondElementPi Y'.u z)}) Y'.XU))
  rw [levelDataEnlarge_eq Y' hG hG' hJJ hwS hY hw] at hU' ⊢
  exact DiamondCommutation₃.sysOne hw (FullLevelAbovePrime.levelTopAbove l J) (FullLevelAbovePrime.levelTopAbove_eq_Kx hG hwS) (FullLevelAbovePrime.levelTopAbove_eq_integralGL_of_notMem hG) Y'.inj (hI_of Y' hY) (LocalLiftingRing.OE E) Y'.tw hm
    Y'.XU hU'

include hw hm in
theorem canonSmall : ∃ c : (Level.triv (LocalLiftingRing.OE E) ((levelDataEnlarge Y' hG hG' hJJ hwS hY).lev (IwahoriPowerSubgroupPi Y'.w m (l ^ n)))).Act
    (MvPolynomial (Y'.I ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m)) (LocalLiftingRing.OE E)),
    c.op = ArithmeticGroupCohomology.polyOp (fun i => opS (LocalLiftingRing.OE E) (opsOne Y' i)) ∧ IsSys c (opsOne Y') := by
  obtain ⟨a, ha⟩ := oneSmall Y' hG hG' hJJ hwS hY hw hm
  exact CohomologyIsoCommuting.canon ha

end mk

end NormFunctor.SmallLevelSystem
end
end
section

open scoped Classical NumberField
open CharactersWithLocalConditions NumberField
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL IsLev)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.KillingDescentRelIndex
open NormFunctor.ParahoricLevelChange NormFunctor.SmallLevelSystem

theorem kill_desc {S Γ 𝒢 I N : Type} [CommRing S] [Group Γ] [Group 𝒢] [AddCommGroup N] [Module S N]
    {Ks Kb : Subgroup 𝒢} (hle : Ks ≤ Kb) [((Level.triv S Ks).K.subgroupOf (Level.triv S Kb).K).Normal]
    [((Level.triv S Ks).K.subgroupOf (Level.triv S Kb).K).FiniteIndex]
    (o : I → MonoidAlgebra S 𝒢) (ho : ∀ i, o i ∈ CohomologyIsoCommuting.commutingOperatorAlgebra Ks Kb)
    (cs : (Level.triv S Ks).Act (MvPolynomial I S)) (hcs : cs.op = ArithmeticGroupCohomology.polyOp o)
    (cb : (Level.triv S Kb).Act (MvPolynomial I S)) (hcb : cb.op = ArithmeticGroupCohomology.polyOp o)
    (a' : (Level.triv S Kb).Act (MvPolynomial I S)) (ha' : ∀ t, cb.op t - a'.op t ∈ (Level.triv S Kb).ideal)
    (ρ : Representation S Γ N) (ι : Γ →* 𝒢) (Dv : ℕ) (hvan : ∀ j, Dv < j → Subsingleton (AutomorphicCohomology.coefficientCohomology a' ρ ι j))
    (𝔞 : Ideal (MvPolynomial I S)) (hk : ∀ f ∈ 𝔞, ∀ j, ∀ x : AutomorphicCohomology.coefficientCohomology cs ρ ι j, f • x = 0) :
    ∀ f ∈ 𝔞 ^ (Dv + 1), ∀ j, ∀ x : AutomorphicCohomology.coefficientCohomology a' ρ ι j, f • x = 0 := by
  intro f hf j x
  by_cases hj : Dv < j
  · have := hvan j hj; exact Subsingleton.elim _ _
  · have : Fintype (ArithmeticGroupCohomology.LevelDescentCohomology.Delta (Level.triv S Kb) (Level.triv S Ks)) := Fintype.ofFinite _
    have hf' : f ∈ 𝔞 ^ (j + 1) := Ideal.pow_le_pow_right (by omega) hf
    have h1 := CochainDifferentials.twisted_level_descent (a := cb) (a' := cs) ρ ι hle (fun k => rfl) (fun t => by rw [hcb, hcs])
      (fun t k => by rw [hcs]; exact CohomologyIsoCommuting.polyOp_commutator_single_mem_ideal o ho t k.1 k.2) 𝔞 j (fun i hi t ht x => hk t ht i x) f hf'
    exact CohomologyIsoCommuting.kill_congr cb a' ρ ι j ha' f h1 x

variable {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] {J J' : LvJ L m} {S : Finset (Pl L)}
variable {E : LocalLiftingRing.Cf l} {q n : ℕ} (Y' : TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J') (sphericalHeckeMultiset m S))
  {Q : FramedDeformation.TaylorWilesPrimes q} {Iw : Set (Pl L)}
section lev
variable (hG : IsHyperspecialOutsideLevel l J S) (hG' : IsHyperspecialOutsideLevel l J' S) (hJJ : ∀ w, J w ≤ J' w) (hwS : ∀ i, Y'.w i ∉ S)
  (hY : TwOf Y' Q Iw)

theorem levelDataEnlarge_lev_le : (levelDataEnlarge Y' hG hG' hJJ hwS hY).lev (IwahoriPowerSubgroupPi Y'.w m (l ^ n)) ≤ Y'.D.lev (IwahoriPowerSubgroupPi Y'.w m (l ^ n)) :=
  inf_le_inf_right _ (parahoricLevel_mono hJJ)

theorem conj_mem (hn : ∀ w, ∀ g ∈ J' w, ∀ k ∈ J w, g * k * g⁻¹ ∈ J w) :
    ∀ g ∈ Y'.D.lev (IwahoriPowerSubgroupPi Y'.w m (l ^ n)), ∀ k ∈ (levelDataEnlarge Y' hG hG' hJJ hwS hY).lev (IwahoriPowerSubgroupPi Y'.w m (l ^ n)),
      g * k * g⁻¹ ∈ (levelDataEnlarge Y' hG hG' hJJ hwS hY).lev (IwahoriPowerSubgroupPi Y'.w m (l ^ n)) := by
  intro g hg k hk
  obtain ⟨hg1, hg2⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨hk1, hk2⟩ := Subgroup.mem_inf.1 hk
  refine Subgroup.mem_inf.2 ⟨LocalComponentCommutation.mem_prod.2 fun u => ?_, ?_⟩
  · have a := LocalComponentCommutation.mem_prod.1 hg1 u
    have b := LocalComponentCommutation.mem_prod.1 hk1 u
    by_cases hu : u ∈ UnitaryTraceFormula.ovP L l
    · rw [if_pos hu]; exact Subgroup.mem_top _
    · rw [if_neg hu] at a b ⊢
      rw [map_mul, map_mul, map_inv]
      exact hn u _ a _ b
  · rw [Subgroup.mem_comap] at hg2 hk2 ⊢
    show Y'.D.p (g * k * g⁻¹) ∈ _
    rw [map_mul, map_mul, map_inv]
    exact mul_mem (mul_mem hg2 hk2) (inv_mem hg2)

include hG hG' in
theorem relIdx_loc (u : Pl L) : (J u).relIndex (J' u) ≠ 0 := by
  haveI : CompactSpace (J' u) := isCompact_iff_compactSpace.1 (IsCompact.of_isClosed_subset SymplecticTransfer.integralGLSubgroup_compact
    (Subgroup.isClosed_of_isOpen _ (hG'.lev.1 u).1) (hG'.lev.1 u).2)
  haveI := Subgroup.quotient_finite_of_isOpen ((J u).subgroupOf (J' u))
    ((hG.lev.1 u).1.preimage continuous_subtype_val)
  exact Subgroup.finiteIndex_iff.1 (Subgroup.finiteIndex_of_finite_quotient)

theorem relIdx (hl : ∀ w ∈ UnitaryTraceFormula.ovP L l, J w = J' w) :
    ((levelDataEnlarge Y' hG hG' hJJ hwS hY).lev (IwahoriPowerSubgroupPi Y'.w m (l ^ n))).relIndex (Y'.D.lev (IwahoriPowerSubgroupPi Y'.w m (l ^ n))) ≠ 0 := by
  set Kb := Y'.D.lev (IwahoriPowerSubgroupPi Y'.w m (l ^ n))
  set F := {u | J u ≠ J' u}
  have hF : F.Finite := (hG.lev.2.union hG'.lev.2).subset fun u hu => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hu (h.1.trans h.2.symm)
  have := hF.to_subtype
  have hsub : (⨅ u : F, (J u.1).comap (localComponentGL u.1)) ⊓ Kb ≤ (levelDataEnlarge Y' hG hG' hJJ hwS hY).lev (IwahoriPowerSubgroupPi Y'.w m (l ^ n)) := by
    intro x hx
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hx
    obtain ⟨h2a, h2b⟩ := Subgroup.mem_inf.1 h2
    refine Subgroup.mem_inf.2 ⟨LocalComponentCommutation.mem_prod.2 fun u => ?_, h2b⟩
    have := LocalComponentCommutation.mem_prod.1 h2a u
    by_cases hu : u ∈ UnitaryTraceFormula.ovP L l
    · rw [if_pos hu]; exact Subgroup.mem_top _
    · rw [if_neg hu] at this ⊢
      by_cases huF : u ∈ F
      · exact Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 h1 ⟨u, huF⟩)
      · have e : J u = J' u := not_not.1 huF
        rw [e]; exact this
  intro h0
  have h1 := Subgroup.relIndex_eq_zero_of_le_left hsub h0
  refine Subgroup.relIndex_inf_ne_zero (Subgroup.relIndex_iInf_ne_zero fun u => ?_)
    (by rw [Subgroup.relIndex_self]; exact one_ne_zero) h1
  rw [Subgroup.relIndex_comap]
  have huF : J u.1 ≠ J' u.1 := u.2
  have hul : u.1 ∉ UnitaryTraceFormula.ovP L l := fun h => huF (hl _ h)
  have hle : Kb.map (localComponentGL u.1) ≤ J' u.1 := by
    rintro _ ⟨x, hx, rfl⟩
    have := LocalComponentCommutation.mem_prod.1 (Subgroup.mem_inf.1 hx).1 u.1
    rwa [if_neg hul] at this
  exact fun h => relIdx_loc hG hG' u.1 (Subgroup.relIndex_eq_zero_of_le_right hle h)
end lev

end NormFunctor.KillingDescentRelIndex
end
end
section

open scoped Classical NumberField
open CharactersWithLocalConditions NumberField
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL IsLev)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.SphericalCommutation
open NormFunctor.ParahoricLevelChange NormFunctor.SmallLevelSystem

variable {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] {J J' : LvJ L m} {S : Finset (Pl L)}

theorem exists_eq_locGL_of_mem_sphX {w : Pl L} {k : ℕ} {y : GLa L m} (hy : y ∈ sphX m w k) : ∃ c, y = localToAdelicGL w c := by
  unfold sphX at hy
  split_ifs at hy with h
  · obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hy
    exact ⟨_, rfl⟩
  · simp at hy

variable {E : LocalLiftingRing.Cf l} {q n : ℕ} (Y' : TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J') (sphericalHeckeMultiset m S))
  {Q : FramedDeformation.TaylorWilesPrimes q} {Iw : Set (Pl L)}
section lev
variable (hG : IsHyperspecialOutsideLevel l J S) (hG' : IsHyperspecialOutsideLevel l J' S) (hJJ : ∀ w, J w ≤ J' w) (hwS : ∀ i, Y'.w i ∉ S)
  (hY : TwOf Y' Q Iw)

theorem commutator_opS_mem_level_ideal (X : Multiset (GLa L m)) (hX : ∀ y ∈ X, ∃ g, y = Y'.D.j g)
    (ho : opS (LocalLiftingRing.OE E) X ∈ (Level.triv (LocalLiftingRing.OE E) ((levelDataEnlarge Y' hG hG' hJJ hwS hY).lev (IwahoriPowerSubgroupPi Y'.w m (l ^ n)))).hecke) :
    ∀ κ ∈ Y'.D.lev (IwahoriPowerSubgroupPi Y'.w m (l ^ n)), opS (LocalLiftingRing.OE E) X * MonoidAlgebra.single κ 1 -
      MonoidAlgebra.single κ 1 * opS (LocalLiftingRing.OE E) X ∈
        (Level.triv (LocalLiftingRing.OE E) ((levelDataEnlarge Y' hG hG' hJJ hwS hY).lev (IwahoriPowerSubgroupPi Y'.w m (l ^ n)))).ideal := by
  intro κ hκ
  have hκ2 : Y'.D.p κ ∈ IwahoriPowerSubgroupPi Y'.w m (l ^ n) := Subgroup.mem_comap.1 (Subgroup.mem_inf.1 hκ).2
  set k₁ := Y'.D.j (Y'.D.p κ)
  have e : κ = (κ * k₁⁻¹) * k₁ := by group
  have hp : Y'.D.p (κ * k₁⁻¹) = 1 := by rw [map_mul, map_inv, Y'.D.pj, mul_inv_cancel]
  rw [e]
  refine CohomologyIsoCommuting.comm_single _ ho ?_ (CohomologyIsoCommuting.opS_commute_single _ _ fun y hy => ?_)
  · refine Subgroup.mem_inf.2 ⟨j_maximalCompact_mem_parahoricLevel Y' hG hG' hwS hY _ (DiamondCommutation₃.mem_maximalCompactAtQ_of_mem_iwahoriPowerSubgroupPi hκ2), Subgroup.mem_comap.2 ?_⟩
    show Y'.D.p (Y'.D.j _) ∈ _
    rw [Y'.D.pj]; exact hκ2
  · obtain ⟨g, rfl⟩ := hX y hy
    exact (Y'.D.cm _ g hp).symm

theorem commutator_spherical_mem_level_ideal (x : Y'.I)
    (ho : opS (LocalLiftingRing.OE E) (sphericalHeckeMultiset m S (Y'.inj x)) ∈
      (Level.triv (LocalLiftingRing.OE E) ((levelDataEnlarge Y' hG hG' hJJ hwS hY).lev (IwahoriPowerSubgroupPi Y'.w m (l ^ n)))).hecke) :
    ∀ κ ∈ Y'.D.lev (IwahoriPowerSubgroupPi Y'.w m (l ^ n)), opS (LocalLiftingRing.OE E) (sphericalHeckeMultiset m S (Y'.inj x)) * MonoidAlgebra.single κ 1 -
      MonoidAlgebra.single κ 1 * opS (LocalLiftingRing.OE E) (sphericalHeckeMultiset m S (Y'.inj x)) ∈
        (Level.triv (LocalLiftingRing.OE E) ((levelDataEnlarge Y' hG hG' hJJ hwS hY).lev (IwahoriPowerSubgroupPi Y'.w m (l ^ n)))).ideal := by
  intro κ hκ
  have hκ1 := (Subgroup.mem_inf.1 hκ).1
  set w := (Y'.inj x).1.1 with hwdef
  have hwx : w ∉ S := (Y'.inj x).1.2
  have hwl : w ∉ UnitaryTraceFormula.ovP L l := fun h => hwx (hG.ell _ h)
  have hne : ∀ i, Y'.w i ≠ w := fun i => (hI_of Y' hY x i).symm
  set k₁ := localToAdelicGL w (localComponentGL w κ)
  have e : κ = (κ * k₁⁻¹) * k₁ := by group
  rw [e]
  refine CohomologyIsoCommuting.comm_single _ ho ?_ (CohomologyIsoCommuting.opS_commute_single _ _ fun y hy => ?_)
  · refine Subgroup.mem_inf.2 ⟨LocalComponentCommutation.mem_prod.2 fun u => ?_, Subgroup.mem_comap.2 ?_⟩
    · by_cases hu : u = w
      · rw [hu, if_neg hwl, LocalComponentCommutation.cmp_loc, hG.off w hwx]
        have := LocalComponentCommutation.mem_prod.1 hκ1 w
        rwa [if_neg hwl, hG'.off w hwx] at this
      · rw [LocalComponentCommutation.cmp_loc_ne hu]; exact one_mem _
    · have h1 : (levelDataEnlarge Y' hG hG' hJJ hwS hY).p k₁ = 1 := funext fun i => by
        show Y'.D.p k₁ i = 1
        rw [hY.proj]; exact LocalComponentCommutation.cmp_loc_ne (hne i) _
      rw [h1]; exact one_mem _
  · obtain ⟨c, rfl⟩ := exists_eq_locGL_of_mem_sphX hy
    exact (LocalComponentCommutation.comm_of (by rw [map_mul, map_inv, LocalComponentCommutation.cmp_loc, mul_inv_cancel]) c).symm

variable (hw : Function.Injective Y'.w) (hm : 0 < m)

include hw hm in
theorem generators_commute_modulo_level (i : Y'.I ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m)) : opS (LocalLiftingRing.OE E) (opsOne Y' i) ∈
    CohomologyIsoCommuting.commutingOperatorAlgebra ((levelDataEnlarge Y' hG hG' hJJ hwS hY).lev (IwahoriPowerSubgroupPi Y'.w m (l ^ n))) (Y'.D.lev (IwahoriPowerSubgroupPi Y'.w m (l ^ n))) := by
  obtain ⟨a, ha⟩ := oneSmall Y' hG hG' hJJ hwS hY hw hm
  refine ⟨CohomologyIsoCommuting.hecke_sys ha i, ?_⟩
  rcases i with x | z | z
  · exact commutator_spherical_mem_level_ideal Y' hG hG' hJJ hwS hY x (CohomologyIsoCommuting.hecke_sys ha (Sum.inl x))
  · exact commutator_opS_mem_level_ideal Y' hG hG' hJJ hwS hY _ (fun y hy => ⟨_, Multiset.mem_singleton.1 hy⟩)
      (CohomologyIsoCommuting.hecke_sys ha (Sum.inr (Sum.inl z)))
  · obtain ⟨Z, hZ, -⟩ := Y'.hU z
    refine commutator_opS_mem_level_ideal Y' hG hG' hJJ hwS hY _ (fun y hy => ?_) (CohomologyIsoCommuting.hecke_sys ha (Sum.inr (Sum.inr z)))
    change y ∈ Y'.XU z at hy
    rw [hZ] at hy
    obtain ⟨g, -, rfl⟩ := Multiset.mem_map.1 hy
    exact ⟨g, rfl⟩
end lev

end NormFunctor.SphericalCommutation
end
end
section

open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL prodGL IsLev IsTorsionFreeLevel Level)
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open scoped Classical
open LocalLiftingRing (OE)
open NumberField
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.KoneLevelVanishing
open IntegralDuality

theorem twistedCohomology_subsingleton_of_lt {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] (hm : 0 < m) {J : NormFunctor.LvJ L m}
    {S : Finset (Pl L)} (hJ : NormFunctor.IsHyperspecialOutsideLevel l J S) {E : LocalLiftingRing.Cf l} {T : Type} [CommRing T] [Algebra (OE E) T]
    (K' : Subgroup (GLa L m)) (a : (Level.triv (OE E) K').Act T) {N : Type} [AddCommGroup N] [Module (OE E) N]
    (ρ : Representation (OE E) (NormFunctor.levelArithmeticSubgroup l J) N) (hK' : K' ≤ NormFunctor.levelAwayFromPrime l J) (hJ' : ∃ J', IsLev J' ∧ NormFunctor.levelAwayFromPrime l J' ≤ K')
    (j : ℕ) (hj : Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1 < j) : Subsingleton (AutomorphicCohomology.coefficientCohomology a ρ (NormFunctor.arithmeticSubgroupEmbedding l J) j) := by
  obtain ⟨J', hJ'l, hJ'⟩ := hJ'
  obtain ⟨e, hc0, hi, hcm, -⟩ := partGL L m (S.filter (· ∈ UnitaryTraceFormula.ovP L l))
  have hc : ∀ g w, localComponentGL w (e g) = if w ∈ UnitaryTraceFormula.ovP L l then localComponentGL w g else 1 := by
    intro g w
    rw [hc0]
    by_cases hw : w ∈ UnitaryTraceFormula.ovP L l
    · rw [if_pos (Finset.mem_filter.2 ⟨hJ.ell w hw, hw⟩), if_pos hw]
    · rw [if_neg (fun h => hw (Finset.mem_filter.1 h).2), if_neg hw]
  have hgeo := generalLinear_geometricData L m (NeatLevelFiniteCohomology.projectionSplitLevel e hi hcm J K') hm (NeatLevelFiniteCohomology.levGL_projectionSplitLevel e hc hJ.lev hK' J' hJ'l hJ')
    (NeatLevelFiniteCohomology.neat_kernelLevel e hc hK' hJ.neat)
  have hgeo' := pullS (GLq L m) (GLa L m) (RepresentationLines (stdRep L (Fin m))) (RepresentationLines (stdRep L (Fin m))) (rationalToAdelicGL₅ L m) _ K'
    (NormFunctor.levelArithmeticSubgroup l J) e _ (((InvariantSubspaceFamily.prop (stdRep L (Fin m))).spanDownwardFamily).comap (NormFunctor.levelArithmeticSubgroup l J).subtype id fun _ _ => rfl) _ id
    (NeatLevelFiniteCohomology.spart e hc J' hJ') Function.bijective_id (fun _ _ => rfl) (fun _ => Iff.rfl) hgeo
  have hk : (Level.triv (OE E) K').χ = 1 := rfl
  exact ((finTop_holds (OE E) T (NormFunctor.levelArithmeticSubgroup l J) (GLa L m) N _ (Level.triv (OE E) K') a ρ (NormFunctor.arithmeticSubgroupEmbedding l J) _ _
    hgeo' hk j).1 hj).1

variable {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] {J' : LvJ L m} {S : Finset (Pl L)}
variable {E : LocalLiftingRing.Cf l} {q n : ℕ} (Y' : TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J') (sphericalHeckeMultiset m S))
  {Q : FramedDeformation.TaylorWilesPrimes q} {Iw : Set (Pl L)}

def levelWithKone (J' : LvJ L m) (w : Fin q → Pl L) (M : ℕ) : LvJ L m :=
  fun u => if u ∈ Set.range w then NormFunctor.IwahoriPowerSubgroup (v := u) m M else J' u

theorem exists_level_le_lev_kone (hG' : IsHyperspecialOutsideLevel l J' S) (hwS : ∀ i, Y'.w i ∉ S) (hY : TwOf Y' Q Iw) :
    ∃ J'', IsLev J'' ∧ levelAwayFromPrime l J'' ≤ Y'.D.lev (IwahoriPowerSubgroupPi Y'.w m (l ^ n)) := by
  refine ⟨levelWithKone J' Y'.w (l ^ n), ⟨fun u => ?_, ?_⟩, fun g hg => ?_⟩
  · by_cases h : u ∈ Set.range Y'.w
    · simp only [levelWithKone, if_pos h]
      exact ⟨WeightedShifting.IwahoriPowerSubgroupOpenCompact.isOpen_kone _, fun x hx => by rw [LocalComponentCommutation.integralGL_eq_Kx]; exact HeckeFixedSubmoduleBasics.iwahori_le_maximalCompact₃ (HeckeFixedSubmoduleBasics.iwahoriPowerSubgroup_le_iwahori₂ hx)⟩
    · simp only [levelWithKone, if_neg h]
      exact hG'.lev.1 u
  · refine (hG'.lev.2.union (Set.finite_range Y'.w)).subset fun u hu => ?_
    by_cases h : u ∈ Set.range Y'.w
    · exact Or.inr h
    · left; intro e; apply hu; simp only [levelWithKone]; rw [if_neg h]; exact e
  · have hg' := LocalComponentCommutation.mem_prod.1 hg
    refine Subgroup.mem_inf.2 ⟨LocalComponentCommutation.mem_prod.2 fun u => ?_, Subgroup.mem_comap.2 (NormFunctor.AntitoneHeckeRelation.pi_mem.2 fun i => ?_)⟩
    · have := hg' u
      by_cases hl : u ∈ UnitaryTraceFormula.ovP L l
      · rw [if_pos hl]; exact Subgroup.mem_top _
      · rw [if_neg hl]
        rw [if_neg hl] at this
        by_cases hr : u ∈ Set.range Y'.w
        · obtain ⟨i, rfl⟩ := hr
          simp only [levelWithKone] at this; rw [if_pos ⟨i, rfl⟩] at this
          rw [hG'.off _ (hwS i), LocalComponentCommutation.integralGL_eq_Kx]; exact HeckeFixedSubmoduleBasics.iwahori_le_maximalCompact₃ (HeckeFixedSubmoduleBasics.iwahoriPowerSubgroup_le_iwahori₂ this)
        · simp only [levelWithKone] at this; rwa [if_neg hr] at this
    · have := hg' (Y'.w i)
      rw [if_neg (fun h => hwS i (hG'.ell _ h))] at this
      simp only [levelWithKone] at this; rw [if_pos ⟨i, rfl⟩] at this
      rw [hY.proj]; exact this

end NormFunctor.KoneLevelVanishing
end
end
section

open scoped Classical NumberField Matrix
open CharactersWithLocalConditions NumberField
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa GLq localToAdelicGL localComponentGL prodGL IsLev)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.KillingTransferStep

theorem gam_eq {L : Fld} [NumberField L] {m l : ℕ} {J J' : LvJ L m} (hl : ∀ w ∈ UnitaryTraceFormula.ovP L l, J w = J' w) :
    levelArithmeticSubgroup l J = levelArithmeticSubgroup l J' := by
  ext x
  simp only [levelArithmeticSubgroup, Subgroup.mem_iInf, Subgroup.mem_comap]
  exact forall_congr' fun w => forall_congr' fun hw => by rw [hl w hw]

theorem kill_tr {L : Fld} [NumberField L] {m : ℕ} {S T A : Type} [CommRing S] [CommRing T] [Algebra S T] [CommRing A]
    [Algebra S A] {G₁ G₂ : Subgroup (GLq L m)} (h : G₁ = G₂) {K : Subgroup (GLa L m)} (a : (Level.triv S K).Act T)
    {d : ℕ} (W' : G₂ →* Matrix (Fin d) (Fin d) S) (j : ℕ) (f : T)
    (hk : ∀ x : AutomorphicCohomology.coefficientCohomology a (latticeRepBaseChange (W'.comp (MulEquiv.subgroupCongr h).toMonoidHom) A) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ L m).comp G₁.subtype) j,
      f • x = 0) : ∀ x : AutomorphicCohomology.coefficientCohomology a (latticeRepBaseChange W' A) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ L m).comp G₂.subtype) j, f • x = 0 := by
  subst h
  exact hk

theorem lat_tr {L : Fld} [NumberField L] {m l : ℕ} [Fact l.Prime] {E : LocalLiftingRing.Cf l} (ι : AutomorphyLiftingStatement.Ql l ≃+* ℂ) {V : Type}
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GLq L m) V) {G₁ G₂ : Subgroup (GLq L m)} (h : G₁ = G₂) {d : ℕ}
    (W' : G₂ →* Matrix (Fin d) (Fin d) (LocalLiftingRing.OE E))
    (hl : ∃ e : V ≃ₗ[ℂ] (Fin d → ℂ), ∀ (γ : G₂) v, e (ρ γ v) = (W' γ).map (fun o => ι (o : AutomorphyLiftingStatement.Ql l)) *ᵥ e v) :
    ∃ e : V ≃ₗ[ℂ] (Fin d → ℂ), ∀ (γ : G₁) v,
      e (ρ γ v) = ((W'.comp (MulEquiv.subgroupCongr h).toMonoidHom) γ).map (fun o => ι (o : AutomorphyLiftingStatement.Ql l)) *ᵥ e v := by
  subst h
  exact hl

section step
open LocalLiftingRing PolarisedDeformation MvPolynomial
open FramedDeformation (TaylorWilesPrimes)

theorem stepY {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] (hm : 0 < m) {J J' : LvJ L m}
    {S : Finset (Pl L)} (hG : IsHyperspecialOutsideLevel l J S) (hG' : IsHyperspecialOutsideLevel l J' S)
    (hJJn : ∀ w, J w ≤ J' w ∧ ∀ g ∈ J' w, ∀ k ∈ J w, g * k * g⁻¹ ∈ J w) (hl : ∀ w ∈ UnitaryTraceFormula.ovP L l, J w = J' w)
    {E : Cf l} {d : ℕ} (W' : levelArithmeticSubgroup l J' →* Matrix (Fin d) (Fin d) (OE E)) (θ' : IxS m S → OE E)
    (T : Finset (Ideal Zb)) (𝒯 : TorsionLocalCondition l (Fin m)) (R' : Rep m (Ol l)) (N₁ cg : ℕ) (ε' : ℝ → ℝ) (Kf : ℝ → ℕ → ℕ)
    (Cw : Set (Pl L)) (b : ℕ) {q n : ℕ} (Q : TaylorWilesPrimes q) {Iw : Set (Pl L)}
    (Y' : TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J') (sphericalHeckeMultiset m S)) (hTw : TwOf Y' Q Iw) (hwS : ∀ i, Y'.w i ∉ S)
    (hw : Function.Injective Y'.w) {s : ℕ}
    (hmain : ∀ Y : TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J) (sphericalHeckeMultiset m S), TwOf Y Q Iw →
      ∃ (g : MvPolynomial Y.I (OE E)) (𝔍 : Fin (s + 1) → Ideal Y.T₁),
        DegreeShiftingLevel (W'.comp (MulEquiv.subgroupCongr (gam_eq hl)).toMonoidHom) θ' T 𝒯 R' N₁ cg ε' Kf Cw b Q Y g 𝔍) :
    ∃ (g : MvPolynomial Y'.I (OE E)) (𝔍 : Fin (s + 1) → Ideal Y'.T₁),
      DegreeShiftingLevel W' θ' T 𝒯 R' (N₁ * (Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1 + 1)) cg ε' Kf Cw b Q Y' g 𝔍 := by
  have hJJ : ∀ w, J w ≤ J' w := fun w => (hJJn w).1
  obtain ⟨c₁, hc₁, hs₁⟩ := SmallLevelSystem.canonSmall Y' hG hG' hJJ hwS hTw hw hm
  let Y : TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J) (sphericalHeckeMultiset m S) :=
    { w := Y'.w, ϖ := Y'.ϖ, u := Y'.u, tw := Y'.tw, D := ParahoricLevelChange.levelDataEnlarge Y' hG hG' hJJ hwS hTw, I := Y'.I, inj := Y'.inj,
      sph := Y'.sph, away := Y'.away, hsph := Y'.hsph, sys := SmallLevelSystem.sysSmall Y' hG hG' hJJ hwS hTw hw, XU := Y'.XU,
      hU := Y'.hU, a₁ := c₁, sys₁ := hs₁ }
  have hTwY : TwOf Y Q Iw := ⟨hTw.ov, hTw.uni, hTw.dia, hTw.proj, hTw.emb, hTw.inj, hTw.rng, hTw.sph⟩
  obtain ⟨g, 𝔍, k1, k2, k3⟩ := hmain Y hTwY
  refine ⟨g, 𝔍, k1, ?_, k3⟩
  have hk : ∀ f ∈ (Ideal.span {MvPolynomial.rename Sum.inl g} * ∏ i, 𝔍 i) ^ N₁, ∀ j,
      ∀ x : AutomorphicCohomology.coefficientCohomology c₁ (latticeRepBaseChange W' (IntegersModPrimePow E b)) (arithmeticSubgroupEmbedding l J') j, f • x = 0 :=
    fun f hf j => kill_tr (gam_eq hl) c₁ W' j f (k2 f hf j)
  have hn : ∀ w, ∀ g ∈ J' w, ∀ k ∈ J w, g * k * g⁻¹ ∈ J w := fun w => (hJJn w).2
  have : ((Level.triv (OE E) ((ParahoricLevelChange.levelDataEnlarge Y' hG hG' hJJ hwS hTw).lev (IwahoriPowerSubgroupPi Y'.w m (l ^ n)))).K.subgroupOf
      (Level.triv (OE E) (Y'.D.lev (IwahoriPowerSubgroupPi Y'.w m (l ^ n)))).K).Normal :=
    ⟨fun x hx y => Subgroup.mem_subgroupOf.2
      (KillingDescentRelIndex.conj_mem Y' hG hG' hJJ hwS hTw hn _ y.2 _ (Subgroup.mem_subgroupOf.1 hx))⟩
  have : ((Level.triv (OE E) ((ParahoricLevelChange.levelDataEnlarge Y' hG hG' hJJ hwS hTw).lev (IwahoriPowerSubgroupPi Y'.w m (l ^ n)))).K.subgroupOf
      (Level.triv (OE E) (Y'.D.lev (IwahoriPowerSubgroupPi Y'.w m (l ^ n)))).K).FiniteIndex :=
    Subgroup.finiteIndex_iff.2 (KillingDescentRelIndex.relIdx Y' hG hG' hJJ hwS hTw hl)
  obtain ⟨cb, hcb, hcbs⟩ := CohomologyIsoCommuting.canon Y'.sys₁
  have key := KillingDescentRelIndex.kill_desc (KillingDescentRelIndex.levelDataEnlarge_lev_le Y' hG hG' hJJ hwS hTw) (fun i => opS (OE E) (SmallLevelSystem.opsOne Y' i))
    (SphericalCommutation.generators_commute_modulo_level Y' hG hG' hJJ hwS hTw hw hm) c₁ hc₁ cb hcb Y'.a₁ (CohomologyIsoCommuting.sys_congr hcbs Y'.sys₁)
    (latticeRepBaseChange W' (IntegersModPrimePow E b)) (arithmeticSubgroupEmbedding l J') (Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1)
    (fun j hj => KoneLevelVanishing.twistedCohomology_subsingleton_of_lt hm hG' _ Y'.a₁ (latticeRepBaseChange W' (IntegersModPrimePow E b)) inf_le_left (KoneLevelVanishing.exists_level_le_lev_kone Y' hG' hwS hTw) j hj) _ hk
  rw [pow_mul]
  exact key
end step

end NormFunctor.KillingTransferStep
end
end
