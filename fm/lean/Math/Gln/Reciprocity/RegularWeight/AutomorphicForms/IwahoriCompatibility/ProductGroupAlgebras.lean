import Gln.Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.DoubleCosetFunctions
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.DoubleCosetComposition
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FixedVectors
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
import Gln.Reciprocity.RegularWeight.Families.MonomialModules.NakayamaAtPrime
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Refinements.SatakeParametersFromU
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.DoubleCosets.PatchingHypotheses
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.GaloisPointData
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.LocalBase
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AutomorphicDatumExistence
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Gln.Reciprocity.RegularWeight.Statements.ChangeOfWeight.PatchedFunctorExistence
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.KernelMapStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.CMFieldStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.RegularAlgebraicForms
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.LevelsAndLattices
import Gln.Reciprocity.RegularWeight.Families.LimitPoints.LocalIwahoriData
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.Decomposition
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.StandardParabolics
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.SphericalVectors
section

open MonoidAlgebra
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace NonPolarizableAndCovers.X
namespace ProductGroupAlgebraOperators

theorem sum_sub_mem {R G : Type} [CommRing R] [Group G] {K : Subgroup G} (X Y : Finset G)
    (hX : Set.InjOn (QuotientGroup.mk : G → G ⧸ K) X) (hY : Set.InjOn (QuotientGroup.mk : G → G ⧸ K) Y)
    (he : X.image (QuotientGroup.mk : G → G ⧸ K) = Y.image QuotientGroup.mk) :
    (∑ x ∈ X, single x (1 : R)) - ∑ y ∈ Y, single y (1 : R) ∈ (ArithmeticGroupCohomology.Level.triv R K).ideal := by
  refine MiddleDegreeVanishing.QuotientMapOrbitPush.mem_of_quotMap ?_
  rw [map_sub, map_sum, map_sum]
  simp only [MiddleDegreeVanishing.QuotientMapOrbitPush.quotMap_single]
  rw [← Finset.sum_image (f := fun q : G ⧸ K => Finsupp.single q (1 : R)) hX,
    ← Finset.sum_image (f := fun q : G ⧸ K => Finsupp.single q (1 : R)) hY, he, sub_self]

section pi
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : ι → Type} [∀ i, Group (H i)] {R : Type} [CommRing R]
def dl (C : ∀ i, Finset (H i)) (i : ι) : MonoidAlgebra R (∀ i, H i) := ∑ c ∈ C i, single (Pi.mulSingle i c) 1

theorem commute_dl (C : ∀ i, Finset (H i)) (i j : ι) : Commute (dl (R := R) C i) (dl C j) := by
  by_cases e : i = j
  · subst e; exact Commute.refl _
  · unfold dl Commute SemiconjBy
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
    rw [single_mul_single, single_mul_single, (Pi.mulSingle_commute e c' c).symm.eq]

theorem dl_pairwise_commute (C : ∀ i, Finset (H i)) (s : Finset ι) : (s : Set ι).Pairwise (Function.onFun Commute (dl (R := R) C)) :=
  fun i _ j _ _ => commute_dl C i j

def pf (C : ∀ i, Finset (H i)) (s : Finset ι) : Finset (∀ i, H i) :=
  Fintype.piFinset fun i => if i ∈ s then C i else {1}

theorem noncommProd_dl (C : ∀ i, Finset (H i)) (s : Finset ι) :
    s.noncommProd (dl (R := R) C) (dl_pairwise_commute C s) = ∑ x ∈ pf C s, single x 1 := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty]
    have : pf C ∅ = {1} := by
      ext x; simp only [pf, Fintype.mem_piFinset, Finset.notMem_empty, if_false, Finset.mem_singleton]
      exact ⟨fun h => funext h, fun h i => by rw [h]; rfl⟩
    rw [this, Finset.sum_singleton]; rfl
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, ih, dl, Finset.sum_mul_sum, ← Finset.sum_product']
    simp only [single_mul_single, mul_one]
    refine Finset.sum_nbij' (fun p => Pi.mulSingle a p.1 * p.2) (fun y => (y a, Function.update y a 1)) ?_ ?_ ?_ ?_
      (fun _ _ => rfl)
    · rintro ⟨c, x⟩ h
      simp only [Finset.mem_product, pf, Fintype.mem_piFinset] at h ⊢
      intro i
      by_cases e : i = a
      · subst e
        have hx := h.2 i; rw [if_neg ha, Finset.mem_singleton] at hx
        simp [hx, h.1]
      · have hx := h.2 i
        simp only [Pi.mul_apply, Pi.mulSingle_eq_of_ne e, one_mul, Finset.mem_insert, e, false_or]
        exact hx
    · intro y h
      simp only [Finset.mem_product, pf, Fintype.mem_piFinset] at h ⊢
      refine ⟨by simpa using h a, fun i => ?_⟩
      by_cases e : i = a
      · subst e; simp [ha]
      · rw [Function.update_of_ne e]; have := h i; simpa [e] using this
    · rintro ⟨c, x⟩ h
      simp only [Finset.mem_product, pf, Fintype.mem_piFinset] at h
      have hx := h.2 a; rw [if_neg ha, Finset.mem_singleton] at hx
      refine Prod.ext (by simp [hx]) (funext fun i => ?_)
      by_cases e : i = a
      · subst e; simp [hx]
      · simp [Function.update_of_ne e, Pi.mulSingle_eq_of_ne e]
    · intro y h
      funext i
      by_cases e : i = a
      · subst e; simp
      · simp [Function.update_of_ne e, Pi.mulSingle_eq_of_ne e]
end pi

end ProductGroupAlgebraOperators
end NonPolarizableAndCovers.X
end
end
section

open MonoidAlgebra
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL dbl)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace NonPolarizableAndCovers.X
namespace DoubleCosetCommutingAction
variable {L : CharactersWithLocalConditions.Fld} [NumberField L]

section loc
variable (w : Pl L) (n : ℕ)
def IwahoriDoubleCoset (a : Fin n → ℤ) : MonoidAlgebra ℂ (GL (Fin n) (Fv L w)) :=
  dbl ℂ (MonoidHom.id _) (AutomorphicRepresentationsGL.Iw w n) (SymplecticTransfer.tμ n w a)

theorem finite_iwahori_doubleCoset (g : GL (Fin n) (Fv L w)) : (UnitaryTraceComparison.dc (AutomorphicRepresentationsGL.Iw w n) g).Finite := (NonPolarizableAndCovers.iwahoriOperatorsMultiply_holds L w n).1 g

theorem orb_fin (g : GL (Fin n) (Fv L w)) : (MulAction.orbit (AutomorphicRepresentationsGL.Iw w n) (g : _ ⧸ AutomorphicRepresentationsGL.Iw w n)).Finite := by
  rw [AutomorphicCohomology.DoubleCosetOrbitIsotypic.orbit_quotient_eq_doubleCoset]; exact finite_iwahori_doubleCoset w n g

theorem dw_mem_hecke (a : Fin n → ℤ) : IwahoriDoubleCoset w n a ∈ (Level.triv ℂ (AutomorphicRepresentationsGL.Iw w n)).hecke := by
  rw [IwahoriDoubleCoset, MiddleDegreeVanishing.QuotientMapOrbitPush.dbl_eq _ (orb_fin w n _), MonoidAlgebra.mapDomainAlgHom_id]
  exact MiddleDegreeVanishing.QuotientMapOrbitPush.cosetRepresentativeSum_mem_hecke (MiddleDegreeVanishing.QuotientMapOrbitPush.orbit_stable _)

def iwahoriQuotientLeftMul : GL (Fin n) (Fv L w) →* AddMonoid.End (NormFunctor.LevelIdealCriterion.LevelIdealQuotient₂ ℂ (AutomorphicRepresentationsGL.Iw w n)) :=
  (DistribMulAction.toAddMonoidEnd (MonoidAlgebra ℂ (GL (Fin n) (Fv L w))) (NormFunctor.LevelIdealCriterion.LevelIdealQuotient₂ ℂ (AutomorphicRepresentationsGL.Iw w n))).comp
    (MonoidAlgebra.of ℂ _)

theorem iwahoriQuotientLeftMul_mk (g : GL (Fin n) (Fv L w)) (x : MonoidAlgebra ℂ (GL (Fin n) (Fv L w))) :
    iwahoriQuotientLeftMul w n g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (single g 1 * x) := rfl

theorem mk_dw_mul_eq_finsum (a : Fin n → ℤ) (x : MonoidAlgebra ℂ (GL (Fin n) (Fv L w))) :
    (Submodule.Quotient.mk (IwahoriDoubleCoset w n a * x) : NormFunctor.LevelIdealCriterion.LevelIdealQuotient₂ ℂ (AutomorphicRepresentationsGL.Iw w n)) =
      ∑ᶠ c ∈ UnitaryTraceComparison.dc (AutomorphicRepresentationsGL.Iw w n) (SymplecticTransfer.tμ n w a), iwahoriQuotientLeftMul w n c.out (Submodule.Quotient.mk x) := by
  rw [IwahoriDoubleCoset, dbl, AutomorphicCohomology.DoubleCosetOrbitIsotypic.orbit_quotient_eq_doubleCoset, finsum_mem_eq_finite_toFinset_sum _ (finite_iwahori_doubleCoset w n _),
    finsum_mem_eq_finite_toFinset_sum _ (finite_iwahori_doubleCoset w n _), Finset.sum_mul]
  exact map_sum (Submodule.mkQ _) _ _

theorem dw_mul_sub_mem_ideal (a b : Fin n → ℤ) (ha : Antitone a) (hb : Antitone b) :
    IwahoriDoubleCoset w n a * IwahoriDoubleCoset w n b - IwahoriDoubleCoset w n (a + b) ∈ (Level.triv ℂ (AutomorphicRepresentationsGL.Iw w n)).ideal := by
  have hy : ∀ k ∈ AutomorphicRepresentationsGL.Iw w n, iwahoriQuotientLeftMul w n k (Submodule.Quotient.mk 1) = Submodule.Quotient.mk 1 := fun k hk => by
    rw [iwahoriQuotientLeftMul_mk, mul_one, Submodule.Quotient.eq]
    exact NormFunctor.LevelIdealCriterion.gen_mem hk
  have e := (NonPolarizableAndCovers.iwahoriOperatorsMultiply_holds L w n).2 _ (iwahoriQuotientLeftMul w n) _ hy a b ha hb
  rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
  have e1 := mk_dw_mul_eq_finsum w n b 1
  have e2 := mk_dw_mul_eq_finsum w n (a + b) 1
  rw [mul_one] at e1 e2
  rw [mk_dw_mul_eq_finsum, e1, e, ← e2]

theorem iwahoriDoubleCoset_commutator_mem_ideal (a b : Fin n → ℤ) (ha : Antitone a) (hb : Antitone b) :
    IwahoriDoubleCoset w n a * IwahoriDoubleCoset w n b - IwahoriDoubleCoset w n b * IwahoriDoubleCoset w n a ∈ (Level.triv ℂ (AutomorphicRepresentationsGL.Iw w n)).ideal := by
  have := sub_mem (dw_mul_sub_mem_ideal w n a b ha hb) (dw_mul_sub_mem_ideal w n b a hb ha)
  rwa [add_comm b a, sub_sub_sub_cancel_right] at this
end loc

section glob
variable {r : ℕ} {J : NormFunctor.LvJ L r}

theorem res_J (w : Pl L) : (Level.triv ℂ (prodGL J)).res (localToAdelicGL w) = Level.triv ℂ (J w) := by
  refine NormFunctor.HeckeLevelIdeal.level_eq _ _ (Subgroup.ext fun x => ?_) fun k => rfl
  show localToAdelicGL w x ∈ prodGL J ↔ _
  constructor
  · intro h; have := NormFunctor.LocalComponentCommutation.mem_prod.1 h w; rwa [NormFunctor.LocalComponentCommutation.cmp_loc] at this
  · exact NormFunctor.LocalComponentCommutation.loc_mem

theorem dbl_loc (w : Pl L) (a : Fin r → ℤ) :
    dbl ℂ (localToAdelicGL w) (AutomorphicRepresentationsGL.Iw w r) (SymplecticTransfer.tμ r w a) = MonoidAlgebra.mapDomain (localToAdelicGL w) (IwahoriDoubleCoset w r a) :=
  NormFunctor.HeckeLevelIdeal.dbl_map ℂ _ _ _ (orb_fin w r _)

theorem glob_hecke {w : Pl L} (hJ : J w = AutomorphicRepresentationsGL.Iw w r) (a : Fin r → ℤ) :
    dbl ℂ (localToAdelicGL w) (AutomorphicRepresentationsGL.Iw w r) (SymplecticTransfer.tμ r w a) ∈ (Level.triv ℂ (prodGL J)).hecke := by
  obtain ⟨g1, g2, -⟩ := ArithmeticGroupCohomology.locGlob ℂ _ _ (Level.triv ℂ (prodGL J)) (localToAdelicGL w) (NormFunctor.LocalComponentCommutation.fac w)
  rw [res_J, hJ] at g2
  rw [dbl_loc]
  exact g2 _ (dw_mem_hecke w r a)

theorem glob_comm {w : Pl L} (hJ : J w = AutomorphicRepresentationsGL.Iw w r) (a b : Fin r → ℤ) (ha : Antitone a) (hb : Antitone b) :
    dbl ℂ (localToAdelicGL w) (AutomorphicRepresentationsGL.Iw w r) (SymplecticTransfer.tμ r w a) * dbl ℂ (localToAdelicGL w) (AutomorphicRepresentationsGL.Iw w r) (SymplecticTransfer.tμ r w b) -
      dbl ℂ (localToAdelicGL w) (AutomorphicRepresentationsGL.Iw w r) (SymplecticTransfer.tμ r w b) * dbl ℂ (localToAdelicGL w) (AutomorphicRepresentationsGL.Iw w r) (SymplecticTransfer.tμ r w a) ∈
      (Level.triv ℂ (prodGL J)).ideal := by
  obtain ⟨g1, g2, -⟩ := ArithmeticGroupCohomology.locGlob ℂ _ _ (Level.triv ℂ (prodGL J)) (localToAdelicGL w) (NormFunctor.LocalComponentCommutation.fac w)
  rw [res_J, hJ] at g1
  have := g1 _ (iwahoriDoubleCoset_commutator_mem_ideal w r a b ha hb)
  rw [← MonoidAlgebra.mapDomainRingHom_apply, map_sub, map_mul, map_mul] at this
  rw [dbl_loc, dbl_loc]
  exact this
end glob

section act
variable {r : ℕ} {J : NormFunctor.LvJ L r} {S : Finset (Pl L)} {V : Type} (pa : V → Pl L)
def oU : NormFunctor.IxS r S ⊕ (V × {a : Fin r → ℤ // Antitone a}) → MonoidAlgebra ℂ (GLa L r) :=
  Sum.elim (fun x => NormFunctor.opS ℂ (NormFunctor.sphericalHeckeMultiset r S x)) fun p => dbl ℂ (localToAdelicGL (pa p.1)) (AutomorphicRepresentationsGL.Iw (pa p.1) r) (SymplecticTransfer.tμ r (pa p.1) p.2.1)

theorem oU_apply_inl (x : NormFunctor.IxS r S) :
    oU (V := V) pa (Sum.inl x) = NormFunctor.opS ℂ (NormFunctor.sphX r x.1.1 (x.2.val + 1)) := rfl
theorem oU_apply_inr (p : V × {a : Fin r → ℤ // Antitone a}) :
    oU (S := S) pa (Sum.inr p) = dbl ℂ (localToAdelicGL (pa p.1)) (AutomorphicRepresentationsGL.Iw (pa p.1) r) (SymplecticTransfer.tμ r (pa p.1) p.2.1) := rfl

variable {pa}
theorem oU_mem_hecke (hoff : ∀ w ∉ S, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin r)) (hJ : ∀ v, J (pa v) = AutomorphicRepresentationsGL.Iw (pa v) r)
    (i : NormFunctor.IxS r S ⊕ (V × {a : Fin r → ℤ // Antitone a})) :
    oU (S := S) pa i ∈ (Level.triv ℂ (prodGL J)).hecke := by
  rcases i with x | p
  · exact (NormFunctor.HeckeLevelIdeal.sph_place ℂ x.1.1 (hoff _ x.1.2) _ 0).1
  · exact glob_hecke (hJ p.1) _

theorem oU_mul_comm (hoff : ∀ w ∉ S, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin r)) (hJ : ∀ v, J (pa v) = AutomorphicRepresentationsGL.Iw (pa v) r)
    (hpa : Function.Injective pa) (hS : ∀ v, pa v ∈ S) (i i' : NormFunctor.IxS r S ⊕ (V × {a : Fin r → ℤ // Antitone a})) :
    oU (S := S) pa i * oU pa i' - oU pa i' * oU pa i ∈ (Level.triv ℂ (prodGL J)).ideal := by
  rcases i with x | p <;> rcases i' with y | q
  · by_cases e : x.1.1 = y.1.1
    · rw [oU_apply_inl, oU_apply_inl, ← e]; exact (NormFunctor.HeckeLevelIdeal.sph_place ℂ x.1.1 (hoff _ x.1.2) _ _).2
    · rw [oU_apply_inl, oU_apply_inl, NormFunctor.HeckeLevelIdeal.sph_ne ℂ e, sub_self]; exact zero_mem _
  · have ne : pa q.1 ≠ x.1.1 := fun h => x.1.2 (h ▸ hS q.1)
    rw [oU_apply_inl, oU_apply_inr, dbl_loc, NormFunctor.HeckeLevelIdeal.sph_comm_loc ℂ ne, sub_self]; exact zero_mem _
  · have ne : pa p.1 ≠ y.1.1 := fun h => y.1.2 (h ▸ hS p.1)
    rw [oU_apply_inl, oU_apply_inr, dbl_loc, NormFunctor.HeckeLevelIdeal.sph_comm_loc ℂ ne, sub_self]; exact zero_mem _
  · by_cases e : p.1 = q.1
    · obtain ⟨v, a, ha⟩ := p; obtain ⟨v', b, hb⟩ := q
      simp only at e; subst e
      exact glob_comm (hJ v) a b ha hb
    · rw [oU_apply_inr, oU_apply_inr, dbl_loc, dbl_loc, NormFunctor.HeckeLevelIdeal.mapDomain_mul_mapDomain_comm _ _ (fun a b => NormFunctor.LocalComponentCommutation.loc_comm (hpa.ne (Ne.symm e)) a b), sub_self]
      exact zero_mem _

theorem exists_spherical_iwahori_action (hoff : ∀ w ∉ S, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin r)) (hJ : ∀ v, J (pa v) = AutomorphicRepresentationsGL.Iw (pa v) r)
    (hpa : Function.Injective pa) (hS : ∀ v, pa v ∈ S) :
    ∃ a : (Level.triv ℂ (prodGL J)).Act (MvPolynomial (NormFunctor.IxS r S ⊕ (V × {a : Fin r → ℤ // Antitone a})) ℂ),
      ∀ i, a.op (MvPolynomial.X i) = oU pa i := by
  obtain ⟨a, -, ha⟩ := (ArithmeticGroupCohomology.actMk ℂ _ _ (Level.triv ℂ (prodGL J))).1 (oU pa) (oU_mem_hecke hoff hJ)
    (oU_mul_comm hoff hJ hpa hS)
  exact ⟨a, ha⟩
end act

end DoubleCosetCommutingAction
end NonPolarizableAndCovers.X
end
end
section

open ChangeOfWeight Classicality Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace ResidueCharacteristicUnits
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData L l q U} {𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ}
  [IsLocalRing (PS E hA)] {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
  (W : Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇)
include W

theorem cls_eq_one_iff_mem_IwS (k : LB.IwahoriTorusMonoid) : 𝔇.cls k = 1 ↔ k.1 ∈ LB.IwahoriSet₂ := by
  rw [W.cls, EichlerShimuraIwahori.DoubleCosetUniqueness.cls_one_iff W, ChangeOfWeight.LocalMatrixDictionary.phi_mem_iwahori_iff W.D]

theorem dcH_t0 : PhiModuleTheory.D.DcH 𝔇 LB.t0c ⟨LB.t0, LB.t0_mem⟩ := by
  have h := (ChangeOfWeight.LocalMatrixDictionary.dcOf_holds _ _ _ _ _ _ U _ W.Pk.𝒟 W.P _ _ W.e 𝔇 W.φ W.ε LB.t0c W.pat (EichlerShimuraIwahori.DoubleCosetUniqueness.pt_one W)).1
  refine ⟨h.1, fun δ => ?_, h.2.2⟩
  rw [W.cls]
  constructor
  · intro hδ
    obtain ⟨k, hk, k', hk', e⟩ := (EichlerShimuraIwahori.DoubleCosetUniqueness.cls_iff W δ _).1 hδ
    obtain ⟨a, ha, a', ha', e0⟩ := (EichlerShimuraIwahori.DoubleCosetUniqueness.cls_iff W ⟨LB.t0, LB.t0_mem⟩ LB.t0c).1 rfl
    obtain ⟨x, -, hx⟩ := ChangeOfWeight.LocalMatrixDictionary.exists_preimage_of_mem_iwahori W.D (mul_mem hk (inv_mem ha))
    obtain ⟨y, -, hy⟩ := ChangeOfWeight.LocalMatrixDictionary.exists_preimage_of_mem_iwahori W.D (mul_mem (inv_mem ha') hk')
    refine ⟨x, y, (EichlerShimuraIwahori.DoubleCosetUniqueness.cls_one_iff W x).2 (hx ▸ mul_mem hk (inv_mem ha)),
      (EichlerShimuraIwahori.DoubleCosetUniqueness.cls_one_iff W y).2 (hy ▸ mul_mem (inv_mem ha') hk'), ChangeOfWeight.LocalMatrixDictionary.phi_inj W.D ?_⟩
    show (W.D.φ δ : W.LA.G LB.m) = W.D.φ (x * ⟨LB.t0, LB.t0_mem⟩ * y)
    rw [map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul, hx, hy, e0, e]
    group
  · rintro ⟨k, k', hk, hk', rfl⟩
    rw [EichlerShimuraIwahori.DoubleCosetUniqueness.cls_mul_one W _ _ hk', EichlerShimuraIwahori.DoubleCosetUniqueness.cls_one_mul W _ _ hk]
    rfl

end

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 0)] {ϖ : OE E}

omit [IsDiscreteValuationRing (OE E)] in
theorem C_max {o : OE E} : (MvPowerSeries.C o : PS E 0) ∈ maximalIdeal (PS E 0) ↔ o ∈ maximalIdeal (OE E) := by
  rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    MvPowerSeries.constantCoeff_C]

theorem max_eq (hϖ : Irreducible ϖ) : maximalIdeal (PS E 0) = Ideal.span {(MvPowerSeries.C ϖ : PS E 0)} := by
  have h := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  ext a
  obtain ⟨o, rfl⟩ := MvPowerSeries.C_surjective (σ := Fin 0) a
  rw [C_max, h, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  refine ⟨fun hd => map_dvd _ hd, fun hd => ?_⟩
  simpa using map_dvd MvPowerSeries.constantCoeff hd

theorem isAdicComplete_quotient_bot (fd : FiniteDimensional ℚ_[l] E) (hϖ : Irreducible ϖ) : IsAdicComplete
    (Ideal.span {algebraMap (PS E 0) (PS E 0 ⧸ (⊥ : Ideal (PS E 0))) (MvPowerSeries.C ϖ)}) (PS E 0 ⧸ (⊥ : Ideal (PS E 0))) := by
  have hcpl : IsAdicComplete (maximalIdeal (PS E 0)) (PS E 0) := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin 0)).complete
  have h := (IsAdicComplete.congr_ringEquiv (I := maximalIdeal (PS E 0)) (e := (RingEquiv.quotientBot (PS E 0)).symm)).2 hcpl
  rw [max_eq hϖ, Ideal.map_span, Set.image_singleton] at h
  exact h

omit [IsDiscreteValuationRing (OE E)] in
theorem fin_bot (fd : FiniteDimensional ℚ_[l] E) (k : ℕ) : Finite ((PS E 0 ⧸ (⊥ : Ideal (PS E 0))) ⧸
    (maximalIdeal (PS E 0) ^ k).map (algebraMap (PS E 0) (PS E 0 ⧸ (⊥ : Ideal (PS E 0))))) := by
  have h : Finite (PS E 0 ⧸ maximalIdeal (PS E 0) ^ k) := PolarisedDeformation.ca2.fin_pow fd (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin 0)) k
  refine Finite.of_surjective (Ideal.quotientMap _ (algebraMap (PS E 0) (PS E 0 ⧸ (⊥ : Ideal (PS E 0))))
    (Ideal.le_comap_map (I := maximalIdeal (PS E 0) ^ k))) ?_
  exact Ideal.quotientMap_surjective Ideal.Quotient.mk_surjective
end

theorem char_eq {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] {ϖ : OE E} (hϖ : Irreducible ϖ) :
    ∃ (e : ℕ) (w : (OE E)ˣ), ((l : ℕ) : OE E) = ϖ ^ e * w ∧ 0 < e := by
  have hl0 : ((l : ℕ) : OE E) ≠ 0 := fun h0 => by
    have e : ((l : OE E) : Ql l) = 0 := by rw [h0]; rfl
    norm_cast at e
    exact (Fact.out : l.Prime).ne_zero e
  have hl : (l : OE E) ∈ maximalIdeal (OE E) := by rw [LocalLiftingRing.mem_lam]; simpa using LocalLiftingRing.norm_l (l := l)
  obtain ⟨n, w, hw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hl0 hϖ
  refine ⟨n, w, by rw [hw, mul_comm], ?_⟩
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · exfalso
    rw [h0, pow_zero, mul_one] at hw
    exact (mem_maximalIdeal _).1 hl (hw ▸ w.isUnit)
  · exact h0

theorem nat_unit {l : ℕ} [Fact l.Prime] {E : Cf l} (n : ℕ) (hn : ¬ l ∣ n) : IsUnit ((n : ℕ) : OE E) := by
  have hl : (l : OE E) ∈ maximalIdeal (OE E) := by rw [LocalLiftingRing.mem_lam]; simpa using LocalLiftingRing.norm_l (l := l)
  by_contra hu
  have hm : (n : OE E) ∈ maximalIdeal (OE E) := hu
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 (((Fact.out : l.Prime).coprime_iff_not_dvd).2 hn)
  have h1 : ((a : OE E) * l + (b : OE E) * n) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → OE E) hab
  exact (maximalIdeal.isMaximal (OE E)).ne_top ((Ideal.eq_top_iff_one _).2
    (h1 ▸ add_mem (Ideal.mul_mem_left _ _ hl) (Ideal.mul_mem_left _ _ hm)))

end ResidueCharacteristicUnits
end NonPolarizableAndCovers
end
end
section
open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation MvPolynomial
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localComponentGL prodGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel IxS sphericalHeckeMultiset IsSys)
open scoped Classical Matrix
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.X
structure UltrafilterLevelFrame [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 0)] (L : Fld) [NumberField L] [IsCMField L] (J : LvJ L Rank.r)
    (S : Finset (AdelicSymplecticBasics.Pl L)) : Type 2 where
  U : Ultrafilter ℕ
  Λ : Classicality.AuxiliaryLocalData L l 0 U
  𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)
  dn : ∀ n, 𝒬.I n → IxS Rank.r S
  O' : Subring E
  [lrO : IsLocalRing O']
  LB : LocalDataAtP O'
  𝔇 : PatchedFunctor (PS E 0) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U
  W : Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J 0 LB 𝔇
  ϖ : OE E
  s : ℕ
  [alg : Algebra O' (PS E 0)]
  eb : LB.Emb ≃ (L →+* Ql l)
  𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule (PS E 0) LB.IwahoriTorusMonoid)
attribute [instance] UltrafilterLevelFrame.lrO UltrafilterLevelFrame.alg
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 0)] {L : Fld} [NumberField L] [IsCMField L] {J : LvJ L Rank.r}
  {S : Finset (AdelicSymplecticBasics.Pl L)} (b : UltrafilterLevelFrame l E L J S)
def UltrafilterLevelFrame.ix (n : ℕ) (a : b.𝒬.I n) : AdelicSymplecticBasics.Pl L × ℕ × Bool := ((b.dn n a).1.1, (b.dn n a).2.val + 1, true)
structure UltrafilterLevelFrame.Ok (n₀ : ℕ → ℕ) : Prop where
  slow : Classicality.T.Slow b.Λ n₀
  gl : PatchedGaloisInput b.W b.ϖ b.s S b.ix
  con : ∀ x, algebraMap b.O' (PS E 0) (b.W.D.oe x) = MvPowerSeries.C x
  all : ∀ n (x : IxS Rank.r S), cP x.1.1 ≠ x.1.1 → ∃ a, b.dn n a = x
  emb : ∀ e (x : L), b.eb e x = ((b.W.LA.τ (b.W.D.em e) ((b.W.κa _).symm (algebraMap L _ x)) : E) : Ql l)
  anchoredToPlainComplexes : IsAnchoredToPlainComplexes b.𝔇 l b.𝒦
  idl : b.𝔇.I = maximalIdeal (PS E 0)
  kap : ∀ n, b.Λ.κ n = 0 ∨ ((l : ℕ) : PS E 0) ^ n ∈ maximalIdeal (PS E 0) ^ b.Λ.κ n
def UltrafilterLevelFrame.pi (e : b.LB.Emb) : Ql l := (((b.LB.τ e b.LB.ϖp : b.O') : E) : Ql l)
def UltrafilterLevelFrame.IsWeightAtComplexEmbeddings (ι : Ql l ≃+* ℂ) (lam : b.LB.Emb → Fin b.LB.m → ℤ) (wt : (L →+* ℂ) → Fin Rank.r → ℤ) : Prop :=
  ∀ e i, wt ((ι : Ql l →+* ℂ).comp (b.eb e)) i = lam e (i.cast b.W.rk.symm)
structure UltrafilterLevelFrame.Lat (ι : Ql l ≃+* ℂ) (lam : b.LB.Emb → Fin b.LB.m → ℤ) (wt : (L →+* ℂ) → Fin Rank.r → ℤ)
    (V : ProfiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid) {d : ℕ} (eV : V.X ≃+ (Fin d → OE E)) (ρp : b.W.LA.G b.LB.m →* Matrix (Fin d) (Fin d) (Ql l))
    (nn : b.W.P.Δ → Ql l) (ρC : Representation ℂ (GLq L Rank.r) (Fin d → ℂ)) : Prop where
  lin : ∀ (a : PS E 0) v, eV (a • v) = (MvPowerSeries.constantCoeff a : OE E) • eV v
  fil : ∀ i, V.F i = maximalIdeal (PS E 0) ^ i • ⊤
  act : ∀ (δ : b.W.P.Δ) v, (ρp δ).mulVec (fun i => (eV v i : Ql l)) = nn δ • fun i => (eV (V.act (b.W.e δ) v) i : Ql l)
  one : ∀ δ : b.W.P.Δ, (δ : b.W.LA.G b.LB.m) ∈ b.W.P.K → nn δ = 1
  rep : ∀ t, ∀ δ ∈ b.W.P.rep t, nn δ = nn (b.W.P.t t)
  tor : ∀ t a, (b.W.P.t t : b.W.LA.G b.LB.m) = b.W.LA.tor a →
    nn (b.W.P.t t) = ∏ e, ∏ i, b.pi e ^ (lam e i.rev * a (b.W.LA.pl (b.W.D.em e)) i)
  glo : ∀ γ v, ρC γ v = ((ρp (b.W.j (rationalToAdelicGL₅ L Rank.r γ))).map ι).mulVec v
  wt : AutomorphicCohomology.IsWt wt ρC
def UltrafilterLevelFrame.LiftsDoubleCosetReps (XU : b.LB.IwahoriDoubleCoset₃ → Multiset (GLa L Rank.r)) : Prop := ∀ t,
  (XU t).map b.W.j = (b.W.P.rep t).val.map (fun δ => (δ : b.W.LA.G b.LB.m)) ∧ ∀ g ∈ XU t, ∀ w ∉ UnitaryTraceFormula.ovP L l, localComponentGL w g = 1
def UltrafilterLevelFrame.Cls {d : ℕ} (ι : Ql l ≃+* ℂ) (ρC : Representation ℂ (GLq L Rank.r) (Fin d → ℂ)) (θ : IxS Rank.r S → Ql l)
    (c : b.LB.IwahoriDoubleCoset₃ → Ql l) : Prop :=
  ∃ (XU : b.LB.IwahoriDoubleCoset₃ → Multiset (GLa L Rank.r)) (aU : (Level.triv ℂ (prodGL J)).Act (MvPolynomial (IxS Rank.r S ⊕ b.LB.IwahoriDoubleCoset₃) ℂ))
    (j : ℕ) (x : AutomorphicCohomology.coefficientCohomology aU ρC (rationalToAdelicGL₅ L Rank.r) j), b.LiftsDoubleCosetReps XU ∧ IsSys aU (Sum.elim (sphericalHeckeMultiset Rank.r S) XU) ∧ x ≠ 0 ∧
    (∀ i, (X (Sum.inl i) : MvPolynomial (IxS Rank.r S ⊕ b.LB.IwahoriDoubleCoset₃) ℂ) • x = (C (ι (θ i)) : MvPolynomial (IxS Rank.r S ⊕ b.LB.IwahoriDoubleCoset₃) ℂ) • x) ∧
    ∀ t, (X (Sum.inr t) : MvPolynomial (IxS Rank.r S ⊕ b.LB.IwahoriDoubleCoset₃) ℂ) • x = (C (ι (c t)) : MvPolynomial (IxS Rank.r S ⊕ b.LB.IwahoriDoubleCoset₃) ℂ) • x
structure UltrafilterLevelFrame.Pt (V : ProfiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid) (θ : IxS Rank.r S → Ql l) (u : b.LB.IwahoriDoubleCoset₃ → Ql l) (z : b.𝔇.Tr l →+* Ql l) : Prop where
  con : ∀ o : OE E, z (b.𝔇.alg l (MvPowerSeries.C o)) = (o : Ql l)
  sup : ∀ [(RingHom.ker z).IsPrime], b.𝒦.Sup (RingHom.ker z) V
  ut : ∀ t, z (b.𝔇.utT l t) = u t
  hk : ∀ i : ∀ n, b.𝒬.I n, Tendsto (fun n => θ (b.dn n (i n))) (b.U : Filter ℕ)
    (nhds (b.W.heckeRingValue z fun n => b.𝒬.tW _ n (X (i n))))
end
structure Dat {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] [IsCMField L] (ι : Ql l ≃+* ℂ) (E₀ : Fld) {m : ℕ}
    (P : Cusp L (Fin m)) (wt : (L →+* ℂ) → Fin m → ℤ) (S : Finset (AdelicSymplecticBasics.Pl L)) (α : AdelicSymplecticBasics.Pl L → Fin m → ℂ) (r : Rep m (Ol l)) : Prop where
  two : 2 ≤ m
  base : UnitarySimilitudeShimura.Base L E₀ ∧ UnitaryTraceFormula.IsLargeCMField L (2 * m) ∧ MiddleDegreeVanishing.HasImagQuadraticSplitAtTwo L
  spl : ∀ w ∈ S, UnitarySimilitudeShimura.SplitE E₀ w ∧ cP w ≠ w ∧ cP w ∈ S
  ov : UnitaryTraceFormula.ovP L l ⊆ S
  oth : ∃ w ∈ S, w ∉ UnitaryTraceFormula.ovP L l
  many : ∀ w ∈ UnitaryTraceFormula.ovP L l, 2 * (m ^ 2 + 4) * (Finset.univ.filter fun τ => OvT ι τ w).card ≤ Module.finrank ℚ L
  wt : P.Wt wt
  hasIwahoriEigenvector₃ : ∀ w ∈ UnitaryTraceFormula.ovP L l, HasIwahoriEigenvector (P.loc w) (α w)
  rep : IsRep (Gal L) r
  irr : Irr (Gal L) (gen r)
  off : ∀ w ∉ S, (P.loc w).Sph ∧ ∀ v : UnitarySimilitudeShimura.Over L w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial m w (AutomorphicTensorProduct.sat (P.loc w)))
namespace T
def AllF (Φ : ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 0)] (L : Fld) [NumberField L] [IsCMField L] (J : LvJ L Rank.r)
    (S : Finset (AdelicSymplecticBasics.Pl L)), UltrafilterLevelFrame l E L J S → (Ql l ≃+* ℂ) → Prop) : Prop :=
  ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 0)] (L : Fld) [NumberField L]
    [IsCMField L] (J : LvJ L Rank.r) (S : Finset (AdelicSymplecticBasics.Pl L)) (b : UltrafilterLevelFrame l E L J S) (ι : Ql l ≃+* ℂ) (n₀ : ℕ → ℕ), b.Ok n₀ → Φ l E L J S b ι
def FrEx : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (J : LvJ L Rank.r)
  (S : Finset (AdelicSymplecticBasics.Pl L)) (ι : Ql l ≃+* ℂ) (n₀ : ℕ → ℕ), FiniteDimensional ℚ_[l] E → (∀ (σ : L →+* Ql l) x, σ x ∈ E) → 2 ≤ Rank.r →
  IsHyperspecialOutsideLevel l J S → (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryLift.Unr L → (∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w Rank.r) →
  (∀ w ∈ UnitaryTraceFormula.ovP L l, 2 * (Rank.r ^ 2 + 4) * (Finset.univ.filter fun τ => OvT ι τ w).card ≤ Module.finrank ℚ L) →
  ∃ (_ : IsDiscreteValuationRing (OE E)) (_ : IsLocalRing (PS E 0)) (b : UltrafilterLevelFrame l E L J S), b.Ok n₀
def LatEx : Prop := AllF fun {_} l _ E _ _ L _ _ J S b ι => ∀ (wt : (L →+* ℂ) → Fin Rank.r → ℤ) (hL : LocalHypotheses₂ b.LB b.s (b.W.D.oe b.ϖ)),
  (∀ τ, Antitone (wt τ)) → ∃ (lam : b.LB.Emb → Fin b.LB.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (V : ProfiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid) (d : ℕ)
    (eV : V.X ≃+ (Fin d → OE E)) (ρp : _) (nn : _) (ρC : _), b.IsWeightAtComplexEmbeddings ι lam wt ∧ hL.IsStd lam hlam ⊥ V ∧ b.Lat ι lam wt V eV ρp nn ρC
def ClsEx : Prop := AllF fun {_} l _ E _ _ L _ _ J S b ι => ∀ (P : Cusp L (Fin Rank.r)) (wt : (L →+* ℂ) → Fin Rank.r → ℤ)
  (α : AdelicSymplecticBasics.Pl L → Fin Rank.r → ℂ) (d : ℕ) (ρC : Representation ℂ (GLq L Rank.r) (Fin d → ℂ)), P.Wt wt → AutomorphicCohomology.IsWt wt ρC →
  NormFunctor.HasLocalFixedVectors P J → (∀ w ∈ UnitaryTraceFormula.ovP L l, HasIwahoriEigenvector (P.loc w) (α w)) → (∀ w ∉ S, (P.loc w).Sph) →
  ∃ c : b.LB.IwahoriDoubleCoset₃ → Ql l, b.Cls ι ρC (fun x => ι.symm (UnitaryTraceFormula.ev x.1.1 Rank.r (x.2.val + 1) (AutomorphicTensorProduct.sat (P.loc x.1.1)))) c ∧
    ∀ t a, (b.W.P.t t : b.W.LA.G b.LB.m) = b.W.LA.tor a → (∀ v, Antitone (a v) ∧ 0 ≤ a v) → ι (c t) = ∏ v, ∏ i : Fin Rank.r,
      ((SymplecticTransfer.qv (b.W.pa v) : ℂ) ^ (((Rank.r : ℂ) - 1) / 2 - i.val) * α (b.W.pa v) i) ^ a v (i.cast b.W.rk.symm)
def PtU : Prop := AllF fun {_} l _ E _ _ L _ _ J S b ι => ∀ (lam : b.LB.Emb → Fin b.LB.m → ℤ) (wt : (L →+* ℂ) → Fin Rank.r → ℤ)
  (V : ProfiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid) (d : ℕ) (eV : V.X ≃+ (Fin d → OE E)) ρp nn ρC (θ : IxS Rank.r S → Ql l) (u : b.LB.IwahoriDoubleCoset₃ → Ql l),
  b.Lat ι lam wt V eV ρp nn ρC → (∀ x, cP x.1.1 ≠ x.1.1 → θ x ∈ E) → (∀ t, u t ∈ E) →
  b.Cls ι ρC θ (fun t => nn (b.W.P.t t) * u t) → ∃ z, b.Pt V θ u z
def PlainFunctorFiniteness : Prop := AllF fun {_} l _ E _ _ L _ _ J S b ι => ∀ (V : ProfiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid) (d : ℕ) (eV : V.X ≃+ (Fin d → OE E)),
  (∀ (a : PS E 0) v, eV (a • v) = (MvPowerSeries.constantCoeff a : OE E) • eV v) → ∀ j, IsFiniteAfterInvertingP (b.𝔇.alg l) l (b.𝒦.K j V)
def FormPointIsGalois : Prop := AllF fun {_} l _ E _ _ L _ _ J S b ι => ∀ (E₀ : Fld) (P : Cusp L (Fin Rank.r)) wt α (r : Rep Rank.r (Ol l))
  (V : ProfiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid) u z, Dat ι E₀ P wt S α r → (∀ g ∈ Gal L, ∀ i j, (gen r g).val i j ∈ E) → (∀ t, u t ≠ 0) →
  b.Pt V (fun x => ι.symm (UnitaryTraceFormula.ev x.1.1 Rank.r (x.2.val + 1) (AutomorphicTensorProduct.sat (P.loc x.1.1)))) u z →
  ∃ (Φ : Classicality.GlobalFieldFrame l L Rank.r) (ρ : (ℕ → G) → GL (Fin Rank.r) (Ql l)) (Θ : Classicality.ThD l L Rank.r) (N₀ : ℕ) (Mf : Fld),
    Classicality.ResidualHeckeRootsOfUnity l L J N₀ ∧ Θ.Ok S N₀ Mf Φ.E₀ Φ.cx ∧ Classicality.IsGaloisPoint b.W z Φ ρ S b.ix Θ N₀ ∧ AutomorphicRepresentationsGL.IsCx Φ.cx ∧ (∀ g ∈ Gal L, ρ (fun _ => g) = gen r g) ∧
    ∀ g, (((Φ.χ g : (Ol l)ˣ) : Ol l) : Ql l) = (AutomorphyLiftingStatement.eps l g)⁻¹
def PlaceEmbeddingDictionary : Prop := AllF fun {_} l _ E _ _ L _ _ J S b ι => ∀ (v : b.W.LA.V) (V₀ : UnitarySimilitudeShimura.Over L (b.W.pa v)) (j : Qb →+* Ql l) (f : ℕ),
  PadicHodge.Ind j V₀.P → UnitarySimilitudeShimura.qw (b.W.pa v) = l ^ f → ∃ em T tU, Classicality.PlaceAboveData b.W v V₀ j f em T tU ∧
    Classicality.EmbeddingRepresentatives (PadicHodge.localGaloisComap j L V₀.P) f T fun δ => b.pi (em δ)
def LevelAndCoefficientFieldExist : Prop := UnitaryTraceFormula.AllL fun L _ _ l _ ι => ∀ (E₀ : Fld) (m : ℕ) (P : Cusp L (Fin m)) wt S α (r : Rep m (Ol l)), Dat ι E₀ P wt S α r →
  ∃ (J : LvJ L m) (E : Cf l), IsHyperspecialOutsideLevel l J S ∧ NormFunctor.HasLocalFixedVectors P J ∧ (∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w m) ∧ FiniteDimensional ℚ_[l] E ∧
    (∀ (σ : L →+* Ql l) x, σ x ∈ E) ∧ (∀ g ∈ Gal L, ∀ i j, (gen r g).val i j ∈ E) ∧
    ∀ w ∈ UnitaryTraceFormula.ovP L l, ∀ i : Fin m, ι.symm ((SymplecticTransfer.qv w : ℂ) ^ (((m : ℂ) - 1) / 2) * α w i) ∈ E
end T
def IwahoriLocalGlobalCompat : Prop := UnitaryTraceFormula.AllL fun L _ _ l _ ι => ∀ (E₀ : Fld) (m : ℕ) (P : Cusp L (Fin m)) wt S α (r : Rep m (Ol l))
  (w : AdelicSymplecticBasics.Pl L) (v : UnitarySimilitudeShimura.Over L w) (v' : UnitarySimilitudeShimura.Over L (cP w)), Dat ι E₀ P wt S α r → w ∈ UnitaryTraceFormula.ovP L l →
  PadicHodge.sst m l L v.P r → PadicHodge.sst m l L v'.P r → ∀ (j : Qb →+* Ql l) (f : ℕ), PadicHodge.Ind j v.P → UnitarySimilitudeShimura.qw w = l ^ f →
    SemistableCompatibility.IsStableFlagFrobeniusEigenvalues (PadicHodge.localGaloisComap j L v.P) f (PadicHodge.localPullbackRep j r) fun i => ι.symm ((SymplecticTransfer.qv w : ℂ) ^ (((m : ℂ) - 1) / 2) * α w i)
end NonPolarizableAndCovers.X
end
end
section
open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Polynomial
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open scoped Classical Matrix Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.X
def IdS (p : ℕ) [Fact p.Prime] : Prop := ∀ (m : ℕ) (H : Subgroup (PadicHodge.Γ p)) (f : ℕ) (T : Finset (PadicHodge.Γ p))
  (π : PadicHodge.Γ p → PadicHodge.Qp p) (ρ ρ₂ : PadicHodge.Γ p → Matrix (Fin m) (Fin m) (PadicHodge.Qp p)) (x₁ x₂ : PadicHodge.LRep p m)
  (w₁ : PadicHodge.Γ p → Fin m → ℤ) (a : ℕ → PadicHodge.Qp p), IsOpen (H : Set (PadicHodge.Γ p)) → Classicality.EmbeddingRepresentatives H f T π →
  (∃ β : GL (Fin m) (PadicHodge.Qp p), ∀ h ∈ H, ρ h * β.val = β.val * (x₁ h).val) → PadicHodge.SSt H x₁ →
  (∃ β : GL (Fin m) (PadicHodge.Qp p), ∀ h ∈ H, ρ₂ h * β.val = β.val * ((x₂ h)⁻¹).valᵀ) → PadicHodge.SSt H x₂ →
  (∀ i ≤ m, a i ≠ 0) → a 0 = 1 → LimAt2 H f T π ρ ρ₂ w₁ a →
  ∃ α : Fin m → PadicHodge.Qp p, SemistableCompatibility.IsStableFlagFrobeniusEigenvalues H f x₁ α ∧ (∀ i, α i ≠ 0) ∧ ∀ i ≤ m, a i = ∏ k : Fin m, if k.val < i then α k else 1
def LocalGlobalCompatReduction : Prop := ChangeOfWeight.T.PlainA2 → (∀ (p : ℕ) [Fact p.Prime], IdS p) → LocalDeRhamSenInputs → T.FrEx → T.LatEx → T.ClsEx → T.PtU → T.PlainFunctorFiniteness → T.FormPointIsGalois →
  T.PlaceEmbeddingDictionary → T.LevelAndCoefficientFieldExist → IwahoriLocalGlobalCompat
section world
open RegularReciprocity RegularReciprocity.St RegularReciprocity.World
def RegularAlgebraicCMIrreducible : Prop := RegularReciprocity.ForAllPrimes fun p _ => ∀ (F : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C F) (w : ℤ) (n : ℕ) (ρ : DworkFamily.St.Rep p n), IsCMNumberField₂ F →
  W0.rk π = n → Alg (W := W0) {π} w → Reg (W := W0) {π} → DworkFamily.St.IsRep F ρ → IsSemisimpleOver F ρ → IsUnramifiedAlmostEverywhere F ρ → FrobeniusSatakeMatch (W := W0) ι {π} w ρ → St.Irr F ρ
def SphAt (A : Prop) (p : ℕ) {F : Fld} (π : W0.C F) (P : Ideal Zb) : Prop :=
  ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → (A ∨ ∃ g ∈ GalP F, Q = g • P) → W0.sph π Q
def CrystallineSatakeCompat (A : Prop) : Prop := RegularReciprocity.ForAllPrimes fun p _ => ∀ (F : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C F) (w : ℤ) (n : ℕ) (ρ : DworkFamily.St.Rep p n)
  (P : Ideal Zb) (j : Qb →+* Ql p) (f : ℕ), IsCMNumberField₂ F → W0.rk π = n → Alg (W := W0) {π} w → Reg (W := W0) {π} → DworkFamily.St.IsRep F ρ → IsSemisimpleOver F ρ →
  IsUnramifiedAlmostEverywhere F ρ → FrobeniusSatakeMatch (W := W0) ι {π} w ρ → P.IsMaximal → DworkFamily.St.Ind j P → DworkFamily.St.qN F P = p ^ f → SphAt A p π P →
  DworkFamily.St.IsCrystallineRep (DworkFamily.St.localGaloisSubgroup j F P) (DworkFamily.St.pullbackToLocalGalois j ρ) ∧ ∃ r, PadicHodge.IsWeilDeligneRepOf (DworkFamily.St.localGaloisSubgroup j F P) (DworkFamily.St.pullbackToLocalGalois j ρ) r 0 ∧
    ∀ γ ∈ DworkFamily.St.localGaloisSubgroup j F P, PadicHodge.Deg γ 0 f → (r γ).charpoly =
      (((W0.sat π P).map fun z => X - Polynomial.C ((Real.sqrt (DworkFamily.St.qN F P) : ℂ) ^ w * z)).prod).map ι.symm.toRingHom
def SplitPlaceBaseChangeExists (A : Prop) : Prop := RegularAlgebraicCMIrreducible → RegularReciprocity.ForAllPrimes fun p _ => ∀ (F : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C F) (w : ℤ) (n : ℕ) (ρ : DworkFamily.St.Rep p n)
  (P : Ideal Zb), IsCMNumberField₂ F → W0.rk π = n → 2 ≤ n → Alg (W := W0) {π} w → Reg (W := W0) {π} → DworkFamily.St.IsRep F ρ → IsSemisimpleOver F ρ →
  IsUnramifiedAlmostEverywhere F ρ → FrobeniusSatakeMatch (W := W0) ι {π} w ρ → P.IsMaximal → (p : Zb) ∈ P → SphAt A p π P →
  ∃ (K : Fld) (_ : NumberField K) (_ : IsCMField K) (E₀ : Fld) (Pi : Cusp K (Fin n)) (wt : (K →+* ℂ) → Fin n → ℤ) (S : Finset (AdelicSymplecticBasics.Pl K))
    (α : AdelicSymplecticBasics.Pl K → Fin n → ℂ) (r : Rep n (Ol p)) (u : AdelicSymplecticBasics.Pl K) (v : UnitarySimilitudeShimura.Over K u), F ≤ K ∧ Dat ι E₀ Pi wt S α r ∧
    GoodN (F := K) ι True (2 * n) ∧ UnitaryTraceFormula.SphIn Pi ∧ AtN ι Pi r ∧ Iso K (gen r) ρ ∧ v.P = P ∧ loc F P ≤ Gal K ∧
    (Pi.loc u).Sph ∧ (Pi.loc (cP u)).Sph ∧ (Finset.univ.val.map fun i => (SymplecticTransfer.qv u : ℂ) ^ (((n : ℂ) - 1) / 2) * α u i) =
      (W0.sat π P).map fun z => (Real.sqrt (DworkFamily.St.qN F P) : ℂ) ^ w * z
def CrystallineOfIwahoriCompat : Prop := ∀ A, WorldLaws W0 → (∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.SemistableRepLaws p ∧ SemistableCompatibility.T.WeilDeligneLaws p) → EichlerShimuraIwahori.R1 → RegularAlgebraicCMIrreducible → SplitPlaceBaseChangeExists A → J.GeoB0 True → IwahoriLocalGlobalCompat → CrystallineSatakeCompat A
end world
end NonPolarizableAndCovers.X
end
end
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa localToAdelicGL localComponentGL prodGL)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace NonPolarizableAndCovers.X
namespace LocalGroupAdelicLift

section ev
variable {K F : Type} [Field K] [Field F] {m r : ℕ}
def ReindexMapGeneralLinear (κ : K ≃+* F) (rk : m = r) : GL (Fin r) F ≃* GL (Fin m) K :=
  Units.mapEquiv (((Matrix.reindexAlgEquiv F F (finCongr rk.symm)).toRingEquiv.trans κ.symm.mapMatrix).toMulEquiv)

theorem Ev_apply (κ : K ≃+* F) (rk : m = r) (h : GL (Fin r) F) (a b : Fin m) :
    (ReindexMapGeneralLinear κ rk h).val a b = κ.symm (h.val (a.cast rk) (b.cast rk)) := by
  simp [ReindexMapGeneralLinear, Matrix.reindexAlgEquiv, Matrix.reindex]

theorem Ev_symm_apply (κ : K ≃+* F) (rk : m = r) (x : GL (Fin m) K) (a b : Fin r) :
    ((ReindexMapGeneralLinear κ rk).symm x).val a b = κ (x.val (a.cast rk.symm) (b.cast rk.symm)) := by
  have e := Ev_apply κ rk ((ReindexMapGeneralLinear κ rk).symm x) (a.cast rk.symm) (b.cast rk.symm)
  rw [MulEquiv.apply_symm_apply] at e
  rw [e]; simp
end ev

section loc
variable {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E]
  {LA : Classicality.LocalDataAtPrime l O E} {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {pa : LA.V → Pl L}
  {κa : ∀ v, LA.K v ≃+* Fv L (pa v)} (hl : Classicality.IsLocA LA pa κa) {m r : ℕ} (rk : m = r) (j : GLa L r →* LA.G m)
  (hj : ∀ g v a b, κa v ((j g v).val a b) = (localComponentGL (pa v) g).val (a.cast rk) (b.cast rk))
include hl

theorem pa_mem_ovP (v : LA.V) : pa v ∈ UnitaryTraceFormula.ovP L l := (hl.mem _).2 ⟨v, rfl⟩

include hj in
theorem j_loc (v : LA.V) (h : GL (Fin r) (Fv L (pa v))) : j (localToAdelicGL (pa v) h) = Pi.mulSingle v (ReindexMapGeneralLinear (κa v) rk h) := by
  funext v'
  refine Units.ext (Matrix.ext fun a b => (κa v').injective ?_)
  rw [hj]
  by_cases e : v' = v
  · subst e; rw [NormFunctor.LocalComponentCommutation.cmp_loc, Pi.mulSingle_eq_same, Ev_apply, RingEquiv.apply_symm_apply]
  · rw [NormFunctor.LocalComponentCommutation.cmp_loc_ne (hl.inj.ne e), Pi.mulSingle_eq_of_ne e]
    simp only [Units.val_one, Matrix.one_apply, Fin.cast_inj]
    split_ifs <;> simp

theorem comm_loc : Pairwise fun v v' : LA.V => ∀ (x : GL (Fin m) (LA.K v)) (y : GL (Fin m) (LA.K v')),
    Commute (((localToAdelicGL (pa v)).comp (ReindexMapGeneralLinear (κa v) rk).symm.toMonoidHom) x) (((localToAdelicGL (pa v')).comp (ReindexMapGeneralLinear (κa v') rk).symm.toMonoidHom) y) :=
  fun v v' h x y => NormFunctor.LocalComponentCommutation.loc_comm (hl.inj.ne (Ne.symm h)) _ _

def lift : LA.G m →* GLa L r :=
  MonoidHom.noncommPiCoprod (fun v => (localToAdelicGL (pa v)).comp (ReindexMapGeneralLinear (κa v) rk).symm.toMonoidHom) (comm_loc hl rk)

theorem lift_single (v : LA.V) (x : GL (Fin m) (LA.K v)) :
    lift hl rk (Pi.mulSingle v x) = localToAdelicGL (pa v) ((ReindexMapGeneralLinear (κa v) rk).symm x) :=
  by
  rw [lift, MonoidHom.noncommPiCoprod_mulSingle]; rfl

include hj in
theorem j_lift (x : LA.G m) : j (lift hl rk x) = x := by
  have : j.comp (lift hl rk) = MonoidHom.id _ := MonoidHom.pi_ext fun v y => by
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, lift_single, j_loc hl rk j hj, MulEquiv.apply_symm_apply]
  exact DFunLike.congr_fun this x

theorem cmp_lift_off {w : Pl L} (hw : w ∉ UnitaryTraceFormula.ovP L l) (x : LA.G m) : localComponentGL w (lift hl rk x) = 1 := by
  have : (localComponentGL w).comp (lift hl rk) = 1 := MonoidHom.pi_ext fun v y => by
    simp only [MonoidHom.comp_apply, MonoidHom.one_apply, lift_single]
    exact NormFunctor.LocalComponentCommutation.cmp_loc_ne (fun e => hw (by rw [e]; exact pa_mem_ovP hl v)) _
  exact DFunLike.congr_fun this x

theorem cmp_lift (v : LA.V) (x : LA.G m) : localComponentGL (pa v) (lift hl rk x) = (ReindexMapGeneralLinear (κa v) rk).symm (x v) := by
  have : (localComponentGL (pa v)).comp (lift hl rk) = (ReindexMapGeneralLinear (κa v) rk).symm.toMonoidHom.comp (Pi.evalMonoidHom _ v) :=
    MonoidHom.pi_ext fun u y => by
      simp only [MonoidHom.comp_apply, lift_single, Pi.evalMonoidHom_apply, MulEquiv.coe_toMonoidHom]
      by_cases e : u = v
      · subst e; rw [NormFunctor.LocalComponentCommutation.cmp_loc, Pi.mulSingle_eq_same]
      · rw [NormFunctor.LocalComponentCommutation.cmp_loc_ne (hl.inj.ne (Ne.symm e)), Pi.mulSingle_eq_of_ne (Ne.symm e), map_one]
  exact DFunLike.congr_fun this x
theorem isIwahoriElement_ev_iff (v : LA.V) (h : GL (Fin r) (Fv L (pa v))) :
    ChangeOfWeight.LocalMatrixDictionary.IsIwahoriElement (LA.Ov v) ((LA.ϖ v : (LA.K v)ˣ) : LA.K v) (ReindexMapGeneralLinear (κa v) rk h) ↔ h ∈ AutomorphicRepresentationsGL.Iw (pa v) r := by
  subst rk
  have e1 : ∀ (g : GL (Fin m) (Fv L (pa v))) a b, (ReindexMapGeneralLinear (κa v) rfl g).val a b = (κa v).symm (g.val a b) := fun g a b => by
    rw [Ev_apply]; rfl
  rw [SimpleTraceFormula.Iw.mem_I]
  unfold SimpleTraceFormula.Iw.IsIwahoriElement₂
  rw [SymplecticTransfer.mem_integralGLSubgroup]
  constructor
  · intro H
    refine ⟨⟨fun a b => ?_, fun a b => ?_⟩, fun a b hab => ?_⟩
    · have := (H a b).1; rwa [e1, NearbyCycles.LocalFieldIwahoriMembership.mem_iff hl, RingEquiv.apply_symm_apply] at this
    · have := (H a b).2.1; rwa [← map_inv, e1, NearbyCycles.LocalFieldIwahoriMembership.mem_iff hl, RingEquiv.apply_symm_apply] at this
    · have := (H a b).2.2 hab
      rwa [← Units.val_inv_eq_inv_val, NearbyCycles.LocalFieldIwahoriMembership.mul_inv_mem_iff hl, e1, RingEquiv.apply_symm_apply] at this
  · rintro ⟨⟨h1, h2⟩, h3⟩ a b
    refine ⟨?_, ?_, fun hab => ?_⟩
    · rw [e1, NearbyCycles.LocalFieldIwahoriMembership.mem_iff hl, RingEquiv.apply_symm_apply]; exact h1 a b
    · rw [← map_inv, e1, NearbyCycles.LocalFieldIwahoriMembership.mem_iff hl, RingEquiv.apply_symm_apply]; exact h2 a b
    · rw [← Units.val_inv_eq_inv_val, NearbyCycles.LocalFieldIwahoriMembership.mul_inv_mem_iff hl, e1, RingEquiv.apply_symm_apply]; exact h3 a b hab
theorem zpow_mem_localIntegers (v : LA.V) (w : (LA.K v)ˣ) (h1 : (w : LA.K v) ∈ LA.Ov v) (h2 : ((w⁻¹ : (LA.K v)ˣ) : LA.K v) ∈ LA.Ov v)
    (k : ℤ) : ((w ^ k : (LA.K v)ˣ) : LA.K v) ∈ LA.Ov v := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, Units.val_pow_eq_pow_val]; exact pow_mem h1 n
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]; exact pow_mem h2 n

theorem unif_unit (v : LA.V) : ∃ w : (LA.K v)ˣ, (w : LA.K v) ∈ LA.Ov v ∧ ((w⁻¹ : (LA.K v)ˣ) : LA.K v) ∈ LA.Ov v ∧
    (κa v).symm (SymplecticTransfer.unif (pa v) : Fv L (pa v)) = (LA.ϖ v : LA.K v) * w := by
  have h0 : (κa v).symm (SymplecticTransfer.unif (pa v) : Fv L (pa v)) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (κa v).symm.injective]; exact Units.ne_zero _
  let w : (LA.K v)ˣ := Units.mk0 _ h0 * (LA.ϖ v)⁻¹
  have hn : ‖κa v (w : LA.K v)‖ = 1 := by
    simp only [w, Units.val_mul, Units.val_mk0, map_mul, norm_mul, RingEquiv.apply_symm_apply, SymplecticTransfer.norm_unif,
      Units.val_inv_eq_inv_val, map_inv₀, norm_inv, NearbyCycles.LocalFieldIwahoriMembership.norm_ϖ hl, inv_inv]
    exact inv_mul_cancel₀ (SymplecticTransfer.residueCard_pos₃ (pa v)).ne'
  refine ⟨w, (NearbyCycles.LocalFieldIwahoriMembership.mem_iff hl v _).2 hn.le, (NearbyCycles.LocalFieldIwahoriMembership.mem_iff hl v _).2 ?_, ?_⟩
  · rw [Units.val_inv_eq_inv_val, map_inv₀, norm_inv, hn, inv_one]
  · simp only [w, Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val]
    field_simp [Units.ne_zero (LA.ϖ v)]

theorem ev_tmu_eq_tor_mul_iwahori (v : LA.V) (a : Fin r → ℤ) (A : LA.V → Fin m → ℤ) (hA : ∀ i, A v i = a (i.cast rk)) :
    ∃ u : GL (Fin m) (LA.K v), ChangeOfWeight.LocalMatrixDictionary.IsIwahoriElement (LA.Ov v) ((LA.ϖ v : (LA.K v)ˣ) : LA.K v) u ∧
      ReindexMapGeneralLinear (κa v) rk (SymplecticTransfer.tμ r (pa v) a) = LA.tor A v * u := by
  obtain ⟨w, hw1, hw2, hw⟩ := unif_unit hl v
  refine ⟨SymplecticTransfer.dg fun i => w ^ A v i, fun i j => ?_, ?_⟩
  · simp only [SymplecticTransfer.dg, Matrix.diagonal_apply]
    refine ⟨?_, ?_, fun _ => ?_⟩
    · split_ifs
      · exact zpow_mem_localIntegers hl v w hw1 hw2 _
      · exact zero_mem _
    · show (Matrix.diagonal fun i => ((w ^ A v i)⁻¹ : (LA.K v)ˣ).val) i j ∈ _
      rw [Matrix.diagonal_apply]; split_ifs
      · rw [← zpow_neg]; exact zpow_mem_localIntegers hl v w hw1 hw2 _
      · exact zero_mem _
    · split_ifs with e
      · subst e; exact absurd ‹_› (lt_irrefl _)
      · rw [zero_mul]; exact zero_mem _
  · refine Units.ext (Matrix.ext fun i j => ?_)
    rw [Ev_apply, Units.val_mul]
    simp only [SymplecticTransfer.tμ, SymplecticTransfer.dg, Classicality.LocalDataAtPrime.tor, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Fin.cast_inj]
    split_ifs with e
    · subst e
      rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hw, hA, mul_zpow, Units.val_zpow_eq_zpow_val,
        Units.val_zpow_eq_zpow_val]
    · simp
variable {J : NormFunctor.LvJ L r} (hlev : ∀ g, g ∈ prodGL J ↔ g ∈ NormFunctor.levelAwayFromPrime l J ∧ j g ∈ LA.SemilocalIwahoriSubgroup m)
include hj hlev

theorem lift_mem (x : LA.G m) : lift hl rk x ∈ prodGL J ↔ x ∈ LA.SemilocalIwahoriSubgroup m := by
  rw [hlev, j_lift hl rk j hj, and_iff_right_iff_imp]
  intro _
  refine NormFunctor.LocalComponentCommutation.mem_prod.2 fun w => ?_
  by_cases hw : w ∈ UnitaryTraceFormula.ovP L l
  · simp [hw]
  · simp only [hw, if_false]; rw [cmp_lift_off hl rk hw]; exact one_mem _

theorem J_eq (v : LA.V) : J (pa v) = AutomorphicRepresentationsGL.Iw (pa v) r := by
  ext h
  have e1 : h ∈ J (pa v) ↔ localToAdelicGL (pa v) h ∈ prodGL J :=
    ⟨NormFunctor.LocalComponentCommutation.loc_mem, fun H => by have := NormFunctor.LocalComponentCommutation.mem_prod.1 H (pa v); rwa [NormFunctor.LocalComponentCommutation.cmp_loc] at this⟩
  rw [e1, hlev, j_loc hl rk j hj, ChangeOfWeight.LocalMatrixDictionary.mem_iwahori_iff_isIwahoriElement LA m]
  have e2 : localToAdelicGL (pa v) h ∈ NormFunctor.levelAwayFromPrime l J := NormFunctor.LocalComponentCommutation.mem_prod.2 fun w => by
    by_cases hw : w ∈ UnitaryTraceFormula.ovP L l
    · simp [hw]
    · simp only [hw, if_false]; rw [NormFunctor.LocalComponentCommutation.cmp_loc_ne (fun e => hw (by rw [e]; exact pa_mem_ovP hl v))]; exact one_mem _
  rw [and_iff_right e2, ← isIwahoriElement_ev_iff hl rk v h]
  constructor
  · intro H; have := H v; rwa [Pi.mulSingle_eq_same] at this
  · intro H v'
    by_cases e : v' = v
    · subst e; rwa [Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne e]; exact (ChangeOfWeight.LocalMatrixDictionary.mem_iwahori_iff_isIwahoriElement LA m).1 (one_mem (LA.SemilocalIwahoriSubgroup m)) v'
end loc

end LocalGroupAdelicLift
end NonPolarizableAndCovers.X
end
end
section

open MonoidAlgebra NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL dbl)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace NonPolarizableAndCovers.X
namespace DoubleCosetRepresentatives₂
open LocalGroupAdelicLift

variable {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E]
  {LA : Classicality.LocalDataAtPrime l O E} {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {pa : LA.V → Pl L}
  {κa : ∀ v, LA.K v ≃+* Fv L (pa v)} (hl : Classicality.IsLocA LA pa κa) {m r : ℕ} (rk : m = r)
include hl

theorem mem_iwahori_iff_forall_place (g : LA.G m) : g ∈ LA.SemilocalIwahoriSubgroup m ↔ ∀ v, (ReindexMapGeneralLinear (κa v) rk).symm (g v) ∈ AutomorphicRepresentationsGL.Iw (pa v) r := by
  rw [ChangeOfWeight.LocalMatrixDictionary.mem_iwahori_iff_isIwahoriElement LA m]
  exact forall_congr' fun v => by rw [← isIwahoriElement_ev_iff hl rk, MulEquiv.apply_symm_apply]

theorem tor_sym (v : LA.V) (a : Fin r → ℤ) (A : LA.V → Fin m → ℤ) (hA : ∀ i, A v i = a (i.cast rk)) :
    ∃ u ∈ AutomorphicRepresentationsGL.Iw (pa v) r, (ReindexMapGeneralLinear (κa v) rk).symm (LA.tor A v) = SymplecticTransfer.tμ r (pa v) a * u := by
  obtain ⟨u, hu, e⟩ := ev_tmu_eq_tor_mul_iwahori hl rk v a A hA
  have hu' : (ReindexMapGeneralLinear (κa v) rk).symm u ∈ AutomorphicRepresentationsGL.Iw (pa v) r := by rw [← isIwahoriElement_ev_iff hl rk, MulEquiv.apply_symm_apply]; exact hu
  refine ⟨((ReindexMapGeneralLinear (κa v) rk).symm u)⁻¹, inv_mem hu', ?_⟩
  have e2 : LA.tor A v = ReindexMapGeneralLinear (κa v) rk (SymplecticTransfer.tμ r (pa v) a) * u⁻¹ := by rw [e, mul_inv_cancel_right]
  rw [e2, map_mul, MulEquiv.symm_apply_apply, map_inv]

def Cv (a : LA.V → Fin r → ℤ) (v : LA.V) : Finset (GL (Fin m) (LA.K v)) :=
  (DoubleCosetCommutingAction.orb_fin (pa v) r (SymplecticTransfer.tμ r (pa v) (a v))).toFinset.image fun q => ReindexMapGeneralLinear (κa v) rk (Quotient.out q)

theorem mem_localCosetReps_iff (a : LA.V → Fin r → ℤ) (v : LA.V) (c : GL (Fin m) (LA.K v)) :
    c ∈ Cv (κa := κa) rk a v ↔ ∃ g ∈ AutomorphicRepresentationsGL.Iw (pa v) r, ∃ i ∈ AutomorphicRepresentationsGL.Iw (pa v) r,
      (ReindexMapGeneralLinear (κa v) rk).symm c = g * SymplecticTransfer.tμ r (pa v) (a v) * i ∧
      c = ReindexMapGeneralLinear (κa v) rk (Quotient.out ((g * SymplecticTransfer.tμ r (pa v) (a v) : GL (Fin r) (Fv L (pa v))) : _ ⧸ AutomorphicRepresentationsGL.Iw (pa v) r)) := by
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
    rw [Set.Finite.mem_toFinset] at hq
    obtain ⟨⟨g, hg⟩, rfl⟩ := hq
    obtain ⟨i, hi⟩ := QuotientGroup.mk_out_eq_mul (AutomorphicRepresentationsGL.Iw (pa v) r) (g * SymplecticTransfer.tμ r (pa v) (a v))
    refine ⟨g, hg, i, i.2, ?_, rfl⟩
    rw [MulEquiv.symm_apply_apply]
    exact hi
  · rintro ⟨g, hg, i, hi, -, rfl⟩
    refine Finset.mem_image.2 ⟨_, (Set.Finite.mem_toFinset _).2 ⟨⟨g, hg⟩, rfl⟩, rfl⟩

section rep
variable {Γ σ : Type} [Group Γ] (P : Classicality.HeckeMonoidDatum Γ (LA.G m) σ) (hK : P.K = LA.SemilocalIwahoriSubgroup m) (t : σ) (A : LA.V → Fin m → ℤ)
  (hA : (P.t t : LA.G m) = LA.tor A) (a : LA.V → Fin r → ℤ) (ha : ∀ v i, A v i = a v (i.cast rk))

def DoubleCosetRepresentatives₇ : Finset (LA.G m) := (P.rep t).map ⟨Subtype.val, Subtype.val_injective⟩

include hK hA ha

theorem t_sym (v : LA.V) : ∃ u ∈ AutomorphicRepresentationsGL.Iw (pa v) r, (ReindexMapGeneralLinear (κa v) rk).symm ((P.t t : LA.G m) v) = SymplecticTransfer.tμ r (pa v) (a v) * u := by
  rw [hA]; exact tor_sym hl rk v (a v) A (ha v)

theorem injOn_mk_doubleCosetRepresentatives : Set.InjOn (QuotientGroup.mk : LA.G m → LA.G m ⧸ LA.SemilocalIwahoriSubgroup m) (DoubleCosetRepresentatives₇ P t : Set (LA.G m)) := by
  intro x hx x' hx' e
  simp only [DoubleCosetRepresentatives₇, Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk] at hx hx'
  obtain ⟨δ, hδ, rfl⟩ := hx
  obtain ⟨δ', hδ', rfl⟩ := hx'
  rw [QuotientGroup.eq] at e
  obtain ⟨k, hk, k', hk', hd⟩ := P.dc t δ hδ
  obtain ⟨z, -, hz⟩ := P.uniq t k hk
  have h1 : ((δ : LA.G m))⁻¹ * (k * P.t t) ∈ P.K := by
    rw [hd, show (k * ↑(P.t t) * k')⁻¹ * (k * ↑(P.t t)) = k'⁻¹ by group]; exact inv_mem hk'
  have h2 : ((δ' : LA.G m))⁻¹ * (k * P.t t) ∈ P.K := by
    have := P.K.mul_mem (inv_mem (hK ▸ e)) h1
    rwa [show ((↑δ)⁻¹ * ↑δ')⁻¹ * ((↑δ)⁻¹ * (k * ↑(P.t t))) = (↑δ')⁻¹ * (k * ↑(P.t t)) by group] at this
  rw [hz δ ⟨hδ, h1⟩, hz δ' ⟨hδ', h2⟩]

omit hK hA ha in
theorem mem_Y (y : LA.G m) : y ∈ ProductGroupAlgebraOperators.pf (Cv (κa := κa) rk a) Finset.univ ↔ ∀ v, y v ∈ Cv (κa := κa) rk a v := by
  simp [ProductGroupAlgebraOperators.pf, Fintype.mem_piFinset]

omit hK hA ha in
theorem injOn_mk_productCosetReps : Set.InjOn (QuotientGroup.mk : LA.G m → LA.G m ⧸ LA.SemilocalIwahoriSubgroup m)
    (ProductGroupAlgebraOperators.pf (Cv (κa := κa) rk a) Finset.univ : Set (LA.G m)) := by
  intro x hx y hy e
  rw [Finset.mem_coe, mem_Y hl] at hx hy
  rw [QuotientGroup.eq, mem_iwahori_iff_forall_place hl rk] at e
  funext v
  obtain ⟨q, -, hq⟩ := Finset.mem_image.1 (hx v)
  obtain ⟨q', -, hq'⟩ := Finset.mem_image.1 (hy v)
  have := e v
  rw [Pi.mul_apply, Pi.inv_apply, map_mul, map_inv, ← hq, ← hq', MulEquiv.symm_apply_apply,
    MulEquiv.symm_apply_apply] at this
  have e2 : q = q' := by
    rw [← Quotient.out_eq' q, ← Quotient.out_eq' q']
    exact QuotientGroup.eq.2 this
  rw [← hq, ← hq', e2]

theorem img_eq : (DoubleCosetRepresentatives₇ P t).image (QuotientGroup.mk : LA.G m → LA.G m ⧸ LA.SemilocalIwahoriSubgroup m) =
    (ProductGroupAlgebraOperators.pf (Cv (κa := κa) rk a) Finset.univ).image QuotientGroup.mk := by
  choose u hu hts using t_sym hl rk P hK t A hA a ha
  ext q
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [DoubleCosetRepresentatives₇, Finset.mem_map, Function.Embedding.coeFn_mk] at hx
    obtain ⟨δ, hδ, rfl⟩ := hx
    obtain ⟨k, hk, k', hk', hd⟩ := P.dc t δ hδ
    rw [hK, mem_iwahori_iff_forall_place hl rk] at hk hk'
    let y : LA.G m := fun v => ReindexMapGeneralLinear (κa v) rk (Quotient.out
      (((ReindexMapGeneralLinear (κa v) rk).symm (k v) * SymplecticTransfer.tμ r (pa v) (a v) : GL (Fin r) (Fv L (pa v))) : _ ⧸ AutomorphicRepresentationsGL.Iw (pa v) r))
    refine ⟨y, (mem_Y hl rk a y).2 fun v => Finset.mem_image.2 ⟨_, (Set.Finite.mem_toFinset _).2
      ⟨⟨_, hk v⟩, rfl⟩, rfl⟩, ?_⟩
    rw [QuotientGroup.eq, mem_iwahori_iff_forall_place hl rk]
    intro v
    obtain ⟨i, hi⟩ := QuotientGroup.mk_out_eq_mul (AutomorphicRepresentationsGL.Iw (pa v) r)
      ((ReindexMapGeneralLinear (κa v) rk).symm (k v) * SymplecticTransfer.tμ r (pa v) (a v))
    have e1 : (ReindexMapGeneralLinear (κa v) rk).symm ((δ : LA.G m) v) =
        (ReindexMapGeneralLinear (κa v) rk).symm (k v) * (SymplecticTransfer.tμ r (pa v) (a v) * u v) * (ReindexMapGeneralLinear (κa v) rk).symm (k' v) := by
      rw [hd, Pi.mul_apply, Pi.mul_apply, map_mul, map_mul, hts]
    rw [Pi.mul_apply, Pi.inv_apply, map_mul, map_inv, e1]
    simp only [y, MulEquiv.symm_apply_apply]
    rw [hi]
    have := (AutomorphicRepresentationsGL.Iw (pa v) r).mul_mem (inv_mem i.2) ((AutomorphicRepresentationsGL.Iw (pa v) r).mul_mem (hu v) (hk' v))
    convert this using 1
    group
  · rintro ⟨y, hy, rfl⟩
    rw [mem_Y hl] at hy
    choose g hg i hi e1 _e2 using fun v => (mem_localCosetReps_iff hl rk a v (y v)).1 (hy v)
    let k : LA.G m := fun v => ReindexMapGeneralLinear (κa v) rk (g v)
    have hk : k ∈ P.K := by
      rw [hK, mem_iwahori_iff_forall_place hl rk]; intro v; simp only [k, MulEquiv.symm_apply_apply]; exact hg v
    obtain ⟨δ, ⟨hδ, hδk⟩, -⟩ := P.uniq t k hk
    refine ⟨δ, Finset.mem_map.2 ⟨δ, hδ, rfl⟩, ?_⟩
    rw [QuotientGroup.eq]
    have h2 : (k * P.t t)⁻¹ * y ∈ LA.SemilocalIwahoriSubgroup m := by
      rw [mem_iwahori_iff_forall_place hl rk]; intro v
      rw [Pi.mul_apply, Pi.inv_apply, Pi.mul_apply, map_mul, map_inv, map_mul, hts, e1]
      simp only [k, MulEquiv.symm_apply_apply]
      have := (AutomorphicRepresentationsGL.Iw (pa v) r).mul_mem (inv_mem (hu v)) (hi v)
      convert this using 1
      group
    have := (LA.SemilocalIwahoriSubgroup m).mul_mem (hK ▸ hδk) h2
    convert this using 1
    group

omit hK hA ha in
theorem dbl_lift (v : LA.V) : dbl ℂ (localToAdelicGL (pa v)) (AutomorphicRepresentationsGL.Iw (pa v) r) (SymplecticTransfer.tμ r (pa v) (a v)) =
    mapDomainAlgHom ℂ ℂ (lift hl rk) (ProductGroupAlgebraOperators.dl (Cv (κa := κa) rk a) v) := by
  rw [MiddleDegreeVanishing.QuotientMapOrbitPush.dbl_eq _ (DoubleCosetCommutingAction.orb_fin _ _ _), ProductGroupAlgebraOperators.dl, MiddleDegreeVanishing.QuotientMapOrbitPush.cosetRepresentativeSum₂, map_sum, map_sum, Cv,
    Finset.sum_image fun q _ q' _ e => Quotient.out_injective ((ReindexMapGeneralLinear (κa v) rk).injective e)]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [LocalGroupAdelicLift.lift_single]

omit hK hA ha in
theorem pairwise_commute_doubleCoset : ((Finset.univ : Finset LA.V) : Set LA.V).Pairwise (Function.onFun Commute fun v =>
    dbl ℂ (localToAdelicGL (pa v)) (AutomorphicRepresentationsGL.Iw (pa v) r) (SymplecticTransfer.tμ r (pa v) (a v))) := fun v _ v' _ h => by
  show Commute (dbl ℂ _ _ _) (dbl ℂ _ _ _)
  rw [DoubleCosetCommutingAction.dbl_loc, DoubleCosetCommutingAction.dbl_loc]
  exact NormFunctor.HeckeLevelIdeal.mapDomain_mul_mapDomain_comm _ _ (fun x y => NormFunctor.LocalComponentCommutation.loc_comm (hl.inj.ne (Ne.symm h)) x y) _ _

variable (j : GLa L r →* LA.G m) (hj : ∀ g v a b, κa v ((j g v).val a b) = (localComponentGL (pa v) g).val (a.cast rk) (b.cast rk))
  {J : NormFunctor.LvJ L r} (hlev : ∀ g, g ∈ prodGL J ↔ g ∈ NormFunctor.levelAwayFromPrime l J ∧ j g ∈ LA.SemilocalIwahoriSubgroup m)
include hj hlev

theorem rep_cong : (∑ δ ∈ P.rep t, single (lift hl rk (δ : LA.G m)) (1 : ℂ)) -
    Finset.univ.noncommProd (fun v => dbl ℂ (localToAdelicGL (pa v)) (AutomorphicRepresentationsGL.Iw (pa v) r) (SymplecticTransfer.tμ r (pa v) (a v))) (pairwise_commute_doubleCoset hl a) ∈
    (Level.triv ℂ (prodGL J)).ideal := by
  have e1 : Finset.univ.noncommProd (fun v => dbl ℂ (localToAdelicGL (pa v)) (AutomorphicRepresentationsGL.Iw (pa v) r) (SymplecticTransfer.tμ r (pa v) (a v)))
      (pairwise_commute_doubleCoset hl a) = mapDomainAlgHom ℂ ℂ (lift hl rk) (∑ x ∈ ProductGroupAlgebraOperators.pf (Cv (κa := κa) rk a) Finset.univ, single x 1) := by
    rw [← ProductGroupAlgebraOperators.noncommProd_dl, Finset.map_noncommProd]
    exact Finset.noncommProd_congr rfl (fun v _ => dbl_lift hl rk a v) _
  have e2 : (∑ δ ∈ P.rep t, single (lift hl rk (δ : LA.G m)) (1 : ℂ)) =
      mapDomainAlgHom ℂ ℂ (lift hl rk) (∑ x ∈ DoubleCosetRepresentatives₇ P t, single x 1) := by
    rw [map_sum, DoubleCosetRepresentatives₇, Finset.sum_map]
    simp
  rw [e1, e2, ← map_sub]
  refine MiddleDegreeVanishing.HeckeGeneratorAction.push_ideal _ (fun k hk => (lift_mem hl rk j hj hlev k).2 hk) ?_
  exact ProductGroupAlgebraOperators.sum_sub_mem _ _ (injOn_mk_doubleCosetRepresentatives hl rk P hK t A hA a ha) (injOn_mk_productCosetReps hl rk a) (img_eq hl rk P hK t A hA a ha)

end rep

end DoubleCosetRepresentatives₂
end NonPolarizableAndCovers.X
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation MvPolynomial
open AdelicSymplecticBasics (Fv)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localComponentGL prodGL localToAdelicGL dbl)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel IxS sphericalHeckeMultiset IsSys)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace NonPolarizableAndCovers.X
namespace PullbackOperatorSystem

section gen
variable {R 𝒢 : Type} [CommRing R] [Group 𝒢] {Lv : Level R 𝒢}

def pullbackAction {T T' : Type} [CommRing T] [CommRing T'] [Algebra R T] [Algebra R T'] (a : Lv.Act T') (φ : T →ₐ[R] T') :
    Lv.Act T where
  op s := a.op (φ s)
  mem s := a.mem _
  add s t := by rw [map_add]; exact a.add _ _
  mul s t := by rw [map_mul]; exact a.mul _ _
  alg s := by rw [AlgHom.commutes]; exact a.alg s

theorem op_prod {I V : Type} (a : Lv.Act (MvPolynomial I R)) (f : V → I) (D : V → MonoidAlgebra R 𝒢)
    (hD : ∀ v, a.op (X (f v)) = D v) (s : Finset V) :
    ∀ comm, a.op (∏ v ∈ s, X (f v)) - s.noncommProd D comm ∈ Lv.ideal := by
  induction s using Finset.induction_on with
  | empty =>
    intro comm
    rw [Finset.prod_empty, Finset.noncommProd_empty]
    have := a.alg 1
    rwa [map_one, map_one] at this
  | insert v s hv ih =>
    intro comm
    rw [Finset.prod_insert hv, Finset.noncommProd_insert_of_notMem _ _ _ _ hv]
    have e : a.op (X (f v) * ∏ v ∈ s, X (f v)) - D v * s.noncommProd D (comm.mono (by simp)) =
        (a.op (X (f v) * ∏ v ∈ s, X (f v)) - a.op (X (f v)) * a.op (∏ v ∈ s, X (f v))) +
          D v * (a.op (∏ v ∈ s, X (f v)) - s.noncommProd D (comm.mono (by simp))) := by
      rw [hD]; noncomm_ring
    rw [e]
    exact add_mem (a.mul _ _) (Ideal.mul_mem_left _ _ (ih _))

theorem smul_prod {T M V : Type} [CommRing T] [Algebra R T] [AddCommGroup M] [Module T M] (f : V → T) (c : V → R)
    (x : M) (hf : ∀ v, f v • x = algebraMap R T (c v) • x) (s : Finset V) :
    (∏ v ∈ s, f v) • x = algebraMap R T (∏ v ∈ s, c v) • x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert v s hv ih =>
    rw [Finset.prod_insert hv, Finset.prod_insert hv, mul_comm, mul_smul, hf, smul_comm, ih, ← mul_smul, ← map_mul,
      mul_comm]
end gen

section fr
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 0)] {L : Fld}
  [NumberField L] [IsCMField L] {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} (b : UltrafilterLevelFrame l E L J S)

theorem mem_prodGL_iff₃ : ∀ g, g ∈ prodGL J ↔ g ∈ NormFunctor.levelAwayFromPrime l J ∧ b.W.j g ∈ b.W.LA.SemilocalIwahoriSubgroup b.LB.m := fun g => by
  rw [b.W.generalLinearAtP₂.lev, b.W.kk]

theorem hJ (v : b.W.LA.V) : J (b.W.pa v) = AutomorphicRepresentationsGL.Iw (b.W.pa v) Rank.r :=
  LocalGroupAdelicLift.J_eq b.W.loc b.W.rk b.W.j b.W.hj (mem_prodGL_iff₃ b) v

def TorusExponents (t : b.LB.IwahoriDoubleCoset₃) : b.W.LA.V → Fin b.LB.m → ℤ := Classical.choose (b.W.tor t)
theorem Ab_spec (t : b.LB.IwahoriDoubleCoset₃) : (∀ v, Antitone (TorusExponents b t v) ∧ 0 ≤ TorusExponents b t v) ∧ (b.W.P.t t : b.W.LA.G b.LB.m) = b.W.LA.tor (TorusExponents b t) :=
  Classical.choose_spec (b.W.tor t)
def ab (t : b.LB.IwahoriDoubleCoset₃) (v : b.W.LA.V) : Fin Rank.r → ℤ := fun i => TorusExponents b t v (i.cast b.W.rk.symm)
theorem ab_anti (t : b.LB.IwahoriDoubleCoset₃) (v : b.W.LA.V) : Antitone (ab b t v) := fun i i' h =>
  (Ab_spec b t).1 v |>.1 (show i.cast b.W.rk.symm ≤ i'.cast b.W.rk.symm from h)
theorem Ab_ab (t : b.LB.IwahoriDoubleCoset₃) (v : b.W.LA.V) (i : Fin b.LB.m) : TorusExponents b t v i = ab b t v (i.cast b.W.rk) := by
  simp [ab]

def LiftedRepresentatives (t : b.LB.IwahoriDoubleCoset₃) : Multiset (GLa L Rank.r) := (b.W.P.rep t).val.map fun δ : b.W.P.Δ => LocalGroupAdelicLift.lift b.W.loc b.W.rk δ.1

theorem liftsDoubleCosetReps_xU : b.LiftsDoubleCosetReps (LiftedRepresentatives b) := fun t => by
  refine ⟨?_, fun g hg w hw => ?_⟩
  · rw [LiftedRepresentatives, Multiset.map_map]
    simp only [Function.comp_def, LocalGroupAdelicLift.j_lift b.W.loc b.W.rk b.W.j b.W.hj, Multiset.map_id']
    simp [Multiset.bind, Multiset.join]
    rw [Finset.sum_eq_multiset_sum]
    have key : ∀ s : Multiset b.W.P.Δ, s.map Subtype.val =
        (s.map fun a : b.W.P.Δ => ({a.1} : Multiset (b.W.LA.G b.LB.m))).sum := fun s => by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp [ih]
    exact key _
  · obtain ⟨δ, -, rfl⟩ := Multiset.mem_map.1 hg
    exact LocalGroupAdelicLift.cmp_lift_off b.W.loc b.W.rk hw _

theorem heckeSum_liftedRepresentatives_eq (t : b.LB.IwahoriDoubleCoset₃) : NormFunctor.opS ℂ (LiftedRepresentatives b t) =
    ∑ δ ∈ b.W.P.rep t, MonoidAlgebra.single (LocalGroupAdelicLift.lift b.W.loc b.W.rk (δ : b.W.LA.G b.LB.m)) (1 : ℂ) := by
  rw [NormFunctor.opS, LiftedRepresentatives, Multiset.map_map]; rfl

abbrev Ix' : Type := IxS Rank.r S ⊕ (b.W.LA.V × {a : Fin Rank.r → ℤ // Antitone a})

def phi : MvPolynomial (IxS Rank.r S ⊕ b.LB.IwahoriDoubleCoset₃) ℂ →ₐ[ℂ] MvPolynomial (Ix' b) ℂ :=
  aeval (Sum.elim (fun x => X (Sum.inl x)) fun t => ∏ v, X (Sum.inr (v, ⟨ab b t v, ab_anti b t v⟩)))
theorem isSys_spherical_liftedRepresentatives (a' : (Level.triv ℂ (prodGL J)).Act (MvPolynomial (Ix' b) ℂ))
    (ha' : ∀ i, a'.op (X i) = DoubleCosetCommutingAction.oU b.W.pa i) : IsSys (pullbackAction a' (phi b)) (Sum.elim (sphericalHeckeMultiset Rank.r S) (LiftedRepresentatives b)) := by
  intro i
  rcases i with x | t
  · show a'.op (phi b (X (Sum.inl x))) - NormFunctor.opS ℂ (sphericalHeckeMultiset Rank.r S x) ∈ _
    rw [phi, aeval_X, Sum.elim_inl, ha']
    exact (sub_self (NormFunctor.opS ℂ (sphericalHeckeMultiset Rank.r S x))).symm ▸ zero_mem _
  · show a'.op (phi b (X (Sum.inr t))) - NormFunctor.opS ℂ (LiftedRepresentatives b t) ∈ _
    rw [phi, aeval_X, Sum.elim_inr, heckeSum_liftedRepresentatives_eq]
    have h1 := op_prod a' (fun v => Sum.inr (v, ⟨ab b t v, ab_anti b t v⟩))
      (fun v => dbl ℂ (localToAdelicGL (b.W.pa v)) (AutomorphicRepresentationsGL.Iw (b.W.pa v) Rank.r) (SymplecticTransfer.tμ Rank.r (b.W.pa v) (ab b t v)))
      (fun v => ha' _) Finset.univ (DoubleCosetRepresentatives₂.pairwise_commute_doubleCoset b.W.loc (ab b t))
    have h2 := DoubleCosetRepresentatives₂.rep_cong b.W.loc b.W.rk b.W.P b.W.kk t (TorusExponents b t) (Ab_spec b t).2 (ab b t) (Ab_ab b t) b.W.j
      b.W.hj (mem_prodGL_iff₃ b)
    have := sub_mem h1 h2
    rwa [sub_sub_sub_cancel_right] at this
end fr

end PullbackOperatorSystem
end NonPolarizableAndCovers.X
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation MvPolynomial
open AdelicSymplecticBasics (Fv)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localComponentGL prodGL localToAdelicGL dbl)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel IxS sphericalHeckeMultiset IsSys)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace NonPolarizableAndCovers.X
namespace ClassicalClassExistence
open PullbackOperatorSystem

theorem transfer {T T' 𝒢 Γ N : Type} [CommRing T] [CommRing T'] [Algebra ℂ T] [Algebra ℂ T'] [Group 𝒢] [Group Γ]
    {Lv : Level ℂ 𝒢} (a' : Lv.Act T') (φ : T →ₐ[ℂ] T') [AddCommGroup N] [Module ℂ N] (ρ : Representation ℂ Γ N)
    (ι : Γ →* 𝒢) (j : ℕ) :
    ∃ e : AutomorphicCohomology.coefficientCohomology (pullbackAction a' φ) ρ ι j ≃+ AutomorphicCohomology.coefficientCohomology a' ρ ι j, ∀ s x, e (s • x) = φ s • e x :=
  AutomorphicCohomology.CohomologyRestrictScalars.cohomologyRestrictScalars_holds T T' Γ φ.toRingHom (AutomorphicCohomology.coefficientModule (pullbackAction a' φ) ρ ι) (AutomorphicCohomology.coefficientModule a' ρ ι) (AddEquiv.refl _)
    (fun g v => rfl) (fun s v => rfl) j

section fr
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 0)] {L : Fld}
  [NumberField L] [IsCMField L] {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} (b : UltrafilterLevelFrame l E L J S)

include b in
theorem vec_ex (P : AutomorphicRepresentationsGL.Cusp L (Fin Rank.r)) (α : AdelicSymplecticBasics.Pl L → Fin Rank.r → ℂ) (hfix : NormFunctor.HasLocalFixedVectors P J)
    (hiw : ∀ w ∈ UnitaryTraceFormula.ovP L l, NonPolarizableAndCovers.HasIwahoriEigenvector (P.loc w) (α w)) (w : AdelicSymplecticBasics.Pl L) :
    ∃ y : (P.loc w).Y, y ≠ 0 ∧ (∀ z ∈ J w, (P.loc w).π z y = y) ∧ (w ∈ UnitaryTraceFormula.ovP L l → ∀ a, Antitone a →
      UnitaryBaseChange.hk (P.loc w) (AutomorphicRepresentationsGL.Iw w Rank.r) (SymplecticTransfer.tμ Rank.r w a) y = NonPolarizableAndCovers.refinementEigenvalue w (α w) a • y) := by
  by_cases hw : w ∈ UnitaryTraceFormula.ovP L l
  · have h1 := hiw w hw
    obtain ⟨-, y, hy0, hyfx, hyev⟩ := h1
    have h2 := (b.W.loc.mem w).1 hw
    obtain ⟨v, rfl⟩ := h2
    refine ⟨y, hy0, fun z hz => ?_, fun _ => hyev⟩
    rw [hJ b v] at hz
    exact (Representation.mem_invariants _ y).1 hyfx ⟨z, hz⟩
  · obtain ⟨y, hy0, hy⟩ := hfix w
    exact ⟨y, hy0, hy, fun h => absurd h hw⟩
def cU (ι : Ql l ≃+* ℂ) (α : AdelicSymplecticBasics.Pl L → Fin Rank.r → ℂ) (t : b.LB.IwahoriDoubleCoset₃) : Ql l :=
  ι.symm (∏ v, NonPolarizableAndCovers.refinementEigenvalue (b.W.pa v) (α (b.W.pa v)) (ab b t v))

theorem cls_main (hA2 : AutomorphicCohomology.A2i) {n₀ : ℕ → ℕ} (hb : b.Ok n₀) (ι : Ql l ≃+* ℂ) (P : AutomorphicRepresentationsGL.Cusp L (Fin Rank.r))
    (wt : (L →+* ℂ) → Fin Rank.r → ℤ) (α : AdelicSymplecticBasics.Pl L → Fin Rank.r → ℂ) (d : ℕ)
    (ρC : Representation ℂ (GLq L Rank.r) (Fin d → ℂ)) (hPw : P.Wt wt) (hwt : AutomorphicCohomology.IsWt wt ρC) (hfix : NormFunctor.HasLocalFixedVectors P J)
    (hiw : ∀ w ∈ UnitaryTraceFormula.ovP L l, NonPolarizableAndCovers.HasIwahoriEigenvector (P.loc w) (α w)) (hsph : ∀ w ∉ S, (P.loc w).Sph) :
    b.Cls ι ρC (fun x => ι.symm (UnitaryTraceFormula.ev x.1.1 Rank.r (x.2.val + 1) (AutomorphicTensorProduct.sat (P.loc x.1.1)))) (cU b ι α) := by
  have gj := hb.gl.gj
  have hr : 0 < Rank.r := by have := hb.gl.two; omega
  have hact := DoubleCosetCommutingAction.exists_spherical_iwahori_action (pa := b.W.pa) gj.off (hJ b) b.W.loc.inj (fun v => gj.ell _ (LocalGroupAdelicLift.pa_mem_ovP b.W.loc v))
  obtain ⟨a', ha'⟩ := hact
  choose y hy0 hyJ hyev using vec_ex b P α hfix hiw
  have hLev : AutomorphicCohomology.IsProductLevelGL (Level.triv ℂ (prodGL J)) S := ⟨⟨J, gj.lev, rfl, gj.off⟩, ⟨J, gj.lev, gj.off, fun _ _ => rfl⟩⟩
  have hy : ∀ w, y w ≠ 0 ∧ ∀ z (h : localToAdelicGL w z ∈ (Level.triv ℂ (prodGL J)).K),
      (P.loc w).π z (y w) = ((Level.triv ℂ (prodGL J)).χ ⟨localToAdelicGL w z, h⟩ : ℂ) • y w := fun w =>
    ⟨hy0 w, fun z h => by
      rw [show ((Level.triv ℂ (prodGL J)).χ ⟨localToAdelicGL w z, h⟩ : ℂ) = 1 from rfl, one_smul]
      refine hyJ w z ?_
      have := NormFunctor.LocalComponentCommutation.mem_prod.1 h w
      rwa [NormFunctor.LocalComponentCommutation.cmp_loc] at this⟩
  have hA := hA2 L Rank.r wt (Fin d → ℂ) ρC (Level.triv ℂ (prodGL J)) S (MvPolynomial (Ix' b) ℂ) a' hr hwt hLev P y hPw hy
  obtain ⟨k, x, -, -, hx0, hxe⟩ := hA
  have good : ∀ w, (P.loc w).Good := fun w => (LocalHarmonicAnalysis.locAll.1 L Rank.r P w).1.1
  have e_inl : ∀ x0 : IxS Rank.r S, (X (Sum.inl x0) : MvPolynomial (Ix' b) ℂ) • x =
      algebraMap ℂ _ (UnitaryTraceFormula.ev x0.1.1 Rank.r (x0.2.val + 1) (AutomorphicTensorProduct.sat (P.loc x0.1.1))) • x := fun x0 => by
    refine hxe _ x0.1.1 (dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup x0.1.1 (Fin Rank.r)) (UnitaryTraceFormula.tk x0.1.1 Rank.r (x0.2.val + 1))) _ ?_ ?_
    · rw [ha', DoubleCosetCommutingAction.oU_apply_inl, NormFunctor.LocalComponentCommutation.opS_sphX_eq_dbl, NormFunctor.HeckeLevelIdeal.dbl_map ℂ _ _ _ (NormFunctor.LocalComponentCommutation.finite_orbit_integralGL_tk _ _), sub_self]
      exact zero_mem _
    · rw [AutomorphicCohomology.DoubleCosetOrbitIsotypic.act_dbl _ _ _ (UnitaryTraceFormula.LocalRepresentationTraces.finite_doubleCoset_maximalCompact _)]
      exact UnitaryTraceFormula.LocalRepresentationTraces.hk_tk_eq_ev_sat_smul (good _) (hsph _ x0.1.2) x0.2.2 fun u hu => hyJ _ u (by rw [gj.off _ x0.1.2]; exact hu)
  have e_inr : ∀ p : b.W.LA.V × {a : Fin Rank.r → ℤ // Antitone a}, (X (Sum.inr p) : MvPolynomial (Ix' b) ℂ) • x =
      algebraMap ℂ _ (NonPolarizableAndCovers.refinementEigenvalue (b.W.pa p.1) (α (b.W.pa p.1)) p.2.1) • x := fun p => by
    refine hxe _ (b.W.pa p.1) (DoubleCosetCommutingAction.IwahoriDoubleCoset (b.W.pa p.1) Rank.r p.2.1) _ ?_ ?_
    · rw [ha', DoubleCosetCommutingAction.oU_apply_inr, DoubleCosetCommutingAction.dbl_loc, sub_self]
      exact zero_mem _
    · rw [DoubleCosetCommutingAction.IwahoriDoubleCoset, AutomorphicCohomology.DoubleCosetOrbitIsotypic.act_dbl _ _ _ (DoubleCosetCommutingAction.finite_iwahori_doubleCoset _ _ _)]
      exact hyev _ (LocalGroupAdelicLift.pa_mem_ovP b.W.loc _) _ p.2.2
  obtain ⟨e, he⟩ := transfer a' (phi b) ρC (rationalToAdelicGL₅ L Rank.r) k
  refine ⟨LiftedRepresentatives b, pullbackAction a' (phi b), k, e.symm x, liftsDoubleCosetReps_xU b, isSys_spherical_liftedRepresentatives b a' ha', ?_, fun i => ?_, fun t => ?_⟩
  · exact fun h => hx0 (by simpa using congrArg e h)
  · apply e.injective
    rw [he, he, AddEquiv.apply_symm_apply, phi, aeval_X, Sum.elim_inl, e_inl, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes, RingEquiv.apply_symm_apply]
  · apply e.injective
    rw [he, he, AddEquiv.apply_symm_apply, phi, aeval_X, Sum.elim_inr, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      cU, RingEquiv.apply_symm_apply]
    exact smul_prod (R := ℂ) _ _ x (fun v => e_inr _) Finset.univ
end fr

end ClassicalClassExistence
end NonPolarizableAndCovers.X
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation MvPolynomial
open AdelicSymplecticBasics (Fv)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace NonPolarizableAndCovers.X
namespace IwahoriEigenvalueFormula
open PullbackOperatorSystem ClassicalClassExistence

theorem cpow_finset_sum {ι' : Type} (x : ℂ) (hx : x ≠ 0) (s : Finset ι') (f : ι' → ℂ) :
    x ^ (∑ i ∈ s, f i) = ∏ i ∈ s, x ^ f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, Complex.cpow_add _ _ hx, ih]

theorem iwahoriEigenvalue_eq_prod {F : Fld} [NumberField F] {n : ℕ} (w : AdelicSymplecticBasics.Pl F) (α : Fin n → ℂ) (c : Fin n → ℤ) :
    NonPolarizableAndCovers.refinementEigenvalue w α c = ∏ i : Fin n, ((SymplecticTransfer.qv w : ℂ) ^ (((n : ℂ) - 1) / 2 - i.val) * α i) ^ c i := by
  have hq : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ w).ne'
  rw [NonPolarizableAndCovers.refinementEigenvalue, cpow_finset_sum _ hq]
  simp only [mul_zpow, Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Complex.cpow_mul_int]
  simp [AutomorphicRepresentationsGL.rhoB]

section tor
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {LA : Classicality.LocalDataAtPrime p O E} {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {pa : LA.V → AdelicSymplecticBasics.Pl L}
  {κa : ∀ v, LA.K v ≃+* Fv L (pa v)} (hl : Classicality.IsLocA LA pa κa)
include hl

theorem tor_inj {m : ℕ} {a a' : LA.V → Fin m → ℤ} (h : LA.tor a = LA.tor a') : a = a' := by
  funext v i
  have h1 := congrArg (fun g : LA.G m => (g v).val i i) h
  simp only [Classicality.LocalDataAtPrime.tor, Matrix.diagonal_apply_eq] at h1
  have h2 := congrArg (fun x => ‖κa v x‖) h1
  simp only [Units.val_zpow_eq_zpow_val, map_zpow₀, norm_zpow, NearbyCycles.LocalFieldIwahoriMembership.norm_ϖ hl] at h2
  have q1 := SymplecticTransfer.one_lt_residueCard₇ (pa v)
  exact zpow_right_injective₀ (inv_pos.2 (SymplecticTransfer.residueCard_pos₃ (pa v))) (inv_ne_one.2 q1.ne') h2
end tor

end IwahoriEigenvalueFormula
end NonPolarizableAndCovers.X
end
end
