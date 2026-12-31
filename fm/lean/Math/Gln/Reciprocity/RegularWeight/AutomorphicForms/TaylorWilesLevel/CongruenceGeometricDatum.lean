import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.CMFieldStatements
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.GeometricData
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.ComplexBaseChange
section
open NumberField CharactersWithLocalConditions
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅ localComponentGL prodGL localToAdelicGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace ProjectionToPlacesOverL
section geom
open scoped Classical
variable {L : Fld} [NumberField L] {m : ℕ}
theorem cmp_loc (w : Pl L) (x : GL (Fin m) (Fv L w)) : localComponentGL w (localToAdelicGL w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)
theorem cmp_loc_ne {w w' : Pl L} (h : w' ≠ w) (x : GL (Fin m) (Fv L w)) : localComponentGL w' (localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))
theorem gl_ext {g g' : GLa L m} (h : ∀ w, localComponentGL w g = localComponentGL w g') : g = g' :=
  Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun w =>
    congrArg (fun x : GL (Fin m) (Fv L w) => x.val a b) (h w))
theorem mem_prod {J : ∀ w : Pl L, Subgroup (GL (Fin m) (Fv L w))} {g : GLa L m} :
    g ∈ prodGL J ↔ ∀ w, localComponentGL w g ∈ J w := by
  simp [prodGL, Subgroup.mem_iInf]
variable (l : ℕ) (J : NormFunctor.LvJ L m)
theorem ovFin {S : Finset (Pl L)} (hJ : NormFunctor.IsHyperspecialOutsideLevel l J S) : ∃ S0 : Finset (Pl L), ∀ w, w ∈ S0 ↔ w ∈ UnitaryTraceFormula.ovP L l :=
  ⟨S.filter (· ∈ UnitaryTraceFormula.ovP L l), fun w => by
    simp only [Finset.mem_filter]; exact ⟨And.right, fun h => ⟨hJ.ell w h, h⟩⟩⟩
variable {l J} {S0 : Finset (Pl L)} (hS0 : ∀ w, w ∈ S0 ↔ w ∈ UnitaryTraceFormula.ovP L l) {e : GLa L m →* GLa L m}
  (hc : ∀ g w, localComponentGL w (e g) = if w ∈ S0 then localComponentGL w g else 1)
include hS0 hc
theorem sPart (hi : ∀ g, e (e g) = e g) (hm : ∀ g h, e h = 1 → e g * h = h * e g) :
    SPartProjection (rationalToAdelicGL₅ L m) (prodGL J) (NormFunctor.levelAwayFromPrime l J) (NormFunctor.levelArithmeticSubgroup l J) e where
  idem := hi
  comm := hm
  eK k hk := mem_prod.2 fun w => by
    rw [hc]
    by_cases h : w ∈ S0
    · rw [if_pos h]; exact mem_prod.1 hk w
    · rw [if_neg h]; exact one_mem _
  memP g := by
    rw [NormFunctor.levelAwayFromPrime, mem_prod, mem_prod]
    refine forall_congr' fun w => ?_
    rw [map_mul, map_inv, hc]
    by_cases h : w ∈ S0
    · simp [h, (hS0 w).1 h]
    · have h' : w ∉ UnitaryTraceFormula.ovP L l := fun h' => h ((hS0 w).2 h')
      simp [h, h']
  memG γ := by
    rw [mem_prod, NormFunctor.levelArithmeticSubgroup]
    simp only [Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.coe_comp, Function.comp_apply]
    refine ⟨fun h w => ?_, fun h w hw => ?_⟩
    · rw [hc]
      by_cases hw : w ∈ S0
      · rw [if_pos hw]; exact h w ((hS0 w).1 hw)
      · rw [if_neg hw]; exact one_mem _
    · have := h w
      rwa [hc, if_pos ((hS0 w).2 hw)] at this
theorem e_loc {w : Pl L} (hw : w ∉ UnitaryTraceFormula.ovP L l) (x : GL (Fin m) (Fv L w)) : e (localToAdelicGL w x) = 1 :=
  gl_ext fun w' => by
    rw [hc, map_one]
    by_cases h : w' ∈ S0
    · rw [if_pos h, cmp_loc_ne]
      rintro rfl; exact hw ((hS0 _).1 h)
    · rw [if_neg h]
omit hS0 hc
theorem lev_prod {J' : ∀ w : Pl L, Subgroup (GL (Fin m) (Fv L w))} (hJ : IsLev J') : IsGeneralLinearLevel (prodGL J') :=
  ⟨fun g hg => mem_prod.2 fun w => (hJ.1 w).2 (mem_prod.1 hg w), J', hJ, le_rfl⟩
def familyRestrictSubgroup {Γ Y : Type} [Group Γ] [MulAction Γ Y] (H : Subgroup Γ) (𝒮 : InvariantDownwardFamily Γ Y) : InvariantDownwardFamily H Y :=
  ⟨𝒮.mem, 𝒮.down, fun γ A h => 𝒮.inv γ.1 A h⟩
abbrev geometricDatumAtLevel (L : Fld) [NumberField L] (m l : ℕ) (J : NormFunctor.LvJ L m) : InvariantDownwardFamily (NormFunctor.levelArithmeticSubgroup l J) (RepresentationLines (stdRep L (Fin m))) :=
  familyRestrictSubgroup (NormFunctor.levelArithmeticSubgroup l J) (InvariantSubspaceFamily.prop (stdRep L (Fin m))).spanDownwardFamily
include hS0 hc in
theorem hasGeo_geometricDatumAtLevel [IsCMField L] (hG : GeneralLinearGeometricData) (hS : GeometricDatumSLevel) (hm0 : 0 < m) {S : Finset (Pl L)} (hJ : NormFunctor.IsHyperspecialOutsideLevel l J S)
    (hi : ∀ g, e (e g) = e g) (hm : ∀ g h, e h = 1 → e g * h = h * e g) :
    HasGeo (NormFunctor.arithmeticSubgroupEmbedding l J) (NormFunctor.levelAwayFromPrime l J) (geometricDatumAtLevel L m l J) (Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1) :=
  hS _ _ _ _ (rationalToAdelicGL₅ L m) (prodGL J) (NormFunctor.levelAwayFromPrime l J) (NormFunctor.levelArithmeticSubgroup l J) e _ (geometricDatumAtLevel L m l J) _ id (sPart hS0 hc hi hm)
    Function.bijective_id (fun γ y => rfl) (fun A => by simp [geometricDatumAtLevel, familyRestrictSubgroup])
    (hG L m (prodGL J) hm0 (lev_prod hJ.lev) hJ.neat)
end geom
section hecke
open ArithmeticGroupCohomology (Level)
variable {S S' 𝒢 : Type} [CommRing S] [CommRing S'] [Group 𝒢]
theorem mapRingHom_mem_triv_ideal (φ : S →+* S') (K : Subgroup 𝒢) {x : MonoidAlgebra S 𝒢} (hx : x ∈ (Level.triv S K).ideal) :
    MonoidAlgebra.mapRingHom 𝒢 φ x ∈ (Level.triv S' K).ideal := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    refine Ideal.subset_span ⟨k, ?_⟩
    simp [MonoidAlgebra.mapRingHom_single, Level.triv]
    exact (map_one φ).symm
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx
theorem mapH (φ : S →+* S') (K : Subgroup 𝒢) {h : MonoidAlgebra S 𝒢} (hh : h ∈ (Level.triv S K).hecke) :
    MonoidAlgebra.mapRingHom 𝒢 φ h ∈ (Level.triv S' K).hecke := by
  have hh' : ∀ x ∈ (Level.triv S K).ideal, x * h ∈ (Level.triv S K).ideal := hh
  show ∀ x ∈ (Level.triv S' K).ideal, x * MonoidAlgebra.mapRingHom 𝒢 φ h ∈ (Level.triv S' K).ideal
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have := mapRingHom_mem_triv_ideal φ K (hh' _ (Ideal.subset_span ⟨k, rfl⟩))
    rw [map_mul] at this
    convert this using 2
    simp [MonoidAlgebra.mapRingHom_single, Level.triv]
    exact (map_one φ).symm
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hx
theorem mapRingHom_opS (φ : S →+* S') (X : Multiset 𝒢) : MonoidAlgebra.mapRingHom 𝒢 φ (NormFunctor.opS S X) = NormFunctor.opS S' X := by
  simp [NormFunctor.opS, map_multiset_sum, Multiset.map_map, Function.comp_def, MonoidAlgebra.mapRingHom_single]
theorem ideal_le_hecke (L : Level S 𝒢) {x : MonoidAlgebra S 𝒢} (hx : x ∈ L.ideal) : x ∈ L.hecke :=
  fun y _ => Ideal.mul_mem_left _ _ hx
theorem mul_mod (L : Level S 𝒢) {x x' y y' : MonoidAlgebra S 𝒢} (hx : x - x' ∈ L.ideal) (hy : y - y' ∈ L.ideal)
    (hy' : y ∈ L.hecke) : x * y - x' * y' ∈ L.ideal := by
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by noncomm_ring
  rw [e]; exact add_mem (hy' _ hx) (Ideal.mul_mem_left _ _ hy)
theorem comm_mod (L : Level S 𝒢) {T : Type} [CommRing T] [Algebra S T] (a : L.Act T) (s t : T) :
    a.op s * a.op t - a.op t * a.op s ∈ L.ideal := by
  have h1 := a.mul s t
  have h2 := a.mul t s
  rw [mul_comm t s] at h2
  have := sub_mem h2 h1
  convert this using 1; abel
variable {I : Type} {K : Subgroup 𝒢}
theorem opS_mem_hecke (a : (Level.triv S K).Act (MvPolynomial I S)) {X : I → Multiset 𝒢} (hs : NormFunctor.IsSys a X) (i : I) :
    NormFunctor.opS S (X i) ∈ (Level.triv S K).hecke := by
  have := sub_mem (a.mem (MvPolynomial.X i)) (ideal_le_hecke _ (hs i))
  simpa using this
theorem opS_commutator_mem_ideal (a : (Level.triv S K).Act (MvPolynomial I S)) {X : I → Multiset 𝒢} (hs : NormFunctor.IsSys a X) (i j : I) :
    NormFunctor.opS S (X i) * NormFunctor.opS S (X j) - NormFunctor.opS S (X j) * NormFunctor.opS S (X i) ∈ (Level.triv S K).ideal := by
  have hi : NormFunctor.opS S (X i) - a.op (MvPolynomial.X i) ∈ (Level.triv S K).ideal := by
    rw [← neg_sub]; exact neg_mem (hs i)
  have hj : NormFunctor.opS S (X j) - a.op (MvPolynomial.X j) ∈ (Level.triv S K).ideal := by
    rw [← neg_sub]; exact neg_mem (hs j)
  have e1 := mul_mod _ hi hj (opS_mem_hecke a hs j)
  have e2 := mul_mod _ hj hi (opS_mem_hecke a hs i)
  have e3 := comm_mod _ a (MvPolynomial.X i) (MvPolynomial.X j)
  have := add_mem (sub_mem e1 e2) e3
  convert this using 1; abel
theorem exists_act_baseChange (φ : S →+* S') (a : (Level.triv S K).Act (MvPolynomial I S)) {X : I → Multiset 𝒢} (hs : NormFunctor.IsSys a X) :
    ∃ a' : (Level.triv S' K).Act (MvPolynomial I S'), ∀ i, a'.op (MvPolynomial.X i) = NormFunctor.opS S' (X i) := by
  obtain ⟨a', -, h⟩ := (ArithmeticGroupCohomology.actMk S' 𝒢 I (Level.triv S' K)).1 (fun i => NormFunctor.opS S' (X i))
    (fun i => by rw [← mapRingHom_opS φ]; exact mapH φ K (opS_mem_hecke a hs i))
    (fun i j => by
      rw [← mapRingHom_opS φ, ← mapRingHom_opS φ, ← map_mul, ← map_mul, ← map_sub]; exact mapRingHom_mem_triv_ideal φ K (opS_commutator_mem_ideal a hs i j))
  exact ⟨a', h⟩
theorem mem_of_mem_opS_support (X : Multiset 𝒢) : ∀ g ∈ (NormFunctor.opS S X).coeff.support, g ∈ X := by
  classical
  induction X using Multiset.induction_on with
  | empty => simp [NormFunctor.opS]
  | cons b X ih =>
    intro g hg
    have e : NormFunctor.opS S (b ::ₘ X) = MonoidAlgebra.single b 1 + NormFunctor.opS S X := by simp [NormFunctor.opS]
    rw [e, MonoidAlgebra.coeff_add] at hg
    rcases Finset.mem_union.1 (Finsupp.support_add hg) with h | h
    · rw [MonoidAlgebra.coeff_single] at h
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]; exact Multiset.mem_cons_self _ _
    · exact Multiset.mem_cons_of_mem (ih g h)
theorem two_levels (L L' : Level S 𝒢) (a : L.Act (MvPolynomial I S)) (a' : L'.Act (MvPolynomial I S))
    (X : I → Multiset 𝒢) (ha : ∀ i, a.op (MvPolynomial.X i) - NormFunctor.opS S (X i) ∈ L.ideal)
    (ha' : ∀ i, a'.op (MvPolynomial.X i) - NormFunctor.opS S (X i) ∈ L'.ideal) (H : Submonoid 𝒢) (hX : ∀ i, ∀ g ∈ X i, g ∈ H)
    (t : MvPolynomial I S) :
    ∃ x : MonoidAlgebra S 𝒢, (∀ g ∈ x.coeff.support, g ∈ H) ∧ a.op t - x ∈ L.ideal ∧ a'.op t - x ∈ L'.ideal := by
  classical
  induction t using MvPolynomial.induction_on with
  | C c =>
    refine ⟨algebraMap S _ c, fun g hg => ?_, ?_, ?_⟩
    · rw [MonoidAlgebra.coe_algebraMap, Function.comp_apply, MonoidAlgebra.coeff_single] at hg
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hg)]; exact H.one_mem
    · have := a.alg c; rwa [MvPolynomial.algebraMap_eq] at this
    · have := a'.alg c; rwa [MvPolynomial.algebraMap_eq] at this
  | add p q hp hq =>
    obtain ⟨x, hx1, hx2, hx3⟩ := hp
    obtain ⟨y, hy1, hy2, hy3⟩ := hq
    refine ⟨x + y, fun g hg => ?_, ?_, ?_⟩
    · rw [MonoidAlgebra.coeff_add] at hg
      rcases Finset.mem_union.1 (Finsupp.support_add hg) with h | h
      exacts [hx1 g h, hy1 g h]
    · have := add_mem (add_mem (a.add p q) hx2) hy2
      convert this using 1; abel
    · have := add_mem (add_mem (a'.add p q) hx3) hy3
      convert this using 1; abel
  | mul_X p i hp =>
    obtain ⟨x, hx1, hx2, hx3⟩ := hp
    refine ⟨x * NormFunctor.opS S (X i), fun g hg => ?_, ?_, ?_⟩
    · obtain ⟨g₁, h₁, g₂, h₂, rfl⟩ := Finset.mem_mul.1 (MonoidAlgebra.support_coeff_mul_subset _ _ hg)
      exact H.mul_mem (hx1 g₁ h₁) (hX i g₂ (mem_of_mem_opS_support _ g₂ h₂))
    · have := add_mem (a.mul p (MvPolynomial.X i)) (mul_mod L hx2 (ha i) (a.mem _))
      convert this using 1; abel
    · have := add_mem (a'.mul p (MvPolynomial.X i)) (mul_mod L' hx3 (ha' i) (a'.mem _))
      convert this using 1; abel
end hecke
end ProjectionToPlacesOverL
end IntegralDuality
end
end
section
open CharactersWithLocalConditions LocalLiftingRing
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLq GLa rationalToAdelicGL₅ prodGL)
open AutomorphicCohomology (coefficientModule coefficientCohomology)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace ComplexBaseChangeIso
variable {L : Fld} [NumberField L] {m l : ℕ} [Fact l.Prime] {J : NormFunctor.LvJ L m} {S : Finset (Pl L)} {E : Cf l} {d : ℕ}
  [Algebra (OE E) ℂ]
theorem opsS_mem_mker {S0 : Finset (Pl L)} (hS0 : ∀ w, w ∈ S0 ↔ w ∈ UnitaryTraceFormula.ovP L l) {e : GLa L m →* GLa L m}
    (hc : ∀ g w, ArithmeticGroupCohomology.localComponentGL w (e g) = if w ∈ S0 then ArithmeticGroupCohomology.localComponentGL w g else 1) (hJ : NormFunctor.IsHyperspecialOutsideLevel l J S) :
    ∀ i, ∀ g ∈ NormFunctor.sphericalHeckeMultiset m S i, g ∈ MonoidHom.mker e := by
  classical
  rintro ⟨⟨w, hw⟩, k⟩ g hg
  simp only [NormFunctor.sphericalHeckeMultiset, NormFunctor.sphX] at hg
  split_ifs at hg with hfin
  · obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hg
    exact ProjectionToPlacesOverL.e_loc hS0 hc (fun h => hw (hJ.ell w h)) _
  · simp at hg
theorem isoC (hP : PartGL) (hSh : ShP) (ι : AutomorphyLiftingStatement.Ql l ≃+* ℂ) (hφ : ∀ o, algebraMap (OE E) ℂ o = IntegerRingTorsionBound.integersToComplex₂ ι o)
    {W : NormFunctor.levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)} {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρC : Representation ℂ (GLq L m) V} (aC : (Level.triv ℂ (prodGL J)).Act (MvPolynomial (NormFunctor.IxS m S) ℂ))
    (aℂ : (Level.triv ℂ (NormFunctor.levelAwayFromPrime l J)).Act (MvPolynomial (NormFunctor.IxS m S) ℂ)) (j : ℕ) (hJ : NormFunctor.IsHyperspecialOutsideLevel l J S)
    (hLat : NormFunctor.LatOf ι ρC W) (hsC : NormFunctor.IsSys aC (NormFunctor.sphericalHeckeMultiset m S))
    (haℂ : ∀ i, aℂ.op (MvPolynomial.X i) = NormFunctor.opS ℂ (NormFunctor.sphericalHeckeMultiset m S i)) :
    Nonempty (coefficientCohomology aC ρC (rationalToAdelicGL₅ L m) j ≃ₗ[MvPolynomial (NormFunctor.IxS m S) ℂ]
      coefficientCohomology aℂ (NormFunctor.latticeRepBaseChange (CoefficientCohomologyEigenclass.matrixRepBaseChange₂ (Λ' := ℂ) d W) ℂ) (NormFunctor.arithmeticSubgroupEmbedding l J) j) := by
  obtain ⟨S0, hS0⟩ := ProjectionToPlacesOverL.ovFin l J hJ
  obtain ⟨e, hc, hi, hm, hK⟩ := hP L m S0
  have hsp := ProjectionToPlacesOverL.sPart (J := J) hS0 hc hi hm
  have hX := opsS_mem_mker hS0 hc hJ
  have hops : ∀ t, ∃ x : MonoidAlgebra ℂ (GLa L m), (∀ g ∈ x.coeff.support, e g = 1) ∧
      aC.op t - x ∈ (Level.triv ℂ (prodGL J)).ideal ∧ aℂ.op t - x ∈ (Level.triv ℂ (NormFunctor.levelAwayFromPrime l J)).ideal := fun t => by
    obtain ⟨x, h1, h2, h3⟩ := ProjectionToPlacesOverL.two_levels _ _ aC aℂ (NormFunctor.sphericalHeckeMultiset m S) hsC
      (fun i => by rw [haℂ i, sub_self]; exact zero_mem _) (MonoidHom.mker e) hX t
    exact ⟨x, fun g hg => h1 g hg, h2, h3⟩
  obtain ⟨φ⟩ := hSh ℂ (MvPolynomial (NormFunctor.IxS m S) ℂ) (GLq L m) (GLa L m) V (rationalToAdelicGL₅ L m) (Level.triv ℂ (prodGL J))
    (Level.triv ℂ (NormFunctor.levelAwayFromPrime l J)) (NormFunctor.levelArithmeticSubgroup l J) e aC aℂ ρC (ρC.comp (NormFunctor.levelArithmeticSubgroup l J).subtype) hsp
    (hK _ (ProjectionToPlacesOverL.lev_prod hJ.lev)) (fun k h => rfl) (fun γ v h => by
      show ρC γ v = (1 : ℂˣ)⁻¹ • ρC γ v; simp) hops j
  obtain ⟨eL, heL⟩ := hLat
  refine ⟨φ.trans (CoefficientCohomologyEigenclass.cohIso aℂ _ (ρC.comp (NormFunctor.levelArithmeticSubgroup l J).subtype) (NormFunctor.latticeRepBaseChange (CoefficientCohomologyEigenclass.matrixRepBaseChange₂ (Λ' := ℂ) d W) ℂ) eL
    (fun γ v => ?_) j)⟩
  show eL (ρC γ v) = _
  rw [heL γ v]
  simp only [NormFunctor.latticeRepBaseChange, CoefficientCohomologyEigenclass.matrixRepBaseChange₂, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_restrictScalars,
    Matrix.toLin'_apply, MonoidHom.coe_comp, Function.comp_apply, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_coe, RingHom.mapMatrix_apply, Matrix.map_map]
  congr 2
  funext o
  simp [hφ, IntegerRingTorsionBound.integersToComplex₂]
theorem exists_cohomology_baseChange_complex (hB : BaseCh) {n : ℕ} (fd : FiniteDimensional ℚ_[l] E) (ι : AutomorphyLiftingStatement.Ql l ≃+* ℂ)
    (hφ : ∀ o, algebraMap (OE E) ℂ o = IntegerRingTorsionBound.integersToComplex₂ ι o) (W : NormFunctor.levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E))
    (a₀ : (Level.triv (OE E) (NormFunctor.levelAwayFromPrime l J)).Act (MvPolynomial (NormFunctor.IxS m S) (OE E)))
    (aℂ : (Level.triv ℂ (NormFunctor.levelAwayFromPrime l J)).Act (MvPolynomial (NormFunctor.IxS m S) ℂ)) (j : ℕ) (hs₀ : NormFunctor.IsSys a₀ (NormFunctor.sphericalHeckeMultiset m S))
    (haℂ : ∀ i, aℂ.op (MvPolynomial.X i) = NormFunctor.opS ℂ (NormFunctor.sphericalHeckeMultiset m S i))
    (hgeo : HasGeo (NormFunctor.arithmeticSubgroupEmbedding l J) (NormFunctor.levelAwayFromPrime l J) (ProjectionToPlacesOverL.geometricDatumAtLevel L m l J) n) :
    ∃ β : coefficientCohomology a₀ (NormFunctor.latticeRepBaseChange W (OE E)) (NormFunctor.arithmeticSubgroupEmbedding l J) j →+ coefficientCohomology aℂ (NormFunctor.latticeRepBaseChange (CoefficientCohomologyEigenclass.matrixRepBaseChange₂ (Λ' := ℂ) d W) ℂ) (NormFunctor.arithmeticSubgroupEmbedding l J) j,
      (∀ (f : MvPolynomial (NormFunctor.IxS m S) (OE E)) x, β (f • x) = MvPolynomial.map (algebraMap (OE E) ℂ) f • β x) ∧
      (∀ y, ∃ (k : ℕ) (c : Fin k → ℂ) (x : Fin k → coefficientCohomology a₀ (NormFunctor.latticeRepBaseChange W (OE E)) (NormFunctor.arithmeticSubgroupEmbedding l J) j),
        y = ∑ i, algebraMap ℂ (MvPolynomial (NormFunctor.IxS m S) ℂ) (c i) • β (x i)) ∧
      ∀ (k : ℕ) (c : Fin k → ℂ) (x : Fin k → coefficientCohomology a₀ (NormFunctor.latticeRepBaseChange W (OE E)) (NormFunctor.arithmeticSubgroupEmbedding l J) j),
        ∑ i, algebraMap ℂ (MvPolynomial (NormFunctor.IxS m S) ℂ) (c i) • β (x i) = 0 →
        ∃ (m' : ℕ) (A : Fin k → Fin m' → OE E) (d' : Fin m' → ℂ),
          (∀ i, c i = ∑ l, algebraMap (OE E) ℂ (A i l) * d' l) ∧
          ∀ l, ∑ i, algebraMap (OE E) (MvPolynomial (NormFunctor.IxS m S) (OE E)) (A i l) • x i = 0 := by
  obtain ⟨β, hInd, hsemi⟩ := CoefficientCohomologyEigenclass.beta a₀ aℂ d hs₀ haℂ (NormFunctor.arithmeticSubgroupEmbedding l J) W j
  have hfi : (Level.triv (OE E) (NormFunctor.levelAwayFromPrime l J)).χ = 1 := rfl
  have := hB (OE E) _ _ _ (Fin d → OE E) _ (Level.triv (OE E) (NormFunctor.levelAwayFromPrime l J)) a₀ (NormFunctor.latticeRepBaseChange W (OE E)) (NormFunctor.arithmeticSubgroupEmbedding l J)
    (ProjectionToPlacesOverL.geometricDatumAtLevel L m l J) n hgeo hfi ℂ (MvPolynomial (NormFunctor.IxS m S) ℂ) (Fin d → ℂ) (Level.triv ℂ (NormFunctor.levelAwayFromPrime l J)) aℂ
    (NormFunctor.latticeRepBaseChange (CoefficientCohomologyEigenclass.matrixRepBaseChange₂ (Λ' := ℂ) d W) ℂ) (IntegerRingTorsionBound.uMap (OE E) ℂ d) j β (IntegerRingTorsionBound.flatC fd ι hφ)
    (IntegerRingTorsionBound.uMap_base _ _ d) inferInstance inferInstance rfl (fun k h h' => by
      show ((1 : ℂˣ) : ℂ) = algebraMap (OE E) ℂ ((1 : (OE E)ˣ) : OE E); simp)
    (fun γ v => (CoefficientCohomologyEigenclass.u_eqv d W γ v).symm) hInd
  exact ⟨β, hsemi, this.1, this.2⟩
end ComplexBaseChangeIso
theorem topC_of (hG : GeneralLinearGeometricData) (hP : PartGL) (hS : GeometricDatumSLevel) (hF : FinTop) (hB : BaseCh) (hSh : ShP) (hV : CohomologySeparatedness)
    (hC : ValuationNoetherianCoherent) (hPs : ValuationAdicallyClosedSubmodules) : NormFunctor.TorsionSystemsToEigenclasses := by
  intro L _ _ m l _ ι hm J S E d W V _ _ ρC a₀ aC θ j hJ fd hLat hs₀ hsC
  obtain ⟨hn, ϖ, hmax, hϖ0, hlam⟩ := IntegerRingTorsionBound.facts fd
  letI : Algebra (OE E) ℂ := (IntegerRingTorsionBound.integersToComplex₂ ι).toAlgebra
  have hφ : ∀ o, algebraMap (OE E) ℂ o = IntegerRingTorsionBound.integersToComplex₂ ι o := fun o => rfl
  have hCoh : Coh (OE E) := hC.2 _
  have hPsep : FGSubmodulesAdicallyClosed (OE E) ϖ := hPs.2 _ ϖ (hmax ▸ Ideal.mem_span_singleton_self ϖ)
  have htf : ∀ v : Fin d → OE E, ϖ • v = 0 → v = 0 := fun v hv => funext fun i => by
    have := congrFun hv i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_left hϖ0
  obtain ⟨S0, hS0⟩ := ProjectionToPlacesOverL.ovFin l J hJ
  obtain ⟨e, hc, hi, hmm, -⟩ := hP L m S0
  have hgeo := ProjectionToPlacesOverL.hasGeo_geometricDatumAtLevel hS0 hc hG hS hm hJ hi hmm
  have hfi : (Level.triv (OE E) (NormFunctor.levelAwayFromPrime l J)).χ = 1 := rfl
  have hfin : ∀ j', Module.Finite (OE E) (RestrictScalars (OE E) (MvPolynomial (NormFunctor.IxS m S) (OE E))
      (coefficientCohomology a₀ (NormFunctor.latticeRepBaseChange W (OE E)) (NormFunctor.arithmeticSubgroupEmbedding l J) j')) := fun j' =>
    ((hF (OE E) _ _ _ (Fin d → OE E) _ (Level.triv (OE E) (NormFunctor.levelAwayFromPrime l J)) a₀ (NormFunctor.latticeRepBaseChange W (OE E)) (NormFunctor.arithmeticSubgroupEmbedding l J)
      (ProjectionToPlacesOverL.geometricDatumAtLevel L m l J) _ hgeo hfi j').2.2 hCoh inferInstance inferInstance).1
  obtain ⟨aℂ, haℂ⟩ := ProjectionToPlacesOverL.exists_act_baseChange (algebraMap (OE E) ℂ) a₀ hs₀
  obtain ⟨Φ⟩ := ComplexBaseChangeIso.isoC hP hSh ι hφ aC aℂ j hJ hLat hsC haℂ
  obtain ⟨β, hsemi, hspan, heq⟩ := ComplexBaseChangeIso.exists_cohomology_baseChange_complex hB fd ι hφ W a₀ aℂ j hs₀ haℂ hgeo
  have hTrm : ∀ (k : ℕ) (f : MvPolynomial (NormFunctor.IxS m S) (OE E)),
      (∀ y : coefficientCohomology a₀ (PrimePowerCoefficientShortExact.powQuotientRepresentation (NormFunctor.latticeRepBaseChange W (OE E)) ϖ k) (NormFunctor.arithmeticSubgroupEmbedding l J) j, f • y = 0) ↔
        NormFunctor.AnnihilatesLatticeCohomology a₀ (NormFunctor.arithmeticSubgroupEmbedding l J) W (NormFunctor.IntegersModMaximalPow E k) j f := fun k f =>
    CoefficientCohomologyEigenclass.kills_iff (CoefficientCohomologyEigenclass.cohIso a₀ (NormFunctor.arithmeticSubgroupEmbedding l J) _ _ (CoefficientCohomologyEigenclass.quotientUniformizerPowEquiv hmax hlam k)
      (CoefficientCohomologyEigenclass.quotientUniformizerPowEquiv_equivariant hmax hlam k W) j) f
  constructor
  · intro hL
    obtain ⟨N1, hN1⟩ := IntegerRingTorsionBound.tors_bound (hfin (j + 1)) ϖ
    have hθ : ∀ f : MvPolynomial (NormFunctor.IxS m S) (OE E),
        (∀ y : coefficientCohomology a₀ (NormFunctor.latticeRepBaseChange W (OE E)) (NormFunctor.arithmeticSubgroupEmbedding l J) j, f • y = 0) → MvPolynomial.aeval θ f = 0 := by
      intro f hf
      have h1 := hL (f * algebraMap (OE E) _ (ϖ ^ N1)) fun k => (hTrm k _).1 fun y =>
        CoefficientCohomologyEigenclass.kill_quot a₀ (NormFunctor.latticeRepBaseChange W (OE E)) (NormFunctor.arithmeticSubgroupEmbedding l J) ϖ k htf j f hf N1 (fun y hy => hN1 y k hy) y
      rw [map_mul, AlgHom.commutes] at h1
      refine (mul_eq_zero.1 h1).resolve_right ?_
      rw [map_pow]
      exact pow_ne_zero _ fun h => hϖ0 (Subtype.ext h)
    obtain ⟨N0, hN0⟩ := IntegerRingTorsionBound.tors_bound (hfin j) (l : OE E)
    have hcr := IntegerRingTorsionBound.aeval_complex_eq_zero_of_smul_eq_zero ι hφ β heq N0 hN0 hsemi θ hθ
    letI : Module ℂ (coefficientCohomology aℂ (NormFunctor.latticeRepBaseChange (CoefficientCohomologyEigenclass.matrixRepBaseChange₂ (Λ' := ℂ) d W) ℂ) (NormFunctor.arithmeticSubgroupEmbedding l J) j) :=
      Module.compHom _ (algebraMap ℂ (MvPolynomial (NormFunctor.IxS m S) ℂ))
    haveI : IsScalarTower ℂ (MvPolynomial (NormFunctor.IxS m S) ℂ)
        (coefficientCohomology aℂ (NormFunctor.latticeRepBaseChange (CoefficientCohomologyEigenclass.matrixRepBaseChange₂ (Λ' := ℂ) d W) ℂ) (NormFunctor.arithmeticSubgroupEmbedding l J) j) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    haveI := IntegerRingTorsionBound.module_finite_complex_of_baseChange β hsemi hspan (hfin j)
    obtain ⟨z, hz0, hz⟩ := CoefficientCohomologyEigenclass.eigen (MvPolynomial.aeval fun i => ι (θ i)) fun t ht => hcr t fun x => ht _
    refine ⟨Φ.symm z, fun h => hz0 (by simpa using congrArg Φ h), fun i => ?_⟩
    rw [← LinearEquiv.map_smul, ← LinearEquiv.map_smul, hz]
    congr 1
    rw [MvPolynomial.aeval_X]
    show algebraMap ℂ (MvPolynomial (NormFunctor.IxS m S) ℂ) (ι (θ i)) • z = _
    rw [MvPolynomial.algebraMap_eq]
  · rintro ⟨x, hx0, hxe⟩ f hf
    have hq : ∀ k, ∀ y : coefficientCohomology a₀ (PrimePowerCoefficientShortExact.powQuotientRepresentation (NormFunctor.latticeRepBaseChange W (OE E)) ϖ k) (NormFunctor.arithmeticSubgroupEmbedding l J) j, f • y = 0 := fun k =>
      (hTrm k f).2 (hf k)
    have hk : ∀ (k : ℕ) (ρk : Representation (OE E) (NormFunctor.levelArithmeticSubgroup l J)
        ((Fin d → OE E) ⧸ ((Ideal.span {ϖ ^ k} : Ideal (OE E)) • ⊤ : Submodule (OE E) (Fin d → OE E)))),
        (∀ γ v, ρk γ (Submodule.Quotient.mk v) = Submodule.Quotient.mk (NormFunctor.latticeRepBaseChange W (OE E) γ v)) →
        Kills (Ideal.span {f}) (coefficientCohomology a₀ ρk (NormFunctor.arithmeticSubgroupEmbedding l J) j) := by
      intro k ρk hρk
      have e : ρk = PrimePowerCoefficientShortExact.powQuotientRepresentation (NormFunctor.latticeRepBaseChange W (OE E)) ϖ k := MonoidHom.ext fun γ => LinearMap.ext fun v => by
        obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ v
        exact hρk γ w
      subst e
      intro t ht y
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ht
      rw [mul_smul, hq k y, smul_zero]
    have hH : ∀ y : coefficientCohomology a₀ (NormFunctor.latticeRepBaseChange W (OE E)) (NormFunctor.arithmeticSubgroupEmbedding l J) j, f • y = 0 := fun y =>
      hV (OE E) _ _ _ (Fin d → OE E) _ (NormFunctor.levelAwayFromPrime l J) a₀ (NormFunctor.latticeRepBaseChange W (OE E)) (NormFunctor.arithmeticSubgroupEmbedding l J) (ProjectionToPlacesOverL.geometricDatumAtLevel L m l J) _ ϖ
        (Ideal.span {f}) j hgeo inferInstance inferInstance hPsep hCoh htf hk f (Ideal.mem_span_singleton_self f) y
    have hVc : ∀ y : coefficientCohomology aℂ (NormFunctor.latticeRepBaseChange (CoefficientCohomologyEigenclass.matrixRepBaseChange₂ (Λ' := ℂ) d W) ℂ) (NormFunctor.arithmeticSubgroupEmbedding l J) j,
        MvPolynomial.map (algebraMap (OE E) ℂ) f • y = 0 := by
      intro y
      obtain ⟨k', c, xs, rfl⟩ := hspan y
      rw [Finset.smul_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [smul_comm, ← hsemi, hH, map_zero, smul_zero]
    have hz0 : Φ x ≠ 0 := fun h => hx0 (Φ.injective (h.trans Φ.map_zero.symm))
    have hze : ∀ i, (MvPolynomial.X i : MvPolynomial (NormFunctor.IxS m S) ℂ) • Φ x =
        (MvPolynomial.C (ι (θ i)) : MvPolynomial (NormFunctor.IxS m S) ℂ) • Φ x := fun i => by
      rw [← LinearEquiv.map_smul, hxe i, LinearEquiv.map_smul]
    have h1 := IntegerRingTorsionBound.eig_ext (fun i => ι (θ i)) (Φ x) hze (MvPolynomial.map (algebraMap (OE E) ℂ) f)
    rw [hVc, IntegerRingTorsionBound.aeval_map ι hφ θ f] at h1
    by_contra hne
    have hne' : ι (MvPolynomial.aeval θ f) ≠ 0 := (map_ne_zero ι).2 hne
    apply hz0
    calc Φ x = (MvPolynomial.C (ι (MvPolynomial.aeval θ f))⁻¹ * MvPolynomial.C (ι (MvPolynomial.aeval θ f)) :
          MvPolynomial (NormFunctor.IxS m S) ℂ) • Φ x := by rw [← map_mul, inv_mul_cancel₀ hne', map_one, one_smul]
      _ = 0 := by rw [mul_smul, ← h1, smul_zero]
end IntegralDuality
end
end
