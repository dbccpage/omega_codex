import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.CongruenceGeometricDatum
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AllWeights.RingComparison
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.ResidualCohomologyFinite
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.ComplexBaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.ChainComplexComparison
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.PerfectPairingCharacterModule
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.GeometricDatumPullback
open NumberField CharactersWithLocalConditions
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅ localComponentGL prodGL localToAdelicGL IsLev)
open LocalLiftingRing (Cf OE)
open FramedDeformation (TaylorWilesPrimes)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality.SphericalCentralCoset
open scoped Classical
variable {L : Fld} [NumberField L] {m : ℕ}

theorem sphericalElement_central (v : Pl L) (g : GL (Fin m) (Fv L v)) : UnitaryTraceFormula.tk v m m * g = g * UnitaryTraceFormula.tk v m m := by
  ext i j
  simp [UnitaryTraceFormula.tk, SymplecticTransfer.tμ, SymplecticTransfer.dg, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

theorem orbit_eq (v : Pl L) : MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup v (Fin m)) ((UnitaryTraceFormula.tk v m m : GL (Fin m) (Fv L v)) : _ ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin m)) =
    {((UnitaryTraceFormula.tk v m m : GL (Fin m) (Fv L v)) : _ ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin m))} := by
  ext q
  constructor
  · rintro ⟨k, rfl⟩
    rw [Set.mem_singleton_iff]
    change (((k : GL (Fin m) (Fv L v)) * UnitaryTraceFormula.tk v m m : GL (Fin m) (Fv L v)) : _ ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin m)) = _
    rw [← sphericalElement_central, QuotientGroup.eq]
    simp [k.2]
  · rintro rfl
    exact MulAction.mem_orbit_self _

theorem sphX_eq_singleton (v : Pl L) : ∃ k₀ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin m), NormFunctor.sphX m v m = {localToAdelicGL v (UnitaryTraceFormula.tk v m m * k₀)} := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (SymplecticTransfer.IntegralGLSubgroup v (Fin m)) (UnitaryTraceFormula.tk v m m)
  refine ⟨k, k.2, ?_⟩
  have hf : (MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup v (Fin m)) ((UnitaryTraceFormula.tk v m m : GL (Fin m) (Fv L v)) : _ ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin m))).Finite := by
    rw [orbit_eq]; exact Set.finite_singleton _
  unfold NormFunctor.sphX
  rw [dif_pos hf]
  have : hf.toFinset = {((UnitaryTraceFormula.tk v m m : GL (Fin m) (Fv L v)) : _ ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin m))} := by
    ext q; simp [orbit_eq]
  rw [this, Finset.singleton_val, Multiset.map_singleton, hk]

theorem loc_central (v : Pl L) (g : GLa L m) :
    localToAdelicGL v (UnitaryTraceFormula.tk v m m) * g = g * localToAdelicGL v (UnitaryTraceFormula.tk v m m) :=
  ProjectionToPlacesOverL.gl_ext fun w => by
    rw [map_mul, map_mul]
    by_cases hw : w = v
    · subst hw; rw [ProjectionToPlacesOverL.cmp_loc, sphericalElement_central]
    · rw [ProjectionToPlacesOverL.cmp_loc_ne hw, one_mul, mul_one]

theorem spherical_operator_eq_central_translation [IsCMField L] {l : ℕ} [Fact l.Prime] {E : Cf l} {J : NormFunctor.LvJ L m} {S : Finset (Pl L)} {q n : ℕ}
    (Y : WeightedShifting.TaylorWilesLevelData₂ E J S q n) {Q : TaylorWilesPrimes q} {E₀ : Fld} (hm : 0 < m) (hJ : NormFunctor.IsHyperspecialOutsideLevel l J S) (hT : NormFunctor.TwOf Y Q (NormFunctor.placesOverSplitPrimes E₀ L))
    (a : Y.I) {N : Type} [AddCommGroup N] [Module (OE E) N] (f : ArithmeticGroupCohomology.Fn Y.a₁ N) (x : GLa L m) :
    (WeightedShifting.tY Y (Y.inj a).1.1 m • f).val x = f.val (x * localToAdelicGL (Y.inj a).1.1 (UnitaryTraceFormula.tk (Y.inj a).1.1 m m)) := by
  have hr := (hT.rng (Y.inj a)).1 ⟨a, rfl⟩
  have hex : ∃ a' : Y.I, (Y.inj a').1.1 = (Y.inj a).1.1 ∧ (Y.inj a').2.val + 1 = m := by
    obtain ⟨a', ha'⟩ := (hT.rng ((Y.inj a).1, ⟨m - 1, by omega⟩)).2 hr
    exact ⟨a', by rw [ha'], by rw [ha']; simp only; omega⟩
  have hD : WeightedShifting.tY Y (Y.inj a).1.1 m = MvPolynomial.X (Sum.inl hex.choose) := by
    unfold WeightedShifting.tY; rw [if_neg (by omega), dif_pos hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  obtain ⟨k₀, hk₀, hsph⟩ := sphX_eq_singleton (m := m) (Y.inj a).1.1
  have hsys := Y.sys₁ (Sum.inl hex.choose)
  have hop : NormFunctor.opS (OE E) (NormFunctor.sphX m (Y.inj hex.choose).1.1 ((Y.inj hex.choose).2.val + 1)) =
      MonoidAlgebra.single (localToAdelicGL (Y.inj a).1.1 (UnitaryTraceFormula.tk (Y.inj a).1.1 m m * k₀)) 1 := by
    rw [h1, h2, hsph]; simp [NormFunctor.opS]
  have hsys' : Y.a₁.op (MvPolynomial.X (Sum.inl hex.choose)) -
      MonoidAlgebra.single (localToAdelicGL (Y.inj a).1.1 (UnitaryTraceFormula.tk (Y.inj a).1.1 m m * k₀)) 1 ∈
      (ArithmeticGroupCohomology.Level.triv (OE E) (Y.D.lev (NormFunctor.IwahoriPowerSubgroupPi Y.w m (l ^ n)))).ideal := by
    rw [← hop]; exact hsys
  have hvS : (Y.inj a).1.1 ∉ S := (Y.inj a).1.2
  have hmem : localToAdelicGL (Y.inj a).1.1 k₀ ∈ Y.D.lev (NormFunctor.IwahoriPowerSubgroupPi Y.w m (l ^ n)) := by
    refine Subgroup.mem_inf.2 ⟨?_, Subgroup.mem_comap.2 ((Subgroup.mem_pi _).2 fun i _ => ?_)⟩
    · change _ ∈ prodGL (fun w => if w ∈ UnitaryTraceFormula.ovP L l then ⊤ else J w)
      rw [ProjectionToPlacesOverL.mem_prod]
      intro w
      by_cases hw : w = (Y.inj a).1.1
      · rw [hw, ProjectionToPlacesOverL.cmp_loc, if_neg (fun h => hvS (hJ.ell _ h)), hJ.off _ hvS]; exact hk₀
      · rw [ProjectionToPlacesOverL.cmp_loc_ne hw]; exact one_mem _
    · rw [hT.proj, ProjectionToPlacesOverL.cmp_loc_ne (hr.2 i).symm]; exact one_mem _
  rw [hD, ArithmeticGroupCohomology.Fn.smul_val]
  have hc := ArithmeticGroupCohomology.Level.Act.congr N hsys' f.2
  refine (congrFun hc x).trans ?_
  rw [ArithmeticGroupCohomology.transl_single, one_smul, map_mul, ← mul_assoc]
  exact (f.2 ⟨_, hmem⟩ _).trans (one_smul (OE E) _)


theorem finite_truncation₃ {l : ℕ} [Fact l.Prime] {E : Cf l} (fd : FiniteDimensional ℚ_[l] E) (b : ℕ) : Finite (NormFunctor.IntegersModPrimePow E b) := by
  obtain ⟨-, ϖ, hmax, -, hlam⟩ := IntegerRingTorsionBound.facts fd
  have hl0 : ((l : OE E) ^ b) ≠ 0 :=
    pow_ne_zero _ (fun h => LocalLiftingRing.l_ne (l := l) (by simpa using congrArg Subtype.val h))
  obtain ⟨k, hk⟩ := IntegerRingTorsionBound.dvd_pow fd hmax hl0
  have hle : DerivedPatching.maximalIdealExtension₂ E (OE E) ^ k ≤ Ideal.span {(l : OE E) ^ b} := by
    rw [IntegerRingTorsionBound.lam_pow hmax hlam, Ideal.span_singleton_le_span_singleton]; exact hk
  have := DerivedPatching.LiftingTheoremHelpers.fin_lam fd k
  exact Finite.of_surjective (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle)


theorem isOpen_iwahoriPowerSubgroup (v : Pl L) (M : ℕ) : IsOpen (NormFunctor.IwahoriPowerSubgroup v m M : Set (GL (Fin m) (Fv L v))) := by
  refine Subgroup.isOpen_mono (H₁ := SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin m) 1) ?_ TameTaylorWilesSystems.S1.isOpen_principalCongruenceGL_one
  intro g hg
  have hIw : g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v m := (TameTaylorWilesSystems.S1.principalCongruenceGL_one_le.trans (TameTaylorWilesSystems.UnitaryFormTowers.principalCongruence_le_parahoric le_rfl _)) hg
  refine ⟨hIw, Subgroup.subset_closure ⟨hIw, fun i => ⟨1, by simp, ?_⟩⟩⟩
  rw [one_pow]
  apply (TameTaylorWilesSystems.UnitaryFormTowers.norm_lt_one_iff_valued_lt_one₂ _).1
  have h := hg.1 i i
  have e : (g.val - 1) i i = g.val i i - 1 := by simp [Matrix.sub_apply, Matrix.one_apply_eq]
  rw [e, pow_one] at h
  exact h.trans_lt (inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ v))

def jK (J : NormFunctor.LvJ L m) {q : ℕ} (w : Fin q → Pl L) (M : ℕ) : NormFunctor.LvJ L m :=
  fun u => J u ⊓ (if u ∈ Set.range w then (NormFunctor.IwahoriPowerSubgroup u m M : Subgroup (GL (Fin m) (Fv L u))) else ⊤)

theorem isLev_jK {J : NormFunctor.LvJ L m} (hJ : IsLev J) {q : ℕ} (w : Fin q → Pl L) (M : ℕ) : IsLev (jK J w M) := by
  refine ⟨fun u => ⟨?_, inf_le_left.trans (hJ.1 u).2⟩, ?_⟩
  · rw [jK, Subgroup.coe_inf]
    refine (hJ.1 u).1.inter ?_
    split_ifs
    · exact isOpen_iwahoriPowerSubgroup u M
    · exact isOpen_univ
  · refine (hJ.2.union (Set.finite_range w)).subset fun u hu => ?_
    by_cases h : u ∈ Set.range w
    · exact Or.inr h
    · left; intro e; apply hu; simp only [jK, if_neg h, inf_top_eq]; exact e

section Y
variable [IsCMField L] {l : ℕ} [Fact l.Prime] {E : Cf l} {J : NormFunctor.LvJ L m} {S : Finset (Pl L)} {q n : ℕ}
  (Y : WeightedShifting.TaylorWilesLevelData₂ E J S q n) {Q : TaylorWilesPrimes q} {E₀ : Fld}

theorem taylorWiles_place_notMem_placesOver (hm : 0 < m) (hT : NormFunctor.TwOf Y Q (NormFunctor.placesOverSplitPrimes E₀ L)) (i : Fin q) : Y.w i ∉ UnitaryTraceFormula.ovP L l := by
  intro hi
  have hu : localToAdelicGL (Y.w i) (UnitaryTraceFormula.tk (Y.w i) m m)⁻¹ ∈ NormFunctor.levelAwayFromPrime l J := by
    change _ ∈ prodGL (fun w => if w ∈ UnitaryTraceFormula.ovP L l then ⊤ else J w)
    rw [ProjectionToPlacesOverL.mem_prod]
    intro w
    by_cases hw : w = Y.w i
    · rw [hw, if_pos hi]; exact Subgroup.mem_top _
    · rw [ProjectionToPlacesOverL.cmp_loc_ne hw]; exact one_mem _
  have h2 := (Subgroup.mem_pi _).1 (Y.D.pK _ hu) i trivial
  rw [hT.proj, ProjectionToPlacesOverL.cmp_loc] at h2
  have h3 : (UnitaryTraceFormula.tk (Y.w i) m m)⁻¹ ∈ SymplecticTransfer.IntegralGLSubgroup (Y.w i) (Fin m) := by rw [← TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃]; exact h2
  have h4 := (SymplecticTransfer.mem_integralGLSubgroup.1 h3).1 ⟨0, hm⟩ ⟨0, hm⟩
  simp [UnitaryTraceFormula.tk, SymplecticTransfer.tμ, SymplecticTransfer.dg] at h4
  rw [SymplecticTransfer.norm_unif, inv_inv] at h4
  exact absurd (SymplecticTransfer.one_lt_residueCard₇ (Y.w i)) (not_lt.2 h4)

theorem le_K (hm : 0 < m) (hT : NormFunctor.TwOf Y Q (NormFunctor.placesOverSplitPrimes E₀ L)) :
    NormFunctor.levelAwayFromPrime l (jK J Y.w (l ^ n)) ≤ Y.D.lev (NormFunctor.IwahoriPowerSubgroupPi Y.w m (l ^ n)) := by
  intro g hg
  change g ∈ prodGL _ at hg
  have hg' := ProjectionToPlacesOverL.mem_prod.1 hg
  refine Subgroup.mem_inf.2 ⟨?_, Subgroup.mem_comap.2 ((Subgroup.mem_pi _).2 fun i _ => ?_)⟩
  · change _ ∈ prodGL (fun w => if w ∈ UnitaryTraceFormula.ovP L l then ⊤ else J w)
    rw [ProjectionToPlacesOverL.mem_prod]
    intro u
    have := hg' u
    by_cases hu : u ∈ UnitaryTraceFormula.ovP L l
    · rw [if_pos hu]; exact Subgroup.mem_top _
    · rw [if_neg hu] at this ⊢; exact (Subgroup.mem_inf.1 this).1
  · rw [hT.proj]
    have := hg' (Y.w i)
    rw [if_neg (taylorWiles_place_notMem_placesOver Y hm hT i)] at this
    have h2 := (Subgroup.mem_inf.1 this).2
    rw [if_pos ⟨i, rfl⟩] at h2
    exact h2

theorem fin_coh (hm : 0 < m) (hJ : NormFunctor.IsHyperspecialOutsideLevel l J S) (hE : FiniteDimensional ℚ_[l] E) (hT : NormFunctor.TwOf Y Q (NormFunctor.placesOverSplitPrimes E₀ L))
    (d b : ℕ) (W : NormFunctor.levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (j : ℕ) :
    Finite (AutomorphicCohomology.coefficientCohomology Y.a₁ (NormFunctor.latticeRepBaseChange W (NormFunctor.IntegersModPrimePow E b)) (NormFunctor.arithmeticSubgroupEmbedding l J) j) ∧
      (Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1 < j → Subsingleton (AutomorphicCohomology.coefficientCohomology Y.a₁ (NormFunctor.latticeRepBaseChange W (NormFunctor.IntegersModPrimePow E b)) (NormFunctor.arithmeticSubgroupEmbedding l J) j)) := by
  have hK' : Y.D.lev (NormFunctor.IwahoriPowerSubgroupPi Y.w m (l ^ n)) ≤ NormFunctor.levelAwayFromPrime l J := inf_le_left
  obtain ⟨e, hc0, hi, hcm, -⟩ := IntegralDuality.partGL L m (S.filter (· ∈ UnitaryTraceFormula.ovP L l))
  have hc : ∀ g w, localComponentGL w (e g) = if w ∈ UnitaryTraceFormula.ovP L l then localComponentGL w g else 1 := by
    intro g w
    rw [hc0]
    by_cases hw : w ∈ UnitaryTraceFormula.ovP L l
    · rw [if_pos (Finset.mem_filter.2 ⟨hJ.ell w hw, hw⟩), if_pos hw]
    · rw [if_neg (fun h => hw (Finset.mem_filter.1 h).2), if_neg hw]
  have hgeo := IntegralDuality.generalLinear_geometricData L m (NeatLevelFiniteCohomology.projectionSplitLevel e hi hcm J (Y.D.lev (NormFunctor.IwahoriPowerSubgroupPi Y.w m (l ^ n)))) hm
    (NeatLevelFiniteCohomology.levGL_projectionSplitLevel e hc hJ.lev hK' (jK J Y.w (l ^ n)) (isLev_jK hJ.lev _ _) (le_K Y hm hT))
    (NeatLevelFiniteCohomology.neat_kernelLevel e hc hK' hJ.neat)
  have hgeo' := IntegralDuality.pullS_of IntegralDuality.geometricDatum_pullback_holds (GLq L m) (GLa L m) (RepresentationLines (stdRep L (Fin m))) (RepresentationLines (stdRep L (Fin m))) (rationalToAdelicGL₅ L m) _
    (Y.D.lev (NormFunctor.IwahoriPowerSubgroupPi Y.w m (l ^ n))) (NormFunctor.levelArithmeticSubgroup l J) e _
    (((InvariantSubspaceFamily.prop (stdRep L (Fin m))).spanDownwardFamily).comap (NormFunctor.levelArithmeticSubgroup l J).subtype id fun _ _ => rfl) _ id
    (NeatLevelFiniteCohomology.spart e hc (jK J Y.w (l ^ n)) (le_K Y hm hT)) Function.bijective_id (fun _ _ => rfl) (fun _ => Iff.rfl) hgeo
  have : Finite (NormFunctor.IntegersModPrimePow E b) := finite_truncation₃ hE b
  have hk : (ArithmeticGroupCohomology.Level.triv (OE E) (Y.D.lev (NormFunctor.IwahoriPowerSubgroupPi Y.w m (l ^ n)))).χ = 1 := rfl
  have := IntegralDuality.finTop_holds (OE E) Y.T₁ (NormFunctor.levelArithmeticSubgroup l J) (GLa L m) (Fin d → NormFunctor.IntegersModPrimePow E b) _
    (ArithmeticGroupCohomology.Level.triv (OE E) (Y.D.lev (NormFunctor.IwahoriPowerSubgroupPi Y.w m (l ^ n)))) Y.a₁ (NormFunctor.latticeRepBaseChange W (NormFunctor.IntegersModPrimePow E b)) (NormFunctor.arithmeticSubgroupEmbedding l J) _ _ hgeo' hk j
  exact ⟨(this.2.1 inferInstance).1, fun h => (this.1 h).1⟩

end Y
end IntegralDuality.SphericalCentralCoset
