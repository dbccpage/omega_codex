import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.OperatorsCommute
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.IwahoriDimension
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.IwahoriSubgroup
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.EigenvectorOperators
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.WeightZeroStatement
import Gln.Functoriality.SmallRank.ModuliSpaces.ShimuraIntegralModels.SplitPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.ConjugatePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.Main
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.FromCohomology
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDescent.FiniteGroupAveraging
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.CyclicDivisionAlgebra
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.DoubleCosets.KernelConvolution
import Gln.Reciprocity.RegularWeight.TraceFormula.IwahoriPlace.LocalTraces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.AdicEstimates
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.SplitExtensionsRankOne
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.NilpotentPolynomials
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.FamilyMembers
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.DoubleCosetComposition
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.Signs
section
open AutomorphicComparison (Rp GLv)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.IwahoriFixedDimensionBound

theorem dim_of {V : Type} [AddCommGroup V] [Module ℂ V] (W : Submodule ℂ V) (k : ℕ)
    (h : ∀ (n : ℕ) (y : Fin n → V), (∀ i, y i ∈ W) → LinearIndependent ℂ y → n ≤ k) :
    FiniteDimensional ℂ W ∧ Module.finrank ℂ W ≤ k := by
  have hr : Module.rank ℂ W ≤ k := by
    refine rank_le fun s hs => ?_
    have li : LinearIndependent ℂ (fun i : Fin s.card => ((s.equivFin.symm i : W) : V)) :=
      (hs.map' W.subtype (Submodule.ker_subtype W)).comp _ s.equivFin.symm.injective
    exact h _ _ (fun i => (s.equivFin.symm i : W).2) li
  have fd : FiniteDimensional ℂ W :=
    Module.rank_lt_aleph0_iff.1 (lt_of_le_of_lt hr Cardinal.natCast_lt_aleph0)
  exact ⟨fd, Module.finrank_le_of_rank_le hr⟩


theorem le_one {V : Type} [AddCommGroup V] [Module ℂ V] {H : Type} [Group H] [Subsingleton H]
    (π : Representation ℂ H V) (ir : SymplecticTransfer.Irred π) (n : ℕ) (y : Fin n → V) (li : LinearIndependent ℂ y) : n ≤ 1 := by
  by_contra hn
  rw [not_le] at hn
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, hn⟩
  have ab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have inv : ∀ h : H, ∀ ξ ∈ Submodule.span ℂ {y a}, π h ξ ∈ Submodule.span ℂ {y a} := by
    intro h ξ hξ
    rw [Subsingleton.elim h 1, map_one]
    exact hξ
  have nb : y b ∉ Submodule.span ℂ {y a} := by
    have := li.notMem_span_image (s := {a}) (x := b) (by simpa using ab.symm)
    simpa [Set.image_singleton] using this
  rcases ir.2 _ inv with e | e
  · exact li.ne_zero a (by simpa using (Submodule.span_singleton_eq_bot.1 e))
  · exact nb (e ▸ Submodule.mem_top)

end EichlerShimuraIwahori.IwahoriFixedDimensionBound
end
end
section
open scoped NumberField Classical
open AutomorphicComparison (Rp GLv)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.IwahoriFixedVectorsSupercuspidal
open EichlerShimuraIwahori.IwahoriFixedDimensionBound

theorem iwahoriFixedDimensionBound₂_of : EichlerShimuraIwahori.IwahoriFixedDimensionBound₂ := by
  intro E _ w N ρ g
  apply dim_of
  intro n y hy li
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact le_one ρ.π g.2 n y li
  · exact WeightedShifting.iwDim_holds E w N ρ hN g n y (fun i z hz => hy i ⟨z, hz⟩) li

theorem scNoIw_of : EichlerShimuraIwahori.J.SupercuspidalNoIwahoriEigenvector := by
  intro E _ w N ρ α hN sc h
  obtain ⟨ξ, s, -⟩ := EichlerShimuraIwahori.RefinementMultisetUniqueness.cuspidalSupport_of_hasIwahoriEigenvector sc.2.1 h
  have cu : LocalHarmonicAnalysis.LinkedSegments.Cu (LocalHarmonicAnalysis.LinkedSegments.cl (x := WeilDeligneTheory.ptV E w) ρ) := ⟨N, ρ, sc, rfl⟩
  rw [cu.supp] at s
  have := congrArg Multiset.card s
  simp at this
  omega

end EichlerShimuraIwahori.IwahoriFixedVectorsSupercuspidal
end
end
section
namespace EichlerShimuraIwahori

theorem scNoIw : EichlerShimuraIwahori.J.SupercuspidalNoIwahoriEigenvector := EichlerShimuraIwahori.IwahoriFixedVectorsSupercuspidal.scNoIw_of

theorem iwDim : EichlerShimuraIwahori.IwahoriFixedDimensionBound₂ := EichlerShimuraIwahori.IwahoriFixedVectorsSupercuspidal.iwahoriFixedDimensionBound₂_of

end EichlerShimuraIwahori

end
section
open scoped NumberField TensorProduct Matrix Classical ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace IwahoriRelationUnitaryGroup
open UnitarySimilitudeShimura UnitarySimilitudeShimura.E

theorem unitaryGaloisRepIwahoriRelation_of : J.UnitaryRefinementRelationOfInputs := by
  intro hAI hD hCoh hSh k E₀ _ _ B _ _ _ _ _ N C S π l _ ι hb hu hodd h1 hd hc hmo hgen
  have : NeZero N := ⟨by omega⟩
  have hy : Hyp k E₀ B N C S := ⟨hb, hodd, h1, hd, hu⟩
  obtain ⟨I, T, hS1, hfull, hS3⟩ := hSh k E₀ B N C S hb hu hodd h1 hd
  have hfull' : T.Full E₀ := hfull
  obtain ⟨W, hW, hWc⟩ := hCoh l
  obtain ⟨Rs, hRs⟩ := eSph k E₀ B N C S π hy hc hmo hgen
  have hsoft := stSoft k E₀ B N C S hy
  have step : ∀ w (ψ : Spl B N w) H, SplitE E₀ w → HasHeckePolynomialAt C (tr1 _) π ψ H →
      ∃ (K : Subgroup (UnitarySimilitudeGroupType B C)) (P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)) (r : Rep N (Ol l)), T.sm K ∧ GoodAt E₀ K ψ ∧
        Nonempty (Model T E₀ K ψ) ∧ ConstU P ∧ IsExt π P ∧ P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥ ∧
        IwahoriConstituentComparison.IsGoodRepUnramifiedClauses T E₀ ι K P r := by
    intro w ψ H hs hH
    obtain ⟨P, ω, cu, ext, mu, gu, hk, hfin, ⟨K₁, o1, c1, g1, f1⟩, hω⟩ :=
      CentralCharacterExtension.eExtC stSoft k E₀ B N C S π hy hc hmo hgen w ψ H hs hH
    obtain ⟨χ, art, ⟨m, hm0, hm⟩, ⟨L, fdL, hL⟩, ram⟩ := eGal k ω hk hfin
    obtain ⟨K, hKle, sK, gK, hM⟩ := hS1 w ψ K₁ hs o1 c1 g1
    have hK : P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥ := fun e =>
      f1 (le_bot_iff.1 (e ▸ inf_le_inf_left _ (fixedVectors_anti hKle _)))
    have hpk : ∃ X : Pack T E₀ l, V.PIw X := hAI k E₀ B N C I T l W hW hWc ⟨K, sK⟩
    have oc := T.small_isOpen_isCompact K sK
    obtain ⟨r, gr, -⟩ := IwahoriGoodRepresentation.goodI stSoft hD T ι hy hfull' hpk P cu mu gu ω hω χ art m hm0 hm fdL hL ram K
      oc.1 oc.2 ⟨K, sK, le_rfl⟩ hK
    exact ⟨K, P, r, sK, gK, hM, cu, ext, hK, gr K sK le_rfl⟩
  obtain ⟨w₀, hw₀R, hw₀s, -⟩ := E.eSplit k E₀ hb Rs {2} (by simpa using Nat.prime_two)
  obtain ⟨ψ₀, H₀, hH₀⟩ := hRs w₀ hw₀R hw₀s
  obtain ⟨K₀, P₀, r, sK₀, -, -, cu₀, ext₀, hK₀, gr₀⟩ := step w₀ ψ₀ H₀ hw₀s hH₀
  refine ⟨r, gr₀.1, gr₀.2.1, fun w v ψ H hs hH hl => ?_, fun w v ψ α hs hl hIP hUn hInt => ?_⟩
  · obtain ⟨K, P, r', sK, gK, ⟨M⟩, cu, ext, hK, gr⟩ := step w ψ H hs hH
    have iso := IwahoriConstituentComparison.iso_generic_of_isGoodRepUnramifiedClauses stSoft (eEig stSoft) eHk E.eIso T ι π hy hc hmo hgen hfull' sK sK₀ cu cu₀ ext ext₀
      hK hK₀ gr gr₀
    obtain ⟨a, ha, -⟩ := hsoft.2.2.1 w ψ (hsoft.2.2.2.1 w 1 hs one_ne_zero).1
    have oc := T.small_isOpen_isCompact K sK
    obtain ⟨y, α, hy1, hy2, he⟩ := eEig stSoft k E₀ B N C S P hy cu w ψ a K hs ha oc.1 oc.2 gK hK
    have hk := eHk k E₀ B N C S π hy hc hmo hgen
    have hpe := hk.1 w ψ _ _ hs (hk.2 P w ψ a y α cu ext hs ha hy1 hy2 he) hH
    have fr := gr.2.2 w ψ M v hs gK hl a y α ha hy1 hy2 he
    rw [hpe] at fr
    exact frobeniusCharpoly_of_iso iso fr
  · obtain ⟨P, ω, cu, ext, mu, gu, hkω, hfin, ⟨K₁, o1, c1, g1, y, hyP, hy0, hyK₁, hUF⟩, hω⟩ :=
      CentralUnitsIwahoriExtension.iExt stSoft k E₀ B N C S π hy hc hmo hgen w ψ α hs hIP
    obtain ⟨χ, art, ⟨m, hm0, hm⟩, ⟨L, fdL, hL⟩, ram⟩ := eGal k ω hkω hfin
    obtain ⟨-, c, hc', -, -⟩ := hsoft.2.2.2.1 w ((qw w : ℚ)⁻¹) hs (inv_ne_zero (residueCard_cast_ne_zero₅ v))
    obtain ⟨K, hKle, oK, cK, hIw, ⟨M⟩⟩ := hS3 w ψ v K₁ c hs o1 c1 g1 hc'
    have hyK : y ∈ subgroupFixedVectors K (rt _) := fixedVectors_anti hKle _ hyK₁
    have hK : P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨y, ⟨hyP, hyK⟩, hy0⟩
    have hK' : P ⊓ subgroupFixedVectors M.K' (rt _) ≠ ⊥ := fun e =>
      hK (le_bot_iff.1 (e ▸ inf_le_inf_left _ (fixedVectors_anti M.le _)))
    have hpk : ∃ X : Pack T E₀ l, V.PIw X := hAI k E₀ B N C I T l W hW hWc ⟨M.K', M.smK'⟩
    obtain ⟨r', gr', hIwN⟩ := IwahoriGoodRepresentation.goodI stSoft hD T ι hy hfull' hpk P cu mu gu ω hω χ art m hm0 hm fdL hL ram K
      oK cK ⟨M.K', M.smK', M.le⟩ hK
    have iso := IwahoriConstituentComparison.iso_generic_of_isGoodRepUnramifiedClauses stSoft (eEig stSoft) eHk E.eIso T ι π hy hc hmo hgen hfull' M.smK' sK₀ cu cu₀ ext ext₀
      hK' hK₀ (gr' _ M.smK' M.le) gr₀
    obtain ⟨b, hb⟩ := WeilDeligneTheory.F.ex_pi w
    set z : ℂ := ((ω (WeilDeligneTheory.F.atI w b) : ℂˣ) : ℂ) with hzdef
    have hz : rt _ c y = z • y := (hω w K hs hIw.2.2 hK).2 c b hc' hb y hyP
    obtain ⟨m', hm', hfin'⟩ := hfin
    have hzm : z ^ m' = 1 := by rw [hzdef, ← Units.val_pow_eq_pow_val, hfin', Units.val_one]
    have hα := hIP.1
    have hU : ∀ j ≤ N, ∀ b', hk K (rt _) (V.IwahoriHeckeFunction K ψ c j b') y = HeckeUEigenvalueIntegrality.uI w α z j b' • y :=
      fun j _ b' => hUF K hKle hIw c _ z hc' hz j b'
    have hU0 : ∀ j ≤ N, ∀ b', HeckeUEigenvalueIntegrality.uI w α z j b' ≠ 0 := fun j _ b' =>
      mul_ne_zero (pow_ne_zero _ (Units.ne_zero _))
        ((_root_.map_ne_zero (starRingEnd ℂ)).2 (RefinementHeckePolynomial.uEigenvalue_tailNegOneExponents_ne_zero w α (HeckeUEigenvalueIntegrality.residueCard_complex_ne_zero w) hα j))
    have hUi : ∀ j ≤ N, ∀ b', ∃ c : ℕ, IsIntegral ℤ ((qw w : ℂ) ^ c / HeckeUEigenvalueIntegrality.uI w α z j b') := fun j hj b' => by
      obtain ⟨c0, hc0⟩ := hInt j hj
      exact ⟨c0, HeckeUEigenvalueIntegrality.isIntegral_residueCard_pow_div_uEigenvalue w α z hm' hzm j c0 hc0 b'⟩
    have hκ : (∏ i ∈ Finset.range N, conj (NonPolarizableAndCovers.refinementEigenvalue w α (IwahoriDominantCocharacters.tailNegOneExponents N (i + 1)))) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ =>
        (_root_.map_ne_zero (starRingEnd ℂ)).2 (RefinementHeckePolynomial.uEigenvalue_tailNegOneExponents_ne_zero w α (HeckeUEigenvalueIntegrality.residueCard_complex_ne_zero w) hα (i + 1))
    have iw := hIwN w ψ v c y (HeckeUEigenvalueIntegrality.uI w α z) hs hIw hc' ⟨M⟩ hl ⟨hyP, hyK⟩ hy0 hU hU0 hUi _ z _ hκ hz
      (HeckeUEigenvalueIntegrality.iwahoriEigenvalue_polynomial_eq_prod w α hα z)
    rw [RefinementHeckePolynomial.hp_eq w α hUn] at iw
    exact IwahoriRelationTwist.iwahoriCongruence_of_iso iso iw

end IwahoriRelationUnitaryGroup
end EichlerShimuraIwahori
end
end
section
open scoped NumberField Classical ComplexConjugate
open NumberField IsDedekindDomain Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
noncomputable section
namespace EichlerShimuraIwahori
namespace OddRankIwahoriRelationOfUnitary
open UnitaryTraceFormula UnitaryBaseChange AutomorphicRepresentationsGL WeilDeligneTheory UnitarySimilitudeShimura.HeckePolynomialTransfer Crystallinity.ShimuraVarietyDatum in
theorem oddRankIwahoriOfUnitary_of : J.OddRankIwahoriOfUnitaryRefinement := by
  intro h hIL hIS hNo hLU hII k _ _ p _ ι E₀ n w v s hB hU hE h0 hs hwp hsw P r α hCoh hSph hSC hIw hAt
  have hO : Odd (n + 1) := hE.add_one
  have h1 : 1 < n + 1 := by omega
  obtain ⟨un, cs, w0⟩ := hCoh
  have I : AutomorphicTensorProduct.In := CyclicBaseChange.Top.inn
  have hN : 0 < n + 1 := by omega
  obtain ⟨C⟩ := AutomorphyLiftingStatement.adConjExists k
  let S : Finset (Pl k) := {s, conjPlace k s}
  have hS : ∀ w ∈ S, AutomorphicRepresentationsGL.SC (P.loc w) ∧ conjPlace k w ≠ w ∧ conjPlace k w ∈ S := fun w hw => by
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨hSC, hs, by simp [S]⟩
    · obtain rfl := Finset.mem_singleton.1 hw
      refine ⟨by rw [cPl_eq]; exact supercuspidal_conjugatePlace I cs hN hSC, ?_, by simp [S, cPl_cPl]⟩
      rw [cPl_cPl]; exact hs.symm
  obtain ⟨B, _, _, _, _, _, hD, ⟨A⟩⟩ := TameTaylorWilesSystems.exB k (n + 1) C S hU hO h1 ⟨s, by simp [S]⟩ fun w hw => (hS w hw).2
  have soft := AutomorphicTensorProduct.ubsoft k B (n + 1) C S A hU hO h1 hD
  obtain ⟨F, hF⟩ := soft.2.1
  have H : DefiniteUnitaryGroup.FrameFacts F := F.facts
  have scS : ∀ w ∈ S, AutomorphicRepresentationsGL.SC (P.loc w) := fun w hw => (hS w hw).1
  have nS : ∀ w, (P.loc w).Sph → w ∉ S := fun w hsw hw =>
    UnitarySimilitudeShimura.SupercuspidalBaseChange.not_sph I.glob h1 (UnitarySimilitudeShimura.SupercuspidalBaseChange.cuspidal_class_of_supercuspidal (scS w hw)) hsw
  obtain ⟨π', c1, c2, c3, c4⟩ := AutomorphicTensorProduct.TensorProductFromCohomology.UB_unitaryBaseChangeDescent k B (n + 1) C S A hU hO h1 hD (weightZero₃ A) P un cs w0 scS hSph
  have const := const_T H c1
  have mo := AutomorphicTensorProduct.TensorProductFromCohomology.unitary_multiplicity_one_holds k B (n + 1) C S A hU hO h1 hD _ const (fun w hw => ⟨_, localJacquetLanglandsComponent_map_Tm (c3 w hw)⟩)
    (fun w hw => ⟨_, hF w hw, fixed_map_linearEquiv (c4 w hw _ (hF w hw))⟩)
  obtain ⟨r', r1, r2, r4, r5⟩ := h k E₀ B (n + 1) C S _ p ι hB hU hO h1 hD const mo.1 mo.2
  have hwS : w ∉ S := fun hw => hNo k w (n + 1) (P.loc w) α h1 (scS w hw) hIw
  have hw' : conjPlace k w ≠ w := split_of hsw
  obtain ⟨ψ⟩ := hD.split w hwS
  obtain ⟨σ, cσ, il⟩ := c2.split w hwS hw' ψ
  have cT := comp_T cσ
  have gP : (P.loc w).Good := (LocalCoefficients.locF_holds k (n + 1) P w).1.1
  have hασ : NonPolarizableAndCovers.HasIwahoriEigenvector σ α :=
    ((hIL k w (n + 1) (P.loc w) hN gP).2.2 α hIw).2.2 σ (DefiniteUnitaryGroup.repIso_symm₇ (loc_iso il))
  have hIP := IwahoriOpenCompact.iPoly_of_comp hw' ψ cT hασ
  have hUn := (hIS k w (n + 1) σ α hN cσ.1 hασ).2 (hLU k B (n + 1) C S _ w ψ σ hU hO h1 hD hw' const cT)
  have hInt := hII k B (n + 1) C S _ w ψ α hU hO h1 hD const hw' hIP
  have hl : (p : Zb) ∉ v.P := fun h' => hwp ((UnitarySimilitudeShimura.Cg.nat_over v p).2 h')
  have iw' := r5 w v ψ α hsw hl hIP hUn hInt
  have fS : {u : Pl k | ¬ (P.loc u).Sph}.Finite :=
    Filter.eventually_cofinite.1 ((LocalHarmonicAnalysis.flathAll k (n + 1) P).unr.mono fun u h => h _ (LocalCoefficients.locF_holds k (n + 1) P u).1)
  have fp := UnitarySimilitudeShimura.E.finite_over (k := k) p (Fact.out)
  have iso : Iso (Gal k) (gen r') (gen r) := by
    refine UnitarySimilitudeShimura.E.eIso k E₀ (n + 1) p ι r' r hB r1 hAt.1 r2 hAt.2.1 ⟨(fS.union fp).toFinset, fun w' hw'' hs' v' hl' => ?_⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hw''
    have hsph := hw''.1
    obtain ⟨ψ', σ', α', c, hα', e⟩ := point I hO h1 c2 hD (nS _ hsph) (split_of hs') hsph
    have f1 := r4 w' v' ψ' _ hs' (hpoly_of_comp H (split_of hs') ψ' (comp_T c) hα') hl'
    rw [← e] at f1
    have hq : (SymplecticTransfer.qv w' : ℂ) ^ (((((n + 1 : ℕ) : ℂ)) - 1) / 2) = (SymplecticTransfer.qv w' : ℂ) ^ ((n + 1 - 1) / 2) := by
      obtain ⟨m, hm⟩ := hO
      have e1 : (n + 1 - 1) / 2 = m := by omega
      have e2 : (((n + 1 : ℕ) : ℂ) - 1) / 2 = (m : ℂ) := by rw [hm]; push_cast; ring
      rw [e1, e2, Complex.cpow_natCast]
    have e' : NormalizedHeckePolynomial (n + 1) w' (AutomorphicTensorProduct.sat (P.loc w')) =
        ((AutomorphicTensorProduct.sat (P.loc w')).map fun a => X - Polynomial.C ((SymplecticTransfer.qv w' : ℂ) ^ ((n + 1 - 1) / 2) * a)).prod := by
      simp only [UnitaryTraceFormula.NormalizedHeckePolynomial, hq]
    refine ⟨NormalizedHeckePolynomial (n + 1) w' (AutomorphicTensorProduct.sat (P.loc w')), by rw [e']; exact f1, hAt.2.2 w' v' ?_ hs'⟩
    rintro (h' | h')
    · exact hw''.2 h'
    · exact h' hsph
  exact IwahoriRelationTwist.iwahoriCongruence_of_iso iso iw'
end OddRankIwahoriRelationOfUnitary
end EichlerShimuraIwahori
end
end
section
noncomputable section
namespace EichlerShimuraIwahori.J

theorem unitaryRefinementRelationOfInputs_holds : UnitaryRefinementRelationOfInputs := IwahoriRelationUnitaryGroup.unitaryGaloisRepIwahoriRelation_of

theorem oddRankIwahoriOfUnitaryRefinement_holds : OddRankIwahoriOfUnitaryRefinement := OddRankIwahoriRelationOfUnitary.oddRankIwahoriOfUnitary_of

theorem oddRankIwahoriOfQuasiInverse_holds : OddRankIwahoriOfQuasiInverse := fun h hIL hIS hLU hI =>
  oddRankIwahoriOfUnitaryRefinement_holds h hIL hIS EichlerShimuraIwahori.scNoIw hLU (IwahoriEigenvalueIntegralityBound.iwahoriEigenvaluesQIntegral_of_quasiInverse hI)

theorem oddRankIwahoriOfRefinementRelation_holds : OddRankIwahoriOfRefinementRelation := fun h hIL hIS =>
  oddRankIwahoriOfQuasiInverse_holds h hIL hIS LocalComponentUnitarity.locUz EichlerShimuraIwahori.ihInv

end EichlerShimuraIwahori.J
end
end
section
namespace EichlerShimuraIwahori
open UnitaryTraceFormula
theorem iwahori_local_statement_holds : NonPolarizableAndCovers.IwahoriRefinements := NonPolarizableAndCovers.iwLoc_holds localInputs.2.2.1 hL0 localTraceProperties_holds SimpleTraceFormula.iwahoriDoubleCosetTrace_holds NonPolarizableAndCovers.iwahoriOperatorsMultiply_holds
theorem iwahoriCongruenceRelation_holds : FsI := EichlerShimuraIwahori.fSI iwDim localInputs hL0 localTraceProperties_holds gPK cAR NonPolarizableAndCovers.iwahoriOperatorsMultiply_holds iwahori_local_statement_holds
theorem iwahoriRelationWeightZeroOddRank_of (hA : V.IwahoriEichlerShimuraPackage) (hS : J.ShVarI) (hC : UnitarySimilitudeShimura.HasCoh) : IwahoriRelationWeightZeroOddRank :=
  J.oddRankIwahoriOfRefinementRelation_holds (J.unitaryRefinementRelationOfInputs_holds hA (J.constituentRepIwahoriLevelOfInputs' hA rDw fun l _ => ⟨semisimplificationKilling_holds l, laws_holds l⟩) hC hS) iwahori_local_statement_holds iwS
namespace IwahoriCongruenceAssembly
variable (s : TwistedSpectralExpansion) (ga : IwahoriRelationWeightZeroOddRank)
include s
theorem evI : EvI := eVI (UnitaryTraceFormula.SpectralExpansionConsequences.in1 s) (UnitaryTraceFormula.SpectralExpansionConsequences.key s) (UnitaryTraceFormula.SpectralExpansionConsequences.up s) (UnitaryTraceFormula.SpectralExpansionConsequences.down s) fRM (gP localInputs gLU cOC) locc' NonPolarizableAndCovers.iwahoriOperatorsMultiply_holds iwahori_local_statement_holds
theorem cuspidalToDefiniteTransfer_holds : CuspidalToDefiniteTransfer := iwahoriCongruenceImplication_holds (UnitaryTraceFormula.SpectralExpansionConsequences.in1 s) (UnitaryTraceFormula.SpectralExpansionConsequences.up s) (UnitaryTraceFormula.SpectralExpansionConsequences.galW s) iwahoriCongruenceRelation_holds limP
include ga
theorem eichlerShimuraIwahori_holds : EichlerShimuraIwahoriAnyRank := towi_holds₂ (UnitaryTraceFormula.SpectralExpansionConsequences.in1 s) qF pLC conjugateSelfDualPolarisation_holds₃ (UnitaryTraceFormula.SpectralExpansionConsequences.galW s) iwS iwahori_local_statement_holds
  (iWB (UnitaryTraceFormula.SpectralExpansionConsequences.in1 s) (UnitaryTraceFormula.SpectralExpansionConsequences.up s) (UnitaryTraceFormula.SpectralExpansionConsequences.down s) (UnitaryTraceFormula.SpectralExpansionConsequences.galW s) galoisAlgebraicCharacter_holds mU2 existsTwoCharactersOfWeight_holds (evI s) (cuspidalToDefiniteTransfer_holds s) ga iwS)
end IwahoriCongruenceAssembly
end EichlerShimuraIwahori
end
