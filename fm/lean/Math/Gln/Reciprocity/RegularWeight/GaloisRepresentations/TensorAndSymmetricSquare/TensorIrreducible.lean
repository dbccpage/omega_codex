import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.Statement
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.RegularWeightLemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.TransposeSemisimple
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.AllPlaces
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.NilpotentSkew
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorAndSymmetricSquare.GrothendieckMonodromy
import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.Burnside
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorAndSymmetricSquare.DistinctWeightDifferences
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.UniformiserEmbeddings
section
open scoped NumberField Matrix Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.WeightsAtEmbedding

theorem ind_ex' {p : ℕ} [Fact p.Prime] (j : Qb →+* Ql p) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∈ P ∧ LocalLiftingRing.Induces j P :=
  TotallyRealModularity.GoodModelTransport.ind_ex j


theorem roots_wPol {p : ℕ} [Fact p.Prime] {N : ℕ} (w : Fin N → ℤ) :
    (PhiModuleTheory.T.wPol (p := p) w).roots = (Finset.univ.val.map w).map (fun z : ℤ => (z : PadicHodge.Qp p)) := by
  rw [PhiModuleTheory.T.wPol, Finset.prod_eq_multiset_prod, Multiset.map_map]
  have : (Finset.univ.val.map fun l => Polynomial.X - Polynomial.C ((w l : ℤ) : PadicHodge.Qp p)) =
      ((Finset.univ.val.map w).map (fun z : ℤ => (z : PadicHodge.Qp p))).map (fun a => Polynomial.X - Polynomial.C a) := by
    rw [Multiset.map_map, Multiset.map_map]; rfl
  rw [this, Polynomial.roots_multiset_prod_X_sub_C]
  exact Multiset.map_map _ _ _

theorem wt_uniq (hG : Glue) {p N : ℕ} [Fact p.Prime] {k : Fld} [NumberField k] {P : Ideal Zb} {r : Rep N (Ol p)}
    (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) (hr : IsRep (Gal k) r) {j : Qb →+* Ql p} (hj : LocalLiftingRing.Induces j P)
    {w w' : Fin N → ℤ} (h : DRj j r w) (h' : DRj j r w') : Finset.univ.val.map w = Finset.univ.val.map w' := by
  obtain ⟨-, h2, h3, -⟩ := hG p N k P r hP hp hr
  have e : PhiModuleTheory.T.wPol (p := p) w = PhiModuleTheory.T.wPol w' := (h3 j hj).unique (h2 j w hj h) (h2 j w' hj h')
  have e2 := congrArg Polynomial.roots e
  rw [roots_wPol, roots_wPol] at e2
  exact Multiset.map_injective Int.cast_injective e2

section geo
open RegularReciprocity RegularReciprocity.St
variable {p N : ℕ} [Fact p.Prime]

def hodgeTateWeights (r : AutomorphyLiftingStatement.Rep N (Ol p)) (j : Qb →+* Ql p) : Multiset ℤ :=
  if h : ∃ w, DRj j r w then Finset.univ.val.map h.choose else 0

theorem hodgeTateWeights_eq (hG : Glue) {k : Fld} [NumberField k] {P : Ideal Zb} {r : AutomorphyLiftingStatement.Rep N (Ol p)} (hP : P.IsMaximal)
    (hp : (p : Zb) ∈ P) (hr : AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal k) r) {j : Qb →+* Ql p} (hj : LocalLiftingRing.Induces j P) {w : Fin N → ℤ}
    (h : DRj j r w) : hodgeTateWeights r j = Finset.univ.val.map w := by
  have h' : ∃ w, DRj j r w := ⟨w, h⟩
  rw [hodgeTateWeights, dif_pos h']
  exact wt_uniq hG hP hp hr hj h'.choose_spec h

theorem off_of_cof (hPLC : PlaceSplittingProperties) {k : Fld} [NumberField k] {Q : Pl k → Prop} (h : ∀ᶠ w in cofinite, Q w) :
    ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → DworkFamily.St.Off B P → ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), v.P = P → Q w := by
  obtain ⟨T, -, -, hT⟩ := (hPLC.2.2.1 k).2.2.2.2 _ (Filter.eventually_cofinite.1 h)
  exact ⟨T, fun P hP o w v e => not_not.1 (hT w v (e ▸ o))⟩

theorem geo_gen (hG : Glue) (hPLC : PlaceSplittingProperties) {k : Fld} [NumberField k] {r : AutomorphyLiftingStatement.Rep N (Ol p)}
    (hr : AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal k) r) (hu : ∀ᶠ w in cofinite, ∀ v : UnitarySimilitudeShimura.Over k w, Unram k v.P r)
    (hb : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.cris N p k P r ∧ ∃ M, PadicHodge.D.dR N p k P r M) :
    Geo .pcr k (hodgeTateWeights r) (gen r) := by
  refine ⟨RegularReciprocity.RegularAlgebraicWeight.rep_gen hr, ?_, fun P hP hp => ⟨?_, fun j hj => ?_⟩, fun j => ?_⟩
  · obtain ⟨B, hB⟩ := off_of_cof hPLC hu
    refine ⟨B, fun P hP o g hg => ?_⟩
    obtain ⟨w, v, e⟩ := (hPLC.2.2.1 k).1 P hP
    have := hB P hP o w v e v g (e ▸ hg)
    show Matrix.GeneralLinearGroup.map _ (r g) = 1
    rw [this, map_one]
  · exact ⟨k, le_rfl, inferInstance, fun j hj => (hb P hP hp).1.2 j hj⟩
  · obtain ⟨M, hM⟩ := (hb P hP hp).2
    obtain ⟨w, hw, e⟩ := ((hG p N k P r hP hp hr).1 M).1 hM j hj
    refine ⟨(hM.2 j hj).1, ?_⟩
    rw [hodgeTateWeights_eq hG hP hp hr hj hw, ← e]
    exact (hM.2 j hj).2
  · obtain ⟨P, hP, hp, hj⟩ := ind_ex' j
    obtain ⟨M, hM⟩ := (hb P hP hp).2
    obtain ⟨w, hw, -⟩ := ((hG p N k P r hP hp hr).1 M).1 hM j hj
    rw [hodgeTateWeights_eq hG hP hp hr hj hw]
    simp

end geo

end NonPolarizableAndCovers.WeightsAtEmbedding
end
end
section
open scoped NumberField Matrix Classical Topology Pointwise
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.SeparatedMemberWeights
open NonPolarizableAndCovers.WeightsAtEmbedding

theorem separated_of_le {A M : Multiset ℤ} (h : IsSeparatedMultiset M) (hA : A ≤ M) : IsSeparatedMultiset A :=
  ⟨Multiset.nodup_of_le hA h.1, fun X Y hX hY hc hs => h.2 X Y (hX.trans hA) (hY.trans hA) hc hs⟩

theorem sep_at (hPLC : PlaceSplittingProperties) {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (T : Finset (Pl k))
    (hHalf : IsConjugatePlaceTransversal p T) (F : (Qb →+* Ql p) → Multiset ℤ)
    (hT : ∀ j P, P.IsMaximal → LocalLiftingRing.Induces j P → ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), v.P = P → w ∈ T → IsSeparatedMultiset (F j))
    (c : G) (hc : AutomorphicRepresentationsGL.IsCx c) (j : Qb →+* Ql p) : IsSeparatedMultiset (F j) ∨ IsSeparatedMultiset (F (j.comp (c : Qb →+* Qb))) := by
  obtain ⟨P, hP, hp, hjP⟩ := ind_ex' j
  obtain ⟨w', v', e⟩ := (hPLC.2.2.1 k).1 P hP
  have hw' : w' ∈ ovP k p := ((hPLC.2.2.1 k).2.2.2.1 w' v' p).2 (e ▸ hp)
  rcases hHalf w' hw' with h | h
  · exact Or.inl (hT j P hP hjP w' v' e h)
  · right
    have hI : LocalLiftingRing.Induces (j.comp (c : Qb →+* Qb)) (c⁻¹ • P) := fun x => by
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
      exact hjP (c • x)
    have hm : (c⁻¹ • P).IsMaximal := WeilDeligneTheory.max_smul _ hP
    have hu : (c⁻¹ • P).under (𝓞 k) = (cP w').asIdeal := UnitarySimilitudeShimura.SemisimpleMatrixFamilies.under_c hc (by rw [← e]; exact v'.ov.symm)
    exact hT _ _ hm hI (cP w') ⟨c⁻¹ • P, hm, hu.symm⟩ rfl h

theorem endGaloisOfEndWeights_holds₂ : EndGaloisOfEndWeights := by
  intro R hR hPLC hConjugatePlaceComponent hRSL hLPolynomialBoundOfNewton hSphericalPointProperty hUp hEnd k _ _ p _ ι n l D S T Y lam α r hGF hPl hPt hRn hHalf hSph hSep
    w hw v j wt hj hwt
  have hsph : ∀ w' ∈ ovP k p, ∃ ρ, IsSplitLocalComponent D.q D.M Y w' ρ ∧ ρ.Sph := by
    intro w' hw'
    rcases hHalf w' hw' with h | h
    · exact hSph w' h
    · obtain ⟨ρ, hl, hs⟩ := hSph _ h
      have hc : cP (cP w') ≠ cP w' := hGF.spl _ (hPl.iw _ h).1
      obtain ⟨ρ', hl', -, hs', -⟩ := hConjugatePlaceComponent k (n + 1) _ _ D.q (Nat.succ_pos n) D.M Y (cP w') ρ hc hl
      have key : ∀ u, u = cP (cP w') → ∃ ρ, IsSplitLocalComponent D.q D.M Y u ρ ∧ ρ.Sph := by
        rintro u rfl; exact ⟨ρ', hl', hs'.2 hs⟩
      exact key w' (UnitaryLift.conjPlace_conjPlace₆ w').symm
  have hb : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
      PadicHodge.D.cris (n + 1) p k P r ∧ ∃ M, PadicHodge.D.dR (n + 1) p k P r M := by
    intro P hP hp
    obtain ⟨w', v', e⟩ := (hPLC.2.2.1 k).1 P hP
    have hw' : w' ∈ ovP k p := ((hPLC.2.2.1 k).2.2.2.1 w' v' p).2 (e ▸ hp)
    obtain ⟨ρ, hl, hs⟩ := hsph w' hw'
    obtain ⟨⟨hc, M, hM, -⟩, -⟩ := hSphericalPointProperty k p ι n l D S T Y lam α r hGF hPl hPt w' v' ρ hw' hl hs
    rw [e] at hc hM
    exact ⟨hc, M, hM⟩
  have hGeo := geo_gen hLPolynomialBoundOfNewton hPLC hPt.att.1 hPt.unr hb
  obtain ⟨J, _, d, σ, wt', ρ, hsum, hσ, hlast⟩ := hUp k p ι n l D S T Y lam α r hGF hPl hPt
  have B := hRSL.1
  have hrep := RegularReciprocity.RegularAlgebraicWeight.rep_gen hPt.att.1
  obtain ⟨-, hdim, -⟩ := (B.bn p (n + 1) k (gen r) inferInstance hrep).2.2.2.2 J d ρ hsum
  obtain ⟨ν, hν⟩ := hRSL.2.2.1 p (n + 1) k J d (hodgeTateWeights r) (gen r) ρ inferInstance hsum hGeo
  have hS := hRSL.2.1.sum p (n + 1) .pcr k J d ν (gen r) ρ inferInstance hsum hν
  have hU := (hRSL.2.1.uniq p (n + 1) .pcr .pcr k _ _ (gen r) inferInstance hGeo hS).1
  have hov : ∀ (w' : Pl k) (v' : UnitarySimilitudeShimura.Over k w'), w' ∈ T → (p : Zb) ∈ v'.P := fun w' v' h =>
    ((hPLC.2.2.1 k).2.2.2.1 w' v' p).1 (hPl.iw w' h).1
  have hT : ∀ j' P, P.IsMaximal → LocalLiftingRing.Induces j' P → ∀ (w' : Pl k) (v' : UnitarySimilitudeShimura.Over k w'), v'.P = P → w' ∈ T →
      IsSeparatedMultiset (hodgeTateWeights r j') := by
    intro j' P hP hj' w' v' e h
    obtain ⟨M, hM⟩ := (hb P hP (e ▸ hov w' v' h)).2
    obtain ⟨u, hu, -⟩ := ((hLPolynomialBoundOfNewton p (n + 1) k P r hP (e ▸ hov w' v' h) hPt.att.1).1 M).1 hM j' hj'
    rw [hodgeTateWeights_eq hLPolynomialBoundOfNewton hP (e ▸ hov w' v' h) hPt.att.1 hj' hu]
    exact hSep w' h v' j' u (e ▸ hj') hu
  have hle : ∀ i j', ν i j' ≤ hodgeTateWeights r j' := fun i j' => by
    rw [hU]; exact Finset.single_le_sum (fun i _ => Multiset.zero_le _) (Finset.mem_univ i)
  have hW : ∀ i, RegularReciprocity.World.WtI (W := RegularReciprocity.W0) ι {σ i} (wt' i) (ν i) := by
    intro i
    obtain ⟨hrk, ha, hr, hpo, hss, hmt⟩ := hσ i
    refine hEnd p (d i) k ι (σ i) (wt' i) (ν i) (ρ i) ?_ ⟨inferInstance, inferInstance⟩ hrk ha hr hpo hss hmt (hν i) ?_
    · refine hR (d i) (n + 1) ?_ hRn
      rw [hdim]; exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    · intro c hc j'
      rcases sep_at hPLC T hHalf (hodgeTateWeights r) hT c hc j' with h | h
      · exact Or.inl (separated_of_le h (hle i j'))
      · exact Or.inr (separated_of_le h (hle i _))
  have e1 := hlast ν hW j
  rw [← hodgeTateWeights_eq hLPolynomialBoundOfNewton v.max (hov w v hw) hPt.att.1 hj hwt, hU]
  exact e1

end NonPolarizableAndCovers.SeparatedMemberWeights
end
end
section
open scoped NumberField Matrix Classical Topology Pointwise
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.SeparatedTensorWeights
open NonPolarizableAndCovers.WeightsAtEmbedding

theorem isSeparatedProgressionFree_of_le {A M : Multiset ℤ} (h : IsSeparatedProgressionFree M) (hA : A ≤ M) : IsSeparatedProgressionFree A :=
  ⟨⟨Multiset.nodup_of_le hA h.1.1, fun X Y hX hY hc hs => h.1.2 X Y (hX.trans hA) (hY.trans hA) hc hs⟩,
    fun a ha b hb c hc => h.2 a (Multiset.mem_of_le hA ha) b (Multiset.mem_of_le hA hb) c (Multiset.mem_of_le hA hc)⟩

theorem sep_at (hPLC : PlaceSplittingProperties) {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (T : Finset (Pl k))
    (hHalf : IsConjugatePlaceTransversal p T) (F : (Qb →+* Ql p) → Multiset ℤ)
    (hT : ∀ j P, P.IsMaximal → LocalLiftingRing.Induces j P → ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), v.P = P → w ∈ T → IsSeparatedProgressionFree (F j))
    (c : G) (hc : AutomorphicRepresentationsGL.IsCx c) (j : Qb →+* Ql p) : IsSeparatedProgressionFree (F j) ∨ IsSeparatedProgressionFree (F (j.comp (c : Qb →+* Qb))) := by
  obtain ⟨P, hP, hp, hjP⟩ := ind_ex' j
  obtain ⟨w', v', e⟩ := (hPLC.2.2.1 k).1 P hP
  have hw' : w' ∈ ovP k p := ((hPLC.2.2.1 k).2.2.2.1 w' v' p).2 (e ▸ hp)
  rcases hHalf w' hw' with h | h
  · exact Or.inl (hT j P hP hjP w' v' e h)
  · right
    have hI : LocalLiftingRing.Induces (j.comp (c : Qb →+* Qb)) (c⁻¹ • P) := fun x => by
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
      exact hjP (c • x)
    have hm : (c⁻¹ • P).IsMaximal := WeilDeligneTheory.max_smul _ hP
    have hu : (c⁻¹ • P).under (𝓞 k) = (cP w').asIdeal := UnitarySimilitudeShimura.SemisimpleMatrixFamilies.under_c hc (by rw [← e]; exact v'.ov.symm)
    exact hT _ _ hm hI (cP w') ⟨c⁻¹ • P, hm, hu.symm⟩ rfl h

theorem galoisExactWeightsConclusion_holds₂ : EndGaloisImplication := by
  intro hPLC hConjugatePlaceComponent hRSL hLPolynomialBoundOfNewton hSphericalPointProperty hUp hEnd k _ _ p _ ι n l D S T Y lam α r hGF hPl hPt hHalf hSph hSep
    w hw v j wt hj hwt
  have hsph : ∀ w' ∈ ovP k p, ∃ ρ, IsSplitLocalComponent D.q D.M Y w' ρ ∧ ρ.Sph := by
    intro w' hw'
    rcases hHalf w' hw' with h | h
    · exact hSph w' h
    · obtain ⟨ρ, hl, hs⟩ := hSph _ h
      have hc : cP (cP w') ≠ cP w' := hGF.spl _ (hPl.iw _ h).1
      obtain ⟨ρ', hl', -, hs', -⟩ := hConjugatePlaceComponent k (n + 1) _ _ D.q (Nat.succ_pos n) D.M Y (cP w') ρ hc hl
      have key : ∀ u, u = cP (cP w') → ∃ ρ, IsSplitLocalComponent D.q D.M Y u ρ ∧ ρ.Sph := by
        rintro u rfl; exact ⟨ρ', hl', hs'.2 hs⟩
      exact key w' (UnitaryLift.conjPlace_conjPlace₆ w').symm
  have hb : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
      PadicHodge.D.cris (n + 1) p k P r ∧ ∃ M, PadicHodge.D.dR (n + 1) p k P r M := by
    intro P hP hp
    obtain ⟨w', v', e⟩ := (hPLC.2.2.1 k).1 P hP
    have hw' : w' ∈ ovP k p := ((hPLC.2.2.1 k).2.2.2.1 w' v' p).2 (e ▸ hp)
    obtain ⟨ρ, hl, hs⟩ := hsph w' hw'
    obtain ⟨⟨hc, M, hM, -⟩, -⟩ := hSphericalPointProperty k p ι n l D S T Y lam α r hGF hPl hPt w' v' ρ hw' hl hs
    rw [e] at hc hM
    exact ⟨hc, M, hM⟩
  have hGeo := geo_gen hLPolynomialBoundOfNewton hPLC hPt.att.1 hPt.unr hb
  obtain ⟨J, _, d, σ, wt', ρ, hsum, hσ, hlast⟩ := hUp k p ι n l D S T Y lam α r hGF hPl hPt
  have B := hRSL.1
  have hrep := RegularReciprocity.RegularAlgebraicWeight.rep_gen hPt.att.1
  obtain ⟨-, hdim, -⟩ := (B.bn p (n + 1) k (gen r) inferInstance hrep).2.2.2.2 J d ρ hsum
  obtain ⟨ν, hν⟩ := hRSL.2.2.1 p (n + 1) k J d (hodgeTateWeights r) (gen r) ρ inferInstance hsum hGeo
  have hS := hRSL.2.1.sum p (n + 1) .pcr k J d ν (gen r) ρ inferInstance hsum hν
  have hU := (hRSL.2.1.uniq p (n + 1) .pcr .pcr k _ _ (gen r) inferInstance hGeo hS).1
  have hov : ∀ (w' : Pl k) (v' : UnitarySimilitudeShimura.Over k w'), w' ∈ T → (p : Zb) ∈ v'.P := fun w' v' h =>
    ((hPLC.2.2.1 k).2.2.2.1 w' v' p).1 (hPl.iw w' h).1
  have hT : ∀ j' P, P.IsMaximal → LocalLiftingRing.Induces j' P → ∀ (w' : Pl k) (v' : UnitarySimilitudeShimura.Over k w'), v'.P = P → w' ∈ T →
      IsSeparatedProgressionFree (hodgeTateWeights r j') := by
    intro j' P hP hj' w' v' e h
    obtain ⟨M, hM⟩ := (hb P hP (e ▸ hov w' v' h)).2
    obtain ⟨u, hu, -⟩ := ((hLPolynomialBoundOfNewton p (n + 1) k P r hP (e ▸ hov w' v' h) hPt.att.1).1 M).1 hM j' hj'
    rw [hodgeTateWeights_eq hLPolynomialBoundOfNewton hP (e ▸ hov w' v' h) hPt.att.1 hj' hu]
    exact hSep w' h v' j' u (e ▸ hj') hu
  have hle : ∀ i j', ν i j' ≤ hodgeTateWeights r j' := fun i j' => by
    rw [hU]; exact Finset.single_le_sum (fun i _ => Multiset.zero_le _) (Finset.mem_univ i)
  have hW : ∀ i, RegularReciprocity.World.WtI (W := RegularReciprocity.W0) ι {σ i} (wt' i) (ν i) := by
    intro i
    obtain ⟨hrk, ha, hr, hpo, hss, hmt⟩ := hσ i
    refine hEnd p (d i) k ι (σ i) (wt' i) (ν i) (ρ i) ⟨inferInstance, inferInstance⟩ hrk ha hr hpo hss hmt (hν i) ?_
    · intro c hc j'
      rcases sep_at hPLC T hHalf (hodgeTateWeights r) hT c hc j' with h | h
      · exact Or.inl (isSeparatedProgressionFree_of_le h (hle i j'))
      · exact Or.inr (isSeparatedProgressionFree_of_le h (hle i _))
  have e1 := hlast ν hW j
  rw [← hodgeTateWeights_eq hLPolynomialBoundOfNewton v.max (hov w v hw) hPt.att.1 hj hwt, hU]
  exact e1

end NonPolarizableAndCovers.SeparatedTensorWeights
theorem NonPolarizableAndCovers.galoisExactWeightsConclusion_holds : NonPolarizableAndCovers.EndGaloisImplication := NonPolarizableAndCovers.SeparatedTensorWeights.galoisExactWeightsConclusion_holds₂
end
end
section
open scoped Matrix Classical Topology
open Matrix
noncomputable section
namespace NonPolarizableAndCovers.BurnsideDiagonalOpen
open PadicHodge PadicHodge.G
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem eig {k : RegularReciprocity.St.Kind} {K : DworkFamily.St.Fld} {μ : RegularReciprocity.HTw p} {ρ : DworkFamily.St.Rep p n} (hg : RegularReciprocity.Geo k K μ ρ)
    (j : DworkFamily.St.Qb →+* DworkFamily.St.Ql p) : ∃ P : Ideal DworkFamily.St.Zb, P.IsMaximal ∧ (p : DworkFamily.St.Zb) ∈ P ∧ LocalLiftingRing.Induces j P ∧
      ∃ a : Fin n → ℤ, Finset.univ.val.map a = μ j ∧ PadicHodge.W.HasWeightEigenbasis₂ (DworkFamily.St.pullbackToLocalGalois j ρ) 1 a := by
  obtain ⟨P, hP, hp, hj⟩ := NonPolarizableAndCovers.WeightsAtEmbedding.ind_ex' j
  obtain ⟨hD, hH⟩ := (hg.loc P hP hp).2 j hj
  exact ⟨P, hP, hp, hj, PadicHodge.W.exists_hodgeTateBasis_of_card_eq hD.1.1 hH (hg.card j)⟩

theorem continuous_coeffEmbedding : Continuous (cA (p := p)) := UniformSpace.Completion.continuous_coe _

theorem diag_open {L : DworkFamily.St.Fld} (hL : FiniteDimensional ℚ L) {ρ : DworkFamily.St.Rep p n} (hρ : DworkFamily.St.IsRep L ρ)
    (A : GL (Fin n) ℂ_[p]) : ∃ L' : DworkFamily.St.Fld, L ≤ L' ∧ FiniteDimensional ℚ L' ∧
      ∀ g ∈ DworkFamily.St.Gal L', ∀ k, (A⁻¹.val * (ρ g).val.map (cA (p := p)) * A.val) k k ≠ 0 := by
  have hopen : IsOpen (DworkFamily.St.Gal L : Set DworkFamily.St.AbsGaloisRat) := IntermediateField.fixingSubgroup_isOpen L
  have hc : ContinuousOn (fun g => A⁻¹.val * (ρ g).val.map (cA (p := p)) * A.val) (DworkFamily.St.Gal L) :=
    (continuousOn_const.mul ((Continuous.matrix_map continuous_id continuous_coeffEmbedding).comp_continuousOn hρ.2)).mul
      continuousOn_const
  have h1 : ∀ k, {g : DworkFamily.St.AbsGaloisRat | (A⁻¹.val * (ρ g).val.map (cA (p := p)) * A.val) k k ≠ 0} ∈ 𝓝 1 := by
    intro k
    have hca := (hc.continuousAt (hopen.mem_nhds (DworkFamily.St.Gal L).one_mem))
    have hcak : ContinuousAt (fun g => (A⁻¹.val * (ρ g).val.map (cA (p := p)) * A.val) k k) 1 :=
      (continuous_apply k).continuousAt.comp ((continuous_apply k).continuousAt.comp hca)
    refine hcak.preimage_mem_nhds (isOpen_ne.mem_nhds ?_)
    rw [NonPolarizableAndCovers.GrothendieckMonodromy₂.rep_one hρ]
    simp
  have h2 := Filter.iInter_mem.2 h1
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ DworkFamily.St.Qb _).1 h2
  refine ⟨L ⊔ E, le_sup_left, inferInstance, fun g hg k => ?_⟩
  have : g ∈ E.fixingSubgroup := IntermediateField.fixingSubgroup_le le_sup_right hg
  exact Set.mem_iInter.1 (hsub this) k

theorem burnside_stable_subspace_eq_bot_or_top {L : DworkFamily.St.Fld} {ρ : DworkFamily.St.Rep p n} (hρ : DworkFamily.St.IsRep L ρ) (hirr : RegularReciprocity.St.Irr L ρ)
    (X : Submodule ℂ_[p] (Fin n → ℂ_[p])) (hX : ∀ g ∈ DworkFamily.St.Gal L, ∀ y ∈ X, (ρ g).val.map (cA (p := p)) *ᵥ y ∈ X) :
    X = ⊥ ∨ X = ⊤ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Or.inl (eq_bot_iff.2 fun y _ => (Submodule.mem_bot _).2 (Subsingleton.elim _ _))
  let gH : DworkFamily.St.Gal L →* GL (Fin n) (DworkFamily.St.Ql p) := MonoidHom.mk' (fun g => ρ g.1) fun a b => hρ.1 a.1 a.2 b.1 b.2
  have hb := AutomorphyLifting.Q.BurnsideAndUltralimits.burnside_span_eq_top_of_irreducible hn (H := gH.range)
    (fun V hV => hirr V fun h hh v hv => hV _ ⟨⟨h, hh⟩, rfl⟩ v hv)
  have hall : ∀ M ∈ Submodule.span (DworkFamily.St.Ql p) ((fun g : GL (Fin n) (DworkFamily.St.Ql p) => g.val) '' (gH.range : Set _)),
      ∀ y ∈ X, M.map (cA (p := p)) *ᵥ y ∈ X := by
    intro M hM
    induction hM using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨_, ⟨g, rfl⟩, rfl⟩ := hx
      exact hX g.1 g.2
    | zero => intro y _; rw [Matrix.map_zero _ (map_zero _), zero_mulVec]; exact X.zero_mem
    | add x z _ _ hx hz =>
      intro y hy; rw [Matrix.map_add _ (map_add _), add_mulVec]; exact X.add_mem (hx y hy) (hz y hy)
    | smul c x _ hx =>
      intro y hy
      have e : (c • x).map (cA (p := p)) = cA c • x.map (cA (p := p)) := by ext i k; simp
      rw [e, smul_mulVec]; exact X.smul_mem _ (hx y hy)
  by_cases h0 : X = ⊥
  · exact Or.inl h0
  refine Or.inr ?_
  obtain ⟨y, hy, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨v, hv⟩ : ∃ v, y v ≠ 0 := by
    by_contra hc; push Not at hc; exact hne (funext hc)
  refine eq_top_iff.2 fun z _ => NonPolarizableAndCovers.DifferenceEntryParts.mem_of_parts X z fun u => X.smul_mem _ ?_
  have h1 := hall (single u v 1) (hb ▸ Submodule.mem_top) y hy
  have e : (single u v (1 : DworkFamily.St.Ql p)).map (cA (p := p)) *ᵥ y = y v • Pi.single u 1 := by
    ext i
    simp only [Matrix.map_apply, mulVec, dotProduct, single_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    by_cases hi : u = i
    · subst hi; simp
    · simp [hi, Ne.symm hi]
  rw [e] at h1
  have := X.smul_mem (y v)⁻¹ h1
  rwa [smul_smul, inv_mul_cancel₀ hv, one_smul] at this

end NonPolarizableAndCovers.BurnsideDiagonalOpen
end
end
section
open scoped Matrix Classical
open Matrix
noncomputable section
namespace NonPolarizableAndCovers.ConjugateIrreducibility
open PadicHodge PadicHodge.G
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def cj (A : GL (Fin n) ℂ_[p]) (ρ : DworkFamily.St.Rep p n) (g : DworkFamily.St.AbsGaloisRat) : Matrix (Fin n) (Fin n) ℂ_[p] :=
  A⁻¹.val * (ρ g).val.map (cA (p := p)) * A.val

theorem conj_mul_conj_inv {L : DworkFamily.St.Fld} {ρ : DworkFamily.St.Rep p n} (hρ : DworkFamily.St.IsRep L ρ) (A : GL (Fin n) ℂ_[p]) {g : DworkFamily.St.AbsGaloisRat}
    (hg : g ∈ DworkFamily.St.Gal L) : cj A ρ g * cj A ρ g⁻¹ = 1 := by
  have h1 : (ρ g).val * (ρ g⁻¹).val = 1 := by
    rw [← Units.val_mul, ← hρ.1 g hg g⁻¹ ((DworkFamily.St.Gal L).inv_mem hg), mul_inv_cancel, NonPolarizableAndCovers.GrothendieckMonodromy₂.rep_one hρ, Units.val_one]
  have h2 : (ρ g).val.map (cA (p := p)) * (ρ g⁻¹).val.map (cA (p := p)) = 1 := by
    rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _)]
  unfold cj
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc A.val A⁻¹.val, Units.mul_inv, Matrix.one_mul, ← Matrix.mul_assoc _ _ A.val, h2,
    Matrix.one_mul, Units.inv_mul]

theorem cj_stable_eq_bot_or_top {L : DworkFamily.St.Fld} {ρ : DworkFamily.St.Rep p n} (hρ : DworkFamily.St.IsRep L ρ) (hirr : RegularReciprocity.St.Irr L ρ) (A : GL (Fin n) ℂ_[p])
    (X : Submodule ℂ_[p] (Fin n → ℂ_[p])) (hX : ∀ g ∈ DworkFamily.St.Gal L, ∀ y ∈ X, cj A ρ g *ᵥ y ∈ X) : X = ⊥ ∨ X = ⊤ := by
  let Y := X.map (Matrix.toLin' A.val)
  have hY : ∀ g ∈ DworkFamily.St.Gal L, ∀ y ∈ Y, (ρ g).val.map (cA (p := p)) *ᵥ y ∈ Y := by
    rintro g hg _ ⟨x, hx, rfl⟩
    refine ⟨cj A ρ g *ᵥ x, hX g hg x hx, ?_⟩
    change A.val *ᵥ (cj A ρ g *ᵥ x) = (ρ g).val.map (cA (p := p)) *ᵥ (A.val *ᵥ x)
    rw [mulVec_mulVec, mulVec_mulVec, cj]
    simp only [← Matrix.mul_assoc]
    rw [Units.mul_inv, Matrix.one_mul]
  have back : ∀ x, A.val *ᵥ x ∈ Y → x ∈ X := by
    intro x ⟨x', hx', e⟩
    change A.val *ᵥ x' = A.val *ᵥ x at e
    have := congrArg (fun v => A⁻¹.val *ᵥ v) e
    simp only [mulVec_mulVec, Units.inv_mul, one_mulVec] at this
    exact this ▸ hx'
  rcases NonPolarizableAndCovers.BurnsideDiagonalOpen.burnside_stable_subspace_eq_bot_or_top hρ hirr Y hY with h | h
  · refine Or.inl (eq_bot_iff.2 fun x hx => ?_)
    have : A.val *ᵥ x ∈ Y := ⟨x, hx, rfl⟩
    rw [h, Submodule.mem_bot] at this
    have := congrArg (fun v => A⁻¹.val *ᵥ v) this
    simp only [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] at this
    exact (Submodule.mem_bot _).2 this
  · exact Or.inr (eq_top_iff.2 fun x _ => back x (h ▸ Submodule.mem_top))

end NonPolarizableAndCovers.ConjugateIrreducibility
end
end
section
open scoped Matrix Classical
open Matrix
noncomputable section
namespace NonPolarizableAndCovers.TensorProductModel
open PadicHodge PadicHodge.G NonPolarizableAndCovers.TateSeparationTensor NonPolarizableAndCovers.SemilinearDiagonalAction NonPolarizableAndCovers.ConjugateIrreducibility NonPolarizableAndCovers.StablePartDecomposition NonPolarizableAndCovers.DifferenceEntryParts NonPolarizableAndCovers.MatrixEntryThetaRows
variable {p : ℕ} [Fact p.Prime] {n m : ℕ}

theorem isRep_le {K L : DworkFamily.St.Fld} {ρ : DworkFamily.St.Rep p n} (h : DworkFamily.St.IsRep K ρ) (hKL : K ≤ L) : DworkFamily.St.IsRep L ρ :=
  ⟨fun a ha b hb => h.1 a (IntermediateField.fixingSubgroup_le hKL ha) b (IntermediateField.fixingSubgroup_le hKL hb),
    h.2.mono (IntermediateField.fixingSubgroup_le hKL)⟩

theorem parts_tens {T : Submodule (Qp p) (Matrix (Fin n) (Fin m) (Qp p))} {A : GL (Fin n) ℂ_[p]} {B : GL (Fin m) ℂ_[p]}
    {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) {a : Fin n → ℤ} {b : Fin m → ℤ}
    (hD : NonPolarizableAndCovers.HasDistinctDifferences (Finset.univ.val.map a + Finset.univ.val.map b))
    (hsemi : ∀ g ∈ U, ∀ Z ∈ EigenCoordinateSubspace T A B, fZ a b g Z ∈ EigenCoordinateSubspace T A B) :
    ∀ Z ∈ EigenCoordinateSubspace T A B, ∀ q : Fin n × Fin m, rectEntryLinearMap q Z • single q.1 q.2 (1 : ℂ_[p]) ∈ EigenCoordinateSubspace T A B := by
  intro Z hZ q
  refine coord_part (J := U) rectEntryLinearMap (fun q => single q.1 q.2 1) ⊤ (EigenCoordinateSubspace T A B) le_top (fun _ => trivial)
      rectEntryLinearMap_single (fun y _ hy => by ext i k; exact hy (i, k)) (fun g Z => fZ a b g.1 Z)
      (fun g q z => eC g.1 ^ (-(a q.1 + b q.2)) * σC g.1 z) (fun _ _ => by rw [map_zero, mul_zero])
      (fun g Z hZ => hsemi g.1 g.2 Z hZ) (fun g Z _ q => rfl) q ?_ Z hZ
  intro w' hw' z hz
  have hne : a q.1 + b q.2 ≠ a w'.1 + b w'.2 := fun e => hw' (by
    obtain ⟨h1, h2⟩ := NonPolarizableAndCovers.DistinctWeightDifferences.pair_inj hD e; exact Prod.ext h1.symm h2.symm)
  obtain ⟨g, hg, hne⟩ := tate_sep hU hne hz
  refine ⟨⟨g, hg⟩, ?_⟩
  change eC g ^ (-(a q.1 + b q.2)) * σC g z ≠ eC g ^ (-(a w'.1 + b w'.2)) * σC g 1 * z
  rw [map_one, mul_one]; exact hne

theorem tens_model {K L : DworkFamily.St.Fld} (hKL : K ≤ L) (hL : FiniteDimensional ℚ L) {μ ν : RegularReciprocity.HTw p}
    {ρ : DworkFamily.St.Rep p n} {σ : DworkFamily.St.Rep p m} {j : DworkFamily.St.Qb →+* DworkFamily.St.Ql p} (hgρ : RegularReciprocity.Geo .dR K μ ρ)
    (hgσ : RegularReciprocity.Geo .dR K ν σ) (hiρ : RegularReciprocity.StrIrr K ρ) (hiσ : RegularReciprocity.StrIrr K σ) (hD : NonPolarizableAndCovers.HasDistinctDifferences (μ j + ν j))
    (T : Submodule (Qp p) (Matrix (Fin n) (Fin m) (Qp p)))
    (hT : ∀ g ∈ DworkFamily.St.Gal L, ∀ Y ∈ T, (ρ g).val * Y * (σ g).valᵀ ∈ T) : T = ⊥ ∨ T = ⊤ := by
  have := hL
  obtain ⟨P, -, -, hj, a, ha, hHa⟩ := NonPolarizableAndCovers.BurnsideDiagonalOpen.eig hgρ j
  obtain ⟨-, -, -, -, b, hb, hHb⟩ := NonPolarizableAndCovers.BurnsideDiagonalOpen.eig hgσ j
  obtain ⟨Ua, A, hUa, hA⟩ := hHa
  obtain ⟨Ub, B, hUb, hB⟩ := hHb
  obtain ⟨U, hU, hlin, hsemi⟩ := semi hj T hT hUa hUb A B hA hB
  rw [← ha, ← hb] at hD
  have hparts := parts_tens hU hD hsemi
  have ha' := NonPolarizableAndCovers.DistinctWeightDifferences.difF_cast_of_difM (C := ℂ_[p]) (Multiset.le_add_right _ _) hD
  have hb' := NonPolarizableAndCovers.DistinctWeightDifferences.difF_cast_of_difM (C := ℂ_[p]) (Multiset.le_add_left _ _) hD
  have hθ1 := theta_row hparts (fun i => (a i : ℂ_[p]))
  have hθ2 := theta_col hparts (fun k => (b k : ℂ_[p]))
  have hρL := isRep_le hgρ.rep hKL
  obtain ⟨L1, hLL1, hL1, hd1⟩ := NonPolarizableAndCovers.BurnsideDiagonalOpen.diag_open hL hρL A
  obtain ⟨L2, hL1L2, hL2, hd2⟩ := NonPolarizableAndCovers.BurnsideDiagonalOpen.diag_open hL1 (isRep_le hgσ.rep (hKL.trans hLL1)) B
  have hK2 : K ≤ L2 := hKL.trans (hLL1.trans hL1L2)
  have hρ2 := isRep_le hgρ.rep hK2
  have hσ2 := isRep_le hgσ.rep hK2
  have hG2 : DworkFamily.St.Gal L2 ≤ DworkFamily.St.Gal L := IntermediateField.fixingSubgroup_le (hLL1.trans hL1L2)
  let Gp : Set (Matrix (Fin n) (Fin n) ℂ_[p] × Matrix (Fin m) (Fin m) ℂ_[p]) :=
    {q | ∃ g ∈ DworkFamily.St.Gal L2, q = (cj A ρ g, cj B σ g)}
  have hinv : ∀ q ∈ Gp, ∃ q' ∈ Gp, q.1 * q'.1 = 1 ∧ q.2 * q'.2 = 1 := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨_, ⟨g⁻¹, (DworkFamily.St.Gal L2).inv_mem hg, rfl⟩, conj_mul_conj_inv hρ2 A hg, conj_mul_conj_inv hσ2 B hg⟩
  have hS : ∀ q ∈ Gp, ∀ Z ∈ EigenCoordinateSubspace T A B, q.1 * Z * q.2ᵀ ∈ EigenCoordinateSubspace T A B := by
    rintro _ ⟨g, hg, rfl⟩ Z hZ
    exact hlin g (hG2 hg) Z hZ
  have hrow := NonPolarizableAndCovers.LieAlgebraStability.lie_row (EigenCoordinateSubspace T A B) ha' (fun Z hZ => hθ1 Z hZ) Gp hinv hS
    (by rintro _ ⟨g, hg, rfl⟩ k; exact hd1 g (IntermediateField.fixingSubgroup_le hL1L2 hg) k)
    (fun X hX => cj_stable_eq_bot_or_top hρ2 (hiρ L2 hK2 hL2) A X fun g hg y hy => hX _ ⟨g, hg, rfl⟩ y hy)
  have hcol := NonPolarizableAndCovers.LieAlgebraStability.lie_col (EigenCoordinateSubspace T A B) hb' (fun Z hZ => hθ2 Z hZ) Gp hinv hS
    (by rintro _ ⟨g, hg, rfl⟩ k; exact hd2 g hg k)
    (fun X hX => cj_stable_eq_bot_or_top hσ2 (hiσ L2 hK2 hL2) B X fun g hg y hy => hX _ ⟨g, hg, rfl⟩ y hy)
  exact T_of_S (NonPolarizableAndCovers.MatrixSubspaceDichotomy.tens_full (EigenCoordinateSubspace T A B) hrow hcol fun Z hZ i k => hparts Z hZ (i, k))

end NonPolarizableAndCovers.TensorProductModel
end
end
section
open scoped Matrix Classical
open Matrix
noncomputable section
namespace NonPolarizableAndCovers.SymmetricSquareModel
open PadicHodge PadicHodge.G NonPolarizableAndCovers.TateSeparationTensor NonPolarizableAndCovers.SemilinearDiagonalAction NonPolarizableAndCovers.ConjugateIrreducibility NonPolarizableAndCovers.StablePartDecomposition NonPolarizableAndCovers.DifferenceEntryParts NonPolarizableAndCovers.MatrixEntryThetaRows NonPolarizableAndCovers.SymAltSurjection NonPolarizableAndCovers.MatrixSubspaceDichotomy
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem T_bot {m : ℕ} {T : Submodule (Qp p) (Matrix (Fin n) (Fin m) (Qp p))} {A : GL (Fin n) ℂ_[p]}
    {B : GL (Fin m) ℂ_[p]} (h : EigenCoordinateSubspace T A B = ⊥) : T = ⊥ := by
  refine eq_bot_iff.2 fun Y hY => (Submodule.mem_bot _).2 (cM_inj ?_)
  have h1 : A⁻¹.val * cM Y * (B⁻¹.val)ᵀ ∈ EigenCoordinateSubspace T A B := by
    rw [EigenCoordinateSubspace, Submodule.mem_comap, mulLeftMulTranspose_inv]; exact Submodule.subset_span ⟨Y, hY, rfl⟩
  rw [h, Submodule.mem_bot] at h1
  rw [← mulLeftMulTranspose_inv A B (cM Y), h1, map_zero]

theorem cM_transpose {m : ℕ} (Y : Matrix (Fin n) (Fin m) (Qp p)) : (cM Y)ᵀ = cM Yᵀ := rfl

theorem inv_conj (A : GL (Fin n) ℂ_[p]) (Z : Matrix (Fin n) (Fin n) ℂ_[p]) :
    A⁻¹.val * mulLeftMulTranspose A.val A.val Z * (A⁻¹.val)ᵀ = Z := by
  rw [zL_eq_mul_mul_transpose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc A⁻¹.val, Units.inv_mul, Matrix.one_mul, ← transpose_mul, Units.inv_mul, transpose_one,
    Matrix.mul_one]

theorem eigenCoordinates_le_symmetric {T : Submodule (Qp p) (Matrix (Fin n) (Fin n) (Qp p))} (hTs : T ≤ symmetricMatrixSubmodule) (A : GL (Fin n) ℂ_[p]) :
    EigenCoordinateSubspace T A A ≤ symmetricMatrixSubmodule := by
  have hTC : SpanOverCp T ≤ symmetricMatrixSubmodule := Submodule.span_le.2 (by
    rintro _ ⟨Y, hY, rfl⟩
    change (cM Y)ᵀ = cM Y
    rw [cM_transpose, show Yᵀ = Y from hTs hY])
  intro Z hZ
  rw [← inv_conj A Z]
  exact mul_mul_transpose_mem_symmetric (hTC hZ)

theorem diagonal_mul_eS_add_eS_mul_diagonal {C : Type} [Field C] (a : Fin n → C) (q : ILe n) :
    diagonal a * NonPolarizableAndCovers.SymAltSurjection.eS q + NonPolarizableAndCovers.SymAltSurjection.eS q * diagonal a =
      (a q.1.1 + a q.1.2) • (NonPolarizableAndCovers.SymAltSurjection.eS q : Matrix (Fin n) (Fin n) C) := by
  unfold NonPolarizableAndCovers.SymAltSurjection.eS
  by_cases h : q.1.1 = q.1.2
  · rw [if_pos h, add_zero, diag_mul_single, single_mul_diag, ← h, add_smul]
  · rw [if_neg h, Matrix.mul_add, Matrix.add_mul, diag_mul_single, diag_mul_single, single_mul_diag, single_mul_diag,
      smul_add, add_smul, add_smul]
    abel

theorem parts_sym {T : Submodule (Qp p) (Matrix (Fin n) (Fin n) (Qp p))} {A : GL (Fin n) ℂ_[p]}
    {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) {a : Fin n → ℤ} (hD : NonPolarizableAndCovers.HasDistinctDifferences (Finset.univ.val.map a))
    (hsemi : ∀ g ∈ U, ∀ Z ∈ EigenCoordinateSubspace T A A, fZ a a g Z ∈ EigenCoordinateSubspace T A A) (hsym : EigenCoordinateSubspace T A A ≤ symmetricMatrixSubmodule) :
    ∀ Z ∈ EigenCoordinateSubspace T A A, ∀ q : ILe n, upperEntryLinearMap q Z • (NonPolarizableAndCovers.SymAltSurjection.eS q : Matrix (Fin n) (Fin n) ℂ_[p]) ∈ EigenCoordinateSubspace T A A := by
  intro Z hZ q
  refine coord_part (J := U) upperEntryLinearMap NonPolarizableAndCovers.SymAltSurjection.eS symmetricMatrixSubmodule (EigenCoordinateSubspace T A A) hsym eS_mem_symmetricMatrixSubmodule entS_eS eq_zero_of_symmetric_of_upperEntry_eq_zero (fun g Z => fZ a a g.1 Z)
      (fun g q z => eC g.1 ^ (-(a q.1.1 + a q.1.2)) * σC g.1 z) (fun _ _ => by rw [map_zero, mul_zero])
      (fun g Z hZ => hsemi g.1 g.2 Z hZ) (fun g Z _ q => rfl) q ?_ Z hZ
  intro w' hw' z hz
  have hne : a q.1.1 + a q.1.2 ≠ a w'.1.1 + a w'.1.2 := by
    intro e
    apply hw'
    rcases NonPolarizableAndCovers.DistinctWeightDifferences.sym_inj hD e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext h1.symm h2.symm)
    · have c1 := q.2
      have c2 := w'.2
      have e1 : q.1.1 = q.1.2 := le_antisymm c1 (by rw [h2, h1]; exact c2)
      exact Subtype.ext (Prod.ext (by rw [← h2, ← e1]) (by rw [← h1, e1]))
  obtain ⟨g, hg, hne⟩ := tate_sep hU hne hz
  refine ⟨⟨g, hg⟩, ?_⟩
  change eC g ^ (-(a q.1.1 + a q.1.2)) * σC g z ≠ eC g ^ (-(a w'.1.1 + a w'.1.2)) * σC g 1 * z
  rw [map_one, mul_one]; exact hne

theorem theta_sym {C : Type} [Field C] {S : Submodule C (Matrix (Fin n) (Fin n) C)} (hsym : S ≤ symmetricMatrixSubmodule)
    (hparts : ∀ Z ∈ S, ∀ q : ILe n, upperEntryLinearMap q Z • (NonPolarizableAndCovers.SymAltSurjection.eS q : Matrix (Fin n) (Fin n) C) ∈ S)
    (a : Fin n → C) : ∀ Z ∈ S, diagonal a * Z + Z * diagonal a ∈ S := by
  let F : Matrix (Fin n) (Fin n) C →ₗ[C] Matrix (Fin n) (Fin n) C :=
    { toFun := fun Z => diagonal a * Z + Z * diagonal a
      map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul, add_add_add_comm]
      map_smul' := fun c Z => by rw [Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply] }
  exact stable_of_parts upperEntryLinearMap NonPolarizableAndCovers.SymAltSurjection.eS symmetricMatrixSubmodule S hsym eS_mem_symmetricMatrixSubmodule entS_eS eq_zero_of_symmetric_of_upperEntry_eq_zero hparts F
    (fun q => a q.1.1 + a q.1.2) (fun q => diagonal_mul_eS_add_eS_mul_diagonal a q)

theorem proj_sym {C : Type} [Field C] {S : Submodule C (Matrix (Fin n) (Fin n) C)} (hsym : S ≤ symmetricMatrixSubmodule)
    (hparts : ∀ Z ∈ S, ∀ q : ILe n, upperEntryLinearMap q Z • (NonPolarizableAndCovers.SymAltSurjection.eS q : Matrix (Fin n) (Fin n) C) ∈ S) :
    ∀ Z ∈ S, ∀ i k, Z i k ≠ 0 → (sB i k : Matrix (Fin n) (Fin n) C) ∈ S := by
  have key : ∀ Z ∈ S, ∀ i k, i ≤ k → Z i k ≠ 0 → (sB i k : Matrix (Fin n) (Fin n) C) ∈ S := by
    intro Z hZ i k hik hne
    have h1 := S.smul_mem (Z i k)⁻¹ (hparts Z hZ ⟨(i, k), hik⟩)
    rw [smul_smul, show upperEntryLinearMap ⟨(i, k), hik⟩ Z = Z i k from rfl, inv_mul_cancel₀ hne, one_smul] at h1
    unfold NonPolarizableAndCovers.SymAltSurjection.eS at h1
    unfold sB
    by_cases h : i = k
    · subst h
      simp only [if_true, add_zero] at h1
      have := S.smul_mem (2 : C) h1
      rwa [two_smul] at this
    · simpa only [if_neg h] using h1
  intro Z hZ i k hne
  rcases le_total i k with hik | hki
  · exact key Z hZ i k hik hne
  · have hs : Zᵀ = Z := hsym hZ
    rw [sB_symm]
    exact key Z hZ k i hki (by rw [← hs, transpose_apply] at hne; exact hne)

theorem sym_model {K L : DworkFamily.St.Fld} (hKL : K ≤ L) (hL : FiniteDimensional ℚ L) {μ : RegularReciprocity.HTw p}
    {ρ : DworkFamily.St.Rep p n} {j : DworkFamily.St.Qb →+* DworkFamily.St.Ql p} (hg : RegularReciprocity.Geo .dR K μ ρ) (hi : RegularReciprocity.StrIrr K ρ)
    (hD : NonPolarizableAndCovers.HasDistinctDifferences (μ j)) (T : Submodule (Qp p) (Matrix (Fin n) (Fin n) (Qp p))) (hTs : T ≤ symmetricMatrixSubmodule)
    (hT : ∀ g ∈ DworkFamily.St.Gal L, ∀ Y ∈ T, (ρ g).val * Y * (ρ g).valᵀ ∈ T) : T = ⊥ ∨ ∀ Y ∈ symmetricMatrixSubmodule, Y ∈ T := by
  have := hL
  obtain ⟨P, -, -, hj, a, ha, hHa⟩ := NonPolarizableAndCovers.BurnsideDiagonalOpen.eig hg j
  obtain ⟨Ua, A, hUa, hA⟩ := hHa
  obtain ⟨U, hU, hlin, hsemi⟩ := semi hj T hT hUa hUa A A hA hA
  rw [← ha] at hD
  have hsym := eigenCoordinates_le_symmetric hTs A
  have hparts := parts_sym hU hD hsemi hsym
  have ha' := NonPolarizableAndCovers.DistinctWeightDifferences.difF_cast_of_difM (C := ℂ_[p]) le_rfl hD
  have hθ := theta_sym hsym hparts (fun i => (a i : ℂ_[p]))
  have hρL := NonPolarizableAndCovers.TensorProductModel.isRep_le hg.rep hKL
  obtain ⟨L2, hLL2, hL2, hd2⟩ := NonPolarizableAndCovers.BurnsideDiagonalOpen.diag_open hL hρL A
  have hK2 : K ≤ L2 := hKL.trans hLL2
  have hρ2 := NonPolarizableAndCovers.TensorProductModel.isRep_le hg.rep hK2
  have hG2 : DworkFamily.St.Gal L2 ≤ DworkFamily.St.Gal L := IntermediateField.fixingSubgroup_le hLL2
  let G : Set (Matrix (Fin n) (Fin n) ℂ_[p]) := {M | ∃ g ∈ DworkFamily.St.Gal L2, M = cj A ρ g}
  have hmove := NonPolarizableAndCovers.LieAlgebraStability.lie_sym (EigenCoordinateSubspace T A A) ha' hθ G
    (by rintro _ ⟨g, hg, rfl⟩; exact ⟨_, ⟨g⁻¹, (DworkFamily.St.Gal L2).inv_mem hg, rfl⟩, conj_mul_conj_inv hρ2 A hg⟩)
    (by rintro _ ⟨g, hg, rfl⟩ Z hZ; exact hlin g (hG2 hg) Z hZ)
    (by rintro _ ⟨g, hg, rfl⟩ k; exact hd2 g hg k)
    (fun X hX => cj_stable_eq_bot_or_top hρ2 (hi L2 hK2 hL2) A X fun g hg y hy => hX _ ⟨g, hg, rfl⟩ y hy)
  rcases sym_full (EigenCoordinateSubspace T A A) hmove (proj_sym hsym hparts) with h | h
  · exact Or.inl (T_bot h)
  · refine Or.inr fun Y hY => mem_of_mem_span_baseChange T Y ?_
    have hs : (A⁻¹.val * cM Y * (A⁻¹.val)ᵀ)ᵀ = A⁻¹.val * cM Y * (A⁻¹.val)ᵀ :=
      mul_mul_transpose_mem_symmetric (show cM Y ∈ symmetricMatrixSubmodule from show (cM Y)ᵀ = cM Y by rw [cM_transpose, show Yᵀ = Y from hY])
    have := h _ hs
    rw [EigenCoordinateSubspace, Submodule.mem_comap, mulLeftMulTranspose_inv] at this
    exact this

end NonPolarizableAndCovers.SymmetricSquareModel
end
end
section
open scoped Matrix Classical
open Matrix
noncomputable section
namespace NonPolarizableAndCovers.AlternatingSquareModel
open PadicHodge PadicHodge.G NonPolarizableAndCovers.TateSeparationTensor NonPolarizableAndCovers.SemilinearDiagonalAction NonPolarizableAndCovers.ConjugateIrreducibility NonPolarizableAndCovers.StablePartDecomposition NonPolarizableAndCovers.DifferenceEntryParts NonPolarizableAndCovers.MatrixEntryThetaRows NonPolarizableAndCovers.SymAltSurjection NonPolarizableAndCovers.MatrixSubspaceDichotomy NonPolarizableAndCovers.SymmetricSquareModel
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem eigenCoordinates_le_alternating {T : Submodule (Qp p) (Matrix (Fin n) (Fin n) (Qp p))} (hTa : T ≤ alternatingMatrixSubmodule) (A : GL (Fin n) ℂ_[p]) :
    EigenCoordinateSubspace T A A ≤ alternatingMatrixSubmodule := by
  have hTC : SpanOverCp T ≤ alternatingMatrixSubmodule := Submodule.span_le.2 (by
    rintro _ ⟨Y, hY, rfl⟩
    change (cM Y)ᵀ = -cM Y
    rw [cM_transpose, show Yᵀ = -Y from hTa hY]
    ext i k; simp [NonPolarizableAndCovers.TateSeparationTensor.cM])
  intro Z hZ
  rw [← inv_conj A Z]
  exact mul_mul_transpose_mem_alternating (hTC hZ)

theorem diagonal_mul_eA_add_eA_mul_diagonal {C : Type} [Field C] (a : Fin n → C) (q : ILt n) :
    diagonal a * NonPolarizableAndCovers.SymAltSurjection.eA q + NonPolarizableAndCovers.SymAltSurjection.eA q * diagonal a =
      (a q.1.1 + a q.1.2) • (NonPolarizableAndCovers.SymAltSurjection.eA q : Matrix (Fin n) (Fin n) C) := by
  unfold NonPolarizableAndCovers.SymAltSurjection.eA
  rw [Matrix.mul_sub, Matrix.sub_mul, diag_mul_single, diag_mul_single, single_mul_diag, single_mul_diag,
    smul_sub, add_smul, add_smul]
  abel

theorem parts_alt {T : Submodule (Qp p) (Matrix (Fin n) (Fin n) (Qp p))} {A : GL (Fin n) ℂ_[p]}
    {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) {a : Fin n → ℤ} (hD : NonPolarizableAndCovers.HasDistinctDifferences (Finset.univ.val.map a))
    (hsemi : ∀ g ∈ U, ∀ Z ∈ EigenCoordinateSubspace T A A, fZ a a g Z ∈ EigenCoordinateSubspace T A A) (halt : EigenCoordinateSubspace T A A ≤ alternatingMatrixSubmodule) :
    ∀ Z ∈ EigenCoordinateSubspace T A A, ∀ q : ILt n, strictUpperEntryLinearMap q Z • (NonPolarizableAndCovers.SymAltSurjection.eA q : Matrix (Fin n) (Fin n) ℂ_[p]) ∈ EigenCoordinateSubspace T A A := by
  intro Z hZ q
  refine coord_part (J := U) strictUpperEntryLinearMap NonPolarizableAndCovers.SymAltSurjection.eA alternatingMatrixSubmodule (EigenCoordinateSubspace T A A) halt eA_mem_alternatingMatrixSubmodule entA_eA eq_zero_of_alternating_of_strictUpperEntry_eq_zero (fun g Z => fZ a a g.1 Z)
      (fun g q z => eC g.1 ^ (-(a q.1.1 + a q.1.2)) * σC g.1 z) (fun _ _ => by rw [map_zero, mul_zero])
      (fun g Z hZ => hsemi g.1 g.2 Z hZ) (fun g Z _ q => rfl) q ?_ Z hZ
  intro w' hw' z hz
  have hne : a q.1.1 + a q.1.2 ≠ a w'.1.1 + a w'.1.2 := by
    intro e
    apply hw'
    rcases NonPolarizableAndCovers.DistinctWeightDifferences.sym_inj hD e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext h1.symm h2.symm)
    · have c1 := q.2
      have c2 := w'.2
      rw [h1, h2] at c1
      exact absurd (c1.trans c2) (lt_irrefl _)
  obtain ⟨g, hg, hne⟩ := tate_sep hU hne hz
  refine ⟨⟨g, hg⟩, ?_⟩
  change eC g ^ (-(a q.1.1 + a q.1.2)) * σC g z ≠ eC g ^ (-(a w'.1.1 + a w'.1.2)) * σC g 1 * z
  rw [map_one, mul_one]; exact hne

theorem theta_alt {C : Type} [Field C] [CharZero C] {S : Submodule C (Matrix (Fin n) (Fin n) C)} (halt : S ≤ alternatingMatrixSubmodule)
    (hparts : ∀ Z ∈ S, ∀ q : ILt n, strictUpperEntryLinearMap q Z • (NonPolarizableAndCovers.SymAltSurjection.eA q : Matrix (Fin n) (Fin n) C) ∈ S)
    (a : Fin n → C) : ∀ Z ∈ S, diagonal a * Z + Z * diagonal a ∈ S := by
  let F : Matrix (Fin n) (Fin n) C →ₗ[C] Matrix (Fin n) (Fin n) C :=
    { toFun := fun Z => diagonal a * Z + Z * diagonal a
      map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul, add_add_add_comm]
      map_smul' := fun c Z => by rw [Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply] }
  exact stable_of_parts strictUpperEntryLinearMap NonPolarizableAndCovers.SymAltSurjection.eA alternatingMatrixSubmodule S halt eA_mem_alternatingMatrixSubmodule entA_eA eq_zero_of_alternating_of_strictUpperEntry_eq_zero hparts F
    (fun q => a q.1.1 + a q.1.2) (fun q => diagonal_mul_eA_add_eA_mul_diagonal a q)

theorem proj_alt {C : Type} [Field C] [CharZero C] {S : Submodule C (Matrix (Fin n) (Fin n) C)} (halt : S ≤ alternatingMatrixSubmodule)
    (hparts : ∀ Z ∈ S, ∀ q : ILt n, strictUpperEntryLinearMap q Z • (NonPolarizableAndCovers.SymAltSurjection.eA q : Matrix (Fin n) (Fin n) C) ∈ S) :
    ∀ Z ∈ S, ∀ i k, Z i k ≠ 0 → (aB i k : Matrix (Fin n) (Fin n) C) ∈ S := by
  have key : ∀ Z ∈ S, ∀ i k, i < k → Z i k ≠ 0 → (aB i k : Matrix (Fin n) (Fin n) C) ∈ S := by
    intro Z hZ i k hik hne
    have h1 := S.smul_mem (Z i k)⁻¹ (hparts Z hZ ⟨(i, k), hik⟩)
    rw [smul_smul, show strictUpperEntryLinearMap ⟨(i, k), hik⟩ Z = Z i k from rfl, inv_mul_cancel₀ hne, one_smul] at h1
    exact h1
  intro Z hZ i k hne
  have hs : Zᵀ = -Z := halt hZ
  rcases lt_trichotomy i k with hik | rfl | hki
  · exact key Z hZ i k hik hne
  · exfalso
    have := congrFun (congrFun hs i) i
    simp only [transpose_apply, Matrix.neg_apply] at this
    exact hne (by linear_combination this / 2)
  · refine aB_neg_mem S (key Z hZ k i hki ?_)
    have := congrFun (congrFun hs i) k
    simp only [transpose_apply, Matrix.neg_apply] at this
    rw [this]; exact neg_ne_zero.2 hne

theorem alt_model {K L : DworkFamily.St.Fld} (hKL : K ≤ L) (hL : FiniteDimensional ℚ L) {μ : RegularReciprocity.HTw p}
    {ρ : DworkFamily.St.Rep p n} {j : DworkFamily.St.Qb →+* DworkFamily.St.Ql p} (hg : RegularReciprocity.Geo .dR K μ ρ) (hi : RegularReciprocity.StrIrr K ρ)
    (hD : NonPolarizableAndCovers.HasDistinctDifferences (μ j)) (T : Submodule (Qp p) (Matrix (Fin n) (Fin n) (Qp p))) (hTa : T ≤ alternatingMatrixSubmodule)
    (hT : ∀ g ∈ DworkFamily.St.Gal L, ∀ Y ∈ T, (ρ g).val * Y * (ρ g).valᵀ ∈ T) : T = ⊥ ∨ ∀ Y ∈ alternatingMatrixSubmodule, Y ∈ T := by
  have := hL
  obtain ⟨P, -, -, hj, a, ha, hHa⟩ := NonPolarizableAndCovers.BurnsideDiagonalOpen.eig hg j
  obtain ⟨Ua, A, hUa, hA⟩ := hHa
  obtain ⟨U, hU, hlin, hsemi⟩ := semi hj T hT hUa hUa A A hA hA
  rw [← ha] at hD
  have halt := eigenCoordinates_le_alternating hTa A
  have hparts := parts_alt hU hD hsemi halt
  have ha' := NonPolarizableAndCovers.DistinctWeightDifferences.difF_cast_of_difM (C := ℂ_[p]) le_rfl hD
  have hθ := theta_alt halt hparts (fun i => (a i : ℂ_[p]))
  have hρL := NonPolarizableAndCovers.TensorProductModel.isRep_le hg.rep hKL
  obtain ⟨L2, hLL2, hL2, hd2⟩ := NonPolarizableAndCovers.BurnsideDiagonalOpen.diag_open hL hρL A
  have hK2 : K ≤ L2 := hKL.trans hLL2
  have hρ2 := NonPolarizableAndCovers.TensorProductModel.isRep_le hg.rep hK2
  have hG2 : DworkFamily.St.Gal L2 ≤ DworkFamily.St.Gal L := IntermediateField.fixingSubgroup_le hLL2
  let G : Set (Matrix (Fin n) (Fin n) ℂ_[p]) := {M | ∃ g ∈ DworkFamily.St.Gal L2, M = cj A ρ g}
  have hmove := NonPolarizableAndCovers.LieAlgebraStability.lie_sym (EigenCoordinateSubspace T A A) ha' hθ G
    (by rintro _ ⟨g, hg, rfl⟩; exact ⟨_, ⟨g⁻¹, (DworkFamily.St.Gal L2).inv_mem hg, rfl⟩, conj_mul_conj_inv hρ2 A hg⟩)
    (by rintro _ ⟨g, hg, rfl⟩ Z hZ; exact hlin g (hG2 hg) Z hZ)
    (by rintro _ ⟨g, hg, rfl⟩ k; exact hd2 g hg k)
    (fun X hX => cj_stable_eq_bot_or_top hρ2 (hi L2 hK2 hL2) A X fun g hg y hy => hX _ ⟨g, hg, rfl⟩ y hy)
  rcases alt_full (EigenCoordinateSubspace T A A) hmove (proj_alt halt hparts) (fun Z hZ => halt hZ) with h | h
  · exact Or.inl (T_bot h)
  · refine Or.inr fun Y hY => mem_of_mem_span_baseChange T Y ?_
    have hY' : cM Y ∈ alternatingMatrixSubmodule := by
      change (cM Y)ᵀ = -cM Y
      rw [cM_transpose, show Yᵀ = -Y from hY]
      ext i k; simp [NonPolarizableAndCovers.TateSeparationTensor.cM]
    have hs : (A⁻¹.val * cM Y * (A⁻¹.val)ᵀ)ᵀ = -(A⁻¹.val * cM Y * (A⁻¹.val)ᵀ) := mul_mul_transpose_mem_alternating hY'
    have := h _ hs
    rw [EigenCoordinateSubspace, Submodule.mem_comap, mulLeftMulTranspose_inv] at this
    exact this

end NonPolarizableAndCovers.AlternatingSquareModel
end
end
section
open scoped Matrix Classical
open Matrix
noncomputable section
namespace NonPolarizableAndCovers
namespace TensorAndSquareIrreducibility
open NonPolarizableAndCovers.SymAltSurjection NonPolarizableAndCovers.KroneckerSurjection
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem sym_irr {K : DworkFamily.St.Fld} {μ : RegularReciprocity.HTw p} {ρ : DworkFamily.St.Rep p n} {j : DworkFamily.St.Qb →+* DworkFamily.St.Ql p}
    (hg : RegularReciprocity.Geo .dR K μ ρ) (hi : RegularReciprocity.StrIrr K ρ) (hD : NonPolarizableAndCovers.HasDistinctDifferences (μ j)) {a : ℕ} {S : DworkFamily.St.Rep p a}
    (hS : NonPolarizableAndCovers.IsSym (DworkFamily.St.Gal K) ρ S) : RegularReciprocity.StrIrr K S := by
  obtain ⟨e, he⟩ := hS
  intro L hKL hL V hV
  let T := V.map (symmetricMatrixOfCoords e)
  have hTs : T ≤ symmetricMatrixSubmodule := by rintro _ ⟨v, -, rfl⟩; exact symmetricMatrixOfCoords_mem e v
  have hT : ∀ g ∈ DworkFamily.St.Gal L, ∀ Y ∈ T, (ρ g).val * Y * (ρ g).valᵀ ∈ T := by
    rintro g hg _ ⟨v, hv, rfl⟩
    refine ⟨(S g).val *ᵥ v, hV g hg v hv, ?_⟩
    rw [he g (IntermediateField.fixingSubgroup_le hKL hg)]
    exact symmetricMatrixOfCoords_symM_mulVec e _ v
  rcases NonPolarizableAndCovers.SymmetricSquareModel.sym_model hKL hL hg hi hD T hTs hT with h | h
  · refine Or.inl (eq_bot_iff.2 fun v hv => (Submodule.mem_bot _).2 (eq_zero_of_symmetricMatrixOfCoords_eq_zero e ?_))
    have : symmetricMatrixOfCoords e v ∈ T := ⟨v, hv, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact this
  · refine Or.inr (eq_top_iff.2 fun v _ => ?_)
    obtain ⟨v', hv', e'⟩ := h _ (symmetricMatrixOfCoords_mem e v)
    have : v' - v = 0 := eq_zero_of_symmetricMatrixOfCoords_eq_zero e (by rw [map_sub, e', sub_self])
    rw [← sub_eq_zero.1 this]; exact hv'

theorem alt_irr {K : DworkFamily.St.Fld} {μ : RegularReciprocity.HTw p} {ρ : DworkFamily.St.Rep p n} {j : DworkFamily.St.Qb →+* DworkFamily.St.Ql p}
    (hg : RegularReciprocity.Geo .dR K μ ρ) (hi : RegularReciprocity.StrIrr K ρ) (hD : NonPolarizableAndCovers.HasDistinctDifferences (μ j)) {b : ℕ} {A : DworkFamily.St.Rep p b}
    (hA : NonPolarizableAndCovers.IsAlt (DworkFamily.St.Gal K) ρ A) : RegularReciprocity.StrIrr K A := by
  obtain ⟨e, he⟩ := hA
  intro L hKL hL V hV
  let T := V.map (alternatingMatrixOfCoords e)
  have hTa : T ≤ alternatingMatrixSubmodule := by rintro _ ⟨v, -, rfl⟩; exact alternatingMatrixOfCoords_mem e v
  have hT : ∀ g ∈ DworkFamily.St.Gal L, ∀ Y ∈ T, (ρ g).val * Y * (ρ g).valᵀ ∈ T := by
    rintro g hg _ ⟨v, hv, rfl⟩
    refine ⟨(A g).val *ᵥ v, hV g hg v hv, ?_⟩
    rw [he g (IntermediateField.fixingSubgroup_le hKL hg)]
    exact alternatingMatrixOfCoords_altM_mulVec e _ v
  rcases NonPolarizableAndCovers.AlternatingSquareModel.alt_model hKL hL hg hi hD T hTa hT with h | h
  · refine Or.inl (eq_bot_iff.2 fun v hv => (Submodule.mem_bot _).2 (eq_zero_of_alternatingMatrixOfCoords_eq_zero e ?_))
    have : alternatingMatrixOfCoords e v ∈ T := ⟨v, hv, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact this
  · refine Or.inr (eq_top_iff.2 fun v _ => ?_)
    obtain ⟨v', hv', e'⟩ := h _ (alternatingMatrixOfCoords_mem e v)
    have : v' - v = 0 := eq_zero_of_alternatingMatrixOfCoords_eq_zero e (by rw [map_sub, e', sub_self])
    rw [← sub_eq_zero.1 this]; exact hv'

theorem tens_irr {m : ℕ} {K : DworkFamily.St.Fld} {μ ν : RegularReciprocity.HTw p} {ρ : DworkFamily.St.Rep p n} {σ : DworkFamily.St.Rep p m}
    {j : DworkFamily.St.Qb →+* DworkFamily.St.Ql p} (hgρ : RegularReciprocity.Geo .dR K μ ρ) (hiρ : RegularReciprocity.StrIrr K ρ) (hgσ : RegularReciprocity.Geo .dR K ν σ)
    (hiσ : RegularReciprocity.StrIrr K σ) (hD : NonPolarizableAndCovers.HasDistinctDifferences (μ j + ν j)) {τ : DworkFamily.St.Rep p (n * m)}
    (hτ : RegularReciprocity.IsTens (DworkFamily.St.Gal K) ρ σ τ) : RegularReciprocity.StrIrr K τ := by
  intro L hKL hL V hV
  let T := V.map (psi (K := DworkFamily.St.Ql p) (n := n) (m := m))
  have hT : ∀ g ∈ DworkFamily.St.Gal L, ∀ Y ∈ T, (ρ g).val * Y * (σ g).valᵀ ∈ T := by
    rintro g hg _ ⟨v, hv, rfl⟩
    refine ⟨(τ g).val *ᵥ v, hV g hg v hv, ?_⟩
    rw [hτ g (IntermediateField.fixingSubgroup_le hKL hg)]
    exact psi_kron _ _ v
  rcases NonPolarizableAndCovers.TensorProductModel.tens_model hKL hL hgρ hgσ hiρ hiσ hD T hT with h | h
  · refine Or.inl (eq_bot_iff.2 fun v hv => (Submodule.mem_bot _).2 (psi_inj ?_))
    have : psi v ∈ T := ⟨v, hv, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact this
  · refine Or.inr (eq_top_iff.2 fun v _ => ?_)
    obtain ⟨v', hv', e'⟩ := (h ▸ Submodule.mem_top : psi v ∈ T)
    have : v' - v = 0 := psi_inj (by rw [map_sub, e', sub_self])
    rw [← sub_eq_zero.1 this]; exact hv'

end TensorAndSquareIrreducibility

theorem tensorIrreducibility_holds : NonPolarizableAndCovers.TensorIrreducibility := by
  intro p _ n K ρ μ j hK hg hi
  exact ⟨fun hD => ⟨fun a S hS => TensorAndSquareIrreducibility.sym_irr hg hi hD hS, fun b A hA _ => TensorAndSquareIrreducibility.alt_irr hg hi hD hA⟩,
    fun m σ ν τ hgσ hiσ hD hτ => TensorAndSquareIrreducibility.tens_irr hg hi hgσ hiσ hD hτ⟩

end NonPolarizableAndCovers
end
end
