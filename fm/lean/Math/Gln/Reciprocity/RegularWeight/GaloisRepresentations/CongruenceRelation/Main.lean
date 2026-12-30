import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.WeightZeroStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.TraceLimits
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.FromShimuraVariety
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.LocalHeckeElements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.TowerDescent
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.DefiniteGroupConstituents
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Theorems
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.EtaleProperties
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.HeckePolynomialOverP
theorem over_p {k : Fld} [NumberField k] {p : ℕ} {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hw : w ∈ ovP k p) : (p : Zb) ∈ v.P := by
  have : (p : 𝓞 k) ∈ w.asIdeal := hw
  rw [v.ov, Ideal.mem_comap] at this
  simpa using this
theorem hp_map {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (N : ℕ) (w : Pl k) (s : Multiset ℂ) :
    (NormalizedHeckePolynomial N w s).map ι.symm.toRingHom =
      ((s.map fun α => ι.symm ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α)).map fun β => X - C β).prod := by
  simp only [UnitaryTraceFormula.NormalizedHeckePolynomial, Polynomial.map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun α _ => ?_
  simp
end EichlerShimuraIwahori.HeckePolynomialOverP
namespace EichlerShimuraIwahori
open HeckePolynomialOverP
theorem eichlerShimuraWeight_of_rankGeTwo (h2 : EichlerShimuraRankGeTwo) (hD : CrystallineFrobeniusDeterminant) (hC : FramedDeformation.CrystallineBox.CrystallineAnyWeight) (hr : RDw) (hL : ∀ (l : ℕ) [Fact l.Prime], Laws l) : EsW := by
  intro k _ _ p _ ι n P r rc rep ss fr w v hw sph
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · obtain ⟨d1, d2⟩ := hD k p ι 0 P r rc rep ss fr w v hw sph
    refine ⟨d1 rfl, fun j hj f hf => ?_⟩
    have rd := ((hr p k w v (over_p v hw)).2 j hj f hf).1
    have cr := (d1 rfl).2 j hj
    obtain ⟨A, hA⟩ := (hL p).ex _ _ _ f rd cr
    obtain ⟨c1, c2⟩ := d2 j hj f hf A hA
    refine ((hL p).iff _ _ _ f A _ cr.1.1 rd hA).2 ?_
    obtain ⟨α, hα⟩ := Multiset.card_eq_one.1 c1
    rw [hp_map, hα]
    rw [hα] at c2
    simp only [Multiset.map_singleton, Multiset.prod_singleton] at c2 ⊢
    rw [← c2, RingEquiv.symm_apply_apply, map_sub, aeval_X, aeval_C]
    ext a b
    obtain rfl : a = 0 := Fin.ext (by omega)
    obtain rfl : b = 0 := Fin.ext (by omega)
    simp [Matrix.algebraMap_matrix_apply]
  · obtain ⟨a, ha⟩ := rc.1
    exact ⟨(hC k p ι n P a r pos rc ha rep ss fr w v hw sph).1, h2 k p ι n P r rc rep ss fr w v hw sph pos⟩
theorem wdW_of (hE : EsW) (hD : CrystallineFrobeniusDeterminant) (hr : RDw) (hL : ∀ (l : ℕ) [Fact l.Prime], Laws l ∧ CharpolyOfKillingProduct₂ l) : WdW := by
  intro k _ _ p _ ι n P r rc rep ss fr w v hw sph j hj f hf R N g wd hg dg
  obtain ⟨cr, es⟩ := hE k p ι n P r rc rep ss fr w v hw sph
  have rd := ((hr p k w v (over_p v hw)).2 j hj f hf).1
  have cr' := cr.2 j hj
  have fm := (hL p).1.wd _ _ _ f R N g rd cr' wd hg dg
  obtain ⟨c1, c2⟩ := (hD k p ι n P r rc rep ss fr w v hw sph).2 j hj f hf _ fm
  have k1 := ((hL p).1.iff _ _ _ f _ _ cr'.1.1 rd fm).1 (es j hj f hf)
  refine ⟨k1, c2, fun gn => ?_⟩
  set u : ℂ := (SymplecticTransfer.qv w : ℂ) ^ ((((n + 1 : ℕ) : ℂ) - 1) / 2) with hu
  have u0 : u ≠ 0 := by
    rw [hu, Ne, Complex.cpow_eq_zero_iff]
    exact fun h => (SymplecticTransfer.residueCard_pos₃ w).ne' (by exact_mod_cast h.1)
  rw [hp_map] at k1
  have := (hL p).2 (n + 1) (R g) _ (by simpa using c1) k1 (ι.injective (by
    rw [c2, map_multiset_prod, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun α _ => by simp [hu]))) (fun t t1 t2 t3 => by
    have e := gn (t.map fun β => u⁻¹ * ι β) (by simpa using t1) (fun β hβ => by
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hβ
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 (t2 y hy)
      rw [RingEquiv.apply_symm_apply, ← hu, inv_mul_cancel_left₀ u0]
      exact hα) (by
      have h3 := congrArg ι t3
      rw [map_multiset_prod, map_multiset_prod, Multiset.map_map] at h3
      rw [Multiset.prod_map_mul, h3]
      simp only [Function.comp_def, RingEquiv.apply_symm_apply, ← hu]
      rw [Multiset.prod_map_mul]
      simp only [Multiset.map_const', Multiset.prod_replicate, t1, c1, Multiset.map_id']
      rw [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ u0)])
    rw [← e, Multiset.map_map, ← hu]
    conv_lhs => rw [← Multiset.map_id t]
    exact Multiset.map_congr rfl fun β _ => by
      simp only [Function.comp_def, id, mul_inv_cancel_left₀ u0, RingEquiv.symm_apply_apply])
  rw [this, ← hp_map, Polynomial.map_map]
  have : ι.toRingHom.comp ι.symm.toRingHom = RingHom.id _ := RingHom.ext fun x => ι.apply_symm_apply x
  rw [this, Polynomial.map_id]
theorem esD_of (hG : WeakGaloisRepresentationsOfCuspForms) (hD : DOf) (hE : EsW) (hL : ∀ (l : ℕ) [Fact l.Prime], Laws l) : EsD := by
  intro k _ _ p _ ι E₀ n l D Y S lam r w v ρ pos hB bs sp i1 i2 fS off at' hw ⟨w₀, h0, h1, h2⟩ lw sρ
  refine hD k p ι E₀ n l l D D Y S lam r w v w₀ ρ pos hB bs sp i1 i2 fS off at' hw h0 h1 h2 (fun _ _ => rfl) lw sρ ?_
  intro P σ hc hs _ sw aσ
  have rc : P.IsRegularAlgebraicConjSelfDual := ⟨⟨_, hc.2.2⟩, hc.2.1⟩
  obtain ⟨σ', g1, g2, -, g4⟩ := hG k p ι (n + 1) P (Nat.succ_pos n) rc
  have fN : {x : Pl k | ¬ (P.loc x).Sph}.Finite := eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae P)
  have fU := (AttachedGaloisRepresentation.finite_placesOver₄ (k := k) (p := p)).union fN
  have ae : ∀ᶠ x in cofinite, ∀ v' : UnitarySimilitudeShimura.Over k x, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P σ' (NormalizedHeckePolynomial (n + 1) x (AutomorphicTensorProduct.sat (P.loc x))) := by
    refine eventually_cofinite.2 (fU.subset fun x hx => ?_)
    by_contra q
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at q
    exact hx fun v' => g4 x v' q.1 q.2
  obtain ⟨X, hX⟩ := UnitarySimilitudeShimura.E.eIso k E₀ (n + 1) p ι σ' σ hB g1 aσ.1 g2 aσ.2.1 ⟨fU.toFinset, fun x hx sx v' _ => by
    have hx' : x ∉ ovP k p ∪ {x | ¬ (P.loc x).Sph} := fun q => hx (fU.mem_toFinset.2 q)
    have q := hx'
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at q
    exact ⟨_, g4 x v' q.1 q.2, aσ.2.2 x v' hx' sx⟩⟩
  intro j hj f hf
  exact (hL p).res _ _ _ _ _ X f _ le_rfl (fun g hg => hX _ hg.2)
    ((hE k p ι n P σ' rc g1 g2 ae w v hw sw).2 j hj f hf)
end EichlerShimuraIwahori
end
end
section
namespace EichlerShimuraIwahori
open UnitaryTraceFormula
theorem congruenceAuxiliary_holds : FsX := fSX localInputs hL0 localTraceProperties_holds gPK cAR
namespace CongruenceRelationAssembly
variable (s : TwistedSpectralExpansion) (ga : CuspGaloisCongruence) (cw : FramedDeformation.CrystallineBox.CrystallineAnyWeight)
include s cw
theorem dOf : DOf := dOF (UnitaryTraceFormula.SpectralExpansionConsequences.in1 s) locc' (UnitaryTraceFormula.SpectralExpansionConsequences.up s) (UnitaryTraceFormula.SpectralExpansionConsequences.galW s) congruenceAuxiliary_holds cw eichlerShimura_limit_holds fun l _ => laws_holds l
omit s in
theorem lc : Lc := ⟨rDw, r1T', cw, fun l _ => ⟨laws_holds l, subQ_holds l⟩⟩
omit cw in
theorem detW : CrystallineFrobeniusDeterminant := frobeniusDeterminantOfInputs_true (UnitaryTraceFormula.SpectralExpansionConsequences.in1 s) rDw r1T' fun l _ => laws_holds l
include ga
theorem esI : EsI := eSI (UnitaryTraceFormula.SpectralExpansionConsequences.in1 s) (UnitaryTraceFormula.SpectralExpansionConsequences.up s) (UnitaryTraceFormula.SpectralExpansionConsequences.down s) locc' (UnitaryTraceFormula.SpectralExpansionConsequences.galW s) mU2 existsTwoCharactersOfWeight_holds (Crystallinity.CrystallinityAssembly.evG s) (dOf s cw) ga
  (lc cw)
theorem esW : EsW := eichlerShimuraWeight_of_rankGeTwo (eichlerShimuraRankGeTwoOfBaseField_holds₂ qF pLC conjugateSelfDualPolarisation_holds₃ Crystallinity.placeOfEmbeddingExists_holds (fun l _ => laws_holds l)
  (eichlerShimuraBaseFieldOfInputs_holds₂ (UnitaryTraceFormula.SpectralExpansionConsequences.in1 s) (UnitaryTraceFormula.SpectralExpansionConsequences.galW s) eXC (lc cw) (esI s ga cw))) (detW s) cw rDw fun l _ => laws_holds l
theorem wdW : WdW := wdW_of (esW s ga cw) (detW s) rDw fun l _ => ⟨laws_holds l, cpT l⟩
theorem esD : EsD := esD_of (UnitaryTraceFormula.SpectralExpansionConsequences.galW s) (dOf s cw) (esW s ga cw) fun l _ => laws_holds l
end CongruenceRelationAssembly
theorem cuspGaloisCongruence_holds : CuspGaloisCongruence := cuspGaloisCongruence_of (fun l _ => ⟨EtaleCohomologyTheory.weilCoh l, EtaleCohomologyTheory.etIn l⟩) Crystallinity.shVar
theorem esW : EsW := CongruenceRelationAssembly.esW Crystallinity.spec cuspGaloisCongruence_holds FramedDeformation.CrystallineBox.crystallineAnyWeight₂
theorem wdW : WdW := CongruenceRelationAssembly.wdW Crystallinity.spec cuspGaloisCongruence_holds FramedDeformation.CrystallineBox.crystallineAnyWeight₂
theorem detW : CrystallineFrobeniusDeterminant := CongruenceRelationAssembly.detW Crystallinity.spec
theorem esD : EsD := CongruenceRelationAssembly.esD Crystallinity.spec cuspGaloisCongruence_holds FramedDeformation.CrystallineBox.crystallineAnyWeight₂
end EichlerShimuraIwahori
end
