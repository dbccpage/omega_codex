import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.WeightZeroStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.Signs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.GaloisSide
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.CyclicDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LiftingTheorems
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.DeterminantNormalisations
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.SplitUniformiserIdele
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.FrobeniusOnPeriodRings
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.FrobeniusElementsDegree
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.CharacteristicPolynomial
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.FrobeniusSemilinear
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TorsionLimits.FrobeniusRelation
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.SubquotientFunctors
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.Matching
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.IntegralExtensionOfPoints
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CrystallineClause
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.TowerDescent
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TorsionLimits.RestrictionOfScalars
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.RankOneSlope
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.HeckePolynomialLimits
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.ResidualFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
section
open scoped NumberField Matrix Classical
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.RankOneFrobeniusValue

theorem val_frob {x : Pt} (μ : x.Kˣ →* ℂˣ) (hμ : ∀ u : x.Kˣ, ‖(u : x.K)‖ = 1 → μ u = 1) (w : x.W)
    (hw : deg x.k x.P w = -1) : μ (weilReciprocityMap x w) = μ (SymplecticTransfer.unif x.v) := by
  have o := LocalCoefficients.Loc.od_recL_eq_neg_deg w
  rw [hw, neg_neg] at o
  have nu : ‖(((SymplecticTransfer.unif x.v)⁻¹ * weilReciprocityMap x w : x.Kˣ) : x.K)‖ = 1 := by
    rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, LocalCoefficients.Loc.norm_eq_qv_zpow_neg_od, LocalCoefficients.Loc.norm_eq_qv_zpow_neg_od, o,
      LocalCoefficients.Loc.od_uniformizer]
    have : (0 : ℝ) < SymplecticTransfer.qv x.v := SymplecticTransfer.residueCard_pos₃ _
    field_simp
  have h2 : weilReciprocityMap x w = SymplecticTransfer.unif x.v * ((SymplecticTransfer.unif x.v)⁻¹ * weilReciprocityMap x w) := by group
  rw [h2, map_mul, hμ _ nu, mul_one]

theorem val_frob' {k : Fld} [NumberField k] (χ : AutomorphicRepresentationsGL.Hecke k) (P : Ideal Zb) (hP : P.IsMaximal) (w : Pl k)
    (e : w = (AutomorphicRepresentationsGL.ptk k P hP).v) (hu : ∀ u : (Fv k w)ˣ, ‖u.val‖ = 1 → χ.loc w u = 1) (g : (AutomorphicRepresentationsGL.ptk k P hP).W)
    (hg : deg k P g = -1) : χ.loc (AutomorphicRepresentationsGL.ptk k P hP).v (weilReciprocityMap (AutomorphicRepresentationsGL.ptk k P hP) g) = χ.loc w (SymplecticTransfer.unif w) := by
  subst e
  exact val_frob (x := AutomorphicRepresentationsGL.ptk k P hP) (χ.loc _) hu g hg

theorem r1T (hr : RDw) (hL : ∀ (l) [Fact l.Prime], Laws l) : R1 := by
  intro k _ _ p _ ι χ a ν w v hν hp hu
  have cr : PadicHodge.cris 1 p k v.P (r1 ν) := Crystallinity.CrystallineWeightTwist.cris_r1_of_isRChar_of_Ur hν v hp hu
  refine ⟨cr, fun j hj f hf => ?_⟩
  obtain ⟨hRD, g, hg, hd, hF⟩ := (hr p k w v hp).2 j hj f hf
  have e : w = (AutomorphicRepresentationsGL.ptk k v.P v.max).v :=
    IsDedekindDomain.HeightOneSpectrum.ext (v.ov.trans (AutomorphicRepresentationsGL.ptk k v.P v.max).ov.symm)
  have n : TensorProductLifting.IsCh (AutomorphicRepresentationsGL.ptk k v.P v.max).D ν := ⟨fun s hs t ht => hν.ch.1 s hs.2 t ht.2, hν.ch.2.mono fun _ h => h.2⟩
  have c := LocalCoefficients.Gal.core (x := AutomorphicRepresentationsGL.ptk k v.P v.max) hp hj (LocalCoefficients.Gal.hasLocalBlocksAboveEll_all ι k a v.P v.max j hp hj) ι
    (χ.loc_cont _) n (hν.loc v.P v.max)
  have F := (hL p).wd 1 _ _ f _ 0 g hRD (cr.2 j hj) c.1 hg hd
  have m : PadicHodge.res j g ∈ (AutomorphicRepresentationsGL.ptk k v.P v.max).W := by
    have := inv_mem (mem_weilGroup_of_isFrob hF)
    rwa [inv_inv] at this
  have dg : deg k v.P (PadicHodge.res j g) = -1 := by
    have := deg_inv (k := k) (P := v.P) (mem_weilGroup_of_isFrob hF)
    rw [inv_inv, deg_frob hF] at this
    exact this
  have key := val_frob' χ v.P v.max w e hu ⟨_, m⟩ dg
  convert F using 1
  rw [subgroupExtendByZero_of_mem₂ _ m]
  ext a b
  have hv := LocalCoefficients.Gal.wdOf_val ι (AutomorphicRepresentationsGL.ptk k v.P v.max) (χ.loc _) (χ.loc_cont _) ⟨_, m⟩
  replace hv := hv.trans (congrArg (fun z : ℂˣ => ι.symm (z : ℂ)) key)
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
  erw [hv]
  simp

end EichlerShimuraIwahori.RankOneFrobeniusValue
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.SphericalCentralCharacter
variable {k : Fld} [NumberField k]

def ccN (N : ℕ) (ω : AutomorphicRepresentationsGL.Hecke k) : AutomorphicRepresentationsGL.Hecke k := ω.mul (AutomorphicRepresentationsGL.Hecke.abs k ((-(∑ i : Fin N, (i : ℤ)) : ℤ) : ℂ))

theorem abs_unif (w : Pl k) (z : ℂ) : ((AutomorphicRepresentationsGL.Hecke.abs k z).loc w (SymplecticTransfer.unif w) : ℂ) = (SymplecticTransfer.qv w : ℂ) ^ (-z) := by
  rw [AutomorphicRepresentationsGL.Hecke.loc_apply]
  show ((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (SymplecticTransfer.unif w)) : ℝ) : ℂ) ^ z = _
  have q0 : (0 : ℝ) < SymplecticTransfer.qv w := SymplecticTransfer.residueCard_pos₃ _
  rw [AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, SymplecticTransfer.norm_unif, Complex.ofReal_inv, Complex.cpow_neg,
    Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg q0.le]; exact Real.pi_pos.ne)]

theorem card_sat (π : AutomorphicRepresentationsGL.Cusp k (Fin N)) (u : Pl k) (hs : (π.loc u).Sph) : (AutomorphicTensorProduct.sat (π.loc u)).card = N := by
  obtain ⟨-, -, hS, -⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds k N π u
  obtain ⟨α, hα⟩ := hS.1 hs
  rw [AutomorphicTensorProduct.sat_of_hecke hα]
  simp

theorem sum_fin (N : ℕ) : ((N : ℂ) * (((N : ℂ) - 1) / 2)) = ((∑ i : Fin N, (i : ℤ) : ℤ) : ℂ) := by
  have := Finset.sum_range_id_mul_two N
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℤ)) N]
  rcases N with _ | m
  · simp
  · have h2 : ((∑ i ∈ Finset.range (m + 1), i : ℕ) : ℂ) * 2 = (m + 1) * m := by exact_mod_cast this
    push_cast at *
    linear_combination -h2 / 2

theorem loc_cc (π : AutomorphicRepresentationsGL.Cusp k (Fin N)) {ω : AutomorphicRepresentationsGL.Hecke k} (hω : π.IsCC ω) (u : Pl k) (hs : (π.loc u).Sph) :
    LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar ((ccN N ω).loc u) ∧ (((ccN N ω).loc u (SymplecticTransfer.unif u) : ℂˣ) : ℂ) =
      ((AutomorphicTensorProduct.sat (π.loc u)).map fun α => (SymplecticTransfer.qv u : ℂ) ^ (((N : ℂ) - 1) / 2) * α).prod := by
  obtain ⟨h1, h2⟩ := TotallyRealModularity.CyclicDescentNormLemmas.loc_prod π hω u hs
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [ccN, LocalCoefficients.Lift.mul_loc, h1 x hx, PolarisedDeformation.quotientKrullDim.abs_unr _ u x hx, mul_one]
  · rw [ccN, LocalCoefficients.Lift.mul_loc, Units.val_mul, h2, abs_unif, Multiset.prod_map_mul, Multiset.map_const',
      Multiset.prod_replicate, Multiset.map_id', card_sat π u hs, mul_comm]
    congr 1
    have q0 : (0 : ℝ) < SymplecticTransfer.qv u := SymplecticTransfer.residueCard_pos₃ _
    rw [← Complex.cpow_nat_mul, sum_fin]
    push_cast
    rw [neg_neg]
end EichlerShimuraIwahori.SphericalCentralCharacter
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.HeckePolynomialDeterminant
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime]

theorem det_hp {N : ℕ} (ι : Ql p ≃+* ℂ) (M : Matrix (Fin N) (Fin N) (Ql p)) (w : Pl k) (s : Multiset ℂ)
    (h : M.charpoly.map ι.toRingHom = NormalizedHeckePolynomial N w s) :
    ι M.det = (s.map fun α => (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α).prod := by
  have e1 : ι M.det = (M.map ι).det := RingHom.map_det ι.toRingHom M
  have e2 : (M.map ι).charpoly = M.charpoly.map ι.toRingHom := Matrix.charpoly_map M ι.toRingHom
  rw [e1, Matrix.det_eq_prod_roots_charpoly, e2, h, Crystallinity.CrystallineWeightTwist.hp_pol, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol,
    Polynomial.roots_multiset_prod_X_sub_C]

theorem det_nu {n : ℕ} (ι : Ql p ≃+* ℂ) (P : AutomorphicRepresentationsGL.Cusp k (Fin (n + 1))) (r : Rep (n + 1) (Ol p)) {ω : AutomorphicRepresentationsGL.Hecke k}
    {b ν} (hr : IsRep (Gal k) r)
    (hF : ∀ᶠ w in cofinite, ∀ v : UnitarySimilitudeShimura.Over k w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (P.loc w))))
    (hω : P.IsCC ω) (hν : LocalCoefficients.IsRChar ι (SphericalCentralCharacter.ccN (n + 1) ω) b ν) :
    ∀ g ∈ Gal k, ((ν g : Ol p) : Ql p) = (gen r g).val.det := by
  intro g hg
  refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.dense_frob LocalCoefficients.wlf.cheb inferInstance hν.rc.1.2.2
    (continuous_id.matrix_det.comp_continuousOn (AutomorphicRepresentationsGL.isRep_genericFibre hr).2) ?_ hg
  have A := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (hF.and (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae P))).and (AutomorphicRepresentationsGL.ae_off p Fact.out)
  refine A.mono fun Q hQ h φ hφ => ?_
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hFr, hs⟩ := h1 hQ
  have fr := (hFr ⟨Q, hQ, (AutomorphicRepresentationsGL.ptk k Q hQ).ov.symm⟩).2 φ hφ
  have d := det_hp ι _ _ _ fr
  have m : φ⁻¹ ∈ (AutomorphicRepresentationsGL.ptk k Q hQ).W := inv_mem (mem_weilGroup_of_isFrob hφ)
  have dg : deg k Q φ⁻¹ = -1 := by
    rw [deg_inv (mem_weilGroup_of_isFrob hφ), deg_frob hφ]
  obtain ⟨u, e⟩ := SphericalCentralCharacter.loc_cc P hω _ hs
  have c := hν.rc.2 Q hQ h2 ⟨_, m⟩
  have vf := RankOneFrobeniusValue.val_frob (x := AutomorphicRepresentationsGL.ptk k Q hQ) ((SphericalCentralCharacter.ccN (n + 1) ω).loc _) u ⟨_, m⟩ dg
  refine ι.injective ?_
  show ι ((ν φ⁻¹ : Ol p) : Ql p) = ι (gen r φ⁻¹).val.det
  rw [d, ← e]
  exact c.trans (congrArg Units.val vf)
end EichlerShimuraIwahori.HeckePolynomialDeterminant
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.CrystallineDeterminantScalar

theorem crys_congr {p n : ℕ} [Fact p.Prime] {H : Subgroup (PadicHodge.Γ p)} {ρ ρ' : PadicHodge.LRep p n} (e : ∀ g ∈ H, ρ g = ρ' g)
    (h : PadicHodge.Crys H ρ) : PadicHodge.Crys H ρ' := by
  obtain ⟨⟨o, m, c⟩, W, hW⟩ := h
  refine ⟨⟨o, fun a ha b hb => ?_, c.congr fun g hg => ?_⟩, W, fun g hg => ?_⟩
  · rw [← e _ (H.mul_mem ha hb), ← e a ha, ← e b hb, m a ha b hb]
  · show (ρ' g).val = (ρ g).val
    rw [e g hg]
  · have := hW g hg
    unfold PadicHodge.act at *
    rw [← e g hg]
    exact this

theorem scal_eq {p : ℕ} [Fact p.Prime] {c d : Ql p} (X : GL (Fin 1) (Ql p))
    (h : Matrix.scalar (Fin 1) c * X.val = X.val * Matrix.scalar (Fin 1) d) : c = d := by
  have h00 := congrFun (congrFun h 0) 0
  have x0 : X.val 0 0 ≠ 0 := by
    have := (Matrix.isUnits_det_units X).ne_zero
    rwa [Matrix.det_unique] at this
  simp only [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at h00
  exact mul_right_cancel₀ x0 (h00.trans (mul_comm _ _))

theorem frobeniusDeterminantOfInputs_holds : FrobeniusDeterminantOfInputs := by
  intro hIn hRD hR1 hL k _ _ p _ ι n P r hP hr hss hF w v hw hsph
  obtain ⟨ω, hω⟩ := P.exists_cc
  obtain ⟨a, ha⟩ := hP.1
  have al : LocalCoefficients.Alg (SphericalCentralCharacter.ccN (n + 1) ω) _ := LocalCoefficients.Det.alg_twistByAbsTriangularPower (π := ⟨k, inferInstance, P⟩) ha hω
  obtain ⟨ν, hν⟩ := LocalCoefficients.rChar _ _ al ι
  have hp : (p : Zb) ∈ v.P := by
    have : ((p : 𝓞 k) : 𝓞 k) ∈ w.asIdeal := hw
    rw [v.ov] at this
    simpa using this
  have dn := HeckePolynomialDeterminant.det_nu ι P r hr hF hω hν
  obtain ⟨u, e⟩ := SphericalCentralCharacter.loc_cc P hω w hsph
  obtain ⟨cr, fm⟩ := hR1 k p ι _ _ ν w v hν hp u
  have eq : ∀ j, ∀ g ∈ PadicHodge.localGaloisComap j k v.P, (PadicHodge.localPullbackRep j (r1 ν) g).val 0 0 = (PadicHodge.localPullbackRep j r g).val.det :=
    fun j g hg => (LocalCoefficients.Gal.gen_r1 _ _).trans (dn _ hg.2)
  refine ⟨fun hn => ?_, fun j hj f hf A hA => ⟨SphericalCentralCharacter.card_sat P w hsph, ?_⟩⟩
  · subst hn
    refine ⟨⟨cr.1.1, cr.1.2.1, cr.1.2.2.1, fun a ha b hb => hr.1 a ha.2 b hb.2, hr.2.mono fun _ h => h.2⟩,
      fun j hj => crys_congr (fun g hg => ?_) (cr.2 j hj)⟩
    refine Units.ext ?_
    ext a b
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    exact (eq j g hg).trans (Matrix.det_fin_one _)
  · have o := (cr.2 j hj).1.1
    obtain ⟨hRDf, -⟩ := (hRD p k w v hp).2 j hj f hf
    have F1 := (hL p).det _ _ _ _ f A (eq j) hA
    have F2 := fm j hj f hf
    obtain ⟨X, hX⟩ := (hL p).uniq 1 _ _ f _ _ o hRDf F1 F2
    have := scal_eq X hX
    rw [← this, RingEquiv.apply_symm_apply]
    exact e
end EichlerShimuraIwahori.CrystallineDeterminantScalar
end
end
section
set_option linter.unusedVariables false
namespace EichlerShimuraIwahori
theorem r1T (hr : RDw) (hL : ∀ (l) [Fact l.Prime], Laws l) : R1 := RankOneFrobeniusValue.r1T hr hL
theorem existsTwoCharactersOfWeight_holds : ExistsTwoCharactersOfWeight := TwoCharactersOfWeightExistence.existsTwoCharactersOfWeight_holds₂
theorem frobeniusDeterminantOfInputs_true : FrobeniusDeterminantOfInputs := CrystallineDeterminantScalar.frobeniusDeterminantOfInputs_holds
end EichlerShimuraIwahori
end
section
namespace EichlerShimuraIwahori
variable (p : ℕ) [Fact p.Prime]
theorem laws_holds : Laws p := laws p (fixPhi p) (span_holds₂ p)
theorem subQ_holds : SubQ p := subquotient_of_fixPhi_of_span p (fixPhi p) (span_holds₂ p)
theorem semisimplificationKilling_holds : SemisimplificationKilling p := ssT p (subQ_holds p) (laws_holds p)
theorem torsionLimitKeepsRelation_holds : TorsionLimitKeepsRelation p := torsionLimitKeepsRelation_of_fixPhi_span_max p (fixPhi p) (span_holds₂ p) (maxT p)
theorem r1T' : R1 := r1T rDw fun l _ => laws_holds l
end EichlerShimuraIwahori
end
section
namespace EichlerShimuraIwahori
theorem prT (l : ℕ) [Fact l.Prime] (W : UnitarySimilitudeShimura.Coh l) (h : UnitarySimilitudeShimura.WeilCoh W) (h' : PerfectRingCohomology.EtIn W) (h'' : EtT W) : PointRelationTransfer W :=
  crystallineRelationsImplication_holds (sPR matchT) geo rDw l W (inj_of l (locallyZeroVanishing_holds l)) (cRG l (locallyZeroVanishing_holds l)) (formal_properties_unit_frobenius l) (asmK l (fixPhi l) (span_holds₂ l) (maxT l)) (subQ_holds l) h h' h''
def EtAll : Prop := ∀ (l : ℕ) [Fact l.Prime], UnitarySimilitudeShimura.WeilCoh (EtaleCohomologyTheory.W l) ∧ PerfectRingCohomology.EtIn (EtaleCohomologyTheory.W l)
theorem hasCrystallineWeilCohomology_of (h : EtAll) : HasCrystallineWeilCohomology := fun l _ =>
  ⟨EtaleCohomologyTheory.W l, (h l).1, PerfectRingCohomology.cris' l _ (h l).1 (h l).2, prT l _ (h l).1 (h l).2 (etT l)⟩
theorem standardDecompositionCrystalline_holds : ConstituentRepEichlerShimura := standardDecompositionImplication_holds (stF UnitarySimilitudeShimura.stSoft) rDw fun l _ => ⟨semisimplificationKilling_holds l, laws_holds l⟩
theorem cuspGaloisCongruence_of (h : EtAll) (hs : Crystallinity.ShVarE) : CuspGaloisCongruence :=
  cuspGaloisImplication_holds (shimuraGaloisImplication_holds weightZeroCongruenceRelation_holds standardDecompositionCrystalline_holds (hasCrystallineWeilCohomology_of h) hs rDw fun l _ => laws_holds l)
end EichlerShimuraIwahori
end
section
namespace EichlerShimuraIwahori
theorem torsionLimitEigenvalues_holds (p : ℕ) [Fact p.Prime] : TorsionLimitEigenvalues p := tLE p (torsionLimitKeepsRelation_holds p) (maxT p) (subQ_holds p) (laws_holds p)
theorem eichlerShimura_module_limit_holds : EichlerShimuraModuleTorsionLimit := moduleTorsionLimitRelation_of_eigenvalues (fun p _ => torsionLimitEigenvalues_holds p) rDw
theorem eichlerShimura_limit_holds : EichlerShimuraSemisimpleLimit := semisimpleLimitRelation_of_eigenvalues (fun p _ => torsionLimitEigenvalues_holds p) rDw
end EichlerShimuraIwahori
end
section
namespace EichlerShimuraIwahori
theorem slope1T (p : ℕ) [Fact p.Prime] : Slope1 p := slope1 p (fixPhi p) (laws_holds p) rDw
end EichlerShimuraIwahori
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions WeilDeligneTheory PadicHodge
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace EichlerShimuraIwahori.EichlerShimuraStability
open EichlerShimuraIwahori.AnnihilatingPolynomialGcd
variable {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ}
theorem eichlerShimura_iso (hL : Laws p) {n : ℕ} {k : Fld} [NumberField k] {w : Pl k} {v : UnitarySimilitudeShimura.Over k w} {r r' : Rep n (Ol p)}
    {H : ℂ[X]} (hi : Iso (Gal k) (gen r) (gen r')) (h : PolynomialKillsDcrisAt ι v r H) : PolynomialKillsDcrisAt ι v r' H := fun j hj f hf => by
  obtain ⟨A, hA⟩ := hi
  exact hL.res n _ _ (localPullbackRep j r) (localPullbackRep j r') A f _ le_rfl (fun g hg => hA _ hg.2) (h j hj f hf)

theorem polynomialKillsDcrisAt_of_dsum {n : ℕ} {k : Fld} [NumberField k] {w : Pl k} {v : UnitarySimilitudeShimura.Over k w} {r : Rep n (Ol p)} {c : Rep 1 (Ol p)}
    {H : ℂ[X]} (h : PolynomialKillsDcrisAt ι v (UnitaryTraceFormula.HeckePolynomialLimits.directSumWithCharacter r c) H) : PolynomialKillsDcrisAt ι v r H := fun j hj f hf =>
  polynomialKillsDcris_of_block (fun g => (gen c (res j g)).val) (fun g _ => UnitaryTraceFormula.HeckePolynomialLimits.generic_directSumWithCharacter_val r c (res j g)) (h j hj f hf)

theorem polynomialKillsDcrisAt_of_mul_X_sub_C (hL : Laws p) {n : ℕ} {k : Fld} [NumberField k] {w : Pl k} {v : UnitarySimilitudeShimura.Over k w} {r : Rep n (Ol p)}
    {Q : ℂ[X]} {x y : ℂ} (h1 : PolynomialKillsDcrisAt ι v r (Q * (X - C x))) (h2 : PolynomialKillsDcrisAt ι v r (Q * (X - C y))) (ne : x ≠ y) : PolynomialKillsDcrisAt ι v r Q :=
  fun j hj f hf => by
    have a1 := h1 j hj f hf
    have a2 := h2 j hj f hf
    simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C] at a1 a2
    exact kil_of_kil_mul_X_sub_C_of_ne hL a1 a2 fun e => ne (ι.symm.injective e)
theorem es_of_es_twist (hL : Laws p) (hRD : RDw) {N : ℕ} {k : Fld} [NumberField k] [IsCMField k] {w : Pl k}
    {v : UnitarySimilitudeShimura.Over k w} (hp : (p : Zb) ∈ v.P) {r : Rep N (Ol p)} {ν : G → (Ol p)ˣ} {z : ℂ} (cr : PadicHodge.cris N p k v.P r)
    (hF : HasFrobeniusMatrixAt v (r1 ν) (Matrix.scalar _ (ι.symm z))) (s : Multiset ℂ) (h : PolynomialKillsDcrisAt ι v (TensorProductLifting.tw r ν) (UnitaryTraceFormula.NormalizedHeckePolynomial N w (s.map (· * z)))) :
    PolynomialKillsDcrisAt ι v r (UnitaryTraceFormula.NormalizedHeckePolynomial N w s) := fun j hj f hf => by
  have rd := ((hRD p k w v hp).2 j hj f hf).1
  have oH := LarsenPink.isOpen_localGaloisSubgroup hj k
  have key : ∀ s' : Multiset ℂ, (UnitaryTraceFormula.NormalizedHeckePolynomial N w s').map ι.symm.toRingHom =
      ((s'.map fun α => ι.symm ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α)).map fun β => X - C β).prod := by
    intro s'
    simp [UnitaryTraceFormula.NormalizedHeckePolynomial, Polynomial.map_multiset_prod, Multiset.map_map]
  have h' := h j hj f hf
  rw [key] at h'
  show PolynomialKillsDcris _ _ _ _
  rw [key]
  have e2 : ((Multiset.map (· * z) s).map fun α => ι.symm ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α)).map
      (fun β => X - C β) = (s.map fun α => ι.symm ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α)).map
      fun β => X - C (ι.symm z * β) := by
    simp only [Multiset.map_map, Function.comp_def]
    congr 1
    funext α
    rw [← map_mul, mul_comm z, ← mul_assoc]
  rw [e2] at h'
  refine kil_of_kil_scalar_twist hL oH rd (cr.2 j hj) (fun g _ => ?_) (hF j hj f hf) _ h'
  simp only [localPullbackRep]
  rw [Crystallinity.CrystallineWeightTwist.gen_tw, LocalCoefficients.Gal.gen_r1]
end EichlerShimuraIwahori.EichlerShimuraStability
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.HeckePolynomialIsobaricSum
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ}
theorem frobenius_character_pow {P : Ideal Zb} {ν : G → (Ol p)ˣ} {z : ℂ} (F : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k P (r1 ν) (X - C z)) (m : ℕ) :
    UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k P (r1 (ν ^ m)) (X - C (z ^ m)) := by
  refine ⟨fun g hg => ?_, fun φ hφ => ?_⟩
  · have b := congrArg (fun X => X.val 0 0) (F.1 g hg)
    have b0 : (ν g : Ol p) = 1 := by simpa [WeilDeligneTheory.r1, TensorProductLifting.diagonalCharacters_val₂] using b
    refine Units.ext (Matrix.ext fun i j => ?_)
    fin_cases i; fin_cases j
    simp [WeilDeligneTheory.r1, TensorProductLifting.diagonalCharacters_val₂, Pi.pow_apply, b0]
  · rw [UnitaryTraceFormula.HeckePolynomialLimits.charpoly_fin_one₂, Polynomial.map_sub, map_X, map_C]
    have t := UnitaryTraceFormula.HeckePolynomialLimits.character_inv_frobenius_eq ι F hφ
    rw [LocalCoefficients.Gal.gen_r1] at t
    rw [LocalCoefficients.Gal.gen_r1, ← t]
    simp [Pi.pow_apply]
theorem heckePolynomial_combine_eq_mul (n : ℕ) (w : Pl k) (α : Multiset ℂ) (m x : ℂ) :
    UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1 + 1) w (α.map (fun y => y * (m ^ 1)⁻¹) + {x * (m ^ (n + 1))⁻¹}) =
      UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1) w (α.map (· * ((SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) * m⁻¹))) *
        UnitaryTraceFormula.NormalizedHeckePolynomial 1 w (({x} : Multiset ℂ).map (· * ((SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) * m⁻¹) ^ (n + 1))) := by
  have hq : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by have := SymplecticTransfer.residueCard_pos₃ w; exact_mod_cast this.ne'
  unfold UnitaryTraceFormula.NormalizedHeckePolynomial
  rw [Multiset.map_add, Multiset.prod_add, Multiset.map_map, Multiset.map_map]
  congr 1
  · congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp only [Function.comp_apply]
    rw [show (((n + 1 + 1 : ℕ) : ℂ) - 1) / 2 = (((n + 1 : ℕ) : ℂ) - 1) / 2 + 1 / 2 by push_cast; ring,
      Complex.cpow_add _ _ hq]
    ring_nf
  · simp only [Multiset.map_singleton, Multiset.prod_singleton]
    rw [show (((n + 1 + 1 : ℕ) : ℂ) - 1) / 2 = ((n + 1 : ℕ) : ℂ) * (1 / 2) by push_cast; ring, Complex.cpow_nat_mul,
      show (((1 : ℕ) : ℂ) - 1) / 2 = 0 by push_cast; ring, Complex.cpow_zero]
    ring_nf
theorem attachedOutside_box {E₀ : Fld} {n : ℕ} {S : Set (Pl k)} {Pi : AutomorphicRepresentationsGL.Cusp k (Fin (n + 1))} {χ μ : AutomorphicRepresentationsGL.Hecke k}
    {rG : Rep (n + 1) (Ol p)} {c' : Rep 1 (Ol p)} {ν : G → (Ol p)ˣ}
    (hr : IsRep (Gal k) rG) (sr : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen rG)) (hc : IsRep (Gal k) c') (hν : IsRep (Gal k) (r1 ν))
    (Fr : ∀ x (v : UnitarySimilitudeShimura.Over k x), x ∉ S → UnitarySimilitudeShimura.SplitE E₀ x →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P rG (UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1) x (AutomorphicTensorProduct.sat (Pi.loc x))))
    (Fc : ∀ x (v : UnitarySimilitudeShimura.Over k x), x ∉ S → UnitarySimilitudeShimura.SplitE E₀ x → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P c' (UnitaryTraceFormula.NormalizedHeckePolynomial 1 x (AutomorphicTensorProduct.sat (χ.cusp.loc x))))
    (Fν : ∀ x (v : UnitarySimilitudeShimura.Over k x), x ∉ S → UnitarySimilitudeShimura.SplitE E₀ x →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P (r1 ν) (X - C ((SymplecticTransfer.qv x : ℂ) ^ (1 / 2 : ℂ) * (μ.loc x (SymplecticTransfer.unif x) : ℂ)⁻¹)))
    (sχ : ∀ x ∉ S, UnitarySimilitudeShimura.SplitE E₀ x → (χ.cusp.loc x).Sph) :
    UnitaryTraceFormula.AtS ι E₀ S (fun x => UnitaryTraceFormula.twistedParameterSum μ (n + 1) 1 x (AutomorphicTensorProduct.sat (Pi.loc x)) (AutomorphicTensorProduct.sat (χ.cusp.loc x)))
      (UnitaryTraceFormula.HeckePolynomialLimits.directSumWithCharacter (TensorProductLifting.tw rG ν) (TensorProductLifting.tw c' (ν ^ (n + 1)))) := by
  refine ⟨UnitaryTraceFormula.HeckePolynomialLimits.isRep_directSumWithCharacter (Crystallinity.CrystallineTwistLimits.rep_tw hr hν) (Crystallinity.CrystallineTwistLimits.rep_tw hc (Crystallinity.TowerInductionStep.rep_pow hν _)),
    UnitaryTraceFormula.HeckePolynomialLimits.semisimple_of_eq_blockWithScalar (R := gen (TensorProductLifting.tw rG ν)) (U := fun g => (gen (TensorProductLifting.tw c' (ν ^ (n + 1))) g).val)
      (fun g _ => UnitaryTraceFormula.HeckePolynomialLimits.generic_directSumWithCharacter_val _ _ g) (Crystallinity.TowerInductionStep.semi_tw (Crystallinity.TowerInductionStep.tw_isTw rG _ ν) sr), fun x v hx hs => ?_⟩
  have sx := UnitaryTraceFormula.AttachedGaloisRepresentation.satake_character_eq_singleton (sχ x hx hs)
  beta_reduce
  rw [UnitaryTraceFormula.AttachedGaloisRepresentation.cmb_eq_map_add_singleton (n := n) μ χ x (AutomorphicTensorProduct.sat (Pi.loc x)) sx, heckePolynomial_combine_eq_mul]
  refine UnitaryTraceFormula.HeckePolynomialLimits.frobenius_polynomial_directSumWithCharacter (Crystallinity.CrystallineWeightTwist.frob_tw (Fr x v hx hs) (Fν x v hx hs)) ?_
  have := Crystallinity.CrystallineWeightTwist.frob_tw (Fc x v hx hs) (frobenius_character_pow (Fν x v hx hs) (n + 1))
  rwa [sx] at this
end EichlerShimuraIwahori.HeckePolynomialIsobaricSum
end
end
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
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.EichlerShimuraWeightZero
open _root_.Crystallinity _root_.Crystallinity.TowerInductionStep
open UnitaryTraceFormula.AttachedGaloisRepresentation UnitaryTraceFormula.HeckePolynomialLimits _root_.Crystallinity.CrystallineTwistLimits
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld} {n : ℕ}

theorem es_of_down_of_dOf (I : SpectralInputs) (hDn : Down) (hDO : DOf) (n0 : 0 < n) (hB : UnitarySimilitudeShimura.Base k E₀) (hBn : IsLargeCMField k (n + 1))
    (hsp : ∀ u ∈ ovP k p, cP (E := k) u ≠ u) {P : Cusp k (Fin (n + 1))} {l l' : AlgebraicWeight₂ (A0 k n)} {S : Set (Pl k)}
    {r : Rep (n + 1) (Ol p)} (hc : Coh l.a P) (hs : SphIn P) (fS : S.Finite)
    (hat : AtS ι E₀ S (fun w => AutomorphicTensorProduct.sat (P.loc w)) r) {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hw : w ∈ ovP k p)
    (hPw : (P.loc w).Sph) {w₀ : Pl k} (h0 : w₀ ∈ ovP k p) (w₀w : w₀ ≠ w) (w₀c : w₀ ≠ cP w)
    (hwt : ∀ i, IsPlaceOfEmbedding ι i w ∨ IsPlaceOfEmbedding ι i (cP w) → wt l i = wt l' i) (he : EichlerShimuraSupercuspidal ι E₀ l'.a v w₀) :
    PolynomialKillsDcrisAt ι v r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (P.loc w))) := by
  obtain ⟨D⟩ := ex_df I l
  obtain ⟨D'⟩ := ex_df I l'
  obtain ⟨Y, irr, sph, bc⟩ := hDn k n hBn l D P hc hs
  have fN : {x : Pl k | ¬ (P.loc x).Sph}.Finite := eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae P)
  have off : D.Off Y (S ∪ {x | ¬ (P.loc x).Sph}) fun x => AutomorphicTensorProduct.sat (P.loc x) := fun x hx hcx => by
    have : (P.loc x).Sph := by
      by_contra q
      exact hx (.inr q)
    exact ⟨P.loc x, bc.2.2 x hcx, this, rfl⟩
  have hat' : AtS ι E₀ (S ∪ {x | ¬ (P.loc x).Sph}) (fun x => AutomorphicTensorProduct.sat (P.loc x)) r :=
    attached_of_split_congr hat fun x hx _ => ⟨fun q => hx (.inl q), rfl⟩
  exact hDO k p ι E₀ n l l' D D' Y _ _ r w v w₀ (P.loc w) n0 hB hBn hsp irr sph (fS.union fN) off hat' hw h0 w₀w w₀c
    hwt (bc.2.2 w (hsp w hw)) hPw he
theorem polynomialKillsDcrisAt_of_same_eigenvalues (hLw : Laws p) (hB : UnitarySimilitudeShimura.Base k E₀) {N : ℕ} {S S' : Set (Pl k)} (fS : S.Finite) (fS' : S'.Finite)
    {lam : Pl k → Multiset ℂ} {r r' : Rep N (Ol p)} (h : AtS ι E₀ S lam r) (h' : AtS ι E₀ S' lam r') {w : Pl k}
    {v : UnitarySimilitudeShimura.Over k w} {H : ℂ[X]} (e : PolynomialKillsDcrisAt ι v r H) : PolynomialKillsDcrisAt ι v r' H :=
  EichlerShimuraStability.eichlerShimura_iso hLw (UnitarySimilitudeShimura.E.eIso k E₀ N p ι r r' hB h.1 h'.1 h.2.1 h'.2.1 ⟨(fS.union fS').toFinset, fun x hx hs v' _ =>
    ⟨_, h.2.2 x v' (fun q => hx (by simp [q])) hs, h'.2.2 x v' (fun q => hx (by simp [q])) hs⟩⟩) e

theorem eichlerShimuraAt_weight_zero (hGa : CuspGaloisCongruence) (hLw : Laws p) (hB : UnitarySimilitudeShimura.Base k E₀) (unr : UnitaryLift.Unr k) (ev : Even n) (n0 : 0 < n) {w : Pl k}
    (v : UnitarySimilitudeShimura.Over k w) (hw : w ∈ ovP k p) (hspw : UnitarySimilitudeShimura.SplitE E₀ w) {w₀ : Pl k} (c0 : cP w₀ ≠ w₀)
    {a : (k →+* ℂ) → Fin (n + 1) → ℤ} (ha : a = 0) : EichlerShimuraSupercuspidal ι E₀ a v w₀ := by
  intro P' r' hc' hs' hsc hPw' hat'
  subst ha
  obtain ⟨r'', h3, h4⟩ := hGa k p ι E₀ n P' w₀ hB unr ev n0 hc' hs' c0 hsc
  have fN : {x : Pl k | ¬ (P'.loc x).Sph}.Finite := eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae P')
  exact polynomialKillsDcrisAt_of_same_eigenvalues hLw hB (finite_placesOver₄.union fN) (finite_placesOver₄.union fN) h3 hat' (h4 w v hw hspw hPw').2

theorem base (I : SpectralInputs) (hDn : Down) (hDO : DOf) (hGa : CuspGaloisCongruence) (hLw : Laws p) (ev : Even n) (n0 : 0 < n)
    (hBl : IsLargeBaseField k E₀ (n + 1) p) {P : Cusp k (Fin (n + 1))} {l : AlgebraicWeight₂ (A0 k n)} {S : Set (Pl k)} {r : Rep (n + 1) (Ol p)}
    (hc : Coh l.a P) (hs : SphIn P) (fS : S.Finite) (hat : AtS ι E₀ S (fun w => AutomorphicTensorProduct.sat (P.loc w)) r) {w : Pl k}
    (v : UnitarySimilitudeShimura.Over k w) (hw : w ∈ ovP k p) (hPw : (P.loc w).Sph) (hspw : UnitarySimilitudeShimura.SplitE E₀ w) (hfree : Free ι w)
    (hwt : ∀ i, IsPlaceOfEmbedding ι i w ∨ IsPlaceOfEmbedding ι i (cP w) → 0 ≤ wt l i (Fin.last n) ∧ wt l i 0 + n ≤ n) :
    PolynomialKillsDcrisAt ι v r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (P.loc w))) := by
  obtain ⟨hB, hB2, hsp⟩ := hBl
  have hBn1 : IsLargeCMField k (n + 1) := baseFieldCondition_pred hB2
  have unr : UnitaryLift.Unr k := hBn1.1.1
  obtain ⟨i₀, i₁, ne, hfr⟩ := hfree
  obtain ⟨w₀, hi₀⟩ := exists_isPlaceOfEmbedding (k := k) ι i₀
  have h0 : w₀ ∈ ovP k p := mem_placesOver_of_isPlaceOfEmbedding hi₀
  obtain ⟨w₀w, w₀c⟩ := hfr w₀ (.inl hi₀)
  obtain ⟨l3, D3, l30⟩ := ResidualFieldFrobenius.exD I k n
  have hz : ∀ i, IsPlaceOfEmbedding ι i w ∨ IsPlaceOfEmbedding ι i (cP w) → wt l i = 0 := fun i hi => by
    obtain ⟨h1, h2⟩ := hwt i hi
    funext j
    have a1 := l.anti (AutomorphicRepresentationsGL.coE i) (Fin.le_last j)
    have a2 := l.anti (AutomorphicRepresentationsGL.coE i) (Fin.zero_le j)
    have e1 : wt l i j = l.a (AutomorphicRepresentationsGL.coE i) j := rfl
    have e2 : wt l i (Fin.last n) = l.a (AutomorphicRepresentationsGL.coE i) (Fin.last n) := rfl
    have e3 : wt l i 0 = l.a (AutomorphicRepresentationsGL.coE i) 0 := rfl
    show wt l i j = 0
    omega
  have z3 : ∀ i, wt l3 i = 0 := fun i => by
    show l3.a _ = 0
    rw [l30]
    rfl
  exact es_of_down_of_dOf I hDn hDO n0 hB hBn1 hsp hc hs fS hat v hw hPw h0 w₀w w₀c (fun i hi => by rw [hz i hi, z3 i])
    (eichlerShimuraAt_weight_zero hGa hLw hB unr ev n0 v hw hspw (hsp w₀ h0) l30)
end EichlerShimuraIwahori.EichlerShimuraWeightZero
end
end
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
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.EichlerShimuraIsobaricSum
open _root_.Crystallinity _root_.Crystallinity.TowerInductionStep
open AutomorphicRepresentationsGL (Hecke)
open UnitaryTraceFormula.AttachedGaloisRepresentation UnitaryTraceFormula.HeckePolynomialLimits _root_.Crystallinity.CrystallineTwistLimits
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld} {n : ℕ}

theorem one_box (hDO : DOf) (hGW : WeakGaloisRepresentationsOfCuspForms) (hB : UnitarySimilitudeShimura.Base k E₀) (hBn2 : IsLargeCMField k (n + 1 + 1))
    (hsp : ∀ u ∈ ovP k p, cP (E := k) u ≠ u) {L : AlgebraicWeight₂ (A0 k (n + 1))} (DL : DefiniteUnitaryForms₂ L) {μ χ : Hecke k} {R : Finset (Pl k)}
    {u : Pl k} {Pi : Cusp k (Fin (n + 1))}
    (he : ∃ Y, IsIrreducibleSubrepresentation DL.M Y ∧ IsSphericalAtInertPlaces DL.q DL.M Y ∧
      ∀ w, cP w ≠ w → w ∉ R → cP w ∉ R → w ≠ u → w ≠ cP u → (Pi.loc w).Sph → (χ.cusp.loc w).Sph →
        ∃ ρ, IsSplitLocalComponent DL.q DL.M Y w ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = twistedParameterSum μ (n + 1) 1 w (AutomorphicTensorProduct.sat (Pi.loc w)) (AutomorphicTensorProduct.sat (χ.cusp.loc w)))
    (rcχ : χ.cusp.IsRegularAlgebraicConjSelfDual) {ν : G → (Ol p)ˣ}
    (hν : AtS ι E₀ (ovP k p ∪ ↑R) (fun x => {(SymplecticTransfer.qv x : ℂ) ^ (1 / 2 : ℂ) * ((μ.loc x (SymplecticTransfer.unif x) : ℂ))⁻¹}) (r1 ν))
    {rG : Rep (n + 1) (Ol p)} (hrG : AtS ι E₀ (ovP k p ∪ {x | ¬ (Pi.loc x).Sph}) (fun x => AutomorphicTensorProduct.sat (Pi.loc x)) rG)
    {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hw : w ∈ ovP k p) (wR : w ∉ R) (cwR : cP w ∉ R) (wu : w ≠ u) (wcu : w ≠ cP u)
    (Pw : (Pi.loc w).Sph) (χw : (χ.cusp.loc w).Sph) {w₀ : Pl k} (h0 : w₀ ∈ ovP k p) (w₀w : w₀ ≠ w) (w₀c : w₀ ≠ cP w)
    (ih : EichlerShimuraSupercuspidal ι E₀ L.a v w₀) :
    PolynomialKillsDcrisAt ι v (TensorProductLifting.tw rG ν) (NormalizedHeckePolynomial (n + 1) w ((AutomorphicTensorProduct.sat (Pi.loc w)).map (· * ((SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) *
      ((μ.loc w (SymplecticTransfer.unif w) : ℂ))⁻¹))) * NormalizedHeckePolynomial 1 w (({(χ.loc w (SymplecticTransfer.unif w) : ℂ)} : Multiset ℂ).map
        (· * ((SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) * ((μ.loc w (SymplecticTransfer.unif w) : ℂ))⁻¹) ^ (n + 1)))) := by
  have cc : ∀ x : Pl k, cP (cP x) = x := AutomorphyLiftingStatement.cPl_cPl
  obtain ⟨Y, y1, y2, y3⟩ := he
  obtain ⟨c', hc', -, -, Fc⟩ := hGW k p ι 1 χ.cusp one_pos rcχ
  set B : Set (Pl k) := ovP k p ∪ ↑R ∪ {u} ∪ {x | ¬ (Pi.loc x).Sph} ∪ {x | ¬ (χ.cusp.loc x).Sph} with hBd
  have fB : B.Finite := (((finite_placesOver₄.union R.finite_toSet).union (Set.finite_singleton u)).union
    (eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae Pi))).union (eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae χ.cusp))
  have fA := fB.union (fB.image (conjPlace k))
  let A : Finset (Pl k) := fA.toFinset
  have mS : ∀ x, x ∈ A ↔ x ∈ B ∪ conjPlace k '' B := fun x => by simp only [A, Set.Finite.mem_toFinset]
  have mem : ∀ {x}, x ∉ (A : Set (Pl k)) → x ∉ ovP k p ∧ x ∉ R ∧ cP x ∉ R ∧ x ≠ u ∧ x ≠ cP u ∧ (Pi.loc x).Sph ∧
      (χ.cusp.loc x).Sph := fun {x} h => by
    have h' : x ∉ A := fun q => h (Finset.mem_coe.2 q)
    have a : x ∉ B := fun q => h' ((mS x).2 (.inl q))
    have b : cP x ∉ B := fun q => h' ((mS x).2 (.inr ⟨_, q, cc x⟩))
    simp only [hBd, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or, not_not, Finset.mem_coe] at a b
    exact ⟨a.1.1.1.1, a.1.1.1.2, b.1.1.1.2, a.1.1.2, fun e => b.1.1.2 (by rw [e, cc]), a.1.2, a.2⟩
  have off : DL.Off Y (A : Set (Pl k)) fun x => twistedParameterSum μ (n + 1) 1 x (AutomorphicTensorProduct.sat (Pi.loc x)) (AutomorphicTensorProduct.sat (χ.cusp.loc x)) :=
    fun x hx hs => by
      obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := mem hx
      exact y3 x hs m2 m3 m4 m5 m6 m7
  have ats := HeckePolynomialIsobaricSum.attachedOutside_box (ι := ι) (E₀ := E₀) (S := (A : Set (Pl k))) (Pi := Pi) (χ := χ) (μ := μ) hrG.1 hrG.2.1 hc' hν.1
    (fun x v' hx hs => hrG.2.2 x v' (fun q => q.elim (mem hx).1 fun y => y (mem hx).2.2.2.2.2.1) hs)
    (fun x v' hx hs => Fc x v' (mem hx).1 (mem hx).2.2.2.2.2.2)
    (fun x v' hx hs => by
      have := hν.2.2 x v' (fun q => q.elim (mem hx).1 fun y => (mem hx).2.1 (Finset.mem_coe.1 y)) hs
      simpa [UnitaryTraceFormula.NormalizedHeckePolynomial] using this)
    (fun x hx hs => (mem hx).2.2.2.2.2.2)
  obtain ⟨ρ, a, b, e⟩ := y3 w (hsp w hw) wR cwR wu wcu Pw χw
  have hd := hDO k p ι E₀ (n + 1) L L DL DL Y _ _ _ w v w₀ ρ (Nat.succ_pos n) hB hBn2 hsp y1 y2 A.finite_toSet off ats hw h0
    w₀w w₀c (fun _ _ => rfl) a b ih
  rw [e, cmb_eq_map_add_singleton μ χ w _ (satake_character_eq_singleton χw), HeckePolynomialIsobaricSum.heckePolynomial_combine_eq_mul] at hd
  exact EichlerShimuraStability.polynomialKillsDcrisAt_of_dsum hd
end EichlerShimuraIwahori.EichlerShimuraIsobaricSum
end
end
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
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.EichlerShimuraRankStep
open _root_.Crystallinity _root_.Crystallinity.TowerInductionStep
open AutomorphicRepresentationsGL (Hecke)
open UnitaryTraceFormula.AttachedGaloisRepresentation UnitaryTraceFormula.HeckePolynomialLimits _root_.Crystallinity.CrystallineTwistLimits
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld} {n : ℕ}

theorem hp1m (w : Pl k) (y t : ℂ) : UnitaryTraceFormula.NormalizedHeckePolynomial 1 w (({y} : Multiset ℂ).map (· * t)) = X - C (y * t) := by
  simp [UnitaryTraceFormula.NormalizedHeckePolynomial]

theorem eichlerShimuraAt_step (hL : Laws p) (hRD : RDw) (hR1 : R1) (hCW : FramedDeformation.CrystallineBox.CrystallineAnyWeight) (hGW : WeakGaloisRepresentationsOfCuspForms) (hDO : DOf) (ex3 : ExistsTwoCharactersOfWeight)
    (n0 : 0 < n) (hB : UnitarySimilitudeShimura.Base k E₀) (unr : UnitaryLift.Unr k) (hBn2 : IsLargeCMField k (n + 1 + 1)) (hsp : ∀ u ∈ ovP k p, cP (E := k) u ≠ u)
    {L : AlgebraicWeight₂ (A0 k (n + 1))} (DL : DefiniteUnitaryForms₂ L) {l' : AlgebraicWeight₂ (A0 k n)} {l₁ : AlgebraicWeight₂ (A0 k 0)} {μ : Hecke k} {R : Finset (Pl k)}
    (hR : UnrOff μ R) {ν : G → (Ol p)ˣ} {a} (hνc : LocalCoefficients.IsRChar ι (kap μ) a ν)
    (hev : ∀ (Pi : Cusp k (Fin (n + 1))) (P₁ : Cusp k (Fin (0 + 1))), Coh l'.a Pi → SphIn Pi → Coh l₁.a P₁ → SphIn P₁ →
      ∀ u, cP u ≠ u → u ∉ R → cP u ∉ R → (Pi.loc u).Sph → (P₁.loc u).Sph → ∃ Y, IsIrreducibleSubrepresentation DL.M Y ∧ IsSphericalAtInertPlaces DL.q DL.M Y ∧
        ∀ w, cP w ≠ w → w ∉ R → cP w ∉ R → w ≠ u → w ≠ cP u → (Pi.loc w).Sph → (P₁.loc w).Sph →
          ∃ ρ, IsSplitLocalComponent DL.q DL.M Y w ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = twistedParameterSum μ (n + 1) 1 w (AutomorphicTensorProduct.sat (Pi.loc w)) (AutomorphicTensorProduct.sat (P₁.loc w)))
    {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hw : w ∈ ovP k p) (wR : w ∉ R) (cwR : cP w ∉ R) {w₀ : Pl k} (h0 : w₀ ∈ ovP k p)
    (w₀w : w₀ ≠ w) (w₀c : w₀ ≠ cP w) (ih : EichlerShimuraSupercuspidal ι E₀ L.a v w₀) : EichlerShimuraSupercuspidal ι E₀ l'.a v w₀ := by
  intro Pi rj hc' hs' hsc Pw hat
  have cc : ∀ x : Pl k, cP (cP x) = x := AutomorphyLiftingStatement.cPl_cPl
  have hcw : cP w ≠ w := hsp w hw
  have rc : Pi.IsRegularAlgebraicConjSelfDual := ⟨⟨_, hc'.2.2⟩, hc'.2.1⟩
  obtain ⟨rG, hrG, sG, -, FG⟩ := hGW k p ι (n + 1) Pi (Nat.succ_pos n) rc
  have fN : {x : Pl k | ¬ (Pi.loc x).Sph}.Finite := eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae Pi)
  have atG : AtS ι E₀ (ovP k p ∪ {x | ¬ (Pi.loc x).Sph}) (fun x => AutomorphicTensorProduct.sat (Pi.loc x)) rG :=
    ⟨hrG, sG, fun x v' hx hs => FG x v' (fun q => hx (.inl q)) (by by_contra q; exact hx (.inr q))⟩
  refine EichlerShimuraWeightZero.polynomialKillsDcrisAt_of_same_eigenvalues hL hB (finite_placesOver₄.union fN) (finite_placesOver₄.union fN) atG hat ?_
  have hp : (p : Zb) ∈ v.P := (UnitarySimilitudeShimura.Cg.nat_over v _).1 hw
  have evF : ∀ᶠ x in cofinite, ∀ v' : UnitarySimilitudeShimura.Over k x, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P rG (NormalizedHeckePolynomial (n + 1) x (AutomorphicTensorProduct.sat (Pi.loc x))) :=
    eventually_cofinite.2 ((finite_placesOver₄.union fN).subset fun x hx => by
      by_contra q
      exact hx fun v' => FG x v' (fun c => q (.inl c)) (by by_contra c; exact q (.inr c)))
  have cr : PadicHodge.cris (n + 1) p k v.P rG := (hCW k p ι n Pi _ rG n0 rc hc'.2.2 hrG sG evF w v hw Pw).1
  have fF : ((R : Set (Pl k)) ∪ conjPlace k '' (R : Set (Pl k)) ∪ {w, cP w} ∪ {x | ¬ (Pi.loc x).Sph}).Finite :=
    ((R.finite_toSet.union (R.finite_toSet.image _)).union (by simp)).union fN
  obtain ⟨u, hu, hu'⟩ := ((UnitaryTraceComparison.Gl.split_inf k).sdiff fF).nonempty
  have hu : cP u ≠ u := hu
  have uR : u ∉ R := fun q => hu' (.inl (.inl (.inl q)))
  have cuR : cP u ∉ R := fun q => hu' (.inl (.inl (.inr ⟨_, q, cc u⟩)))
  have wu : w ≠ u := fun q => hu' (.inl (.inr (by simp [q])))
  have wcu : w ≠ cP u := fun q => hu' (.inl (.inr (by simp [q, cc])))
  have Pu : (Pi.loc u).Sph := by
    by_contra q
    exact hu' (.inr q)
  obtain ⟨χ, χ', c1, c1', s1, s1', hT, hne⟩ := ex3 k unr ({w, cP w, u, cP u} : Finset (Pl k)) l₁.a w
    (fun τ i => by rw [l₁.cj, Subsingleton.elim i.rev i]) (by simp) hcw
  have hν := Crystallinity.TwistedDualForm.attached_char_inv_mul_norm_half (E₀ := E₀) hνc (Set.subset_union_left) (Set.subset_union_right) hR
  have e1 := EichlerShimuraIsobaricSum.one_box hDO hGW hB hBn2 hsp DL (hev Pi χ.cusp hc' hs' c1 s1 u hu uR cuR Pu (hT u (by simp)).1)
    ⟨⟨_, c1.2.2⟩, c1.2.1⟩ hν atG v hw wR cwR wu wcu Pw (hT w (by simp)).1 h0 w₀w w₀c ih
  have e1' := EichlerShimuraIsobaricSum.one_box hDO hGW hB hBn2 hsp DL (hev Pi χ'.cusp hc' hs' c1' s1' u hu uR cuR Pu (hT u (by simp)).2)
    ⟨⟨_, c1'.2.2⟩, c1'.2.1⟩ hν atG v hw wR cwR wu wcu Pw (hT w (by simp)).2 h0 w₀w w₀c ih
  rw [hp1m] at e1 e1'
  have hq : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by have := SymplecticTransfer.residueCard_pos₃ w; exact_mod_cast this.ne'
  have hz : ((SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) * ((μ.loc w (SymplecticTransfer.unif w) : ℂ))⁻¹) ^ (n + 1) ≠ 0 := by
    refine pow_ne_zero _ (mul_ne_zero ?_ (inv_ne_zero (Units.ne_zero _)))
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hq h.1
  have g := EichlerShimuraStability.polynomialKillsDcrisAt_of_mul_X_sub_C hL e1 e1' fun e => hne (Units.ext (mul_right_cancel₀ hz e))
  obtain ⟨-, hF⟩ := hR1 k p ι (kap μ) a ν w v hνc hp (kap_unr (hR w wR))
  rw [kap_unif, Crystallinity.TwistedDualForm.sqrt_cpow] at hF
  exact EichlerShimuraStability.es_of_es_twist hL hRD hp cr hF _ g
end EichlerShimuraIwahori.EichlerShimuraRankStep
end
end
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
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.EichlerShimuraInductiveStep
open _root_.Crystallinity _root_.Crystallinity.TowerInductionStep
open AutomorphicRepresentationsGL (Hecke)
open UnitaryTraceFormula.AttachedGaloisRepresentation UnitaryTraceFormula.HeckePolynomialLimits _root_.Crystallinity.CrystallineTwistLimits
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld} {n : ℕ}

theorem step (I : SpectralInputs) (hDn : Down) (hGW : WeakGaloisRepresentationsOfCuspForms) (hMU : CharactersUnramifiedAtPlaces) (ex3 : ExistsTwoCharactersOfWeight) (hE : EvG) (hDO : DOf) (hL : Laws p)
    (hRD : RDw) (hR1 : R1) (hCW : FramedDeformation.CrystallineBox.CrystallineAnyWeight) {M m : ℕ} (n0 : 0 < n) (hM : M = n + (m + 1)) (hBl : IsLargeBaseField k E₀ (M + 1) p)
    {P : Cusp k (Fin (n + 1))} {l : AlgebraicWeight₂ (A0 k n)} {S : Set (Pl k)} {r : Rep (n + 1) (Ol p)} (hc : Coh l.a P)
    (hs : SphIn P) (fS : S.Finite) (hat : AtS ι E₀ S (fun w => AutomorphicTensorProduct.sat (P.loc w)) r) {w : Pl k} (v : UnitarySimilitudeShimura.Over k w)
    (hw : w ∈ ovP k p) (hPw : (P.loc w).Sph) (hspw : UnitarySimilitudeShimura.SplitE E₀ w) (hfree : Free ι w)
    (hwt : ∀ i, IsPlaceOfEmbedding ι i w ∨ IsPlaceOfEmbedding ι i (cP w) → 0 ≤ wt l i (Fin.last n) ∧ wt l i 0 + n ≤ M)
    (ih : ∀ (L : AlgebraicWeight₂ (A0 k (n + 1))) (P3 : Cusp k (Fin (n + 1 + 1))) (S' : Set (Pl k)) (r3 : Rep (n + 1 + 1) (Ol p)),
      Coh L.a P3 → SphIn P3 → S'.Finite → AtS ι E₀ S' (fun w => AutomorphicTensorProduct.sat (P3.loc w)) r3 → (P3.loc w).Sph →
      (∀ i, IsPlaceOfEmbedding ι i w ∨ IsPlaceOfEmbedding ι i (cP w) → 0 ≤ wt L i (Fin.last (n + 1)) ∧ wt L i 0 + (n + 1 : ℕ) ≤ M) →
      PolynomialKillsDcrisAt ι v r3 (NormalizedHeckePolynomial (n + 1 + 1) w (AutomorphicTensorProduct.sat (P3.loc w)))) : PolynomialKillsDcrisAt ι v r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (P.loc w))) := by
  obtain ⟨hB, hB2M, hsp⟩ := hBl
  have hBn2 : IsLargeCMField k (n + 1 + 1) := residualFieldCondition_of_le (by omega) hB2M
  have hBn1 : IsLargeCMField k (n + 1) := baseFieldCondition_pred hBn2
  have unr : UnitaryLift.Unr k := hBn1.1.1
  have hcw : cP w ≠ w := split_ne hspw
  obtain ⟨i₀, i₁, ne, hfr⟩ := hfree
  obtain ⟨w₀, hi₀⟩ := exists_isPlaceOfEmbedding (k := k) ι i₀
  have h0 : w₀ ∈ ovP k p := mem_placesOver_of_isPlaceOfEmbedding hi₀
  obtain ⟨w₀w, w₀c⟩ := hfr w₀ (.inl hi₀)
  obtain ⟨μ, R, hμ, hR, hd⟩ := hMU k unr ({w, cP w} : Finset (Pl k))
  have wR : w ∉ R := fun q => Finset.disjoint_left.1 hd q (by simp)
  have cwR : cP w ∉ R := fun q => Finset.disjoint_left.1 hd q (by simp)
  obtain ⟨ν, a, hνc⟩ := Crystallinity.TwistedDualForm.ex_nu ι hμ
  obtain ⟨k₀, hk₀, hEv⟩ := hE n n0
  obtain ⟨W⟩ := UnitaryTraceComparison.Loc.half_ex (E := k)
  let Iw : Set (AutomorphicRepresentationsGL.CP k) := {i | IsPlaceOfEmbedding ι i w ∨ IsPlaceOfEmbedding ι i (cP w)}
  have h0I : i₀ ∉ Iw := fun c => c.elim (fun q => (hfr w (.inl q)).1 rfl) fun q => (hfr _ (.inl q)).2 rfl
  have h1I : i₁ ∉ Iw := fun c => c.elim (fun q => (hfr w (.inr q)).1 rfl) fun q => (hfr _ (.inr q)).2 rfl
  obtain ⟨f, pos, fa, fI, f0, f1, sg⟩ := ex_pos (n := n) (M := M) k₀ hk₀ (wt l) Iw i₀ i₁ h0I h1I (by omega)
    (fun i hi => ⟨l.anti _, (hwt i hi).1, (hwt i hi).2⟩) (UnitaryTraceFormula.centralSignProduct W μ (n + 1) 1) (sign_eq_one_or_neg_one W μ _ _)
  obtain ⟨L, hLw⟩ := exists_algebraicWeight_of_antitone I (k := k) (n := n + 1) f fa
  obtain ⟨l', hl'⟩ := exists_algebraicWeight_of_antitone I (k := k) (n := n) (fun i => sub (f i) {pos i}ᶜ (n + 1)) fun i => sub_anti (fa i) _
  obtain ⟨l₁, hl₁⟩ := exists_algebraicWeight_of_antitone I (k := k) (n := 0) (fun i => sub (f i) {pos i} 1) fun i a b h =>
    le_of_eq (congrArg _ (Fin.ext (by have := a.2; have := b.2; omega)))
  obtain ⟨DL⟩ := ex_df I L
  have ap0 : IsArithmeticProgressionAt k₀ (wt L) i₀ := ⟨0, k₀, le_rfl, fun j => by rw [hLw]; exact f0 j⟩
  have ap1 : IsArithmeticProgressionAt k₀ (wt L) i₁ := ⟨0, k₀, le_rfl, fun j => by rw [hLw]; exact f1 j⟩
  have h3 : 3 ≤ Fintype.card (AutomorphicRepresentationsGL.CP k) := by
    have := hB2M.2.1
    omega
  have ihL : EichlerShimuraSupercuspidal ι E₀ L.a v w₀ := fun P3 r3 hc3 hs3 _ hP3w hat3 =>
    ih L P3 _ r3 hc3 hs3 (finite_placesOver₄.union (eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae P3))) hat3 hP3w fun i hi => by
      rw [hLw]
      exact (fI i hi).2
  have hes := EichlerShimuraRankStep.eichlerShimuraAt_step hL hRD hR1 hCW hGW hDO ex3 n0 hB unr hBn2 hsp DL (l' := l') (l₁ := l₁) hR hνc
    (fun Pi P₁ e s e1 s1 u hu uR cuR su s1u => hEv k hBn2 h3 l' l₁ L DL i₀ i₁ pos W ne ap0 ap1
      (fun i => by rw [hl', hLw]) (fun i => by rw [hl₁, hLw]) Pi P₁ e s e1 s1 μ R hμ hR sg u hu uR cuR su s1u)
    v hw wR cwR h0 w₀w w₀c ihL
  exact EichlerShimuraWeightZero.es_of_down_of_dOf I hDn hDO n0 hB hBn1 hsp hc hs fS hat v hw hPw h0 w₀w w₀c
    (fun i hi => by rw [hl']; exact (fI i hi).1.symm) hes
end EichlerShimuraIwahori.EichlerShimuraInductiveStep
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open Crystallinity (IsPlaceOfEmbedding Free)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori

theorem eSI : EichlerShimuraImplication := by
  intro I hU hDn hL hGW hMU ex3 hE hDO hGa hLc k _ _ p _ ι E₀ M n P l S r ev n0 nM hBl hc hs fS hat w v hw hPw hspw
    hfree hwt
  obtain ⟨hRD, hR1, hCW, hLS⟩ := hLc
  have hLw : Laws p := (hLS p).1
  have key : ∀ (d n : ℕ) (l : AlgebraicWeight₂ (A0 k n)) (P : Cusp k (Fin (n + 1))) (S : Set (Pl k)) (r : Rep (n + 1) (Ol p)),
      M = n + d → 0 < n → Coh l.a P → SphIn P → S.Finite → AtS ι E₀ S (fun w => AutomorphicTensorProduct.sat (P.loc w)) r → (P.loc w).Sph →
      (∀ i, IsPlaceOfEmbedding ι i w ∨ IsPlaceOfEmbedding ι i (cP w) → 0 ≤ wt l i (Fin.last n) ∧ wt l i 0 + n ≤ M) →
      PolynomialKillsDcrisAt ι v r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (P.loc w))) := by
    intro d
    induction d with
    | zero =>
      intro n l P S r e n0 hc hs fS hat hPw hwt
      obtain rfl : M = n := by omega
      exact EichlerShimuraWeightZero.base I hDn hDO hGa hLw ev n0 hBl hc hs fS hat v hw hPw hspw hfree hwt
    | succ m ih =>
      intro n l P S r e n0 hc hs fS hat hPw hwt
      exact EichlerShimuraInductiveStep.step I hDn hGW hMU ex3 hE hDO hLw hRD hR1 hCW n0 e hBl hc hs fS hat v hw hPw hspw hfree hwt
        fun L P3 S' r3 a1 a2 a3 a4 a5 a6 => ih (n + 1) L P3 S' r3 (by omega) (by omega) a1 a2 a3 a4 a5 a6
  exact key (M - n) n l P S r (by omega) n0 hc hs fS hat hPw hwt

end EichlerShimuraIwahori
end
end
