import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightedPoints.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AllWeights.PairSeparation
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.ComplexConjugation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.MatricesFromTraces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.RealPlaceTangentBound
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DegreeShifting.FrobeniusApproximation
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.Recognition
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TiltAndAinf
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (LvJ IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ IsHyperspecialOutsideLevel AdmissibleFieldData IsHeckeEigenvalueOfRep TorsionRepOfLevel mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
theorem peT_holds : TwistedPointStatements.PeT := by
  intro L _ _ l m _ a δ₀ D A q V r E' hE K x t δ hP i k
  obtain ⟨hoff, -, -⟩ := V.two.off i
  obtain ⟨hOv, hFr, -⟩ := V.two.gal i
  have hφi : (V.Q.φ i)⁻¹ ∈ Gal L := inv_mem hFr.1
  have hne : V.Y.w i ≠ D.q₂ := by
    intro h; apply hoff; rw [D.hq₂.2.2.2, h]; simp
  have hcv := D.cvθ _ _ _ hne hOv hFr
  have hc := A.hcE (V.Y.w i)
  have htw := A.tw1 _ hφi
  obtain ⟨hs1, hs2⟩ := V.tw.sph (i, k)
  have htv := D.heckeValue₂ (V.Y.sph (i, k)) (V.Q.P i) (V.Q.φ i) (by rw [hs1]; exact hOv) hFr
  rw [hs1, hs2] at htv
  have hnear := hP.nearT (i, k)
  have hN : l ^ K ∣ Ideal.absNorm (V.Y.w i).asIdeal - 1 :=
    (pow_dvd_pow l (by have := hP.le; have := V.le; omega)).trans (V.spl i).2.2.1
  have h1 : 1 ≤ Ideal.absNorm (V.Y.w i).asIdeal :=
    Nat.one_le_iff_ne_zero.2 (fun e => (V.Y.w i).ne_bot (Ideal.absNorm_eq_zero_iff.1 e))
  have hu : ((incO hE (A.cE (V.Y.w i)) : OE E') : Ql l) = ((D.θ (V.Q.φ i)⁻¹ : Ol l) : Ql l) := by
    rw [← hcv]; exact congrArg (fun z : Ol l => (z : Ql l)) hc
  have hu0 : ((D.θ (V.Q.φ i)⁻¹ : Ol l) : Ql l) ≠ 0 := by
    intro h; exact (D.θ (V.Q.φ i)⁻¹).ne_zero (by exact_mod_cast h)
  have hesy : ((elementarySymmetricValue (fun s => incO hE (A.cE (V.Y.w i)) * t (i, s)) ((k : ℕ) + 1) : OE E') : Ql l) =
      ((D.θ (V.Q.φ i)⁻¹ : Ol l) : Ql l) ^ ((k : ℕ) + 1) * ((elementarySymmetricValue (fun s => t (i, s)) ((k : ℕ) + 1) : OE E') : Ql l) := by
    rw [CharpolyScalarMultiple.esymm_const_mul₂]; push_cast; rw [hu]
  have hco : (AutomorphyLiftingStatement.gen A.Rt (V.Q.φ i)⁻¹).val.charpoly.coeff (m - ((k : ℕ) + 1)) =
      ((D.θ (V.Q.φ i)⁻¹ : Ol l) : Ql l) ^ ((k : ℕ) + 1) *
        (AutomorphyLiftingStatement.gen D.R' (V.Q.φ i)⁻¹).val.charpoly.coeff (m - ((k : ℕ) + 1)) := by
    rw [htw]; exact CharpolyScalarMultiple.coeff_smul _ _ hu0 _ k.2
  rw [hesy, hco]
  dsimp only at htv hnear
  have hun : ‖((D.θ (V.Q.φ i)⁻¹ : Ol l) : Ql l)‖ ≤ 1 := CharpolyScalarMultiple.nOl _
  set u : Ql l := ((D.θ (V.Q.φ i)⁻¹ : Ol l) : Ql l) with hudef
  set T : Ql l := ((elementarySymmetricValue (fun s => t (i, s)) ((k : ℕ) + 1) : OE E') : Ql l) with hTdef
  set θv : Ql l := ((D.θ' (V.Y.sph (i, k)) : OE D.E) : Ql l) with hθdef
  set N : ℕ := Ideal.absNorm (V.Y.w i).asIdeal with hNdef
  have key : u ^ ((k : ℕ) + 1) * T - (-1) ^ ((k : ℕ) + 1) * (u ^ ((k : ℕ) + 1) *
      (AutomorphyLiftingStatement.gen D.R' (V.Q.φ i)⁻¹).val.charpoly.coeff (m - ((k : ℕ) + 1))) =
      u ^ ((k : ℕ) + 1) * ((T - θv) + θv * (1 - (N : Ql l) ^ (((k : ℕ) + 1) * ((k : ℕ) + 1 - 1) / 2))) := by
    linear_combination (u ^ ((k : ℕ) + 1)) * htv
  rw [key, norm_mul]
  have hA : ‖u ^ ((k : ℕ) + 1)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hun
  have hC : ‖θv * (1 - (N : Ql l) ^ (((k : ℕ) + 1) * ((k : ℕ) + 1 - 1) / 2))‖ ≤ ‖(l : Ql l)‖ ^ K := by
    rw [norm_mul, norm_sub_rev]
    exact (mul_le_mul (CharpolyScalarMultiple.norm_coe_integers_le_one₂ _) (CharpolyScalarMultiple.nPow N _ K h1 hN) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  have hB : ‖(T - θv) + θv * (1 - (N : Ql l) ^ (((k : ℕ) + 1) * ((k : ℕ) + 1 - 1) / 2))‖ ≤ max r (‖(l : Ql l)‖ ^ K) :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max hnear hC)
  exact (mul_le_mul hA hB (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (LvJ IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ IsHyperspecialOutsideLevel AdmissibleFieldData IsHeckeEigenvalueOfRep TorsionRepOfLevel mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace TwistedPointAssembly
open TwistedPointStatements
theorem assemble (hX : XiBd) (hR : RootNear) (hA : TwistedPointValues) (hN : PeN) : TwistedPointCriterion := by
  intro l m _ δ₀ hδ₀
  by_cases hm : 0 < m
  · obtain ⟨δ, rX, hrX, hX'⟩ := hX l m δ₀ hm hδ₀
    obtain ⟨r₀, hr₀, hN'⟩ := hN l m δ₀ (min rX (1 / 2)) hδ₀ (lt_min hrX (by norm_num))
    refine ⟨δ, r₀, hr₀, ?_⟩
    intro L _ _ a D A q V r E' hE K x t δ' hr hK hP
    obtain ⟨b2, hb2, hi⟩ := hN' L a D A q V r E' hE K x t δ' hr hK hP
    obtain ⟨h1, h2, h3, h4⟩ := hA L l m a δ₀ D A q V r E' hE K x t δ' b2 hP hb2
    refine ⟨fun z => incO hE (A.cE (V.Y.w z.1)) * t z, b2, fun z => rfl, hb2, h1, h2, h3, h4, ?_, ?_⟩
    · intro i s
      obtain ⟨m1, -, d1, -, -, -, -, hc, he, -⟩ := hi i
      have hlt : min rX (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      exact hR l m E' _ (fun s => incO hE (A.cE (V.Y.w i)) * t (i, s)) hm m1 d1 hc
        (fun k => lt_of_le_of_lt (he k) hlt) s
    · intro i
      obtain ⟨m1, m2, d1, d2, hd, hz, hs, -, he, hb⟩ := hi i
      exact hX' E' (2 * m + 1) _ _ (fun s => incO hE (A.cE (V.Y.w i)) * t (i, s)) (fun k => b2 (i, k)) _ m1 m2 d1 d2 hd hz hs
        (fun k => (he k).trans (min_le_left _ _)) (fun k => (hb k).trans (min_le_left _ _))
  · refine ⟨0, 1, one_pos, ?_⟩
    intro L _ _ a D
    exact absurd D.one (by omega)
end TwistedPointAssembly
theorem twistedPointCriterionReduction_of_values (hA : TwistedPointStatements.TwistedPointValues) (hN : TwistedPointStatements.PeN) : TwistedPointCriterionReduction := fun hX hR => TwistedPointAssembly.assemble hX hR hA hN
theorem twistedPointCriterionReduction_of_hypotheses (hA : TwistedPointStatements.TwistedPointValues) (hP : TwistedPointStatements.PeP) (hB : TwistedPointStatements.PeB) : TwistedPointCriterionReduction :=
  twistedPointCriterionReduction_of_values hA (TwistedPointNearness.peN_of hP peT_holds hB)
end WeightedShifting
end
end
section
open NumberField
open CharactersWithLocalConditions
open AutomorphyLiftingStatement (Ql Ol Rep IsRep)
noncomputable section
namespace WeightedShifting
namespace TwistedPointGaloisInverse
open CharpolyEvaluationScaling DiscriminantNorm

theorem finiteDimensional_realSubfield (L : Fld) [NumberField L] : FiniteDimensional ℚ (PolarisedDeformation.kp L) :=
  have h : PolarisedDeformation.kp L ≤ L := inf_le_left
  FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap
    fun _ _ e => (IntermediateField.inclusion h).injective e

theorem gal_mem {L : Fld} [NumberField L] [IsCMField L] {l m : ℕ} [Fact l.Prime] {a : ℕ} {δ₀ : ℝ}
    {D : WeightedPointData L l m a δ₀} {q : ℕ} (V : WeightedPointLevelData D q) (i : Fin q) : V.Q.φ i ∈ Gal L := by
  have := finiteDimensional_realSubfield L
  have : NumberField (PolarisedDeformation.kp L) := ⟨⟩
  have := V.ok.max i
  exact (V.sep i).1 (frob_Dec (V.ok.frob i))

theorem gen_coeff {l m : ℕ} [Fact l.Prime] (R : Rep m (Ol l)) (g : G) (k : ℕ) :
    ‖(AutomorphyLiftingStatement.gen R g).val.charpoly.coeff k‖ ≤ 1 :=
  coeff_le (R g).val k

theorem gen_inv {l m : ℕ} [Fact l.Prime] {H : Subgroup G} {R : Rep m (Ol l)} (hR : IsRep H R) {g : G}
    (hg : g ∈ H) : (AutomorphyLiftingStatement.gen R g⁻¹).val * (AutomorphyLiftingStatement.gen R g).val = 1 := by
  have h1 : R 1 = 1 := by
    have := hR.1 1 H.one_mem 1 H.one_mem
    rw [mul_one] at this
    exact mul_eq_left.1 this.symm
  have h2 : R g⁻¹ * R g = 1 := by rw [← hR.1 _ (H.inv_mem hg) _ hg, inv_mul_cancel, h1]
  have h3 : AutomorphyLiftingStatement.gen R g⁻¹ * AutomorphyLiftingStatement.gen R g = 1 := by
    simp only [AutomorphyLiftingStatement.gen, ← map_mul, h2, map_one]
  rw [← Units.val_mul, h3, Units.val_one]

theorem peP : TwistedPointStatements.PeP := by
  intro L _ _ l m _ a δ₀ D A q V i
  have hφ := gal_mem V i
  have hφi : (V.Q.φ i)⁻¹ ∈ Gal L := (Gal L).inv_mem hφ
  have hm : 0 < m := by have := D.one; omega
  have hdeg : ∀ M : Matrix (Fin m) (Fin m) (Ql l), M.charpoly.natDegree = m := fun M => by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  let X := (AutomorphyLiftingStatement.gen D.R' (V.Q.φ i)).val
  let Z := (AutomorphyLiftingStatement.gen D.R' (V.Q.φ i)⁻¹).val
  let t : Ql l := ((D.θ (V.Q.φ i)⁻¹ : Ol l) : Ql l)
  have hY : (AutomorphyLiftingStatement.gen A.Rt (V.Q.φ i)⁻¹).val = t • Z := A.tw1 _ hφi
  have hZX : Z * X = 1 := gen_inv D.rep hφ
  have ht : ‖t‖ = 1 := norm_unit _
  have ht0 : t ≠ 0 := by intro h; rw [h, norm_zero] at ht; exact zero_ne_one ht
  have hr : ∀ α ∈ X.charpoly.roots, ‖α‖ = 1 := by
    intro α hα
    have hα' : X.charpoly.IsRoot α := (Polynomial.mem_roots (Matrix.charpoly_monic X).ne_zero).1 hα
    have h1 : ‖α‖ ≤ 1 := norm_root_le (Matrix.charpoly_monic X) (gen_coeff _ _) hα'
    have hα0 : α ≠ 0 := by
      rintro rfl
      have e : X.charpoly.eval 0 = 0 := hα'
      have hdet := congrArg Matrix.det hZX
      rw [Matrix.det_mul, Matrix.det_one] at hdet
      rw [Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg] at e
      rcases mul_eq_zero.1 e with h | h
      · exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero) h
      · rw [h, mul_zero] at hdet; exact zero_ne_one hdet
    have hi : Z.charpoly.IsRoot α⁻¹ := by
      have e := eval_inv X Z hZX 1 α hα0
      rw [one_smul, one_mul, hα'.eq_zero, mul_zero, mul_zero] at e
      exact e
    have h2 : ‖α⁻¹‖ ≤ 1 := norm_root_le (Matrix.charpoly_monic Z) (gen_coeff _ _) hi
    rw [norm_inv] at h2
    have h3 := mul_inv_cancel₀ (norm_ne_zero_iff.2 hα0)
    refine le_antisymm h1 ?_
    nlinarith [norm_nonneg α, inv_nonneg.2 (norm_nonneg α)]
  refine ⟨Matrix.charpoly_monic _, Matrix.charpoly_monic _, hdeg _, hdeg _, ?_, norm_unit _, ?_,
    fun k => gen_coeff _ _ k⟩
  · have hsep : δ₀ ≤ ‖X.charpoly.discr‖ := (V.sep i).2.2
    have hd : X.charpoly.discr ≠ 0 := by
      intro h; rw [h, norm_zero] at hsep; linarith [D.pos.1]
    rw [hY, disc_inv hm X Z hZX hr t ht hd]; exact hsep
  · intro α β hα hβ
    rw [hY] at hα
    have hα' : Z.charpoly.IsRoot (t⁻¹ * α) := by
      have e : (t • Z).charpoly.eval α = 0 := hα
      rw [eval_smul Z t α ht0] at e
      exact (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ ht0)
    have hs := (V.sep i).2.1 (t⁻¹ * α) β hα' hβ
    convert hs using 3
    push_cast
    field_simp
    rfl

end TwistedPointGaloisInverse

theorem peP_holds : TwistedPointStatements.PeP := TwistedPointGaloisInverse.peP

end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (LvJ IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ IsHyperspecialOutsideLevel AdmissibleFieldData IsHeckeEigenvalueOfRep TorsionRepOfLevel mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ConjugatePlaceLemmas
theorem mem_integers_iff_norm_le_one {l : ℕ} [Fact l.Prime] (x : Ql l) : x ∈ Ol l ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe]; rfl
theorem norm_coe_integers_le_one {l : ℕ} [Fact l.Prime] (x : Ol l) : ‖(x : Ql l)‖ ≤ 1 := (mem_integers_iff_norm_le_one _).1 x.2
theorem norm_coe_coeffIntegers_le_one {l : ℕ} [Fact l.Prime] {E : Cf l} (o : OE E) : ‖(o : Ql l)‖ ≤ 1 := (LocalLiftingRing.mem_coefficientRing_iff.1 o.2).2
theorem norm_intCast_le_one_padic {l : ℕ} [Fact l.Prime] (c : ℤ) : ‖((c : ℤ) : Ql l)‖ ≤ 1 := by
  have := norm_coe_integers_le_one ((c : ℤ) : Ol l); simpa using this
theorem norm_prime_le_one_padic {l : ℕ} [Fact l.Prime] : ‖(l : Ql l)‖ ≤ 1 := by
  have := norm_intCast_le_one_padic (l := l) (l : ℤ); simpa using this
theorem norm_pow_sub_one_le_of_pow_dvd {l : ℕ} [Fact l.Prime] (N e K : ℕ) (h1 : 1 ≤ N) (hd : l ^ K ∣ N - 1) :
    ‖((N : Ql l) ^ e - 1)‖ ≤ ‖(l : Ql l)‖ ^ K := by
  have hz : ((l : ℤ) ^ K) ∣ (N : ℤ) - 1 := by
    have := Int.natCast_dvd_natCast.2 hd; push_cast [Nat.cast_sub h1] at this; exact this
  have hz2 : ((l : ℤ) ^ K) ∣ (N : ℤ) ^ e - 1 := hz.trans (by simpa using sub_dvd_pow_sub_pow (N : ℤ) 1 e)
  obtain ⟨c, hc⟩ := hz2
  have h3 : ((N : Ql l) ^ e - 1) = (l : Ql l) ^ K * ((c : ℤ) : Ql l) := by
    have := congrArg (fun z : ℤ => (z : Ql l)) hc; push_cast at this; exact this
  rw [h3, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (norm_intCast_le_one_padic c)
theorem conjPlace_conjPlace {L : Fld} [NumberField L] [IsCMField L] (w : Pl L) : cP (cP w) = w := AutomorphyLiftingStatement.cPl_cPl w
section
variable {L : Fld} [NumberField L] [IsCMField L] {l m : ℕ} [Fact l.Prime] {a : ℕ} {δ₀ : ℝ} {D : WeightedPointData L l m a δ₀} {q : ℕ}
theorem heckeVariable_succ_eq_X (V : WeightedPointLevelData D q) (b : V.Y.I) :
    tY V.Y (V.Y.inj b).1.1 ((V.Y.inj b).2.val + 1) = X (Sum.inl b) := by
  have h : ∃ c : V.Y.I, (V.Y.inj c).1.1 = (V.Y.inj b).1.1 ∧ (V.Y.inj c).2.val + 1 = (V.Y.inj b).2.val + 1 :=
    ⟨b, rfl, rfl⟩
  rw [tY, if_neg (Nat.succ_ne_zero _), dif_pos h]
  have hc := h.choose_spec
  have : h.choose = b := V.tw.inj (Prod.ext (Subtype.ext hc.1) (Fin.ext (by omega)))
  rw [this]
theorem exists_variable_at_conjPlace (A : WeightedPointGaloisData D) (V : WeightedPointLevelData D q) (i : Fin q) (k : Fin m) :
    ∃ b : V.Y.I, (V.Y.inj b).1.1 = cP (V.Y.w i) ∧ (V.Y.inj b).2 = k := by
  have hS2 : V.Y.w i ∉ D.S₂ := (V.two.off i).1
  have hwS : cP (V.Y.w i) ∉ D.S := by
    intro h
    have h2 := (A.base.2.2.1.1 _ h).2
    rw [conjPlace_conjPlace] at h2
    exact hS2 (by rw [D.hq₂.2.2.2]; simp [h2])
  have hwi : ∀ j, cP (V.Y.w i) ≠ V.Y.w j := fun j h => (V.two.off i).2.2 ⟨j, h.symm⟩
  obtain ⟨b, hb⟩ := (V.tw.rng (⟨cP (V.Y.w i), hwS⟩, k)).2 ⟨(V.spl i).2.1, hwi⟩
  exact ⟨b, by rw [hb], by rw [hb]⟩
theorem conj_mul_mul_conj_inv (A : WeightedPointGaloisData D) (φ : G) : (D.cx * φ * D.cx)⁻¹ = D.cx * φ⁻¹ * D.cx := by
  have h : D.cx⁻¹ = D.cx := inv_eq_of_mul_eq_one_right A.conj.1
  simp only [mul_inv_rev, h, mul_assoc]
theorem conjPlace_ne_auxPrime (V : WeightedPointLevelData D q) (i : Fin q) : cP (V.Y.w i) ≠ D.q₂ := by
  intro h
  apply (V.two.off i).1
  have : V.Y.w i = cP D.q₂ := by rw [← h, conjPlace_conjPlace]
  rw [D.hq₂.2.2.2, this]
  simp
end
end ConjugatePlaceLemmas
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (LvJ IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ IsHyperspecialOutsideLevel AdmissibleFieldData IsHeckeEigenvalueOfRep TorsionRepOfLevel mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ConjugateVariableValues
open ConjugatePlaceLemmas
section
variable {L : Fld} [NumberField L] [IsCMField L] {l m : ℕ} [Fact l.Prime] {a : ℕ} {δ₀ : ℝ} {D : WeightedPointData L l m a δ₀} {q : ℕ}
theorem keyPos (A : WeightedPointGaloisData D) (V : WeightedPointLevelData D q) {r : ℝ} {E' : Cf l} (hE : D.E ≤ E') {K : ℕ}
    {x : V.Y.T₁ →+* Trc E' K} {t δ : Fin q × Fin m → OE E'} (hP : PP V r hE x t δ) (i : Fin q) (k : Fin m) :
    ∃ o : OE E', mkT E' K o = mkT E' K (incO hE (A.cE (cP (V.Y.w i)))) ^ ((k : ℕ) + 1) *
        x (tY V.Y (cP (V.Y.w i)) ((k : ℕ) + 1)) ∧
      ‖((-1) ^ ((k : ℕ) + 1) * ((o : OE E') : Ql l)) -
        (((D.θ (D.cx * (V.Q.φ i)⁻¹ * D.cx)) : Ol l) : Ql l) ^ ((k : ℕ) + 1) *
          (AutomorphyLiftingStatement.gen D.R' (D.cx * (V.Q.φ i)⁻¹ * D.cx)).val.charpoly.coeff (m - ((k : ℕ) + 1))‖ ≤
        max r (‖(l : Ql l)‖ ^ K) := by
  obtain ⟨b, hb1, hb2⟩ := exists_variable_at_conjPlace A V i k
  obtain ⟨o, ho, hno⟩ := hP.near b (Or.inr ⟨i, hb1.symm⟩)
  have htY := heckeVariable_succ_eq_X V b
  rw [hb1, hb2] at htY
  obtain ⟨hov, hfr, -⟩ := V.two.gal i
  have hov' := WeightedShifting.FrobeniusConjugation.liesOver_complexConj_smul D.hcx hov
  have hfr' := WeightedShifting.FrobeniusConjugation.isFrobenius_complexConj_conj D.hcx hfr
  have hv := D.heckeValue₂ (V.Y.inj b) _ _ (by rw [hb1]; exact hov') hfr'
  rw [hb1, hb2, conj_mul_mul_conj_inv A] at hv
  have hcv := D.cvθ (cP (V.Y.w i)) _ _ (conjPlace_ne_auxPrime V i) hov' hfr'
  rw [conj_mul_mul_conj_inv A] at hcv
  have hcE := A.hcE (cP (V.Y.w i))
  have hc : ((A.cE (cP (V.Y.w i)) : OE D.E) : Ql l) = ((D.θ (D.cx * (V.Q.φ i)⁻¹ * D.cx) : Ol l) : Ql l) := by
    rw [← hcv, ← hcE]
    rfl
  refine ⟨incO hE (A.cE (cP (V.Y.w i))) ^ ((k : ℕ) + 1) * o, ?_, ?_⟩
  · rw [map_mul, map_pow, htY]
    rw [← ho]
  · have e1 : ((incO hE (A.cE (cP (V.Y.w i))) ^ ((k : ℕ) + 1) * o : OE E') : Ql l) =
        ((A.cE (cP (V.Y.w i)) : OE D.E) : Ql l) ^ ((k : ℕ) + 1) * (o : Ql l) := rfl
    rw [e1, hc]
    set θc := ((D.θ (D.cx * (V.Q.φ i)⁻¹ * D.cx) : Ol l) : Ql l) with hθc
    set cf := (AutomorphyLiftingStatement.gen D.R' (D.cx * (V.Q.φ i)⁻¹ * D.cx)).val.charpoly.coeff (m - ((k : ℕ) + 1))
    set N := Ideal.absNorm (cP (V.Y.w i)).asIdeal
    set e := ((k : ℕ) + 1) * ((k : ℕ) + 1 - 1) / 2
    set th := ((D.θ' (V.Y.inj b) : OE D.E) : Ql l)
    have hs : ((-1 : Ql l) ^ ((k : ℕ) + 1)) * ((-1) ^ ((k : ℕ) + 1)) = 1 := by rw [← mul_pow]; norm_num
    have hcf : cf = (-1) ^ ((k : ℕ) + 1) * ((N : Ql l) ^ e * th) := by
      calc cf = ((-1 : Ql l) ^ ((k : ℕ) + 1) * (-1) ^ ((k : ℕ) + 1)) * cf := by rw [hs, one_mul]
        _ = _ := by rw [hv]; ring
    have hx : (-1) ^ ((k : ℕ) + 1) * (θc ^ ((k : ℕ) + 1) * (o : Ql l)) - θc ^ ((k : ℕ) + 1) * cf =
        θc ^ ((k : ℕ) + 1) * (-1) ^ ((k : ℕ) + 1) * (((o : Ql l) - th) - ((N : Ql l) ^ e - 1) * th) := by
      rw [hcf]; ring
    rw [hx, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, mul_one]
    have hθ1 : ‖θc‖ ^ ((k : ℕ) + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_coe_integers_le_one _)
    have h1 : ‖(o : Ql l) - th‖ ≤ r := hno
    have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (fun h => (cP (V.Y.w i)).ne_bot (Ideal.absNorm_eq_zero_iff.1 h))
    have hK : K ≤ V.n + 2 := by have := hP.le; have := V.le; omega
    have h2 : ‖((N : Ql l) ^ e - 1) * th‖ ≤ ‖(l : Ql l)‖ ^ K := by
      rw [norm_mul]
      calc _ ≤ ‖(l : Ql l)‖ ^ (V.n + 2) * 1 :=
            mul_le_mul (norm_pow_sub_one_le_of_pow_dvd N e (V.n + 2) hN1 (V.spl i).2.2.2) (norm_coe_coeffIntegers_le_one _) (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
        _ ≤ _ := by rw [mul_one]; exact pow_le_pow_of_le_one (norm_nonneg _) norm_prime_le_one_padic hK
    have h3 : ‖((o : Ql l) - th) - ((N : Ql l) ^ e - 1) * th‖ ≤ max r (‖(l : Ql l)‖ ^ K) :=
      by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg]; exact max_le_max h1 h2)
    calc _ ≤ 1 * ‖((o : Ql l) - th) - ((N : Ql l) ^ e - 1) * th‖ :=
          mul_le_mul_of_nonneg_right hθ1 (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h3
theorem keyZero (A : WeightedPointGaloisData D) (V : WeightedPointLevelData D q) {r : ℝ} {E' : Cf l} (hE : D.E ≤ E') {K : ℕ}
    (x : V.Y.T₁ →+* Trc E' K) (i : Fin q) :
    ∃ o : OE E', mkT E' K o = mkT E' K (incO hE (A.cE (cP (V.Y.w i)))) ^ (0 : ℕ) *
        x (tY V.Y (cP (V.Y.w i)) 0) ∧
      ‖((-1) ^ (0 : ℕ) * ((o : OE E') : Ql l)) -
        (((D.θ (D.cx * (V.Q.φ i)⁻¹ * D.cx)) : Ol l) : Ql l) ^ (0 : ℕ) *
          (AutomorphyLiftingStatement.gen D.R' (D.cx * (V.Q.φ i)⁻¹ * D.cx)).val.charpoly.coeff (m - 0)‖ ≤
        max r (‖(l : Ql l)‖ ^ K) := by
  have hm : (AutomorphyLiftingStatement.gen D.R' (D.cx * (V.Q.φ i)⁻¹ * D.cx)).val.charpoly.coeff m = 1 := by
    have := Matrix.charpoly_monic (AutomorphyLiftingStatement.gen D.R' (D.cx * (V.Q.φ i)⁻¹ * D.cx)).val
    rw [Polynomial.Monic, Polynomial.leadingCoeff, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
    exact this
  refine ⟨1, ?_, ?_⟩
  · rw [pow_zero, one_mul, tY, if_pos rfl, map_one, map_one]
  · have e1 : ((1 : OE E') : Ql l) = 1 := rfl
    rw [Nat.sub_zero, hm, e1, pow_zero, pow_zero, one_mul, sub_self, norm_zero]
    exact le_max_of_le_right (pow_nonneg (norm_nonneg _) _)
end
end ConjugateVariableValues
theorem peB_holds : TwistedPointStatements.PeB := by
  intro L _ _ l m _ a δ₀ D A q V r E' hE K x t δ hP
  have key : ∀ z : Fin q × Fin (m + 1), ∃ o : OE E',
      mkT E' K o = mkT E' K (incO hE (A.cE (cP (V.Y.w z.1)))) ^ (z.2 : ℕ) * x (tY V.Y (cP (V.Y.w z.1)) z.2) ∧
      ‖((-1) ^ (z.2 : ℕ) * ((o : OE E') : Ql l)) -
        (((D.θ (D.cx * (V.Q.φ z.1)⁻¹ * D.cx)) : Ol l) : Ql l) ^ (z.2 : ℕ) *
          (AutomorphyLiftingStatement.gen D.R' (D.cx * (V.Q.φ z.1)⁻¹ * D.cx)).val.charpoly.coeff (m - z.2)‖ ≤ max r (‖(l : Ql l)‖ ^ K) := by
    rintro ⟨i, k⟩
    rcases k with ⟨_ | k, hk⟩
    · exact ConjugateVariableValues.keyZero A V hE x i
    · exact ConjugateVariableValues.keyPos A V hE hP i ⟨k, by omega⟩
  choose b2 hb2 using key
  exact ⟨b2, fun z => (hb2 z).1, fun i k => (hb2 (i, k)).2⟩
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace AdmissibleIndexValuation

theorem admissibleTwist_mono {n A B B₂ : ℕ} {j : ℤ} (h : OkJ n A B j) (hB : B ≤ B₂) : OkJ n A B₂ j := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨le_trans h1 (by exact_mod_cast hB), h2⟩

theorem admissibleTwist_of_mem_range {m A₀ B' : ℕ} {j : ℤ} (h1 : (A₀ : ℤ) ≤ j) (h2 : j ≤ (A₀ : ℤ) + 3 * m + 1) :
    OkJ m A₀ (B' + A₀ + 3 * m + 1) j := by
  refine ⟨?_, Or.inl h1⟩
  rw [abs_le]; push_cast; constructor <;> omega

theorem norm_pos (l : ℕ) [Fact l.Prime] : 0 < ‖(l : Ql l)‖ := by
  exact norm_pos_iff.2 (by exact_mod_cast (Fact.out : l.Prime).ne_zero)

theorem norm_lt (l : ℕ) [Fact l.Prime] : ‖(l : Ql l)‖ < 1 := LocalLiftingRing.norm_l

theorem one_ne {l : ℕ} [Fact l.Prime] (E' : Cf l) {K : ℕ} (hK : 0 < K) : (1 : FramedDeformation.Trc E' K) ≠ 0 := by
  intro h
  have h2 : NormFunctor.mkT E' K (1 : OE E') = 0 := by rw [map_one]; exact h
  rw [ReductionTraceMap.mkT_zero_iff] at h2
  have h3 : ‖(l : Ql l)‖ ^ K < 1 := pow_lt_one₀ (norm_nonneg _) (norm_lt l) hK.ne'
  simp at h2
  linarith

theorem hasLiftValuationLe_mul {l : ℕ} [Fact l.Prime] {E E' : Cf l} {K : ℕ} {ι : Type} (x : MvPolynomial ι (OE E) →+* FramedDeformation.Trc E' K)
    {e₁ e₂ : ℕ} {g₁ g₂ : MvPolynomial ι (OE E)} (h1 : HasLiftValuationLe x e₁ g₁) (h2 : HasLiftValuationLe x e₂ g₂) : HasLiftValuationLe x (e₁ + e₂) (g₁ * g₂) := by
  obtain ⟨o1, ho1, n1⟩ := h1
  obtain ⟨o2, ho2, n2⟩ := h2
  refine ⟨o1 * o2, by rw [map_mul, map_mul, ho1, ho2], ?_⟩
  have : ((o1 * o2 : OE E') : Ql l) = (o1 : Ql l) * (o2 : Ql l) := rfl
  rw [this, norm_mul, pow_add]
  exact mul_le_mul n1 n2 (by positivity) (norm_nonneg _)
end AdmissibleIndexValuation
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (LvJ IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ IsHyperspecialOutsideLevel AdmissibleFieldData IsHeckeEigenvalueOfRep TorsionRepOfLevel mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting

theorem pKillOf_holds : PKillOf := by
  intro hKD hKA hKT hAnn hUBd hXi hSmallSpreadSmallDefect hRed l m _ a δ₀ hδ₀
  obtain ⟨cΞ, r₁, hr₁, hXi'⟩ := hXi l m δ₀ hδ₀
  refine ⟨min r₁ (‖(l : Ql l)‖ ^ (a + 1)), lt_min hr₁ (pow_pos (AdmissibleIndexValuation.norm_pos l) _), ?_⟩
  intro L _ _ D A q A₀ B' N₁ iw
  have hm : 0 < m := lt_trans zero_lt_one D.one
  obtain ⟨cU, hcU⟩ := hUBd l m cΞ hm
  obtain ⟨Kx, hKx⟩ := exists_pow_lt_of_lt_one hr₁ (AdmissibleIndexValuation.norm_lt l)
  choose K1 hK1 using fun a₂ : ℕ => hAnn m L l D.E₀ D.E D.R' A.g₁ a D.c a₂ (m ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L))
    ((A₀ : ℤ) + m) A.base.1 A.base.2.1 D.big D.fin D.rep A.gram.1
  refine ⟨fun a₂ K' => N₁ * (2 * K' + 2 * a₂ + K1 a₂ * 2 ^ m * (m ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L) + 1) + cU q) +
    K1 a₂ + a + Kx + a₂ + 1, ?_⟩
  intro V
  by_cases hOk : OkS l V.S1 ∧ OkS l V.S2
  swap
  · refine ⟨∅, ?_⟩
    intro ℓ _ _ R a₂ K K' h r E' hE x t δ _ _ hP
    exact absurd ⟨(hRed L l m a δ₀ D A q V r E' hE K K le_rfl x t δ hP).2.2.2.1,
      (hRed L l m a δ₀ D A q V r E' hE K K le_rfl x t δ hP).2.2.2.2⟩ hOk
  choose bad1 hbad1 using fun a₂ => hK1 a₂ V.S1 D.m₀ hOk.1 D.sym
  choose bad2 hbad2 using fun a₂ => hK1 a₂ V.S2 D.m₀ hOk.2 D.sym
  refine ⟨(Finset.range (V.b + 1)).biUnion (fun a₂ => bad1 a₂ ∪ bad2 a₂), ?_⟩
  intro ℓ hℓ hyp234 R a₂ K K' h r E' hE x t δ hK hr hP hGen hAll
  obtain ⟨E2, hE2⟩ : ∃ E2, E2 = K1 a₂ * 2 ^ m * (m ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L) + 1) := ⟨_, rfl⟩
  have hK' : N₁ * (2 * K' + 2 * a₂ + E2 + cU q) + K1 a₂ + a + Kx + a₂ + 1 ≤ K := by rw [hE2]; exact hK
  have hPK : N₁ * (2 * K' + 2 * a₂ + E2 + cU q) ≤ K := by linarith
  have hKb := hP.le
  have hℓ1 : ℓ ∉ bad1 a₂ := fun h1 =>
    hℓ (Finset.mem_biUnion.2 ⟨a₂, Finset.mem_range.2 (by omega), Finset.mem_union_left _ h1⟩)
  have hℓ2 : ℓ ∉ bad2 a₂ := fun h1 =>
    hℓ (Finset.mem_biUnion.2 ⟨a₂, Finset.mem_range.2 (by omega), Finset.mem_union_right _ h1⟩)
  have hN : 0 < N₁ := by
    rcases Nat.eq_zero_or_pos N₁ with h0 | h0
    · exfalso
      have hS := (hAll.1 A₀ le_rfl (by omega)).1
      rw [h0, pow_zero, Ideal.one_eq_top] at hS
      have h1 := hS 1 (by trivial) (fun z hz => by simp at hz)
      rw [map_one] at h1
      exact AdmissibleIndexValuation.one_ne E' (by omega) h1
    · exact h0
  have hNr := hSmallSpreadSmallDefect L l m a δ₀ D A q V (a + 1) r E' hE K x t δ (by omega) (by omega)
    (le_trans hr (min_le_right _ _)) hP
  have hsub : V.S1 ⊆ V.S2 := by
    have hq := D.hq₂.2.2.2
    intro v hv
    simp only [WeightedPointLevelData.S1, WeightedPointLevelData.S2, addTaylorWilesPlaces, Finset.mem_union, hq, Finset.mem_insert] at hv ⊢
    tauto
  have hN1 := hNr.1 V.S1 subset_rfl hOk.1
  have hN2 := hNr.1 V.S2 hsub hOk.2
  have hRd := hRed L l m a δ₀ D A q V r E' hE K K' h x t δ hP
  have hG1 : GenericElementValuationLe (yP V V.S1 x) ℓ ((A₀ : ℤ) + m) a₂ := fun j h1 h2 =>
    (hGen j (AdmissibleIndexValuation.admissibleTwist_of_mem_range (by omega) (by omega))).1.2.1
  have hG2 : GenericElementValuationLe (yP V V.S2 x) ℓ ((A₀ : ℤ) + m) a₂ := fun j h1 h2 =>
    (hGen j (AdmissibleIndexValuation.admissibleTwist_of_mem_range (by omega) (by omega))).2.1.2.1
  have hAn1 := fun (F : DeepFaceLevel l m V.S1 D.m₀ V.b) => hbad1 a₂ ℓ hyp234.1 hℓ1 hyp234.2.1 K V.b E' hE F.lev F.A
    (yP V V.S1 x) (by omega) F.off F.deep F.sph hN1.1 hG1 hN1.2.1
  have hAn2 := fun (F : DeepFaceLevel l m V.S2 D.m₀ V.b) => hbad2 a₂ ℓ hyp234.1 hℓ2 hyp234.2.1 K V.b E' hE F.lev F.A
    (yP V V.S2 x) (by omega) F.off F.deep F.sph hN2.1 hG2 hN2.2.1

  refine ⟨fun j hj1 hj2 => ⟨?_, ?_⟩, fun v hv => ?_⟩
  · obtain ⟨ta, hv, hmem, o, ho, hn⟩ := hAn1 R.F₀
    have hGj := hGen j (AdmissibleIndexValuation.admissibleTwist_of_mem_range (by omega) (by omega))
    rw [hRd.2.1]
    exact hKD L l m q D.E₀ V.S1 D.E E' K K' N₁ a₂ E2 h (extendHeckePoint V.Y V.S1 x) (twistedSatakeGeneric l m V.S1 j ℓ) _ _ hN
      ((Nat.mul_le_mul_left N₁ (by omega : K' + a₂ + E2 ≤ 2 * K' + 2 * a₂ + E2 + cU q)).trans hPK)
      (hAll.1 j hj1 hj2).1 hGj.1.1 ⟨ta, hmem, hv, o, ho, by rw [hE2]; exact hn⟩
  · obtain ⟨tb, hvb, hmemb, ob, hob, hnb⟩ := hAn2 R.F₁
    have hGj := hGen j (AdmissibleIndexValuation.admissibleTwist_of_mem_range (by omega) (by omega))
    obtain ⟨t', b2, ht', hb2, hδ', hz3, hz4, hnorm, _, hbd⟩ := hXi' L a D A q V r E' hE K x t δ
      (le_trans hr (min_le_left _ _))
      (le_trans (pow_le_pow_of_le_one (norm_nonneg _) (AdmissibleIndexValuation.norm_lt l).le (by omega)) hKx.le) hP
    obtain ⟨u, hu, huv, ou, hou, hun⟩ := hcU L D.E₀ q (2 * m + 1) V.S2 V.Y.w D.E E' K (j : ℤ) hE (twistedTaylorWilesHeckePoint A V x) t' b2
      hNr.2.1 (fun z => by rw [ht' z]; exact ((A.cE _).isUnit.map (NormFunctor.incO hE)).mul (hP.unit z)) hnorm hz3 hz4 hbd
    have hS := (hAll.1 j hj1 hj2).2
    simp only [GaloisPointFamilies.I₁, scaledVanishingIdeal, Ideal.map_mul (satakeTaylorWiles l m q _ V.Y.w (j : ℤ)), Ideal.map_span, Set.image_singleton] at hS
    rw [hRd.2.2.1]
    exact hKT L l m q D.E₀ V.S2 V.Y.w D.E E' A.cE D.cv K K' N₁ a₂ E2 (cU q) h (extendHeckePoint V.Y V.S2 x) (twistedSatakeGeneric l m V.S2 j ℓ)
      _ _ _ A.hcE hN ((Nat.mul_le_mul_left N₁ (by omega : K' + cU q + a₂ + E2 ≤ 2 * K' + 2 * a₂ + E2 + cU q)).trans hPK)
      hS hGj.2.2.1 ⟨tb, hmemb, hvb, ob, hob, by rw [hE2]; exact hnb⟩ ⟨u, hu, huv, ou, hou, hun⟩
  · obtain ⟨ta, hva, hmema, oa, hoa, hna⟩ := hAn1 (R.Fa v)
    have hGt := hGen (R.ja v true) (AdmissibleIndexValuation.admissibleTwist_mono (R.ok v hv true).1 (by omega))
    have hGf := hGen (R.ja v false) (AdmissibleIndexValuation.admissibleTwist_mono (R.ok v hv false).1 (by omega))
    obtain ⟨g1, hg1, hv1, hV1⟩ := hGt.1.1
    obtain ⟨g2, hg2, hv2, hV2⟩ := hGf.1.1
    have hA := hKA L l m q D.E₀ V.S1 D.E E' K K' N₁ (a₂ + a₂) E2 h (extendHeckePoint V.Y V.S1 x)
      (twistedSatakeGeneric l m V.S1 (R.ja v true) ℓ * twistedSatakeGeneric l m V.S1 (R.ja v false) ℓ) _ _ _ hN
      ((Nat.mul_le_mul_left N₁ (by omega : 2 * K' + (a₂ + a₂) + E2 ≤ 2 * K' + 2 * a₂ + E2 + cU q)).trans hPK)
      (hAll.2 v hv)
      ⟨g1 * g2, by rw [map_mul, hg1, hg2], fun z hz => by
        rcases Finset.mem_union.1 (MvPolynomial.vars_mul g1 g2 hz) with h' | h'
        exacts [hv1 z h', hv2 z h'], AdmissibleIndexValuation.hasLiftValuationLe_mul _ hV1 hV2⟩
      ⟨ta, hmema, hva, oa, hoa, by rw [hE2]; exact hna⟩
    rw [hRd.2.1]
    rcases hA with hA | hA
    exacts [⟨true, hA⟩, ⟨false, hA⟩]
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (LvJ IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ IsHyperspecialOutsideLevel AdmissibleFieldData IsHeckeEigenvalueOfRep TorsionRepOfLevel mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
def LocalGlobalAtTaylorWilesPlace {L : Fld} [NumberField L] [IsCMField L] {l m a : ℕ} [Fact l.Prime] {δ₀ : ℝ} {D : WeightedPointData L l m a δ₀} {q : ℕ} (V : WeightedPointLevelData D q)
    {E' : Cf l} {K : ℕ} (Lq : ℕ) (σ σ₂ : G → Matrix (Fin m) (Fin m) (Trc E' K)) (t' δ : Fin q × Fin m → OE E')
    (b2 : Fin q × Fin (m + 1) → OE E') (i : Fin q) : Prop :=
  (σ (V.Q.φ i)⁻¹).charpoly.map (truncationReduction₂ E' (Nat.sub_le K Lq)) =
      ∏ s, (Polynomial.X - Polynomial.C (mkT E' (K - Lq) (t' (i, s)))) ∧
    (∀ k : ℕ, truncationReduction₂ E' (Nat.sub_le K Lq) (σ (V.Q.τ i) * σ (V.Q.φ i)⁻¹ ^ k).trace = ∑ s, mkT E' (K - Lq) (δ (i, s) * t' (i, s) ^ k)) ∧
    (∀ h ∈ Ine (V.Q.P i) ⊓ Gal L, (σ₂ h).map (truncationReduction₂ E' (Nat.sub_le K Lq)) = 1 ∧
      (σ (D.cx * h * D.cx)).map (truncationReduction₂ E' (Nat.sub_le K Lq)) = 1) ∧
    (σ (D.cx * (V.Q.φ i)⁻¹ * D.cx)).charpoly.map (truncationReduction₂ E' (Nat.sub_le K Lq)) =
      ∑ k : Fin (m + 1), Polynomial.C ((-1) ^ (k : ℕ) * mkT E' (K - Lq) (b2 (i, k))) * Polynomial.X ^ (m - k)
def IsTwistedParameterChoice {L : Fld} [NumberField L] [IsCMField L] {l m a : ℕ} [Fact l.Prime] {δ₀ : ℝ} {D : WeightedPointData L l m a δ₀} (A : WeightedPointGaloisData D) {q : ℕ}
    (V : WeightedPointLevelData D q) {E' : Cf l} (hE : D.E ≤ E') {K : ℕ} (x : V.Y.T₁ →+* Trc E' K) (t t' : Fin q × Fin m → OE E')
    (b2 : Fin q × Fin (m + 1) → OE E') : Prop :=
  (∀ z, t' z = incO hE (A.cE (V.Y.w z.1)) * t z) ∧
  ∀ z, mkT E' K (b2 z) = mkT E' K (incO hE (A.cE (cP (V.Y.w z.1)))) ^ (z.2 : ℕ) * x (tY V.Y (cP (V.Y.w z.1)) z.2)
def LocalGlobalAtTwistedPoint : Prop := ∀ (l m : ℕ) [Fact l.Prime] (a : ℕ) (δ₀ : ℝ), 0 < δ₀ → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ a₃ : ℕ, ∃ Lq N : ℕ,
  ∀ (L : Fld) [NumberField L] [IsCMField L] (D : WeightedPointData L l m a δ₀) (A : WeightedPointGaloisData D) (q : ℕ) (V : WeightedPointLevelData D q) (M K : ℕ) (r : ℝ)
    (E' : Cf l) (hE : D.E ≤ E') (x : V.Y.T₁ →+* Trc E' K) t δ (J : Type) [Fintype J]
    (X₁ : J → TaylorWilesGaloisPoint l D.ι D.E₀ (2 * m) q m (2 * m + 1) V.S2 V.Y.w V.Q.φ V.Q.τ) (j : ℤ) ρ ρ₂ κ σ σ₂ κ',
    N ≤ K → a + 1 ≤ M → r ≤ r₀ → PP V r hE x t δ → NearGaloisTriple A.χ D.E₀ D.c M (yP V V.S1 x) D.R' A.R₂ ρ ρ₂ κ →
    NearGaloisTriple A.χ D.E₀ D.c M (twistedSphericalHeckePoint A V x) A.Rt A.R₂t σ σ₂ κ' → TwistedPairSpanContainsPrimePow L a₃ σ σ₂ κ' j →
    KillP (SpQ D.E₀) (twistedTaylorWilesHeckePoint A V x) ((vanishingIdealTaylorWiles X₁).map (satakeTaylorWiles l m q V.S2 V.Y.w j)) →
    ∃ (t' : Fin q × Fin m → OE E') (b2 : Fin q × Fin (m + 1) → OE E'), IsTwistedParameterChoice A V hE x t t' b2 ∧ ∀ i, LocalGlobalAtTaylorWilesPlace V Lq σ σ₂ t' δ b2 i
def TransferSigmaToRho : Prop := ∀ (l m : ℕ) [Fact l.Prime] (a : ℕ) (δ₀ : ℝ) (L : Fld) [NumberField L] [IsCMField L] (D : WeightedPointData L l m a δ₀)
    (A : WeightedPointGaloisData D) (q : ℕ) (V : WeightedPointLevelData D q) (M K K' Lq : ℕ) (h : K' ≤ K) (r : ℝ) (E' : Cf l) (hE : D.E ≤ E')
    (x : V.Y.T₁ →+* Trc E' K) t δ ρ ρ₂ κ σ σ₂ κ' (t' : Fin q × Fin m → OE E') (b2 : Fin q × Fin (m + 1) → OE E'),
    K' + 2 * a + m * m + Lq ≤ K → a + 1 ≤ M → PP V r hE x t δ → NearGaloisTriple A.χ D.E₀ D.c M (yP V V.S1 x) D.R' A.R₂ ρ ρ₂ κ →
    NearGaloisTriple A.χ D.E₀ D.c M (twistedSphericalHeckePoint A V x) A.Rt A.R₂t σ σ₂ κ' → IsTwistedParameterChoice A V hE x t t' b2 → (∀ i, LocalGlobalAtTaylorWilesPlace V Lq σ σ₂ t' δ b2 i) →
    AtQ V ((truncationReduction₂ E' h).comp x) t δ fun g => (ρ g).map (truncationReduction₂ E' h)
def CompatibilityOfTwoStages : Prop := LocalGlobalAtTwistedPoint → TransferSigmaToRho → WeightedPointUniformExistence
end WeightedShifting
end
end
section
noncomputable section
namespace WeightedShifting
namespace TwoStageCompatibility
theorem of_stages (hS : LocalGlobalAtTwistedPoint) (hR : TransferSigmaToRho) : WeightedPointUniformExistence := by
  intro l m _ a δ₀ hδ
  obtain ⟨r₀, hr₀, hS'⟩ := hS l m a δ₀ hδ
  refine ⟨r₀, hr₀, fun a₃ => ?_⟩
  obtain ⟨Lq, N, hL⟩ := hS' a₃
  refine ⟨Lq + N + 2 * a + m * m, ?_⟩
  intro L _ _ D A q V M K K' h r E' hE x t δ J _ X₁ j ρ ρ₂ κ σ σ₂ κ' hK hM hr hP hρ hσ hPS hKill
  obtain ⟨t', b2, hTB, hAt⟩ :=
    hL L D A q V M K r E' hE x t δ J X₁ j ρ ρ₂ κ σ σ₂ κ' (by omega) hM hr hP hρ hσ hPS hKill
  exact hR l m a δ₀ L D A q V M K K' Lq h r E' hE x t δ ρ ρ₂ κ σ σ₂ κ' t' b2 (by omega) hM hP hρ hσ hTB hAt
theorem residueMapAtPoint_holds : CompatibilityOfTwoStages := of_stages
end TwoStageCompatibility
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
def ResiduallySeparatedRoots : Prop := ∀ (l m : ℕ) [Fact l.Prime] (a : ℕ) (δ₀ : ℝ) (L : Fld) [NumberField L] [IsCMField L] (D : WeightedPointData L l m a δ₀)
  (A : WeightedPointGaloisData D) (q : ℕ) (V : WeightedPointLevelData D q) (E' : Cf l) (t' : Fin q × Fin m → OE E') (i : Fin q), (∀ s, IsUnit (t' (i, s))) →
  (∀ s, ∃ α : Ql l, (AutomorphyLiftingStatement.gen A.Rt (V.Q.φ i)⁻¹).val.charpoly.IsRoot α ∧ ‖(t' (i, s) : Ql l) - α‖ < 1) →
  (∀ s β, (AutomorphyLiftingStatement.gen A.R₂t (V.Q.φ i)⁻¹).val.charpoly.IsRoot β → ‖(t' (i, s) : Ql l) - β‖ = 1) ∧
  ∀ s (u : OE E'), u * t' (i, s) = 1 → ∀ β, (AutomorphyLiftingStatement.gen A.Rt (D.cx * (V.Q.φ i)⁻¹ * D.cx)).val.charpoly.IsRoot β →
    ‖(u : Ql l) - β‖ = 1
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace TwistedLocalGlobalNearness
theorem nearRepresentation_mono {L : Fld} {l m K : ℕ} [Fact l.Prime] {E' : Cf l} {M M' : ℕ} (hM : M' ≤ M)
    {ρ : G → Matrix (Fin m) (Fin m) (Trc E' K)} {R : Rep m (Ol l)} (h : RepCongruentModPrimePow L M ρ R) : RepCongruentModPrimePow L M' ρ R := by
  intro g hg i i'
  obtain ⟨o, ho, hc⟩ := h g hg i i'
  refine ⟨o, ho, le_trans hc ?_⟩
  have h1 : ‖(l : Ql l)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one (Ql l) l
  exact pow_le_pow_of_le_one (norm_nonneg _) h1 hM
theorem localGlobalAtTwistedPoint_of (hLG : LGq) (hX : TwistedPointCriterion) (hN : PointNearRepresentation) (hRd : ReductionOfPoint) (hB : DisjointRootsBezoutOne) (hSep : ResiduallySeparatedRoots) : LocalGlobalAtTwistedPoint := by
  intro l m _ a δ₀ hδ
  obtain ⟨cΞ, r₀, hr₀, hXi⟩ := hX l m δ₀ hδ
  have hl1 : ‖(l : Ql l)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one (Ql l) l
  have hl0 : 0 < ‖(l : Ql l)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  refine ⟨min r₀ ‖(l : Ql l)‖, lt_min hr₀ hl0, fun a₃ => ?_⟩
  by_cases hm : 0 < m
  swap
  · refine ⟨0, 0, ?_⟩
    intro L _ _ D
    exact absurd D.one (by omega)
  obtain ⟨Lq, hLq⟩ := hLG l m cΞ a₃ hm
  have hlt : ‖(l : Ql l)‖ < 1 := by exact LocalLiftingRing.norm_l
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hr₀ hlt
  refine ⟨Lq, N₀ + 1, ?_⟩
  intro L _ _ D A q V M K r E' hE x t δ J _ X₁ j ρ ρ₂ κ σ σ₂ κ' hK hM hr hP hρ hσ hPS hKill
  have hKr : ‖(l : Ql l)‖ ^ K ≤ r₀ :=
    le_trans (pow_le_pow_of_le_one (norm_nonneg _) hl1 (by omega : N₀ ≤ K)) hN₀.le
  obtain ⟨t', b2, ht', hb2, hδz, ht'z, hb2z, hnorm, hroot, hxi⟩ :=
    hXi L a D A q V r E' hE K x t δ (le_trans hr (min_le_left _ _)) hKr hP
  refine ⟨t', b2, ⟨ht', hb2⟩, fun i => ?_⟩
  have hOk := (hRd L l m a δ₀ D A q V r E' hE K K le_rfl x t δ hP).2.2.2.2
  have hNr := hN L l m a δ₀ D A q V 1 r E' hE K x t δ one_pos (by omega) (by simpa using le_trans hr (min_le_right _ _)) hP
  have hu : ∀ z, IsUnit (t' z) := fun z => by
    rw [ht' z]; exact ((A.cE (V.Y.w z.1)).isUnit.map (NormFunctor.incO hE)).mul (hP.unit z)
  have hpl : ∀ i, (l : 𝓞 L) ∉ (V.Y.w i).asIdeal ∧ TameTaylorWilesSystems.Ov (V.Y.w i) (V.Q.P i) ∧ IsFrob L (V.Q.P i) (V.Q.φ i) ∧
      V.Q.τ i ∈ Ine (V.Q.P i) ⊓ Gal L ∧ (Ideal.absNorm (V.Y.w i).asIdeal : Trc E' K) = 1 := fun i => ⟨fun hin => (V.two.off i).1 (A.base.2.2.2.2 (show V.Y.w i ∈ UnitaryTraceFormula.ovP L l from hin)),
    (V.two.gal i).1, (V.two.gal i).2.1, (V.two.gal i).2.2.1, hnorm i⟩
  have hSp := fun i => hSep l m a δ₀ L D A q V E' t' i (fun s => hu _) (fun s => hroot i s)
  have hb1 : ∀ i, ∃ A B : Polynomial (Trc E' K), A * (∏ s, (Polynomial.X - Polynomial.C (NormFunctor.mkT E' K (t' (i, s))))) +
      B * (σ₂ (V.Q.φ i)⁻¹).charpoly = 1 := fun i =>
    hB m L l K E' A.R₂t σ₂ (fun s => t' (i, s)) (V.Q.φ i)⁻¹ (by omega) (inv_mem (hpl i).2.2.1.1)
      (nearRepresentation_mono (by omega) hσ.near.2) (hSp i).1
  have hb2' : ∀ i, ∃ A B : Polynomial (Trc E' K), A * (∏ s, (Polynomial.C (NormFunctor.mkT E' K (t' (i, s))) * Polynomial.X - 1)) +
      B * (σ (D.cx * (V.Q.φ i)⁻¹ * D.cx)).charpoly = 1 := by
    intro i
    have hg : D.cx * (V.Q.φ i)⁻¹ * D.cx ∈ Gal L := A.conj.2 _ (inv_mem (hpl i).2.2.1.1)
    let u : Fin m → OE E' := fun s => (((hu (i, s)).unit⁻¹ : (OE E')ˣ) : OE E')
    have hut : ∀ s, u s * t' (i, s) = 1 := fun s => (hu (i, s)).val_inv_mul
    obtain ⟨U, W, h⟩ := hB m L l K E' A.Rt σ u _ (by omega) hg (nearRepresentation_mono (by omega) hσ.near.1)
      (fun s β hβ => (hSp i).2 s (u s) (hut s) β hβ)
    refine ⟨Polynomial.C (∏ s, NormFunctor.mkT E' K (u s)) * U, W, ?_⟩
    have hprod : (∏ s, (Polynomial.C (NormFunctor.mkT E' K (t' (i, s))) * Polynomial.X - 1)) =
        Polynomial.C (∏ s, NormFunctor.mkT E' K (t' (i, s))) * ∏ s, (Polynomial.X - Polynomial.C (NormFunctor.mkT E' K (u s))) := by
      rw [map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [mul_sub, ← Polynomial.C_mul, ← map_mul, mul_comm (t' (i, s)), hut s, map_one, Polynomial.C_1]
    have hone : Polynomial.C (∏ s, NormFunctor.mkT E' K (u s)) * Polynomial.C (∏ s, NormFunctor.mkT E' K (t' (i, s))) = 1 := by
      rw [← Polynomial.C_mul, ← Finset.prod_mul_distrib, ← Polynomial.C_1]
      congr 1
      exact Finset.prod_eq_one fun s _ => by rw [← map_mul, hut s, map_one]
    rw [hprod, ← h, show Polynomial.C (∏ s, NormFunctor.mkT E' K (u s)) * U * (Polynomial.C (∏ s, NormFunctor.mkT E' K (t' (i, s))) *
      ∏ s, (Polynomial.X - Polynomial.C (NormFunctor.mkT E' K (u s)))) = (Polynomial.C (∏ s, NormFunctor.mkT E' K (u s)) *
      Polynomial.C (∏ s, NormFunctor.mkT E' K (t' (i, s)))) * (U * ∏ s, (Polynomial.X - Polynomial.C (NormFunctor.mkT E' K (u s)))) by ring,
      hone, one_mul]
  exact hLq L D.ι D.E₀ A.χ V.S2 q (2 * m + 1) V.Y.w V.Q.φ V.Q.τ V.Q.P D.cx K D.E E' hE (twistedTaylorWilesHeckePoint A V x) J X₁ j σ σ₂ κ' t' δ b2
    A.base.1 D.fin A.cyc hOk D.hcx A.conj.2 hpl hNr.2.1 hKill hσ.smoothHomTriple₂ (hσ.tid j) hPS hu hδz ht'z hb2z hxi hb1 hb2' i
end TwistedLocalGlobalNearness
end WeightedShifting
end
end
section
namespace WeightedShifting
theorem taylorWilesCompatibilityReduction_of_separated (hSep : ResiduallySeparatedRoots) (hR : TransferSigmaToRho) : TaylorWilesCompatibilityReduction :=
  fun hLG _ _ hXi _ hB1 _ hPN hRd => TwoStageCompatibility.of_stages (TwistedLocalGlobalNearness.localGlobalAtTwistedPoint_of hLG hXi hPN hRd hB1 hSep) hR
end WeightedShifting
end
section
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace CharacterNearness
variable {l : ℕ} [Fact l.Prime]

theorem eps_near {K : ℕ} (hK : K ≠ 0) {g : G} (hg : g ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ K))) : ‖eps l g - 1‖ < 1 := by
  have h1 := NormFunctor.InverseCyclotomicFrobenius.eps_mod (p := l) hg
  have e : eps l g - 1 = (((((WeilDeligneTheory.padicCyclotomicCharacter₃ l g : ℤ_[l]ˣ) : ℤ_[l]) - 1 : ℤ_[l]) : ℚ_[l]) : Ql l) := by
    rw [PadicInt.coe_sub, PadicInt.coe_one]; push_cast; rfl
  rw [e, PadicAlgCl.norm_extends, PadicInt.padic_norm_e_of_padicInt, PadicInt.norm_lt_one_iff_dvd]
  have hk : ((WeilDeligneTheory.padicCyclotomicCharacter₃ l g : ℤ_[l]ˣ) : ℤ_[l]) - 1 ∈ RingHom.ker (PadicInt.toZModPow (p := l) K) := by
    rw [RingHom.mem_ker, map_sub, h1, map_one, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hk
  exact (dvd_pow_self _ hK).trans hk

theorem chi_near {χ : G →* ℤ_[l]ˣ} (hinv : ∀ g, sQ χ g * eps l g = 1) {K : ℕ} (hK : K ≠ 0) {g : G}
    (hg : g ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ K))) (k : ℕ) : ‖sQ χ g ^ k - 1‖ < 1 := by
  have he := FramedDeformation.LocalCyclotomicFrobenius.norm_eps' (l := l) g
  have hs : sQ χ g = (eps l g)⁻¹ := eq_inv_of_mul_eq_one_left (hinv g)
  have hn : ‖sQ χ g‖ = 1 := by rw [hs, norm_inv, he, inv_one]
  exact UltrametricNearOne.pow_near hn (by rw [hs]; exact UltrametricNearOne.inv_near he (eps_near hK hg)) k

theorem frob_mem {L : Fld} {q n : ℕ} {Q : FramedDeformation.TaylorWilesPrimes q} {T : Finset (Ideal Zb)} (hQ : Q.Ok l n (PolarisedDeformation.kp L) L T) (i : Fin q) :
    Q.φ i ∈ Gal L ∧ Q.φ i ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ (n + 2))) := by
  have hm := hQ.frob i
  exact Subgroup.mem_inf.1 (hQ.split i (Subgroup.mem_inf.2 ⟨FramedDeformation.LocalCyclotomicFrobenius.frob_dec (hQ.max i) hm, hm.1⟩))

theorem gen_mul {m : ℕ} {H : Subgroup G} {r : Rep m (Ol l)} (hom : IsHom H r) {g h : G} (hg : g ∈ H) (hh : h ∈ H) :
    (AutomorphyLiftingStatement.gen r g).val * (AutomorphyLiftingStatement.gen r h).val = (AutomorphyLiftingStatement.gen r (g * h)).val := by
  rw [AutomorphyLiftingStatement.gen, AutomorphyLiftingStatement.gen, AutomorphyLiftingStatement.gen, hom g hg h hh, map_mul, Units.val_mul]

theorem gen_one {m : ℕ} {H : Subgroup G} {r : Rep m (Ol l)} (hom : IsHom H r) : (AutomorphyLiftingStatement.gen r 1).val = 1 := by
  have := hom 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at this
  rw [AutomorphyLiftingStatement.gen, mul_eq_left.1 this.symm, map_one, Units.val_one]

end CharacterNearness
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ResidualRootSeparation

theorem unit_cast {l : ℕ} [Fact l.Prime] (u : (Ol l)ˣ) :
    ((((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l)) * ((u : Ol l) : Ql l) = 1 := by
  rw [← MulMemClass.coe_mul, ← Units.val_mul, inv_mul_cancel]; rfl

theorem unit_ne {l : ℕ} [Fact l.Prime] (u : (Ol l)ˣ) : ((u : Ol l) : Ql l) ≠ 0 := by
  intro h; have := CharpolyEvaluationScaling.norm_unit u; rw [h, norm_zero] at this; exact zero_ne_one this

theorem norm_coefficientInteger_le_one₂ {l : ℕ} [Fact l.Prime] {E' : Cf l} (u : OE E') : ‖(u : Ql l)‖ ≤ 1 :=
  CharpolyEvaluationScaling.norm_coe_padicIntegers_le_one ⟨(u : Ql l), (Subring.mem_inf.1 u.2).2⟩

end ResidualRootSeparation

theorem residuallySeparatedRoots_holds : ResiduallySeparatedRoots := by
  intro l m _ a δ₀ L _ _ D A q V E' t' i hU hnear
  obtain ⟨hφ, hφc⟩ := CharacterNearness.frob_mem V.ok i
  have hh : (V.Q.φ i)⁻¹ ∈ Gal L := inv_mem hφ
  have hcc := A.conj.1
  have hg' : D.cx * (V.Q.φ i)⁻¹ * D.cx ∈ Gal L := A.conj.2 _ hh
  have hk : D.cx * (V.Q.φ i)⁻¹⁻¹ * D.cx ∈ Gal L := A.conj.2 _ (inv_mem hh)
  have hom := D.rep.1
  have hsep := (V.sep i).2.1
  have hθ₁ := CharpolyEvaluationScaling.norm_unit (D.θ (V.Q.φ i)⁻¹)
  have hθ₂ := CharpolyEvaluationScaling.norm_unit (D.θ (D.cx * (V.Q.φ i)⁻¹ * D.cx))
  have hθ₁0 := ResidualRootSeparation.unit_ne (D.θ (V.Q.φ i)⁻¹)
  have hθ₂0 := ResidualRootSeparation.unit_ne (D.θ (D.cx * (V.Q.φ i)⁻¹ * D.cx))
  have hA : ∀ s, ∃ α : Ql l, (AutomorphyLiftingStatement.gen D.R' (V.Q.φ i)⁻¹).val.charpoly.IsRoot α ∧
      ‖(t' (i, s) : Ql l) - ((D.θ (V.Q.φ i)⁻¹ : Ol l) : Ql l) * α‖ < 1 := by
    intro s
    obtain ⟨α₀, hr, hc⟩ := hnear s
    rw [A.tw1 _ hh] at hr
    refine ⟨_, CharpolyRootScaling.root_smul _ hθ₁0 hr, ?_⟩
    rw [← mul_assoc, mul_inv_cancel₀ hθ₁0, one_mul]; exact hc
  have hS : ∀ α β : Ql l, (AutomorphyLiftingStatement.gen D.R' (V.Q.φ i)⁻¹).val.charpoly.IsRoot α →
      (AutomorphyLiftingStatement.gen D.R' (D.cx * (V.Q.φ i)⁻¹ * D.cx)).val.charpoly.IsRoot β →
      ‖α * β * (((D.θ (V.Q.φ i)⁻¹ : Ol l) : Ql l) * ((D.θ (D.cx * (V.Q.φ i)⁻¹ * D.cx) : Ol l) : Ql l)) - 1‖ = 1 := by
    intro α β h1 h2
    have := hsep α β h1 h2
    rwa [Units.val_mul, MulMemClass.coe_mul] at this
  constructor
  · intro s β hβ
    obtain ⟨α, hαr, hαc⟩ := hA s
    have hβn := CharpolyRootScaling.gen_root A.R₂t _ hβ
    have hβ0 : β ≠ 0 := by intro h0; rw [h0, norm_zero] at hβn; exact zero_ne_one hβn
    rw [A.tw2 _ hh, A.dual _ hh, smul_smul] at hβ
    have hs := CharacterNearness.chi_near A.inv (K := V.n + 2) (by omega) (inv_mem hφc) (m - 1)
    have hs1 := UltrametricNearOne.near_one (norm_one (α := Ql l)) hs
    have hs0 : sQ A.χ (V.Q.φ i)⁻¹ ^ (m - 1) ≠ 0 := by intro h0; rw [h0, norm_zero] at hs1; exact zero_ne_one hs1
    have key := ResidualRootSeparation.unit_cast (D.θ (D.cx * (V.Q.φ i)⁻¹ * D.cx))
    have hi0 : ((((D.θ (D.cx * (V.Q.φ i)⁻¹ * D.cx))⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at key; exact zero_ne_one key
    have hγ := CharpolyRootScaling.root_smul _ (mul_ne_zero hi0 hs0) hβ
    rw [Matrix.charpoly_transpose] at hγ
    have e : D.cx * (V.Q.φ i)⁻¹ * D.cx * (D.cx * (V.Q.φ i)⁻¹⁻¹ * D.cx) = 1 := by
      rw [show D.cx * (V.Q.φ i)⁻¹ * D.cx * (D.cx * (V.Q.φ i)⁻¹⁻¹ * D.cx) =
        D.cx * (V.Q.φ i)⁻¹ * (D.cx * D.cx) * (V.Q.φ i)⁻¹⁻¹ * D.cx by group, hcc, mul_one, mul_inv_cancel_right, hcc]
    have hZX : (AutomorphyLiftingStatement.gen D.R' (D.cx * (V.Q.φ i)⁻¹ * D.cx)).val * (AutomorphyLiftingStatement.gen D.R' (D.cx * (V.Q.φ i)⁻¹⁻¹ * D.cx)).val = 1 := by
      rw [CharacterNearness.gen_mul hom hg' hk, e, CharacterNearness.gen_one hom]
    have hβ' := CharpolyRootScaling.root_inv hZX hγ
    refine UltrametricNearOne.core_one rfl ?_ hθ₂ (CharpolyRootScaling.gen_root D.R' _ hβ') hs hαc (hS α _ hαr hβ')
    rw [mul_inv, inv_inv]
    calc _ = ((((D.θ (D.cx * (V.Q.φ i)⁻¹ * D.cx))⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) *
          ((D.θ (D.cx * (V.Q.φ i)⁻¹ * D.cx) : Ol l) : Ql l) * sQ A.χ (V.Q.φ i)⁻¹ ^ (m - 1) * (β * β⁻¹) := by ring
      _ = _ := by rw [key, mul_inv_cancel₀ hβ0]; ring
  · intro s u hu β hβ
    obtain ⟨α, hαr, hαc⟩ := hA s
    have hβn := CharpolyRootScaling.gen_root A.Rt _ hβ
    rw [A.tw1 _ hg'] at hβ
    have hβ' := CharpolyRootScaling.root_smul _ hθ₂0 hβ
    have hut : (u : Ql l) * (t' (i, s) : Ql l) = 1 := by
      have := congrArg (fun x : OE E' => (x : Ql l)) hu
      simpa using this
    have hu1 := ResidualRootSeparation.norm_coefficientInteger_le_one₂ u
    have ht1 := ResidualRootSeparation.norm_coefficientInteger_le_one₂ (t' (i, s))
    have hm := congrArg norm hut
    rw [norm_mul, norm_one] at hm
    have hun : ‖(u : Ql l)‖ = 1 := by nlinarith [norm_nonneg (u : Ql l), norm_nonneg (t' (i, s) : Ql l)]
    refine UltrametricNearOne.core_two hut rfl ?_ hun hβn.le hαc (hS α _ hαr hβ')
    rw [← mul_assoc, mul_inv_cancel₀ hθ₂0, one_mul]
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (mkT incO)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace CharacterTwistStatements
def TwistCharacterTruncationExists : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (l m : ℕ) [Fact l.Prime] (a : ℕ) (δ₀ : ℝ) (D : WeightedPointData L l m a δ₀)
  (E' : Cf l) (hE : D.E ≤ E') (K : ℕ), ∃ θb : G → (Trc E' K)ˣ, IsHom (Gal L) θb ∧ θb 1 = 1 ∧ LocalLiftingRing.Sm (Gal L) θb ∧
    ∀ g ∈ Gal L, ∀ o : OE E', (o : Ql l) = ((D.θ g : Ol l) : Ql l) → (θb g : Trc E' K) = mkT E' K o
def TwistPreservesSmoothHom : Prop := ∀ (F : Fld) (l m K : ℕ) [Fact l.Prime] (E' : Cf l) (ρ : G → Matrix (Fin m) (Fin m) (Trc E' K))
  (θb : G → (Trc E' K)ˣ), IsHom (Gal F) ρ → ρ 1 = 1 → LocalLiftingRing.Sm (Gal F) ρ → IsHom (Gal F) θb → θb 1 = 1 → LocalLiftingRing.Sm (Gal F) θb →
  IsHom (Gal F) (fun g => (θb g : Trc E' K) • ρ g) ∧ ((θb 1 : Trc E' K) • ρ 1) = 1 ∧ LocalLiftingRing.Sm (Gal F) (fun g => (θb g : Trc E' K) • ρ g)
def NearRepMonotone : Prop := ∀ (F : Fld) (l m K : ℕ) [Fact l.Prime] (E' : Cf l) (M M' : ℕ) (ρ : G → Matrix (Fin m) (Fin m) (Trc E' K))
  (R : Rep m (Ol l)), M' ≤ M → RepCongruentModPrimePow F M ρ R → RepCongruentModPrimePow F M' ρ R
def TraceIdentityAtComparisonPlaces : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (l m : ℕ) [Fact l.Prime] (a : ℕ) (δ₀ : ℝ) (D : WeightedPointData L l m a δ₀)
  (A : WeightedPointGaloisData D) (q : ℕ) (V : WeightedPointLevelData D q) (M K : ℕ) (r : ℝ) (E' : Cf l) (hE : D.E ≤ E') (x : V.Y.T₁ →+* Trc E' K) t δ ρ ρ₂ κ σ σ₂ κ',
  PP V r hE x t δ → NearGaloisTriple A.χ D.E₀ D.c M (yP V V.S1 x) D.R' A.R₂ ρ ρ₂ κ →
  NearGaloisTriple A.χ D.E₀ D.c M (twistedSphericalHeckePoint A V x) A.Rt A.R₂t σ σ₂ κ' →
  ∀ w ∈ ComparisonPlaces₃ l D.c D.E₀ V.S2, ∀ (P : Ideal Zb) (φ : G), TameTaylorWilesSystems.Ov w P → IsFrob L P φ →
    φ⁻¹ ∈ Gal L ∧ D.cv w = D.θ φ⁻¹ ∧ (σ φ⁻¹).trace = mkT E' K (incO hE (A.cE w : OE D.E)) * (ρ φ⁻¹).trace
def TwistCharacterAtTaylorWilesPlaces : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (l m : ℕ) [Fact l.Prime] (a : ℕ) (δ₀ : ℝ) (D : WeightedPointData L l m a δ₀)
  (A : WeightedPointGaloisData D) (q : ℕ) (V : WeightedPointLevelData D q) (i : Fin q),
  V.Q.φ i ∈ Gal L ∧ V.Q.τ i ∈ Gal L ∧ D.cx * (V.Q.φ i)⁻¹ * D.cx ∈ Gal L ∧
  D.θ (V.Q.φ i)⁻¹ = D.cv (V.Y.w i) ∧ D.θ (D.cx * (V.Q.φ i)⁻¹ * D.cx) = D.cv (cP (V.Y.w i)) ∧ D.θ (V.Q.τ i) = 1 ∧
  ∀ h ∈ Ine (V.Q.P i) ⊓ Gal L, D.cx * h * D.cx ∈ Gal L ∧ D.θ (D.cx * h * D.cx) = 1
end CharacterTwistStatements
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (mkT incO)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace TruncatedMatrixMaps

theorem isHom_pow {M : Type} [Monoid M] {H : Subgroup G} {r : G → M} (hr : IsHom H r) (h1 : r 1 = 1) {g : G} (hg : g ∈ H) :
    ∀ k : ℕ, r (g ^ k) = r g ^ k
  | 0 => by simpa using h1
  | k + 1 => by rw [pow_succ, hr _ (H.pow_mem hg k) _ hg, isHom_pow hr h1 hg k, pow_succ]

theorem coe_inclusion_coefficient_eq {L : Fld} [NumberField L] [IsCMField L] {l m a : ℕ} [Fact l.Prime] {δ₀ : ℝ} {D : WeightedPointData L l m a δ₀} (A : WeightedPointGaloisData D)
    {E' : Cf l} (hE : D.E ≤ E') (w : Pl L) :
    ((incO hE (A.cE w : OE D.E) : OE E') : Ql l) = ((D.cv w : Ol l) : Ql l) := by
  rw [← A.hcE w]; rfl

theorem poly_down {l : ℕ} [Fact l.Prime] {E' : Cf l} {K K₁ K' : ℕ} (h : K' ≤ K) (h₁ : K' ≤ K₁) (h₂ : K₁ ≤ K)
    (P : Polynomial (Trc E' K)) (Q : Polynomial (Trc E' K₁)) (e : P.map (truncationReduction₂ E' h₂) = Q) :
    P.map (truncationReduction₂ E' h) = Q.map (truncationReduction₂ E' h₁) := by
  rw [← e, Polynomial.map_map, ConjugatePlaceNorms.truncationReduction_comp_truncationReduction]

theorem mat_down {l m : ℕ} [Fact l.Prime] {E' : Cf l} {K K₁ K' : ℕ} (h : K' ≤ K) (h₁ : K' ≤ K₁) (h₂ : K₁ ≤ K)
    (P : Matrix (Fin m) (Fin m) (Trc E' K)) (e : P.map (truncationReduction₂ E' h₂) = 1) : P.map (truncationReduction₂ E' h) = 1 := by
  have : P.map (truncationReduction₂ E' h) = (P.map (truncationReduction₂ E' h₂)).map (truncationReduction₂ E' h₁) := by
    rw [Matrix.map_map, ← RingHom.coe_comp, ConjugatePlaceNorms.truncationReduction_comp_truncationReduction]
  rw [this, e, Matrix.map_one _ (map_zero _) (map_one _)]

theorem map_smul_mat {A B : Type} [CommRing A] [CommRing B] {m : ℕ} (f : A →+* B) (u : A) (M : Matrix (Fin m) (Fin m) A) :
    (u • M).map f = f u • M.map f := by
  ext i j; simp

theorem tr_map {A B : Type} [CommRing A] [CommRing B] {m : ℕ} (f : A →+* B) (M : Matrix (Fin m) (Fin m) A) :
    (M.map f).trace = f M.trace := by
  simp [Matrix.trace, map_sum]

end TruncatedMatrixMaps
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (mkT incO)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace TwistedToUntwistedTransfer
open CharacterTwistStatements TruncatedMatrixMaps

theorem phRho_asm (hB : TwistCharacterTruncationExists) (hTw : TwistPreservesSmoothHom) (hN : NearRepMonotone) (hW : TraceIdentityAtComparisonPlaces) (hQ : TwistCharacterAtTaylorWilesPlaces) (hT : TrEq) (hX : TwistTransferBoundedLoss) : TransferSigmaToRho := by
  intro l m _ a δ₀ L _ _ D A q V M K K' Lq h r E' hE x t δ ρ ρ₂ κ σ σ₂ κ' t' b2 hK hM hP hρ hσ hTB hAt
  obtain ⟨θb, hθm, hθ1, hθs, hθv⟩ := hB L l m a δ₀ D E' hE K
  obtain ⟨h1, h2, h3⟩ := hTw L l m K E' ρ θb hρ.smoothHomTriple₂.h1.1 hρ.smoothHomTriple₂.h1.2.1 hρ.smoothHomTriple₂.h1.2.2 hθm hθ1 hθs
  have hTr := hT m L l D.E₀ a D.c K V.S2 E' A.Rt A.g₁ σ (fun g => (θb g : Trc E' K) • ρ g) A.base.1 D.big A.rep.2.1
    A.gram.2.2.1 hσ.smoothHomTriple₂.h1.1 hσ.smoothHomTriple₂.h1.2.1 hσ.smoothHomTriple₂.h1.2.2 h1 h2 h3 (hN L l m K E' M (a + 1) σ A.Rt hM hσ.near.1)
    (by
      intro w hw P φ hO hF
      obtain ⟨hφ, hcv, he⟩ := hW L l m a δ₀ D A q V M K r E' hE x t δ ρ ρ₂ κ σ σ₂ κ' hP hρ hσ w hw P φ hO hF
      rw [he, Matrix.trace_smul, smul_eq_mul, hθv _ hφ _ (by rw [coe_inclusion_coefficient_eq A hE w, hcv])])
  have hKa : K' + a ≤ K := by omega
  have hXf := hX m L l a K (K' + a) E' D.R' A.g₁ ρ σ θb hKa (by have := D.one; omega) (by omega) hρ.smoothHomTriple₂.h1.1
    hσ.smoothHomTriple₂.h1.1 hθm A.gram.1 (hN L l m K E' M (a + 1) ρ D.R' hM hρ.near.1)
    (fun g hg => by rw [hTr g hg]; simp [Matrix.trace_smul])
  have hfd : K' ≤ K' + a := Nat.le_add_right K' a
  have hLq : K' ≤ K - Lq := by omega
  intro i
  obtain ⟨a1, a2, a3, a4⟩ := hAt i
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hQ L l m a δ₀ D A q V i
  have fi : (V.Q.φ i)⁻¹ ∈ Gal L := inv_mem f1
  have hone : ∀ g ∈ Gal L, D.θ g = 1 → θb g = 1 := fun g hg e =>
    Units.ext (by rw [hθv g hg 1 (by rw [e]; simp), map_one, Units.val_one])
  have down : ∀ g ∈ Gal L, (((θb g : Trc E' K) • ρ g).charpoly).map (truncationReduction₂ E' h) = (σ g).charpoly.map (truncationReduction₂ E' h) := by
    intro g hg
    rw [poly_down h hfd hKa _ _ (hXf g hg).1, poly_down h hfd hKa _ _ rfl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ((ρ (V.Q.φ i)⁻¹).map (truncationReduction₂ E' h)).charpoly = _
    set u : (Trc E' K')ˣ := Units.map (truncationReduction₂ E' h : Trc E' K →* Trc E' K') (θb (V.Q.φ i)⁻¹) with hu0
    have hu : (u : Trc E' K') = mkT E' K' (incO hE (A.cE (V.Y.w i) : OE D.E)) := by
      show truncationReduction₂ E' h (θb (V.Q.φ i)⁻¹ : Trc E' K) = _
      rw [hθv _ fi _ (by rw [coe_inclusion_coefficient_eq A hE, f4])]; rfl
    apply CharpolySmul.charpoly_of_smul u
    rw [← CharpolySmul.prod_scale, show (u : Trc E' K') = truncationReduction₂ E' h (θb (V.Q.φ i)⁻¹ : Trc E' K) from rfl, ← map_smul_mat,
      Matrix.charpoly_map, down _ fi, poly_down h hLq (Nat.sub_le K Lq) _ _ a1, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [show truncationReduction₂ E' h (θb (V.Q.φ i)⁻¹ : Trc E' K) = (u : Trc E' K') from rfl, hu]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_mul, Polynomial.map_C, hTB.1 (i, s), map_mul,
      ConjugatePlaceNorms.truncationReduction_apply_mk₃]
  · intro k
    show ((ρ (V.Q.τ i)).map (truncationReduction₂ E' h) * (ρ (V.Q.φ i)⁻¹).map (truncationReduction₂ E' h) ^ k).trace = _
    have hy : (V.Q.φ i)⁻¹ ^ k ∈ Gal L := (Gal L).pow_mem fi k
    have c2 := (hXf _ f2).2.1 _ hy
    have hρk : ρ (V.Q.τ i * (V.Q.φ i)⁻¹ ^ k) = ρ (V.Q.τ i) * ρ (V.Q.φ i)⁻¹ ^ k := by
      rw [hρ.smoothHomTriple₂.h1.1 _ f2 _ hy, isHom_pow hρ.smoothHomTriple₂.h1.1 hρ.smoothHomTriple₂.h1.2.1 fi]
    have hσk : σ (V.Q.τ i * (V.Q.φ i)⁻¹ ^ k) = σ (V.Q.τ i) * σ (V.Q.φ i)⁻¹ ^ k := by
      rw [hσ.smoothHomTriple₂.h1.1 _ f2 _ hy, isHom_pow hσ.smoothHomTriple₂.h1.1 hσ.smoothHomTriple₂.h1.2.1 fi]
    have hθk : θb (V.Q.τ i * (V.Q.φ i)⁻¹ ^ k) = θb (V.Q.φ i)⁻¹ ^ k := by
      rw [hθm _ f2 _ hy, hone _ f2 f6, one_mul, isHom_pow hθm hθ1 fi]
    have e1 : truncationReduction₂ E' h (σ (V.Q.τ i * (V.Q.φ i)⁻¹ ^ k)).trace =
        truncationReduction₂ E' h ((θb (V.Q.φ i)⁻¹ : Trc E' K) ^ k * (ρ (V.Q.τ i * (V.Q.φ i)⁻¹ ^ k)).trace) := by
      have := congrArg (truncationReduction₂ E' hfd) c2
      rwa [ConjugatePlaceNorms.truncationReduction_truncationReduction₅, ConjugatePlaceNorms.truncationReduction_truncationReduction₅, hθk, Units.val_pow_eq_pow_val] at this
    have e2 : truncationReduction₂ E' h (σ (V.Q.τ i * (V.Q.φ i)⁻¹ ^ k)).trace = ∑ s, mkT E' K' (δ (i, s) * t' (i, s) ^ k) := by
      have := congrArg (truncationReduction₂ E' hLq) (a2 k)
      rw [ConjugatePlaceNorms.truncationReduction_truncationReduction₅, ← hσk, map_sum] at this
      exact this
    have eL : (ρ (V.Q.τ i)).map (truncationReduction₂ E' h) * (ρ (V.Q.φ i)⁻¹).map (truncationReduction₂ E' h) ^ k =
        (ρ (V.Q.τ i * (V.Q.φ i)⁻¹ ^ k)).map (truncationReduction₂ E' h) := by
      rw [hρk, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_mul, map_pow]
    rw [eL, tr_map]
    have hvU : IsUnit (truncationReduction₂ E' h (θb (V.Q.φ i)⁻¹ : Trc E' K)) := (θb _).isUnit.map _
    apply (hvU.pow k).mul_left_cancel
    rw [← map_pow, ← map_mul, ← e1, e2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hθv _ fi _ (by rw [coe_inclusion_coefficient_eq A hE, f4]), map_pow, ConjugatePlaceNorms.truncationReduction_apply_mk₃, hTB.1 (i, s)]
    simp only [map_mul, map_pow]; ring
  · intro hh hh1
    obtain ⟨g1, g2⟩ := f7 hh hh1
    show (ρ (D.cx * hh * D.cx)).map (truncationReduction₂ E' h) = 1
    have sg : (σ (D.cx * hh * D.cx)).map (truncationReduction₂ E' hKa) = 1 :=
      mat_down hKa (by omega : K' + a ≤ K - Lq) (Nat.sub_le K Lq) _ (a3 hh hh1).2
    have := (hXf _ g1).2.2 (by rw [sg, hone _ g1 g2, Units.val_one, map_one, Matrix.map_one _ (map_zero _) (map_one _)])
    exact mat_down h (by omega : K' ≤ K' + a - a) _ _ this
  · show ((ρ (D.cx * (V.Q.φ i)⁻¹ * D.cx)).map (truncationReduction₂ E' h)).charpoly = _
    set u : (Trc E' K')ˣ := Units.map (truncationReduction₂ E' h : Trc E' K →* Trc E' K') (θb (D.cx * (V.Q.φ i)⁻¹ * D.cx)) with hu0
    have hu : (u : Trc E' K') = mkT E' K' (incO hE (A.cE (cP (V.Y.w i)) : OE D.E)) := by
      show truncationReduction₂ E' h (θb _ : Trc E' K) = _
      rw [hθv _ f3 _ (by rw [coe_inclusion_coefficient_eq A hE, f5])]; rfl
    have hcd : ∀ k : Fin (m + 1), mkT E' K' (b2 (i, k)) =
        (u : Trc E' K') ^ (k : ℕ) * ((truncationReduction₂ E' h).comp x) (tY V.Y (cP (V.Y.w i)) (k : ℕ)) := by
      intro k
      have := congrArg (truncationReduction₂ E' h) (hTB.2 (i, k))
      rw [hu]; simpa only [map_mul, map_pow, ConjugatePlaceNorms.truncationReduction_apply_mk₃, RingHom.comp_apply] using this
    apply CharpolySmul.charpoly_of_smul u
    rw [← CharpolySmul.sum_scale u (fun k => mkT E' K' (b2 (i, k))) (fun k => ((truncationReduction₂ E' h).comp x) (tY V.Y (cP (V.Y.w i)) (k : ℕ))) hcd,
      show (u : Trc E' K') = truncationReduction₂ E' h (θb (D.cx * (V.Q.φ i)⁻¹ * D.cx) : Trc E' K) from rfl, ← map_smul_mat,
      Matrix.charpoly_map, down _ f3, poly_down h hLq (Nat.sub_le K Lq) _ _ a4, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_mul, map_pow, map_neg, map_one,
      Polynomial.map_neg, Polynomial.map_one, ConjugatePlaceNorms.truncationReduction_apply_mk₃]

end TwistedToUntwistedTransfer
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (mkT incO)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace NearnessMonotoneTwist
open CharacterTwistStatements

theorem nearRepMonotone_holds : NearRepMonotone := by
  intro F l m K _ E' M M' ρ R hM hN g hg i i'
  obtain ⟨o, ho, hc⟩ := hN g hg i i'
  exact ⟨o, ho, le_trans hc (pow_le_pow_of_le_one (norm_nonneg _) LocalLiftingRing.norm_l.le hM)⟩

theorem twistPreservesSmoothHom_holds : TwistPreservesSmoothHom := by
  intro F l m K _ E' ρ θb hρ hρ1 hρs hθ hθ1 hθs
  refine ⟨fun a ha b hb => ?_, by rw [hθ1, hρ1, Units.val_one, one_smul], ?_⟩
  · simp only [hρ a ha b hb, hθ a ha b hb, Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
  · obtain ⟨N₁, f₁, h₁⟩ := hρs
    obtain ⟨N₂, f₂, h₂⟩ := hθs
    refine ⟨N₁ ⊔ N₂, inferInstance, fun g hg hN => ?_⟩
    show (θb g : Trc E' K) • ρ g = 1
    rw [h₁ g hg (AutomorphicRepresentationsGL.gal_anti le_sup_left hN), h₂ g hg (AutomorphicRepresentationsGL.gal_anti le_sup_right hN), Units.val_one, one_smul]

end NearnessMonotoneTwist
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (mkT incO)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace TwistCharacterReduction
open CharacterTwistStatements
variable {L : Fld} [NumberField L] [IsCMField L] {l m a : ℕ} [Fact l.Prime] {δ₀ : ℝ}

theorem θ_pow_val (D : WeightedPointData L l m a δ₀) {g : G} (hg : g ∈ Gal L) : ((D.θ g : Ol l) : Ql l) ^ D.l₂ = 1 := by
  have := congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) (D.θp g hg)
  simpa using this

theorem character_value_mem_integers (D : WeightedPointData L l m a δ₀) {E' : Cf l} (hE : D.E ≤ E') {g : G} (hg : g ∈ Gal L) : ((D.θ g : Ol l) : Ql l) ∈ OE E' := by
  have h := D.root _ (θ_pow_val D hg)
  unfold OE at h ⊢
  exact Subring.mem_inf.2 ⟨hE (Subring.mem_inf.1 h).1, (Subring.mem_inf.1 h).2⟩

def integralTwistValue (D : WeightedPointData L l m a δ₀) {E' : Cf l} (hE : D.E ≤ E') (g : G) : OE E' := if h : g ∈ Gal L then ⟨_, character_value_mem_integers D hE h⟩ else 1

def truncatedTwistValue (D : WeightedPointData L l m a δ₀) {E' : Cf l} (hE : D.E ≤ E') (K : ℕ) (g : G) : Trc E' K := mkT E' K (integralTwistValue D hE g)

theorem integralTwistValue_pow (D : WeightedPointData L l m a δ₀) {E' : Cf l} (hE : D.E ≤ E') (g : G) : integralTwistValue D hE g ^ D.l₂ = 1 := by
  unfold integralTwistValue
  split_ifs with h
  · apply Subtype.ext
    simpa using θ_pow_val D h
  · exact one_pow _

theorem truncatedTwistValue_pow (D : WeightedPointData L l m a δ₀) {E' : Cf l} (hE : D.E ≤ E') (K : ℕ) (g : G) : truncatedTwistValue D hE K g * truncatedTwistValue D hE K g ^ (D.l₂ - 1) = 1 := by
  unfold truncatedTwistValue
  rw [← pow_succ', Nat.sub_add_cancel D.pos.2, ← map_pow, integralTwistValue_pow, map_one]

def θbar (D : WeightedPointData L l m a δ₀) {E' : Cf l} (hE : D.E ≤ E') (K : ℕ) (g : G) : (Trc E' K)ˣ :=
  ⟨truncatedTwistValue D hE K g, truncatedTwistValue D hE K g ^ (D.l₂ - 1), truncatedTwistValue_pow D hE K g, by rw [mul_comm, truncatedTwistValue_pow]⟩

theorem θb_val (D : WeightedPointData L l m a δ₀) {E' : Cf l} (hE : D.E ≤ E') (K : ℕ) {g : G} (hg : g ∈ Gal L) (o : OE E') (ho : (o : Ql l) = ((D.θ g : Ol l) : Ql l)) :
    (θbar D hE K g : Trc E' K) = mkT E' K o := by
  show mkT E' K (integralTwistValue D hE g) = _
  congr 1
  unfold integralTwistValue
  rw [dif_pos hg]
  exact Subtype.ext ho.symm

theorem θ_one (D : WeightedPointData L l m a δ₀) : D.θ 1 = 1 := by
  have := D.θm 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at this
  exact (mul_eq_left.mp this.symm)

theorem twistCharacterTruncationExists_holds : TwistCharacterTruncationExists := by
  intro L _ _ l m _ a δ₀ D E' hE K
  refine ⟨θbar D hE K, fun g hg h hh => ?_, ?_, ?_, fun g hg o ho => θb_val D hE K hg o ho⟩
  · apply Units.ext
    rw [Units.val_mul, θb_val D hE K (mul_mem hg hh) (integralTwistValue D hE g * integralTwistValue D hE h), θb_val D hE K hg (integralTwistValue D hE g),
      θb_val D hE K hh (integralTwistValue D hE h), map_mul]
    all_goals simp [integralTwistValue, hg, hh, D.θm g hg h hh]
  · apply Units.ext
    rw [θb_val D hE K (one_mem _) 1 (by rw [θ_one]; simp), map_one, Units.val_one]
  · obtain ⟨N, hN, hθ⟩ := D.θs
    refine ⟨N, hN, fun g hg hg' => Units.ext ?_⟩
    rw [θb_val D hE K hg 1 (by rw [hθ g ⟨hg, hg'⟩]; simp), map_one, Units.val_one]

end TwistCharacterReduction
end WeightedShifting
end
end
section
namespace WeightedShifting
open CharacterTwistStatements in
theorem phRho_of (hW : TraceIdentityAtComparisonPlaces) (hQ : TwistCharacterAtTaylorWilesPlaces) (hT : TrEq) (hX : TwistTransferBoundedLoss) : TransferSigmaToRho :=
  TwistedToUntwistedTransfer.phRho_asm TwistCharacterReduction.twistCharacterTruncationExists_holds NearnessMonotoneTwist.twistPreservesSmoothHom_holds NearnessMonotoneTwist.nearRepMonotone_holds hW hQ hT hX
end WeightedShifting
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (LvJ IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ IsHyperspecialOutsideLevel AdmissibleFieldData IsHeckeEigenvalueOfRep TorsionRepOfLevel mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ComparisonPlaceTraceIdentity
open WeightedShifting.HeckeVariableInjection₂

theorem traceIdentityAtComparisonPlaces_holds : CharacterTwistStatements.TraceIdentityAtComparisonPlaces := by
  intro L _ _ l m _ a δ₀ D A q V M K r E' hE x t δ ρ ρ₂ κ σ σ₂ κ' hP hT hT' w hw P φ hOv hF
  have hm : 1 ≤ m := D.one.le
  have hw1 : w ∈ ComparisonPlaces₃ l D.c D.E₀ V.S1 := ⟨fun h => hw.1 (firstSet_subset_secondSet V h), hw.2⟩
  obtain ⟨b, hb1, hb0⟩ := exInj V (firstSet_subset_secondSet V) hw
  have hq : w ≠ D.q₂ := by
    rintro rfl
    exact hw.1 (by simp [WeightedPointLevelData.S2, addTaylorWilesPlaces, D.hq₂.2.2.2])
  have hρ := (hT.chp w hw1 P φ hOv hF).1.1
  have hσ := (hT'.chp w hw P φ hOv hF).1.1
  refine ⟨inv_mem hF.1, D.cvθ w P φ hq hOv hF, ?_⟩
  have hx : xv (twistedSphericalHeckePoint A V x) w true 1 = x (C (A.cE w : OE D.E)) * x (tY V.Y (V.Y.inj b).1.1 1) := by
    rw [xv, if_neg one_ne_zero, dif_pos ⟨hw.1, hw.2.1, hm⟩]
    simp [twistedSphericalHeckePoint, twistedTaylorWilesHeckePoint, twE, extendHeckePoint, hb1]
  have hy : xv (yP V V.S1 x) w true 1 = x (tY V.Y (V.Y.inj b).1.1 1) := by
    rw [xv, if_neg one_ne_zero, dif_pos ⟨hw1.1, hw1.2.1, hm⟩]
    simp [yP, extendHeckePoint, hb1]
  rw [hσ, hρ, hx, hy, hP.lin]

end ComparisonPlaceTraceIdentity
end WeightedShifting
end
end
