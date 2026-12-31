import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Comparison.Definitions
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LocalGlobalCompatibility
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.CharacterLifting
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.NonvanishingTestFunction
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.StableLattice
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Comparison.DeRhamCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.IdelicExistence
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.RegularNilpotent
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.HeckeCharacter
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.EulerPolynomials
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SingleMember
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.TensorAndDual
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.SphericalCriterion
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.UnramifiedCharacterCounts
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.ArtinAndTensorProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SolubleSteps
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.DisjointQuadraticSteps
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.DescentFrobeniusTraces
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.WeakInduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.FrobeniusMatching
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.StatementComparison
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.CyclicDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.PrescribedCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.ParallelWeight
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Main
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
import Gln.Functoriality.SmallRank.Assembly.CMFields.Functoriality
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.InducedIrreducible
import Gln.Reciprocity.RegularWeight.NumberFields.Places.QuadraticExtensions
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Semisimple.PowerSums
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Semisimple.FrattiniArgument
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Semisimple.IrreducibleSummands
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Semisimple.StableSubspaces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Semisimple.CliffordTheory
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.Basic
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Comparison.SemistablePeriodRing
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.PoleCounts
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.SignCharacters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.DeRhamCharacters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.Uniqueness
section

open DworkFamily.St

namespace RegularReciprocity.DeRhamCharTotallyReal
open AutomorphicRepresentationsGL

theorem c0_triv {k : CharactersWithLocalConditions.Fld} [NumberField k] (η : Hecke k) (c : ℤ) (h : LocalCoefficients.Alg η fun _ => c) :
    ∀ x ∈ ClassFieldsTheory.C0 k, (η.mul (Hecke.abs k c)).χ x = 1 := by
  rintro x ⟨h1, h2⟩
  show η.χ x * (Hecke.abs k c).χ x = 1
  rw [h x h1 h2, LocalCoefficients.Gal.alg_norm k c x h1 h2, ← Finset.prod_mul_distrib]
  simp

theorem fin_ord {k : CharactersWithLocalConditions.Fld} [NumberField k] (η : Hecke k) (h : ∀ x ∈ ClassFieldsTheory.C0 k, η.χ x = 1) :
    ∃ n : ℕ, 0 < n ∧ ∀ x, η.χ x ^ n = 1 := by
  obtain ⟨m, m0, hm⟩ := NonSolubleDescent.EmbeddingConjugation₂.exists_heckeChar_pow_eq_one_on_integral_units η
  let Z := (η.χ ^ m).ker
  have V : IsOpen {x : IdeleGroup₃ k | (∀ w, 0 < ((x.1.1 w : ℝˣ) : ℝ)) ∧ x.2 ∈ IntegralFiniteAdeleUnits k} := by
    refine IsOpen.inter ?_ ((isOpen_integralFiniteAdeleUnits (K := k)).preimage continuous_snd)
    show IsOpen {x : IdeleGroup₃ k | ∀ w, 0 < ((x.1.1 w : ℝˣ) : ℝ)}
    rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun w => ?_
    have c : Continuous fun x : IdeleGroup₃ k => ((x.1.1 w : ℝˣ) : ℝ) :=
      Units.continuous_val.comp ((continuous_apply w).comp (continuous_fst.comp continuous_fst))
    exact isOpen_lt continuous_const c
  have sub : {x : IdeleGroup₃ k | (∀ w, 0 < ((x.1.1 w : ℝˣ) : ℝ)) ∧ x.2 ∈ IntegralFiniteAdeleUnits k} ⊆ (Z : Set (IdeleGroup₃ k)) := fun x hx => by
    have e : x = (x.1, 1) * (1, x.2) := Prod.ext (mul_one _).symm (one_mul _).symm
    have c : η.χ (x.1, 1) = 1 := h _ ⟨rfl, hx.1⟩
    show (η.χ ^ m) x = 1
    rw [MonoidHom.pow_apply, e, map_mul, c, one_mul]
    exact hm _ hx.2
  have m1 : (1 : IdeleGroup₃ k) ∈ {x : IdeleGroup₃ k | (∀ w, 0 < ((x.1.1 w : ℝˣ) : ℝ)) ∧ x.2 ∈ IntegralFiniteAdeleUnits k} :=
    ⟨fun w => by simp, (IntegralFiniteAdeleUnits k).one_mem⟩
  have nb : (Z : Set (IdeleGroup₃ k)) ∈ nhds (1 : IdeleGroup₃ k) := Filter.mem_of_superset (V.mem_nhds m1) sub
  have hZ : IsOpen (Z : Set (IdeleGroup₃ k)) := Subgroup.isOpen_of_mem_nhds Z (g := 1) nb
  have fi := (ClassFieldsTheory.openSub k Z hZ).2.2.1 (by
    rintro _ ⟨a, rfl⟩
    show (η.χ ^ m) _ = 1
    rw [MonoidHom.pow_apply]
    exact (congrArg (· ^ m) (η.triv a)).trans (one_pow m))
  refine ⟨m * Z.index, Nat.mul_pos m0 (Nat.pos_of_ne_zero fi.index_ne_zero), fun x => ?_⟩
  have := Z.pow_index_mem x
  rw [MonoidHom.mem_ker, MonoidHom.pow_apply, map_pow, ← pow_mul, mul_comm] at this
  exact this


theorem pow_one_rc {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {k : CharactersWithLocalConditions.Fld} [NumberField k] {η : Hecke k}
    {ψ : AbsGaloisRat → Ql l} (hrc : IsGaloisCharacterOfHecke ι η ψ) (n : ℕ) (hn : ∀ x, η.χ x ^ n = 1) : ∀ g ∈ Gal k, ψ g ^ n = 1 := by
  have h0 := LocalCoefficients.Gal.rc_abs (ι := ι) (k := k) 0
  have lp : ∀ v y, (η.loc v y) ^ n = 1 := fun v y => by rw [Hecke.loc_apply, hn]
  have h1 : IsGaloisCharacterOfHecke ι (Hecke.abs k ((0 : ℤ) : ℂ)) (fun g => ψ g ^ n) :=
    ⟨⟨fun x hx y hy => by simp only [hrc.1.1 x hx y hy, mul_pow], by simp only [hrc.1.2.1, one_pow],
      hrc.1.2.2.pow n⟩, fun P hP hl w => by
      rw [← h0.2 P hP hl w, map_pow, hrc.2 P hP hl w, ← Units.val_pow_eq_pow_val]
      refine (congrArg Units.val (lp _ _)).trans ?_
      simp⟩
  intro g hg
  simpa using LocalCoefficients.Gal.rc_uniq h1 h0 g hg

theorem chR (p : ℕ) [Fact p.Prime] : ChR p := by
  intro F _ r tr hr hd
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota p
  have er : r = PolarisedDeformation.c1 fun g => Matrix.GeneralLinearGroup.det (r g) := LocalCoefficients.Lift.eq_r1 r
  rw [er] at hr hd ⊢
  obtain ⟨η, a, ν, hrc, hwt, -, -⟩ := PolarisedDeformation.quotientKrullDim.setup ι _ hr hd
  obtain ⟨b, hb⟩ := LocalCoefficients.Gal.par_of_tr (LocalCoefficients.Lift.fc η) tr ⟨_, hwt⟩
  have ha : ∀ τ, a τ = b 0 := fun τ => LocalCoefficients.Gal.wt_uniq hwt hb τ
  have al : LocalCoefficients.Alg η fun _ => b 0 := by
    have e : (fun τ => a τ) = fun _ => b 0 := funext ha
    rw [← e]; exact LocalCoefficients.alg_of_wt hwt
  have rc0 := LocalCoefficients.Lift.rc_mul hrc (LocalCoefficients.Gal.rc_abs (ι := ι) (k := F) (b 0))
  obtain ⟨n, n0, hn⟩ := fin_ord _ (c0_triv η (b 0) al)
  have pw := pow_one_rc rc0 n hn
  refine ⟨-(b 0), n, n0, fun g hg => ?_⟩
  have := pw g hg
  rw [PolarisedDeformation.quotientKrullDim.c1_val]
  have ee : AutomorphyLiftingStatement.eps p g = eps p g := rfl
  rw [ee, mul_pow, ← zpow_natCast (eps p g ^ b 0), ← zpow_mul] at this
  rw [neg_mul, zpow_neg]
  exact eq_inv_of_mul_eq_one_left this

end RegularReciprocity.DeRhamCharTotallyReal

namespace RegularReciprocity
theorem hCharR (B : Basic) : HCharR := DeRhamCharTotallyReal.hCharR_of B PadicHodgeComparison.ctx DworkFamily.T.lat DeRhamCharTotallyReal.chR
end RegularReciprocity
end
section

open DworkFamily.St

namespace RegularReciprocity.CyclotomicCharIntegral
open St
variable {p : ℕ} [Fact p.Prime]

theorem mem_Ol' {x : Ql p} : x ∈ AutomorphyLiftingStatement.Ol p ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe]; rfl

theorem norm_le_one_of_pow {x : Ql p} {M : ℝ} (h : ∀ n : ℕ, ‖x ^ n‖ ≤ M) : ‖x‖ ≤ 1 := by
  by_contra hx
  push Not at hx
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M hx
  have := h n
  rw [norm_pow] at this
  linarith

theorem character_pow_of_mul {K : Subgroup AbsGaloisRat} {χ : AbsGaloisRat → (Ql p)ˣ} (hom : ∀ a ∈ K, ∀ b ∈ K, χ (a * b) = χ a * χ b)
    {g : AbsGaloisRat} (hg : g ∈ K) (n : ℕ) : χ (g ^ n) = χ g ^ n := by
  have one : χ 1 = 1 := by
    have := hom 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at this
    exact (mul_eq_left.1 this.symm)
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ, hom _ (pow_mem hg n) _ hg, ih, pow_succ]

theorem character_inv_of_mul {K : Subgroup AbsGaloisRat} {χ : AbsGaloisRat → (Ql p)ˣ} (hom : ∀ a ∈ K, ∀ b ∈ K, χ (a * b) = χ a * χ b)
    {g : AbsGaloisRat} (hg : g ∈ K) : χ g⁻¹ = (χ g)⁻¹ := by
  have e := hom g hg g⁻¹ (inv_mem hg)
  rw [mul_inv_cancel, show χ 1 = 1 by simpa using character_pow_of_mul hom (one_mem K) 0] at e
  exact eq_inv_of_mul_eq_one_right e.symm

theorem character_norm_eq_one {F : Fld} {K : Subgroup AbsGaloisRat} {χ : AbsGaloisRat → (Ql p)ˣ} (hom : ∀ a ∈ K, ∀ b ∈ K, χ (a * b) = χ a * χ b)
    (le : Gal F ≤ K) (sq : ∀ g ∈ K, g * g ∈ Gal F) (hc : ContinuousOn (fun g => (χ g : Ql p)) (Gal F)) :
    ∀ g ∈ K, ‖(χ g : Ql p)‖ = 1 := by
  have cp : IsCompact (Gal F : Set AbsGaloisRat) := isCompact_iff_compactSpace.2 (CharactersWithLocalConditions.compGal F)
  obtain ⟨M, hM⟩ := cp.exists_bound_of_continuousOn hc
  have le1 : ∀ g ∈ K, ‖(χ g : Ql p)‖ ≤ 1 := fun g hg => by
    have h2 : ‖((χ g : Ql p) ^ 2)‖ ≤ 1 := norm_le_one_of_pow (M := M) fun n => by
      have := hM _ (pow_mem (sq g hg) n)
      have e : ((χ g : Ql p) ^ 2) ^ n = (χ ((g * g) ^ n) : Ql p) := by
        rw [character_pow_of_mul hom (K.mul_mem hg hg) n, hom g hg g hg]; simp [pow_two]
      rw [e]; exact this
    rw [norm_pow] at h2
    nlinarith [norm_nonneg (χ g : Ql p)]
  intro g hg
  refine le_antisymm (le1 g hg) ?_
  have := le1 _ (inv_mem hg)
  rw [character_inv_of_mul hom hg, Units.val_inv_eq_inv_val, norm_inv] at this
  have pos : 0 < ‖(χ g : Ql p)‖ := norm_pos_iff.2 (χ g).ne_zero
  by_contra h
  push Not at h
  have := one_lt_inv_iff₀.2 ⟨pos, h⟩
  linarith

noncomputable def chO (K : Subgroup AbsGaloisRat) (χ : AbsGaloisRat → (Ql p)ˣ) (n1 : ∀ g ∈ K, ‖(χ g : Ql p)‖ = 1) (g : AbsGaloisRat) : (AutomorphyLiftingStatement.Ol p)ˣ := by
  classical
  exact if h : g ∈ K then
    ⟨⟨χ g, mem_Ol'.2 (n1 g h).le⟩, ⟨(χ g)⁻¹, mem_Ol'.2 (by rw [norm_inv, n1 g h, inv_one])⟩,
      Subtype.ext (by simp), Subtype.ext (by simp)⟩
  else 1

theorem fieldValuedCharacter_chO_apply {K : Subgroup AbsGaloisRat} {χ : AbsGaloisRat → (Ql p)ˣ} (n1 : ∀ g ∈ K, ‖(χ g : Ql p)‖ = 1) {g : AbsGaloisRat} (hg : g ∈ K) :
    fieldValuedCharacter (chO K χ n1) g = χ g := by
  ext
  simp [fieldValuedCharacter, chO, hg, WeilDeligneTheory.A.coe_integralUnit_inclusion]

end RegularReciprocity.CyclotomicCharIntegral


open scoped Pointwise
open DworkFamily.St

namespace RegularReciprocity.CyclotomicCharIntegral
open St PadicHodgeComparison

def RepsEx : Prop := ∀ (F : Fld), FiniteDimensional ℚ F → ∀ (A : Set (Ideal Zb)) (B : Finset ℕ),
  (∀ P ∈ A, P.IsMaximal ∧ ¬ Off B P) → ∃ T : Finset (Ideal Zb), ((∀ P ∈ T, P.IsMaximal) ∧
    ∀ P ∈ T, ∀ P' ∈ T, AutomorphyLiftingStatement.Same F P P' → P = P') ∧ (∀ P ∈ T, P ∈ A) ∧
      ∀ P ∈ A, ∃ u ∈ T, ∃ g ∈ Gal F, P = g • u

theorem character_continuousOn_of_two_cosets {p : ℕ} [Fact p.Prime] {F : Fld} {K : Subgroup AbsGaloisRat} {χ : AbsGaloisRat → (Ql p)ˣ} (c : AbsGaloisRat)
    (hom : ∀ a ∈ K, ∀ b ∈ K, χ (a * b) = χ a * χ b) (o : IsOpen (Gal F : Set AbsGaloisRat)) (le : Gal F ≤ K) (cK : c ∈ K)
    (two : ∀ g ∈ K, g ∈ Gal F ∨ c * g ∈ Gal F) (hc : ContinuousOn (fun g => (χ g : Ql p)) (Gal F)) :
    ContinuousOn (fun g => (χ g : Ql p)) K := by
  refine continuousOn_of_locally_continuousOn fun x hx => ?_
  by_cases h : x ∈ Gal F
  · exact ⟨Gal F, o, h, hc.mono Set.inter_subset_right⟩
  · refine ⟨(c * ·) ⁻¹' (Gal F : Set AbsGaloisRat), o.preimage (continuous_const_mul c), (two x hx).resolve_left h, ?_⟩
    have c1 : ContinuousOn (fun g => ((χ c : Ql p))⁻¹ * (χ (c * g) : Ql p)) (K ∩ (c * ·) ⁻¹' (Gal F : Set AbsGaloisRat)) :=
      continuousOn_const.mul (hc.comp (continuous_const_mul c).continuousOn fun g hg => hg.2)
    refine c1.congr fun g hg => ?_
    simp only
    rw [hom c cK g hg.1, Units.val_mul, ← mul_assoc, inv_mul_cancel₀ (χ c).ne_zero, one_mul]

theorem rel_two' {Fp F : Fld} (fd : IsFiniteOverRat F) (le : Fp ≤ F) {c : AbsGaloisRat} (cP : c ∈ Gal Fp) (cF : c ∉ Gal F)
    (mv : ∀ g, g ∈ Gal F ↔ c⁻¹ * g * c ∈ Gal F) (two : ∀ g ∈ Gal Fp, g ∈ Gal F ∨ c * g ∈ Gal F) :
    Fp.relfinrank F = 2 := by
  have := fd
  rw [(CharactersWithLocalConditions.relfinrank_eq le).1, Subgroup.relIndex, Subgroup.index_eq_two_iff']
  refine ⟨⟨c, cP⟩, fun b => ?_⟩
  simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul]
  rcases two b b.2 with h | h
  · refine .inr ⟨h, fun h' => cF ?_⟩
    have := mul_mem h' (inv_mem h)
    simp only [mul_inv_cancel_right] at this
    exact this
  · refine .inl ⟨h, fun h' => cF ?_⟩
    have := mul_mem h (inv_mem h')
    simp only [mul_inv_cancel_right] at this
    exact this

end RegularReciprocity.CyclotomicCharIntegral
end
section

open scoped Pointwise
open DworkFamily.St

namespace RegularReciprocity.CyclotomicCharIntegral
open St PadicHodgeComparison

theorem thP_of (h25 : WeilDeligneTheory.CMCharacterExistence) (hcf : WeilDeligneTheory.T.ChrFin 1) (hch : DeRhamCharacterPotCrystalline) (C : ∀ (p : ℕ) [Fact p.Prime], Ctx p)
    (hre : RepsEx) (B : Basic) : ThetaP := by
  intro p _ F E μ χ hF hE le hom hcc geo
  obtain ⟨nf, cmF⟩ := hF
  have fd : IsFiniteOverRat F := inferInstance
  obtain ⟨c, hc⟩ := B.cm.1
  have cc : c * c = 1 := (B.cm.2.1 c hc).1
  have cinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right cc
  have BF := B.cm.2.2.2.2 F fd
  have cF : ∀ c', IsComplexConjugationElement c' → c' ∉ Gal F := (BF.2.2.1.1 ⟨nf, cmF⟩).2
  obtain ⟨⟨Fp, nrFp, leFp, gFp⟩, cmv⟩ := BF.2.2.2 (BF.2.2.1.1 ⟨nf, cmF⟩).1
  have fdE : IsFiniteOverRat E := by obtain ⟨_, _⟩ := hE.1; infer_instance
  have cE : c ∉ Gal E := ((B.cm.2.2.2.2 E fdE).2.2.1.1 hE.1).2 c hc
  have galEF : Gal F ≤ Gal E := gal_anti le
  have mvc := (cmv c hc).1
  have two := (cmv c hc).2
  have ccP : ∀ c', IsComplexConjugationElement c' → c' ∈ GalP F := fun c' h => Subgroup.mem_sup_right (Subgroup.subset_closure h)
  have FP : Gal F ≤ GalP F := le_sup_left
  have gc : ∀ g ∈ GalP F, g ∉ Gal F → g * c ∈ Gal F := fun g hg h => by
    have := (mvc (c * g)).1 ((two g hg).resolve_left h)
    rwa [cinv, ← mul_assoc, cc, one_mul] at this
  have sq : ∀ g ∈ GalP F, g * g ∈ Gal F := fun g hg => by
    by_cases h : g ∈ Gal F
    · exact mul_mem h h
    · have := mul_mem (gc g hg h) ((two g hg).resolve_left h)
      rwa [mul_assoc, ← mul_assoc c c, cc, one_mul] at this
  have n1 := character_norm_eq_one hom FP sq (isRep_chRep_iff.1 geo.rep).2
  set χO := chO (GalP F) χ n1 with hχO
  have χOv : ∀ g ∈ GalP F, fieldValuedCharacter χO g = χ g := fun g hg => fieldValuedCharacter_chO_apply n1 hg
  have repP : TensorProductLifting.IsCh (GalP F) χO := by
    refine ⟨fun a ha b hb => WeilDeligneTheory.A.uq_injective ?_, ?_⟩
    · change fieldValuedCharacter χO (a * b) = fieldValuedCharacter χO a * fieldValuedCharacter χO b
      rw [χOv _ ha, χOv _ hb, χOv _ (mul_mem ha hb), hom a ha b hb]
    · have := character_continuousOn_of_two_cosets c hom ((B.gal.2.1 F fd).1) FP (ccP c hc) two (isRep_chRep_iff.1 geo.rep).2
      refine this.congr fun g hg => ?_
      have := congrArg Units.val (χOv g hg)
      simpa [fieldValuedCharacter, WeilDeligneTheory.A.coe_integralUnit_inclusion] using this
  have split : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → ∀ g, g • Q = Q → g ∈ GalP F → g ∈ Gal F :=
    fun Q hQ hp g hg hP => by
      by_contra h
      have e1 : g ∈ Gal E := hE.2.2 Q hQ hp hg
      have e2 : c * g * g⁻¹ ∈ Gal E := mul_mem (galEF ((two g hP).resolve_left h)) (inv_mem e1)
      rw [mul_inv_cancel_right] at e2
      exact cE e2
  obtain ⟨T, ⟨tm, td⟩, tA, tcov⟩ := hre F fd {Q | Q.IsMaximal ∧ (p : Zb) ∈ Q} {p}
    fun Q hQ => ⟨hQ.1, fun o => o p (Finset.mem_singleton_self _) Fact.out hQ.2⟩
  let P : T → Ideal Zb := fun i => i.1
  have pP : ∀ i : T, (P i).IsMaximal ∧ (p : Zb) ∈ P i := fun i => tA i.1 i.2
  have uniq : ∀ (i i' : T) (g : AbsGaloisRat), g ∈ Gal F → P i' = g • P i → i = i' := fun i i' g hg e =>
    Subtype.ext (td i.1 i.2 i'.1 i'.2 ⟨g, hg, e⟩)
  have cov : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → ∃ (i : T) (g : AbsGaloisRat), g ∈ Gal F ∧ Q = g • P i :=
    fun Q hQ hp => by
      obtain ⟨u, hu, g, hg, e⟩ := tcov Q ⟨hQ, hp⟩
      exact ⟨⟨u, hu⟩, g, hg, e⟩
  have cmem : ∀ i : T, (c • P i).IsMaximal ∧ (p : Zb) ∈ c • P i := fun i =>
    ⟨WeilDeligneTheory.A.max_smul (pP i).1 c, mem_smul_nat c (pP i).2⟩
  choose cI cg hcg ecg using fun i : T => cov _ (cmem i).1 (cmem i).2
  have moveI : ∀ (i i' : T) (s : AbsGaloisRat), s ∈ GalP F → s ∉ Gal F → P i' = s • P i → i' = cI i := by
    intro i i' s hs sn e
    refine (uniq (cI i) i' (s * c * cg i) (mul_mem (gc s hs sn) (hcg i)) ?_).symm
    rw [e, mul_smul, mul_smul, ← ecg i, ← mul_smul c c, cc, one_smul]
  have cIne : ∀ i, cI i ≠ i := fun i h => by
    have e := ecg i
    rw [h] at e
    have : (cg i)⁻¹ * c ∈ Gal F := split _ (pP i).1 (pP i).2 _
      (by rw [mul_smul, e, inv_smul_smul]) (mul_mem (inv_mem (FP (hcg i))) (ccP c hc))
    exact cF c hc (by simpa using mul_mem (hcg i) this)
  have cII : ∀ i, cI (cI i) = i := fun i => by
    have hm : c * (cg i)⁻¹ * c ∈ Gal F := by
      have := (mvc (cg i)⁻¹).1 (inv_mem (hcg i)); rwa [cinv] at this
    refine (uniq i (cI (cI i)) ((cg (cI i))⁻¹ * (c * (cg i)⁻¹ * c)) (mul_mem (inv_mem (hcg _)) hm) ?_).symm
    rw [mul_smul, mul_smul, mul_smul, ecg i, inv_smul_smul, ecg (cI i), inv_smul_smul]
  obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin T
  let half : T → Prop := fun i => (eqv i : ℕ) < eqv (cI i)
  have halfc : ∀ i, half (cI i) ↔ ¬ half i := fun i => by
    have ne : (eqv i : ℕ) ≠ eqv (cI i) := fun h => cIne i (eqv.injective (Fin.ext h)).symm
    simp only [half, cII]
    omega
  classical
  let ψ : T → AbsGaloisRat → (AutomorphyLiftingStatement.Ol p)ˣ := fun i => if half i then χO else fun _ => 1
  have chψ : ∀ i, TensorProductLifting.IsCh (Gal F) (ψ i) := fun i => by
    by_cases h : half i
    · simp only [ψ, if_pos h]
      exact ⟨fun a ha b hb => repP.1 a (FP ha) b (FP hb), repP.2.mono FP⟩
    · simp only [ψ, if_neg h]
      exact ⟨fun _ _ _ _ => by simp, continuousOn_const⟩
  have chF : TensorProductLifting.IsCh (Gal F) χO := ⟨fun a ha b hb => repP.1 a (FP ha) b (FP hb), repP.2.mono FP⟩
  have nrF := nrFp
  obtain ⟨_, trF⟩ := nrF
  have fdp : IsFiniteOverRat Fp := inferInstance
  have gFp' : ∀ g, g ∈ Gal Fp ↔ g ∈ GalP F := fun g => by rw [gFp]
  obtain ⟨θ, a1, a2, a3⟩ := h25 p Fp F T P χO ψ ⟨fdp, trF⟩ leFp
    (rel_two' fd leFp ((gFp' c).2 (ccP c hc)) (cF c hc) mvc fun g hg => two g ((gFp' g).1 hg))
    inferInstance (fun i => (pP i).1) (fun i i' ⟨g, hg, e⟩ => uniq i i' g hg e)
    (fun Q hQ hp => (cov Q hQ hp).elim fun i ⟨g, hg, e⟩ => ⟨i, g, hg, e⟩)
    (fun i s _ => (cov _ (WeilDeligneTheory.A.max_smul (pP i).1 s) (mem_smul_nat s (pP i).2)).elim
      fun i' ⟨g, hg, e⟩ => ⟨i', g, hg, e⟩)
    (WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 ⟨fun a ha b hb => repP.1 a ((gFp' a).1 ha) b ((gFp' b).1 hb),
      repP.2.mono fun g hg => (gFp' g).1 hg⟩)
    (fun i => WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 ⟨fun a ha b hb => (chψ i).1 a ha.2 b hb.2, (chψ i).2.mono fun g hg => hg.2⟩)
    (fun i i' s hs sn e g hg => by
      have hsP : s ∈ GalP F := (gFp' s).1 hs
      obtain rfl := moveI i i' s hsP sn e
      by_cases h : half i
      · have h' : ¬ half (cI i) := fun x => (halfc i).1 x h
        simp [ψ, h, h']
      · have h' : half (cI i) := (halfc i).2 h
        have := WeilDeligneTheory.A.hom_conj repP.1 (inv_mem hsP) (FP hg.2)
        simp only [inv_inv] at this
        simp [ψ, h, h', this])
    (fun i _ j hj => by
      rw [pullL_eq_pullR_chRep]
      by_cases h : half i
      · simp only [ψ, if_pos h]
        exact (deRham_and_hasHT_character_transfer (C p) fd hj (isRep_chRep_fieldValuedCharacter chF) geo.rep (fun g hg => χOv g (FP hg.2))
          ((geo.loc (P i) (pP i).1 (pP i).2).2 j hj)).1
      · simp only [ψ, if_neg h]
        exact (loc_eps (C p) fd hj 0 (fun g => by simp [fieldValuedCharacter])).1)
    (fun i g hg => split _ (pP i).1 (pP i).2 g (CharactersWithLocalConditions.Ine_le_Dec _ hg.1) ((gFp' g).1 hg.2))
    (fun v v' c1 c2 h1 h2 => by
      obtain ⟨φ1, -, e1⟩ := h1
      obtain ⟨φ2, -, e2⟩ := h2
      have i1 : IsComplexConjugationElement c1 := ⟨φ1, e1⟩
      have i2 : IsComplexConjugationElement c2 := ⟨φ2, e2⟩
      apply WeilDeligneTheory.A.uq_injective
      change fieldValuedCharacter χO c1 = fieldValuedCharacter χO c2
      rw [χOv _ (ccP _ i1), χOv _ (ccP _ i2)]
      exact hcc c1 c2 i1 i2)
  have a1' := WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.1 a1
  have rθ : IsRep F (chRep (fieldValuedCharacter θ)) := isRep_chRep_fieldValuedCharacter a1'
  choose m hm using fun j => Multiset.card_eq_one.1 (geo.card j)
  let a : (Qb →+* Ql p) → ℤ := fun j =>
    if ∃ (i : T) (g : AbsGaloisRat), g ∈ Gal F ∧ Ind j (g • P i) ∧ half i then m j else 0
  have aj : ∀ j (i : T) (g : AbsGaloisRat), g ∈ Gal F → Ind j (g • P i) → a j = if half i then m j else 0 := by
    intro j i g hg h
    by_cases hh : half i
    · rw [if_pos hh]; exact if_pos ⟨i, g, hg, h, hh⟩
    · rw [if_neg hh]
      refine if_neg ?_
      rintro ⟨i', g', hg', h', hh'⟩
      have := uniq i i' (g'⁻¹ * g) (mul_mem (inv_mem hg') hg)
        (by rw [mul_smul, ind_uniq h h', inv_smul_smul])
      exact hh (by rw [this]; exact hh')
  have unr : IsUnramifiedAlmostEverywhere F (chRep (fieldValuedCharacter θ)) := by
    obtain ⟨N, fN, hN⟩ := hcf p F θ fd a1
    obtain ⟨B0, hB⟩ := (C p).ram N fN
    refine ⟨insert p B0, fun Q hQ off g hg => chRep_eq_one ?_⟩
    have t := hN Q hQ (off p (Finset.mem_insert_self _ _) Fact.out) g
      ⟨hg.1, hB Q hQ (fun q hq => off q (Finset.mem_insert_of_mem hq)) hg.1⟩
    simp [fieldValuedCharacter, t]
  have geoDR : Geo .dR F (fun j => {a j}) (chRep (fieldValuedCharacter θ)) := geo_of_loc (C p) fd rθ unr fun Q hQ hp => by
    obtain ⟨i, g, hg, rfl⟩ := cov Q hQ hp
    refine ⟨fieldValuedCharacter (ψ i), isRep_chRep_fieldValuedCharacter (chψ i), fun x hx => ?_, fun j hj => ?_⟩
    · have mm : g⁻¹ * x * g ∈ WeilDeligneTheory.LocalInertiaGroup F (P i) :=
        ⟨by have := PadicHodgeComparison.conj_mem_inertia_smul₇ g hx.1; simp only [inv_smul_smul] at this; exact this,
          (mul_mem (mul_mem (inv_mem hg) hx.2) hg : g⁻¹ * x * g ∈ Gal F)⟩
      have e1 := a3 i _ mm
      rw [WeilDeligneTheory.A.hom_conj a1'.1 hg hx.2, WeilDeligneTheory.A.hom_conj (chψ i).1 hg hx.2] at e1
      simp only [fieldValuedCharacter, e1]
    · rw [aj j i g hg hj]
      by_cases h : half i
      · rw [if_pos h]
        simp only [ψ, if_pos h]
        have := (geo.loc (g • P i) hQ hp).2 j hj
        rw [hm j] at this
        exact deRham_and_hasHT_character_transfer (C p) fd hj (isRep_chRep_fieldValuedCharacter chF) geo.rep (fun y hy => χOv y (FP hy.2)) this
      · rw [if_neg h]
        simp only [ψ, if_neg h]
        simpa using loc_eps (C p) fd hj 0 (fun g => by simp [fieldValuedCharacter])
  refine ⟨fieldValuedCharacter θ, a, hch p F _ (chRep (fieldValuedCharacter θ)) fd geoDR, fun c' hc' g hg => ?_⟩
  have cc' : c' * c' = 1 := (B.cm.2.1 c' hc').1
  have hinv : c'⁻¹ = c' := inv_eq_of_mul_eq_one_right cc'
  have e := a2 c' ((gFp' c').2 (ccP c' hc')) (cF c' hc') g hg
  rw [hinv] at e
  rw [← χOv g (FP hg)]
  simp only [fieldValuedCharacter, ← map_mul, e]

end RegularReciprocity.CyclotomicCharIntegral
end
section

namespace RegularReciprocity

theorem thetaW (B : Basic) : ThetaW :=
  CyclotomicCharIntegral.thetaW_of_cmCharacterExistence (WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity) (WeilDeligneTheory.chrFin one_pos) hChar PadicHodgeComparison.ctx B

theorem thetaP (B : Basic) : ThetaP :=
  CyclotomicCharIntegral.thP_of (WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity) (WeilDeligneTheory.chrFin one_pos) hChar PadicHodgeComparison.ctx
    (fun F fF A B' hA => PolarisedDeformation.hf.reps_ex F fF A B' hA) B

end RegularReciprocity
end
section
namespace RegularReciprocity
theorem baseChange_law (B : Basic) : W0.BaseChangeExists₂ := InducedSatakePowerSums.base_change_law_of_weak_base_change B CyclicBaseChange.T.op.bcW
theorem automorphicInductionExists₂ (B : Basic) : W0.AutomorphicInductionExists := InducedSatakePowerSums.automorphic_induction_exists_of_weak_induction B CyclicBaseChange.T.op.core.gl (InducedSatakePowerSums.coset_decomposition_by_places B) CyclicBaseChange.T.op.aiW
theorem poleCountFrobeniusReciprocity₂ (B : Basic) : W0.PoleCountFrobeniusReciprocity :=
  InducedSatakePowerSums.poleCountFrobeniusReciprocity_of B CyclicBaseChange.T.op.core.gl (InducedSatakePowerSums.coset_decomposition_by_places B) (CyclicBaseChange.adj CyclicBaseChange.T.op.core.gl BaseChangeAndInduction.Main.poleX)
end RegularReciprocity
end
section
open scoped NumberField Classical
noncomputable section
namespace RegularReciprocity
namespace ExactBaseChange
theorem weak_base_change_exact_at_spherical : WeakBaseChangeExactAtSpherical := by
  intro k K _ _ h A A' P hP ck cK uA uA' W s
  have r := (CyclicBaseChange.T.op.op4.op3.X2' k K h ck cK A A' uA uA').1 W
  obtain ⟨Y, a, b⟩ := ModularityOverCMFields.SphericalOfUnramifiedCharacter₂.exists_wI_eq_sum_chQ_of_spherical CyclicBaseChange.T.op.core.gl LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal (PolarisedDeformation.pt k P hP) A uA s
  have e' : LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt K P hP) A' = _ :=
    (r P hP).trans ((congrArg _ b).trans (ModularityOverCMFields.SphericalOfUnramifiedCharacter₂.res_nu (x := PolarisedDeformation.pt k P hP) (y := PolarisedDeformation.pt K P hP) ⟨h, rfl⟩ Y))
  obtain ⟨s', e2⟩ := ModularityOverCMFields.SphericalOfUnramifiedCharacter₂.spherical_of_unramified_weilCharacter LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal (PolarisedDeformation.pt K P hP) A' Y a e'
  obtain ⟨-, e1⟩ := ModularityOverCMFields.SphericalOfUnramifiedCharacter₂.spherical_of_unramified_weilCharacter LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal (PolarisedDeformation.pt k P hP) A Y a b
  exact ⟨Y, s', e1, e2⟩
theorem uo : UnramifiedOfInertiaLe := fun k k' _ _ h v H => TotallyRealFunctoriality.V4.unrIn_of h v H
theorem tp : PrimesOverConjugate := fun k P Q hP hQ e => CharactersWithLocalConditions.trans_primes k P Q e
theorem admN : TotallyRealOrCMAdmissible := fun k _ c => (SolubleTowers.twF.2.2.2.2.2.1 k).1 c
end ExactBaseChange
theorem baseChangeExactSpherical₂ (B : Basic) : W0.BaseChangeExactSpherical :=
  ExactBaseChange.bcx B ExactBaseChange.weak_base_change_exact_at_spherical fun k K _ _ h A A' hb => (TensorDualLaws.isBaseChange_iff_weakBaseChange B h A A').1 hb
theorem inductionExactSpherical₂ (B : Basic) : W0.InductionExactSpherical :=
  ExactBaseChange.aix (fun k K _ _ h Bw A hai =>
    (InducedSatakePowerSums.predicate_iff_characterization CyclicBaseChange.T.op.core.gl (InducedSatakePowerSums.coset_decomposition_by_places B) B.ms.1 (InducedSatakePowerSums.dpos B) h (InducedSatakePowerSums.reps B h) Bw A).1 hai)
    (SolubleTowers.wXa CyclicBaseChange.T.op.core.gl) ExactBaseChange.uo ExactBaseChange.tp
theorem tensorExactSpherical_of_basic (B : Basic) : W0.TensorExactSpherical :=
  ExactBaseChange.tensorExactSpherical_of_dictionaries (fun k _ A A' T h => (TensorDualLaws.isTen_iff A A' T).1 h) (fun k _ A t => (TensorDualLaws.tempered_iff_temperedAE_toI CyclicBaseChange.T.op.core.gl A).1 t)
    ExactBaseChange.admN SolubleTowers.M.tpall (SolubleTowers.wXt CyclicBaseChange.T.op.core.gl)
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField Filter
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity
namespace PrimeDegreeCyclicDescent
open DworkFamily.St (Fld Zb Qb AbsGaloisRat Gal IsFrob)
open World TensorDualLaws
variable {k K : Fld} [NumberField k] [NumberField K]
theorem tw_rel (I : AutomorphicTensorProduct.In) (hArt : SolubleTowers.ArtinReciprocityForCharacters) (hG : BaseChangeAndInduction.Glob) {d : ℕ} {s : AbsGaloisRat} {σ : K ≃+* K} {η : AutomorphicRepresentationsGL.Hecke k}
    (C : AutomorphicRepresentationsGL.CycExt k K d s σ η) (a a₂ : W0.C k) (j : ℕ) (e : ({toF a₂} : AutomorphicTensorProduct.Isob k) = AutomorphicTensorProduct.twI (η.pow j) {toF a}) :
    ∃ η' : AbsGaloisRat → ℂˣ, (∀ x ∈ Gal k, ∀ y ∈ Gal k, η' (x * y) = η' x * η' y) ∧ (∀ g ∈ Gal K, η' g = 1) ∧
      AEv fun P => ∀ f, IsFrob k P f → W0.sat a₂ P = (W0.sat a P).map ((η' f⁻¹ : ℂ) * ·) := by
  obtain ⟨χ, hχ1, art⟩ := C.eta
  have gle : CharactersWithLocalConditions.Gal K ≤ CharactersWithLocalConditions.Gal k := fun g hg => by
    have hg' : g ∈ K.fixingSubgroup := hg
    show g ∈ k.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff] at hg' ⊢
    exact fun x hx => hg' x (C.le hx)
  have fl : SolubleTowers.HasFiniteLevel₅ χ := ⟨K, inferInstance, fun g hg => (hχ1 g).2 hg⟩
  refine ⟨fun g => if h : g ∈ CharactersWithLocalConditions.Gal k then (χ ⟨g, h⟩) ^ j else 1, fun x hx y hy => ?_, fun g hg => ?_, ?_⟩
  · have hx' : x ∈ CharactersWithLocalConditions.Gal k := hx
    have hy' : y ∈ CharactersWithLocalConditions.Gal k := hy
    beta_reduce
    rw [dif_pos hx', dif_pos hy', dif_pos (mul_mem hx' hy'), ← mul_pow, ← map_mul]; rfl
  · have hg' : g ∈ CharactersWithLocalConditions.Gal K := hg
    beta_reduce
    rw [dif_pos (gle hg'), (hχ1 _).2 hg', one_pow]
  · obtain ⟨B1, hB1⟩ := SolubleTowers.FrobeniusMatching.unram K inferInstance
    obtain ⟨B0, hB0⟩ := almostEvery_of_eventually_cofinite (q := fun P => ∀ hP : P.IsMaximal, AutomorphicTensorProduct.SphI {toF a} (pl k P hP) ∧ AutomorphicTensorProduct.SphI {toF a₂} (pl k P hP))
      ((AutomorphicTensorProduct.sph_ev I {toF a}).and (AutomorphicTensorProduct.sph_ev I {toF a₂})) fun P hP h hP' => h
    refine ⟨B0 ∪ B1, fun P hP o f hf => ?_⟩
    have o0 : DworkFamily.St.Off B0 P := fun p hp => o p (Finset.mem_union_left _ hp)
    have o1 : DworkFamily.St.Off B1 P := fun p hp => o p (Finset.mem_union_right _ hp)
    obtain ⟨s1, s2⟩ := hB0 P hP o0 hP
    have hI : ∀ g : CharactersWithLocalConditions.Gal k, (g : CharactersWithLocalConditions.G) ∈ CharactersWithLocalConditions.Ine P → χ g = 1 := fun g hg => (hχ1 g).2 (hB1 P hP o1 hg)
    let w : SolubleTowers.PrimeWithFrobenius k := ⟨P, hP, ⟨f⁻¹, inv_mem hf.1⟩, inv_mem (WeilDeligneTheory.mem_weilGroup_of_isFrob hf), by
      haveI := hP; rw [WeilDeligneTheory.deg_inv (WeilDeligneTheory.mem_weilGroup_of_isFrob hf), WeilDeligneTheory.deg_frob hf]⟩
    have vu := SolubleTowers.DescentFrobeniusTraces.val_unif hArt fl art w hI
    have tw := BaseChangeAndInduction.UnitarityOfLifts.isobaricSatake_twist_pow hG {toF a} j (pl k P hP) s1 (by rw [← e]; exact s2)
    rw [← e] at tw
    have e2 : W0.sat a₂ P = AutomorphicTensorProduct.satI {toF a₂} (pl k P hP) := by
      rw [sat_eq _ P hP]; simp [AutomorphicTensorProduct.satI]
    have e1 : W0.sat a P = AutomorphicTensorProduct.satI {toF a} (pl k P hP) := by
      rw [sat_eq _ P hP]; simp [AutomorphicTensorProduct.satI]
    have vu' : ((η.loc (pl k P hP)) (SymplecticTransfer.unif (pl k P hP)) : ℂ) = (χ ⟨f⁻¹, inv_mem hf.1⟩ : ℂ) :=
      congrArg Units.val vu.symm
    rw [e2, e1, tw]
    beta_reduce
    rw [dif_pos (inv_mem hf.1 : f⁻¹ ∈ CharactersWithLocalConditions.Gal k)]
    refine Multiset.map_congr rfl fun z _ => ?_
    rw [vu', Units.val_pow_eq_pow_val, mul_comm]
end PrimeDegreeCyclicDescent
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity
namespace PrimeDegreeCyclicDescent
open DworkFamily.St (Fld Zb Qb AbsGaloisRat Gal IsFrob)
open World TensorDualLaws
section cyc
variable {k K : Fld} [NumberField k] [NumberField K]
theorem cyc_data (T : SolubleTowers.TwF) (B : Basic) (h : IsPrimeGaloisStep k K) :
    ∃ (d : ℕ) (s : AbsGaloisRat) (σ : K ≃+* K) (η : AutomorphicRepresentationsGL.Hecke k), d.Prime ∧ AutomorphicRepresentationsGL.CycExt k K d s σ η := by
  obtain ⟨hle, hst, hpr⟩ := h
  have gle : Gal K ≤ Gal k := (B.gal.1 k K).1.2 hle
  have hn : ((CharactersWithLocalConditions.Gal K).subgroupOf (CharactersWithLocalConditions.Gal k)).Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    have hn' : (n : AbsGaloisRat) ∈ K.fixingSubgroup := hn
    show _ ∈ K.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff] at hn' ⊢
    intro x hx
    have h1 : ((g : AbsGaloisRat)⁻¹ x) ∈ K := hst _ (inv_mem g.2) x hx
    have h2 := hn' _ h1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, AlgEquiv.mul_apply]
    rw [h2]; simp⟩
  have e : k.relfinrank K = (Gal K).relIndex (Gal k) := by
    have h1 := IntermediateField.relfinrank_mul_relfinrank (bot_le : (⊥ : Fld) ≤ k) hle
    rw [IntermediateField.relfinrank_bot_left, IntermediateField.relfinrank_bot_left,
      IntermediateField.finrank_eq_fixingSubgroup_index, IntermediateField.finrank_eq_fixingSubgroup_index] at h1
    have h2 := Subgroup.relIndex_mul_index gle
    have i0 : (Gal k).index ≠ 0 := by
      show k.fixingSubgroup.index ≠ 0
      rw [← IntermediateField.finrank_eq_fixingSubgroup_index]; exact Module.finrank_pos.ne'
    have h3 : (Gal k).index * k.relfinrank K = (Gal k).index * (Gal K).relIndex (Gal k) := by
      rw [mul_comm _ ((Gal K).relIndex _), h2]; exact h1
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero i0) h3
  have sol : Group.IsSolvable (CharactersWithLocalConditions.Gal k ⧸ (CharactersWithLocalConditions.Gal K).subgroupOf (CharactersWithLocalConditions.Gal k)) := by
    have : Fact ((Gal K).relIndex (Gal k)).Prime := ⟨hpr⟩
    have : IsCyclic (CharactersWithLocalConditions.Gal k ⧸ (CharactersWithLocalConditions.Gal K).subgroupOf (CharactersWithLocalConditions.Gal k)) := isCyclic_of_prime_card (p := (Gal K).relIndex (Gal k)) rfl
    exact Group.isSolvable_of_comm fun a b => IsCyclic.commGroup.mul_comm a b
  obtain ⟨t, τ, η, C⟩ := SolubleTowers.InductionAlongTowers.cyc_of T ⟨hle, inferInstance, hn, sol⟩ (e ▸ hpr)
  exact ⟨_, t, τ, η, e ▸ hpr, C⟩
end cyc
theorem cyclic_law_of_strong_multiplicity_one (I : AutomorphicTensorProduct.In) (B : Basic) (hAC : SolubleTowers.CyclicInductionAndBaseChange) (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (T : SolubleTowers.TwF) (hG : BaseChangeAndInduction.Glob) (hE : BaseChangeAndInduction.LocalExponentBounds) (hArt : SolubleTowers.ArtinReciprocityForCharacters)
    (ad : ∀ (k : Fld) [NumberField k], TotallyRealFunctoriality.IsTotallyRealOrCM₂ k → SolubleTowers.Adm k) : W0.CyclicDescentLaw := by
  intro k K hk hK hkK hP π' hinv
  obtain ⟨ik, tk⟩ := hk
  obtain ⟨iK, tK⟩ := hK
  obtain ⟨d, s, σ, η, hd, C⟩ := cyc_data T B hP
  have ak : SolubleTowers.Adm k := ad k (nice_iff.1 ⟨ik, tk⟩)
  have fm := (hAC k K d s σ η C hd ak).2.2
  obtain ⟨a, u, wb⟩ := exists_cuspidal_descent_prime_degree hAC smo ak C hd (toF π') (toF_unitary π') (conj_fixed_of_galois_invariant I smo hG hE C π' hinv)
  refine ⟨ofF a u, (isBaseChange_iff_weakBaseChange B hkK _ _).2 (by rw [toI_singleton, toI_singleton, toF_ofF]; exact wb), fun π₂ h2 => ?_⟩
  have w2 := (isBaseChange_iff_weakBaseChange B hkK _ _).1 h2
  rw [toI_singleton, toI_singleton] at w2
  have un : ∀ {F : Fld} [NumberField F] (x : W0.C F), AutomorphicTensorProduct.Unit ({toF x} : AutomorphicTensorProduct.Isob F) := fun x y m => by
    rw [Multiset.mem_singleton] at m; subst m; exact toF_unitary x
  obtain ⟨j, e⟩ := fm.2.2.2.2 a (toF π₂) (toF π') (by rw [← toF_ofF a u]; exact un _) (un π₂) (un π') wb w2
  exact tw_rel I hArt hG C (ofF a u) π₂ j (by rw [toF_ofF]; exact e)
end PrimeDegreeCyclicDescent
end RegularReciprocity
end
end
section
namespace RegularReciprocity
theorem w0_fin : W0.ClassFieldCharactersLaw :=
  PrimeDegreeCyclicDescent.locallyFinite₂ SolubleTowers.art SolubleTowers.M.mA SolubleTowers.M.xU SolubleTowers.M.inf00 fun k _ c => (SolubleTowers.twF.2.2.2.2.2.1 k).1 c
theorem w0_cyc (B : Basic) : W0.CyclicDescentLaw :=
  PrimeDegreeCyclicDescent.cyclic_law_of_strong_multiplicity_one SolubleTowers.M.I B SolubleTowers.M.ac BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ SolubleTowers.twF BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds SolubleTowers.art
    fun k _ c => (SolubleTowers.twF.2.2.2.2.2.1 k).1 c
end RegularReciprocity
end
section
open scoped NumberField Classical
open NumberField
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity
namespace InductionInfinityType
open DworkFamily.St (Fld Zb Qb AbsGaloisRat)
open World TensorDualLaws
theorem isobaricInfinityType_eq_comp {k : Fld} [NumberField k] (A : W0.I k) (j : Qb →+* ℂ) :
    isobaricInfinityType A j = BaseChangeAndInduction.isobaricInfinitesimalCharacter (toI A) (j.comp (algebraMap k Qb)) := infinityType_eq_bind_toI A j
theorem comp_incl {k K : Fld} (h : k ≤ K) (j : Qb →+* ℂ) :
    (j.comp (algebraMap K Qb)).comp (AutomorphicRepresentationsGL.incl h) = j.comp (algebraMap k Qb) := rfl
theorem baseChange_infinity_type (B : Basic) (ib : TotallyRealModularity.G.InfinitesimalCharWeakBaseChange) : W0.BaseChangeInfinityType := by
  rintro k K ⟨_, ck⟩ ⟨_, cK⟩ h A A' hbc j
  rw [isobaricInfinityType_eq_comp, isobaricInfinityType_eq_comp, ib k K h (toI A) (toI A') ck cK (toI_unitary A) (toI_unitary A') ((isBaseChange_iff_weakBaseChange B h A A').1 hbc)]
  rfl
end InductionInfinityType
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity
namespace InductionInfinityType
open DworkFamily.St (Fld Zb Qb AbsGaloisRat)
open World TensorDualLaws
theorem not_cm_le {k K : Fld} [NumberField k] [NumberField K] [IsCMField k] [IsTotallyReal K] (h : k ≤ K) : False := by
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  have hc := IsTotallyComplex.isComplex (K := k) (InfinitePlace.mk (φ.comp (AutomorphicRepresentationsGL.incl h)))
  refine InfinitePlace.not_isReal_iff_isComplex.2 hc (InfinitePlace.isReal_mk_iff.2 ?_)
  have : ComplexEmbedding.IsReal φ := InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal _)
  exact this.comp _
theorem infinityType_weakInduction_eq_sum (ia : DworkFamily.InducedInfinitesimalChar) (ri : TotallyRealFunctoriality.ReInd) {k K : Fld} [NumberField k] [NumberField K] (ck : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k)
    (cK : TotallyRealFunctoriality.IsTotallyRealOrCM₂ K) (h : k ≤ K) {B : AutomorphicTensorProduct.Isob K} {A : AutomorphicTensorProduct.Isob k} (uB : AutomorphicTensorProduct.Unit B) (uA : AutomorphicTensorProduct.Unit A) (W : AutomorphicTensorProduct.IsWeakAutomorphicInduction h B A)
    (φ : k →+* ℂ) :
    BaseChangeAndInduction.isobaricInfinitesimalCharacter A φ = ∑ ψ ∈ Finset.univ.filter (fun ψ : K →+* ℂ => ψ.comp (AutomorphicRepresentationsGL.incl h) = φ), BaseChangeAndInduction.isobaricInfinitesimalCharacter B ψ := by
  rcases ck with ck | ck
  · exact inf_ind_tr ri h uB uA W φ
  · rcases cK with cK | cK
    · exact (not_cm_le h).elim
    · exact ia k K h A B uA uB W φ
theorem induction_infinity_type (B : Basic) (I : AutomorphicTensorProduct.In) (ia : DworkFamily.InducedInfinitesimalChar) (ri : TotallyRealFunctoriality.ReInd) : W0.InductionInfinityTypeLaw := by
  rintro k K ⟨_, ck⟩ ⟨_, cK⟩ h Bw A hai J _ x hx j
  have W := (InducedSatakePowerSums.predicate_iff_characterization I (InducedSatakePowerSums.coset_decomposition_by_places B) B.ms.1 (InducedSatakePowerSums.dpos B) h (InducedSatakePowerSums.reps B h) Bw A).1 hai
  rw [isobaricInfinityType_eq_comp, infinityType_weakInduction_eq_sum ia ri ck cK h (toI_unitary Bw) (toI_unitary A) W, ← sum_reps h hx j (fun ψ => BaseChangeAndInduction.isobaricInfinitesimalCharacter (toI Bw) ψ)]
  exact Finset.sum_congr rfl fun i _ => (isobaricInfinityType_eq_comp Bw _).symm
end InductionInfinityType
end RegularReciprocity
end
end
section
namespace RegularReciprocity
theorem baseChangeInfinityType₂ (B : Basic) : W0.BaseChangeInfinityType := InductionInfinityType.baseChange_infinity_type B TotallyRealModularity.G.infinitesimalCharWeakBaseChange_holds
theorem inductionInfinityTypeLaw₂ (B : Basic) : W0.InductionInfinityTypeLaw :=
  InductionInfinityType.induction_infinity_type B CyclicBaseChange.T.op.core.gl
    (DworkFamily.inducedInfinitesimalChar_of_functionalEquation BaseChangeAndInduction.Main.gammaComparisonOverExtensions_holds BaseChangeAndInduction.Main.glob RankinSelbergTheory.Main.fe (fun _ _ _ π => RankinSelbergTheory.WhittakerModels.same_self π) RankinSelbergTheory.Main.gj0 RankinSelbergTheory.Main.ms)
    CyclicBaseChange.T.op.op4.op3.reI'
end RegularReciprocity
end
section
namespace RegularReciprocity
theorem basic : Basic :=
  have o := aOps fGal fFrob fAb
  have i := aInd fGal fFrob fAb aBn
  ⟨fCm, fGal, fAb, fQuad, fFrob, fDense, frattiniAvoidField_of fGal fAb, aBn, aJh, aTw, o, i, aCliff fGal fAb aBn,
    aPol fCm fGal fAb aBn o i aJh, aMs⟩
theorem hodge : Hodge :=
  ⟨hRes, hIso, hDesc, hConj, hUniq, hSum basic, hPartD, hTens, hDual, hKind, hTwist, hChar, hCharR basic, thetaP basic, thetaW basic⟩
theorem hPart : ∀ k, GeometricSummands k
  | .pcr => hPartC
  | .pst => hPartS'
  | .dR => hPartD
theorem w0Laws : W0.Laws :=
  ⟨w0_bas, strongMultiplicityOneLaw_holds, baseChange_law basic, baseChangeInfinityType₂ basic, baseChangeExactSpherical₂ basic, automorphicInductionExists₂ basic, inductionInfinityTypeLaw₂ basic, inductionExactSpherical₂ basic, tensorProductExists_holds, w0_tensorInfinityType₂, tensorExactSpherical_of_basic basic,
    poleCountCongruence_holds, poleCountFrobeniusReciprocity₂ basic, dual_law_holds, conjugate_law_holds basic, w0_ram, w0_cyc basic, w0_fin, w0_char basic, w0_gal basic, w0_down, w0_up⟩
theorem w0Calc : W0.Calc := World.calcOf basic w0Laws
theorem w0Red : W0.Red := World.redOf basic hodge w0Laws
theorem w0Skel : W0.Skel := World.skelOf basic hodge w0Laws (uniq basic)
theorem irrFil0 : IrrFil := irrFil basic hodge
theorem clsUp0 : World.ClsUp := clsUp basic
end RegularReciprocity
end
