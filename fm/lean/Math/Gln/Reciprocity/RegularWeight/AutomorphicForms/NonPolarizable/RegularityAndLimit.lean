import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.LevelsAndLattices
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.ScaledMultisetPolynomials
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.SplitPrimeChebotarev
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.InductionCases
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.CyclotomicCharacterReduction
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.HeckePolynomials
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.QuadraticCuspidal
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.HeckeRingsGaloisPoints
section
open scoped NumberField Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J

theorem crystallineRegularOfPolarised_holds : CrystallineRegularOfPolarised := by
  intro I hPLC hG hLaw hLPolynomialBoundOfNewton hEs hGeo F _ _ p _ ι N B n a v Q wt ha hGood hn hcoh hrac hsph hlev hB
  obtain ⟨r, hr⟩ := RegularWeightSphericalPlace.exists_isAttachedAlmostEverywhere_of_racsdc ι I hG n.succ_pos hrac
  have hE := hGeo F p ι n Q wt r hrac hcoh.2.2 hr a v ha
  have hsa := (hlev a (Or.inl rfl)).1 trivial
  have hc := (hEs F p ι n Q r hrac hr.1 hr.2.1 hr.2.2 a v ha hsa).1
  exact ⟨r, hr, RegularWeightSphericalPlace.reg_of ι v (fun τ => (hcoh.2.2 τ).1) hn hB hE (fun _ => hc) (RegularWeightSphericalPlace.semistable_of_crystalline₂ (hLaw p) hc)⟩

theorem semistableRegularOfPolarised_holds : SemistableRegularOfPolarised := by
  intro I hPLC hG hLaw hLPolynomialBoundOfNewton hLoc hEs hDwn hLgc hGeo F _ _ p _ ι N B n a v Q wt ha hGood hn hcoh hrac hsph hlev hB
  obtain ⟨r, hr⟩ := RegularWeightSphericalPlace.exists_isAttachedAlmostEverywhere_of_racsdc ι I hG n.succ_pos hrac
  have hE := hGeo F p ι n Q wt r hrac hcoh.2.2 hr a v ha
  refine ⟨r, hr, RegularWeightSphericalPlace.reg_of ι v (fun τ => (hcoh.2.2 τ).1) hn hB hE (fun h => h.elim) ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · have hsa := RegularWeightSphericalPlace.sph_of_fix (hlev a (Or.inl rfl)).2
    exact RegularWeightSphericalPlace.semistable_of_crystalline₂ (hLaw p) (hEs F p ι 0 Q r hrac hr.1 hr.2.1 hr.2.2 a v ha hsa).1
  · have gf := (hGood.2.2.2 not_false).1 (n + 1) hn
    have hT : ∀ w ∈ ({a} : Finset (Pl F)), w ∈ ovP F p ∧ cP w ∉ ({a} : Finset (Pl F)) ∧
        AutomorphicRepresentationsGL.Fixes (Q.loc w) (AutomorphicRepresentationsGL.Iw w (n + 1)) := by
      intro w hw
      rw [Finset.mem_singleton] at hw
      subst hw
      exact ⟨ha, fun h => (hGood.2.2.1 _ ha).1 (Finset.mem_singleton.1 h), (hlev _ (Or.inl rfl)).2⟩
    obtain ⟨l, D, S, Y, α, -, hP, -, -, hPn⟩ := hDwn F p ι n Q wt r {a} gf hcoh hsph hr hT
    have hd := le_trans hn ((hGood.2.2.2 not_false).2 v.P v.max (WeightGapFrobenius.p_mem v ha))
    exact (hLgc F p ι n l D S {a} Y _ α r a v hn0 gf hd hP (Finset.mem_singleton_self a) hPn).1

theorem algebraLimitTheorem_of_algBox (A1 : FramedDeformation.CrystallineBox.AlgBox) (A2 : SemistableCompatibility.CrystallineLimits.AlgBox) (T : FramedDeformation.CrystallineBox.TQs)
    (hDS : ∀ (p : ℕ) [Fact p.Prime], DistL p ∧ SenSt p) : ∀ s, AlgebraLimitTheorem s :=
  fun s => NonPolarizableAndCovers.regularAt_of_congruent_algebra_limit A1 A2 hDS s

theorem crystalline_limit_of_algBox (A1 : FramedDeformation.CrystallineBox.AlgBox) (T : FramedDeformation.CrystallineBox.TQs)
    (h : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.SemistableRepLaws p ∧ DistL p ∧ SenCrystallineLattices p) : AlgebraLimitTheorem True :=
  fun p _ d lo hi k _ P ρ u hl hP hp hr hirr hu hh =>
    CrystallineLimitRegularity.regular_of_crystalline_limit A1 (h p).1 (h p).2.1 (h p).2.2 d lo hi k P ρ u hl hP hp hr hirr hu hh

end NonPolarizableAndCovers.J
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open WeightedShifting (HeckeRingGLAwayS Spl IxG)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace SatakeHeckeRootNorm
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)

def satakeOrInverse {n : ℕ} (P : Cusp F (Fin n)) (w : Pl F) (b : Bool) : Multiset ℂ :=
  if b then AutomorphicTensorProduct.sat (P.loc w) else (AutomorphicTensorProduct.sat (P.loc w)).map (·⁻¹)

theorem thP_tv_eq_ev_satakeOrInverse {n : ℕ} (P : Cusp F (Fin n)) {S : Finset (Pl F)} {w : Pl F} (hw : w ∉ S) (hc : cP w ≠ w) (b : Bool)
    (i : ℕ) (hi : i ≤ n) : ι (WeightedShifting.thP p ι n S P (WeightedShifting.tv p n S w i b)) = UnitaryTraceFormula.ev w n i (satakeOrInverse P w b) := by
  by_cases h0 : i = 0
  · subst h0; simp [WeightedShifting.tv, UnitaryTraceFormula.ev, Multiset.esymm]
  · have e : WeightedShifting.tv p n S w i b = X (⟨⟨w, hw, hc⟩, ⟨i, by omega⟩, b⟩ : IxG n S) := by simp [WeightedShifting.tv, h0, hw, hc, hi]
    rw [e]
    simp only [WeightedShifting.thP, aeval_X, RingEquiv.apply_symm_apply]
    cases b <;> simp [satakeOrInverse]

theorem root_form {n : ℕ} (P : Cusp F (Fin n)) {S : Finset (Pl F)} {w : Pl F} (hw : w ∉ S) (hc : cP w ≠ w)
    (hsph : (P.loc w).Sph) {ℓ : ℕ} (hq : UnitarySimilitudeShimura.qw w = ℓ) (b : Bool) {x : Ql p}
    (hx : RootAt (WeightedShifting.thP p ι n S P) ℓ w b x) :
    ∃ α ∈ satakeOrInverse P w b, ι x = (SymplecticTransfer.qv w : ℂ) ^ (((n : ℂ) - 1) / 2) * α := by
  have hcard : (satakeOrInverse P w b).card = n := by
    cases b <;> simp [satakeOrInverse, (WeightedShifting.SplitPrimeSatakeParameter.satPar_holds F n P w hsph).1]
  have h1 := Polynomial.IsRoot.map (f := (ι : Ql p →+* ℂ)) hx
  have hm : Polynomial.map (ι : Ql p →+* ℂ) (UnitarySimilitudeShimura.hpoly n ℓ fun i => WeightedShifting.thP p ι n S P (WeightedShifting.tv p n S w i b)) =
      UnitarySimilitudeShimura.hpoly n (UnitarySimilitudeShimura.qw w) fun i => ι (WeightedShifting.thP p ι n S P (WeightedShifting.tv p n S w i b)) := by
    simp [UnitarySimilitudeShimura.hpoly, Polynomial.map_sum, Polynomial.map_monomial, hq]
  rw [hm, ← UnitaryTraceFormula.HeckePolynomialLimits.HP_eq w hcard (fun i hi => thP_tv_eq_ev_satakeOrInverse ι P hw hc b i hi)] at h1
  simp only [UnitaryTraceFormula.NormalizedHeckePolynomial, Polynomial.IsRoot, Polynomial.eval_multiset_prod, Multiset.map_map] at h1
  obtain ⟨a, ha, h0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h1)
  exact ⟨a, ha, by simpa [sub_eq_zero] using h0⟩

theorem root_norm {n : ℕ} (P : Cusp F (Fin n)) {S : Finset (Pl F)} {w : Pl F} (hw : w ∉ S) (hc : cP w ≠ w)
    (hsph : (P.loc w).Sph) {ℓ : ℕ} (hq : UnitarySimilitudeShimura.qw w = ℓ) (b : Bool) {σ : ℝ}
    (hσ : ∀ z ∈ AutomorphicTensorProduct.sat (P.loc w), ‖z‖ = (SymplecticTransfer.qv w : ℝ) ^ σ) (hq0 : (0 : ℝ) < SymplecticTransfer.qv w) {x : Ql p}
    (hx : RootAt (WeightedShifting.thP p ι n S P) ℓ w b x) :
    ‖ι x‖ = (SymplecticTransfer.qv w : ℝ) ^ (((n : ℝ) - 1) / 2) * (SymplecticTransfer.qv w : ℝ) ^ (if b then σ else -σ) := by
  obtain ⟨α, hα, e⟩ := root_form ι P hw hc hsph hq b hx
  rw [e, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hq0]
  congr 1
  · simp
  · cases b
    · simp only [satakeOrInverse, Bool.false_eq_true, if_false] at hα ⊢
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hα
      rw [norm_inv, hσ z hz, Real.rpow_neg hq0.le]
    · simp only [satakeOrInverse, if_true] at hα ⊢
      exact hσ _ hα

end SatakeHeckeRootNorm

theorem genP_holds : CuspFormGenericityOfPurity := by
  intro hPS F _ _ p _ ι S E hS hp n P wt hn hwt hSph
  obtain ⟨σ, hσ⟩ := hPS F n P wt hwt
  refine ⟨2 * n ^ 2 + ⌈|σ|⌉₊ + 1, fun j hj ℓ hℓ w hw => ?_⟩
  obtain ⟨hpr, hspl, -, hℓS⟩ := hℓ
  have hwS : w ∉ S := fun h => hℓS w h hw
  have hc : cP w ≠ w := AutomorphicCohomology.splitC_ne F ℓ hpr hspl w hw
  have hcS : cP w ∉ S := WeightedShifting.TwistedSatakeMultiset.cP_not_mem₂ hS hwS
  obtain ⟨hqw, hq⟩ := WeightedShifting.PlaceEigenvalueEvaluation.qw_eq_and_qv_eq_ell hspl hw
  have hq1 : (1 : ℝ) < ℓ := by exact_mod_cast hpr.one_lt
  have hq0 : (0 : ℝ) < SymplecticTransfer.qv w := by rw [hq]; linarith
  have hqc : (SymplecticTransfer.qv (cP w) : ℝ) = ℓ := by rw [UnitaryLift.residueCard_conjPlace₅, hq]
  have hqc0 : (0 : ℝ) < SymplecticTransfer.qv (cP w) := by rw [hqc]; linarith
  have hqwc : UnitarySimilitudeShimura.qw (cP w) = ℓ := by
    have a := UnitarySimilitudeShimura.HeckePolynomialTransfer.residueCard_cast_eq₂ (cP w)
    have b := UnitarySimilitudeShimura.HeckePolynomialTransfer.residueCard_cast_eq₂ w
    rw [UnitaryLift.residueCard_conjPlace₅] at a
    have : (UnitarySimilitudeShimura.qw (cP w) : ℂ) = (UnitarySimilitudeShimura.qw w : ℂ) := a.trans b.symm
    rw [← hqw]; exact_mod_cast this
  have hsw := hσ w (hSph w hwS)
  have hsc := hσ (cP w) (hSph _ hcS)
  constructor
  · intro b x y hx hy hxy
    have nx := SatakeHeckeRootNorm.root_norm ι P hwS hc (hSph w hwS) hqw b hsw hq0 hx
    have ny := SatakeHeckeRootNorm.root_norm ι P hwS hc (hSph w hwS) hqw b hsw hq0 hy
    rw [hxy, map_mul, norm_mul, map_natCast, Complex.norm_natCast, ny] at nx
    have pos : 0 < (SymplecticTransfer.qv w : ℝ) ^ (((n : ℝ) - 1) / 2) * (SymplecticTransfer.qv w : ℝ) ^ (if b then σ else -σ) :=
      mul_pos (Real.rpow_pos_of_pos hq0 _) (Real.rpow_pos_of_pos hq0 _)
    nlinarith
  · intro e x y he hx hy hxy
    have nx := SatakeHeckeRootNorm.root_norm ι P hwS hc (hSph w hwS) hqw true hsw hq0 hx
    have ny := SatakeHeckeRootNorm.root_norm ι P hcS (by rw [UnitaryLift.conjPlace_conjPlace₆]; exact hc.symm) (hSph _ hcS) hqwc false hsc hqc0 hy
    rw [hxy, map_mul, norm_mul, map_zpow₀, map_natCast, norm_zpow, Complex.norm_natCast, ny, hqc] at nx
    rw [hq] at nx
    simp only [if_true, Bool.false_eq_true, if_false] at nx
    have hl0 : (0 : ℝ) < ℓ := by linarith
    have hR : 0 < (ℓ : ℝ) ^ (((n : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hl0 _
    have h3 : (ℓ : ℝ) ^ (-σ) * (ℓ : ℝ) ^ σ = 1 := by rw [← Real.rpow_add hl0]; simp
    have key : (ℓ : ℝ) ^ σ * (ℓ : ℝ) ^ σ = (ℓ : ℝ) ^ e := by
      apply mul_left_cancel₀ hR.ne'
      linear_combination -(ℓ : ℝ) ^ σ * nx + (ℓ : ℝ) ^ e * (ℓ : ℝ) ^ (((n : ℝ) - 1) / 2) * h3
    rw [← Real.rpow_add hl0, ← Real.rpow_intCast] at key
    have hlog := congrArg Real.log key
    rw [Real.log_rpow hl0, Real.log_rpow hl0] at hlog
    have hL : 0 < Real.log ℓ := Real.log_pos hq1
    have he2 : (e : ℝ) = 2 * σ := by
      have := mul_right_cancel₀ hL.ne' hlog
      linarith
    have he' : |(|(e : ℝ)| - 2 * (j : ℝ))| ≤ 4 * (n : ℝ) ^ 2 := by exact_mod_cast he
    have hj' : (2 * n ^ 2 + ⌈|σ|⌉₊ + 1 : ℝ) ≤ j := by exact_mod_cast hj
    have hc1 : |σ| ≤ ⌈|σ|⌉₊ := Nat.le_ceil _
    have habs : |(e : ℝ)| = 2 * |σ| := by rw [he2, abs_mul]; norm_num
    rw [habs] at he'
    have := (abs_le.1 he').1
    linarith

end NonPolarizableAndCovers.J
end
end
section
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace TwistingCharacterUnitPowers
open WeightedShifting WeightedShifting.AdelicOrderCharacter WeightedShifting.NormCharacterStatements WeightedShifting.OrderProductFormula
theorem zpow_split {G : Type} [Group G] (u : G) (e : ℤ) : u ^ e = u ^ e.toNat * (u ^ (-e).toNat)⁻¹ := by
  conv_lhs => rw [← Int.toNat_sub_toNat_neg e]
  rw [zpow_sub, zpow_natCast, zpow_natCast]
theorem zpow_split₀ {K : Type} [Field K] {u : K} (hu : u ≠ 0) (e : ℤ) : u ^ e = u ^ e.toNat / u ^ (-e).toNat := by
  conv_lhs => rw [← Int.toNat_sub_toNat_neg e]
  rw [zpow_sub₀ hu, zpow_natCast, zpow_natCast]
def natUnitZMod (q : ℕ) [Fact q.Prime] (n : ℕ) : (ZMod q)ˣ := if h : (n : ZMod q) ≠ 0 then Units.mk0 _ h else 1
theorem natUnitZMod_val {q : ℕ} [Fact q.Prime] {n : ℕ} (h : (n : ZMod q) ≠ 0) : ((natUnitZMod q n : (ZMod q)ˣ) : ZMod q) = n := by
  simp [natUnitZMod, h]
theorem prod_natUnitZMod_pow {q : ℕ} [Fact q.Prime] {ι : Type} (T : Finset ι) (A : ι → ℕ) (f : ι → ℕ)
    (hA : ∀ i ∈ T, ((A i : ℕ) : ZMod q) ≠ 0) :
    ((∏ i ∈ T, natUnitZMod q (A i) ^ f i : (ZMod q)ˣ) : ZMod q) = ((∏ i ∈ T, A i ^ f i : ℕ) : ZMod q) := by
  push_cast
  exact Finset.prod_congr rfl fun i hi => by rw [natUnitZMod_val (hA i hi)]
theorem prodKey {q : ℕ} [Fact q.Prime] {ι : Type} (T : Finset ι) (A : ι → ℕ) (e : ι → ℤ) (a b : ℤ)
    (hA : ∀ i ∈ T, ((A i : ℕ) : ZMod q) ≠ 0) (hb : ¬ (q : ℤ) ∣ b) (hab : (q : ℤ) ∣ a - b)
    (h : (∏ i ∈ T, (A i : ℚ) ^ e i) * a = b) : ∏ i ∈ T, natUnitZMod q (A i) ^ e i = 1 := by
  have hA0 : ∀ i ∈ T, (A i : ℚ) ≠ 0 := fun i hi h0 => hA i hi (by
    have : A i = 0 := by exact_mod_cast h0
    simp [this])
  set X := ∏ i ∈ T, A i ^ (e i).toNat with hX
  set Y := ∏ i ∈ T, A i ^ (-e i).toNat with hY
  have hY0 : (Y : ℚ) ≠ 0 := by
    rw [hY]; push_cast; exact Finset.prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (hA0 i hi)
  have h1 : (∏ i ∈ T, (A i : ℚ) ^ e i) = (X : ℚ) / Y := by
    rw [Finset.prod_congr rfl (fun i hi => zpow_split₀ (hA0 i hi) (e i)), Finset.prod_div_distrib, hX, hY]
    push_cast; rfl
  rw [h1] at h
  have h2 : (X : ℚ) * a = b * Y := by
    field_simp at h; linarith
  have h3 : (X : ℤ) * a = b * Y := by exact_mod_cast h2
  have h4 := congrArg (Int.cast : ℤ → ZMod q) h3
  push_cast at h4
  have hab' : (a : ZMod q) = b := by
    rw [← sub_eq_zero, ← Int.cast_sub]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hab
  have hb' : (b : ZMod q) ≠ 0 := fun h0 => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0)
  rw [hab'] at h4
  have h5 : ((X : ℕ) : ZMod q) = ((Y : ℕ) : ZMod q) := by
    have := mul_right_cancel₀ hb' (h4.trans (mul_comm _ _))
    exact_mod_cast this
  have h6 : ∏ i ∈ T, natUnitZMod q (A i) ^ (e i).toNat = ∏ i ∈ T, natUnitZMod q (A i) ^ (-e i).toNat := by
    apply Units.ext
    rw [prod_natUnitZMod_pow T A _ hA, prod_natUnitZMod_pow T A _ hA]
    exact h5
  rw [Finset.prod_congr rfl (fun i _ => zpow_split (natUnitZMod q (A i)) (e i)), Finset.prod_mul_distrib,
    Finset.prod_inv_distrib, h6, mul_inv_cancel]
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)}
def etaValueUnit (E : Eta p S) (w : Pl F) : (Ol p)ˣ := if h : IsUnit (E.v w) then h.unit else 1
theorem etaValueUnit_eq (E : Eta p S) {w : Pl F} (hw : w ∉ UnitaryTraceFormula.ovP F E.q₀) :
    have := Fact.mk E.prime; etaValueUnit E w = Units.map E.η (natUnitZMod E.q₀ (Ideal.absNorm w.asIdeal)) := by
  have := Fact.mk E.prime
  have hn : ((Ideal.absNorm w.asIdeal : ℕ) : ZMod E.q₀) ≠ 0 := fun h0 =>
    not_dvd E.prime w hw ((ZMod.natCast_eq_zero_iff _ _).1 h0)
  have hv : ((Units.map E.η (natUnitZMod E.q₀ (Ideal.absNorm w.asIdeal)) : (Ol p)ˣ) : Ol p) = E.v w := by
    rw [Units.coe_map, natUnitZMod_val hn]; rfl
  have hu : IsUnit (E.v w) := hv ▸ Units.isUnit _
  apply Units.ext
  rw [hv]; simp [etaValueUnit, hu]
theorem prod_eta (E : Eta p S) (x : Fˣ) (hS : ∀ w ∈ S, ‖algebraMap F (Fv F w) (x : F)‖ = 1)
    (hq : ∀ w ∈ UnitaryTraceFormula.ovP F E.q₀, ‖algebraMap F (Fv F w) (x : F) - 1‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ (1 * Module.finrank ℚ F)) :
    ∏ᶠ w, etaValueUnit E w ^ (if w ∈ S then 0 else valuationExponent w x) = 1 := by
  have := Fact.mk E.prime
  obtain ⟨a, b, hb, hab, hN⟩ := WeightedShifting.NormCongruenceProof.normCg_holds F E.q₀ 1 (x : F) x.ne_zero hq
  have hpos := ArithmeticGroupCohomology.DegreeOneReductionModPower.norm_pos' (F := F) x.ne_zero
  have he : ∀ w, (if w ∈ S then 0 else valuationExponent w x) = valuationExponent w x := fun w => by
    split_ifs with h
    · exact (valuationExponent_eq_zero_of_norm_eq_one (hS w h)).symm
    · rfl
  simp_rw [he]
  set T := (finite_valuationExponent_ne_zero x).toFinset with hT
  have sub : ∀ {M : Type} [CommMonoid M] (f : Pl F → M), (∀ w, valuationExponent w x = 0 → f w = 1) →
      Function.mulSupport f ⊆ T := fun f hf w hw => by
    simp only [hT, Set.Finite.coe_toFinset, Set.mem_ofPred_eq]; intro h; exact hw (hf w h)
  rw [finprod_eq_prod_of_mulSupport_subset _ (sub _ fun w h => by simp [h])]
  have hr := real_prod x
  rw [finprod_eq_prod_of_mulSupport_subset _ (sub _ fun w h => by simp [h])] at hr
  have hq' : ∏ w ∈ T, ((Ideal.absNorm w.asIdeal : ℕ) : ℚ) ^ valuationExponent w x = |Algebra.norm ℚ (x : F)|⁻¹ := by
    unfold SymplecticTransfer.qv at hr
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_prod]; simpa [Rat.cast_zpow] using hr
  have hT' : ∀ w ∈ T, w ∉ UnitaryTraceFormula.ovP F E.q₀ := fun w hw h => by
    have h1 : valuationExponent w x ≠ 0 := by simpa [hT] using hw
    exact h1 (valuationExponent_eq_zero_of_norm_eq_one (hS w (E.mem h)))
  rw [Finset.prod_congr rfl fun w hw => by rw [etaValueUnit_eq E (hT' w hw)], ← Finset.prod_congr rfl fun w _ => map_zpow _ _ _,
    ← map_prod]
  rw [abs_of_pos hpos, hN] at hq'
  have ha : (a : ℚ) ≠ 0 := fun h0 => by rw [hN, h0, zero_div] at hpos; exact lt_irrefl _ hpos
  have hkey := prodKey (q := E.q₀) T (fun w => Ideal.absNorm w.asIdeal) (fun w => valuationExponent w x) a b
    (fun w hw h0 => not_dvd E.prime w (hT' w hw) ((ZMod.natCast_eq_zero_iff _ _).1 h0)) hb (by simpa using hab)
    (by rw [hq', inv_div, div_mul_cancel₀ _ ha])
  rw [hkey, map_one]
theorem v_pow (E : Eta p S) {w : Pl F} (hw : w ∉ UnitaryTraceFormula.ovP F E.q₀) : E.v w ^ E.l = 1 := by
  have := Fact.mk E.prime
  exact E.pow _ fun h0 => not_dvd E.prime w hw ((ZMod.natCast_eq_zero_iff _ _).1 h0)
theorem v_unit (E : Eta p S) {w : Pl F} (hw : w ∉ UnitaryTraceFormula.ovP F E.q₀) : IsUnit (E.v w) :=
  (Units.ofPowEqOne _ _ (v_pow E hw) E.pos.ne').isUnit
theorem etaValueUnit_val (E : Eta p S) {w : Pl F} (hw : w ∉ UnitaryTraceFormula.ovP F E.q₀) : (etaValueUnit E w : Ol p) = E.v w := by
  simp [etaValueUnit, v_unit E hw]
theorem etaValueUnit_pow_eq_one (E : Eta p S) {w : Pl F} (hw : w ∉ UnitaryTraceFormula.ovP F E.q₀) : etaValueUnit E w ^ E.l = 1 :=
  Units.ext (by rw [Units.val_pow_eq_pow_val, etaValueUnit_val E hw, v_pow E hw, Units.val_one])
end TwistingCharacterUnitPowers
end NonPolarizableAndCovers.J
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL dbl)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace NonPolarizableAndCovers.J
namespace NormCharacterTwist
open WeightedShifting
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)}
abbrev nuEta (E : Eta p S) (n i : ℕ) : GLa F n →* (Ol p)ˣ := AdelicNormCharacter.nuChar (TwistingCharacterUnitPowers.etaValueUnit E) n S (-(i : ℤ))
theorem nuEta_apply_tk (E : Eta p S) (n i : ℕ) (x : IxG n S) :
    ((nuEta E n i (localToAdelicGL x.1.1 (if x.2.2 then UnitaryTraceFormula.tk x.1.1 n x.2.1 else (UnitaryTraceFormula.tk x.1.1 n x.2.1)⁻¹)) : (Ol p)ˣ) : Ol p) =
      E.v x.1.1 ^ (if x.2.2 then i * (x.2.1 : ℕ) else (E.l - 1) * i * (x.2.1 : ℕ)) := by
  have hw : x.1.1 ∉ UnitaryTraceFormula.ovP F E.q₀ := fun h => x.1.2.1 (E.mem h)
  rw [nuEta, AdelicNormCharacter.nuChar_apply_tk]
  cases x.2.2
  · simp only [Bool.false_eq_true, if_false]
    have e : (((E.l - 1) * i * (x.2.1 : ℕ) : ℕ) : ℤ) = (E.l : ℤ) * (i * (x.2.1 : ℕ)) - i * (x.2.1 : ℕ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub E.pos]; push_cast; ring
    rw [← TwistingCharacterUnitPowers.etaValueUnit_val E hw, ← Units.val_pow_eq_pow_val, ← zpow_natCast, e, zpow_sub, zpow_mul, zpow_natCast,
      TwistingCharacterUnitPowers.etaValueUnit_pow_eq_one E hw, one_zpow, one_mul]
    rw [neg_neg, neg_mul, zpow_neg]
  · simp only [if_true]
    rw [← TwistingCharacterUnitPowers.etaValueUnit_val E hw, ← Units.val_pow_eq_pow_val, ← zpow_natCast]
    congr 2; push_cast; ring
theorem nuEta_level (E : Eta p S) (n i : ℕ) : ∀ u ∈ (hyperspecialAwayLevel p n S).K, nuEta E n i u = 1 :=
  fun u hu => AdelicNormCharacter.nuChar_level _ u hu
theorem nuEta_gen (E : Eta p S) (n i : ℕ) (A : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) (hsph : IsSphG p A) (x : IxG n S) :
    A.op (X x) - (AutomorphicCohomology.CharacterTwistCohomology.twAct (hyperspecialAwayLevel p n S) A (nuEta E n i) (nuEta_level E n i)).op (NonPolarizableAndCovers.J.twE E n i (X x)) ∈
      (hyperspecialAwayLevel p n S).ideal := by
  set ν := nuEta E n i
  have hK' : ∀ u ∈ (hyperspecialAwayLevel p n S).K, ν⁻¹ u = 1 := fun u hu => by simp [ν, nuEta_level E n i u hu]
  set δ := if x.2.2 then UnitaryTraceFormula.tk x.1.1 n x.2.1 else (UnitaryTraceFormula.tk x.1.1 n x.2.1)⁻¹
  set D := dbl (Ol p) (localToAdelicGL x.1.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin n)) δ
  set c : Ol p := E.v x.1.1 ^ (if x.2.2 then i * (x.2.1 : ℕ) else (E.l - 1) * i * (x.2.1 : ℕ))
  have htw : NonPolarizableAndCovers.J.twE E n i (X x) = C c * X x := by simp [NonPolarizableAndCovers.J.twE, c]
  have h1 : A.op (X x) - D ∈ (hyperspecialAwayLevel p n S).ideal := hsph x
  have h4 := A.mul (C c) (X x)
  have h5 : (A.op (C c) - algebraMap (Ol p) _ c) * A.op (X x) ∈ (hyperspecialAwayLevel p n S).ideal :=
    A.mem (X x) _ (by have := A.alg c; rwa [MvPolynomial.algebraMap_eq] at this)
  have h6 : algebraMap (Ol p) _ c * (A.op (X x) - D) ∈ (hyperspecialAwayLevel p n S).ideal := Ideal.mul_mem_left _ _ h1
  have hsum : A.op (C c * X x) - algebraMap (Ol p) _ c * D ∈ (hyperspecialAwayLevel p n S).ideal := by
    convert add_mem (add_mem h4 h5) h6 using 1; noncomm_ring
  have h7 := AutomorphicCohomology.CharacterTwistCohomology.twist_ideal (hyperspecialAwayLevel p n S) ν⁻¹ hK' hsum
  have hKl : ∀ h ∈ SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin n), ν⁻¹ (localToAdelicGL x.1.1 h) = 1 := fun h hh => by
    simp [ν, nuEta, AdelicNormCharacter.nuChar_integralGLSubgroup _ x.1.1 h hh]
  have h3 : AutomorphicCohomology.CharacterTwistCohomology.twist ν⁻¹ (algebraMap (Ol p) _ c * D) = D := by
    rw [map_mul, AlgHom.commutes, WeightedShifting.HeckeDoubleCosetTwist.dbl_twist _ _ ν⁻¹ hKl δ, MonoidHom.inv_apply, Algebra.smul_def,
      ← mul_assoc, ← map_mul]
    have hν : ((ν (localToAdelicGL x.1.1 δ) : (Ol p)ˣ) : Ol p) = c := nuEta_apply_tk E n i x
    have : c * (((ν (localToAdelicGL x.1.1 δ))⁻¹ : (Ol p)ˣ) : Ol p) = 1 := by
      rw [← hν, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [this, map_one, one_mul]
  show A.op (X x) - AutomorphicCohomology.CharacterTwistCohomology.twist ν⁻¹ (A.op (NonPolarizableAndCovers.J.twE E n i (X x))) ∈ (hyperspecialAwayLevel p n S).ideal
  rw [htw]
  convert sub_mem h1 h7 using 1
  rw [map_sub, h3]; abel
theorem twIMain : TwI := by
  intro F _ _ p _ ι S E hS hov n m Γ N _ _ ρ A q i t hLv hΓ hsph hkill
  set ν := nuEta E n i
  have hK := nuEta_level E n i
  have hK' : ∀ u ∈ (hyperspecialAwayLevel p n S).K, ν⁻¹ u = 1 := fun u hu => by simp [ν, hK u hu]
  have hΓ1 : ∀ γ : Γ, ν ((rationalToAdelicGL₅ F n).comp Γ.subtype γ) = 1 := by
    intro γ
    show AdelicNormCharacter.nuChar (TwistingCharacterUnitPowers.etaValueUnit E) n S (-(i : ℤ)) (rationalToAdelicGL₅ F n γ.1) = 1
    have hd := WeightedShifting.LocalDeterminantCongruence.detLoc F n S m γ.1 (hΓ γ.2)
    rw [AdelicNormCharacter.nuChar_rat, TwistingCharacterUnitPowers.prod_eta E _ (fun w hw => (hd w hw).1)
      (fun w hw => (hd w (E.mem hw)).2.trans (pow_le_pow_of_le_one (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le)
        (inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ w).le) (by simpa using hLv w hw))), one_zpow]
  have hΓ1' : ∀ γ : Γ, ν⁻¹ ((rationalToAdelicGL₅ F n).comp Γ.subtype γ) = 1 := fun γ => by
    rw [MonoidHom.inv_apply, hΓ1, inv_one]
  have hall := WeightedShifting.TwistedSumCongruence.cong_poly A (AutomorphicCohomology.CharacterTwistCohomology.twAct (hyperspecialAwayLevel p n S) A ν hK) (twE E n i) (nuEta_gen E n i A hsph)
  refine FunctionMultiplicationTransfer.kill_transfer _ (AutomorphicCohomology.coefficientModule A ρ ((rationalToAdelicGL₅ F n).comp Γ.subtype)) (FunctionMultiplicationTransfer.mulFn _ A ν hK)
    (FunctionMultiplicationTransfer.mulFn _ A ν⁻¹ hK') (fun γ v => FunctionMultiplicationTransfer.mulFn_rho _ A ν hK ρ _ hΓ1 γ v)
    (fun γ v => FunctionMultiplicationTransfer.mulFn_rho _ A ν⁻¹ hK' ρ _ hΓ1' γ v) (fun v => FunctionMultiplicationTransfer.mulFn_inv _ A ν hK hK' v)
    (twE E n i t) t (fun v => FunctionMultiplicationTransfer.mulFn_smul _ A ν hK _ _ ?_ v) q hkill
  have := neg_mem (hall t)
  rwa [neg_sub] at this
end NormCharacterTwist
end NonPolarizableAndCovers.J
end
end
section
namespace NonPolarizableAndCovers.J
theorem twI_holds : TwI := NormCharacterTwist.twIMain
end NonPolarizableAndCovers.J
end
