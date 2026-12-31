import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.HeckeRingsGaloisPoints
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Functoriality.SmallRank.Statements.VanishingBelowMiddleDegree.Statement
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.VanishingIdealSum
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.HeckePolynomialLimits
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CompatibleSystemTheorems
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.LocalSatakeIwasawa
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.LatticeDatum
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.DimensionShiftingFiltration
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.ChainMapBound
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.SUnitCharacters
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.CoefficientAnnihilator
section
open Polynomial
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace UniversalResultantCongr
variable {T T' : Type} [CommRing T] [CommRing T']

theorem aeval_hom (φ : T →+* T') (t : ℕ → T) (P : MvPolynomial ℕ ℤ) :
    φ (MvPolynomial.aeval t P) = MvPolynomial.aeval (fun i => φ (t i)) P := by
  rw [MvPolynomial.map_aeval, MvPolynomial.aeval_def]
  have e : φ.comp (algebraMap ℤ T) = algebraMap ℤ T' := RingHom.ext_int _ _
  rw [e]
  rfl

theorem hp_congr (N q : ℕ) (τ τ' : ℕ → T) (h : ∀ j ≤ N, τ j = τ' j) : UnitarySimilitudeShimura.hpoly N q τ = UnitarySimilitudeShimura.hpoly N q τ' := by
  unfold UnitarySimilitudeShimura.hpoly
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (by simpa [Nat.lt_succ_iff] using hj)]

theorem pres_congr (N q : ℕ) (τ τ' : ℕ → T) (h : ∀ j ≤ N, τ j = τ' j) :
    MvPolynomial.aeval τ (UnitarySimilitudeShimura.CC.Pres N q) = MvPolynomial.aeval τ' (UnitarySimilitudeShimura.CC.Pres N q) := by
  rw [UnitarySimilitudeShimura.CC.Pres_aeval, UnitarySimilitudeShimura.CC.Pres_aeval, hp_congr N q τ τ' h]

theorem pres_zero (N q : ℕ) (hN : 0 < N) (τ : ℕ → T) (h0 : τ 0 = 1) (h : ∀ j, 0 < j → τ j = 0) :
    MvPolynomial.aeval τ (UnitarySimilitudeShimura.CC.Pres N q) = 0 := by
  have hX : UnitarySimilitudeShimura.hpoly N q τ = X ^ N := by
    ext i
    rw [ResultantFactorisation.hp_coeff, coeff_X_pow]
    by_cases hi : i = N
    · subst hi; simp [h0]
    · rw [if_neg hi]
      split_ifs with h1
      · rw [h (N - i) (by omega), mul_zero]
      · rfl
  rw [UnitarySimilitudeShimura.CC.Pres_aeval, hX, X_pow_comp]
  rw [resultant_X_pow_left _ N N]
  · rw [mul_pow, ← C_pow, coeff_C_mul_X_pow, if_neg (by omega), zero_pow (by omega)]
  · exact natDegree_pow_le.trans (by
      have : (C (q : T) * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
      calc N * (C (q : T) * X).natDegree ≤ N * 1 := Nat.mul_le_mul_left N this
        _ = N := mul_one N)
end UniversalResultantCongr
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ProductHeckeComultiplication
open ProductHeckeRing
variable {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]

theorem not_dvd {q : ℕ} (hp : q.Prime) (w : Pl F) (hw : (q : 𝓞 F) ∉ w.asIdeal) :
    ¬ q ∣ Ideal.absNorm w.asIdeal := by
  intro hd
  have : Fact q.Prime := ⟨hp⟩
  have : w.asIdeal.IsMaximal := w.isMaximal
  let _ : Field (𝓞 F ⧸ w.asIdeal) := Ideal.Quotient.field _
  have hc : q ∣ Nat.card (𝓞 F ⧸ w.asIdeal) := by
    rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hd
  have : Finite (𝓞 F ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' q hc
  have h1 : (q : 𝓞 F ⧸ w.asIdeal) * x = 0 := by rw [← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
  have h2 : x ≠ 0 := by rintro rfl; rw [addOrderOf_zero] at hx; exact hp.one_lt.ne hx
  have h3 : (q : 𝓞 F ⧸ w.asIdeal) = 0 := (mul_eq_zero.1 h1).resolve_right h2
  apply hw
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simpa using h3

theorem coe_normUnit_eq_absNorm (w : Pl F) (hw : w ∉ UnitaryTraceFormula.ovP F p) :
    ((qu p w : (Ol p)ˣ) : Ol p) = ((Ideal.absNorm w.asIdeal : ℕ) : Ol p) := by
  have hu := TameTaylorWilesSystems.A2.isUnit_natCast_of_not_dvd₂ (l := p) (not_dvd (Fact.out) w hw)
  unfold qu
  rw [dif_pos hu]
  rfl

theorem unitaryHeckeVariable_zero (N : ℕ) (S : Finset (Pl F)) (w : Pl F) : tu p N S w 0 = 1 := by simp [tu]

theorem dlt_tu_eq_sum_rename_mul (a b : ℕ) (S : Finset (Pl F)) (w : Pl F) (hw : w ∉ S ∧ cP w ≠ w) (ℓ : ℕ)
    (hq : ((qu p w : (Ol p)ˣ) : Ol p) = ℓ) (k : ℕ) (hk : k ≤ 2 * (a + b)) :
    dlt p a b S (tu p (2 * (a + b)) S w k) = ∑ k₁ ∈ Finset.range (2 * a + 1), ∑ k₂ ∈ Finset.range (2 * b + 1),
      if k₁ + k₂ = k then (ℓ : HeckeRingUnitaryProduct p a b S) ^ (b * k₁ + a * k₂ - k₁ * k₂) * rename Sum.inl (tu p (2 * a) S w k₁) *
        rename Sum.inr (tu p (2 * b) S w k₂) else 0 := by
  by_cases h0 : k = 0
  · subst h0; rw [HeckeProductSums.sum_sum_ite_add_eq_zero]; simp [unitaryHeckeVariable_zero]
  · rw [show tu p (2 * (a + b)) S w k = X (⟨w, hw.1, hw.2⟩, ⟨k, by omega⟩) from by simp [tu, h0, hw, hk]]
    simp only [dlt, aeval_X, Fin.val_mk]
    refine Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl fun k₂ hk₂ => ?_
    simp only [Finset.mem_range] at hk₁ hk₂
    by_cases h : k₁ + k₂ = k
    · rw [if_pos h, if_pos h]
      have hle := GaussianBinomialFactor.exp_le a b k₁ k₂ (by omega) (by omega)
      rw [show (((b * k₁ + a * k₂ : ℕ) : ℤ) - ((k₁ * k₂ : ℕ) : ℤ)) = ((b * k₁ + a * k₂ - k₁ * k₂ : ℕ) : ℤ) by
        push_cast [Nat.cast_sub hle]; ring, zpow_natCast, Units.val_pow_eq_pow_val, hq]
      simp [map_pow]
    · rw [if_neg h, if_neg h]
end ProductHeckeComultiplication
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace GenericElementDivisibility
open ProductHeckeRing ProductHeckeComultiplication
variable {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]

theorem prod_map {A R R' : Type} [CommRing A] [CommRing R] [CommRing R'] [Algebra A R] [Algebra A R']
    (φ : R →ₐ[A] R') (ℓ N : ℕ) : φ (∏ i ∈ Finset.Icc 1 N, ((ℓ : R) ^ i - 1)) = GaussianBinomialFactor.prodPowSubOne (ℓ : R') N := by
  simp [GaussianBinomialFactor.prodPowSubOne, map_prod]

theorem aeval_alg {A R R' : Type} [CommRing A] [CommRing R] [CommRing R'] [Algebra A R] [Algebra A R']
    (φ : R →ₐ[A] R') (t : ℕ → R) (P : MvPolynomial ℕ ℤ) :
    φ (MvPolynomial.aeval t P) = MvPolynomial.aeval (fun i => φ (t i)) P :=
  UniversalResultantCongr.aeval_hom φ.toRingHom t P

theorem place_good (a b : ℕ) (S : Finset (Pl F)) (w : Pl F) (hw : w ∉ S ∧ cP w ≠ w) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hq : ((qu p w : (Ol p)ˣ) : Ol p) = ℓ) : ∃ c : HeckeRingUnitaryProduct p a b S,
    dlt p a b S (heckeResultantGenericElement (2 * (a + b)) ℓ (tu p (2 * (a + b)) S w)) =
      c * (rename Sum.inl (heckeResultantGenericElement (2 * a) ℓ (tu p (2 * a) S w)) * rename Sum.inr (heckeResultantGenericElement (2 * b) ℓ (tu p (2 * b) S w))) := by
  have hℓ0 : (ℓ : HeckeRingUnitaryProduct p a b S) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne_zero
  obtain ⟨g, hg⟩ := GaussianBinomialFactor.gaussian_binomial_integral (ℓ : HeckeRingUnitaryProduct p a b S) (2 * a) (2 * b)
  obtain ⟨c, hc⟩ := ResultantFactorisation.resultant_factorisation (T := HeckeRingUnitaryProduct p a b S) a b ℓ hℓ0 (fun k => rename Sum.inl (tu p (2 * a) S w k))
    (fun k => rename Sum.inr (tu p (2 * b) S w k)) (by simp [unitaryHeckeVariable_zero]) (by simp [unitaryHeckeVariable_zero])
  refine ⟨g * c, ?_⟩
  unfold heckeResultantGenericElement
  rw [map_mul, map_mul, map_mul]
  rw [prod_map (dlt p a b S), prod_map (rename Sum.inl), prod_map (rename Sum.inr)]
  rw [aeval_alg (dlt p a b S), aeval_alg (rename Sum.inl), aeval_alg (rename Sum.inr)]
  rw [UniversalResultantCongr.pres_congr _ _ _ _ fun j hj => dlt_tu_eq_sum_rename_mul p a b S w hw ℓ hq j hj]
  rw [hc, show 2 * (a + b) = 2 * a + 2 * b by ring, hg]
  ring

theorem place_bad (a b : ℕ) (hab : 0 < a + b) (S : Finset (Pl F)) (w : Pl F) (hw : ¬ (w ∉ S ∧ cP w ≠ w)) (ℓ : ℕ) :
    heckeResultantGenericElement (2 * (a + b)) ℓ (tu p (2 * (a + b)) S w) = 0 := by
  unfold heckeResultantGenericElement
  rw [UniversalResultantCongr.pres_zero (2 * (a + b)) ℓ (by omega) _ (unitaryHeckeVariable_zero p _ S w) (fun j hj => ?_), mul_zero]
  unfold tu
  rw [if_neg hj.ne', dif_neg fun h => hw ⟨h.1, h.2.1⟩]

theorem genDiv : GenDiv := by
  intro F _ _ p _ a b S ℓ ha hb hS hp hℓ hsp
  have hfin : {w : Pl F | (ℓ : 𝓞 F) ∈ w.asIdeal}.Finite := by
    have h0 : Ideal.span {(ℓ : 𝓞 F)} ≠ 0 := by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact_mod_cast hℓ.ne_zero
    exact (Ideal.finite_factors h0).subset fun w hw => Ideal.dvd_span_singleton.2 hw
  have key : ∀ w ∈ {w : Pl F | (ℓ : 𝓞 F) ∈ w.asIdeal}, ∃ c : HeckeRingUnitaryProduct p a b S,
      dlt p a b S (heckeResultantGenericElement (2 * (a + b)) ℓ (tu p (2 * (a + b)) S w)) =
        c * (rename Sum.inl (heckeResultantGenericElement (2 * a) ℓ (tu p (2 * a) S w)) * rename Sum.inr (heckeResultantGenericElement (2 * b) ℓ (tu p (2 * b) S w))) := by
    intro w hws
    by_cases hw : w ∉ S ∧ cP w ≠ w
    · have hnp : w ∉ UnitaryTraceFormula.ovP F p := fun h => hw.1 (hp h)
      have hq : ((qu p w : (Ol p)ˣ) : Ol p) = ℓ := by
        rw [coe_normUnit_eq_absNorm p w hnp]
        congr 1
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
        exact (hsp w hws).1
      exact place_good p a b S w hw ℓ hℓ hq
    · exact ⟨0, by rw [place_bad p a b (by omega) S w hw ℓ, map_zero, zero_mul]⟩
  choose! c hc using key
  refine ⟨∏ w ∈ hfin.toFinset, c w, ?_⟩
  unfold gen
  rw [finprod_mem_eq_finite_toFinset_prod _ hfin, finprod_mem_eq_finite_toFinset_prod _ hfin,
    finprod_mem_eq_finite_toFinset_prod _ hfin, map_prod, map_prod, map_prod,
    Finset.prod_congr rfl fun w hw => hc w (hfin.mem_toFinset.1 hw), Finset.prod_mul_distrib, Finset.prod_mul_distrib]
end GenericElementDivisibility
end WeightedShifting
end
end
section
namespace WeightedShifting
theorem famProd_holds (hP : PtSum) : FamProd :=
  FamilyProductAssembly.asm HeckePolynomialProduct.heckeProd hP GenericElementDivisibility.genDiv BezoutPairVanishingKernel.pairVanishingIdealSum_holds
end WeightedShifting
end
section
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace WeightedShifting.CyclotomicTwistStatements
def Cyc : Prop := UnitaryTraceFormula.AllL fun F _ _ p _ ι => ∀ j : ℤ, ∃ c : Rep 1 (Ol p), IsRep (Gal F) c ∧
  ∀ (w : Pl F) (v : UnitarySimilitudeShimura.Over F w), w ∉ UnitaryTraceFormula.ovP F p → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F v.P c (X - C ((SymplecticTransfer.qv w : ℂ) ^ j))
def Twist : Prop := UnitaryTraceFormula.AllL fun F _ _ p _ ι => ∀ (E₀ : Fld) (n : ℕ) (S : Set (Pl F)) (lam : Pl F → Multiset ℂ)
  (y : Pl F → ℂ) (r : Rep n (Ol p)) (c : Rep 1 (Ol p)), UnitaryTraceFormula.AtS ι E₀ S lam r → IsRep (Gal F) c →
  (∀ (w : Pl F) (v : UnitarySimilitudeShimura.Over F w), w ∉ S → UnitarySimilitudeShimura.SplitE E₀ w → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F v.P c (X - C (y w))) →
  ∃ r' : Rep n (Ol p), UnitaryTraceFormula.AtS ι E₀ S (fun w => (lam w).map (· * y w)) r'
def Core : Prop := Div → MultisetEqOfPowerSumsEq → UnitaryTraceFormula.AllL fun F _ _ p _ ι => ∀ (E₀ : Fld) (N : ℕ) (S : Finset (Pl F))
  (a b : Pl F → Multiset ℂ) (z : Pl F → ℂ) (s : Rep 1 (Ol p)), UnitarySimilitudeShimura.Base F E₀ → 0 < N → UnitaryTraceFormula.ovP F p ⊆ S →
  (∀ w ∉ S, (a w).card = N ∧ (b w).card = N ∧ 0 ∉ a w ∧ 0 ∉ b w ∧ ∀ e : ℕ, 0 < e → z w ^ e ≠ 1) →
  IsRep (Gal F) s → (∀ (w : Pl F) (v : UnitarySimilitudeShimura.Over F w), w ∉ S → UnitarySimilitudeShimura.SplitE E₀ w → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F v.P s (X - C (z w))) →
  (∀ i ≤ 2 * N + 1, ∃ R : Rep (2 * N) (Ol p),
    UnitaryTraceFormula.AtS ι E₀ (S : Set (Pl F)) (fun w => a w + (b w).map (· * z w ^ i)) R) →
  ∃ r : Rep N (Ol p), UnitaryTraceFormula.AtS ι E₀ (S : Set (Pl F)) (fun w => (a w).map (· * (SymplecticTransfer.qv w : ℂ) ^ ((N : ℂ) / 2))) r
end WeightedShifting.CyclotomicTwistStatements
end
end
section
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace WeightedShifting.CyclotomicTwistAssembly
open CyclotomicTwistStatements
lemma cpow_mul_zpow_eq {Q : ℂ} (hQ : Q ≠ 0) {x y : ℂ} (m : ℤ) (h : x + m = y) : Q ^ x * Q ^ m = Q ^ y := by
  rw [← Complex.cpow_intCast, ← Complex.cpow_add _ _ hQ, h]
lemma q0 {F : Fld} [NumberField F] (w : Pl F) : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by
  exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ w
lemma zne {F : Fld} [NumberField F] (w : Pl F) {e : ℕ} (he : 0 < e) : ((SymplecticTransfer.qv w : ℂ) ^ (-2 : ℤ)) ^ e ≠ 1 := by
  intro h
  have h1 := congrArg norm h
  have hq := SymplecticTransfer.one_lt_residueCard₇ w
  rw [norm_pow, norm_zpow, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_one] at h1
  have h2 : (SymplecticTransfer.qv w) ^ (-2 : ℤ) < 1 := zpow_lt_one_of_neg₀ hq (by norm_num)
  have h3 : (SymplecticTransfer.qv w ^ (-2 : ℤ)) ^ e < 1 := pow_lt_one₀ (by positivity) h2 he.ne'
  linarith
theorem asm (hc : Cyc) (ht : Twist) (hk : Core) : DivGal := by
  intro hD hP F _ _ p _ ι E₀ N S α β e₀ e₁ hB hN hS hc0 hR
  have hoff : ∀ w, w ∉ (S : Set (Pl F)) → w ∉ UnitaryTraceFormula.ovP F p := fun w hw h => hw (hS h)
  have h1 : ∀ i ≤ 2 * N + 1, ∃ R : Rep (2 * N) (Ol p), UnitaryTraceFormula.AtS ι E₀ (S : Set (Pl F))
      (fun w => (α w).map (· * (SymplecticTransfer.qv w : ℂ) ^ ((e₀ : ℂ) - (N : ℂ) / 2)) +
        ((β w).map (· * (SymplecticTransfer.qv w : ℂ) ^ ((e₁ : ℂ) - (N : ℂ) / 2))).map (· * ((SymplecticTransfer.qv w : ℂ) ^ (-2 : ℤ)) ^ i)) R := by
    intro i hi
    obtain ⟨R, hR'⟩ := hR i hi
    obtain ⟨c, hc1, hc2⟩ := hc F p ι (-(i : ℤ))
    obtain ⟨R', h'⟩ := ht F p ι E₀ (2 * N) S _ (fun w => (SymplecticTransfer.qv w : ℂ) ^ (-(i : ℤ))) R c hR' hc1
      fun w v hw _ => hc2 w v (hoff w hw)
    refine ⟨R', ?_⟩
    convert h' using 1
    funext w
    simp only [Multiset.map_add, Multiset.map_map]
    congr 1 <;> refine Multiset.map_congr rfl fun x _ => ?_ <;> simp only [Function.comp_apply]
    · rw [mul_assoc, cpow_mul_zpow_eq (q0 w) (-(i : ℤ)) (x := ((e₀ + i : ℤ) : ℂ) - (N : ℂ) / 2) (y := (e₀ : ℂ) - (N : ℂ) / 2)
        (by push_cast; ring)]
    · rw [← zpow_natCast, ← zpow_mul, mul_assoc, mul_assoc]
      congr 1
      rw [cpow_mul_zpow_eq (q0 w) (-2 * (i : ℤ)) (x := (e₁ : ℂ) - (N : ℂ) / 2) (y := (e₁ : ℂ) - (N : ℂ) / 2 - 2 * i)
          (by push_cast; ring),
        cpow_mul_zpow_eq (q0 w) (-(i : ℤ)) (x := ((e₁ - i : ℤ) : ℂ) - (N : ℂ) / 2) (y := (e₁ : ℂ) - (N : ℂ) / 2 - 2 * i)
          (by push_cast; ring)]
  obtain ⟨s, hs1, hs2⟩ := hc F p ι (-2)
  have hne : ∀ (w : Pl F) (c : ℂ) (M : Multiset ℂ), 0 ∉ M → 0 ∉ M.map (· * (SymplecticTransfer.qv w : ℂ) ^ c) := by
    intro w c M hM h
    obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 h
    rcases mul_eq_zero.1 e with e | e
    · exact hM (e ▸ hx)
    · exact q0 w ((Complex.cpow_eq_zero_iff _ _).1 e).1
  obtain ⟨r, hr⟩ := hk hD hP F p ι E₀ N S (fun w => (α w).map (· * (SymplecticTransfer.qv w : ℂ) ^ ((e₀ : ℂ) - (N : ℂ) / 2)))
    (fun w => (β w).map (· * (SymplecticTransfer.qv w : ℂ) ^ ((e₁ : ℂ) - (N : ℂ) / 2))) (fun w => (SymplecticTransfer.qv w : ℂ) ^ (-2 : ℤ)) s hB hN hS
    (fun w hw => by
      obtain ⟨a1, a2, a3, a4⟩ := hc0 w hw
      exact ⟨by simp [a1], by simp [a2], hne w _ _ a3, hne w _ _ a4, fun e he => zne w he⟩)
    hs1 (fun w v hw _ => hs2 w v (hoff w hw)) h1
  obtain ⟨c, hc1, hc2⟩ := hc F p ι (-e₀)
  obtain ⟨r', h'⟩ := ht F p ι E₀ N S _ (fun w => (SymplecticTransfer.qv w : ℂ) ^ (-e₀)) r c hr hc1
    fun w v hw _ => hc2 w v (hoff w hw)
  refine ⟨r', ?_⟩
  convert h' using 1
  funext w
  simp only [Multiset.map_map]
  conv_lhs => rw [← Multiset.map_id' (α w)]
  refine Multiset.map_congr rfl fun x _ => ?_
  simp only [Function.comp_apply]
  have e1 : (SymplecticTransfer.qv w : ℂ) ^ ((e₀ : ℂ) - (N : ℂ) / 2) * ((SymplecticTransfer.qv w : ℂ) ^ ((N : ℂ) / 2) * (SymplecticTransfer.qv w : ℂ) ^ (-e₀)) = 1 := by
    rw [← mul_assoc, ← Complex.cpow_add _ _ (q0 w),
      cpow_mul_zpow_eq (q0 w) (-e₀) (x := (e₀ : ℂ) - (N : ℂ) / 2 + (N : ℂ) / 2) (y := 0) (by push_cast; ring), Complex.cpow_zero]
  rw [mul_assoc, mul_assoc, e1, mul_one]
end WeightedShifting.CyclotomicTwistAssembly
end
end
section
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace WeightedShifting.GaloisTwist₂
open CyclotomicTwistStatements
theorem twist : Twist := by
  intro F _ _ p _ ι E₀ n S lam y r c hr hc hF
  obtain ⟨r1, s1, f1⟩ := hr
  let θ : G → (Ol p)ˣ := fun g => Matrix.GeneralLinearGroup.det (c g)
  have θv : ∀ g, ((θ g : Ol p) : Ql p) = (AutomorphyLiftingStatement.gen c g).val 0 0 := fun g => by simp [θ, AutomorphyLiftingStatement.gen]
  have hθ : TensorProductLifting.IsCh (Gal F) θ := by
    refine ⟨fun a ha b hb => ?_, ?_⟩
    · simp only [θ, hc.1 a ha b hb, map_mul]
    · have e : (fun g => ((θ g : Ol p) : Ql p)) = fun g => (AutomorphyLiftingStatement.gen c g).val 0 0 := funext θv
      rw [e]
      exact (continuous_id.matrix_elem 0 0).comp_continuousOn hc.2
  have θ0 : ∀ g, ((θ g : Ol p) : Ql p) ≠ 0 := fun g h => (θ g).ne_zero (Subtype.ext h)
  refine ⟨TensorProductLifting.tw r θ, AutomorphicRepresentationsGL.rep_tw r1 hθ, AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.semisimple_of_scalar_multiple (R := AutomorphyLiftingStatement.gen r)
    (fun g _ => ⟨_, θ0 g, AutomorphicRepresentationsGL.gen_tw r θ g⟩) s1, fun w v hw hs => ?_⟩
  have Fr := f1 w v hw hs
  have Fc := hF w v hw hs
  refine ⟨fun g hg => ?_, fun φ hφ => ?_⟩
  · have a6 : AutomorphyLiftingStatement.gen r g = 1 := by rw [AutomorphyLiftingStatement.gen, Fr.1 g hg, map_one]
    have a7 : θ g = 1 := by simp [θ, Fc.1 g hg]
    refine UnitarySimilitudeShimura.FromSplitPrimes.gen_inj (Units.ext ?_)
    change (AutomorphyLiftingStatement.gen (TensorProductLifting.tw r θ) g).val = _
    rw [AutomorphicRepresentationsGL.gen_tw, a6, a7]
    simp
  · have e6 : (AutomorphyLiftingStatement.gen r φ⁻¹).val.charpoly.map ι.toRingHom =
        AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol ((lam w).map ((SymplecticTransfer.qv w : ℂ) ^ (((n : ℂ) - 1) / 2) * ·)) := by
      rw [Fr.2 φ hφ]; exact UnitaryTraceFormula.HeckePolynomialLimits.HP_map _ _ _
    have hz : ι ((θ φ⁻¹ : Ol p) : Ql p) = y w := by rw [θv]; exact UnitaryTraceFormula.HeckePolynomialLimits.character_inv_frobenius_eq ι Fc hφ
    rw [AutomorphicRepresentationsGL.gen_tw, UnitaryTraceFormula.HeckePolynomialLimits.charpoly_smul_map_eq ι e6, hz, UnitaryTraceFormula.HeckePolynomialLimits.HP_map]
    change AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol _ = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol _
    congr 1
    simp only [Multiset.map_map, Function.comp_def]
    refine Multiset.map_congr rfl fun a _ => ?_
    ring
end WeightedShifting.GaloisTwist₂
end
end
section
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace WeightedShifting.InverseCyclotomicCharacter
open CyclotomicTwistStatements
lemma epsInv {l : ℕ} [Fact l.Prime] (g : G) : eps l g⁻¹ = (eps l g)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← LocalLiftingRing.B.eps_mul, inv_mul_cancel]
  exact GaloisComparison.eps_one l
theorem cyc : Cyc := by
  intro F _ _ p _ ι j
  refine ⟨AutomorphicRepresentationsGL.LB.cyclotomicPowRep p (-j), WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 (WeilDeligneTheory.A.isWeilCharacter_zpow WeilDeligneTheory.A.isWeilCharacter_integralCyclotomicCharacter (-j)), fun w v hw => ?_⟩
  have hl : (p : Zb) ∉ v.P := fun h => hw (by
    show (p : 𝓞 F) ∈ w.asIdeal
    rw [v.ov, Ideal.mem_comap, map_natCast]; exact h)
  refine ⟨fun g hg => UnitarySimilitudeShimura.FromSplitPrimes.gen_inj (Units.ext ?_), fun φ hφ => ?_⟩
  · ext i k
    change (AutomorphyLiftingStatement.gen (AutomorphicRepresentationsGL.LB.cyclotomicPowRep p (-j)) g).val i k = _
    rw [AutomorphicRepresentationsGL.LB.cyclotomicPowRep_val, LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia v.max hl hg.1]
    simp [Subsingleton.elim i k]
  · have e1 : (AutomorphyLiftingStatement.gen (AutomorphicRepresentationsGL.LB.cyclotomicPowRep p (-j)) φ⁻¹).val 0 0 = ((GaloisComparison.qq F v.P : ℕ) : Ql p) ^ j := by
      rw [AutomorphicRepresentationsGL.LB.cyclotomicPowRep_val, epsInv, LocalLiftingRing.B.eps_frob v.max hl hφ, inv_zpow', neg_neg]
    have e2 : (GaloisComparison.qq F v.P : ℂ) = (SymplecticTransfer.qv w : ℂ) := by
      rw [SymplecticTransfer.residueCard_eq_card_quotient₂]
      simp only [GaloisComparison.qq, Complex.ofReal_natCast]
      rw [v.ov]
    rw [UnitaryTraceFormula.HeckePolynomialLimits.charpoly_fin_one₂, Polynomial.map_sub, map_X, map_C, e1]
    simp only [RingEquiv.toRingHom_eq_coe, map_zpow₀, map_natCast, e2]
end WeightedShifting.InverseCyclotomicCharacter
end
end
section
namespace WeightedShifting
theorem divGal_holds (hk : CyclotomicTwistStatements.Core) : DivGal :=
  CyclotomicTwistAssembly.asm InverseCyclotomicCharacter.cyc GaloisTwist₂.twist hk
end WeightedShifting
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ResidueCardCoefficient
variable {F : Fld} [NumberField F]
theorem not_dvd {p : ℕ} (hp : p.Prime) (w : Pl F) (hw : (p : 𝓞 F) ∉ w.asIdeal) : ¬ p ∣ Ideal.absNorm w.asIdeal := by
  intro hd
  have : Fact p.Prime := ⟨hp⟩
  have : w.asIdeal.IsMaximal := w.isMaximal
  let _ : Field (𝓞 F ⧸ w.asIdeal) := Ideal.Quotient.field _
  have hc : p ∣ Nat.card (𝓞 F ⧸ w.asIdeal) := by
    rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hd
  have : Finite (𝓞 F ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hc
  have h1 : (p : 𝓞 F ⧸ w.asIdeal) * x = 0 := by rw [← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
  have h2 : x ≠ 0 := by rintro rfl; rw [addOrderOf_zero] at hx; exact hp.one_lt.ne hx
  have h3 : (p : 𝓞 F ⧸ w.asIdeal) = 0 := (mul_eq_zero.1 h1).resolve_right h2
  apply hw
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simpa using h3
theorem val_normUnit_eq_absNorm {p : ℕ} [Fact p.Prime] [IsCMField F] (w : Pl F) (hw : w ∉ UnitaryTraceFormula.ovP F p) :
    ((qu p w : (Ol p)ˣ) : Ol p) = ((Ideal.absNorm w.asIdeal : ℕ) : Ol p) := by
  have hu := TameTaylorWilesSystems.A2.isUnit_natCast_of_not_dvd₂ (l := p) (not_dvd (Fact.out) w hw)
  unfold qu
  rw [dif_pos hu]
  rfl
end ResidueCardCoefficient
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
section glG
variable {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
def stdSub (K : Type) [Field K] (n d : ℕ) : Submodule K (Fin n → K) where
  carrier := {v | ∀ j : Fin n, d ≤ j.val → v j = 0}
  add_mem' ha hb j hj := by simp [ha j hj, hb j hj]
  zero_mem' j _ := rfl
  smul_mem' c v hv j hj := by simp [hv j hj]
def FlagSt0 : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (n s : ℕ) (S : Finset (Pl F)) (V : Fin s → Submodule F (Fin n → F)),
  StrictMono V → ∃ g : GLq F n, g ∈ cong n S (fun _ => 0) ∧
    ∀ i, V i = (stdSub F n (Module.finrank F (V i))).map (Matrix.toLin' g.val)
def ConjugationCohomologyEquiv : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Finset (Pl F))
  (a : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) (Γ : Subgroup (GLq F n)) (g : GLq F n) (k q : ℕ),
  Nonempty (HeckeCohomologyGL p a (Γ.map (MulAut.conj g).toMonoidHom) k q ≃ₗ[HeckeRingGLAwayS p n S] HeckeCohomologyGL p a Γ k q)
def GlobalSatakeParabolic : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (a b : ℕ) (S : Finset (Pl F))
  (A : (hyperspecialAwayLevel p (a + b) S).Act (HeckeRingGLAwayS p (a + b) S)) (B : (Level.triv (Ol p) ((hyperspecialAwayLevel p a S).K.prod (hyperspecialAwayLevel p b S).K)).Act (LeviHeckeRing p a b S))
  (pj : AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a →* GLa F a × GLa F b), UnitaryTraceFormula.ovP F p ⊆ S → AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b pj → IsSphG p A →
  (∀ x : IxG a S, B.op (X (Sum.inl x)) - MonoidAlgebra.mapDomain (MonoidHom.inl _ _) (dbl (Ol p) (localToAdelicGL x.1.1)
    (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin a)) (if x.2.2 then UnitaryTraceFormula.tk x.1.1 a x.2.1 else (UnitaryTraceFormula.tk x.1.1 a x.2.1)⁻¹)) ∈
      (Level.triv (Ol p) ((hyperspecialAwayLevel p a S).K.prod (hyperspecialAwayLevel p b S).K)).ideal) →
  (∀ x : IxG b S, B.op (X (Sum.inr x)) - MonoidAlgebra.mapDomain (MonoidHom.inr _ _) (dbl (Ol p) (localToAdelicGL x.1.1)
    (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin b)) (if x.2.2 then UnitaryTraceFormula.tk x.1.1 b x.2.1 else (UnitaryTraceFormula.tk x.1.1 b x.2.1)⁻¹)) ∈
      (Level.triv (Ol p) ((hyperspecialAwayLevel p a S).K.prod (hyperspecialAwayLevel p b S).K)).ideal) →
  ((hyperspecialAwayLevel p (a + b) S).K.comap (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a).subtype).map pj = (hyperspecialAwayLevel p a S).K.prod (hyperspecialAwayLevel p b S).K ∧
  ∃ o : HeckeRingGLAwayS p (a + b) S → MonoidAlgebra (Ol p) (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a),
    (∀ t, A.op t - MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a).subtype (o t) ∈ (hyperspecialAwayLevel p (a + b) S).ideal) ∧
    ∀ t, B.op (parabolicSatake p a b S t) - MonoidAlgebra.mapDomain pj (o t) ∈
      (Level.triv (Ol p) ((hyperspecialAwayLevel p a S).K.prod (hyperspecialAwayLevel p b S).K)).ideal
end glG
section unit
variable [Rank] {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
def hyperspecialUnitaryLevel (S : Finset (Pl F)) : Level (Ol p) (UUa F) :=
  Level.triv _ (unitaryProductLevel₂ fun w => if w ∈ S then ⊤ else SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))
def IsSphU {S : Finset (Pl F)} (a : (hyperspecialUnitaryLevel p S).Act (HeckeRingUnitaryAwayS p (2 * Rank.r) S)) : Prop :=
  ∀ x : UnitaryTraceFormula.Ix (2 * Rank.r) S, ∃ j, IsLocalUnitaryEmbedding x.1.1 j ∧
    a.op (X x) - dbl (Ol p) j (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk x.1.1 (2 * Rank.r) x.2) ∈ (hyperspecialUnitaryLevel p S).ideal
def unitaryCongruenceSubgroup (S : Finset (Pl F)) (J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) : Subgroup (UUq F) :=
  ⨅ w ∈ S, (J w).comap ((unitaryLocalComponent w).comp (rationalToAdelicUnitary₂ F))
def IsSiegelProjection {A : Type} [CommRing A] [StarRing A] (pr : siegel A →* GL (Fin Rank.r) A) : Prop :=
  ∀ g i j, (pr g).val i j = UnitaryLift.mat g.1 (.inl i) (.inl j)
end unit
def ActExU : Prop := ∀ [Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (S : Finset (Pl F)),
  (∀ w ∈ S, cP w ∈ S) → ∃ a : (hyperspecialUnitaryLevel p S).Act (HeckeRingUnitaryAwayS p (2 * Rank.r) S), IsSphU p a
def SiegelProjectionExists : Prop := ∀ [Rank] (A : Type) [CommRing A] [StarRing A], ∃ pr : siegel A →* GL (Fin Rank.r) A, IsSiegelProjection pr
def GlobalSatakeSiegel : Prop := ∀ [Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (S : Finset (Pl F))
  (A : (hyperspecialUnitaryLevel p S).Act (HeckeRingUnitaryAwayS p (2 * Rank.r) S)) (B : (hyperspecialAwayLevel p Rank.r S).Act (HeckeRingGLAwayS p Rank.r S)) (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r),
  UnitaryLift.Unr F → (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → IsSphU p A → IsSphG p B → IsSiegelProjection pr →
  ((hyperspecialUnitaryLevel p S).K.comap (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype).map pr = (hyperspecialAwayLevel p Rank.r S).K ∧
  ∃ o : HeckeRingUnitaryAwayS p (2 * Rank.r) S → MonoidAlgebra (Ol p) (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)),
    (∀ t, A.op t - MonoidAlgebra.mapDomain (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype (o t) ∈ (hyperspecialUnitaryLevel p S).ideal) ∧
    ∀ t, B.op (siegelSatake p Rank.r S 0 t) - MonoidAlgebra.mapDomain pr (o t) ∈ (hyperspecialAwayLevel p Rank.r S).ideal
def SiegDat : Prop := ∀ [Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (k : ℕ) (S : Finset (Pl F))
  (w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) (lam : J w₀ →* Multiplicative (ZMod (p ^ k)))
  (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r),
  0 < k → UnitaryLift.Unr F → (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → w₀ ∈ UnitaryTraceFormula.ovP F p →
  AutomorphicCohomology.IsCuspidalType (w := w₀) (n := Rank.r) p k (m w₀) (J w₀) lam X → J (cP w₀) = SymplecticTransfer.IntegralGLSubgroup (cP w₀) (Fin (2 * Rank.r)) → m (cP w₀) ≤ m w₀ →
  (∀ w ∈ S, w ≠ w₀ → w ≠ cP w₀ → J w = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) (m w)) →
  (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) → IsSiegelProjection pr → IsSiegelProjection prq →
  ∃ (R : ℕ) (hR : 0 < R) (ιP : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (ΓM : Subgroup (GLq F Rank.r))
    (π : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) →* ΓM) (y : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) → Fin R → ZMod (p ^ k)),
    R = Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F) ∧
    (∀ γ, (ιP γ).1 = rationalToAdelicUnitary₂ F γ.1) ∧ (∀ γ, (π γ).1 = prq ⟨γ.1, γ.2.2⟩) ∧
    (∀ g h, y (g * h) = y g + y h) ∧
    (∀ γ, ∃ h : unitaryLocalComponent w₀ (rationalToAdelicUnitary₂ F γ.1) ∈ J w₀, y γ ⟨0, hR⟩ = Multiplicative.toAdd (lam ⟨_, h⟩)) ∧
    ParabolicLeviDatum ιP ((rationalToAdelicGL₅ F Rank.r).comp ΓM.subtype) π pr ((hyperspecialUnitaryLevel p S).K.comap (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype) p y ∧
    ΓM ≤ cong Rank.r S m ∧ (∀ g ∈ cong Rank.r S m, ∀ γ ∈ ΓM, g * γ * g⁻¹ ∈ ΓM) ∧ ∃ m' : Pl F → ℕ, cong Rank.r S m' ≤ ΓM
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace WeightedShifting
namespace UpperTriangularCorrection
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}

theorem integralGL_le_km_zero : SymplecticTransfer.IntegralGLSubgroup v (Fin n) ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v n 0 := by
  refine (Subgroup.closure_le _).2 fun g hg => Subgroup.subset_closure ⟨Subgroup.subset_closure hg, fun i j => ?_⟩
  rw [pow_zero, Matrix.sub_apply, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hg.1 i j) ?_)
  rw [norm_neg, Matrix.one_apply]; split_ifs <;> simp

theorem blockTriangular_of_unitriangular {u : GL (Fin n) (Fv F v)} (hu : SymplecticTransfer.UniT u) : u.val.BlockTriangular id := by
  intro i j hij
  rw [hu i j hij.le]; exact Matrix.one_apply_ne (ne_of_gt hij)

theorem int_one_add {X : Matrix (Fin n) (Fin n) (Fv F v)} (hX : ∀ i j, ‖X i j‖ ≤ 1 / 2) : SymplecticTransfer.IsIntegralMatrix₃ v (1 + X) := by
  intro i j
  rw [Matrix.add_apply]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((hX i j).trans (by norm_num)))
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem norm_one_add {x : Fv F v} (hx : ‖x‖ ≤ 1 / 2) : ‖1 + x‖ = 1 := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; linarith), norm_one]
  exact max_eq_left (by linarith)

theorem exists_upperTriangular_local_correction (h : GL (Fin n) (Fv F v)) : ∃ C : GL (Fin n) (Fv F v), C.val.BlockTriangular id ∧ ∃ ε > (0 : ℝ),
    ∀ Q : Matrix (Fin n) (Fin n) (Fv F v), Q.BlockTriangular id → (∀ i j, ‖Q i j - C.val i j‖ ≤ ε) →
      SymplecticTransfer.IsIntegralMatrix₃ v (h.val * Q) ∧ ‖(h.val * Q).det‖ = 1 := by
  obtain ⟨u, μ, k, hk, hu, e⟩ := SymplecticTransfer.iwasawa_GL (v := v) h⁻¹
  set C := u * SymplecticTransfer.tμ n v μ with hCdef
  have hC : C.val.BlockTriangular id := by
    show (u.val * (SymplecticTransfer.tμ n v μ).val).BlockTriangular id
    exact (blockTriangular_of_unitriangular hu).mul (Matrix.blockTriangular_diagonal _)
  set B := AdelicSymplecticBasics.matrixEntrySupNorm (C⁻¹).val
  have hB : 0 ≤ B := SymplecticTransfer.mnorm_nonneg' _
  refine ⟨C, hC, 1 / (2 * (B + 1)), by positivity, fun Q hQ hQC => ?_⟩
  have hh : h = k⁻¹ * C⁻¹ := by rw [← _root_.mul_inv_rev, hCdef, ← e, inv_inv]
  set X := (C⁻¹).val * (Q - C.val) with hXdef
  have hX : ∀ i j, ‖X i j‖ ≤ 1 / 2 := by
    have h1 : AdelicSymplecticBasics.matrixEntrySupNorm (Q - C.val) ≤ 1 / (2 * (B + 1)) :=
      (SymplecticTransfer.mnorm_le_iff (by positivity)).2 fun i j => by rw [Matrix.sub_apply]; exact hQC i j
    have h2 := SymplecticTransfer.mnorm_mul_le_nonarchimedean (C⁻¹).val (Q - C.val)
    have h3 : B * (1 / (2 * (B + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h4 : AdelicSymplecticBasics.matrixEntrySupNorm X ≤ 1 / 2 := h2.trans ((mul_le_mul_of_nonneg_left h1 hB).trans h3)
    exact fun i j => (SymplecticTransfer.le_mnorm X i j).trans h4
  have hY : (C⁻¹).val * Q = 1 + X := by
    rw [hXdef, Matrix.mul_sub, Units.inv_mul]; abel
  have hYu : ((C⁻¹).val * Q).BlockTriangular id := by
    have : (C⁻¹).val.BlockTriangular id := by
      rw [Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular hC
    exact this.mul hQ
  have hk' : k⁻¹ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := inv_mem hk
  have hval : h.val * Q = (k⁻¹).val * ((C⁻¹).val * Q) := by rw [hh, Units.val_mul, Matrix.mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [hval, hY]; exact (SymplecticTransfer.mem_integralGLSubgroup.1 hk').1.mul (int_one_add hX)
  · rw [hval, Matrix.det_mul, norm_mul, (SymplecticTransfer.mem_integralGL_iff_norm_det.1 hk').2, one_mul, Matrix.det_of_upperTriangular hYu, norm_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [hY, Matrix.add_apply, Matrix.one_apply_eq]; exact norm_one_add (hX i i)

end UpperTriangularCorrection
end WeightedShifting
end
end
section
open NumberField
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace LeftTranslationConjugation
variable {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Finset (AdelicSymplecticBasics.Pl F)}

def lt (a : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) (k : ℕ) (x : GLa F n) :
    ArithmeticGroupCohomology.Fn a (Ok p k) →ₗ[HeckeRingGLAwayS p n S] ArithmeticGroupCohomology.Fn a (Ok p k) :=
  ArithmeticGroupCohomology.Fn.rho a (Ok p k) (MonoidHom.id (GLa F n)) x

theorem lt_val (a : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) (k : ℕ) (x y : GLa F n) (f : ArithmeticGroupCohomology.Fn a (Ok p k)) :
    (lt a k x f).val y = f.val (x⁻¹ * y) := rfl

def ltE (a : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) (k : ℕ) (G : GLa F n) :
    ArithmeticGroupCohomology.Fn a (Ok p k) ≃ₗ[HeckeRingGLAwayS p n S] ArithmeticGroupCohomology.Fn a (Ok p k) :=
  LinearEquiv.ofLinear (lt a k G⁻¹) (lt a k G)
    (LinearMap.ext fun f => ArithmeticGroupCohomology.Fn.ext fun y => by simp only [LinearMap.comp_apply, lt_val, LinearMap.id_apply]; simp [mul_assoc])
    (LinearMap.ext fun f => ArithmeticGroupCohomology.Fn.ext fun y => by simp only [LinearMap.comp_apply, lt_val, LinearMap.id_apply]; simp [mul_assoc])

theorem leftTranslationEquiv_val (a : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) (k : ℕ) (G y : GLa F n) (f : ArithmeticGroupCohomology.Fn a (Ok p k)) :
    (ltE a k G f).val y = f.val (G * y) := by
  show f.val (G⁻¹⁻¹ * y) = _; rw [inv_inv]

theorem main : ConjugationCohomologyEquiv := by
  intro F _ _ p _ n S a Γ g k q
  set e : Γ.map (MulAut.conj g).toMonoidHom ≃* Γ := ((MulAut.conj g).subgroupMap Γ).symm
  have he : ∀ γ : Γ.map (MulAut.conj g).toMonoidHom, (e γ).1 = g⁻¹ * γ.1 * g := by
    intro γ
    have h1 : (MulAut.conj g) (e γ).1 = γ.1 :=
      (MulEquiv.coe_subgroupMap_apply _ _ _).symm.trans (congrArg Subtype.val (MulEquiv.apply_symm_apply _ γ))
    rw [← h1]; simp [mul_assoc]
  refine ⟨(groupCohomology.mapIso e (ltE a k (rationalToAdelicGL₅ F n g)) ?_ q).toLinearEquiv⟩
  intro γ
  refine LinearMap.ext fun (f : ArithmeticGroupCohomology.Fn a (Ok p k)) => ArithmeticGroupCohomology.Fn.ext (T := HeckeRingGLAwayS p n S) (a := a) (N := Ok p k) fun y => ?_
  show (1 : Representation (AutomorphyLiftingStatement.Ol p) _ (Ok p k)) γ (f.val ((rationalToAdelicGL₅ F n γ.1)⁻¹ * (rationalToAdelicGL₅ F n g * y))) =
    (1 : Representation (AutomorphyLiftingStatement.Ol p) _ (Ok p k)) (e γ) (f.val (rationalToAdelicGL₅ F n g * ((rationalToAdelicGL₅ F n (e γ).1)⁻¹ * y)))
  rw [he]
  simp only [MonoidHom.one_apply, Module.End.one_apply, map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc,
    mul_inv_cancel_left]
end LeftTranslationConjugation
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions
noncomputable section
namespace WeightedShifting
namespace SubspaceStabiliserConj
variable {F : Type} [Field F] [NumberField F]

theorem km_zero_le_integralGL {w : Pl F} {N : ℕ} : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N 0 ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin N) :=
  (Subgroup.closure_le _).2 fun _ hg => hg.1

theorem conj_mem_principalCongruence_of_level_zero {w : Pl F} {N m : ℕ} {k x : GL (Fin N) (Fv F w)} (hk : k ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N 0) (hx : x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m) :
    k * x * k⁻¹ ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m := by
  have hkK : k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N) := km_zero_le_integralGL hk
  have h1 : AdelicSymplecticBasics.matrixEntrySupNorm k.val ≤ 1 := SymplecticTransfer.integralMatrix_iff_mnorm_le_one.1 (SymplecticTransfer.mem_integralGLSubgroup.1 hkK).1
  have h2 : AdelicSymplecticBasics.matrixEntrySupNorm (k⁻¹).val ≤ 1 := SymplecticTransfer.integralMatrix_iff_mnorm_le_one.1 (SymplecticTransfer.mem_integralGLSubgroup.1 hkK).2
  have hr : (0 : ℝ) ≤ (SymplecticTransfer.qv w)⁻¹ ^ m := by unfold SymplecticTransfer.qv; positivity
  have hmap : (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m).map (MulAut.conj k).toMonoidHom ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m := by
    rw [UnitaryTraceFormula.PrincipalCongruenceSubgroup₆, MonoidHom.map_closure]
    refine Subgroup.closure_mono ?_
    rintro _ ⟨g, ⟨hgK, hg⟩, rfl⟩
    refine ⟨?_, fun i j => ?_⟩
    · show k * g * k⁻¹ ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N)
      exact mul_mem (mul_mem hkK hgK) (inv_mem hkK)
    · show ‖((k * g * k⁻¹ : GL (Fin N) (Fv F w)).val - 1) i j‖ ≤ _
      have e : (k * g * k⁻¹ : GL (Fin N) (Fv F w)).val - 1 = k.val * (g.val - 1) * (k⁻¹).val := by
        rw [Units.val_mul, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.mul_inv]
      rw [e]
      have hg' : AdelicSymplecticBasics.matrixEntrySupNorm (g.val - 1) ≤ (SymplecticTransfer.qv w)⁻¹ ^ m := (SymplecticTransfer.mnorm_le_iff hr).2 hg
      refine (SymplecticTransfer.le_mnorm _ i j).trans ?_
      refine (SymplecticTransfer.mnorm_mul_le_nonarchimedean _ _).trans ?_
      have h3 := SymplecticTransfer.mnorm_mul_le_nonarchimedean k.val (g.val - 1)
      have h4 := SymplecticTransfer.mnorm_nonneg' (g.val - 1)
      have h5 := SymplecticTransfer.mnorm_nonneg' k.val
      have h6 := SymplecticTransfer.mnorm_nonneg' (k⁻¹).val
      calc AdelicSymplecticBasics.matrixEntrySupNorm (k.val * (g.val - 1)) * AdelicSymplecticBasics.matrixEntrySupNorm (k⁻¹).val
          ≤ (AdelicSymplecticBasics.matrixEntrySupNorm k.val * AdelicSymplecticBasics.matrixEntrySupNorm (g.val - 1)) * 1 :=
            mul_le_mul h3 h2 h6 (mul_nonneg h5 h4)
        _ ≤ (1 * (SymplecticTransfer.qv w)⁻¹ ^ m) * 1 := by gcongr
        _ = _ := by ring
  exact hmap ⟨x, hx, rfl⟩

theorem cong_conj {E : Fld} [NumberField E] {n : ℕ} {S : Finset (Pl E)} {m : Pl E → ℕ} {g x : GL (Fin n) E}
    (hg : g ∈ cong n S (fun _ => 0)) (hx : x ∈ cong n S m) : g * x * g⁻¹ ∈ cong n S m := by
  simp only [cong, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.comp_apply, map_mul, map_inv] at hg hx ⊢
  exact fun w hw => conj_mem_principalCongruence_of_level_zero (hg w hw) (hx w hw)

section lin
variable {K : Type} [Field K] {n : ℕ}

theorem blockTriangular_iff_mulVec_mem_stdSub (M : Matrix (Fin n) (Fin n) K) (j : ℕ) :
    M.BlockTriangular (fun x => decide (j ≤ x.val)) ↔ ∀ v ∈ stdSub K n j, M *ᵥ v ∈ stdSub K n j := by
  constructor
  · intro hM v hv i hi
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : j ≤ l.val
    · rw [hv l hl, mul_zero]
    · rw [hM (show decide (j ≤ l.val) < decide (j ≤ i.val) by simp [hl, hi]), zero_mul]
  · intro hP i l hil
    simp only at hil
    have h1 : ¬ j ≤ l.val := fun h => by
      rw [decide_eq_true h] at hil
      cases hd : decide (j ≤ i.val) <;> rw [hd] at hil <;> exact absurd hil (by decide)
    have h2 : j ≤ i.val := by
      by_contra h
      rw [decide_eq_false h] at hil
      cases hd : decide (j ≤ l.val) <;> rw [hd] at hil <;> exact absurd hil (by decide)
    have hs : (Pi.single l (1 : K) : Fin n → K) ∈ stdSub K n j := by
      intro x hx
      have : x ≠ l := fun e => h1 (e ▸ hx)
      simp [this]
    have := hP _ hs i h2
    rwa [Matrix.mulVec_single_one] at this

theorem mem_parabolic_iff_mulVec_mem_stdSub (y : GL (Fin n) K) (j : ℕ) :
    y ∈ AutomorphicCohomology.parJ K n j ↔ ∀ v, y.val *ᵥ v ∈ stdSub K n j ↔ v ∈ stdSub K n j := by
  show (y.val.BlockTriangular _ ∧ (y⁻¹).val.BlockTriangular _) ↔ _
  rw [blockTriangular_iff_mulVec_mem_stdSub, blockTriangular_iff_mulVec_mem_stdSub]
  constructor
  · rintro ⟨h1, h2⟩ v
    refine ⟨fun h => ?_, h1 v⟩
    have := h2 _ h
    rwa [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at this
  · intro h
    refine ⟨fun v hv => (h v).2 hv, fun v hv => (h _).1 ?_⟩
    rwa [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

theorem mem_map_iff (U : Submodule K (Fin n → K)) (g : GL (Fin n) K) (v : Fin n → K) :
    v ∈ U.map (Matrix.toLin' g.val) ↔ (g⁻¹).val *ᵥ v ∈ U := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    rwa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  · intro h
    refine ⟨_, h, ?_⟩
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

theorem stab_conj (U : Submodule K (Fin n → K)) (g x : GL (Fin n) K) :
    (∀ v, x.val *ᵥ v ∈ U.map (Matrix.toLin' g.val) ↔ v ∈ U.map (Matrix.toLin' g.val)) ↔
      ∀ u, (g⁻¹ * x * g).val *ᵥ u ∈ U ↔ u ∈ U := by
  simp only [mem_map_iff]
  have e1 : ∀ u, (g⁻¹).val *ᵥ (x.val *ᵥ (g.val *ᵥ u)) = (g⁻¹ * x * g).val *ᵥ u := fun u => by
    simp only [Units.val_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have e2 : ∀ u, (g⁻¹).val *ᵥ (g.val *ᵥ u) = u := fun u => by
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  have e3 : ∀ v, g.val *ᵥ ((g⁻¹).val *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  constructor
  · intro h u
    have := h (g.val *ᵥ u)
    rwa [e1, e2] at this
  · intro h v
    have := h ((g⁻¹).val *ᵥ v)
    rwa [← e1, e3] at this

end lin
end SubspaceStabiliserConj
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions
noncomputable section
namespace WeightedShifting
namespace FlagAnnihilatorTransport

theorem flag_g (h0 : FlagSt0) (F : Fld) [NumberField F] [IsCMField F] (n : ℕ) (S : Finset (Pl F))
    (Fl : Finset (Submodule F (Fin n → F))) (hch : ∀ W ∈ Fl, ∀ W' ∈ Fl, W ≤ W' ∨ W' ≤ W) :
    ∃ g ∈ cong n S (fun _ => 0), ∀ W ∈ Fl, W = (stdSub F n (Module.finrank F W)).map (Matrix.toLin' g.val) := by
  classical
  set σ := Fl.image (fun W : Submodule F (Fin n → F) => Module.finrank F W)
  have hinj : ∀ W ∈ Fl, ∀ W' ∈ Fl, Module.finrank F W = Module.finrank F W' → W = W' := by
    intro W hW W' hW' e
    rcases hch W hW W' hW' with h | h
    · exact Submodule.eq_of_le_of_finrank_eq h e
    · exact (Submodule.eq_of_le_of_finrank_eq h e.symm).symm
  have hex : ∀ i : Fin σ.card, ∃ W ∈ Fl, Module.finrank F W = σ.orderEmbOfFin rfl i := fun i => by
    obtain ⟨W, hW, e⟩ := Finset.mem_image.1 (Finset.orderEmbOfFin_mem σ rfl i)
    exact ⟨W, hW, e⟩
  choose V hVF hVr using hex
  have hV : StrictMono V := by
    intro i j hij
    have hlt : Module.finrank F (V i) < Module.finrank F (V j) := by
      rw [hVr, hVr]; exact (σ.orderEmbOfFin rfl).strictMono hij
    rcases hch _ (hVF i) _ (hVF j) with h | h
    · exact lt_of_le_of_ne h (fun e => by rw [e] at hlt; exact lt_irrefl _ hlt)
    · exact absurd (Submodule.finrank_mono h) (not_le.2 hlt)
  obtain ⟨g, hg, hgV⟩ := h0 F n σ.card S V hV
  refine ⟨g, hg, fun W hW => ?_⟩
  have hσ : Module.finrank F W ∈ Set.range (σ.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem (fun W : Submodule F (Fin n → F) => Module.finrank F W) hW)
  obtain ⟨i, hi⟩ := hσ
  have : V i = W := hinj _ (hVF i) _ hW (by rw [hVr, hi])
  rw [← this]; exact hgV i

def nestedSubgroupConjEquiv {G : Type} [Group G] {Γ : Subgroup G} {Γ' : Subgroup Γ} (N : Subgroup Γ') (P : Subgroup G) (g : G)
    (h1 : ∀ x : N, g⁻¹ * x.1.1.1 * g ∈ P) (h2a : ∀ y : P, g * y.1 * g⁻¹ ∈ Γ)
    (h2b : ∀ y : P, (⟨_, h2a y⟩ : Γ) ∈ Γ') (h2c : ∀ y : P, (⟨⟨_, h2a y⟩, h2b y⟩ : Γ') ∈ N) : N ≃* P where
  toFun x := ⟨g⁻¹ * x.1.1.1 * g, h1 x⟩
  invFun y := ⟨⟨⟨g * y.1 * g⁻¹, h2a y⟩, h2b y⟩, h2c y⟩
  left_inv x := Subtype.ext (Subtype.ext (Subtype.ext (by simp only; group)))
  right_inv y := Subtype.ext (by simp only; group)
  map_mul' x y := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

theorem nestedSubgroupConjEquiv_val {G : Type} [Group G] {Γ : Subgroup G} {Γ' : Subgroup Γ} (N : Subgroup Γ') (P : Subgroup G) (g : G)
    (h1 : ∀ x : N, g⁻¹ * x.1.1.1 * g ∈ P) (h2a : ∀ y : P, g * y.1 * g⁻¹ ∈ Γ)
    (h2b : ∀ y : P, (⟨_, h2a y⟩ : Γ) ∈ Γ') (h2c : ∀ y : P, (⟨⟨_, h2a y⟩, h2b y⟩ : Γ') ∈ N) (x : N) :
    (nestedSubgroupConjEquiv N P g h1 h2a h2b h2c x).1 = g⁻¹ * x.1.1.1 * g := rfl

theorem kills_of_equiv {T X Y : Type} [CommRing T] [AddCommGroup X] [Module T X] [AddCommGroup Y] [Module T Y]
    (L : X ≃ₗ[T] Y) {I : Ideal T} (h : Kills I Y) : Kills I X := fun t ht x =>
  L.injective (by rw [L.map_smul, h t ht (L x), L.map_zero])

theorem main (h0 : FlagSt0) (hN : HochschildSerreIdealPower) : FlagStd := by
  intro F _ _ p _ n S m' Γ a k q Fl hsph hle hle0 hne hprop hch
  classical
  obtain ⟨g, hg, hgW⟩ := flag_g h0 F n S Fl hch
  refine ⟨Fl.image (fun W : Submodule F (Fin n → F) => Module.finrank F W), hne.image _, fun j hj => ?_, fun I hI => ?_⟩
  · obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 hj
    refine ⟨Nat.pos_of_ne_zero fun h => (hprop W hW).2 (Submodule.finrank_eq_zero.1 h), ?_⟩
    have := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.2 (hprop W hW).1)
    rwa [finrank_top, Module.finrank_fin_fun] at this
  set σ := Fl.image (fun W : Submodule F (Fin n → F) => Module.finrank F W) with hσ
  set Γ' := IntegralDuality.subspaceFamilyStabilizer ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype) ↑Fl with hΓ'
  set N : Subgroup Γ' := (cong n S m').comap (Γ.subtype.comp Γ'.subtype) with hNdef
  set P := cong n S m' ⊓ AutomorphicCohomology.standardParabolic F n σ with hP
  haveI hNn : N.Normal := ⟨fun x hx γ => SubspaceStabiliserConj.cong_conj (hle0 γ.1.2) hx⟩
  have hstab : ∀ x : GL (Fin n) F, (∀ W ∈ Fl, ∀ v, x.val *ᵥ v ∈ W ↔ v ∈ W) ↔ g⁻¹ * x * g ∈ AutomorphicCohomology.standardParabolic F n σ := by
    intro x
    simp only [hσ, AutomorphicCohomology.standardParabolic, Subgroup.mem_iInf, Finset.mem_image, forall_exists_index, and_imp]
    constructor
    · rintro h j W hW rfl
      refine (SubspaceStabiliserConj.mem_parabolic_iff_mulVec_mem_stdSub _ _).2 ((SubspaceStabiliserConj.stab_conj _ g x).1 ?_)
      rw [← hgW W hW]; exact h W hW
    · intro h W hW v
      have := (SubspaceStabiliserConj.stab_conj _ g x).2 ((SubspaceStabiliserConj.mem_parabolic_iff_mulVec_mem_stdSub _ _).1 (h _ W hW rfl))
      rw [← hgW W hW] at this; exact this v
  have h1 : ∀ x : N, g⁻¹ * x.1.1.1 * g ∈ P := fun x => by
    refine ⟨?_, (hstab _).1 fun W hW v => x.1.2 W hW v⟩
    have := SubspaceStabiliserConj.cong_conj (inv_mem hg) x.2
    rwa [inv_inv] at this
  have h2a : ∀ y : P, g * y.1 * g⁻¹ ∈ Γ := fun y => hle (SubspaceStabiliserConj.cong_conj hg y.2.1)
  have h2b : ∀ y : P, (⟨_, h2a y⟩ : Γ) ∈ Γ' := fun y W hW v => by
    have := (hstab (g * y.1 * g⁻¹)).2 (by rw [show g⁻¹ * (g * y.1 * g⁻¹) * g = y.1 by group]; exact y.2.2)
    exact this W hW v
  have h2c : ∀ y : P, (⟨⟨_, h2a y⟩, h2b y⟩ : Γ') ∈ N := fun y => SubspaceStabiliserConj.cong_conj hg y.2.1
  refine hN (HeckeRingGLAwayS p n S) Γ' N _ I q (fun b hb => ?_)
  refine kills_of_equiv (groupCohomology.mapIso
    (A := AutomorphicCohomology.coefficientModule a (1 : Representation (AutomorphyLiftingStatement.Ol p) P (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp P.subtype))
    (nestedSubgroupConjEquiv N P g h1 h2a h2b h2c) (LeftTranslationConjugation.ltE a k (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n g)) ?_ b).toLinearEquiv (hI b hb)
  intro γ
  refine LinearMap.ext fun (f : ArithmeticGroupCohomology.Fn a (Ok p k)) => ArithmeticGroupCohomology.Fn.ext (T := HeckeRingGLAwayS p n S) (a := a) (N := Ok p k) fun y => ?_
  show (1 : Representation (AutomorphyLiftingStatement.Ol p) Γ (Ok p k)) γ.1.1 (f.val ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n γ.1.1.1)⁻¹ * (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n g * y))) =
    (1 : Representation (AutomorphyLiftingStatement.Ol p) P (Ok p k)) (nestedSubgroupConjEquiv N P g h1 h2a h2b h2c γ)
      (f.val (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n g * ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n (g⁻¹ * γ.1.1.1 * g))⁻¹ * y)))
  simp only [MonoidHom.one_apply, Module.End.one_apply, map_mul, map_inv, _root_.mul_inv_rev, inv_inv, mul_assoc,
    mul_inv_cancel_left]

end FlagAnnihilatorTransport
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions
noncomputable section
namespace WeightedShifting
namespace StandardFlag
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem stdSub_eq (d : ℕ) : stdSub K n d = TwistedTraceFormula.C.standardFlagSubspace K n d := by
  apply le_antisymm
  · intro v hv
    rw [← Finset.univ_sum_single v]
    refine Submodule.sum_mem _ fun a _ => ?_
    by_cases ha : (a : ℕ) < d
    · have e : (Pi.single a (v a) : Fin n → K) = v a • (Pi.single a (1 : K) : Fin n → K) := by
        ext j; by_cases h : j = a
        · subst h; simp
        · simp [Pi.single_apply, h]
      rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
    · rw [hv a (not_lt.1 ha), Pi.single_zero]; exact zero_mem _
  · rw [TwistedTraceFormula.C.standardFlagSubspace, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩ j hj
    have hne : j ≠ a := fun h => by subst h; exact absurd (show (j : ℕ) < d from ha) (not_lt.2 hj)
    simp [Pi.single_apply, hne]

theorem std_map {q : GL (Fin n) K} (hq : q.val.BlockTriangular id) (d : ℕ) :
    (stdSub K n d).map (Matrix.toLin' q.val) = stdSub K n d := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ (TwistedTraceFormula.C.LevelDataPolygons.rk_gl q _)
  rintro _ ⟨v, hv, rfl⟩ j hj
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k < j
  · rw [hq hk, zero_mul]
  · rw [hv k (le_trans hj (Fin.le_def.1 (not_lt.1 hk))), mul_zero]

theorem exists_upperTriangular_mul_mem_integral (F : Fld) [NumberField F] (S : Finset (Pl F)) (δ : GL (Fin n) F) :
    ∃ q : GL (Fin n) F, q.val.BlockTriangular id ∧ δ * q ∈ cong n S (fun _ => 0) := by
  classical
  by_cases hS : S = ∅
  · refine ⟨1, Matrix.blockTriangular_one, ?_⟩
    simp [cong, hS]
  obtain ⟨w0, hw0⟩ := Finset.nonempty_iff_ne_empty.2 hS
  have loc := fun w : Pl F => UpperTriangularCorrection.exists_upperTriangular_local_correction (v := w) (ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n δ))
  choose C hCu ε hε hC using loc
  set η := S.inf' ⟨w0, hw0⟩ ε
  have hη : 0 < η := (Finset.lt_inf'_iff _).2 fun w _ => hε w
  have hηle : ∀ w ∈ S, η ≤ ε w := fun w hw => Finset.inf'_le _ hw
  have ap : ∀ i j : Fin n, ∃ z : F, ∀ w : S, ‖algebraMap F (Fv F w.1) z - (C w.1).val i j‖ ≤ η := by
    intro i j
    obtain ⟨ζ, -, hζ⟩ := CellEstimates.exists_sInteger_div_approx_completions (S := S) CellEstimates.primeTo_one (fun w => (C w.1).val i j) hη
    exact ⟨_, hζ⟩
  choose z hz using ap
  let qm : Matrix (Fin n) (Fin n) F := fun i j => if i ≤ j then z i j else 0
  have hqm : qm.BlockTriangular id := fun {i j} h => by
    show (if i ≤ j then z i j else 0) = 0; rw [if_neg (not_le.2 (show j < i from h))]
  have key : ∀ w ∈ S, SymplecticTransfer.IsIntegralMatrix₃ w ((ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n δ)).val * qm.map (algebraMap F (Fv F w))) ∧
      ‖((ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n δ)).val * qm.map (algebraMap F (Fv F w))).det‖ = 1 := by
    intro w hw
    refine hC w _ (fun {i j} h => by simp [hqm h]) fun i j => ?_
    by_cases hij : i ≤ j
    · show ‖algebraMap F (Fv F w) (if i ≤ j then z i j else 0) - (C w).val i j‖ ≤ ε w
      rw [if_pos hij]; exact (hz i j ⟨w, hw⟩).trans (hηle w hw)
    · show ‖algebraMap F (Fv F w) (if i ≤ j then z i j else 0) - (C w).val i j‖ ≤ ε w
      rw [if_neg hij, hCu w (not_le.1 hij), map_zero, sub_zero, norm_zero]; exact (hε w).le
  have hdet : qm.det ≠ 0 := by
    intro h0
    have := (key w0 hw0).2
    have e0 : (qm.map (algebraMap F (Fv F w0))).det = algebraMap F (Fv F w0) qm.det := by
      rw [RingHom.map_det]; rfl
    rw [Matrix.det_mul, e0, h0, map_zero, mul_zero, norm_zero] at this
    exact zero_ne_one this
  refine ⟨((Matrix.isUnit_iff_isUnit_det qm).2 (isUnit_iff_ne_zero.2 hdet)).unit, hqm, ?_⟩
  simp only [cong, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.comp_apply]
  intro w hw
  apply UpperTriangularCorrection.integralGL_le_km_zero
  rw [SymplecticTransfer.mem_integralGL_iff_norm_det]
  have e : (ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n (δ * ((Matrix.isUnit_iff_isUnit_det qm).2 (isUnit_iff_ne_zero.2 hdet)).unit))).val =
      (ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n δ)).val * qm.map (algebraMap F (Fv F w)) := by
    rw [map_mul, map_mul, Units.val_mul]; rfl
  rw [e]; exact key w hw

end StandardFlag
open StandardFlag in
theorem flagSt0_holds : FlagSt0 := by
  intro F _ _ n s S V hV
  classical
  set d : Fin s → ℕ := fun i => Module.finrank F (V i) with hddef
  have hd : StrictMono d := fun i j hij => Submodule.finrank_lt_finrank_of_lt (hV hij)
  let W : ℕ → Submodule F (Fin n → F) := fun j => if h : ∃ i, d i = j then V h.choose else ⊥
  have hW : ∀ i, W (d i) = V i := by
    intro i
    have h : ∃ i', d i' = d i := ⟨i, rfl⟩
    simp only [W, dif_pos h]
    rw [hd.injective h.choose_spec]
  obtain ⟨δ, hδ⟩ := TwistedTraceFormula.C.LevelDataPolygons.exists_gl (Finset.univ.image d) W
    (fun j hj => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
      rw [hW]
      exact ⟨(Submodule.finrank_le _).trans (by simp), rfl⟩)
    (fun j hj l hl hjl => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
      obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 hl
      rw [hW, hW]; exact hV.monotone (hd.le_iff_le.1 hjl))
  obtain ⟨q, hq, hm⟩ := exists_upperTriangular_mul_mem_integral F S δ
  refine ⟨δ * q, hm, fun i => ?_⟩
  rw [Units.val_mul, Matrix.toLin'_mul, Submodule.map_comp, std_map hq, stdSub_eq,
    hδ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
  exact (hW i).symm

theorem conjugationCohomologyEquiv_holds : ConjugationCohomologyEquiv := LeftTranslationConjugation.main

theorem flagStd_holds : FlagStd := FlagAnnihilatorTransport.main flagSt0_holds nilI_holds

end WeightedShifting
end
end
section
open scoped Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace SiegelProjection
open IwahoriModel (Rank)
open IwahoriModel.VH (siegel)
variable [Rank] {A : Type} [CommRing A] [StarRing A]
def upperLeftBlock₂ (M : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) A) : Matrix (Fin Rank.r) (Fin Rank.r) A :=
  fun i j => M (.inl i) (.inl j)
theorem low_zero (g : siegel A) (i j : Fin Rank.r) : UnitaryLift.mat g.1 (.inr i) (.inl j) = 0 :=
  congrFun (congrFun g.2 i) j
theorem upperLeftBlock_mul (M N : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) A) (hN : ∀ i j, N (.inr i) (.inl j) = 0) :
    upperLeftBlock₂ (M * N) = upperLeftBlock₂ M * upperLeftBlock₂ N := by
  ext i j
  simp [upperLeftBlock₂, Matrix.mul_apply, Fintype.sum_sum_type, hN]
theorem upperLeftBlock_one : upperLeftBlock₂ (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) A) = 1 := by
  ext i j
  simp [upperLeftBlock₂, Matrix.one_apply]
theorem inv_low (g : siegel A) (i j : Fin Rank.r) : ((g.1.1)⁻¹).val (.inr i) (.inl j) = 0 :=
  low_zero g⁻¹ i j
def prj (A : Type) [CommRing A] [StarRing A] : siegel A →* GL (Fin Rank.r) A where
  toFun g := ⟨upperLeftBlock₂ g.1.1.val, upperLeftBlock₂ (g.1.1⁻¹).val,
    by rw [← upperLeftBlock_mul _ _ (inv_low g), Units.mul_inv, upperLeftBlock_one],
    by rw [← upperLeftBlock_mul _ _ (low_zero g), Units.inv_mul, upperLeftBlock_one]⟩
  map_one' := Units.ext upperLeftBlock_one
  map_mul' g h := Units.ext (upperLeftBlock_mul _ _ (low_zero h))
theorem prj_isSiegelProjection (A : Type) [CommRing A] [StarRing A] : IsSiegelProjection (prj A) := fun g i j => rfl
theorem siegelProjectionExists_proof : SiegelProjectionExists := fun A _ _ => ⟨prj A, prj_isSiegelProjection A⟩
end SiegelProjection
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SatakeGeneratorStatements
def SatakeParabolicGenerator : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (a b : ℕ) (S : Finset (Pl F))
  (A : (hyperspecialAwayLevel p (a + b) S).Act (HeckeRingGLAwayS p (a + b) S)) (B : (Level.triv (Ol p) ((hyperspecialAwayLevel p a S).K.prod (hyperspecialAwayLevel p b S).K)).Act (LeviHeckeRing p a b S))
  (pj : AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a →* GLa F a × GLa F b), UnitaryTraceFormula.ovP F p ⊆ S → AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b pj → IsSphG p A →
  (∀ x : IxG a S, B.op (X (Sum.inl x)) - MonoidAlgebra.mapDomain (MonoidHom.inl _ _) (dbl (Ol p) (localToAdelicGL x.1.1)
    (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin a)) (if x.2.2 then UnitaryTraceFormula.tk x.1.1 a x.2.1 else (UnitaryTraceFormula.tk x.1.1 a x.2.1)⁻¹)) ∈
      (Level.triv (Ol p) ((hyperspecialAwayLevel p a S).K.prod (hyperspecialAwayLevel p b S).K)).ideal) →
  (∀ x : IxG b S, B.op (X (Sum.inr x)) - MonoidAlgebra.mapDomain (MonoidHom.inr _ _) (dbl (Ol p) (localToAdelicGL x.1.1)
    (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin b)) (if x.2.2 then UnitaryTraceFormula.tk x.1.1 b x.2.1 else (UnitaryTraceFormula.tk x.1.1 b x.2.1)⁻¹)) ∈
      (Level.triv (Ol p) ((hyperspecialAwayLevel p a S).K.prod (hyperspecialAwayLevel p b S).K)).ideal) →
  ∀ x : IxG (a + b) S, ∃ y : MonoidAlgebra (Ol p) (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a),
    A.op (X x) - MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a).subtype y ∈ (hyperspecialAwayLevel p (a + b) S).ideal ∧
    B.op (parabolicSatake p a b S (X x)) - MonoidAlgebra.mapDomain pj y ∈ (Level.triv (Ol p) ((hyperspecialAwayLevel p a S).K.prod (hyperspecialAwayLevel p b S).K)).ideal
def UgK : Prop := ∀ [Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (S : Finset (Pl F))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r), UnitaryLift.Unr F → (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → IsSiegelProjection pr →
  ((hyperspecialUnitaryLevel p S).K.comap (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype).map pr = (hyperspecialAwayLevel p Rank.r S).K
def SatakeSiegelGenerator : Prop := ∀ [Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (S : Finset (Pl F))
  (A : (hyperspecialUnitaryLevel p S).Act (HeckeRingUnitaryAwayS p (2 * Rank.r) S)) (B : (hyperspecialAwayLevel p Rank.r S).Act (HeckeRingGLAwayS p Rank.r S)) (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r),
  UnitaryLift.Unr F → (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → IsSphU p A → IsSphG p B → IsSiegelProjection pr →
  ∀ x : UnitaryTraceFormula.Ix (2 * Rank.r) S, ∃ y : MonoidAlgebra (Ol p) (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)),
    A.op (X x) - MonoidAlgebra.mapDomain (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype y ∈ (hyperspecialUnitaryLevel p S).ideal ∧
    B.op (siegelSatake p Rank.r S 0 (X x)) - MonoidAlgebra.mapDomain pr y ∈ (hyperspecialAwayLevel p Rank.r S).ideal
def dT {F : Type} [Field F] [NumberField F] (w : Pl F) (n k : ℕ) (β : Bool) : GL (Fin n) (Fv F w) :=
  if β then UnitaryTraceFormula.tk w n k else (UnitaryTraceFormula.tk w n k)⁻¹
def LocSatB : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (S : Type) [CommRing S] (a b k : ℕ) (β : Bool)
  (p : AutomorphicCohomology.parJ (Fv F w) (a + b) a →* GL (Fin a) (Fv F w) × GL (Fin b) (Fv F w)), AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b p → k ≤ a + b →
  ∃ o : MonoidAlgebra S (AutomorphicCohomology.parJ (Fv F w) (a + b) a),
    ArithmeticGroupCohomology.dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (a + b))) (dT w (a + b) k β) -
      MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv F w) (a + b) a).subtype o ∈ (Level.triv S (SymplecticTransfer.IntegralGLSubgroup w (Fin (a + b)))).ideal ∧
    MonoidAlgebra.mapDomain p o - ∑ q ∈ (Finset.range (a + 1) ×ˢ Finset.range (b + 1)).filter (fun q => q.1 + q.2 = k),
      ((Ideal.absNorm w.asIdeal : S) ^ (if β then q.1 * (b - q.2) else (a - q.1) * q.2)) •
        (MonoidAlgebra.mapDomain (MonoidHom.inl _ _) (ArithmeticGroupCohomology.dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin a)) (dT w a q.1 β)) *
          MonoidAlgebra.mapDomain (MonoidHom.inr _ _) (ArithmeticGroupCohomology.dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin b)) (dT w b q.2 β))) ∈
      (Level.triv S ((SymplecticTransfer.IntegralGLSubgroup w (Fin a)).prod (SymplecticTransfer.IntegralGLSubgroup w (Fin b)))).ideal
def LocSatInv : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (S : Type) [CommRing S] (a b k : ℕ)
  (p : AutomorphicCohomology.parJ (Fv F w) (a + b) a →* GL (Fin a) (Fv F w) × GL (Fin b) (Fv F w)), AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b p → k ≤ a + b →
  ∃ o : MonoidAlgebra S (AutomorphicCohomology.parJ (Fv F w) (a + b) a),
    ArithmeticGroupCohomology.dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (a + b))) (UnitaryTraceFormula.tk w (a + b) k)⁻¹ -
      MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv F w) (a + b) a).subtype o ∈ (Level.triv S (SymplecticTransfer.IntegralGLSubgroup w (Fin (a + b)))).ideal ∧
    MonoidAlgebra.mapDomain p o - ∑ q ∈ (Finset.range (a + 1) ×ˢ Finset.range (b + 1)).filter (fun q => q.1 + q.2 = k),
      ((Ideal.absNorm w.asIdeal : S) ^ ((a - q.1) * q.2)) •
        (MonoidAlgebra.mapDomain (MonoidHom.inl _ _) (ArithmeticGroupCohomology.dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin a)) (UnitaryTraceFormula.tk w a q.1)⁻¹) *
          MonoidAlgebra.mapDomain (MonoidHom.inr _ _) (ArithmeticGroupCohomology.dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin b)) (UnitaryTraceFormula.tk w b q.2)⁻¹)) ∈
      (Level.triv S ((SymplecticTransfer.IntegralGLSubgroup w (Fin a)).prod (SymplecticTransfer.IntegralGLSubgroup w (Fin b)))).ideal
end SatakeGeneratorStatements
end WeightedShifting
end
end
section
open scoped NumberField Matrix
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa prodGL localComponentGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace BlockDiagonalLevel
def bdiag {R : Type} [CommRing R] {a b : ℕ} (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R) :
    Matrix (Fin (a + b)) (Fin (a + b)) R :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)
section ent
variable {R : Type} [CommRing R] {a b : ℕ} (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R)
theorem blockDiag_castAdd_castAdd₂ (i j : Fin a) : bdiag A B (Fin.castAdd b i) (Fin.castAdd b j) = A i j := by simp [bdiag]
theorem bdiag_lr (i : Fin a) (j : Fin b) : bdiag A B (Fin.castAdd b i) (Fin.natAdd a j) = 0 := by simp [bdiag]
theorem blockDiag_natAdd_castAdd₂ (i : Fin b) (j : Fin a) : bdiag A B (Fin.natAdd a i) (Fin.castAdd b j) = 0 := by simp [bdiag]
theorem blockDiag_natAdd_natAdd₂ (i j : Fin b) : bdiag A B (Fin.natAdd a i) (Fin.natAdd a j) = B i j := by simp [bdiag]
theorem bdiag_mul (C : Matrix (Fin a) (Fin a) R) (D : Matrix (Fin b) (Fin b) R) :
    bdiag A B * bdiag C D = bdiag (A * C) (B * D) := by simp [bdiag, fromBlocks_multiply]
theorem bdiag_one : bdiag (1 : Matrix (Fin a) (Fin a) R) (1 : Matrix (Fin b) (Fin b) R) = 1 := by
  simp [bdiag, fromBlocks_one]
end ent
def blockDiagGL {R : Type} [CommRing R] {a b : ℕ} (k₁ : GL (Fin a) R) (k₂ : GL (Fin b) R) : GL (Fin (a + b)) R :=
  ⟨bdiag k₁.val k₂.val, bdiag (k₁⁻¹).val (k₂⁻¹).val, by simp [bdiag_mul, bdiag_one], by simp [bdiag_mul, bdiag_one]⟩
theorem blockDiagGL_mem_parabolic {R : Type} [CommRing R] {a b : ℕ} (k₁ : GL (Fin a) R) (k₂ : GL (Fin b) R) :
    blockDiagGL k₁ k₂ ∈ AutomorphicCohomology.parJ R (a + b) a := by
  have key : ∀ (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R),
      BlockTriangular (bdiag A B) fun x : Fin (a + b) => decide (a ≤ (x : ℕ)) := by
    intro A B i j h
    induction i using Fin.addCases with
    | left i =>
      have : ¬ a ≤ (i : ℕ) := by have := i.isLt; omega
      simp only [Fin.val_castAdd, this, decide_false] at h
      exact absurd h (by cases decide (a ≤ (j : ℕ)) <;> decide)
    | right i =>
      induction j using Fin.addCases with
      | left j => exact blockDiag_natAdd_castAdd₂ A B i j
      | right j => simp at h
  exact ⟨key _ _, key _ _⟩
section lev
variable {F : Fld} [NumberField F] [IsCMField F]
theorem mem_sphericalLevel_iff {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Finset (Pl F)} {g : GLa F n} :
    g ∈ (hyperspecialAwayLevel p n S).K ↔ ∀ w, w ∉ S → localComponentGL w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by
  show g ∈ prodGL _ ↔ _
  simp only [prodGL, Subgroup.mem_iInf, Subgroup.mem_comap]
  refine ⟨fun h w hw => by simpa [hw] using h w, fun h w => ?_⟩
  by_cases hw : w ∈ S
  · simp [hw]
  · simpa [hw] using h w hw
theorem cmp_ent {ι : Type} [Fintype ι] [DecidableEq ι] (w : Pl F) (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (i j : ι) :
    (localComponentGL w g).val i j = AutomorphicRepresentationsGL.ev w (g.val i j) := rfl
variable {a b : ℕ}
theorem blockTriangular_component (w : Pl F) {M : GL (Fin (a + b)) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)}
    (h : M.val.BlockTriangular fun x : Fin (a + b) => decide (a ≤ (x : ℕ))) :
    (localComponentGL w M).val.BlockTriangular fun x : Fin (a + b) => decide (a ≤ (x : ℕ)) := by
  intro i j hij
  rw [cmp_ent, h hij, map_zero]
def locP (w : Pl F) (g : AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a) : AutomorphicCohomology.parJ (Fv F w) (a + b) a :=
  ⟨localComponentGL w g.1, blockTriangular_component w g.2.1, by rw [← map_inv]; exact blockTriangular_component w g.2.2⟩
theorem leviProjection_localParabolic (w : Pl F) (pj : AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a →* GLa F a × GLa F b) (hpj : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b pj)
    (pw : AutomorphicCohomology.parJ (Fv F w) (a + b) a →* GL (Fin a) (Fv F w) × GL (Fin b) (Fv F w)) (hpw : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b pw)
    (g : AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a) : pw (locP w g) = (localComponentGL w (pj g).1, localComponentGL w (pj g).2) := by
  refine Prod.ext (Units.ext ?_) (Units.ext ?_) <;> ext i j
  · rw [(hpw _).1, cmp_ent, (hpj g).1]; rfl
  · rw [(hpw _).2, cmp_ent, (hpj g).2]; rfl
theorem integralMatrix_one {ι : Type} [Fintype ι] [DecidableEq ι] (w : Pl F) : SymplecticTransfer.IsIntegralMatrix₃ w (1 : Matrix ι ι (Fv F w)) := by
  intro i j; rw [one_apply]; split_ifs <;> simp
theorem integralMatrix_blockDiag {w : Pl F} {A : Matrix (Fin a) (Fin a) (Fv F w)} {B : Matrix (Fin b) (Fin b) (Fv F w)}
    (hA : SymplecticTransfer.IsIntegralMatrix₃ w A) (hB : SymplecticTransfer.IsIntegralMatrix₃ w B) : SymplecticTransfer.IsIntegralMatrix₃ w (bdiag A B) := by
  intro i j
  induction i using Fin.addCases with
  | left i => induction j using Fin.addCases with
    | left j => rw [blockDiag_castAdd_castAdd₂]; exact hA i j
    | right j => rw [bdiag_lr]; simp
  | right i => induction j using Fin.addCases with
    | left j => rw [blockDiag_natAdd_castAdd₂]; simp
    | right j => rw [blockDiag_natAdd_natAdd₂]; exact hB i j
end lev
section bd
variable {R : Type} [CommRing R] (a b : ℕ)
def bdL : GL (Fin a) R →* GL (Fin (a + b)) R where
  toFun k := blockDiagGL k 1
  map_one' := Units.ext (by show bdiag _ _ = _; simp [bdiag_one])
  map_mul' x y := Units.ext (by show bdiag _ _ = bdiag _ _ * bdiag _ _; rw [bdiag_mul]; simp)
def bdR : GL (Fin b) R →* GL (Fin (a + b)) R where
  toFun k := blockDiagGL 1 k
  map_one' := Units.ext (by show bdiag _ _ = _; simp [bdiag_one])
  map_mul' x y := Units.ext (by show bdiag _ _ = bdiag _ _ * bdiag _ _; rw [bdiag_mul]; simp)
theorem bd_split (k₁ : GL (Fin a) R) (k₂ : GL (Fin b) R) : blockDiagGL k₁ k₂ = bdL a b k₁ * bdR a b k₂ :=
  Units.ext (by show bdiag _ _ = bdiag _ _ * bdiag _ _; rw [bdiag_mul]; simp)
end bd
section lev2
variable {F : Fld} [NumberField F] [IsCMField F] {a b : ℕ}
theorem blockDiagLeft_mem_integralGL (w : Pl F) {k : GL (Fin a) (Fv F w)} (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin a)) :
    bdL a b k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (a + b)) := by
  have : SymplecticTransfer.IntegralGLSubgroup w (Fin a) ≤ (SymplecticTransfer.IntegralGLSubgroup w (Fin (a + b))).comap (bdL a b) := by
    rw [SymplecticTransfer.IntegralGLSubgroup, Subgroup.closure_le]
    rintro g ⟨h1, h2⟩
    refine Subgroup.subset_closure ⟨?_, ?_⟩
    · show SymplecticTransfer.IsIntegralMatrix₃ w (bdiag g.val (1 : GL (Fin b) (Fv F w)).val)
      rw [Units.val_one]; exact integralMatrix_blockDiag h1 (integralMatrix_one w)
    · show SymplecticTransfer.IsIntegralMatrix₃ w (bdiag (g⁻¹).val ((1 : GL (Fin b) (Fv F w))⁻¹).val)
      rw [inv_one, Units.val_one]; exact integralMatrix_blockDiag h2 (integralMatrix_one w)
  exact this hk
theorem blockDiagRight_mem_integralGL (w : Pl F) {k : GL (Fin b) (Fv F w)} (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin b)) :
    bdR a b k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (a + b)) := by
  have : SymplecticTransfer.IntegralGLSubgroup w (Fin b) ≤ (SymplecticTransfer.IntegralGLSubgroup w (Fin (a + b))).comap (bdR a b) := by
    rw [SymplecticTransfer.IntegralGLSubgroup, Subgroup.closure_le]
    rintro g ⟨h1, h2⟩
    refine Subgroup.subset_closure ⟨?_, ?_⟩
    · show SymplecticTransfer.IsIntegralMatrix₃ w (bdiag (1 : GL (Fin a) (Fv F w)).val g.val)
      rw [Units.val_one]; exact integralMatrix_blockDiag (integralMatrix_one w) h1
    · show SymplecticTransfer.IsIntegralMatrix₃ w (bdiag ((1 : GL (Fin a) (Fv F w))⁻¹).val (g⁻¹).val)
      rw [inv_one, Units.val_one]; exact integralMatrix_blockDiag (integralMatrix_one w) h2
  exact this hk
theorem cmp_bd (w : Pl F) (k₁ : GL (Fin a) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (k₂ : GL (Fin b) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) :
    localComponentGL w (blockDiagGL k₁ k₂) = blockDiagGL (localComponentGL w k₁) (localComponentGL w k₂) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show AutomorphicRepresentationsGL.ev w (bdiag k₁.val k₂.val i j) = bdiag (localComponentGL w k₁).val (localComponentGL w k₂).val i j
  induction i using Fin.addCases with
  | left i => induction j using Fin.addCases with
    | left j => rw [blockDiag_castAdd_castAdd₂, blockDiag_castAdd_castAdd₂]; rfl
    | right j => rw [bdiag_lr, bdiag_lr, map_zero]
  | right i => induction j using Fin.addCases with
    | left j => rw [blockDiag_natAdd_castAdd₂, blockDiag_natAdd_castAdd₂, map_zero]
    | right j => rw [blockDiag_natAdd_natAdd₂, blockDiag_natAdd_natAdd₂]; rfl
theorem kPart (hIw : LocalIwasawaDecomposition₂) (p : ℕ) [Fact p.Prime] (S : Finset (Pl F))
    (pj : AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a →* GLa F a × GLa F b) (hpj : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b pj) :
    ((hyperspecialAwayLevel p (a + b) S).K.comap (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a).subtype).map pj = (hyperspecialAwayLevel p a S).K.prod (hyperspecialAwayLevel p b S).K := by
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    have loc : ∀ w, w ∉ S → (localComponentGL w (pj g).1, localComponentGL w (pj g).2) ∈ (SymplecticTransfer.IntegralGLSubgroup w (Fin a)).prod (SymplecticTransfer.IntegralGLSubgroup w (Fin b)) := by
      intro w hw
      obtain ⟨pw, hpw⟩ := AutomorphicCohomology.RationalParabolicEmbedding.lvProj (Fv F w) a b
      rw [← leviProjection_localParabolic w pj hpj pw hpw g, ← (hIw F w a b pw hpw).2]
      exact ⟨locP w g, (mem_sphericalLevel_iff (p := p)).1 hg w hw, rfl⟩
    exact ⟨(mem_sphericalLevel_iff (p := p)).2 fun w hw => (loc w hw).1, (mem_sphericalLevel_iff (p := p)).2 fun w hw => (loc w hw).2⟩
  · rintro ⟨k₁, k₂⟩ ⟨h₁, h₂⟩
    refine ⟨⟨blockDiagGL k₁ k₂, blockDiagGL_mem_parabolic k₁ k₂⟩, ?_, ?_⟩
    · show blockDiagGL k₁ k₂ ∈ (hyperspecialAwayLevel p (a + b) S).K
      rw [mem_sphericalLevel_iff (p := p)]
      intro w hw
      rw [cmp_bd, bd_split]
      exact mul_mem (blockDiagLeft_mem_integralGL w ((mem_sphericalLevel_iff (p := p)).1 h₁ w hw)) (blockDiagRight_mem_integralGL w ((mem_sphericalLevel_iff (p := p)).1 h₂ w hw))
    · refine Prod.ext (Units.ext (Matrix.ext fun i j => ?_)) (Units.ext (Matrix.ext fun i j => ?_))
      · rw [(hpj _).1]; exact blockDiag_castAdd_castAdd₂ _ _ i j
      · rw [(hpj _).2]; exact blockDiag_natAdd_natAdd₂ _ _ i j
end lev2
end BlockDiagonalLevel
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace GlobalSatakeAssembly
theorem satLg_of (hIw : LocalIwasawaDecomposition₂) (hG : SatakeGeneratorStatements.SatakeParabolicGenerator) : GlobalSatakeParabolic := by
  intro F _ _ p _ a b S A B pj hS hpj hA hl hr
  exact ⟨BlockDiagonalLevel.kPart hIw p S pj hpj,
    CongruenceExtension.extend _ _ _ _ A B (parabolicSatake p a b S) (hG F p a b S A B pj hS hpj hA hl hr)⟩
theorem satUg_of (hK : SatakeGeneratorStatements.UgK) (hG : SatakeGeneratorStatements.SatakeSiegelGenerator) : GlobalSatakeSiegel := by
  intro _ F _ _ p _ S A B pr hU hS hp hA hB hpr
  exact ⟨hK F p S pr hU hS hpr,
    CongruenceExtension.extend _ _ _ _ A B (siegelSatake p IwahoriModel.Rank.r S 0) (hG F p S A B pr hU hS hp hA hB hpr)⟩
end GlobalSatakeAssembly
end WeightedShifting
end
end
section
open scoped NumberField Matrix
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa prodGL localComponentGL localToAdelicGL dbl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace LocalParabolicEmbedding
section gen
variable {R G H : Type} [CommRing R] [Group G] [Group H]
theorem mapDomain_mem_trivialLevel_ideal (f : H →* G) (K' : Subgroup H) (K : Subgroup G) (hK : ∀ k ∈ K', f k ∈ K)
    {z : MonoidAlgebra R H} (hz : z ∈ (Level.triv R K').ideal) :
    MonoidAlgebra.mapDomain f z ∈ (Level.triv R K).ideal := by
  show MonoidAlgebra.mapDomainAlgHom R R f z ∈ _
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    refine Ideal.subset_span ⟨⟨f k, hK _ k.2⟩, ?_⟩
    rw [map_sub]
    simp [Level.triv, MonoidAlgebra.mapDomain_single]
    rfl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx
theorem map_dbl {Q : Type} [Group Q] (f : G →* H) (j : Q →* G) (K : Subgroup Q) (δ : Q) :
    MonoidAlgebra.mapDomain f (dbl R j K δ) = dbl R (f.comp j) K δ := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  unfold ArithmeticGroupCohomology.dbl
  by_cases hs : (MulAction.orbit K (δ : Q ⧸ K)).Finite
  · rw [finsum_mem_eq_finite_toFinset_sum _ hs, finsum_mem_eq_finite_toFinset_sum _ hs]
    have e : ∀ z : MonoidAlgebra R G, MonoidAlgebra.mapDomain f z = MonoidAlgebra.mapDomainAlgHom R R f z := fun _ => rfl
    rw [e, map_sum]
    exact Finset.sum_congr rfl fun c _ => by simp [MonoidAlgebra.mapDomain_single]
  · have hsu : ∀ (X : Type) [Group X] (m : Q →* X),
        (MulAction.orbit K (δ : Q ⧸ K) ∩ Function.support fun h : Q ⧸ K => MonoidAlgebra.single (m h.out) (1 : R)).Infinite := by
      intro X _ m
      have : Function.support (fun h : Q ⧸ K => MonoidAlgebra.single (m h.out) (1 : R)) = Set.univ :=
        Set.eq_univ_of_forall fun h => by simp
      rw [this, Set.inter_univ]; exact hs
    rw [finsum_mem_eq_zero_of_infinite (hsu G j), finsum_mem_eq_zero_of_infinite (hsu H (f.comp j))]
    simp
end gen
section loc
variable {F : Fld} [NumberField F] [IsCMField F]
theorem loc_ent {ι : Type} [Fintype ι] [DecidableEq ι] (w : Pl F) (g : GL ι (Fv F w)) (i j : ι) :
    (localToAdelicGL w g).val i j = AutomorphicRepresentationsGL.upd w ((1 : Matrix ι ι (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) i j) (g.val i j) := rfl
theorem cmp_loc_self {ι : Type} [Fintype ι] [DecidableEq ι] (w : Pl F) (g : GL ι (Fv F w)) :
    localComponentGL w (localToAdelicGL w g) = g :=
  Units.ext (Matrix.ext fun i j => by rw [BlockDiagonalLevel.cmp_ent, loc_ent, AutomorphicRepresentationsGL.ev_update_self])
theorem cmp_loc_ne {ι : Type} [Fintype ι] [DecidableEq ι] {u w : Pl F} (h : u ≠ w) (g : GL ι (Fv F w)) :
    localComponentGL u (localToAdelicGL w g) = 1 :=
  Units.ext (Matrix.ext fun i j => by
    rw [BlockDiagonalLevel.cmp_ent, loc_ent, AutomorphicRepresentationsGL.ev_update_ne h, Units.val_one, one_apply, one_apply]
    split_ifs <;> simp)
theorem loc_mem {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Finset (Pl F)} {w : Pl F} (hw : w ∉ S) {k : GL (Fin n) (Fv F w)}
    (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)) : localToAdelicGL w k ∈ (hyperspecialAwayLevel p n S).K := by
  rw [BlockDiagonalLevel.mem_sphericalLevel_iff]
  intro u hu
  by_cases h : u = w
  · subst h; rw [cmp_loc_self]; exact hk
  · rw [cmp_loc_ne h]; exact one_mem _
variable {a b : ℕ}
theorem blockTriangular_localEmbedding (w : Pl F) (g : GL (Fin (a + b)) (Fv F w))
    (hg : g.val.BlockTriangular fun x : Fin (a + b) => decide (a ≤ (x : ℕ))) :
    (localToAdelicGL w g).val.BlockTriangular fun x : Fin (a + b) => decide (a ≤ (x : ℕ)) := by
  intro i j hij
  have hne : i ≠ j := by rintro rfl; exact lt_irrefl _ hij
  rw [loc_ent, one_apply_ne hne, hg hij]
  refine AutomorphicRepresentationsGL.ext_ev fun u => ?_
  by_cases h : u = w
  · subst h; rw [AutomorphicRepresentationsGL.ev_update_self, map_zero]
  · rw [AutomorphicRepresentationsGL.ev_update_ne h, map_zero]
def localParabolicToAdelic (w : Pl F) : AutomorphicCohomology.parJ (Fv F w) (a + b) a →* AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a where
  toFun g := ⟨localToAdelicGL w g.1, blockTriangular_localEmbedding w _ g.2.1, by rw [← map_inv]; exact blockTriangular_localEmbedding w _ g.2.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ _ _)
theorem sub_localParabolicToAdelic (w : Pl F) : (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a).subtype.comp (localParabolicToAdelic w) =
    (localToAdelicGL w).comp (AutomorphicCohomology.parJ (Fv F w) (a + b) a).subtype := MonoidHom.ext fun _ => rfl
theorem comp_localParabolicToAdelic_eq (w : Pl F) (pj : AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a →* GLa F a × GLa F b) (hpj : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b pj)
    (pw : AutomorphicCohomology.parJ (Fv F w) (a + b) a →* GL (Fin a) (Fv F w) × GL (Fin b) (Fv F w)) (hpw : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b pw) :
    pj.comp (localParabolicToAdelic w) = ((localToAdelicGL w).prodMap (localToAdelicGL w)).comp pw := by
  refine MonoidHom.ext fun g => Prod.ext (Units.ext (Matrix.ext fun i j => ?_)) (Units.ext (Matrix.ext fun i j => ?_))
  · show (pj (localParabolicToAdelic w g)).1.val i j = (localToAdelicGL w (pw g).1).val i j
    rw [(hpj _).1, loc_ent, (hpw g).1, show (localParabolicToAdelic w g).1 = localToAdelicGL w g.1 from rfl, loc_ent]
    congr 1
    simp [one_apply]
  · show (pj (localParabolicToAdelic w g)).2.val i j = (localToAdelicGL w (pw g).2).val i j
    rw [(hpj _).2, loc_ent, (hpw g).2, show (localParabolicToAdelic w g).1 = localToAdelicGL w g.1 from rfl, loc_ent]
    congr 1
    simp [one_apply]
end loc
end LocalParabolicEmbedding
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace LocalSatakeBlock
theorem locSatB_of (hN : LocSatN) (hI : SatakeGeneratorStatements.LocSatInv) : SatakeGeneratorStatements.LocSatB := by
  intro F _ _ w S _ a b k β p hp hk
  cases β
  · exact hI F w S a b k p hp hk
  · exact hN F w S a b k p hp hk
end LocalSatakeBlock
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SiegelDataStatements
structure Hy [Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (k : ℕ) (S : Finset (Pl F))
    (w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w)))
    (lam : J w₀ →* Multiplicative (ZMod (p ^ k))) (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
    (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r) : Prop where
  kpos : 0 < k
  unr : UnitaryLift.Unr F
  spl : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S
  ovp : UnitaryTraceFormula.ovP F p ⊆ S
  wzero : w₀ ∈ UnitaryTraceFormula.ovP F p
  isCuspidalType₂ : AutomorphicCohomology.IsCuspidalType (w := w₀) (n := Rank.r) p k (m w₀) (J w₀) lam X
  top : J (cP w₀) = SymplecticTransfer.IntegralGLSubgroup (cP w₀) (Fin (2 * Rank.r))
  exponent_conj_le : m (cP w₀) ≤ m w₀
  level_eq_congruence : ∀ w ∈ S, w ≠ w₀ → w ≠ cP w₀ → J w = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) (m w)
  deep : ∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w
  auxProperty : IsSiegelProjection pr
  isSiegelProjection_rational : IsSiegelProjection prq
def siegelUnipotentKernel [Rank] {F : Fld} [NumberField F] [IsCMField F] (S : Finset (Pl F))
    (J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) (prq : siegel F →* GLq F Rank.r) :
    Subgroup ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) :=
  (prq.comp (Subgroup.inclusion inf_le_right)).ker
def SgY : Prop := ∀ [Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (k : ℕ) (S : Finset (Pl F))
  (w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) (lam : J w₀ →* Multiplicative (ZMod (p ^ k)))
  (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r), Hy F p k S w₀ m J lam X pr prq →
  ∃ (R : ℕ) (hR : 0 < R) (y : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) → Fin R → ZMod (p ^ k)),
    R = Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F) ∧ (∀ g h, y (g * h) = y g + y h) ∧
    (∀ γ, ∃ h : unitaryLocalComponent w₀ (rationalToAdelicUnitary₂ F γ.1) ∈ J w₀, y γ ⟨0, hR⟩ = Multiplicative.toAdd (lam ⟨_, h⟩)) ∧
    HasLatticeOfIndexPrimeTo p (ZMod (p ^ k)) (siegelUnipotentKernel S J prq) y
def SgM : Prop := ∀ [Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (k : ℕ) (S : Finset (Pl F))
  (w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) (lam : J w₀ →* Multiplicative (ZMod (p ^ k)))
  (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r), Hy F p k S w₀ m J lam X pr prq →
  ∃ (ΓM : Subgroup (GLq F Rank.r)) (π : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) →* ΓM),
    (∀ γ, (π γ).1 = prq ⟨γ.1, γ.2.2⟩) ∧ Function.Surjective π ∧
    ΓM ≤ cong Rank.r S m ∧ (∀ g ∈ cong Rank.r S m, ∀ γ ∈ ΓM, g * γ * g⁻¹ ∈ ΓM) ∧ ∃ m' : Pl F → ℕ, cong Rank.r S m' ≤ ΓM
def RationalSiegelMapsToAdelic : Prop := ∀ [Rank] (F : Fld) [NumberField F] [IsCMField F] (γ : UUq F), γ ∈ siegel F → rationalToAdelicUnitary₂ F γ ∈ siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)
def SiegelProjectionCompatible : Prop := ∀ [Rank] (F : Fld) [NumberField F] [IsCMField F] (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r)
  (prq : siegel F →* GLq F Rank.r), IsSiegelProjection pr → IsSiegelProjection prq → ∀ (γ : UUq F) (h : γ ∈ siegel F) (h' : rationalToAdelicUnitary₂ F γ ∈ siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)),
    pr ⟨rationalToAdelicUnitary₂ F γ, h'⟩ = rationalToAdelicGL₅ F Rank.r (prq ⟨γ, h⟩)
def SiegelProjectionSurjective : Prop := ∀ [Rank] (A : Type) [CommRing A] [StarRing A] (pr : siegel A →* GL (Fin Rank.r) A), IsSiegelProjection pr →
  Function.Surjective pr
def SiegelUnipotentPowerMem : Prop := ∀ [Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (k : ℕ) (S : Finset (Pl F))
  (w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) (lam : J w₀ →* Multiplicative (ZMod (p ^ k)))
  (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r), Hy F p k S w₀ m J lam X pr prq →
  ∀ g : UUa F, g ∈ siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) → ∀ γ ∈ siegelUnipotentKernel S J prq, ∃ e : ℕ, e.Coprime p ∧
    g⁻¹ * rationalToAdelicUnitary₂ F (γ ^ e).1 * g ∈ (hyperspecialUnitaryLevel p S).K
def SiegelRadicalStrongApproximation : Prop := ∀ [Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (k : ℕ) (S : Finset (Pl F))
  (w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) (lam : J w₀ →* Multiplicative (ZMod (p ^ k)))
  (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r), Hy F p k S w₀ m J lam X pr prq →
  ∀ g : UUa F, g ∈ siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) → ∀ (x : UUa F) (hx : x ∈ siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)), pr ⟨x, hx⟩ = 1 →
    ∃ γ ∈ siegelUnipotentKernel S J prq, g⁻¹ * ((rationalToAdelicUnitary₂ F γ.1)⁻¹ * x) * g ∈ (hyperspecialUnitaryLevel p S).K
def PLatSub : Prop := ∀ (Γ : Type) [Group Γ] (p k R : ℕ) (N N' : Subgroup Γ) (y : Γ → Fin R → ZMod (p ^ k)), p.Prime →
  HasLatticeOfIndexPrimeTo p (ZMod (p ^ k)) N y → N' ≤ N → (∀ a ∈ N, ∃ e : ℕ, e.Coprime p ∧ a ^ e ∈ N') → HasLatticeOfIndexPrimeTo p (ZMod (p ^ k)) N' y
end SiegelDataStatements
end WeightedShifting
end
end
