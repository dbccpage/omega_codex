import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.MatricesFromTraces
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.WildInertia
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.SmallExtensions
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.TraceSeparation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.BorderedDeterminant
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.UniversalResultant
section
open scoped NumberField
open NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace NormFunctor.InverseCyclotomicFrobenius

variable {p : ℕ} [Fact p.Prime]

lemma norm_sub_one {K : ℕ} {u : ℤ_[p]} (h : PadicInt.toZModPow K u = 1) :
    ‖algebraMap ℚ_[p] (Ql p) (u : ℚ_[p]) - 1‖ ≤ ‖(p : Ql p)‖ ^ K := by
  have e2 : u - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ K} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, h, map_one, sub_self]
  have e3 := (PadicInt.norm_le_pow_iff_mem_span_pow _ K).2 e2
  calc ‖algebraMap ℚ_[p] (Ql p) (u : ℚ_[p]) - 1‖ = ‖((u - 1 : ℤ_[p]) : ℚ_[p])‖ := by
        rw [← map_one (algebraMap ℚ_[p] (Ql p)), ← map_sub, norm_algebraMap', PadicInt.coe_sub, PadicInt.coe_one]
    _ = ‖u - 1‖ := PadicInt.norm_def.symm
    _ ≤ (p : ℝ) ^ (-(K : ℤ)) := e3
    _ = ‖(p : Ql p)‖ ^ K := by
        rw [← map_natCast (algebraMap ℚ_[p] (Ql p)), norm_algebraMap', Padic.norm_p, zpow_neg, zpow_natCast,
          inv_pow]

lemma eps_mod {K : ℕ} {g : G} (hg : g ∈ Gal (cyc (p ^ K))) :
    PadicInt.toZModPow K ((WeilDeligneTheory.padicCyclotomicCharacter₃ p g : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
  have := congrArg (fun u : (ZMod (p ^ K))ˣ => (u : ZMod (p ^ K))) (PolarisedDeformation.df3.mem_cyc_iff.1 hg)
  simpa [PolarisedDeformation.df3.kap, WeilDeligneTheory.padicCyclotomicCharacter₃] using this

variable (p) in
theorem cyc_ex (F : Fld) [NumberField F] : ∃ χ : G →* ℤ_[p]ˣ, WeightedShifting.IsCyc F χ := by
  refine ⟨(WeilDeligneTheory.padicCyclotomicCharacter₃ p)⁻¹, ⟨fun g hg => ?_, fun w P φ hp hov hφ => ?_, fun P hP hp h hh => ?_, fun c hc g => ?_,
    fun K => ⟨cyc (p ^ K), fd_cyc (pow_pos (Fact.out : p.Prime).pos _), fun g hg => ?_⟩⟩⟩
  · have hk : ∀ n, PolarisedDeformation.df3.kap p n g = 1 := fun n =>
      PolarisedDeformation.df3.mem_cyc_iff.1 (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hg).2 n)
    have e : WeilDeligneTheory.padicCyclotomicCharacter₃ p g = 1 := by
      apply Units.ext
      refine PadicInt.ext_of_toZModPow.1 fun n => ?_
      have := congrArg (fun u : (ZMod (p ^ n))ˣ => (u : ZMod (p ^ n))) (hk n)
      simpa [PolarisedDeformation.df3.kap, WeilDeligneTheory.padicCyclotomicCharacter₃] using this
    simp [e]
  · have := hov.1
    have hpP : (p : Zb) ∉ P := fun h => hp (by rw [← hov.2]; exact (CharactersWithLocalConditions.nat_mem_under F P p).2 h)
    rw [MonoidHom.inv_apply, map_inv, inv_inv, WeilDeligneTheory.padicCyclotomicCharacter_frobenius₂ (k := F) hpP hφ, GaloisComparison.qq, Ideal.absNorm_apply,
      Submodule.cardQuot_apply, hov.2]
  · have := hP
    simp [WeilDeligneTheory.epsH_eq_one_of_mem_inertia hp hh]
  · rw [map_mul, map_mul, mul_right_comm, ← map_mul, AutomorphicRepresentationsGL.La.complexConjugation_sq hc, map_one, one_mul]
  · have e : ((((WeilDeligneTheory.padicCyclotomicCharacter₃ p)⁻¹ g : ℤ_[p]ˣ) : ℤ_[p])) = ((WeilDeligneTheory.padicCyclotomicCharacter₃ p g⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by
      rw [MonoidHom.inv_apply, map_inv]
    show ‖algebraMap ℚ_[p] (Ql p) ((((WeilDeligneTheory.padicCyclotomicCharacter₃ p)⁻¹ g : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) - 1‖ ≤ ‖(p : Ql p)‖ ^ K
    rw [e]
    exact norm_sub_one (eps_mod (inv_mem hg))

theorem frob_ap (F : Fld) [NumberField F] [IsCMField F] (E₀ M : Fld) (S : Finset (AdelicSymplecticBasics.Pl F)) (g : G)
    (hB : UnitarySimilitudeShimura.Base F E₀) (hM : FiniteDimensional ℚ M) (hg : g ∈ Gal F) :
    ∃ (w : Pl F) (P : Ideal Zb) (φ : G), w ∉ S ∧ UnitaryLift.cP w ∉ S ∧ UnitaryLift.cP w ≠ w ∧ UnitarySimilitudeShimura.SplitE E₀ w ∧
      UnitarySimilitudeShimura.SplitE E₀ (UnitaryLift.cP w) ∧ TameTaylorWilesSystems.Ov w P ∧ IsFrob F P φ ∧ φ * g ∈ Gal M := by
  have := hM
  obtain ⟨B, hB'⟩ := UnitarySimilitudeShimura.FromSplitPrimes.off_of_finite (k := F) (((S : Set (AdelicSymplecticBasics.Pl F)) ∪ AutomorphyLiftingStatement.conjPlace F '' S).toFinite)
  have hd := UnitarySimilitudeShimura.Cg.dense_set (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (k := F) B hg
  have o : IsOpen ((fun x => g⁻¹ * x) ⁻¹' (Gal M : Set G)) :=
    (isOpen_Gal M).preimage (continuous_const.mul continuous_id)
  have gm : g ∈ (fun x => g⁻¹ * x) ⁻¹' (Gal M : Set G) := by
    simp only [Set.mem_preimage, inv_mul_cancel, SetLike.mem_coe]; exact one_mem _
  obtain ⟨_, hU, P, hP, off, dec, φ, hφ, rfl⟩ := mem_closure_iff.1 hd _ o gm
  have hw : (UnitarySimilitudeShimura.FromSplitPrimes.pk F P hP).v ∉ (S : Set (AdelicSymplecticBasics.Pl F)) ∪ AutomorphyLiftingStatement.conjPlace F '' S := hB' P hP off
  have sp : UnitarySimilitudeShimura.SplitE E₀ (k := F) (UnitarySimilitudeShimura.FromSplitPrimes.pk F P hP).v :=
    UnitarySimilitudeShimura.FromSplitPrimes.split_of_dec hB.iq hB.le hP (dec.trans (Gal_anti hB.le))
  refine ⟨(UnitarySimilitudeShimura.FromSplitPrimes.pk F P hP).v, P, φ, fun h => hw (Or.inl h),
    fun h => hw (Or.inr ⟨_, h, AutomorphyLiftingStatement.cPl_cPl _⟩), UnitarySimilitudeShimura.Cg.splitE_ne sp, sp, UnitarySimilitudeShimura.E.splitE_c hB.iq sp, ⟨hP, rfl⟩, hφ, ?_⟩
  have := inv_mem (show g⁻¹ * φ⁻¹ ∈ Gal M from hU)
  simpa [mul_inv_rev] using this

end NormFunctor.InverseCyclotomicFrobenius
namespace WeightedShifting

theorem cycEx_holds : WeightedShifting.CycEx := fun F _ p _ => NormFunctor.InverseCyclotomicFrobenius.cyc_ex p F

theorem frobAp_holds : WeightedShifting.FrobAp := fun F _ _ E₀ M S g hB hM hg => NormFunctor.InverseCyclotomicFrobenius.frob_ap F E₀ M S g hB hM hg

end WeightedShifting
end
end
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
noncomputable section
namespace NormFunctor
namespace PadicNormInequalities

variable {p : ℕ} [Fact p.Prime]

theorem qEq : ‖(p : Ql p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (Ql p)) p]
  rw [show algebraMap ℚ_[p] (Ql p) (p : ℚ_[p]) = ((p : ℚ_[p]) : PadicAlgCl p) from rfl, PadicAlgCl.norm_extends,
    Padic.norm_p]

theorem qPos : 0 < ‖(p : Ql p)‖ := by
  rw [qEq]; have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  positivity

theorem qLe : ‖(p : Ql p)‖ ≤ 1 := by
  rw [qEq]; apply inv_le_one_of_one_le₀; exact_mod_cast (Fact.out : p.Prime).one_lt.le

theorem norm_coefficientInteger_le_one {E' : Cf p} (x : OE E') : ‖(x : Ql p)‖ ≤ 1 := by
  have h := (Subring.mem_inf.1 x.2).2
  have h2 : Valued.v (x : Ql p) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 h
  rw [← PadicAlgCl.valuation_coe]; exact_mod_cast h2

theorem coefficientInteger_mem_field {E' : Cf p} (x : OE E') : (x : Ql p) ∈ E' := (Subring.mem_inf.1 x.2).1

theorem mem_coefficientIntegers_of_norm_le_one {E' : Cf p} {x : Ql p} (h1 : x ∈ E') (h2 : ‖x‖ ≤ 1) : x ∈ OE E' := by
  refine Subring.mem_inf.2 ⟨h1, ?_⟩
  show x ∈ Ol p
  refine (Valuation.mem_valuationSubring_iff _ _).2 ?_
  have : ((Valued.v x : NNReal) : ℝ) ≤ 1 := by rw [PadicAlgCl.valuation_coe]; exact h2
  exact_mod_cast this

theorem sMem {H : Type} [Group H] {E' : Cf p} (s : H →* ℤ_[p]ˣ) (g : H) : WeightedShifting.sQ s g ∈ E' :=
  IntermediateField.algebraMap_mem E' _

theorem norm_padicUnitCharacter_le_one {H : Type} [Group H] (s : H →* ℤ_[p]ˣ) (g : H) : ‖WeightedShifting.sQ s g‖ ≤ 1 := by
  unfold WeightedShifting.sQ
  rw [show algebraMap ℚ_[p] (Ql p) (((s g : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = ((((s g : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) : PadicAlgCl p)
    from rfl, PadicAlgCl.norm_extends]
  exact PadicInt.norm_le_one _

theorem gapS {H : Type} [Group H] (s : H →* ℤ_[p]ˣ) (g : H) (c : ℕ) (h : ¬ WeightedShifting.Cg p (c + 1) (WeightedShifting.sQ s g) 1) :
    ‖(p : Ql p)‖ ^ c ≤ ‖WeightedShifting.sQ s g - 1‖ := by
  unfold WeightedShifting.Cg at h
  set w : ℤ_[p] := ((s g : ℤ_[p]ˣ) : ℤ_[p]) - 1 with hw
  have e1 : WeightedShifting.sQ s g - 1 = ((w : ℚ_[p]) : PadicAlgCl p) := by
    unfold WeightedShifting.sQ; rw [hw]; push_cast; rfl
  have e2 : ‖WeightedShifting.sQ s g - 1‖ = ‖w‖ := by rw [e1, PadicAlgCl.norm_extends]; rfl
  rw [e2, qEq] at h; rw [e2, qEq]
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have w0 : w ≠ 0 := by
    rintro h0; apply h; rw [h0, norm_zero]; positivity
  have hv : ¬ (c + 1 ≤ w.valuation) := by
    intro hc; apply h
    have := (PadicInt.norm_le_pow_iff_le_valuation w w0 (c + 1)).2 hc
    rw [inv_pow, ← zpow_natCast, ← zpow_neg]; exact this
  have hc : w.valuation ≤ c := by omega
  rw [PadicInt.norm_eq_zpow_neg_valuation w0, inv_pow, ← zpow_natCast, ← zpow_neg]
  apply zpow_le_zpow_right₀ hp.le
  omega

theorem norm_le_pow_sub_of_norm_mul_le₂ {x d : Ql p} {e K : ℕ} (hd : ‖(p : Ql p)‖ ^ e ≤ ‖d‖) (h : ‖x * d‖ ≤ ‖(p : Ql p)‖ ^ K)
    (h1 : e ≤ K ∨ ‖x‖ ≤ 1) : ‖x‖ ≤ ‖(p : Ql p)‖ ^ (K - e) := by
  have q0 := (qPos (p := p))
  by_cases he : e ≤ K
  · have hq : 0 < ‖(p : Ql p)‖ ^ e := pow_pos q0 e
    have : ‖x‖ * ‖(p : Ql p)‖ ^ e ≤ ‖(p : Ql p)‖ ^ (K - e) * ‖(p : Ql p)‖ ^ e := by
      rw [← pow_add, Nat.sub_add_cancel he]
      calc ‖x‖ * ‖(p : Ql p)‖ ^ e ≤ ‖x‖ * ‖d‖ := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
        _ = ‖x * d‖ := (norm_mul _ _).symm
        _ ≤ _ := h
    exact le_of_mul_le_mul_right this hq
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]; exact h1.resolve_left he

theorem uAdd {x y : Ql p} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (PadicAlgCl.isNonarchimedean p x y).trans (max_le hx hy)

theorem uSub {x y : Ql p} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]; exact uAdd hx (by rwa [norm_neg])

theorem qMono {a b : ℕ} (h : a ≤ b) : ‖(p : Ql p)‖ ^ b ≤ ‖(p : Ql p)‖ ^ a :=
  pow_le_pow_of_le_one (norm_nonneg _) qLe h

end PadicNormInequalities
end NormFunctor

namespace WeightedShifting
open NormFunctor.PadicNormInequalities TraceSeparationStatements

theorem sepW_holds : WeightedShifting.TraceSeparationStatements.TraceSeparationOnNoncongruentSet := by
  intro p _ H _ m c E s R' R₂ M K E' hE hK t hA hB
  have q0 : (0 : ℝ) < ‖(p : Ql p)‖ := qPos
  have hd : ∀ g, IsNotCongruentOneModPow c s g → ‖(p : Ql p)‖ ^ c ≤ ‖sQ s g - 1‖ ∧ sQ s g - 1 ≠ 0 := by
    intro g hg
    have h := gapS s g c hg
    refine ⟨h, fun h0 => ?_⟩
    rw [h0, norm_zero] at h
    exact absurd h (not_le.2 (pow_pos q0 c))
  have hd1 : ∀ g, ‖sQ s g - 1‖ ≤ 1 := fun g => uSub (norm_padicUnitCharacter_le_one s g) (by rw [norm_one])
  have haw : ∀ g, IsNotCongruentOneModPow c s g → traceDifferenceQuotient s t g * (sQ s g - 1) = (t 1 g : Ql p) - t 0 g := by
    intro g hg; unfold traceDifferenceQuotient; exact div_mul_cancel₀ _ (hd g hg).2
  have hW : ∀ g, IsNotCongruentOneModPow c s g → traceDifferenceQuotient s t g ∈ OE E' ∧ bW s t g ∈ OE E' ∧
      Cg p M (traceDifferenceQuotient s t g) (((R' g).trace : OE E) : Ql p) ∧ Cg p M (bW s t g) (((R₂ g).trace : OE E) : Ql p) ∧
      ∀ i ≤ 2 * m + 1, Cg p (K - c) (t i g) (bW s t g + sQ s g ^ i * traceDifferenceQuotient s t g) := by
    intro g hg
    obtain ⟨hc, hne⟩ := hd g hg
    obtain ⟨α, β, hα, hβ, hi⟩ := hB g hg
    have h0 := hi 0 (by omega)
    have h1 := hi 1 (by omega)
    simp only [Cg, pow_zero, one_mul, pow_one] at hα hβ h0 h1
    have hKM : ‖(p : Ql p)‖ ^ K ≤ ‖(p : Ql p)‖ ^ M := qMono (by omega)
    have hKc : ‖(p : Ql p)‖ ^ (K - c) ≤ ‖(p : Ql p)‖ ^ M := qMono (by omega)
    have e3 : (traceDifferenceQuotient s t g - α) * (sQ s g - 1) = ((t 1 g : Ql p) - (β + sQ s g * α)) - ((t 0 g : Ql p) - (β + α)) := by
      rw [sub_mul, haw g hg]; ring
    have n3 : ‖traceDifferenceQuotient s t g - α‖ ≤ ‖(p : Ql p)‖ ^ (K - c) :=
      norm_le_pow_sub_of_norm_mul_le₂ hc (by rw [e3]; exact uSub h1 h0) (Or.inl (by omega))
    have c3 : ‖traceDifferenceQuotient s t g - (((R' g).trace : OE E) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ M := by
      rw [show traceDifferenceQuotient s t g - (((R' g).trace : OE E) : Ql p) = (traceDifferenceQuotient s t g - α) + (α - (((R' g).trace : OE E) : Ql p)) by ring]
      exact uAdd (n3.trans hKc) hα
    have c4 : ‖bW s t g - (((R₂ g).trace : OE E) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ M := by
      rw [show bW s t g - (((R₂ g).trace : OE E) : Ql p) = (((t 0 g : Ql p) - (β + α)) - (traceDifferenceQuotient s t g - α)) +
        (β - (((R₂ g).trace : OE E) : Ql p)) by unfold bW; ring]
      exact uAdd (uSub (h0.trans hKM) (n3.trans hKc)) hβ
    have qM1 : ‖(p : Ql p)‖ ^ M ≤ 1 := pow_le_one₀ (norm_nonneg _) qLe
    have mA : traceDifferenceQuotient s t g ∈ E' := by
      unfold traceDifferenceQuotient; exact div_mem (sub_mem (coefficientInteger_mem_field _) (coefficientInteger_mem_field _)) (sub_mem (sMem s g) (one_mem _))
    have mB : bW s t g ∈ E' := by unfold bW; exact sub_mem (coefficientInteger_mem_field _) mA
    have nA : ‖traceDifferenceQuotient s t g‖ ≤ 1 := by
      rw [show traceDifferenceQuotient s t g = (traceDifferenceQuotient s t g - (((R' g).trace : OE E) : Ql p)) + (((R' g).trace : OE E) : Ql p) by ring]
      exact uAdd (c3.trans qM1) (norm_coefficientInteger_le_one _)
    have nB : ‖bW s t g‖ ≤ 1 := by
      rw [show bW s t g = (bW s t g - (((R₂ g).trace : OE E) : Ql p)) + (((R₂ g).trace : OE E) : Ql p) by ring]
      exact uAdd (c4.trans qM1) (norm_coefficientInteger_le_one _)
    refine ⟨mem_coefficientIntegers_of_norm_le_one mA nA, mem_coefficientIntegers_of_norm_le_one mB nB, c3, c4, fun i hi2 => ?_⟩
    have hAi := hA i hi2 g
    unfold Cg at hAi ⊢
    have e5 : ((t i g : Ql p) - (bW s t g + sQ s g ^ i * traceDifferenceQuotient s t g)) * (sQ s g - 1) =
        (1 - sQ s g) * ((t 0 g : Ql p) - t i g) - (1 - sQ s g ^ i) * ((t 0 g : Ql p) - t 1 g) := by
      unfold bW
      have a1 := haw g hg
      linear_combination (1 - sQ s g ^ i) * a1
    exact norm_le_pow_sub_of_norm_mul_le₂ hc (by rw [e5]; exact hAi) (Or.inl (by omega))
  refine ⟨hW, fun g g' hg hg' hs ht => ?_⟩
  obtain ⟨hc, hne⟩ := hd g hg
  obtain ⟨hc', hne'⟩ := hd g' hg'
  have u0 := ht 0 (by omega)
  have u1 := ht 1 (by omega)
  unfold Cg at hs u0 u1 ⊢
  have nA : ∀ x, IsNotCongruentOneModPow c s x → ‖traceDifferenceQuotient s t x‖ ≤ 1 := fun x hx => norm_coefficientInteger_le_one ⟨_, (hW x hx).1⟩
  have e6 : (traceDifferenceQuotient s t g - traceDifferenceQuotient s t g') * ((sQ s g - 1) * (sQ s g' - 1)) =
      ((t 1 g : Ql p) - t 0 g) * (sQ s g' - sQ s g) +
        (((t 1 g : Ql p) - t 1 g') - ((t 0 g : Ql p) - t 0 g')) * (sQ s g - 1) := by
    have a1 := haw g hg
    have a2 := haw g' hg'
    linear_combination (sQ s g' - 1) * a1 - (sQ s g - 1) * a2
  have hden : ‖(p : Ql p)‖ ^ (2 * c) ≤ ‖(sQ s g - 1) * (sQ s g' - 1)‖ := by
    rw [norm_mul, two_mul, pow_add]; exact mul_le_mul hc hc' (by positivity) (norm_nonneg _)
  have hnum : ‖((t 1 g : Ql p) - t 0 g) * (sQ s g' - sQ s g) +
      (((t 1 g : Ql p) - t 1 g') - ((t 0 g : Ql p) - t 0 g')) * (sQ s g - 1)‖ ≤ ‖(p : Ql p)‖ ^ K := by
    refine uAdd ?_ ?_
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (uSub (norm_coefficientInteger_le_one _) (norm_coefficientInteger_le_one _))).trans (by rw [norm_sub_rev]; exact hs)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hd1 g)).trans (uSub u1 u0)
  have na : ‖traceDifferenceQuotient s t g - traceDifferenceQuotient s t g'‖ ≤ ‖(p : Ql p)‖ ^ (K - 2 * c) :=
    norm_le_pow_sub_of_norm_mul_le₂ hden (by rw [e6]; exact hnum) (Or.inr (uSub (nA g hg) (nA g' hg')))
  refine ⟨na, ?_⟩
  rw [show bW s t g - bW s t g' = ((t 0 g : Ql p) - t 0 g') - (traceDifferenceQuotient s t g - traceDifferenceQuotient s t g') by unfold bW; ring]
  exact uSub (u0.trans (qMono (by omega))) na

end WeightedShifting
end
end
section

open NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl

noncomputable section
namespace NormFunctor.NormSubOneDivisibility

theorem prime_dvd_norm_sub_one {K : Type*} [Field K] [NumberField K] (p : ℕ) (hp : p.Prime)
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) (hx : x ^ p = 1) (hx1 : x ≠ 1)
    (hpw : (p : 𝓞 K) ∉ w.asIdeal) : p ∣ Ideal.absNorm w.asIdeal - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : w.asIdeal.IsMaximal := w.isMaximal
  let _ : Field (𝓞 K ⧸ w.asIdeal) := Ideal.Quotient.field _
  have hsum : ∑ i ∈ Finset.range p, x ^ i = 0 := by
    have h := geom_sum_mul x p
    rw [hx, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hx1)
  have hne : Ideal.Quotient.mk w.asIdeal x ≠ 1 := by
    intro h
    apply hpw
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have := congrArg (Ideal.Quotient.mk w.asIdeal) hsum
    simpa [map_sum, map_pow, h] using this
  have hx0 : Ideal.Quotient.mk w.asIdeal x ≠ 0 := by
    intro h
    have := congrArg (Ideal.Quotient.mk w.asIdeal) hx
    rw [map_pow, h, zero_pow hp.ne_zero, map_one] at this
    exact zero_ne_one this
  have hu : orderOf (Units.mk0 _ hx0) = p := by
    refine orderOf_eq_prime (Units.ext ?_) fun h => hne ?_
    · simp [← map_pow, hx]
    · simpa using congrArg Units.val h
  have hdvd := orderOf_dvd_natCard (Units.mk0 _ hx0)
  rw [hu, Nat.card_units] at hdvd
  rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem dvd_norm_sub_one (F : Fld) [NumberField F] (p : ℕ) (w : Pl F) (hp : p.Prime)
    (hμ : ∀ z : Qb, z ^ p = 1 → z ∈ F) (hpw : (p : 𝓞 F) ∉ w.asIdeal) :
    p ∣ Ideal.absNorm w.asIdeal - 1 := by
  have : NeZero (p : Qb) := ⟨Nat.cast_ne_zero.2 hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb p
  let y : F := ⟨ζ, hμ ζ hζ.pow_eq_one⟩
  have hy : y ^ p = 1 := Subtype.ext (by simp [y, hζ.pow_eq_one])
  have hint : y ∈ integralClosure ℤ F :=
    (mem_integralClosure_iff ℤ F).2 (IsIntegral.of_pow hp.pos (by rw [hy]; exact isIntegral_one))
  let x : 𝓞 F := ⟨y, hint⟩
  have hxv : algebraMap (𝓞 F) F x = y := rfl
  refine prime_dvd_norm_sub_one p hp w x (RingOfIntegers.coe_injective ?_) ?_ hpw
  · rw [map_pow, hxv, hy, map_one]
  intro h
  apply hζ.ne_one hp.one_lt
  have h1 := congrArg (fun t : 𝓞 F => ((algebraMap (𝓞 F) F t : F) : Qb)) h
  simp only [hxv, map_one] at h1
  exact h1

theorem val_bound (p c m k q : ℕ) (hp : p.Prime) (hd : p ∣ q - 1)
    (hc : ¬ p ^ (c + 1) ∣ q ^ 2 - 1) (hk : 0 < k) (hkm : k ≤ m) :
    ¬ p ^ (c + m + 1) ∣ q ^ (2 * k) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hq : 1 < q := by
    by_contra h
    apply hc
    have : q ^ 2 ≤ 1 := by interval_cases q <;> simp
    rw [Nat.sub_eq_zero_of_le this]
    exact dvd_zero _
  have hpq : ¬ p ∣ q := fun h => by
    have h1 := Nat.dvd_sub h hd
    rw [show q - (q - 1) = 1 by omega] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.1 h1)
  have hq2 : q ^ 2 - 1 ≠ 0 := by
    have := Nat.one_lt_pow (n := 2) (by norm_num) hq
    omega
  have hqk : q ^ (2 * k) - 1 ≠ 0 := by
    have := Nat.one_lt_pow (n := 2 * k) (by omega) hq
    omega
  have hv : padicValNat p (q ^ (2 * k) - 1) = padicValNat p (q ^ 2 - 1) + padicValNat p k := by
    rcases hp.eq_two_or_odd' with rfl | hodd
    · have h1 := padicValNat.pow_two_sub_one hq hpq (n := 2 * k) (by omega) (even_two_mul k)
      have h2 : padicValNat 2 (q ^ 2 - 1) = padicValNat 2 (q + 1) + padicValNat 2 (q - 1) := by
        rw [show q ^ 2 - 1 = (q + 1) * (q - 1) by simpa using Nat.pow_two_sub_pow_two q 1]
        exact padicValNat.mul (by omega) (by omega)
      have h3 : padicValNat 2 (2 * k) = 1 + padicValNat 2 k := by
        rw [padicValNat.mul (by norm_num) hk.ne', padicValNat_self]
      omega
    · have hd2 : p ∣ q ^ 2 - 1 ^ 2 := by
        rw [one_pow, show q ^ 2 - 1 = (q + 1) * (q - 1) by simpa using Nat.pow_two_sub_pow_two q 1]
        exact hd.mul_left _
      have hp2 : ¬ p ∣ q ^ 2 := fun h => hpq (hp.dvd_of_dvd_pow h)
      have h1 := padicValNat.pow_sub_pow (p := p) hodd (x := q ^ 2) (y := 1 ^ 2)
        (by rw [one_pow]; exact Nat.one_lt_pow (by norm_num) hq) (by simpa using hd2) hp2 (n := k) hk.ne'
      simp only [one_pow, ← pow_mul] at h1
      exact h1
  have hvc : padicValNat p (q ^ 2 - 1) ≤ c := by
    by_contra h
    exact hc ((padicValNat_dvd_iff_le hq2).2 (by omega))
  have hvk : padicValNat p k < k := by
    have h1 : p ^ padicValNat p k ≤ k := Nat.le_of_dvd hk pow_padicValNat_dvd
    have h2 : padicValNat p k < p ^ padicValNat p k := Nat.lt_pow_self hp.one_lt
    omega
  intro h
  have := (padicValNat_dvd_iff_le hqk).1 h
  omega

end NormFunctor.NormSubOneDivisibility

theorem WeightedShifting.liftingTheExponentResidueCard_holds : WeightedShifting.LiftingTheExponentResidueCard := by
  intro F _ p c m k w hp hμ hpw hc hk hkm
  exact NormFunctor.NormSubOneDivisibility.val_bound p c m k _ hp (NormFunctor.NormSubOneDivisibility.dvd_norm_sub_one F p w hp hμ hpw) hc hk hkm

end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open WeightedShifting
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor
namespace UltraproductCharacterClass
variable {p : ℕ} [Fact p.Prime]

theorem charZero_ultraproductField (hUO : UltraO) (U : Ultrafilter ℕ) [(ultrafilterNullIdeal p U).IsPrime] (hU : (U : Filter ℕ) ≤ Filter.cofinite) :
    CharZero (UltraproductAlgebraicClosure p U) := by
  obtain ⟨-, -, hz⟩ := hUO p U hU
  refine charZero_of_inj_zero fun n hn => ?_
  have h1 : ((n : ℕ) : UltraproductAlgebraicClosure p U) = ultraproductClass U (fun _ => (n : Ol p)) := by
    have e : (fun _ : ℕ => (n : Ol p)) = ((n : ℕ) : ℕ → Ol p) := rfl
    rw [e]; unfold ultraproductClass; rw [map_natCast, map_natCast, map_natCast]
  rw [h1] at hn
  unfold ultraproductClass at hn
  have h2 := (map_eq_zero_iff _ (algebraMap (FractionRing ((ℕ → Ol p) ⧸ ultrafilterNullIdeal p U)) (UltraproductAlgebraicClosure p U)).injective).1 hn
  have h4 := (map_eq_zero_iff _ (IsFractionRing.injective ((ℕ → Ol p) ⧸ ultrafilterNullIdeal p U)
    (FractionRing ((ℕ → Ol p) ⧸ ultrafilterNullIdeal p U)))).1 h2
  rw [Ideal.Quotient.eq_zero_iff_mem] at h4
  have h3 := hz n (by simpa using h4)
  exact_mod_cast h3

theorem ultraproductClass_mul (U : Ultrafilter ℕ) [(ultrafilterNullIdeal p U).IsPrime] (f g : ℕ → Ol p) :
    ultraproductClass U (fun n => f n * g n) = ultraproductClass U f * ultraproductClass U g := by
  show ultraproductClass U (f * g) = _
  simp only [ultraproductClass, map_mul]

theorem ultraproductClass_one (U : Ultrafilter ℕ) [(ultrafilterNullIdeal p U).IsPrime] : ultraproductClass U (fun _ => (1 : Ol p)) = 1 := by
  show ultraproductClass U 1 = 1
  simp only [ultraproductClass, map_one]

def sU {F : Fld} (χ : G →* ℤ_[p]ˣ) (U : Ultrafilter ℕ) [(ultrafilterNullIdeal p U).IsPrime] : (ℕ → Gal F) →* (UltraproductAlgebraicClosure p U)ˣ where
  toFun γ := ⟨ultraproductClass U (fun n => UltrafilterLimitHom.sO χ ((γ n : Gal F) : G) ^ 2), ultraproductClass U (fun n => UltrafilterLimitHom.sO χ (((γ n)⁻¹ : Gal F) : G) ^ 2),
    by rw [← ultraproductClass_mul, ← ultraproductClass_one]; congr 1; funext n
       rw [← mul_pow, ← UltrafilterLimitHom.integralCharacter_mul]; simp [UltrafilterLimitHom.integralCharacter_one],
    by rw [← ultraproductClass_mul, ← ultraproductClass_one]; congr 1; funext n
       rw [← mul_pow, ← UltrafilterLimitHom.integralCharacter_mul]; simp [UltrafilterLimitHom.integralCharacter_one]⟩
  map_one' := Units.ext (by
    simp only [Units.val_one, Pi.one_apply, OneMemClass.coe_one, UltrafilterLimitHom.integralCharacter_one, one_pow]
    exact ultraproductClass_one U)
  map_mul' γ δ := Units.ext (by
    simp only [Units.val_mul, Pi.mul_apply, Subgroup.coe_mul]
    rw [← ultraproductClass_mul]; congr 1; funext n; rw [UltrafilterLimitHom.integralCharacter_mul, mul_pow])

theorem coe_sU_eq_clsU {F : Fld} (χ : G →* ℤ_[p]ˣ) (U : Ultrafilter ℕ) [(ultrafilterNullIdeal p U).IsPrime] (γ : ℕ → Gal F) (o : ℕ → Ol p)
    (h : ∀ n, (o n : Ql p) = sQ χ (γ n) ^ 2) : ((sU χ U γ : (UltraproductAlgebraicClosure p U)ˣ) : UltraproductAlgebraicClosure p U) = ultraproductClass U o := by
  show ultraproductClass U (fun n => UltrafilterLimitHom.sO χ ((γ n : Gal F) : G) ^ 2) = ultraproductClass U o
  congr 1; funext n
  apply Subtype.ext
  rw [h n]
  simp [UltrafilterLimitHom.coe_integralCharacter]

end UltraproductCharacterClass
end NormFunctor
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open WeightedShifting WeightedShifting.BlockTraceLimitStatements
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor
namespace RenamingCompositumFields
variable {p : ℕ} [Fact p.Prime]

def renameSequence {R : Type} [CommRing R] {ι κ : ℕ → Type} (e : ∀ n, ι n → κ n) :
    (∀ n, MvPolynomial (ι n) R) →+* (∀ n, MvPolynomial (κ n) R) :=
  RingHom.pi fun n => (rename (e n)).toRingHom.comp (Pi.evalRingHom _ n)

theorem renS_eq_rename {R : Type} [CommRing R] {ι κ : ℕ → Type} (e : ∀ n, ι n → κ n) (f : ∀ n, MvPolynomial (ι n) R) (n : ℕ) :
    renameSequence e f n = rename (e n) (f n) := rfl

theorem seqPt_res {U : Ultrafilter ℕ} [(ultrafilterNullIdeal p U).IsPrime] {E : Cf p} {ι κ : ℕ → Type} (e : ∀ n, ι n → κ n)
    {P : ∀ n, κ n → Prop} {P' : ∀ n, ι n → Prop} {I : ∀ n, Ideal (MvPolynomial (κ n) (Ol p))}
    {I' : ∀ n, Ideal (MvPolynomial (ι n) (Ol p))} {B : Subring (∀ n, MvPolynomial (κ n) (OE E))} {y : B →+* UltraproductAlgebraicClosure p U}
    (hP : ∀ n v, P' n v → P n (e n v)) (hI : ∀ n, (I' n).map (rename (e n)) ≤ I n) (h : SeqPt U P I B y) :
    SeqPt U P' I' (B.comap (renameSequence e)) (y.comp ((renameSequence e).restrict (B.comap (renameSequence e)) B fun _ hx => hx)) where
  con o := by
    obtain ⟨h1, h2⟩ := h.con o
    have hm : renameSequence e (fun n => (C (o n) : MvPolynomial (ι n) (OE E))) = fun n => (C (o n) : MvPolynomial (κ n) (OE E)) := by funext n; simp [renS_eq_rename]
    refine ⟨by rw [Subring.mem_comap, hm]; exact h1, ?_⟩
    rw [RingHom.comp_apply, ← h2]; congr 1; exact Subtype.ext hm
  var v hv := by
    rw [Subring.mem_comap]
    have hm : renameSequence e (fun n => (X (v n) : MvPolynomial (ι n) (OE E))) = fun n => (X (e n (v n)) : MvPolynomial (κ n) (OE E)) := by funext n; simp [renS_eq_rename]
    rw [hm]; exact h.var (fun n => e n (v n)) fun n => hP n _ (hv n)
  eqZeroOfEventuallyMem f hf := by
    rw [RingHom.comp_apply]
    apply h.eqZeroOfEventuallyMem
    filter_upwards [hf] with n hn
    show (rename (e n) (f.1 n)).map (integersInclusion E) ∈ I n
    rw [map_rename]
    exact hI n (Ideal.mem_map_of_mem _ hn)

variable {F : Fld} [NumberField F] [IsCMField F]

theorem map_inl_le {a b : ℕ} {S : Finset (Pl F)} (V : Ideal (HeckeRingGLAwayS p a S)) (V₂ : Ideal (HeckeRingGLAwayS p b S)) (k : ℕ) :
    (V ⊔ Ideal.span {(p : HeckeRingGLAwayS p a S) ^ k}).map (rename (Sum.inl : IxG a S → IxG a S ⊕ IxG b S)) ≤
      V.map (rename Sum.inl) ⊔ V₂.map (rename Sum.inr) ⊔ Ideal.span {(p : LeviHeckeRing p a b S) ^ k} := by
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_pow, map_natCast]
  exact sup_le_sup le_sup_left le_rfl

theorem map_inr_le {a b : ℕ} {S : Finset (Pl F)} (V : Ideal (HeckeRingGLAwayS p a S)) (V₂ : Ideal (HeckeRingGLAwayS p b S)) (k : ℕ) :
    (V₂ ⊔ Ideal.span {(p : HeckeRingGLAwayS p b S) ^ k}).map (rename (Sum.inr : IxG b S → IxG a S ⊕ IxG b S)) ≤
      V.map (rename Sum.inl) ⊔ V₂.map (rename Sum.inr) ⊔ Ideal.span {(p : LeviHeckeRing p a b S) ^ k} := by
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_pow, map_natCast]
  exact sup_le_sup le_sup_right le_rfl

theorem satL_T1 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (S : Finset (Pl F)) (w : Pl F)
    (hw : w ∉ S ∧ cP w ≠ w) (hq : ((qu p w : (Ol p)ˣ) : Ol p) = ((Ideal.absNorm w.asIdeal : ℕ) : Ol p)) :
    parabolicSatake p a b S (X (⟨w, hw.1, hw.2⟩, ⟨1, by omega⟩, true)) =
      ((Ideal.absNorm w.asIdeal : ℕ) : LeviHeckeRing p a b S) ^ b * X (Sum.inl (⟨w, hw.1, hw.2⟩, ⟨1, by omega⟩, true)) +
        X (Sum.inr (⟨w, hw.1, hw.2⟩, ⟨1, by omega⟩, true)) := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  rw [parabolicSatake, aeval_X]
  simp only [Finset.sum_range_succ']
  simp (disch := omega) only [if_neg, Finset.sum_const_zero, add_zero, zero_add, if_true]
  simp [tv, hw, hq]

theorem coe_qu_eq_absNorm {S : Finset (Pl F)} (hS : OkS p S) {w : Pl F} (hw : w ∉ S) :
    ((qu p w : (Ol p)ˣ) : Ol p) = ((Ideal.absNorm w.asIdeal : ℕ) : Ol p) :=
  ResidueCardCoefficient.val_normUnit_eq_absNorm w fun h => hw (hS.2 h)

theorem blkD_mono {K Γ : Type} [Field K] [Group Γ] {m : ℕ} {s : Γ →* Kˣ} {t : ℕ → Γ → K} {D D' Φ : Set Γ} {Yp : Γ → K}
    (hD : D' ⊆ D) (h : IsTwistedTraceBlockData m s t D Φ Yp) : IsTwistedTraceBlockData m s t D' Φ Yp := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, fun i hi g δ hδ => h3 i hi g δ (hD hδ), h4, h5⟩

theorem dn_sup_left (N₁ N₂ : ℕ → Fld) : GaloisSequences (F := F) (fun n => N₁ n ⊔ N₂ n) ⊆ GaloisSequences N₁ := by
  intro δ hδ n
  exact IntermediateField.fixingSubgroup_antitone le_sup_left (hδ n)

theorem dn_sup_right (N₁ N₂ : ℕ → Fld) : GaloisSequences (F := F) (fun n => N₁ n ⊔ N₂ n) ⊆ GaloisSequences N₂ := by
  intro δ hδ n
  exact IntermediateField.fixingSubgroup_antitone le_sup_right (hδ n)

theorem fd_sup (N₁ N₂ : ℕ → Fld) (h₁ : ∀ n, FiniteDimensional ℚ (N₁ n)) (h₂ : ∀ n, FiniteDimensional ℚ (N₂ n)) (n : ℕ) :
    FiniteDimensional ℚ (N₁ n ⊔ N₂ n : Fld) :=
  haveI := h₁ n; haveI := h₂ n; IntermediateField.finiteDimensional_sup _ _

end RenamingCompositumFields
end NormFunctor
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open WeightedShifting.BlockTraceLimitStatements
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting

theorem limTrOf_holds : WeightedShifting.LimTrOf := by
  intro hLy hBO hFA hCE hUO a b F iNF iCM p iP ι E₀ c j₀ S U iU E E' hE Kn k x J₁ J₂ iJ₁ iJ₂ X₁ X₂ ha hb hBase hBig hfin
    hS hU hK hLin hKill
  refine ⟨NormFunctor.UltraproductCharacterClass.charZero_ultraproductField hUO U hU, ?_⟩
  obtain ⟨χ, hχ⟩ := hCE F p
  obtain ⟨B, y, hSP, hY⟩ := hLy a b F p E₀ S U E E' hE Kn x (fun n =>
    (⨆ j ∈ Finset.Icc j₀ (j₀ + 2 * ((a + b : ℕ) : ℤ) + 1), (galoisPointVanishingIdeal p ι (X₁ n j)).map (siegelSatake p a (S n) j)).map (rename Sum.inl) ⊔
    (⨆ j ∈ Finset.Icc j₀ (j₀ + 2 * ((a + b : ℕ) : ℤ) + 1), (galoisPointVanishingIdeal p ι (X₂ n j)).map (siegelSatake p b (S n) j)).map (rename Sum.inr) ⊔
    Ideal.span {(p : LeviHeckeRing p a b (S n)) ^ k n}) hS hU hK hLin hKill
  have hSP₁ := NormFunctor.RenamingCompositumFields.seqPt_res (fun n => (Sum.inl : IxG a (S n) → IxG a (S n) ⊕ IxG b (S n)))
    (P' := fun n v => SpV E₀ v ∧ (v.2.1 : ℕ) ≠ 0)
    (I' := fun n => (⨆ j ∈ Finset.Icc j₀ (j₀ + 2 * ((a + b : ℕ) : ℤ) + 1), (galoisPointVanishingIdeal p ι (X₁ n j)).map (siegelSatake p a (S n) j)) ⊔
      Ideal.span {(p : HeckeRingGLAwayS p a (S n)) ^ k n}) (fun n v h => h) (fun n => NormFunctor.RenamingCompositumFields.map_inl_le _ _ _) hSP
  have hSP₂ := NormFunctor.RenamingCompositumFields.seqPt_res (fun n => (Sum.inr : IxG b (S n) → IxG a (S n) ⊕ IxG b (S n)))
    (P' := fun n v => SpV E₀ v ∧ (v.2.1 : ℕ) ≠ 0)
    (I' := fun n => (⨆ j ∈ Finset.Icc j₀ (j₀ + 2 * ((a + b : ℕ) : ℤ) + 1), (galoisPointVanishingIdeal p ι (X₂ n j)).map (siegelSatake p b (S n) j)) ⊔
      Ideal.span {(p : HeckeRingGLAwayS p b (S n)) ^ k n}) (fun n v h => h) (fun n => NormFunctor.RenamingCompositumFields.map_inr_le _ _ _) hSP
  have hs : ∀ (γ : ℕ → Gal F) (o : ℕ → Ol p), (∀ n, (o n : Ql p) = sQ χ (γ n) ^ 2) →
      ((NormFunctor.UltraproductCharacterClass.sU χ U γ : (UltraproductAlgebraicClosure p U)ˣ) : UltraproductAlgebraicClosure p U) = ultraproductClass U o := fun γ o h => NormFunctor.UltraproductCharacterClass.coe_sU_eq_clsU χ U γ o h
  obtain ⟨N₁, t₁, Yp₁, hN₁, hBD₁, hY₁⟩ := hBO a (a + b) b F p ι E₀ χ c j₀ S U E k J₁ iJ₁ X₁ _ _ (NormFunctor.UltraproductCharacterClass.sU χ U) ha
    (by omega) hBase hBig hχ hS hU hs hSP₁
  obtain ⟨N₂, t₂, Yp₂, hN₂, hBD₂, hY₂⟩ := hBO b (a + b) 0 F p ι E₀ χ c j₀ S U E k J₂ iJ₂ X₂ _ _ (NormFunctor.UltraproductCharacterClass.sU χ U) hb
    (by omega) hBase hBig hχ hS hU hs hSP₂
  refine ⟨NormFunctor.UltraproductCharacterClass.sU χ U, fun n => N₁ n ⊔ N₂ n, t₁, t₂, Yp₁, Yp₂, NormFunctor.RenamingCompositumFields.fd_sup N₁ N₂ hN₁ hN₂,
    NormFunctor.RenamingCompositumFields.blkD_mono (NormFunctor.RenamingCompositumFields.dn_sup_left N₁ N₂) hBD₁, NormFunctor.RenamingCompositumFields.blkD_mono (NormFunctor.RenamingCompositumFields.dn_sup_right N₁ N₂) hBD₂, ?_⟩
  intro w P φ o hw
  have hWc : ∀ n, w n ∉ S n ∧ cP (w n) ≠ w n ∧ UnitarySimilitudeShimura.SplitE E₀ (w n) ∧ ¬ p ^ (c + 1) ∣ Ideal.absNorm (w n).asIdeal ^ 2 - 1 :=
    fun n => (hw n).1
  have hw1 : ∀ n, w n ∉ S n ∧ cP (w n) ≠ w n := fun n => ⟨(hWc n).1, (hWc n).2.1⟩
  let v₁ : ∀ n, IxG a (S n) := fun n => (⟨w n, (hw1 n).1, (hw1 n).2⟩, ⟨1, by omega⟩, true)
  let v₂ : ∀ n, IxG b (S n) := fun n => (⟨w n, (hw1 n).1, (hw1 n).2⟩, ⟨1, by omega⟩, true)
  let v : ∀ n, IxG (a + b) (S n) := fun n => (⟨w n, (hw1 n).1, (hw1 n).2⟩, ⟨1, by omega⟩, true)
  have hm₁ := Subring.mul_mem _ (Subring.pow_mem _
    (hSP₁.con fun n => ((Ideal.absNorm (w n).asIdeal : ℕ) : OE E)).1 b)
    (hSP₁.var v₁ fun n => ⟨(hWc n).2.2.1, one_ne_zero⟩)
  have hm₂ := hSP₂.var v₂ fun n => ⟨(hWc n).2.2.1, one_ne_zero⟩
  have e₁ := hY₁ w P φ ⟨_, hm₁⟩ fun n => ⟨(hw n).1, (hw n).2.1, (hw n).2.2.1, by
    show ((C ((Ideal.absNorm (w n).asIdeal : ℕ) : OE E)) ^ b * X (v₁ n)).map (integersInclusion E) = _
    simp [tv, hw1 n, show 1 ≤ a by omega, v₁]⟩
  have e₂ := hY₂ w P φ ⟨_, hm₂⟩ fun n => ⟨(hw n).1, (hw n).2.1, (hw n).2.2.1, by
    show (X (v₂ n) : MvPolynomial (IxG b (S n)) (OE E)).map (integersInclusion E) = _
    simp [tv, hw1 n, show 1 ≤ b by omega, v₂]⟩
  rw [e₁, e₂, RingHom.comp_apply, RingHom.comp_apply, ← map_add]
  refine hY (fun n => X (v n)) _ o ?_ ?_ ?_
  · intro n u hu
    rw [vars_X, Finset.mem_singleton] at hu
    subst hu
    exact (hWc n).2.2.1
  · intro n
    have key : (NormFunctor.RenamingCompositumFields.renameSequence (fun n => (Sum.inl : IxG a (S n) → IxG a (S n) ⊕ IxG b (S n)))
        ((fun n => C ((Ideal.absNorm (w n).asIdeal : ℕ) : OE E)) ^ b * fun n => X (v₁ n)) n +
        NormFunctor.RenamingCompositumFields.renameSequence (fun n => (Sum.inr : IxG b (S n) → IxG a (S n) ⊕ IxG b (S n))) (fun n => X (v₂ n)) n).map (integersInclusion E) =
        parabolicSatake p a b (S n) ((X (v n) : MvPolynomial (IxG (a + b) (S n)) (OE E)).map (integersInclusion E)) := by
      rw [NormFunctor.RenamingCompositumFields.renS_eq_rename, NormFunctor.RenamingCompositumFields.renS_eq_rename, map_X,
        NormFunctor.RenamingCompositumFields.satL_T1 ha hb (S n) (w n) (hw1 n) (NormFunctor.RenamingCompositumFields.coe_qu_eq_absNorm (hS n) (hw1 n).1)]
      simp [v₁, v₂]
    exact key
  · intro n
    rw [(hw n).2.2.2]
    simp [xv, hw1 n, show 1 ≤ a + b by omega, v]

end WeightedShifting
end
end
