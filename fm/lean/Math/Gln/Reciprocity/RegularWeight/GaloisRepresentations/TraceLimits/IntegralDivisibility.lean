import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.MatricesFromTraces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AllWeights.PairSeparation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.GramDeterminantNorm
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open LocalLiftingRing (Cf OE)
noncomputable section
namespace WeightedShifting
namespace IntegerNormDivisibility
variable {p : ℕ} [Fact p.Prime]

theorem mem_closureIntegers_iff (x : Ql p) : x ∈ Ol p ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe]
  simp

theorem norm_integers_le_one {E : Cf p} (b : OE E) : ‖(b : Ql p)‖ ≤ 1 :=
  (mem_closureIntegers_iff _).1 (Subring.mem_inf.1 b.2).2

theorem norm_p_pos : 0 < ‖(p : Ql p)‖ := by
  rw [norm_pos_iff]
  exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem dvd_of_norm {E : Cf p} (z : OE E) (n : ℕ) (h : ‖(z : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ n) :
    ∃ w : OE E, z = (p : OE E) ^ n * w := by
  have hp : (p : Ql p) ^ n ≠ 0 := pow_ne_zero _ (norm_pos_iff.1 norm_p_pos)
  have m1 : (z : Ql p) / (p : Ql p) ^ n ∈ E := by
    refine div_mem (Subring.mem_inf.1 z.2).1 (pow_mem ?_ _)
    exact natCast_mem E p
  have m2 : (z : Ql p) / (p : Ql p) ^ n ∈ Ol p := by
    rw [mem_closureIntegers_iff, norm_div, norm_pow]
    exact div_le_one_of_le₀ h (by positivity)
  refine ⟨⟨_, Subring.mem_inf.2 ⟨m1, m2⟩⟩, Subtype.ext ?_⟩
  simp only [Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast]
  field_simp

theorem sQ_inv (χ : G →* ℤ_[p]ˣ) (h : G) : sQ χ h * sQ χ h⁻¹ = 1 := by
  unfold sQ
  rw [map_inv, ← map_mul, ← PadicInt.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, PadicInt.coe_one, map_one]

theorem zpow_K {E' : Cf p} {K : ℕ} (χ : G →* ℤ_[p]ˣ) (κ : G → (FramedDeformation.Trc E' K)ˣ)
    (hk : ∀ g, ∃ o : OE E', (κ g : FramedDeformation.Trc E' K) = NormFunctor.mkT E' K o ∧ (o : Ql p) = sQ χ g) (h : G) (n : ℤ) :
    ∃ c : OE E', ((κ h ^ n : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) = NormFunctor.mkT E' K c ∧ (c : Ql p) = sQ χ h ^ n := by
  obtain ⟨o, ho, ho'⟩ := hk h
  obtain ⟨o', ho2, ho2'⟩ := hk h⁻¹
  have hs : sQ χ h⁻¹ = (sQ χ h)⁻¹ := eq_inv_of_mul_eq_one_right (sQ_inv χ h)
  have hoo : o * o' = 1 := Subtype.ext (by
    rw [Subring.coe_mul, ho', ho2', Subring.coe_one]
    exact sQ_inv χ h)
  have hinv : (((κ h)⁻¹ : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) = NormFunctor.mkT E' K o' := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [ho, ← map_mul, hoo, map_one]
  cases n with
  | ofNat k =>
    refine ⟨o ^ k, ?_, ?_⟩
    · rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, ho, map_pow]
    · rw [Int.ofNat_eq_natCast, zpow_natCast, Subring.coe_pow, ho']
  | negSucc k =>
    refine ⟨o' ^ (k + 1), ?_, ?_⟩
    · rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, hinv, map_pow]
    · rw [zpow_negSucc, Subring.coe_pow, ho2', hs, inv_pow]

end IntegerNormDivisibility
end WeightedShifting
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open LocalLiftingRing (Cf OE)
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace PairSeparationEntry
variable {p : ℕ} [Fact p.Prime]

theorem entry {E E' : Cf p} (hE : E ≤ E') {K a m : ℕ} (F : Fld) (χ : G →* ℤ_[p]ˣ) (κ : G → (FramedDeformation.Trc E' K)ˣ)
    (hk : ∀ g, ∃ o : OE E', (κ g : FramedDeformation.Trc E' K) = NormFunctor.mkT E' K o ∧ (o : Ql p) = sQ χ g) (n : ℤ) (R : Rep m (Ol p))
    (ρ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (hN : RepCongruentModPrimePow F (a + 1) ρ R) (y : G →₀ OE E)
    (hy : ∀ h ∈ y.support, h ∈ Gal F) (T : Matrix (Fin m) (Fin m) (OE E))
    (hs : (y.sum fun h b => ((b : Ql p) * sQ χ h ^ n) • (AutomorphyLiftingStatement.gen R h).val) = ((p : Ql p) ^ a) • T.map ((↑) : OE E → Ql p))
    (r s : Fin m) : ∃ t : FramedDeformation.Trc E' K,
      (∑ h ∈ y.support, NormFunctor.mkT E' K (NormFunctor.incO hE (y h)) * ((κ h ^ n : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) * ρ h r s) =
        (p : FramedDeformation.Trc E' K) ^ a * NormFunctor.mkT E' K (NormFunctor.incO hE (T r s)) + (p : FramedDeformation.Trc E' K) ^ (a + 1) * t := by
  let c : G → OE E' := fun h => Classical.choose (IntegerNormDivisibility.zpow_K χ κ hk h n)
  have hc : ∀ h, ((κ h ^ n : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) = NormFunctor.mkT E' K (c h) ∧ (c h : Ql p) = sQ χ h ^ n :=
    fun h => Classical.choose_spec (IntegerNormDivisibility.zpow_K χ κ hk h n)
  let o : G → OE E' := fun h => if hh : h ∈ Gal F then Classical.choose (hN h hh r s) else 0
  have ho : ∀ h ∈ Gal F, NormFunctor.mkT E' K (o h) = ρ h r s ∧ Cg p (a + 1) (o h) ((AutomorphyLiftingStatement.gen R h).val r s) := by
    intro h hh
    simp only [o, dif_pos hh]
    exact Classical.choose_spec (hN h hh r s)
  have hs' : (∑ h ∈ y.support, ((y h : Ql p) * sQ χ h ^ n) * (AutomorphyLiftingStatement.gen R h).val r s) = (p : Ql p) ^ a * (T r s : Ql p) := by
    have := congrFun (congrFun hs r) s
    simpa [Finsupp.sum, Matrix.sum_apply] using this
  let z : OE E' := (∑ h ∈ y.support, NormFunctor.incO hE (y h) * c h * o h) - (p : OE E') ^ a * NormFunctor.incO hE (T r s)
  have hz : (z : Ql p) = ∑ h ∈ y.support, (y h : Ql p) * sQ χ h ^ n * ((o h : Ql p) - (AutomorphyLiftingStatement.gen R h).val r s) := by
    have e1 : (z : Ql p) = (∑ h ∈ y.support, (y h : Ql p) * (c h : Ql p) * (o h : Ql p)) - (p : Ql p) ^ a * (T r s : Ql p) := by
      simp [z, NormFunctor.incO]
      rfl
    rw [e1, ← hs', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [(hc h).2]
    ring
  have hn : ‖(z : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ (a + 1) := by
    rw [hz]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun h hh => ?_
    rw [norm_mul, norm_mul, ← (hc h).2]
    have h1 := IntegerNormDivisibility.norm_integers_le_one (y h)
    have h2 := IntegerNormDivisibility.norm_integers_le_one (c h)
    have h3 : ‖(o h : Ql p) - (AutomorphyLiftingStatement.gen R h).val r s‖ ≤ ‖(p : Ql p)‖ ^ (a + 1) := (ho h (hy h hh)).2
    calc ‖(y h : Ql p)‖ * ‖(c h : Ql p)‖ * ‖(o h : Ql p) - (AutomorphyLiftingStatement.gen R h).val r s‖ ≤ 1 * 1 * ‖(p : Ql p)‖ ^ (a + 1) := by
          gcongr
      _ = _ := by ring
  obtain ⟨w, hw⟩ := IntegerNormDivisibility.dvd_of_norm z (a + 1) hn
  refine ⟨NormFunctor.mkT E' K w, ?_⟩
  have e2 : (∑ h ∈ y.support, NormFunctor.mkT E' K (NormFunctor.incO hE (y h)) * ((κ h ^ n : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) * ρ h r s) =
      NormFunctor.mkT E' K (∑ h ∈ y.support, NormFunctor.incO hE (y h) * c h * o h) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [map_mul, map_mul, (hc h).1, (ho h (hy h hh)).1]
  have e3 : (∑ h ∈ y.support, NormFunctor.incO hE (y h) * c h * o h) = (p : OE E') ^ a * NormFunctor.incO hE (T r s) + (p : OE E') ^ (a + 1) * w := by
    rw [← hw]
    simp [z]
  rw [e2, e3, map_add, map_mul, map_mul, map_pow, map_pow, map_natCast]

end PairSeparationEntry
end WeightedShifting
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open LocalLiftingRing (Cf OE)
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ReductionApproximation
variable {p : ℕ} [Fact p.Prime]

def integersToTruncation₂ {E E' : Cf p} (hE : E ≤ E') (K : ℕ) : OE E →+* FramedDeformation.Trc E' K := (NormFunctor.mkT E' K).comp (NormFunctor.incO hE)

theorem approx {E E' : Cf p} (hE : E ≤ E') {K a m : ℕ} (F : Fld) (χ : G →* ℤ_[p]ˣ) (κ : G → (FramedDeformation.Trc E' K)ˣ)
    (hk : ∀ g, ∃ o : OE E', (κ g : FramedDeformation.Trc E' K) = NormFunctor.mkT E' K o ∧ (o : Ql p) = sQ χ g) (n : ℤ) (R : Rep m (Ol p))
    (ρ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (hN : RepCongruentModPrimePow F (a + 1) ρ R) (y : G →₀ OE E)
    (hy : ∀ h ∈ y.support, h ∈ Gal F) (T : Matrix (Fin m) (Fin m) (OE E))
    (hs : (y.sum fun h b => ((b : Ql p) * sQ χ h ^ n) • (AutomorphyLiftingStatement.gen R h).val) = ((p : Ql p) ^ a) • T.map ((↑) : OE E → Ql p)) :
    ∃ Z : Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K),
      ((y.mapRange (integersToTruncation₂ hE K) (map_zero _)).sum fun h b => (b * ((κ h ^ n : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K)) • ρ h) =
        ((p : FramedDeformation.Trc E' K) ^ a) • T.map (integersToTruncation₂ hE K) + ((p : FramedDeformation.Trc E' K) ^ (a + 1)) • Z := by
  have key := fun r s => PairSeparationEntry.entry hE F χ κ hk n R ρ hN y hy T hs r s
  refine ⟨Matrix.of fun r s => Classical.choose (key r s), ?_⟩
  ext r s
  rw [Finsupp.sum_mapRange_index (fun h => by simp)]
  simp only [Finsupp.sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.map_apply,
    Matrix.of_apply]
  exact Classical.choose_spec (key r s)

end ReductionApproximation
end WeightedShifting
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open LocalLiftingRing (Cf OE)
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace LinearCombinationSpan
variable {p : ℕ} [Fact p.Prime] {E' : Cf p} {K m : ℕ}

def twistedPairLinearCombination (ρ ρ₂ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (κ : G → (FramedDeformation.Trc E' K)ˣ) (j : ℤ) :
    (G →₀ FramedDeformation.Trc E' K) →ₗ[FramedDeformation.Trc E' K] Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K) × Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K) :=
  Finsupp.linearCombination (FramedDeformation.Trc E' K) fun h =>
    ((((κ h ^ ((m : ℤ) + j) : (FramedDeformation.Trc E' K)ˣ)) : FramedDeformation.Trc E' K) • ρ h, (((κ h ^ (-j) : (FramedDeformation.Trc E' K)ˣ)) : FramedDeformation.Trc E' K) • ρ₂ h)

def spP (F : Fld) (ρ ρ₂ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (κ : G → (FramedDeformation.Trc E' K)ˣ) (j : ℤ) :
    Submodule (FramedDeformation.Trc E' K) (Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K) × Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) :=
  (Finsupp.supported (FramedDeformation.Trc E' K) (FramedDeformation.Trc E' K) ((Gal F : Subgroup G) : Set G)).map (twistedPairLinearCombination ρ ρ₂ κ j)

theorem twistedPairLinearCombination_eq (ρ ρ₂ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (κ : G → (FramedDeformation.Trc E' K)ˣ) (j : ℤ) (y : G →₀ FramedDeformation.Trc E' K) :
    twistedPairLinearCombination ρ ρ₂ κ j y = ((y.sum fun h b => (b * (κ h ^ ((m : ℤ) + j) : (FramedDeformation.Trc E' K)ˣ)) • ρ h),
      (y.sum fun h b => (b * (κ h ^ (-j) : (FramedDeformation.Trc E' K)ˣ)) • ρ₂ h)) := by
  unfold twistedPairLinearCombination
  rw [Finsupp.linearCombination_apply]
  refine Prod.ext ?_ ?_ <;> simp [Finsupp.sum, Prod.fst_sum, Prod.snd_sum, smul_smul]

theorem twistedPairLinearCombination_mem_span (F : Fld) (ρ ρ₂ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (κ : G → (FramedDeformation.Trc E' K)ˣ) (j : ℤ)
    (y : G →₀ FramedDeformation.Trc E' K) (hy : ∀ h ∈ y.support, h ∈ Gal F) : twistedPairLinearCombination ρ ρ₂ κ j y ∈ spP F ρ ρ₂ κ j :=
  Submodule.mem_map_of_mem ((Finsupp.mem_supported _ _).2 fun h hh => hy h hh)

theorem of_mem (F : Fld) (ρ ρ₂ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (κ : G → (FramedDeformation.Trc E' K)ˣ) (j : ℤ)
    (v : Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K) × Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (hv : v ∈ spP F ρ ρ₂ κ j) :
    ∃ y : G →₀ FramedDeformation.Trc E' K, (∀ h ∈ y.support, h ∈ Gal F) ∧
      (y.sum fun h b => (b * (κ h ^ ((m : ℤ) + j) : (FramedDeformation.Trc E' K)ˣ)) • ρ h) = v.1 ∧
      (y.sum fun h b => (b * (κ h ^ (-j) : (FramedDeformation.Trc E' K)ˣ)) • ρ₂ h) = v.2 := by
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hv
  refine ⟨y, fun h hh => (Finsupp.mem_supported _ _).1 hy hh, ?_, ?_⟩ <;> rw [twistedPairLinearCombination_eq]

theorem map_single {E : Cf p} (hE : E ≤ E') (r s : Fin m) :
    (Matrix.single r s (1 : OE E)).map (ReductionApproximation.integersToTruncation₂ hE K) = Matrix.single r s 1 := by
  ext i k
  simp only [Matrix.map_apply, Matrix.single_apply]
  split_ifs <;> simp

end LinearCombinationSpan
end WeightedShifting
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open LocalLiftingRing (Cf OE)
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace TruncationPrimePowerZero
variable {p : ℕ} [Fact p.Prime]

theorem p_nil (E' : Cf p) (K : ℕ) : (p : FramedDeformation.Trc E' K) ^ K = 0 := by
  rw [← map_natCast (NormFunctor.mkT E' K) p, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)

end TruncationPrimePowerZero

theorem pairSep_holds : PairSep := by
  intro m F p _ χ a K E E' R' R₂ ρ ρ₂ κ j hE hT hseed hN1 hN2
  have hk := hT.hk
  have gen : ∀ x, x ∈ NilpotentApproximation.approxColonSubmodule (LinearCombinationSpan.spP F ρ ρ₂ κ j) ((p : FramedDeformation.Trc E' K) ^ a)
      ((p : FramedDeformation.Trc E' K) * (p : FramedDeformation.Trc E' K) ^ a) := by
    apply NilpotentApproximation.all_of_units
    · intro r s
      obtain ⟨y, hy, h1, h2⟩ := hseed (Matrix.single r s 1) 0
      obtain ⟨Z1, e1⟩ := ReductionApproximation.approx hE F χ κ hk ((m : ℤ) + j) R' ρ hN1 y hy _ h1
      obtain ⟨Z2, e2⟩ := ReductionApproximation.approx hE F χ κ hk (-j) R₂ ρ₂ hN2 y hy _ h2
      refine ⟨_, LinearCombinationSpan.twistedPairLinearCombination_mem_span F ρ ρ₂ κ j (y.mapRange (ReductionApproximation.integersToTruncation₂ hE K) (map_zero _))
        (fun h hh => hy h (Finsupp.support_mapRange hh)), (-Z1, -Z2), ?_⟩
      rw [LinearCombinationSpan.twistedPairLinearCombination_eq, e1, e2, LinearCombinationSpan.map_single, Matrix.map_zero _ (map_zero _), ← pow_succ']
      refine Prod.ext ?_ ?_ <;> simp [smul_neg]
    · intro r s
      obtain ⟨y, hy, h1, h2⟩ := hseed 0 (Matrix.single r s 1)
      obtain ⟨Z1, e1⟩ := ReductionApproximation.approx hE F χ κ hk ((m : ℤ) + j) R' ρ hN1 y hy _ h1
      obtain ⟨Z2, e2⟩ := ReductionApproximation.approx hE F χ κ hk (-j) R₂ ρ₂ hN2 y hy _ h2
      refine ⟨_, LinearCombinationSpan.twistedPairLinearCombination_mem_span F ρ ρ₂ κ j (y.mapRange (ReductionApproximation.integersToTruncation₂ hE K) (map_zero _))
        (fun h hh => hy h (Finsupp.support_mapRange hh)), (-Z1, -Z2), ?_⟩
      rw [LinearCombinationSpan.twistedPairLinearCombination_eq, e1, e2, LinearCombinationSpan.map_single, Matrix.map_zero _ (map_zero _), ← pow_succ']
      refine Prod.ext ?_ ?_ <;> simp [smul_neg]
  intro X Y
  obtain ⟨y, hy, h1, h2⟩ := LinearCombinationSpan.of_mem F ρ ρ₂ κ j _
    (NilpotentApproximation.of_nil _ _ _ K (TruncationPrimePowerZero.p_nil E' K) gen (X, Y))
  exact ⟨y, hy, h1, h2⟩

end WeightedShifting

end
end
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace WeightedShifting
namespace CoordinatesFromTraceData
section
open ReproducingFormulaEvaluation ReproducingFormulaEvaluation ReproducingFormulaEvaluation ReproducingFormulaEvaluation GramInverseGenerators ReproducingData GramInverseGenerators ReproducingData ReproducingData ReproducingEvaluationBounds ReproducingEvaluationBounds GramInverseGenerators ReproducingEvaluationBounds
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {H : Type} [Group H] {D : Dat p m H} {K M : ℕ}

theorem dvd_of_F {E' : Cf p} {N r : ℕ} (o o' : OE E') (h : ‖toF E' o - toF E' o'‖ ≤ ‖(p : Ql p)‖ ^ r) :
    (p : FramedDeformation.Trc E' N) ^ r ∣ NormFunctor.mkT E' N o - NormFunctor.mkT E' N o' := by
  have hd : ((p : OE E') ^ r) ∣ (o - o') := LocalLiftingRing.dvd_of_norm (by push_cast; exact pow_ne_zero _ LocalLiftingRing.l_ne)
    (by push_cast; rw [norm_pow]; exact h)
  have := map_dvd (NormFunctor.mkT E' N) hd
  rwa [map_pow, map_natCast, map_sub] at this

theorem mapMatrix_matrixUnitOfPair {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (I : Fin m × Fin m) :
    f.mapMatrix (matrixUnitOfPair I) = matrixUnitOfPair I := by
  ext i j; simp only [matrixUnitOfPair, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.single_apply]; split_ifs <;> simp

theorem integersToField_injective {E' : Cf p} {o o' : OE E'} (h : toF E' o = toF E' o') : o = o' :=
  Subtype.ext (congrArg (fun x : E' => (x : Ql p)) h)

theorem norm_p_pow_sub_three_le_sub_six (hy : Hy D K M) : ‖(p : Ql p)‖ ^ (M - 3 * D.a₀) ≤ ‖(p : Ql p)‖ ^ (M - 6 * D.a₀) := norm_p_pow_le_of_le (by omega)

abbrev unitMatrixProduct (I J : Fin m × Fin m) : Matrix (Fin m) (Fin m) (OE D.E') := matrixUnitOfPair I * matrixUnitOfPair J

theorem matrixUnitOfPair_mul_eq_mk_unitMatrixProduct (I J : Fin m × Fin m) (N : ℕ) (L : Fin m × Fin m) :
    (matrixUnitOfPair I * matrixUnitOfPair J : Matrix (Fin m) (Fin m) (FramedDeformation.Trc D.E' N)) L.1 L.2 = NormFunctor.mkT D.E' N ((unitMatrixProduct (D := D) I J) L.1 L.2) := by
  rw [← mapMatrix_matrixUnitOfPair (NormFunctor.mkT D.E' N) I, ← mapMatrix_matrixUnitOfPair (NormFunctor.mkT D.E' N) J, ← map_mul]; rfl

theorem integersToField_unitMatrixProduct (I J : Fin m × Fin m) (L : Fin m × Fin m) :
    toF D.E' ((unitMatrixProduct (D := D) I J) L.1 L.2) = (MatrixUnit D I * MatrixUnit D J) L.1 L.2 := by
  rw [show MatrixUnit D I * MatrixUnit D J = (toF D.E').mapMatrix (unitMatrixProduct (D := D) I J) by rw [map_mul, mapMatrix_matrixUnitOfPair, mapMatrix_matrixUnitOfPair]; rfl]; rfl

theorem hs_A (hy : Hy D K M) (I J L : Fin m × Fin m) :
    (p : FramedDeformation.Trc D.E' (K - 6 * D.a₀)) ^ (M - 6 * D.a₀) ∣
      sA hy I J L - (matrixUnitOfPair I * matrixUnitOfPair J : Matrix (Fin m) (Fin m) (FramedDeformation.Trc D.E' (K - 6 * D.a₀))) L.1 L.2 := by
  rw [matrixUnitOfPair_mul_eq_mk_unitMatrixProduct]; refine dvd_of_F _ _ ?_
  rw [integersToField_unitMatrixProduct]; exact (str_close hy I J L).trans (norm_p_pow_sub_three_le_sub_six hy)

theorem co_R (hy : Hy D K M) (g : H) (i j : Fin m) :
    (p : FramedDeformation.Trc D.E' (K - 6 * D.a₀)) ^ (M - 6 * D.a₀) ∣
      matrixOfCoordinates (cA hy g) i j - ((D.R' g).map fun o => NormFunctor.mkT D.E' (K - 6 * D.a₀) (NormFunctor.incO D.hE o)) i j :=
  dvd_of_F _ _ ((co_close hy g (i, j)).trans (norm_p_pow_sub_three_le_sub_six hy))

theorem co_sep (hy : Hy D K M) (g g' : H) (h : ∀ z, Cg p K (D.a (g * z)) (D.a (g' * z))) :
    matrixOfCoordinates (cA hy g) = matrixOfCoordinates (cA hy g') := by
  have hK := hy.hMK; have hM := hy.hM
  congr 1; funext I
  refine mk_eq_F _ _ ?_
  have := t_sep (core hy) g g' (pow_nonneg (norm_nonneg _) K) h I
  rw [← pow_one (InvPrimePowWeight D), weight_pow_mul_norm_prime_pow D 1 K (by omega)] at this
  exact this.trans (norm_p_pow_le_of_le (by omega))
end

section
open ReproducingFormulaEvaluation ReproducingFormulaEvaluation ReproducingFormulaEvaluation ReproducingFormulaEvaluation GramInverseGenerators ReproducingData GramInverseGenerators ReproducingData ReproducingData ReproducingEvaluationBounds ReproducingEvaluationBounds GramInverseGenerators ReproducingEvaluationBounds
  CoordinatesFromTraceData
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {H : Type} [Group H] {D : Dat p m H} {K M : ℕ}

theorem sum_c (I : Fin m × Fin m) : ∑ k, cF D I k • groupBasisElement (D.g₀ k) = qa D • fv D I := by
  rw [fv, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, ChangeOfBasisMatrix, Matrix.of_apply, mul_inv_cancel_left₀ (qa_ne_zero D)]

theorem unit_eq {R : Type} [CommRing R] (I L : Fin m × Fin m) :
    (matrixUnitOfPair I : Matrix (Fin m) (Fin m) R) L.1 L.2 = (Pi.single I 1 : Fin m × Fin m → R) L := by
  rw [matrixUnitOfPair, Matrix.single_apply, Pi.single_apply]
  by_cases h : L = I
  · subst h; simp
  · have : ¬ (I.1 = L.1 ∧ I.2 = L.2) := fun h' => h (Prod.ext h'.1.symm h'.2.symm)
    simp [h, this]

theorem sum_smul_matrixOfCoordinates_eq_smul_matrixUnit (hy : Hy D K M) (I : Fin m × Fin m) :
    ∑ k, NormFunctor.mkT D.E' (K - 6 * D.a₀) (NormFunctor.incO D.hE (D.c I.1 I.2 k)) • matrixOfCoordinates (cA hy (D.g₀ k)) =
      (p : FramedDeformation.Trc D.E' (K - 6 * D.a₀)) ^ D.a₀ • matrixUnitOfPair I := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, matrixOfCoordinates, Matrix.of_apply, cA]
  rw [← mapMatrix_matrixUnitOfPair (NormFunctor.mkT D.E' (K - 6 * D.a₀)) I, RingHom.mapMatrix_apply, Matrix.map_apply, ← map_natCast
    (NormFunctor.mkT D.E' (K - 6 * D.a₀)) p, ← map_pow, ← map_mul]
  simp only [← map_mul, ← map_sum]
  congr 1
  apply integersToField_injective
  simp only [map_sum, map_mul, map_pow, map_natCast, coO, integersToField_ofField]
  rw [show (toF D.E') ((matrixUnitOfPair I : Matrix (Fin m) (Fin m) (OE D.E')) i j) = (matrixUnitOfPair I : Matrix (Fin m) (Fin m) D.E') i j
    by rw [← mapMatrix_matrixUnitOfPair (toF D.E') I]; rfl]
  have e1 : ∀ k, toF D.E' (NormFunctor.incO D.hE (D.c I.1 I.2 k)) = cF D I k := fun k => rfl
  simp only [e1]
  rw [show (i, j) = ((i, j) : Fin m × Fin m) from rfl]
  have := unit_eq (R := D.E') I (i, j)
  simp only at this
  rw [this, ← psi_f (core hy) I]
  have h2 := congrFun (congrArg (psD D) (sum_c (D := D) I)) (i, j)
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
  exact h2

theorem mat_sum {R : Type} [CommRing R] (X : Matrix (Fin m) (Fin m) R) :
    X = ∑ I : Fin m × Fin m, X I.1 I.2 • (matrixUnitOfPair I : Matrix (Fin m) (Fin m) R) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => single_one_smul a b _

theorem exists_sum_smul_matrixOfCoordinates_eq_pow_smul (hy : Hy D K M) (X : Matrix (Fin m) (Fin m) (FramedDeformation.Trc D.E' (K - 6 * D.a₀))) :
    ∃ y : H →₀ FramedDeformation.Trc D.E' (K - 6 * D.a₀), (y.sum fun h b => b • matrixOfCoordinates (cA hy h)) =
      (p : FramedDeformation.Trc D.E' (K - 6 * D.a₀)) ^ D.a₀ • X := by
  refine ⟨∑ I : Fin m × Fin m, ∑ k, Finsupp.single (D.g₀ k)
    (X I.1 I.2 * NormFunctor.mkT D.E' (K - 6 * D.a₀) (NormFunctor.incO D.hE (D.c I.1 I.2 k))), ?_⟩
  have ht0 : ∀ h, (0 : FramedDeformation.Trc D.E' (K - 6 * D.a₀)) • matrixOfCoordinates (cA hy h) = 0 := fun h => zero_smul _ _
  have hta : ∀ h (b₁ b₂ : FramedDeformation.Trc D.E' (K - 6 * D.a₀)),
      (b₁ + b₂) • matrixOfCoordinates (cA hy h) = b₁ • matrixOfCoordinates (cA hy h) + b₂ • matrixOfCoordinates (cA hy h) := fun h b₁ b₂ => add_smul _ _ _
  rw [← Finsupp.sum_finsetSum_index ht0 hta]
  rw [Finset.sum_congr rfl fun I _ =>
    (Finsupp.sum_finsetSum_index (h := fun h b => b • matrixOfCoordinates (cA hy h)) ht0 hta).symm]
  have e : ∀ (I : Fin m × Fin m) k, (Finsupp.single (D.g₀ k)
      (X I.1 I.2 * NormFunctor.mkT D.E' (K - 6 * D.a₀) (NormFunctor.incO D.hE (D.c I.1 I.2 k)))).sum
      (fun h b => b • matrixOfCoordinates (cA hy h)) = X I.1 I.2 • (NormFunctor.mkT D.E' (K - 6 * D.a₀) (NormFunctor.incO D.hE (D.c I.1 I.2 k)) •
      matrixOfCoordinates (cA hy (D.g₀ k))) := fun I k => by rw [Finsupp.sum_single_index (ht0 _), mul_smul]
  rw [Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun k _ => e I k]
  rw [Finset.sum_congr rfl fun I _ => (Finset.smul_sum).symm]
  rw [Finset.sum_congr rfl fun I _ => by rw [sum_smul_matrixOfCoordinates_eq_smul_matrixUnit hy I, smul_comm]]
  conv_rhs => rw [mat_sum X, Finset.smul_sum]
end

section
open ReproducingData ReproducingData GramInverseGenerators ReproducingEvaluationBounds CoordinatesFromTraceData CoordinatesFromTraceData

theorem exists_coordinates_of_trace_data {p : ℕ} [Fact p.Prime] {m : ℕ} {H : Type} [Group H] (D : Dat p m H) (i₀ : Fin m)
    {K M : ℕ} (hy : Hy D K M) :
    ∃ co Λ Q lam, DeformedRegularRepresentation i₀ ((p : FramedDeformation.Trc D.E' (K - 6 * D.a₀)) ^ (M - 6 * D.a₀)) ((p : FramedDeformation.Trc D.E' (K - 6 * D.a₀)) ^ D.a₀)
        (fun g => NormFunctor.mkT D.E' (K - 6 * D.a₀) (D.a g)) co Λ Q lam ∧
      (∀ g, MCg ((p : FramedDeformation.Trc D.E' (K - 6 * D.a₀)) ^ (M - 6 * D.a₀)) (co g)
        ((D.R' g).map fun o => NormFunctor.mkT D.E' (K - 6 * D.a₀) (NormFunctor.incO D.hE o))) ∧
      ∀ g g', (∀ h, Cg p K (D.a (g * h)) (D.a (g' * h))) → co g = co g' := by
  refine ⟨fun g => matrixOfCoordinates (cA hy g), structureConstantMul (sA hy), qL (qA hy i₀),
    coordinateFunctional (fun I => NormFunctor.mkT D.E' (K - 6 * D.a₀) (integralTraceFunctional hy I)), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun x y => structureConstantMul_eq_mul _ _ _ _ (mul_h hy x y)
  · exact structureConstantMul_eq_one _ _ (one_h hy)
  · exact fun X Y i j => dvd_structureConstantMul_sub_mul _ _ (hs_A hy) X Y i j
  · exact fun x => qL_mul_lamL_comm _ _ _ (commute_leftMulStructureMatrix hy i₀ x)
  · exact fun Y i j => dvd_sub_mul_single_apply _ i₀ _ (fun J L => hs_A hy J (i₀, i₀) L) Y i j
  · exact fun x => val_h hy x
  · exact fun X => exists_sum_smul_matrixOfCoordinates_eq_pow_smul hy X
  · exact fun g i j => co_R hy g i j
  · exact fun g g' h => co_sep hy g g' h
end
end CoordinatesFromTraceData

theorem regularDataOfReproducingFormula_holds : RegularDataOfReproducingFormula := by
  intro p _ m a₀ i₀ H _ E R' g₀ hG c hc E' hE K M a hM hMK hTr hrep
  exact CoordinatesFromTraceData.exists_coordinates_of_trace_data ⟨E, E', hE, a₀, R', g₀, c, a⟩ i₀ ⟨hc, hM, hMK, hTr.1, hTr.2.2.2, hG, hrep⟩

end WeightedShifting

end
end
