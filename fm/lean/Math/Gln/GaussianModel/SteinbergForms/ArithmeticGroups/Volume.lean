import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.LatticeLevels
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.UnramifiedCharacters

namespace SteinbergForms

open NumberField Filter Topology MeasureTheory Function
open scoped MatrixGroups Pointwise

set_option linter.unusedSectionVars false

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {S : Finset (GaussianFoundations.Ideles.Place F)}

theorem modulus_central_eq (z : (Away S)ˣ) : modulus (central (B := B) z) = GaussianFoundations.Ideles.inorm (Away.idele z) ^ n := by
  simp [modulus, show unitReducedNorm (central z) = z ^ n from Units.ext (by simp)]

theorem measure_image_of_central {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [Nonempty X] [LocallyCompactSpace X] (μ : Measure X)
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] (f : (Alg B (Away S))ˣ → X → X) (c : Continuous (uncurry f)) (one : ∀ x, f 1 x = x)
    (mul : ∀ a b x, f (a * b) x = f a (f b x)) (k : ∀ h, ∃ c : NNReal, ∀ s, μ (f h '' s) = c * μ s) (j : ℕ)
    (z : ∀ z s, μ (f (central z) '' s) = .ofReal (modulus (central (B := B) z) ^ j) * μ s) (h s) : μ (f h '' s) = .ofReal (modulus h ^ j) * μ s := by
  obtain ⟨χ, k⟩ := SteinbergRankThree.Haar.exists_char μ one mul k
  have e := congrArg ENNReal.toReal (SteinbergRankThree.Haar.cancel μ fun s => (k _ s).symm.trans (z (unitReducedNorm h) s))
  rw [char_central_unitReducedNorm χ fun _ => SteinbergRankThree.Haar.char_eq_one μ c k isCompact_level, ENNReal.toReal_ofReal (pow_pos (modulus_pos _) _).le,
    modulus_central_eq, pow_right_comm] at e
  rw [k, ← (pow_left_inj₀ (χ h).coe_nonneg (pow_pos (modulus_pos h) j).le n_ne_zero).1 e, ENNReal.ofReal_coe_nnreal]

theorem Addr.volume_mul_left (h : (Alg B (Away S))ˣ) (s : Set (Alg B (Away S))) : volume ((h.1 * ·) '' s) = .ofReal (modulus h ^ n) * volume s :=
  measure_image_of_central volume (fun h x => h.1 * x) (by fun_prop) one_mul (fun _ _ => mul_assoc _ _)
    (fun h => SteinbergRankThree.Haar.exists_add_factor _ (DistribMulAction.toAddEquiv (Alg B (Away S)) h) (continuous_const_mul h.1) (continuous_const_mul h⁻¹.1)) n
    (fun z s => by simpa only [modulus_central_eq, ← pow_mul, val_central, Algebra.smul_def] using volume_smul z s) h s

theorem Addr.volume_conj (h : (Alg B (Away S))ˣ) (s : Set (Alg B (Away S))) : volume ((h.1 * · * h⁻¹.1) '' s) = volume s :=
  (measure_image_of_central volume (fun h x => h.1 * x * h⁻¹.1) (by fun_prop) (by simp) (by simp [mul_assoc])
    (fun h => SteinbergRankThree.Haar.exists_add_factor _ (DistribMulAction.toAddEquiv (Alg B (Away S)) (ConjAct.toConjAct h))
      ((continuous_const_mul h.1).mul_const h⁻¹.1) ((continuous_const_mul h⁻¹.1).mul_const h.1)) 0
    (fun z s => by simp only [show ∀ x : Alg B _, (central z).1 * x = x * (central z).1 from Algebra.commutes _, Units.mul_inv_cancel_right]; simp) h s).trans (by simp)

theorem Addr.volume_mul_right (h : (Alg B (Away S))ˣ) (s : Set (Alg B (Away S))) : volume ((· * h.1) '' s) = .ofReal (modulus h ^ n) * volume s := by
  rw [← volume_conj h, ← volume_mul_left, Set.image_image]
  simp only [mul_assoc, Units.mul_inv, mul_one]

theorem G.volume_conj (h : (Alg B (Away S))ˣ) (s : Set (NormOneGroup B (Away S))) : volume (G.conj h '' s) = volume s :=
  have c (h : (Alg B (Away S))ˣ) : Continuous (G.conj h) := continuous_conj continuous_const continuous_id
  have e (z) (g : NormOneGroup B (Away S)) : G.conj (central z) g = g := Subtype.ext (mul_inv_eq_iff_eq_mul.2 (Units.ext (Algebra.commutes ..)))
  (measure_image_of_central volume (G.conj ·) (continuous_conj continuous_fst continuous_snd) (by simp) (by simp)
    (fun h => SteinbergRankThree.Haar.exists_factor _ _ (c h) (by simpa using c h⁻¹)) 0 (by simp [e]) h s).trans (by simp)

instance G.isMulRightInvariant : (volume : Measure (NormOneGroup B (Away S))).IsMulRightInvariant := SteinbergRankThree.Haar.isMulRightInvariant _ fun g => volume_conj g.1
instance G.isInvInvariant : (volume : Measure (NormOneGroup B (Away S))).IsInvInvariant := SteinbergRankThree.Haar.isInvInvariant _

theorem G.measurePreserving_conj (h : (Alg B (Away S))ˣ) : MeasurePreserving (G.conj h) :=
  have m : Measurable (G.conj h) := (continuous_conj continuous_const continuous_id).measurable
  ⟨m, Measure.ext fun s k => by rw [Measure.map_apply m k, ← volume_conj h, (G.conj h).surjective.image_preimage]⟩

end SteinbergForms
