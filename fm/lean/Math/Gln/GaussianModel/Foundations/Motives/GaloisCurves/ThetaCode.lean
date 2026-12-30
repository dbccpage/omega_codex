import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Codes

noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Filter Topology Set Galois Rules MeasureTheory Integers
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (C : FullCurve D .line)

def bandTheta : Integers.Theta L :=
  have ht_eq t := C.ht_K_shift (w := 4) isOpenProfile_band₃ (by simp) (energy_band C) (Flow.line.real t)
  { primes := D
    A t := C.K 4 (Flow.line.shift (Flow.line.real t) (halfBandIndicator _))
    uniformContinuous := (C.uniformContinuous_K isOpenProfile_band₃ (by simp)).comp Flow.line.isometry_real.uniformContinuous
    ht_le := ⟨_, fun t => (ht_eq t).imp_right fun e => (e.trans (mul_comm ..)).le⟩
    exists_ne := ⟨0, 1, fun e => by
      have := congrArg ht e
      simp only [(ht_eq _).2, mul_left_inj' (ht_K_band_pos C).ne', Flow.exp_real, Real.exp_eq_exp, zero_ne_one] at this⟩
    congruent := by
      refine ⟨4, fun h h0 => C.eventually_good.mono fun p g t j _ => ?_⟩
      have e := integral_locDist_mul (C.K 4 (Flow.line.shift (Flow.line.real (t + j * Real.log p)) (halfBandIndicator _))) (C.K 4 (Flow.line.shift (Flow.line.real t) (halfBandIndicator _)))
        (D.div_nonneg p) (mul_pos (mul_pos h0 (Real.exp_pos t)) (log_prime_pos p))
      rw [D.divisorDegree_div, one_mul, ← integral_placesOver] at e
      refine e.ge.trans ((integral_mono_of_nonneg (.of_forall fun _ => locDist_nonneg ..) (integrable_const (4 * h)) ((C.crossing_shift g).mono fun v k => ?_)).trans (by simp))
      obtain l | l := le_total 1 h
      · exact (locDist_le_card ..).trans (by simp; linarith)
      have o := isOpenProfile_band₃.shift (Flow.line.real t)
      refine (locDist_shift_le (δ := 2 * h) isOpenProfile_band₃ (by positivity) (by simp [mass_halfBandIndicator]; linarith) ?_).trans (by simp only; linarith)
      convert k j 4 _ _ (o.smul (t := 1 + 2 * h) (by positivity)) o (band_isShort.shift _) (by simp [mass_halfBandIndicator]; linarith) _ (mul_pos h0 (Real.exp_pos t)) fun z n => ?_ using 2
      · exact funext fun z => congrArg (halfBandIndicator _) (Flow.line.ext (by simp [C.pos_frob]; ring))
      obtain ⟨a, b⟩ := pos_and_eq_one_of_halfBandIndicator_pos n
      simp only [Flow.pos_mul, Flow.pos_inv, Flow.pos_real] at a
      simp [Flow.shift, b, Flow.exp, div_le_iff₀ (Real.exp_pos _), mul_assoc, h0]; linarith }

theorem Inside.sameField [HasCopies L] {Θ : Integers.Theta L} {C : FullCurve D .line} (i : Inside Θ.cover.act (.ofHom (.id _)) C) : SameField Θ (bandTheta C) := by
  have e t : (bandTheta C).A t = Θ.cover.act (Flow.line.real t) (C.K 4 (halfBandIndicator _)) := (i.act _ isOpenProfile_band₃ (by simp)).symm
  refine ⟨le_antisymm (fieldOf_le.2 ⟨Θ.constants_le, fun t => by rw [e]; exact Θ.cover.act.mem _ (i.mem _ _)⟩) (i.le_fieldOf.trans_eq (congrArg fieldOf (funext e)).symm), fun u t => ?_⟩
  rw [e, e, Acts.apply_apply _ _ _ (i.mem _ _)]; rfl

end GaussianFoundations.Motives.GaloisCurveConstruction
