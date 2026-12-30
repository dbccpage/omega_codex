import Gln.GaussianModel.Foundations.Integers.Defs
import Gln.GaussianModel.Foundations.LargeExtensions.TiltedSlopes
import Gln.GaussianModel.Foundations.Integers.PrimeIntervals
import Gln.GaussianModel.Foundations.CodesAndCurves.Translation

noncomputable section
namespace GaussianFoundations
open Lin.Sub Filter Topology Galois MeasureTheory
variable {L L' : Lin} [World L] [World L'] {ι : Type} [Finite ι]

namespace Integers

@[simps] def Theta.map (Θ : Theta L) (φ : WeakExt L L') : Theta L' where
  primes := φ.primes Θ.primes
  A t := φ (Θ.A t)
  uniformContinuous := φ.isometry.uniformContinuous.comp Θ.uniformContinuous
  ht_le := Θ.ht_le.imp fun _ h t => (φ.ht_le (h t).1).imp_right (·.trans (h t).2)
  congruent := by simpa only [φ.primes_div, ← map_smul, φ.distAt_eq] using Θ.congruent
  exists_ne := by simpa using Θ.exists_ne

variable [PrimeNumbers] (Θ : Theta L)

@[reducible] def ratPrimes : Primes .line where
  P := Nat.Primes
  cls p := Flow.line.real (Real.log p)
  pos_pos := log_prime_pos
  tendsto_pos := tendsto_log_prime
  equidistributed f c s := by
    let e : Flow.line ≃ₜ ℝ := .refl _
    convert (PrimeNumbers.out (f ∘ e.symm) (c.comp e.symm.continuous) (s.comp_homeomorph _)).comp (tendsto_comap (f := Flow.line.pos)) using 2
    · simp only [Flow.exp_real, Real.exp_log (prime_pos _)]; rfl
    · exact Flow.line.measurePreserving_pos.integral_comp e.measurableEmbedding (f ∘ e.symm)

namespace Theta

@[simps A toPrimeDivisors] def code : Code L ratPrimes where
  toPrimeDivisors := Θ.primes
  A z := Θ.A (Flow.line.pos z)
  bdl _ := (Θ.ht_le.choose_spec _).1
  uniformContinuous := Θ.uniformContinuous
  ht_le := Θ.ht_le.imp fun _ h _ => (h _).2
  congruent ε e := by
    obtain ⟨C, k⟩ := Θ.congruent
    obtain ⟨h, p, l⟩ := exists_pos_mul_lt e C
    exact ⟨h, p, (k h p).mono fun q k z => by simpa [Flow.exp] using (k (Flow.line.pos z) 1 le_rfl).trans l.le⟩
  exists_ne := Θ.exists_ne

theorem lipschitz : Θ.code.Lipschitz :=
  Θ.congruent.imp fun _ k h p => (k h p).mono fun q k z j l => by simpa [Flow.exp] using k (Flow.line.pos z) j l

theorem faithful : Θ.code.Faithful := fun _ h _ => h

theorem mem_symmetries (u) : u ∈ symmetries Θ.code.A := Integers.mem_symmetries fun _ g z _ n => Θ.code.rk_translate g z n u

@[simps field] def cover : Cover Θ .line :=
  have h := exists_acts Θ.code.uniformContinuous.continuous (.id _) Θ.mem_symmetries
  ⟨⟨Θ.field, h.choose, le_rfl, h.choose_spec⟩, fun _ h _ => h, fun h _ => h⟩

end Theta
end Integers
end GaussianFoundations
