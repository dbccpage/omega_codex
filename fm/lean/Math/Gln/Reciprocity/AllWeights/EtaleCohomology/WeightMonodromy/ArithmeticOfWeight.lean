import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.Defs
import Gln.Reciprocity.FontaineMazur.Character.Reduction.Trace

noncomputable section

open NumberField FontaineMazurTheory.Character FontaineMazurTheory.Character.Euler FontaineMazurTheory.Traces.Galois

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

theorem HasWeight.isArithmetic {k Ω : Type} [Field k] [NumberField k] [Field Ω] [CharZero Ω] [Algebra k Ω] [IsGalois ℚ Ω] {ℓ r w : ℕ}
    [Fact ℓ.Prime] {ρ : Gal(Ω/k) →* GL (Fin r) (PadicAlgCl ℓ)} (h : HasWeight ρ w) (cont : Continuous ρ) :
    ∃ bad, IsArithmetic bad (inclusion Ω k).range w (extendedTrace ρ) := by
  classical
  obtain ⟨P, hP⟩ := Filter.Eventually.choice h
  have finite := Filter.eventually_cofinite.1 hP
  have good (𝔭) (out : 𝔭 ∉ finite.toFinset) := not_not.1 (mt finite.mem_toFinset.2 out)
  refine ⟨_, HasPolynomials.isArithmetic (S := finite.toFinset) (E := ℚ) (j := algebraMap ℚ _)
    (P := fun 𝔭 => (P 𝔭).map (Int.castRingHom ℚ)) (fun 𝔭 out 𝔓 max lies => ?_) cont (fun 𝔭 _ n => ?_) fun 𝔭 out e α root => ?_⟩
  · refine ((good 𝔭 out).2 𝔓 max lies).imp_right fun frob σ hσ => (frob σ hσ).trans ?_
    exact (congrArg (P 𝔭).map (Subsingleton.elim _ _)).trans (Polynomial.map_map ..).symm
  · rw [Polynomial.coeff_map]
    exact isIntegral_algebraMap
  · rw [Polynomial.map_map, Subsingleton.elim (e.comp _) (algebraMap ℤ ℂ)] at root
    rw [(good 𝔭 out).1 α root, ← pow_residueDegree, Real.sqrt_eq_rpow, Nat.cast_pow,
      ← Real.rpow_natCast_mul (by positivity), ← Real.rpow_mul_natCast (by positivity)]
    congr 1; push_cast; ring

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
