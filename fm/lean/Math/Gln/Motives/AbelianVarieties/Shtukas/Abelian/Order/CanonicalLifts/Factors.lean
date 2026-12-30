import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.CanonicalLifts.Models
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.CanonicalLifts.Rounding
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Vectors.Factors

namespace ShtukaTheory.Abelian.Order.Lifts
open Matrix Polynomial Filter

variable {ℓ : ℕ} [Fact ℓ.Prime] {g h : ℕ} {c₀ : ℝ}

theorem InR.scalar {F : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ} {s : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]} (H : InR F s) : Abelian.Vectors.Scalar F s := by
  obtain ⟨q, e⟩ := Algebra.adjoin_mem_exists_aeval _ _ H
  obtain ⟨c, ne, hc⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ_[ℓ]) q
  let k := (Algebra.ofId ℤ_[ℓ] ℚ_[ℓ]).mapMatrix (m := HomologyBasisIndex g)
  refine ⟨c, IsLocalization.integerNormalization (nonZeroDivisors ℤ_[ℓ]) q, nonZeroDivisors.ne_zero ne, coe_inj (show k _ = k _ from ?_)⟩
  rw [map_smul, ← aeval_algHom_apply, show k (intMat _ F) = _ from map_int PadicInt.Coe.ringHom F, ← aeval_map_algebraMap ℚ_[ℓ], hc,
    AlgHom.map_smul_of_tower, e]
  rfl

theorem factors (H : Frames h c₀) {X : Family ℓ (8 * h)} (B : X.Basic) : Abelian.Vectors.Factors H X := by
  intro I w v e x f m L
  constructor
  · obtain ⟨c, m, le⟩ := Seq.lengths (A := fun i => H.D (w i)) ⟨m, (H.moderate m).1, (H.moderate m).2.2.1⟩
    refine ⟨c, m, .of_forall fun i a => ?_⟩
    obtain ⟨c0, l1, l2⟩ := le i a
    rw [← (models_lift (L i)).length, ← mul_pow] at l1 l2
    exact ⟨le_of_sq_le_sq l1 (by positivity), le_of_sq_le_sq l2 (by positivity)⟩
  intro σ plain
  obtain ⟨a, k⟩ := I.skolem (plain.mono fun i => exists_factors (by have := H.pos; omega) B (w i).prime.pos (L i))
  obtain ⟨a', k⟩ := I.skolem k
  obtain ⟨s, k⟩ := I.skolem k
  obtain ⟨s', k⟩ := I.skolem k
  let j := (Fintype.equivFin ((HomologyBasisIndex (8 * h) × HomologyBasisIndex (8 * h)) × HomologyBasisIndex (8 * h) × HomologyBasisIndex (8 * h))).symm
  refine ⟨_, fun n i => s i (j n), fun n i => s' i (j n), fun n i => a' i (j n), fun n i => a i (j n), _,
    moderate_factorBound (Fintype.card (HomologyBasisIndex (8 * h))) m, k.mono fun i ⟨one, _, _, k⟩ => ⟨(j.sum_comp fun n => s i n * s' i n).trans one, fun n => ?_⟩⟩
  obtain ⟨r, r', h1, e1, h2, e2⟩ := k (j n)
  exact ⟨r.scalar, r'.scalar, h1, (mul_assoc ..).trans e1, h2, e2⟩

end ShtukaTheory.Abelian.Order.Lifts
