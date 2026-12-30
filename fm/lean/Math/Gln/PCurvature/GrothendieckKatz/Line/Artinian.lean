import Gln.PCurvature.GrothendieckKatz.Line.Defs

noncomputable section

open Polynomial
open scoped PowerSeries
open scoped Matrix

namespace GrothendieckKatz

namespace Artinian

variable {k R ι κ : Type} [Field k] [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] (ρ : R →+* Matrix κ κ k)

def seriesRep : R⟦X⟧ →+* Matrix κ κ k⟦X⟧ where
  toFun f := Matrix.of fun s t => PowerSeries.mk fun m => ρ (PowerSeries.coeff m f) s t
  map_zero' := by ext s t m; simp
  map_add' f g := by ext s t m; simp
  map_one' := by
    ext s t m
    rw [Matrix.of_apply, PowerSeries.coeff_mk, PowerSeries.coeff_one, Matrix.one_apply]
    split_ifs <;> simp [PowerSeries.coeff_one, *]
  map_mul' f g := by
    ext s t m
    simp only [Matrix.of_apply, PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum, map_mul,
      Matrix.sum_apply, Matrix.mul_apply]
    exact Finset.sum_comm

@[simp]
theorem coeff_seriesRep (f : R⟦X⟧) (s t : κ) (m : ℕ) :
    PowerSeries.coeff m (seriesRep ρ f s t) = ρ (PowerSeries.coeff m f) s t :=
  PowerSeries.coeff_mk m fun m => ρ (PowerSeries.coeff m f) s t

theorem map_natCast_mul_apply (n : ℕ) (r : R) (s t : κ) : ρ (n * r) s t = n * ρ r s t := by
  rw [← nsmul_eq_mul, map_nsmul, Matrix.smul_apply, nsmul_eq_mul]

theorem seriesRep_derivative (f : R⟦X⟧) (s t : κ) :
    seriesRep ρ (PowerSeries.derivative (R := R) f) s t =
      PowerSeries.derivative (R := k) (seriesRep ρ f s t) := by
  ext m
  simp only [coeff_seriesRep, PowerSeries.coeff_derivative]
  rw [← Nat.cast_succ, mul_comm, map_natCast_mul_apply, mul_comm, Nat.cast_succ]

theorem exists_seriesRep_coe_eq (q : R[X]) :
    ∃ Q : Matrix κ κ k[X], seriesRep ρ (q : R⟦X⟧) = coeToPowerSeries.ringHom.mapMatrix Q :=
  ⟨matPolyEquiv.symm (q.map ρ), by ext s t m; simp [matPolyEquiv_symm_apply_coeff]⟩

theorem isRationalSeries_seriesRep {f : R⟦X⟧} (hf : IsRationalSeries f) (s t : κ) :
    IsRationalSeries (seriesRep ρ f s t) := by
  obtain ⟨q, P, hq, hqf⟩ := hf
  obtain ⟨Q, hQ⟩ := exists_seriesRep_coe_eq ρ q
  obtain ⟨N, hN⟩ := exists_seriesRep_coe_eq ρ P
  have hdet : (seriesRep ρ (q : R⟦X⟧)).det = ((Q.det : k[X]) : k⟦X⟧) := by
    rw [hQ, ← RingHom.map_det, coeToPowerSeries.ringHom_apply]
  have hunit : IsUnit (q : R⟦X⟧) := PowerSeries.isUnit_iff_constantCoeff.2 hq
  refine ⟨Q.det, (Q.adjugate * N) s t, ?_, ?_⟩
  · rw [← constantCoeff_coe, ← hdet]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (hunit.map (seriesRep ρ))).map _
  · have h : ((Q.det : k[X]) : k⟦X⟧) • seriesRep ρ f =
        coeToPowerSeries.ringHom.mapMatrix (Q.adjugate * N) := by
      rw [map_mul, RingHom.map_adjugate, ← hQ, ← hN, ← hqf, map_mul, ← mul_assoc,
        Matrix.adjugate_mul, hdet, Matrix.smul_mul, one_mul]
    exact congr_fun₂ h s t

theorem exists_fg_entries_mem {B : Subalgebra ℤ R} (hB : B.FG) :
    ∃ B' : Subalgebra ℤ k, B'.FG ∧ ∀ b ∈ B, ∀ s t, ρ b s t ∈ B' := by
  obtain ⟨S, rfl⟩ := hB
  let B' := Algebra.adjoin ℤ (Set.range fun x : S × κ × κ => ρ x.1.1 x.2.1 x.2.2)
  have h : Algebra.adjoin ℤ (S : Set R) ≤ subalgebraOfSubring (B'.toSubring.matrix.comap ρ) :=
    Algebra.adjoin_le fun r hr s t =>
      show ρ r s t ∈ B' from Algebra.subset_adjoin ⟨(⟨r, hr⟩, s, t), rfl⟩
  exact ⟨B', Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩, fun b hb => h hb⟩

def blockRep : Matrix ι ι R⟦X⟧ →+* Matrix (ι × κ) (ι × κ) k⟦X⟧ :=
  (Matrix.compRingEquiv ι κ k⟦X⟧).toRingHom.comp (seriesRep ρ).mapMatrix

theorem blockRep_apply (a : Matrix ι ι R⟦X⟧) (x y : ι × κ) :
    blockRep ρ a x y = seriesRep ρ (a x.1 y.1) x.2 y.2 :=
  rfl

theorem blockRep_derivative (a : Matrix ι ι R⟦X⟧) :
    blockRep ρ (a.map (PowerSeries.derivative (R := R))) =
      (blockRep ρ a).map (PowerSeries.derivative (R := k)) :=
  Matrix.ext fun x y => seriesRep_derivative ρ (a x.1 y.1) x.2 y.2

theorem iterMatrix_blockRep (a : Matrix ι ι R⟦X⟧) (n : ℕ) :
    iterMatrix (PowerSeries.derivative (R := k)) (blockRep ρ a) n =
      blockRep ρ (iterMatrix (PowerSeries.derivative (R := R)) a n) := by
  induction n with
  | zero => exact (map_one (blockRep ρ)).symm
  | succ n ih => rw [iterMatrix, iterMatrix, ih, map_add, map_mul, blockRep_derivative]

theorem isZeroCurvatureSystem_blockRep {a : Matrix ι ι R⟦X⟧} (ha : IsZeroCurvatureSystem a) :
    IsZeroCurvatureSystem (blockRep ρ a) where
  rational x y := isRationalSeries_seriesRep ρ (ha.rational x.1 y.1) x.2 y.2
  zero := by
    obtain ⟨B, p₀, hB, h⟩ := ha.zero
    obtain ⟨B', hB', hmem⟩ := exists_fg_entries_mem ρ hB
    refine ⟨B', p₀, hB', fun p hle hp x y m => ?_⟩
    obtain ⟨b, hb, e⟩ := h p hle hp x.1 y.1 m
    refine ⟨_, hmem b hb x.2 y.2, ?_⟩
    rw [iterMatrix_blockRep, blockRep_apply, coeff_seriesRep, e, map_natCast_mul_apply]

theorem isAlgebraic_seriesRep (hk : SeriesForm k) {a : Matrix ι ι R⟦X⟧}
    (ha : IsZeroCurvatureSystem a) {z : ι → R⟦X⟧}
    (hz : PowerSeries.derivative (R := R) ∘ z = z ᵥ* a) (i : ι) (s t : κ) :
    IsAlgebraic k[X] (seriesRep ρ (z i) s t) := by
  refine hk (ι × κ) _ (isZeroCurvatureSystem_blockRep ρ ha) (fun x => seriesRep ρ (z x.1) s x.2)
    (funext fun x => ?_) (i, t)
  have h : PowerSeries.derivative (R := R) (z x.1) = ∑ j, z j * a j x.1 := congr_fun hz x.1
  rw [Function.comp_apply, ← seriesRep_derivative, h]
  simp only [map_sum, map_mul, Matrix.sum_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fintype.sum_prod_type, blockRep_apply]

theorem exists_eq_matrixCoefficient [Algebra k R] (I : Ideal R) [Module.Finite k (R ⧸ I)]
    (ℓ : R →ₗ[k] k) (hℓ : ∀ r ∈ I, ℓ r = 0) :
    ∃ (n : ℕ) (σ : R →+* Matrix (Fin n) (Fin n) k) (c : Fin n → Fin n → k),
      ∀ r, ℓ r = ∑ s, ∑ t, σ r s t * c s t := by
  obtain ⟨φ, hφ⟩ : ∃ φ : (R ⧸ I) →ₗ[k] k, ∀ r, φ (Ideal.Quotient.mk I r) = ℓ r :=
    ⟨(I.restrictScalars k).liftQ ℓ hℓ, fun _ => rfl⟩
  have b := Module.finBasis k (R ⧸ I)
  have h (x : R ⧸ I) : φ x = ∑ s, (Algebra.leftMulMatrix b x *ᵥ b.repr 1) s * φ (b s) := by
    rw [Algebra.leftMulMatrix_mulVec_repr, mul_one]
    simpa only [map_sum, map_smul, smul_eq_mul] using congr_arg φ (b.sum_repr x).symm
  refine ⟨_, (Algebra.leftMulMatrix b).toRingHom.comp (Ideal.Quotient.mk I),
    fun s t => b.repr 1 t * φ (b s), fun r => ?_⟩
  rw [← hφ, h (Ideal.Quotient.mk I r)]
  simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

end Artinian

open Artinian in
theorem SeriesForm.isAlgebraic_component {k R : Type} [Field k] [CommRing R] [Algebra k R]
    {ι : Type} [Fintype ι] [DecidableEq ι] (hk : SeriesForm k) {a : Matrix ι ι R⟦X⟧}
    (ha : IsZeroCurvatureSystem a) {z : ι → R⟦X⟧}
    (hz : PowerSeries.derivative (R := R) ∘ z = z ᵥ* a) (I : Ideal R) [Module.Finite k (R ⧸ I)]
    (ℓ : R →ₗ[k] k) (hℓ : ∀ r ∈ I, ℓ r = 0) (i : ι) :
    IsAlgebraic k[X] (component ℓ (z i)) := by
  obtain ⟨n, ρ, c, hc⟩ := exists_eq_matrixCoefficient I ℓ hℓ
  have h : component ℓ (z i) =
      ∑ s, ∑ t, seriesRep ρ (z i) s t * algebraMap k[X] k⟦X⟧ (C (c s t)) := by
    ext m
    simp [component, hc, PowerSeries.algebraMap_apply']
  rw [h]
  let A := Subalgebra.algebraicClosure k[X] k⟦X⟧
  exact A.sum_mem fun s _ => A.sum_mem fun t _ =>
    A.mul_mem (isAlgebraic_seriesRep ρ hk ha hz i s t) (A.algebraMap_mem _)

end GrothendieckKatz
