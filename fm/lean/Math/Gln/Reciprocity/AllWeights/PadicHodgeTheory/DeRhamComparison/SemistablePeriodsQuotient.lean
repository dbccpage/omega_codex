import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.PeriodMatrixLemmas
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Semistable

set_option maxHeartbeats 200000

noncomputable section

open PeriodRingTheory Filter Topology Polynomial Matrix FontaineMazurTheory FontaineMazurTheory.Local.Periods FontaineMazurTheory.Local.Parameters.AtEll
open FontaineMazurTheory.Local.Periods.Range (chi polynomialGaloisAction)
open FontaineMazurTheory.DeRham.Kummer (action)

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.BergerDeRhamPotSemistable

variable {ℓ m : ℕ} [Fact ℓ.Prime] {n : Type} [Fintype n] [DecidableEq n] {ρ ρ' : GalK ℚ_[ℓ] → Matrix n n ℚ_[ℓ]}

structure IsPeriods (ρ : GalK ℚ_[ℓ] → Matrix n n ℚ_[ℓ]) (M : ℕ) (A : Matrix n n (Bmax ℓ)[X]) : Prop where
  det : A.det ≠ 0
  moves : ∀ᶠ g in 𝓝 1, Moves (polynomialGaloisAction (ℓ := ℓ) g) (ρ g) (chi g ^ M) A

set_option synthInstance.maxHeartbeats 100000 in
theorem mem_deRhamFunctions {R : GalK ℚ_[ℓ] → Matrix n n ℚ_[ℓ]} (cont : Continuous R) {U : Matrix n n (DeRhamPeriods ℓ)} (det : U.det ≠ 0)
    (hU : ∀ g, (R g).map (algebraMap _ (DeRhamPeriods ℓ)) * U.map (action ℓ g) = U) (a b) : (R · a b) ∈ Range.deRhamFunctions ℓ := by
  rw [Range.mem_deRhamFunctions, DeRham.Kummer.mem_admissible]
  let e := (Fintype.equivFin n).symm
  refine ⟨cont.matrix_elem a b, _, fun j => U a (e j), fun j => U⁻¹ (e j) b, fun _ => Algebra.mem_top, fun g => ?_⟩
  rw [map_inv]
  exact (DeR.entry_eq (action ℓ g) det (hU g) a b).trans (e.sum_comp _).symm

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem exists_isPeriods (R : GalK ℚ_[ℓ] →* Matrix (Fin m) (Fin m) ℚ_[ℓ]) (cont : Continuous R) {U : Matrix (Fin m) (Fin m) (DeRhamPeriods ℓ)}
    (det : U.det ≠ 0) (hU : ∀ g, (R g).map (algebraMap _ (DeRhamPeriods ℓ)) * U.map (action ℓ g) = U) {π : Matrix n (Fin m) ℚ_[ℓ]}
    {s : Matrix (Fin m) n ℚ_[ℓ]} (inv : π * s = 1) (comm : ∀ᶠ g in 𝓝 1, π * R g = ρ g * π) : ∃ M A, IsPeriods ρ M A := by
  choose N A c _ eq moves using fun q => Range.exists_semistable (ℓ := ℓ) R (mem_deRhamFunctions cont det hU) (u := (U · q))
    fun g a => by simpa only [mul_apply, map_apply, ← Algebra.smul_def] using congrFun₂ (hU g) a q
  obtain ⟨M, le⟩ := Finite.exists_le N
  let W (q) : Matrix n (Fin m) (Bmax ℓ)[X] := π.map (algebraMap _ (Bmax ℓ)[X]) * C (twoPiI ℓ ^ (M - N q)) • Matrix.of (A q)
  have ne := Range.deRhamFontainePeriod_ne_zero (ℓ := ℓ)
  obtain ⟨f, hf⟩ := exists_det_submatrix_ne_zero (L := DeRhamPeriods ℓ)
      (.of fun a (q : Fin m × Fin m) => Range.toDeRham ℓ (W q.1 a q.2)) fun y zero => by
    have : y ᵥ* π.map (algebraMap _ (DeRhamPeriods ℓ)) = 0 := eq_zero_of_vecMul_eq_zero det <| funext fun q => by
      have z : y ᵥ* (W q).map (Range.toDeRham ℓ) = 0 := funext fun j => congrFun zero (q, j)
      have w : (W q).map (Range.toDeRham ℓ) =
          π.map (algebraMap _ (DeRhamPeriods ℓ)) * Range.deRhamFontainePeriod ℓ ^ (M - N q) • (Matrix.of (A q)).map (Range.toDeRham ℓ) :=
        Matrix.ext fun _ _ => by
          simp only [W, map_apply, mul_apply, map_sum, Matrix.smul_apply, smul_eq_mul, map_mul, AlgHom.commutes, Range.toDeRham_twoPiI]
      rw [w, ← vecMul_vecMul, vecMul_smul, smul_eq_zero_iff_right (pow_ne_zero _ ne)] at z
      have u : Range.deRhamFontainePeriod ℓ ^ N q • (U · q) = (Matrix.of (A q)).map (Range.toDeRham ℓ) *ᵥ c q := funext (eq q)
      refine (smul_eq_zero_iff_right (pow_ne_zero (N q) ne)).1 ((dotProduct_smul _ _ (U · q)).symm.trans ?_)
      rw [u, dotProduct_mulVec, z, zero_dotProduct]
    simpa [← Matrix.map_mul, inv] using congrArg (· ᵥ* s.map (algebraMap _ (DeRhamPeriods ℓ))) this
  refine ⟨M, .of fun a j => W (f j).1 a (f j).2, fun zero => hf ?_, ?_⟩
  · have := congrArg (Range.toDeRham ℓ) zero
    rwa [AlgHom.map_det, map_zero] at this
  filter_upwards [eventually_all.2 moves, comm] with g moves hg
  refine moves_iff.2 fun a j => ?_
  have := (Moves.twist (ℓ := ℓ) (g := g) (A := .of (A (f j).1)) (moves_iff.2 (moves _)) (M - N (f j).1)).mul_left hg
  rw [Nat.sub_add_cancel (le _)] at this
  exact moves_iff.1 this a (f j).2

theorem IsPeriods.isUnit_det {M M' A A'} (hA : IsPeriods ρ M A) (hA' : IsPeriods ρ' M' A') (dual : ∀ᶠ g in 𝓝 1, (ρ' g)ᵀ * ρ g = 1) :
    IsUnit (ofPoly ℓ A.det) := by
  have near : ∀ᶠ g : GalK ℚ_[ℓ] in 𝓝 1, polynomialGaloisAction (ℓ := ℓ) g (A'ᵀ * A).det = chi g ^ ((M + M') * Fintype.card n) • (A'ᵀ * A).det := by
    filter_upwards [hA.moves, hA'.moves, dual] with g a b d
    rw [AlgHom.map_det, pow_mul, ← det_smul_of_tower]
    refine congrArg Matrix.det (Matrix.ext fun i j => (a.pair b ((one_smul _ _).trans d) i j).trans ?_)
    rw [one_mul, pow_add, Matrix.smul_apply]
  obtain ⟨k, hk⟩ := exists_constants near
  obtain ⟨c, eq⟩ := hk fun _ m => m
  rw [det_mul, det_transpose] at eq
  have ne : c ≠ 0 := fun zero => mul_ne_zero hA'.det hA.det (by rw [eq, zero, map_zero, mul_zero, map_zero])
  refine isUnit_of_mul_isUnit_right (x := ofPoly ℓ A'.det) ?_
  rw [← map_mul, eq, ← ofMax_apply, map_mul, ← tt_pow]
  exact (isUnit_tt.pow _).mul ((ne.isUnit.map k.j).map _)

theorem IsPeriods.exists_fixes {M A} (hA : IsPeriods ρ M A) (unit : IsUnit (ofPoly ℓ A.det)) :
    ∃ U : Matrix n n (PeriodRing ℓ), IsUnit U.det ∧ ∀ᶠ g in 𝓝 1, Fixes (fun g => (ρ g).map (algebraMap _ (PadicAlgCl ℓ))) g U := by
  obtain ⟨u, inv⟩ := ((isUnit_tt (ℓ := ℓ)).pow M).exists_left_inv
  refine ⟨u • (ofPoly ℓ).mapMatrix A, ?_, hA.moves.mono fun g moves => ?_⟩
  · rw [det_smul, ← RingHom.map_det]; exact ((IsUnit.of_mul_eq_one _ inv).pow _).mul unit
  have hu : cyc g ^ M • FontaineMazurTheory.Local.Parameters.AtEll.act g u = u := (isUnit_tt.pow M).mul_right_cancel <| by
    rw [smul_mul_assoc, ← mul_smul_comm, ← _root_.smul_pow, ← act_tt, ← map_pow, ← map_mul, inv, map_one]
  rw [Fixes, map_smul_alg, Matrix.mul_smul]
  conv_rhs => rw [← hu, smul_assoc, smul_comm]
  refine congrArg _ (Matrix.ext fun a b => ?_)
  have := congrArg (ofPoly ℓ) (moves_iff.1 moves a b)
  simp only [map_sum, ofPoly_smul, ← act_ofPoly, map_pow] at this
  exact Eq.trans (Finset.sum_congr rfl fun _ _ => (Algebra.smul_def (R := PadicAlgCl ℓ) ..).symm) this

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.BergerDeRhamPotSemistable
