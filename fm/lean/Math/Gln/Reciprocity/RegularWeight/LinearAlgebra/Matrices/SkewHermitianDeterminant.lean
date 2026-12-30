import Gln.Reciprocity.RegularWeight.RepresentationTheory.HighestWeight.Factorisation
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.Eigenvectors
section
open NumberField Matrix AutomorphicCohomology.SkewHermitianStatements AutomorphicCohomology.QuadraticStarNorm

noncomputable section

namespace AutomorphicCohomology
namespace SkewHermitianDiagonalDet

abbrev UpPairs (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

theorem prod_pairs {n : ℕ} (f : Fin n → ℚ) :
    ∏ p : UpPairs n, f p.1.1 * f p.1.2 = ∏ k, f k ^ (n - 1) := by
  classical
  rw [← Finset.prod_subtype (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)) (by simp)
    (fun p => f p.1 * f p.2), Finset.prod_filter, Fintype.prod_prod_type]
  have h1 : ∀ k l : Fin n, (if k < l then f k * f l else 1) =
      (if k < l then f k else 1) * (if k < l then f l else 1) := by
    intro k l; split_ifs <;> simp
  simp_rw [h1, Finset.prod_mul_distrib]
  have h3 : ∏ k, ∏ l, (if k < l then f l else 1) = ∏ k, ∏ l, (if l < k then f k else 1) :=
    Finset.prod_comm
  rw [h3, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Finset.prod_mul_distrib]
  have h2 : ∀ l, (if k < l then f k else 1) * (if l < k then f k else 1) = if k ≠ l then f k else 1 := by
    intro l
    rcases lt_trichotomy k l with h | h | h
    · simp [h, h.ne, not_lt_of_gt h]
    · simp [h]
    · simp [h, h.ne', not_lt_of_gt h]
  simp_rw [h2]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  simp [Finset.filter_ne]

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {n : ℕ}

theorem sk_apply (B : Sk F n) (k l : Fin n) : star (B.1 l k) = -B.1 k l := by
  have h := congrFun (congrFun (show (B.1)ᴴ = -B.1 from B.2) k) l
  simpa [conjTranspose_apply] using h


def ofParts (x : (Fin n → Im F) × (UpPairs n → F)) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun k l => if h : k < l then x.2 ⟨(k, l), h⟩ else
    if h' : l < k then -star (x.2 ⟨(l, k), h'⟩) else (x.1 k).1

theorem ofParts_mem (x : (Fin n → Im F) × (UpPairs n → F)) : ofParts x ∈ Sk F n := by
  show (ofParts x)ᴴ = -ofParts x
  ext i j
  simp only [ofParts, conjTranspose_apply, Matrix.of_apply, Matrix.neg_apply]
  rcases lt_trichotomy i j with h | h | h
  · simp [h, not_lt_of_gt h]
  · subst h
    rw [dif_neg (lt_irrefl i), dif_neg (lt_irrefl i)]
    exact congrArg _ (show star (x.1 i).1 = -(x.1 i).1 from (x.1 i).2)
  · simp [h, not_lt_of_gt h]

def skEquiv : Sk F n ≃ₗ[ℚ] (Fin n → Im F) × (UpPairs n → F) where
  toFun B := (fun k => ⟨B.1 k k, show star (B.1 k k) = -B.1 k k from sk_apply B k k⟩,
    fun p => B.1 p.1.1 p.1.2)
  invFun x := ⟨ofParts x, ofParts_mem x⟩
  map_add' a b := rfl
  map_smul' q a := rfl
  left_inv B := by
    apply Subtype.ext
    ext k l
    simp only [ofParts, Matrix.of_apply]
    rcases lt_trichotomy k l with h | h | h
    · simp [h]
    · subst h
      simp
    · simp [h, not_lt_of_gt h, sk_apply]
  right_inv x := by
    refine Prod.ext (funext fun k => Subtype.ext ?_) (funext fun p => ?_)
    · simp [ofParts]
    · obtain ⟨⟨k, l⟩, h⟩ := p
      simp [ofParts, h]


def diagMap (d : Fin n → F) :
    (Fin n → Im F) × (UpPairs n → F) →ₗ[ℚ] (Fin n → Im F) × (UpPairs n → F) :=
  LinearMap.prodMap
    (LinearMap.pi fun k => (mulIm (d k * star (d k)) (star_self_mul _)).comp (LinearMap.proj k))
    (LinearMap.pi fun p : UpPairs n =>
      (LinearMap.mulLeft ℚ (d p.1.1 * star (d p.1.2))).comp (LinearMap.proj p))

theorem comm_diag (d : Fin n → F) (B : Sk F n) :
    skEquiv (conjSk (diagonal d) B) = diagMap d (skEquiv B) := by
  refine Prod.ext (funext fun k => Subtype.ext ?_) (funext fun p => ?_)
  · show (diagonal d * B.1 * (diagonal d)ᴴ) k k = d k * star (d k) * B.1 k k
    rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul, Pi.star_apply]
    ring
  · show (diagonal d * B.1 * (diagonal d)ᴴ) p.1.1 p.1.2 = d p.1.1 * star (d p.1.2) * B.1 p.1.1 p.1.2
    rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul, Pi.star_apply]
    ring

theorem det_diag (d : Fin n → F) : LinearMap.det (conjSk (diagonal d)) =
    (∏ k, Algebra.norm ℚ (d k)) * ∏ p : UpPairs n, Algebra.norm ℚ (d p.1.1 * star (d p.1.2)) := by
  have h : (skEquiv (F := F) (n := n)).toLinearMap ∘ₗ conjSk (diagonal d) ∘ₗ
      (skEquiv (F := F) (n := n)).symm.toLinearMap =
      diagMap d := by
    refine LinearMap.ext fun x => ?_
    have := comm_diag d (skEquiv.symm x)
    rw [LinearEquiv.apply_symm_apply] at this
    rw [← this]
    rfl
  rw [← LinearMap.det_conj _ skEquiv, h, diagMap, LinearMap.det_prodMap, LinearMap.det_pi,
    LinearMap.det_pi]
  simp_rw [det_mulIm_norm]
  congr 1

theorem det_conjSk_diag (d : Fin n → F) :
    LinearMap.det (conjSk (diagonal d)) = Algebra.norm ℚ (diagonal d).det ^ n := by
  rw [det_diag, det_diagonal, map_prod]
  simp_rw [map_mul, AutomorphicCohomology.QuadraticStarNorm.norm_star]
  have hp := prod_pairs (fun k => Algebra.norm ℚ (d k))
  rw [hp, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← pow_succ', Nat.sub_add_cancel k.pos]

end SkewHermitianDiagonalDet
end AutomorphicCohomology

end
end
section
open NumberField Matrix AutomorphicCohomology.SkewHermitianStatements

noncomputable section
namespace AutomorphicCohomology
namespace SkewHermitianTransvectionDet

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {n : ℕ}

theorem conjSk_mul (A B : Matrix (Fin n) (Fin n) F) : conjSk (A * B) = conjSk A ∘ₗ conjSk B := by
  refine LinearMap.ext fun C => Subtype.ext ?_
  show A * B * C.1 * (A * B)ᴴ = A * (B * C.1 * Bᴴ) * Aᴴ
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem conjSk_one : conjSk (1 : Matrix (Fin n) (Fin n) F) = LinearMap.id := by
  refine LinearMap.ext fun C => Subtype.ext ?_
  show 1 * C.1 * (1 : Matrix (Fin n) (Fin n) F)ᴴ = C.1
  simp

def gdet (X : Matrix (Fin n) (Fin n) F) : ℚ := LinearMap.det (conjSk X)

theorem gdet_map_mul (A B : Matrix (Fin n) (Fin n) F) : gdet (A * B) = gdet A * gdet B := by
  rw [gdet, conjSk_mul, LinearMap.det_comp]
  rfl

theorem skewHermitian_det_one : gdet (1 : Matrix (Fin n) (Fin n) F) = 1 := by
  rw [gdet, conjSk_one, LinearMap.det_id]

theorem conj_transvection (i j : Fin n) (hij : i ≠ j) (c : F) :
    diagonal (Function.update 1 i 2) * transvection i j c * diagonal (Function.update 1 i (1 / 2)) =
      transvection i j (2 * c) := by
  refine Matrix.ext fun k l => ?_
  simp only [transvection, Matrix.mul_add, diagonal_mul, mul_diagonal,
    Matrix.add_apply, Matrix.mul_one, diagonal_apply, Matrix.one_apply,
    Matrix.single_apply, Function.update_apply, Pi.one_apply, @eq_comm _ i k, @eq_comm _ j l]
  by_cases hk : k = i <;> by_cases hl : l = i <;> by_cases hkl : k = l <;> by_cases hj : l = j <;>
    simp_all

theorem gdet_transvection_eq_one (i j : Fin n) (hij : i ≠ j) (c : F) : gdet (transvection i j c) = 1 := by
  have hDD : diagonal (Function.update (1 : Fin n → F) i 2) * diagonal (Function.update 1 i (1 / 2)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext k
    by_cases hk : k = i <;> simp [hk]
  have hinv : gdet (transvection i j c) * gdet (transvection i j (-c)) = 1 := by
    rw [← gdet_map_mul, transvection_mul_transvection_same i j hij, add_neg_cancel, transvection_zero, skewHermitian_det_one]
  have hne : gdet (transvection i j c) ≠ 0 := left_ne_zero_of_mul_eq_one hinv
  have e1 : gdet (transvection i j (2 * c)) = gdet (transvection i j c) := by
    rw [← conj_transvection i j hij c, gdet_map_mul, gdet_map_mul, mul_comm (gdet (diagonal _)), mul_assoc,
      ← gdet_map_mul (diagonal _), hDD, skewHermitian_det_one, mul_one]
  rw [two_mul, ← transvection_mul_transvection_same i j hij c c, gdet_map_mul] at e1
  exact mul_right_cancel₀ hne (e1.trans (one_mul _).symm)

end SkewHermitianTransvectionDet

open SkewHermitianTransvectionDet in
theorem skDet_holds : SkDet := by
  intro F _ _ n X
  have hdet : X.val.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse X.inv_mul
  refine diagonal_transvection_induction_of_det_ne_zero
    (fun M => gdet M = Algebra.norm ℚ M.det ^ n) X.val hdet ?_ ?_ ?_
  · intro D _
    exact SkewHermitianDiagonalDet.det_conjSk_diag D
  · intro t
    show gdet (transvection t.i t.j t.c) = Algebra.norm ℚ (transvection t.i t.j t.c).det ^ n
    rw [gdet_transvection_eq_one _ _ t.hij, det_transvection_of_ne _ _ t.hij, map_one, one_pow]
  · intro A B _ _ hA hB
    show gdet (A * B) = Algebra.norm ℚ (A * B).det ^ n
    rw [gdet_map_mul, hA, hB, det_mul, map_mul, mul_pow]

end AutomorphicCohomology

end

end
section
open NumberField Matrix
open CharactersWithLocalConditions (Fld)
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace SkewPartKernelRank
open AutomorphicCohomology.SkewHermitianStatements AutomorphicCohomology.ImaginaryElementMultiplication

theorem finrank_ker_eq (F : Fld) [NumberField F] [IsCMField F] (n : ℕ) :
    Module.finrank ℚ (LinearMap.ker (skewPart (F := F) (n := n))) = Module.finrank ℚ (Sk F n) := by
  obtain ⟨θ, hθ, hs⟩ := exists_imag (F := F)
  have hinj := mulBy_inj (n := n) hθ
  apply le_antisymm
  · have hmap : (LinearMap.ker (skewPart (F := F) (n := n))).map (mulBy θ) ≤ Sk F n := by
      rintro _ ⟨B, hB, rfl⟩
      show (mulBy θ B)ᴴ = -(mulBy θ B)
      rw [conjTranspose_mulBy_of_star_eq_neg hs, (mem_ker_iff B).mp hB]
    calc Module.finrank ℚ (LinearMap.ker (skewPart (F := F) (n := n)))
        = Module.finrank ℚ ((LinearMap.ker (skewPart (F := F) (n := n))).map (mulBy θ)) :=
          LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)
      _ ≤ _ := Submodule.finrank_mono hmap
  · have hmap : (Sk F n).map (mulBy θ) ≤ LinearMap.ker (skewPart (F := F) (n := n)) := by
      rintro _ ⟨B, hB, rfl⟩
      have hB' : Bᴴ = -B := hB
      rw [mem_ker_iff, conjTranspose_mulBy_of_star_eq_neg hs, hB', map_neg, neg_neg]
    calc Module.finrank ℚ (Sk F n)
        = Module.finrank ℚ ((Sk F n).map (mulBy θ)) :=
          LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)
      _ ≤ _ := Submodule.finrank_mono hmap

end SkewPartKernelRank

theorem skDim_holds : SkewHermitianStatements.SkDim := by
  intro F _ _ n
  have h1 := LinearMap.finrank_range_add_finrank_ker (ImaginaryElementMultiplication.skewPart (F := F) (n := n))
  rw [ImaginaryElementMultiplication.range_skewPart, SkewPartKernelRank.finrank_ker_eq, Module.finrank_matrix, Fintype.card_fin,
    IsTotallyComplex.finrank] at h1
  have hc : InfinitePlace.nrComplexPlaces F = Fintype.card (AutomorphicRepresentationsGL.CP F) :=
    Fintype.card_eq_nat_card.trans Fintype.card_eq_nat_card.symm
  rw [hc] at h1
  nlinarith

end AutomorphicCohomology

end
end
section
theorem AutomorphicCohomology.detA_holds : WeightedShifting.UnipotentRadicalActionDeterminant := AutomorphicCohomology.SkewHermitianKernelForm.detA_of AutomorphicCohomology.skDim_holds AutomorphicCohomology.skDet_holds AutomorphicCohomology.LatticeAbsoluteDeterminant.absLat
end
