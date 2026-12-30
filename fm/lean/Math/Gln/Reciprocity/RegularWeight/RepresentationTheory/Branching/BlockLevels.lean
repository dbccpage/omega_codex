import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.LevelsAndLattices
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.SatakeHeckeRoots
import Gln.Reciprocity.RegularWeight.RepresentationTheory.Branching.VanishingIdealSums
import Gln.Reciprocity.RegularWeight.RepresentationTheory.Branching.LaurentMatrices
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J.DiagonalBlockLevels
variable {F : Fld} [NumberField F] [IsCMField F] {b c : ℕ} {S : Finset (Pl F)} {a : Pl F} {o : Pl F → Fin (b + c) → ℕ}
theorem mem_parS_empty (z : GLq F c) : z ∈ AutomorphicCohomology.standardParabolic F c ∅ := by simp [AutomorphicCohomology.standardParabolic]
theorem mem_GF_of_mem_lev0_inf_parJ (γ : ↥(maximalLevel (b + c) S a o ⊓ AutomorphicCohomology.parJ F (b + c) b)) : γ.1 ∈ NonPolarizableAndCovers.J.ParabolicBlockLatticeData.FaceGroup b c S (fun _ => 0) a o ∅ :=
  ⟨γ.2.1, by simp [AutomorphicCohomology.standardParabolic]; exact γ.2.2⟩
def lvl (γ : ↥(maximalLevel (b + c) S a o ⊓ AutomorphicCohomology.parJ F (b + c) b)) : ↥(maximalLevel b S a (firstBlockOrders o)) × ↥(maximalLevel c S a (oR o)) :=
  ((NonPolarizableAndCovers.J.LeviProjectionSurjective.piW b c S (fun _ => 0) a o ∅ ⟨γ.1, mem_GF_of_mem_lev0_inf_parJ γ⟩).1,
    ⟨(NonPolarizableAndCovers.J.LeviProjectionSurjective.piW b c S (fun _ => 0) a o ∅ ⟨γ.1, mem_GF_of_mem_lev0_inf_parJ γ⟩).2.1,
      (NonPolarizableAndCovers.J.LeviProjectionSurjective.piW b c S (fun _ => 0) a o ∅ ⟨γ.1, mem_GF_of_mem_lev0_inf_parJ γ⟩).2.2.1⟩)
theorem isDiagonalBlockPair_lvl (γ : ↥(maximalLevel (b + c) S a o ⊓ AutomorphicCohomology.parJ F (b + c) b)) : IsDiagonalBlockPair γ.1 (lvl γ).1.1 (lvl γ).2.1 :=
  NonPolarizableAndCovers.J.LeviProjectionSurjective.isDiagonalBlockPair_piW _
theorem blk_mem (x : ↥(maximalLevel b S a (firstBlockOrders o)) × ↥(maximalLevel c S a (oR o))) : AutomorphicCohomology.blockDiagonalGL b c (x.1.1, x.2.1) ∈ maximalLevel (b + c) S a o :=
  (NonPolarizableAndCovers.J.LeviProjectionSurjective.blk_lev (σ := ∅) x.1.2 ⟨x.2.2, mem_parS_empty _⟩).1
def bdH : ↥(maximalLevel b S a (firstBlockOrders o)) × ↥(maximalLevel c S a (oR o)) →* ↥(maximalLevel (b + c) S a o) :=
  ((AutomorphicCohomology.blockDiagonalGL b c).comp ((maximalLevel b S a (firstBlockOrders o)).subtype.prodMap (maximalLevel c S a (oR o)).subtype)).codRestrict _ blk_mem
theorem bdH_val (x : ↥(maximalLevel b S a (firstBlockOrders o)) × ↥(maximalLevel c S a (oR o))) : (bdH x).1 = AutomorphicCohomology.blockDiagonalGL b c (x.1.1, x.2.1) := rfl
end NonPolarizableAndCovers.J.DiagonalBlockLevels
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J.LeviBranching
open Matrix Finset NonPolarizableAndCovers.J.MultiplicativeLaurentMatrix NonPolarizableAndCovers.J.DiagonalCocharacter NonPolarizableAndCovers.J.CocharacterGrading NonPolarizableAndCovers.J.IdempotentAdaptedBasis NonPolarizableAndCovers.J.BlockEntryIntegrality NonPolarizableAndCovers.J.BranchingAssembly NonPolarizableAndCovers.J.LeviBlockAlgebraicity NonPolarizableAndCovers.J.DiagonalBlockLevels
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {n : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]
theorem toQ_eq (ι : Ql p ≃+* ℂ) (M : Matrix δ δ (Ol p)) :
    toQ M = ι.symm.mapMatrix (M.map fun o => ι (o : Ql p)) := by
  ext i j; simp [toQ]
theorem cpt_val (γ : GLq F n) (τ : F →+* ℂ) (i j : Fin n) : (cpt γ τ).val i j = τ (γ.val i j) := rfl
theorem lt_zero {b c : ℕ} {S : Finset (Pl F)} {a : Pl F} {o : Pl F → Fin (b + c) → ℕ}
    (γ : ↥(maximalLevel (b + c) S a o ⊓ AutomorphicCohomology.parJ F (b + c) b)) : IsUpperBlockTriangularFamily (cpt γ.1) := by
  intro τ i j hi hj
  rw [cpt_val, γ.2.2.1 (by simp [not_lt.1 hi, Nat.not_le.2 hj]), map_zero]
theorem cpt_bdH_eq_hz_of_isDiagonalBlockPair {b c : ℕ} {S : Finset (Pl F)} {a : Pl F} {o : Pl F → Fin (b + c) → ℕ}
    (γ : ↥(maximalLevel (b + c) S a o ⊓ AutomorphicCohomology.parJ F (b + c) b)) (x : ↥(maximalLevel b S a (firstBlockOrders o)) × ↥(maximalLevel c S a (oR o)))
    (hx : IsDiagonalBlockPair γ.1 x.1.1 x.2.1) (τ : F →+* ℂ) : (cpt (bdH x).1 τ).val = hz (cpt γ.1) 0 τ := by
  ext i j
  rw [cpt_val, bdH_val]
  simp only [hz, cpt_val]
  induction i using Fin.addCases with
  | left i => induction j using Fin.addCases with
    | left j => rw [AutomorphicCohomology.BlockCongruences.blk_cc, hx.1]; simp
    | right j => rw [AutomorphicCohomology.BlockCongruences.blockDiagonalGL_castAdd_natAdd]; simp
  | right i => induction j using Fin.addCases with
    | left j => rw [AutomorphicCohomology.BlockCongruences.blockDiagonalGL_natAdd_castAdd, γ.2.2.1 (by simp [Nat.not_le.2 j.isLt])]; simp
    | right j => rw [AutomorphicCohomology.BlockCongruences.blk_nn, hx.2]; simp
theorem diag_bd {b c : ℕ} {S : Finset (Pl F)} {a : Pl F} {o : Pl F → Fin (b + c) → ℕ}
    (x : ↥(maximalLevel b S a (firstBlockOrders o)) × ↥(maximalLevel c S a (oR o))) (τ : F →+* ℂ) (i j : Fin (b + c)) :
    ((i : ℕ) < b ↔ (j : ℕ) < b) ∨ (cpt (bdH x).1 τ).val i j = 0 := by
  rw [cpt_val, bdH_val]
  induction i using Fin.addCases <;> induction j using Fin.addCases
  · left; simp
  · right; rw [AutomorphicCohomology.BlockCongruences.blockDiagonalGL_castAdd_natAdd, map_zero]
  · right; rw [AutomorphicCohomology.BlockCongruences.blockDiagonalGL_natAdd_castAdd, map_zero]
  · left; simp
theorem cpt_bd {b c : ℕ} {S : Finset (Pl F)} {a : Pl F} {o : Pl F → Fin (b + c) → ℕ}
    (x : ↥(maximalLevel b S a (firstBlockOrders o)) × ↥(maximalLevel c S a (oR o))) : cpt (bdH x).1 = bdC _ b c (cpt x.1.1, cpt x.2.1) := by
  funext τ
  rw [bdH_val]
  exact AutomorphicCohomology.BlockMatrixDecomposition.map_blockDiagonalGL τ x.1.1 x.2.1
theorem branching_main : Brn := by
  intro F _ _ p _ ι S a _ _ _ b c o δ _ _ W hW
  obtain ⟨R, m, P, hP, htriv, hWR⟩ := hW
  obtain ⟨K, A, hO, hG, hCm⟩ := grade (T := F →+* ℂ) hP
  let e : Matrix δ δ ℂ ≃+* Matrix δ δ (Ql p) := ι.symm.mapMatrix
  have hOq : IsCompleteOrthogonalIdempotentFamily (fun k => e (A k)) := by
    refine ⟨fun k l => ?_, ?_⟩
    · rw [← map_mul, hO.1 k l]; split_ifs <;> simp
    · rw [← map_sum, hO.2, map_one]
  have hW0 : ∀ γ : ↥(maximalLevel (b + c) S a o), toQ (W γ) = e (R (cpt γ.1)) := fun γ => by
    rw [toQ_eq ι, hWR γ]
  let W0 : ↥(maximalLevel (b + c) S a o ⊓ AutomorphicCohomology.parJ F (b + c) b) →* Matrix δ δ (Ol p) := W.comp (Subgroup.inclusion inf_le_left)
  let V0 : ↥(maximalLevel b S a (firstBlockOrders o)) × ↥(maximalLevel c S a (oR o)) →* Matrix δ δ (Ol p) := W.comp bdH
  have hT : ∀ γ (l k : Fin K), l < k → e (A l) * toQ (W0 γ) * e (A k) = 0 := by
    intro γ l k hlk
    rw [show toQ (W0 γ) = e (R (cpt γ.1)) from hW0 _, ← map_mul, ← map_mul,
      (hG _ _ (lt_zero γ) (cpt_bdH_eq_hz_of_isDiagonalBlockPair γ (lvl γ) (isDiagonalBlockPair_lvl γ))).1 l k hlk, map_zero]
  have hL : ∀ γ x, IsDiagonalBlockPair γ.1 x.1.1 x.2.1 → ∀ k, e (A k) * toQ (W0 γ) * e (A k) = e (A k) * toQ (V0 x) * e (A k) := by
    intro γ x hx k
    rw [show toQ (W0 γ) = e (R (cpt γ.1)) from hW0 _, show toQ (V0 x) = e (R (cpt (bdH x).1)) from hW0 _,
      ← map_mul, ← map_mul, ← map_mul, ← map_mul, (hG _ _ (lt_zero γ) (cpt_bdH_eq_hz_of_isDiagonalBlockPair γ x hx)).2 k]
  have hC : ∀ x k, e (A k) * toQ (V0 x) = toQ (V0 x) * e (A k) := by
    intro x k
    rw [show toQ (V0 x) = e (R (cpt (bdH x).1)) from hW0 _, ← map_mul, ← map_mul, hCm _ (diag_bd x) k]
  obtain ⟨W', V, X, Y, n, β, U, U', h1, h2, hV, hYX, hVz, hmain⟩ :=
    assemble (fun γ x => IsDiagonalBlockPair γ.1 x.1.1 x.2.1) W0 V0 (fun k => e (A k)) hOq hT hL hC fun γ => ⟨lvl γ, isDiagonalBlockPair_lvl γ⟩
  refine ⟨W', V, X, Y, n, β, ?_, hYX, hVz, fun γ => hmain γ⟩
  have g1 : ι.mapMatrix U * ι.mapMatrix U' = 1 := by rw [← map_mul, h1, map_one]
  have g2 : ι.mapMatrix U' * ι.mapMatrix U = 1 := by rw [← map_mul, h2, map_one]
  refine alg2_of_conj_blockDiagonal ι a R m P hP htriv _ _ g1 g2 V fun x => ?_
  have e1 : (V x).map (fun o => ι (o : Ql p)) = ι.mapMatrix (toQ (V x)) := by ext i j; simp [toQ]
  rw [e1, hV x, map_mul, map_mul, show toQ (V0 x) = e (R (cpt (bdH x).1)) from hW0 _, cpt_bd]
  congr 2
  ext i j; simp [e]
end NonPolarizableAndCovers.J.LeviBranching
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
theorem branching_holds : NonPolarizableAndCovers.J.Brn := NonPolarizableAndCovers.J.LeviBranching.branching_main
end NonPolarizableAndCovers.J
end
end
