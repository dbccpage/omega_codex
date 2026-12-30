import Gln.Reciprocity.LocalLanglands.GodementJacquet.Propositions
import Gln.Reciprocity.LocalLanglands.GodementJacquet.ShellDecomposition
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures

open NumberField Filter Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace LocalLanglandsTheory
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob)

theorem j_torus : J_torus := fun x μ haar => by
  have : BorelSpace x.K := ⟨rfl⟩
  have : LocallyCompactSpace (SymplecticTransfer.IntegralGLSubgroup x.v (Fin 1)) := SymplecticTransfer.locallyCompactSpace_closed_subgroup SymplecticTransfer.integralGLSubgroup_compact.isClosed
  let e : SymplecticTransfer.IntegralGLSubgroup x.v (Fin 1) →* x.K := (Units.coeHom _).comp (GeneralLinearGroup.det.comp (Subgroup.subtype _))
  have val (k) : e k = k.1.val 0 0 := Matrix.det_fin_one _
  obtain ⟨κ, k0, h⟩ := shell_sum μ (SymplecticTransfer.normalizedHaar (SymplecticTransfer.IntegralGLSubgroup x.v (Fin 1)) Set.univ) e
    ((((Units.continuous_val.comp continuous_subtype_val).matrix_elem 0 0)).congr fun k => (val k).symm)
    (fun k l a => Subtype.ext (Units.ext (Matrix.ext fun i j => by
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, ← val, ← val, a])))
    (Set.ext fun a => ⟨by rintro ⟨k, rfl⟩; exact (SymplecticTransfer.mem_integralGL_iff_norm_det.1 k.2).2, fun (b : ‖a‖ = 1) =>
      ⟨⟨SymplecticTransfer.dg fun _ => Units.mk0 a (norm_ne_zero_iff.1 (b ▸ one_ne_zero)), SymplecticTransfer.diagonal_mem_integralGL_iff.2 fun _ => b⟩, (val _).trans (Matrix.diagonal_apply_eq _ _)⟩⟩)
    (fun _ a => SymplecticTransfer.addHaar_map_mul_left_local μ a) (fun _ a => SymplecticTransfer.integral_comp_mul_left_local μ a) (SymplecticTransfer.one_lt_residueCard₇ x.v) (fun l => (SymplecticTransfer.unif x.v ^ l).val) (fun l => SymplecticTransfer.norm_unif_zpow _ l)
    (fun _ a => SymplecticTransfer.exists_norm_zpow a)
  refine ⟨κ, k0, fun f F hf hF => ?_⟩
  rw [← h f hf, intN, ← (Equiv.funUnique (Fin 1) ℤ).tsum_eq]
  refine tsum_congr fun m => ?_
  have d : SymplecticTransfer.δnh x.v m = 1 := by simp [SymplecticTransfer.δnh]
  have t (k : SymplecticTransfer.IntegralGLSubgroup x.v (Fin 1)) : (SymplecticTransfer.tμ 1 x.v m * k.1).val 0 0 = (SymplecticTransfer.unif x.v ^ Equiv.funUnique (Fin 1) ℤ m).val * e k := by
    rw [val, Units.val_mul, SymplecticTransfer.tμ, SymplecticTransfer.diagonalGL_val, Matrix.diagonal_mul]
    rfl
  simp only [d, hF, t, one_pow, _root_.inv_one, Complex.ofReal_one, one_mul]

end LocalLanglandsTheory
