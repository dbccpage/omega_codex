import Gln.Results.Clauses.AutomorphicForms.Functoriality.Steps
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.SemisimpleMatrices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix Kronecker

noncomputable section
namespace MainClauses.ArithmeticGeometry.FunctorialOperations
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc

namespace WeilDeligneOperations

variable {n m : ℕ}

def kroneckerReindexed (A : LocalLanglandsTheory.Mat n) (B : LocalLanglandsTheory.Mat m) : LocalLanglandsTheory.Mat (n * m) := reindexAlgEquiv ℂ ℂ finProdFinEquiv (A ⊗ₖ B)

theorem kroneckerReindexed_mul (A A' : LocalLanglandsTheory.Mat n) (B B' : LocalLanglandsTheory.Mat m) : kroneckerReindexed A B * kroneckerReindexed A' B' = kroneckerReindexed (A * A') (B * B') := by
  rw [kroneckerReindexed, kroneckerReindexed, kroneckerReindexed, ← map_mul, mul_kronecker_mul]

theorem kroneckerReindexed_one : kroneckerReindexed (1 : LocalLanglandsTheory.Mat n) (1 : LocalLanglandsTheory.Mat m) = 1 := by rw [kroneckerReindexed, one_kronecker_one, map_one]

theorem kroneckerReindexed_smul_left (c : ℂ) (A : LocalLanglandsTheory.Mat n) (B : LocalLanglandsTheory.Mat m) : kroneckerReindexed (c • A) B = c • kroneckerReindexed A B := by rw [kroneckerReindexed, kroneckerReindexed, smul_kronecker, map_smul]

theorem kroneckerReindexed_smul_right (c : ℂ) (A : LocalLanglandsTheory.Mat n) (B : LocalLanglandsTheory.Mat m) : kroneckerReindexed A (c • B) = c • kroneckerReindexed A B := by rw [kroneckerReindexed, kroneckerReindexed, kronecker_smul, map_smul]

theorem kroneckerReindexed_apply (A : LocalLanglandsTheory.Mat n) (B : LocalLanglandsTheory.Mat m) (i j) :
    kroneckerReindexed A B i j = A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 * B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := rfl

theorem trace_kroneckerReindexed (A : LocalLanglandsTheory.Mat n) (B : LocalLanglandsTheory.Mat m) : (kroneckerReindexed A B).trace = A.trace * B.trace :=
  (finProdFinEquiv.symm.sum_comp fun i => (A ⊗ₖ B) i i).trans (trace_kronecker A B)

variable (m) in
def left : LocalLanglandsTheory.Mat n →ₐ[ℂ] LocalLanglandsTheory.Mat (n * m) := .ofLinearMap
  ⟨⟨fun A => kroneckerReindexed A 1, fun A A' => by rw [kroneckerReindexed, kroneckerReindexed, kroneckerReindexed, add_kronecker, map_add]⟩, fun c A => kroneckerReindexed_smul_left c A 1⟩ kroneckerReindexed_one
  fun A A' => (congrArg (kroneckerReindexed (A * A')) (mul_one 1).symm).trans (kroneckerReindexed_mul ..).symm

variable (n) in
def right : LocalLanglandsTheory.Mat m →ₐ[ℂ] LocalLanglandsTheory.Mat (n * m) := .ofLinearMap
  ⟨⟨fun B => kroneckerReindexed 1 B, fun B B' => by rw [kroneckerReindexed, kroneckerReindexed, kroneckerReindexed, kronecker_add, map_add]⟩, fun c B => kroneckerReindexed_smul_right c 1 B⟩ kroneckerReindexed_one
  fun B B' => (congrArg (kroneckerReindexed · (B * B')) (mul_one 1).symm).trans (kroneckerReindexed_mul ..).symm

theorem comm (A : LocalLanglandsTheory.Mat n) (B : LocalLanglandsTheory.Mat m) : Commute (kroneckerReindexed A (1 : LocalLanglandsTheory.Mat m)) (kroneckerReindexed 1 B) := by
  rw [Commute, SemiconjBy, kroneckerReindexed_mul, kroneckerReindexed_mul, mul_one, one_mul, mul_one, one_mul]

theorem semisimple_map (f : LocalLanglandsTheory.Mat n →ₐ[ℂ] LocalLanglandsTheory.Mat m) {A : LocalLanglandsTheory.Mat n} (h : ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsSemisimple A) : ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsSemisimple (f A) := by
  obtain ⟨p, s, e⟩ := ReciprocityAllWeights.FrobeniusSemisimplicity₂.isSemisimple_iff_separable.1 h
  exact ReciprocityAllWeights.FrobeniusSemisimplicity₂.isSemisimple_iff_separable.2 ⟨p, s, by rw [Polynomial.aeval_algHom_apply, e, map_zero]⟩

theorem isSemisimple_kroneckerReindexed {A : LocalLanglandsTheory.Mat n} {B : LocalLanglandsTheory.Mat m} (a : ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsSemisimple A) (b : ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsSemisimple B) : ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsSemisimple (kroneckerReindexed A B) := by
  have e : kroneckerReindexed A B = kroneckerReindexed A 1 * kroneckerReindexed 1 B := by rw [kroneckerReindexed_mul, mul_one, one_mul]
  have c : Commute (P.L (kroneckerReindexed A (1 : LocalLanglandsTheory.Mat m))) (P.L (kroneckerReindexed 1 B)) := by
    rw [Commute, SemiconjBy, ← P.L_mul, ← P.L_mul, (comm A B).eq]
  have := Module.End.IsSemisimple.mul_of_commute c (semisimple_map (left m) a) (semisimple_map (right n) b)
  rwa [← P.L_mul, ← e] at this

variable {x : Pt}

def tensor (V : ComplexWeilDeligne x n) (V' : ComplexWeilDeligne x m) : ComplexWeilDeligne x (n * m) where
  ρ := ⟨⟨fun w => kroneckerReindexed (V.ρ w) (V'.ρ w), by rw [map_one, map_one, kroneckerReindexed_one]⟩, fun w w' => by simp only [map_mul, kroneckerReindexed_mul]⟩
  N := kroneckerReindexed V.N 1 + kroneckerReindexed 1 V'.N
  smooth := by
    obtain ⟨N, f, h⟩ := V.smooth
    obtain ⟨N', f', h'⟩ := V'.smooth
    obtain ⟨M, g, -, a, b⟩ := exists_normal_gal_le_gal f f'
    exact ⟨M, g, fun w i j => (congrArg₂ kroneckerReindexed (h w i (a j)) (h' w i (b j))).trans kroneckerReindexed_one⟩
  nil := (comm _ _).isNilpotent_add (V.nil.map (left m)) (V'.nil.map (right n))
  rel w := by
    change kroneckerReindexed _ _ * _ = _ • (_ * kroneckerReindexed _ _)
    rw [mul_add, add_mul, smul_add, kroneckerReindexed_mul, kroneckerReindexed_mul, kroneckerReindexed_mul, kroneckerReindexed_mul, V.rel, V'.rel, kroneckerReindexed_smul_left, kroneckerReindexed_smul_right, mul_one, one_mul, mul_one, one_mul]

theorem isTensor (V : ComplexWeilDeligne x n) (V' : ComplexWeilDeligne x m) : IsWeilDeligneTensor V V' (tensor V V') :=
  ⟨fun _ => rfl, (map_add (reindexAlgEquiv ℂ ℂ finProdFinEquiv) _ _).symm⟩

theorem par_tensor (V : ComplexWeilDeligne x n) (V' : ComplexWeilDeligne x m) : (tensor V V').par = tenP (l := locOf x) V.par V'.par :=
  P.parTen x n m V V' _ (isTensor V V').1 (isTensor V V').2

theorem frobeniusSemisimple_tensor {V : ComplexWeilDeligne x n} {V' : ComplexWeilDeligne x m} (a : V.IsFrobeniusSemisimple) (b : V'.IsFrobeniusSemisimple) : (tensor V V').IsFrobeniusSemisimple := fun w h => isSemisimple_kroneckerReindexed (a w h) (b w h)

def contra (V : ComplexWeilDeligne x n) : ComplexWeilDeligne x n where
  ρ := dualMatrixRep₅ V.ρ
  N := -V.Nᵀ
  smooth := V.smooth.dual
  nil := by
    obtain ⟨k, h⟩ := V.nil
    exact IsNilpotent.neg ⟨k, by rw [← transpose_pow, h, transpose_zero]⟩
  rel w := by
    have d : deg x.k x.P (w⁻¹ : x.W) = -deg x.k x.P w := weil_deg_inv₂ weil x w.2
    change (V.ρ w⁻¹)ᵀ * _ = _ • (_ * (V.ρ w⁻¹)ᵀ)
    rw [mul_neg, neg_mul, ← transpose_mul, ← transpose_mul, V.rel, d, transpose_smul, smul_neg, smul_smul, _root_.zpow_neg,
      mul_inv_cancel₀ (P.nu_ne ℂ x _), one_smul]

theorem par_dual (V U : ComplexWeilDeligne x n) (hρ : ∀ w, U.ρ w = (V.ρ w⁻¹)ᵀ) (hN : U.N = -V.Nᵀ) : U.par = dualP (l := locOf x) V.par := by
  refine WeilDeligneTheory.Z_inj WeilDeligneTheory.weil x (funext fun t => funext fun g => ?_)
  refine (WeilDeligneTheory.P.Z_par U le_rfl t g).trans (.trans (Finset.sum_congr rfl fun j _ => congrArg (· * _) ?_)
    ((WeilDeligneTheory.Z_dual WeilDeligneTheory.weil x V.par t g).trans (WeilDeligneTheory.P.Z_par V le_rfl t g⁻¹)).symm)
  by_cases h : g ∈ x.W
  · have d : WeilDeligneTheory.deg x.k x.P ((⟨g, h⟩ : x.W)⁻¹ : x.W) = -WeilDeligneTheory.deg x.k x.P g := WeilDeligneTheory.weil_deg_inv₂ WeilDeligneTheory.weil x h
    have one : (((GaloisComparison.qq x.k x.P : ℂ) ^ (-WeilDeligneTheory.deg x.k x.P g))⁻¹) ^ j = WeilDeligneTheory.nrm x.k x.P j g := by
      rw [_root_.zpow_neg, inv_inv, WeilDeligneTheory.nrm, mul_comm, Complex.cpow_nat_mul, Complex.cpow_intCast]
    have rel := V.rel (⟨g, h⟩ : x.W)⁻¹
    rw [d] at rel
    have a : U.prim j g = WeilDeligneTheory.nrm x.k x.P j g * V.prim j g⁻¹ := by
      refine (WeilDeligneTheory.P.prim_eq U j ⟨g, h⟩).trans ?_
      rw [hρ, hN, ← one]
      exact (WeilDeligneDictionary.WeilDeligneDualParameter.primitiveTrace_transpose _ _ (WeilDeligneTheory.P.nu_ne ℂ x _) rel j).trans (congrArg (_ * ·) (WeilDeligneTheory.P.prim_eq V j (⟨g, h⟩ : x.W)⁻¹).symm)
    have b : WeilDeligneTheory.nrm x.k x.P (-((j : ℂ) / 2)) g⁻¹ = WeilDeligneTheory.nrm x.k x.P j g * WeilDeligneTheory.nrm x.k x.P (-((j : ℂ) / 2)) g :=
      (WeilDeligneTheory.nrm_inv WeilDeligneTheory.weil x _ h).trans (.trans (congrArg (WeilDeligneTheory.nrm x.k x.P · g) (by ring)) (congrFun (WeilDeligneTheory.nrm_add WeilDeligneTheory.weil x _ _) g))
    rw [a, b]
    ring
  · have a : U.prim j g = 0 := WeilDeligneTheory.subgroupExtendByZero_of_not_mem _ h
    have b : V.prim j g⁻¹ = 0 := WeilDeligneTheory.subgroupExtendByZero_of_not_mem _ fun k => h (inv_mem_iff.1 k)
    rw [a, b, zero_mul, zero_mul]

end WeilDeligneOperations
open WeilDeligneOperations

theorem st_wd : St_wd where
  tensor _ _ _ V V' := ⟨tensor V V', isTensor V V', par_tensor V V', frobeniusSemisimple_tensor⟩
  dual _ _ V := ⟨contra V, ⟨fun _ => rfl, rfl⟩, par_dual V _ (fun _ => rfl) rfl,
    fun h w k => WeilDeligneDictionary.WeilDeligneDualParameter.isSemisimple_transpose _ (h w⁻¹ fun i => k (inv_mem_iff.1 i))⟩
  restriction _ _ _ _ V o := ⟨WeilDeligneDictionary.WeilDeligneConjugateParameter.cjW o V, ⟨fun w => ⟨⟨_, (o.memW weil).1 (o.leW weil w.2)⟩, rfl, rfl⟩, rfl⟩, WeilDeligneDictionary.WeilDeligneConjugateParameter.par_conjWeilDeligne o V,
    fun h w k => h _ fun i => k ⟨(o.memI.2 i).1, ((o.eqW weil).le w.2).2⟩⟩

end MainClauses.ArithmeticGeometry.FunctorialOperations
