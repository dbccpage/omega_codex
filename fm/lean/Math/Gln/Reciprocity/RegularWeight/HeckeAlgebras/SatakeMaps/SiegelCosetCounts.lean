import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.DeepLevelOperators
import Gln.Reciprocity.RegularWeight.PadicGroups.Parahorics.TaylorWilesParahoric
import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.ParabolicSubgroup
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
section
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace WeightedShifting
namespace SiegelCosetStatements
def dTwo {F : Type} [Field F] [NumberField F] (w : Pl F) (m k : ℕ) : GL (Fin (m + m)) (Fv F w) :=
  AutomorphicCohomology.blockDiagonalGL m m (1, (UnitaryTraceFormula.tk w m k)⁻¹)
def SiegelCosetRepresentative : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (m M k : ℕ)
  (K : Subgroup (GL (Fin (m + m)) (Fv F w))) (p : AutomorphicCohomology.parJ (Fv F w) (m + m) m →* GL (Fin m) (Fv F w) × GL (Fin m) (Fv F w)),
  (∀ g, g ∈ K ↔ InParQ w m M g) → AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection m m p → k ≤ m →
  ∀ x ∈ K, ∃ y : AutomorphicCohomology.parJ (Fv F w) (m + m) m, y.1⁻¹ * (x * dTwo w m k) ∈ K ∧
    (p y).1 ∈ NormFunctor.IwahoriPowerSubgroup (v := w) m M ∧ ∃ b ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m), (p y).2 = b * (UnitaryTraceFormula.tk w m k)⁻¹
def QCount2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (m M k : ℕ)
  (K : Subgroup (GL (Fin (m + m)) (Fv F w))) (p : AutomorphicCohomology.parJ (Fv F w) (m + m) m →* GL (Fin m) (Fv F w) × GL (Fin m) (Fv F w)),
  (∀ g, g ∈ K ↔ InParQ w m M g) → AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection m m p → k ≤ m →
  (MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup w (Fin m))
    (((UnitaryTraceFormula.tk w m k)⁻¹ : GL (Fin m) (Fv F w)) : GL (Fin m) (Fv F w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin m))).Finite ∧
  ∀ d ∈ MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup w (Fin m))
    (((UnitaryTraceFormula.tk w m k)⁻¹ : GL (Fin m) (Fv F w)) : GL (Fin m) (Fv F w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin m)),
    Set.ncard {c : GL (Fin (m + m)) (Fv F w) ⧸ K | c ∈ MulAction.orbit K ((dTwo w m k : GL (Fin (m + m)) (Fv F w)) :
        GL (Fin (m + m)) (Fv F w) ⧸ K) ∧ ∃ y : AutomorphicCohomology.parJ (Fv F w) (m + m) m, y.1⁻¹ * c.out ∈ K ∧
      (((p y).2 : GL (Fin m) (Fv F w)) : GL (Fin m) (Fv F w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin m)) = d} = Ideal.absNorm w.asIdeal ^ (k * m)
end SiegelCosetStatements
end WeightedShifting
end
end
section
open scoped Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SiegelLeviProjection
open ParahoricBlockLemmas OnePlusSmallMatrixUnit ParahoricSubgroupBlocks ParahoricLeviProjection LowerBlockUnipotentMatrices IntegralBlockConjugation AutomorphicCohomology.BlockMatrixDecomposition
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {m M : ℕ}
theorem conjLowR (d : GL (Fin m) (Fv F w)) (Z : Matrix (Fin m) (Fin m) (Fv F w)) :
    (AutomorphicCohomology.blockDiagonalGL m m (1, d))⁻¹ * lowerUnipotentBlock₃ Z * AutomorphicCohomology.blockDiagonalGL m m (1, d) = lowerUnipotentBlock₃ ((d⁻¹).val * Z) := by
  have hi : (AutomorphicCohomology.blockDiagonalGL m m (1, d))⁻¹ = AutomorphicCohomology.blockDiagonalGL m m (1, d⁻¹) := by rw [← map_inv, Prod.inv_mk, inv_one]
  refine Units.ext ?_
  rw [hi, Units.val_mul, Units.val_mul, blockDiagonalGL_val, blockDiagonalGL_val]
  show AutomorphicCohomology.UnipotentRadicalStructureProof.rx (Fv F w) m m _ * AutomorphicCohomology.UnipotentRadicalStructureProof.rx (Fv F w) m m (Matrix.fromBlocks 1 0 Z 1) * AutomorphicCohomology.UnipotentRadicalStructureProof.rx (Fv F w) m m _ =
    AutomorphicCohomology.UnipotentRadicalStructureProof.rx (Fv F w) m m (Matrix.fromBlocks 1 0 ((d⁻¹).val * Z) 1)
  rw [← map_mul, ← map_mul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1
  simp
theorem valuation_minusculeDiagonal_le_one (k : ℕ) : ∀ i j, Valued.v ((UnitaryTraceFormula.tk w m k).val i j) ≤ 1 := by
  intro i j
  rw [← norm_le_one_iff_valued_le_one]
  have et : UnitaryTraceFormula.tk w m k = SymplecticTransfer.dg (fun i : Fin m => SymplecticTransfer.unif w ^ (if (i : ℕ) < k then (1 : ℤ) else 0)) := rfl
  have hq : (1 : ℝ) ≤ SymplecticTransfer.qv w := by
    have h0 := SymplecticTransfer.residueCard_pos₃ w
    unfold SymplecticTransfer.qv at h0 ⊢
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (fun h => by simp [h] at h0)
  rw [et, SymplecticTransfer.diagonalGL_val, Matrix.diagonal_apply]
  split_ifs with h1 h2
  · rw [SymplecticTransfer.norm_unif_zpow, zpow_neg_one]; exact inv_le_one_of_one_le₀ hq
  · rw [SymplecticTransfer.norm_unif_zpow]; simp
  · simp
theorem leviProjection_blockDiagonal {p : AutomorphicCohomology.parJ (Fv F w) (m + m) m →* GL (Fin m) (Fv F w) × GL (Fin m) (Fv F w)} (hp : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection m m p)
    (x y : GL (Fin m) (Fv F w)) : p ⟨AutomorphicCohomology.blockDiagonalGL m m (x, y), AutomorphicCohomology.UnipotentCoordinateConjugation.blockDiagonalGL_mem_maximalParabolic _ _⟩ = (x, y) := by
  have e := AutomorphicCohomology.UnipotentCoordinateConjugation.leviProjection_blockDiagonalGL (R := Fv F w) (a := m) (b := m) ⟨AutomorphicCohomology.blockDiagonalGL m m (x, y), AutomorphicCohomology.UnipotentCoordinateConjugation.blockDiagonalGL_mem_maximalParabolic _ _⟩ x y rfl
  refine Prod.ext (Units.ext (Matrix.ext fun i j => ?_)) (Units.ext (Matrix.ext fun i j => ?_))
  · rw [(hp _).1 i j]; exact congrArg (fun z : GL (Fin m) (Fv F w) × GL (Fin m) (Fv F w) => z.1.val i j) e
  · rw [(hp _).2 i j]; exact congrArg (fun z : GL (Fin m) (Fv F w) × GL (Fin m) (Fv F w) => z.2.val i j) e
theorem levi_proj_snd_mem_maximalCompact {K : Subgroup (GL (Fin (m + m)) (Fv F w))} {p : AutomorphicCohomology.parJ (Fv F w) (m + m) m →* GL (Fin m) (Fv F w) × GL (Fin m) (Fv F w)}
    (hK : ∀ g, g ∈ K ↔ InParQ w m M g) (hp : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection m m p) {z : AutomorphicCohomology.parJ (Fv F w) (m + m) m} (hz : z.1 ∈ K) :
    (p z).2 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m) := by
  have hG := ((hK _).1 hz).1
  refine mem_integralGL_of_valuation_le_one (fun i j => ?_) (fun i j => ?_)
  · rw [(hp _).2 i j]; exact (valuation_entries_le_one_of_mem_integralGL hG).1 _ _
  · rw [← Prod.snd_inv, ← map_inv, (hp _).2 i j]; exact (valuation_entries_le_one_of_mem_integralGL hG).2 _ _
end SiegelLeviProjection
end WeightedShifting
end
end
section
open scoped Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SiegelCosetRepresentatives
open ParahoricBlockLemmas OnePlusSmallMatrixUnit ParahoricSubgroupBlocks ParahoricLeviProjection LowerBlockUnipotentMatrices IntegralBlockConjugation ParahoricCosetRepresentatives SiegelLeviProjection AutomorphicCohomology.BlockMatrixDecomposition
theorem siegelCosetRepresentative_holds : SiegelCosetStatements.SiegelCosetRepresentative := by
  intro F _ _ w m M k K p hK hp hk x hx
  obtain ⟨xK, xL, A, hA, eA⟩ := (hK x).1 hx
  obtain ⟨xK', xL', A', hA', eA'⟩ := (hK x⁻¹).1 (inv_mem hx)
  have xi := (valuation_entries_le_one_of_mem_integralGL xK).1
  have xi' := (valuation_entries_le_one_of_mem_integralGL xK).2
  set C := x.val.submatrix (Fin.natAdd m) (Fin.castAdd m) with hCd
  set D := x.val.submatrix (Fin.natAdd m) (Fin.natAdd m) with hDd
  set B := x.val.submatrix (Fin.castAdd m) (Fin.natAdd m) with hBd
  set C' := (x⁻¹).val.submatrix (Fin.natAdd m) (Fin.castAdd m) with hC'd
  set D' := (x⁻¹).val.submatrix (Fin.natAdd m) (Fin.natAdd m) with hD'd
  have hDD : C' * B + D' * D = 1 := by
    rw [hC'd, hBd, hD'd, hDd, ← subMul, ← Units.val_mul, inv_mul_cancel, Units.val_one, nn_one]
  obtain ⟨U, hU, hUv⟩ := one_add_mem_iwahoriPowerSubgroup M (-(C' * B)) fun a b => by
    rw [Matrix.neg_apply, Valuation.map_neg]; exact mulSmall' _ _ (fun i j => xL' i j) (fun i j => xi _ _) a b
  have hUD : U.val = D' * D := by rw [hUv, eq_sub_of_add_eq' hDD, sub_eq_add_neg]
  have hUi := (valuation_entries_le_one_of_mem_integralGL (iwahoriPowerSubgroup_le₃ M hU)).2
  set Z := -(((U⁻¹).val * D') * C) with hZd
  have hZs : ∀ a b, Valued.v (Z a b) < 1 := fun a b => by
    rw [hZd, Matrix.neg_apply, Valuation.map_neg]
    exact mulSmall _ _ (mulInt _ _ hUi fun i j => xi' _ _) (fun i j => xL i j) a b
  have hl : ((U⁻¹).val * D') * D = 1 := by
    rw [Matrix.mul_assoc, ← hUD, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hr : D * ((U⁻¹).val * D') = 1 := mul_eq_one_comm.1 hl
  have hCZ : C + D * Z = 0 := by rw [hZd, Matrix.mul_neg, ← Matrix.mul_assoc, hr, Matrix.one_mul, add_neg_cancel]
  have hLK : lowerUnipotentBlock₃ Z ∈ K := lowerUnipotentBlock_mem_parahoric hK Z hZs
  set y₀ := x * lowerUnipotentBlock₃ Z with hy₀d
  have hy₀K : y₀ ∈ K := mul_mem hx hLK
  have hlow : ∀ i j, y₀.val (Fin.natAdd m i) (Fin.castAdd m j) = 0 := by
    intro i j
    have h1 : y₀.val.submatrix (Fin.natAdd m) (Fin.castAdd m) = C * (lowerUnipotentBlock₃ Z).val.submatrix (Fin.castAdd m) (Fin.castAdd m) +
        D * (lowerUnipotentBlock₃ Z).val.submatrix (Fin.natAdd m) (Fin.castAdd m) := by rw [hy₀d, Units.val_mul, subMul]
    have e1 : (lowerUnipotentBlock₃ Z).val.submatrix (Fin.castAdd m) (Fin.castAdd m) = 1 := Matrix.ext fun a b => reindex_fromBlocks_castAdd_castAdd _ _ _ _ a b
    have e2 : (lowerUnipotentBlock₃ Z).val.submatrix (Fin.natAdd m) (Fin.castAdd m) = Z := Matrix.ext fun a b => reindex_fromBlocks_natAdd_castAdd _ _ _ _ a b
    rw [e1, e2, Matrix.mul_one, hCZ] at h1
    exact congrFun (congrFun h1 i) j
  have hy₀P : y₀ ∈ AutomorphicCohomology.parJ (Fv F w) (m + m) m := by
    refine ⟨blockZero hlow, ?_⟩
    rw [Matrix.coe_units_inv]
    let _ := y₀.invertible
    exact Matrix.blockTriangular_inv_of_blockTriangular (blockZero hlow)
  set δ := AutomorphicCohomology.blockDiagonalGL m m (1, (UnitaryTraceFormula.tk w m k)⁻¹) with hδd
  have pδ : p ⟨δ, AutomorphicCohomology.UnipotentCoordinateConjugation.blockDiagonalGL_mem_maximalParabolic _ _⟩ = (1, (UnitaryTraceFormula.tk w m k)⁻¹) := leviProjection_blockDiagonal hp _ _
  refine ⟨⟨y₀, hy₀P⟩ * ⟨δ, AutomorphicCohomology.UnipotentCoordinateConjugation.blockDiagonalGL_mem_maximalParabolic _ _⟩, ?_, ?_, (p ⟨y₀, hy₀P⟩).2, levi_proj_snd_mem_maximalCompact hK hp hy₀K, ?_⟩
  · show (y₀ * δ)⁻¹ * (x * δ) ∈ K
    have e : (y₀ * δ)⁻¹ * (x * δ) = δ⁻¹ * lowerUnipotentBlock₃ (-Z) * δ := by
      rw [← lowerUnipotentBlock_inv]; simp only [hy₀d, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    rw [e, hδd, conjLowR, inv_inv]
    exact lowerUnipotentBlock_mem_parahoric hK _ (mulSmall _ _ (valuation_minusculeDiagonal_le_one k) (fun a b => by rw [Matrix.neg_apply, Valuation.map_neg]; exact hZs a b))
  · rw [map_mul, Prod.fst_mul, pδ, mul_one]; exact leviProj_fst_mem_kone hK hp hy₀K
  · rw [map_mul, Prod.snd_mul, pδ]
end SiegelCosetRepresentatives
end WeightedShifting
end
end
section
open scoped Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SiegelDiagonalElement
open ParahoricBlockLemmas ParahoricLeviProjection LowerBlockUnipotentMatrices UnitaryTraceFormula.UltrametricIntegralMatrices UnitaryTraceFormula.HeckeDoubleCosetSums
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {m M : ℕ}
theorem gEq {R : Type} [Field R] (x y : GL (Fin m) R) (n : Matrix (Fin m) (Fin m) R) :
    UnitaryTraceFormula.UltrametricIntegralMatrices.gB x y n = UnitaryTraceFormula.ParabolicDescentClasses.gB x y n := rfl
theorem blockTriangular_mem_parabolic₂ {R : Type} [Field R] (x y : GL (Fin m) R) (n : Matrix (Fin m) (Fin m) R) :
    UnitaryTraceFormula.UltrametricIntegralMatrices.gB x y n ∈ AutomorphicCohomology.parJ R (m + m) m := by
  rw [gEq]; exact BlockTriangularMembership.blockTriangular_mem_parabolic x y n
theorem pOf {R : Type} [Field R] {p : AutomorphicCohomology.parJ R (m + m) m →* GL (Fin m) R × GL (Fin m) R} (hp : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection m m p)
    (x y : GL (Fin m) R) (n : Matrix (Fin m) (Fin m) R) : p ⟨UnitaryTraceFormula.UltrametricIntegralMatrices.gB x y n, blockTriangular_mem_parabolic₂ x y n⟩ = (x, y) := by
  refine Prod.ext (Units.ext (Matrix.ext fun i j => ?_)) (Units.ext (Matrix.ext fun i j => ?_))
  · rw [(hp _).1 i j]; show (UnitaryTraceFormula.UltrametricIntegralMatrices.gB x y n).val _ _ = _; rw [val_blockTriangularGL₂, blockTriangular_castAdd_castAdd₄]
  · rw [(hp _).2 i j]; show (UnitaryTraceFormula.UltrametricIntegralMatrices.gB x y n).val _ _ = _; rw [val_blockTriangularGL₂, blockTriangular_natAdd_natAdd₄]
theorem inK {K : Subgroup (GL (Fin (m + m)) (Fv F w))} (hK : ∀ g, g ∈ K ↔ InParQ w m M g) {x y : GL (Fin m) (Fv F w)}
    (hx : x ∈ NormFunctor.IwahoriPowerSubgroup (v := w) m M) (hy : y ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m)) {n : Matrix (Fin m) (Fin m) (Fv F w)}
    (hn : ∀ i j, Valued.v (n i j) ≤ 1) : UnitaryTraceFormula.UltrametricIntegralMatrices.gB x y n ∈ K := by
  rw [gEq]; exact BlockTriangularMembership.gBinK hK hx hy hn
theorem one_mem_iwahoriPowerSubgroup : (1 : GL (Fin m) (Fv F w)) ∈ NormFunctor.IwahoriPowerSubgroup (v := w) m M := one_mem _
theorem kLe {K : Subgroup (GL (Fin (m + m)) (Fv F w))} (hK : ∀ g, g ∈ K ↔ InParQ w m M g) {g : GL (Fin (m + m)) (Fv F w)}
    (hg : g ∈ K) : g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (m + m)) := ((hK g).1 hg).1
theorem dTwo_eq (k : ℕ) : SiegelCosetStatements.dTwo w m k = UnitaryTraceFormula.UltrametricIntegralMatrices.gB 1 (UnitaryTraceFormula.tk w m k)⁻¹ 0 := by
  refine Units.ext ?_
  rw [val_blockTriangularGL₂]
  show (AutomorphicCohomology.blockDiagonalGL m m (1, (UnitaryTraceFormula.tk w m k)⁻¹)).val = _
  rw [AutomorphicCohomology.BlockMatrixDecomposition.blockDiagonalGL_val]
  simp [bm, Matrix.coe_reindexAlgEquiv]
theorem dCc {k : ℕ} (hk : k ≤ m) : SiegelCosetStatements.dTwo w m k ∈ InverseDoubleCosetSet w (m + m) (0 + k) := by
  rw [dTwo_eq]
  refine block_mem_inverseDoubleCosetSet (mem_inverseDoubleCoset_zero (one_mem _)) (inv_tk_mem_Cc hk) ?_ ?_
  · intro i j; simp
  · intro i j; simp
end SiegelDiagonalElement
end WeightedShifting
end
end
section
open scoped Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SiegelParabolicOrbits
open ParahoricBlockLemmas ParahoricLeviProjection LowerBlockUnipotentMatrices SiegelLeviProjection SiegelCosetRepresentatives SiegelDiagonalElement UnitaryTraceFormula.UltrametricIntegralMatrices UnitaryTraceFormula.HeckeDoubleCosetSums
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {m M k : ℕ}
theorem parabolic_eq_blockTriangular {p : AutomorphicCohomology.parJ (Fv F w) (m + m) m →* GL (Fin m) (Fv F w) × GL (Fin m) (Fv F w)} (hp : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection m m p)
    (z : AutomorphicCohomology.parJ (Fv F w) (m + m) m) :
    z.1 = UnitaryTraceFormula.UltrametricIntegralMatrices.gB (p z).1 (p z).2 (z.1.val.submatrix (Fin.castAdd m) (Fin.natAdd m)) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [val_blockTriangularGL₂]
  refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i <;> refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
  · rw [blockTriangular_castAdd_castAdd₄, (hp z).1]
  · rw [blockTriangular_castAdd_natAdd₂]; rfl
  · rw [blockTriangular_natAdd_castAdd₃]; exact z.2.1 (by simp [not_le.2 j'.isLt])
  · rw [blockTriangular_natAdd_natAdd₄, (hp z).2]
theorem outOrb {K : Subgroup (GL (Fin (m + m)) (Fv F w))} (hK : ∀ g, g ∈ K ↔ InParQ w m M g) (hk : k ≤ m)
    {c : GL (Fin (m + m)) (Fv F w) ⧸ K}
    (hc : c ∈ MulAction.orbit K ((SiegelCosetStatements.dTwo w m k : GL (Fin (m + m)) (Fv F w)) : GL (Fin (m + m)) (Fv F w) ⧸ K)) :
    ∃ x ∈ K, ∃ h ∈ K, c.out = x * SiegelCosetStatements.dTwo w m k * h := by
  obtain ⟨x, rfl⟩ := hc
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K (x.1 * SiegelCosetStatements.dTwo w m k)
  exact ⟨x.1, x.2, h.1, h.2, hh⟩
theorem outCc {K : Subgroup (GL (Fin (m + m)) (Fv F w))} (hK : ∀ g, g ∈ K ↔ InParQ w m M g) (hk : k ≤ m)
    {c : GL (Fin (m + m)) (Fv F w) ⧸ K}
    (hc : c ∈ MulAction.orbit K ((SiegelCosetStatements.dTwo w m k : GL (Fin (m + m)) (Fv F w)) : GL (Fin (m + m)) (Fv F w) ⧸ K)) :
    c.out ∈ InverseDoubleCosetSet w (m + m) (0 + k) := by
  obtain ⟨x, hx, h, hh, e⟩ := outOrb hK hk hc
  rw [e]; exact Cc_K (dCc hk) (kLe hK hx) (kLe hK hh)
theorem exists_out_eq_blockTriangular_mul {K : Subgroup (GL (Fin (m + m)) (Fv F w))}
    {p : AutomorphicCohomology.parJ (Fv F w) (m + m) m →* GL (Fin m) (Fv F w) × GL (Fin m) (Fv F w)}
    (hK : ∀ g, g ∈ K ↔ InParQ w m M g) (hp : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection m m p) (hk : k ≤ m)
    {c : GL (Fin (m + m)) (Fv F w) ⧸ K}
    (hc : c ∈ MulAction.orbit K ((SiegelCosetStatements.dTwo w m k : GL (Fin (m + m)) (Fv F w)) : GL (Fin (m + m)) (Fv F w) ⧸ K))
    {y : AutomorphicCohomology.parJ (Fv F w) (m + m) m} (hy : y.1⁻¹ * c.out ∈ K) {B : GL (Fin m) (Fv F w)} (hB : B⁻¹ * (p y).2 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m)) :
    ∃ V : Matrix (Fin m) (Fin m) (Fv F w), ∃ κ ∈ K, c.out = UnitaryTraceFormula.UltrametricIntegralMatrices.gB 1 B V * κ := by
  obtain ⟨x, hx, h, hh, e⟩ := outOrb hK hk hc
  obtain ⟨y0, hy01, hy0A, -⟩ := siegelCosetRepresentative_holds F w m M k K p hK hp hk x hx
  have hy0c : y0.1⁻¹ * c.out ∈ K := by rw [e, ← mul_assoc]; exact mul_mem hy01 hh
  have hyy0 : (y⁻¹ * y0).1 ∈ K := by
    have := mul_mem hy (inv_mem hy0c)
    simpa [mul_assoc] using this
  have hA : (p y).1 ∈ NormFunctor.IwahoriPowerSubgroup (v := w) m M := by
    have h1 := leviProj_fst_mem_kone hK hp hyy0
    rw [map_mul, map_inv, Prod.fst_mul, Prod.fst_inv] at h1
    have := mul_mem hy0A (inv_mem h1)
    simpa using this
  set κ₂ := B⁻¹ * (p y).2 with hκ₂
  set V0 := y.1.val.submatrix (Fin.castAdd m) (Fin.natAdd m) with hV0
  have eg : UnitaryTraceFormula.UltrametricIntegralMatrices.gB 1 B (V0 * (κ₂⁻¹).val) * UnitaryTraceFormula.UltrametricIntegralMatrices.gB (p y).1 κ₂ 0 = y.1 := by
    rw [parabolic_eq_blockTriangular hp y, blockTriangularGL_mul₂, one_mul, hκ₂, mul_inv_cancel_left, Matrix.mul_zero, zero_add, Matrix.mul_assoc, Units.inv_mul,
      Matrix.mul_one]
  refine ⟨V0 * (κ₂⁻¹).val, UnitaryTraceFormula.UltrametricIntegralMatrices.gB (p y).1 κ₂ 0 * (y.1⁻¹ * c.out),
    mul_mem (inK hK hA hB fun i j => by simp) hy, ?_⟩
  rw [← mul_assoc, eg, mul_inv_cancel_left]
end SiegelParabolicOrbits
end WeightedShifting
end
end
section
open scoped Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SiegelOrbitDecomposition
open ParahoricBlockLemmas ParahoricLeviProjection LowerBlockUnipotentMatrices SiegelLeviProjection SiegelCosetRepresentatives SiegelDiagonalElement SiegelParabolicOrbits UnitaryTraceFormula.UltrametricIntegralMatrices UnitaryTraceFormula.HeckeDoubleCosetSums
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {m M k : ℕ}
theorem wInt {B : GL (Fin m) (Fv F w)} {V : Matrix (Fin m) (Fin m) (Fv F w)}
    (hV : UnitaryTraceFormula.UltrametricIntegralMatrices.gB 1 B V ∈ InverseDoubleCosetSet w (m + m) (0 + k)) : ∀ i j, Valued.v ((V * (B⁻¹).val) i j) ≤ 1 := by
  intro i j
  rw [← norm_le_one_iff_valued_le_one]
  have h := hV.1 (Fin.castAdd m i) (Fin.natAdd m j)
  rw [blockTriangularGL_inv₂, val_blockTriangularGL₂, blockTriangular_castAdd_natAdd₂] at h
  simpa using h
theorem decomp {K : Subgroup (GL (Fin (m + m)) (Fv F w))} (hK : ∀ g, g ∈ K ↔ InParQ w m M g)
    {b h' : GL (Fin m) (Fv F w)} (hb : b ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (hh : h' ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m))
    {V : Matrix (Fin m) (Fin m) (Fv F w)} (hV : UnitaryTraceFormula.UltrametricIntegralMatrices.gB 1 (b * (UnitaryTraceFormula.tk w m k)⁻¹ * h') V ∈ InverseDoubleCosetSet w (m + m) (0 + k)) :
    ∃ k₁ ∈ K, ∃ k₂ ∈ K, UnitaryTraceFormula.UltrametricIntegralMatrices.gB 1 (b * (UnitaryTraceFormula.tk w m k)⁻¹ * h') V = k₁ * SiegelCosetStatements.dTwo w m k * k₂ := by
  set B := b * (UnitaryTraceFormula.tk w m k)⁻¹ * h' with hBd
  set W := V * (B⁻¹).val with hWd
  refine ⟨UnitaryTraceFormula.UltrametricIntegralMatrices.gB 1 1 W * UnitaryTraceFormula.UltrametricIntegralMatrices.gB 1 b 0, mul_mem (inK hK one_mem_iwahoriPowerSubgroup (one_mem _) (wInt hV))
    (inK hK one_mem_iwahoriPowerSubgroup hb fun i j => by simp), UnitaryTraceFormula.UltrametricIntegralMatrices.gB 1 h' 0, inK hK one_mem_iwahoriPowerSubgroup hh fun i j => by simp, ?_⟩
  rw [dTwo_eq, blockTriangularGL_mul₂, blockTriangularGL_mul₂, blockTriangularGL_mul₂]
  have eW : W * B.val = V := by rw [hWd, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  simp only [mul_one, one_mul, Units.val_one, zero_add]
  rw [← eW, hBd]
  simp only [Units.val_mul, Matrix.mul_assoc]
theorem memOrb {K : Subgroup (GL (Fin (m + m)) (Fv F w))} (hK : ∀ g, g ∈ K ↔ InParQ w m M g)
    {b h' : GL (Fin m) (Fv F w)} (hb : b ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (hh : h' ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m))
    {V : Matrix (Fin m) (Fin m) (Fv F w)} (hV : UnitaryTraceFormula.UltrametricIntegralMatrices.gB 1 (b * (UnitaryTraceFormula.tk w m k)⁻¹ * h') V ∈ InverseDoubleCosetSet w (m + m) (0 + k)) :
    ((UnitaryTraceFormula.UltrametricIntegralMatrices.gB 1 (b * (UnitaryTraceFormula.tk w m k)⁻¹ * h') V : GL (Fin (m + m)) (Fv F w)) : GL (Fin (m + m)) (Fv F w) ⧸ K) ∈
      MulAction.orbit K ((SiegelCosetStatements.dTwo w m k : GL (Fin (m + m)) (Fv F w)) : GL (Fin (m + m)) (Fv F w) ⧸ K) := by
  obtain ⟨k₁, hk₁, k₂, hk₂, e⟩ := decomp hK hb hh hV
  refine ⟨⟨k₁, hk₁⟩, ?_⟩
  rw [e]
  exact (QuotientGroup.mk_mul_of_mem _ hk₂).symm
theorem coset_eq_of_out_eq_mod_integralGL {K : Subgroup (GL (Fin (m + m)) (Fv F w))} (hK : ∀ g, g ∈ K ↔ InParQ w m M g)
    {B : GL (Fin m) (Fv F w)} {c₁ c₂ : GL (Fin (m + m)) (Fv F w) ⧸ K} {V₁ V₂ : Matrix (Fin m) (Fin m) (Fv F w)}
    {κ₁ κ₂ : GL (Fin (m + m)) (Fv F w)} (h₁ : κ₁ ∈ K) (h₂ : κ₂ ∈ K)
    (e₁ : c₁.out = UnitaryTraceFormula.UltrametricIntegralMatrices.gB 1 B V₁ * κ₁) (e₂ : c₂.out = UnitaryTraceFormula.UltrametricIntegralMatrices.gB 1 B V₂ * κ₂)
    (he : ((c₁.out : GL (Fin (m + m)) (Fv F w)) : GL (Fin (m + m)) (Fv F w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin (m + m))) = (c₂.out : GL (Fin (m + m)) (Fv F w))) :
    c₁ = c₂ := by
  have hm := QuotientGroup.eq.1 he
  set g := (UnitaryTraceFormula.UltrametricIntegralMatrices.gB 1 B V₁)⁻¹ * UnitaryTraceFormula.UltrametricIntegralMatrices.gB 1 B V₂ with hg
  have eg : c₁.out⁻¹ * c₂.out = κ₁⁻¹ * g * κ₂ := by rw [e₁, e₂, hg]; group
  have hgG : g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (m + m)) := by
    have := mul_mem (mul_mem (kLe hK h₁) hm) (inv_mem (kLe hK h₂))
    rwa [eg, show κ₁ * (κ₁⁻¹ * g * κ₂) * κ₂⁻¹ = g by group] at this
  have eg2 : g = UnitaryTraceFormula.UltrametricIntegralMatrices.gB 1 1 ((1⁻¹ : GL (Fin m) (Fv F w)).val * V₂ + -((1⁻¹ : GL (Fin m) (Fv F w)).val * V₁ * (B⁻¹).val) * B.val) := by
    rw [hg, blockTriangularGL_inv₂, blockTriangularGL_mul₂, inv_mul_cancel, inv_mul_cancel]
  rw [eg2] at hgG
  have hN := (blockTriangularGL_mem_maximalCompact_iff₂.1 hgG).2.2
  have hgK : g ∈ K := by
    rw [eg2]; exact inK hK one_mem_iwahoriPowerSubgroup (one_mem _) fun i j => (norm_le_one_iff_valued_le_one _).1 (hN i j)
  have hc : c₁.out⁻¹ * c₂.out ∈ K := by rw [eg]; exact mul_mem (mul_mem (inv_mem h₁) hgK) h₂
  rw [← QuotientGroup.out_eq' c₁, ← QuotientGroup.out_eq' c₂]
  exact QuotientGroup.eq.2 hc
end SiegelOrbitDecomposition
end WeightedShifting
end
end
section
open scoped Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SiegelCosetCount
open ParahoricBlockLemmas ParahoricLeviProjection SiegelLeviProjection SiegelDiagonalElement SiegelParabolicOrbits SiegelOrbitDecomposition UnitaryTraceFormula.UltrametricIntegralMatrices UnitaryTraceFormula.HeckeDoubleCosetSums
theorem qCount2_holds : SiegelCosetStatements.QCount2 := by
  intro F _ _ w m M k K p hK hp hk
  classical
  refine ⟨(UnitarySimilitudeShimura.B1.finite_doubleCoset_of_isOpen_isCompact (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (SymplecticTransfer.integralGLSubgroup_open (v := w)) (SymplecticTransfer.integralGLSubgroup_compact (v := w)) (UnitaryTraceFormula.tk w m k)⁻¹).subset
    (by rintro _ ⟨a, rfl⟩; exact ⟨a.1, a.2, rfl⟩), fun d hd => ?_⟩
  obtain ⟨b, hbd⟩ := hd
  obtain ⟨h', hh'⟩ := QuotientGroup.mk_out_eq_mul (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (b.1 * (UnitaryTraceFormula.tk w m k)⁻¹)
  have eB : d.out = b.1 * (UnitaryTraceFormula.tk w m k)⁻¹ * h'.1 := by rw [← hbd]; exact hh'
  set B := d.out with hBd
  have hBC : B ∈ InverseDoubleCosetSet w m k := by rw [eB]; exact Cc_K (inv_tk_mem_Cc hk) b.2 h'.2
  set T2 : Set (GL (Fin (m + m)) (Fv F w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin (m + m))) :=
    {c | ∃ u, UnitaryTraceFormula.UltrametricIntegralMatrices.gB 1 B u ∈ InverseDoubleCosetSet w (m + m) (0 + k) ∧ c = ((UnitaryTraceFormula.UltrametricIntegralMatrices.gB 1 B u : GL (Fin (m + m)) (Fv F w)) :
      GL (Fin (m + m)) (Fv F w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin (m + m)))} with hT2
  have hT2f : T2.Finite := by
    refine (UnitarySimilitudeShimura.B1.finite_doubleCoset_of_isOpen_isCompact (SymplecticTransfer.IntegralGLSubgroup w (Fin (m + m))) (SymplecticTransfer.integralGLSubgroup_open (v := w)) (SymplecticTransfer.integralGLSubgroup_compact (v := w))
      (SiegelCosetStatements.dTwo w m k)).subset ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [eB] at hu
    obtain ⟨k₁, hk₁, k₂, hk₂, e⟩ := decomp hK b.2 h'.2 hu
    refine ⟨k₁, kLe hK hk₁, ?_⟩
    rw [eB, e]
    exact QuotientGroup.mk_mul_of_mem _ (kLe hK hk₂)
  have hcard := fib_card (a := m) (b := m) (A := 1) (B := B) (i := 0) (j := k) (mem_inverseDoubleCoset_zero (one_mem _)) hBC hT2f.toFinset
    (fun c => hT2f.mem_toFinset)
  have hN : hT2f.toFinset.card = Ideal.absNorm w.asIdeal ^ (k * m) := by
    have e : ((hT2f.toFinset.card : ℕ) : ℝ) = ((Ideal.absNorm w.asIdeal ^ (k * m) : ℕ) : ℝ) := by
      rw [hcard]; unfold SymplecticTransfer.qv; push_cast
      rw [← zpow_natCast]; congr 1; push_cast; ring
    exact_mod_cast e
  have rep : ∀ c ∈ {c : GL (Fin (m + m)) (Fv F w) ⧸ K | c ∈ MulAction.orbit K ((SiegelCosetStatements.dTwo w m k : GL (Fin (m + m)) (Fv F w)) :
        GL (Fin (m + m)) (Fv F w) ⧸ K) ∧ ∃ y : AutomorphicCohomology.parJ (Fv F w) (m + m) m, y.1⁻¹ * c.out ∈ K ∧
      (((p y).2 : GL (Fin m) (Fv F w)) : GL (Fin m) (Fv F w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin m)) = d},
      ∃ V : Matrix (Fin m) (Fin m) (Fv F w), ∃ κ ∈ K, c.out = UnitaryTraceFormula.UltrametricIntegralMatrices.gB 1 B V * κ := by
    rintro c ⟨hco, y, hy, hyd⟩
    refine exists_out_eq_blockTriangular_mul hK hp hk hco hy (QuotientGroup.eq.1 ?_)
    rw [hBd, QuotientGroup.out_eq', hyd]
  rw [← hN, ← Set.ncard_eq_toFinset_card T2 hT2f]
  refine Set.ncard_congr (fun c _ => ((c.out : GL (Fin (m + m)) (Fv F w)) : GL (Fin (m + m)) (Fv F w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin (m + m))))
    ?_ ?_ ?_
  · intro c hc
    obtain ⟨V, κ, hκ, e⟩ := rep c hc
    refine ⟨V, ?_, ?_⟩
    · have := Cc_K (outCc hK hk hc.1) (one_mem _) (kLe hK (inv_mem hκ))
      rwa [one_mul, e, mul_inv_cancel_right] at this
    · rw [e]; exact QuotientGroup.mk_mul_of_mem _ (kLe hK hκ)
  · intro c₁ c₂ h₁ h₂ he
    obtain ⟨V₁, κ₁, hκ₁, e₁⟩ := rep c₁ h₁
    obtain ⟨V₂, κ₂, hκ₂, e₂⟩ := rep c₂ h₂
    exact coset_eq_of_out_eq_mod_integralGL hK hκ₁ hκ₂ e₁ e₂ he
  · rintro t ⟨u, hu, rfl⟩
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K (UnitaryTraceFormula.UltrametricIntegralMatrices.gB 1 B u)
    have hu' := hu
    rw [eB] at hu'
    have hO := memOrb hK b.2 h'.2 hu'
    rw [← eB] at hO
    refine ⟨((UnitaryTraceFormula.UltrametricIntegralMatrices.gB 1 B u : GL (Fin (m + m)) (Fv F w)) : GL (Fin (m + m)) (Fv F w) ⧸ K),
      ⟨hO, ⟨UnitaryTraceFormula.UltrametricIntegralMatrices.gB 1 B u, blockTriangular_mem_parabolic₂ 1 B u⟩, ?_, ?_⟩, ?_⟩
    · show (UnitaryTraceFormula.UltrametricIntegralMatrices.gB 1 B u)⁻¹ * _ ∈ K
      rw [hh, inv_mul_cancel_left]; exact h.2
    · rw [pOf hp, hBd, QuotientGroup.out_eq']
    · show ((((UnitaryTraceFormula.UltrametricIntegralMatrices.gB 1 B u : GL (Fin (m + m)) (Fv F w)) : GL (Fin (m + m)) (Fv F w) ⧸ K).out : GL (Fin (m + m)) (Fv F w)) :
        GL (Fin (m + m)) (Fv F w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin (m + m))) = _
      rw [hh]; exact QuotientGroup.mk_mul_of_mem _ (kLe hK h.2)
end SiegelCosetCount
end WeightedShifting
end
end
section
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace LocalSiegelSatake
open ParahoricLeviProjection SiegelCosetStatements SiegelLeviProjection SiegelCosetRepresentatives
variable {F : Type} [Field F] [NumberField F] {w : _root_.AdelicSymplecticBasics.Pl F} {m M k : ℕ}
theorem exists_parabolic_rep_mem_iwahoriPowerSubgroup {K : Subgroup (GL (Fin (m + m)) (_root_.AdelicSymplecticBasics.Fv F w))}
    {p : AutomorphicCohomology.parJ (_root_.AdelicSymplecticBasics.Fv F w) (m + m) m →* GL (Fin m) (_root_.AdelicSymplecticBasics.Fv F w) × GL (Fin m) (_root_.AdelicSymplecticBasics.Fv F w)}
    (hK : ∀ g, g ∈ K ↔ InParQ w m M g) (hp : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection m m p) (hk : k ≤ m)
    (c : GL (Fin (m + m)) (_root_.AdelicSymplecticBasics.Fv F w) ⧸ K) (hc : c ∈ _root_.MulAction.orbit K ((dTwo w m k : GL (Fin (m + m)) (_root_.AdelicSymplecticBasics.Fv F w)) : GL (Fin (m + m)) (_root_.AdelicSymplecticBasics.Fv F w) ⧸ K)) :
    ∃ y : AutomorphicCohomology.parJ (_root_.AdelicSymplecticBasics.Fv F w) (m + m) m, y.1⁻¹ * c.out ∈ K ∧ (p y).1 ∈ NormFunctor.IwahoriPowerSubgroup (v := w) m M ∧
      (((p y).2 : GL (Fin m) (_root_.AdelicSymplecticBasics.Fv F w)) : GL (Fin m) (_root_.AdelicSymplecticBasics.Fv F w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin m)) ∈ _root_.MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup w (Fin m))
        (((UnitaryTraceFormula.tk w m k)⁻¹ : GL (Fin m) (_root_.AdelicSymplecticBasics.Fv F w)) : GL (Fin m) (_root_.AdelicSymplecticBasics.Fv F w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin m)) := by
  obtain ⟨x, rfl⟩ := hc
  obtain ⟨y, hy1, hy2, b, hb, hpb⟩ := siegelCosetRepresentative_holds F w m M k K p hK hp hk x.1 x.2
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K (x.1 * dTwo w m k)
  refine ⟨y, ?_, hy2, ⟨⟨b, hb⟩, ?_⟩⟩
  · have e : (x • ((dTwo w m k : GL (Fin (m + m)) (_root_.AdelicSymplecticBasics.Fv F w)) : GL (Fin (m + m)) (_root_.AdelicSymplecticBasics.Fv F w) ⧸ K)) =
        ((x.1 * dTwo w m k : GL (Fin (m + m)) (_root_.AdelicSymplecticBasics.Fv F w)) : GL (Fin (m + m)) (_root_.AdelicSymplecticBasics.Fv F w) ⧸ K) := rfl
    beta_reduce
    rw [e, hh, ← mul_assoc]
    exact mul_mem hy1 h.2
  · rw [hpb]; rfl
end LocalSiegelSatake
open ParahoricLeviProjection SiegelCosetStatements SiegelLeviProjection LocalSiegelSatake in
theorem locSatQ2_of (hC : QCount2) : LocSatQ2 := by
  intro F _ _ w S _ m M k K p hK hp hk
  classical
  obtain ⟨hT1, hcnt⟩ := hC F w m M k K p hK hp hk
  set T := _root_.MulAction.orbit K ((dTwo w m k : GL (Fin (m + m)) (_root_.AdelicSymplecticBasics.Fv F w)) : GL (Fin (m + m)) (_root_.AdelicSymplecticBasics.Fv F w) ⧸ K) with hT
  set T₁ := _root_.MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup w (Fin m))
    (((UnitaryTraceFormula.tk w m k)⁻¹ : GL (Fin m) (_root_.AdelicSymplecticBasics.Fv F w)) : GL (Fin m) (_root_.AdelicSymplecticBasics.Fv F w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin m)) with hT₁
  have hrep := fun c (hc : c ∈ T) => exists_parabolic_rep_mem_iwahoriPowerSubgroup hK hp hk c hc
  set e : GL (Fin (m + m)) (_root_.AdelicSymplecticBasics.Fv F w) ⧸ K → AutomorphicCohomology.parJ (_root_.AdelicSymplecticBasics.Fv F w) (m + m) m :=
    fun c => if h : c ∈ T then Classical.choose (hrep c h) else 1 with hedef
  have he : ∀ c ∈ T, (e c).1⁻¹ * c.out ∈ K ∧ (p (e c)).1 ∈ NormFunctor.IwahoriPowerSubgroup (v := w) m M ∧
      (((p (e c)).2 : GL (Fin m) (_root_.AdelicSymplecticBasics.Fv F w)) : GL (Fin m) (_root_.AdelicSymplecticBasics.Fv F w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin m)) ∈ T₁ :=
    fun c h => by simp only [hedef, dif_pos h]; exact Classical.choose_spec (hrep c h)
  set f : GL (Fin (m + m)) (_root_.AdelicSymplecticBasics.Fv F w) ⧸ K → GL (Fin m) (_root_.AdelicSymplecticBasics.Fv F w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin m) :=
    fun c => (((p (e c)).2 : GL (Fin m) (_root_.AdelicSymplecticBasics.Fv F w)) : GL (Fin m) (_root_.AdelicSymplecticBasics.Fv F w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin m)) with hfdef
  have fib : ∀ d, {c : GL (Fin (m + m)) (_root_.AdelicSymplecticBasics.Fv F w) ⧸ K | c ∈ T ∧ ∃ y : AutomorphicCohomology.parJ (_root_.AdelicSymplecticBasics.Fv F w) (m + m) m, y.1⁻¹ * c.out ∈ K ∧
      (((p y).2 : GL (Fin m) (_root_.AdelicSymplecticBasics.Fv F w)) : GL (Fin m) (_root_.AdelicSymplecticBasics.Fv F w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin m)) = d} = {c | c ∈ T ∧ f c = d} := by
    intro d
    ext c
    refine ⟨fun ⟨hc, y, hy, hyd⟩ => ⟨hc, ?_⟩, fun ⟨hc, hfd⟩ => ⟨hc, e c, (he c hc).1, hfd⟩⟩
    rw [← hyd, hfdef]
    refine _root_.QuotientGroup.eq.2 ?_
    have hz : ((e c)⁻¹ * y).1 ∈ K := by
      have := mul_mem (he c hc).1 (_root_.InvMemClass.inv_mem hy)
      simpa [mul_assoc] using this
    have := levi_proj_snd_mem_maximalCompact hK hp hz
    simpa using this
  have hq : Ideal.absNorm w.asIdeal ^ (k * m) ≠ 0 :=
    pow_ne_zero _ fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have hTf : T.Finite := by
    refine (hT1.biUnion fun d hd => Set.finite_of_ncard_ne_zero (s := {c | c ∈ T ∧ f c = d}) ?_).subset ?_
    · rw [← fib d, hcnt d hd]; exact hq
    · intro c hc
      exact Set.mem_biUnion (he c hc).2.2 ⟨hc, rfl⟩
  set Tf := hTf.toFinset with hTfd
  set T₁f := hT1.toFinset with hT1d
  have hdbl : ArithmeticGroupCohomology.dbl S (_root_.MonoidHom.id _) K (_root_.AutomorphicCohomology.blockDiagonalGL m m (1, (UnitaryTraceFormula.tk w m k)⁻¹)) =
      ∑ c ∈ Tf, _root_.MonoidAlgebra.single c.out (1 : S) := by
    unfold ArithmeticGroupCohomology.dbl; exact finsum_mem_eq_finite_toFinset_sum _ hTf
  have hdbl1 : ArithmeticGroupCohomology.dbl S (_root_.MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (UnitaryTraceFormula.tk w m k)⁻¹ =
      ∑ d ∈ T₁f, _root_.MonoidAlgebra.single d.out (1 : S) := by
    unfold ArithmeticGroupCohomology.dbl; exact finsum_mem_eq_finite_toFinset_sum _ hT1
  refine ⟨∑ c ∈ Tf, _root_.MonoidAlgebra.single (e c) (1 : S), ?_, ?_⟩
  · rw [hdbl, mapSumQ, ← Finset.sum_sub_distrib]
    exact _root_.Ideal.sum_mem _ fun c hc => _root_.WeightedShifting.ParahoricLeviProjection.single_sub_single_mem_ideal_of_inv_mul_mem _ (he c (hTf.mem_toFinset.1 hc)).1
  · rw [mapSumQ, hdbl1, mapSumQ]
    have h2 : ∑ c ∈ Tf, _root_.MonoidAlgebra.single (p (e c)) (1 : S) -
        ∑ c ∈ Tf, _root_.MonoidAlgebra.single ((1 : GL (Fin m) (_root_.AdelicSymplecticBasics.Fv F w)), (f c).out) (1 : S) ∈
        (_root_.ArithmeticGroupCohomology.Level.triv S ((NormFunctor.IwahoriPowerSubgroup (v := w) m M).prod (SymplecticTransfer.IntegralGLSubgroup w (Fin m)))).ideal := by
      rw [← Finset.sum_sub_distrib]
      refine _root_.Ideal.sum_mem _ fun c hc => _root_.WeightedShifting.ParahoricLeviProjection.single_sub_single_mem_ideal_of_inv_mul_mem _ (_root_.Subgroup.mem_prod.2 ⟨?_, ?_⟩)
      · simpa using (he c (hTf.mem_toFinset.1 hc)).2.1
      · exact _root_.QuotientGroup.eq.1 (QuotientGroup.out_eq' (f c))
    have h3 : ∑ c ∈ Tf, _root_.MonoidAlgebra.single ((1 : GL (Fin m) (_root_.AdelicSymplecticBasics.Fv F w)), (f c).out) (1 : S) =
        ((Ideal.absNorm w.asIdeal : S) ^ (k * m)) • ∑ d ∈ T₁f, _root_.MonoidAlgebra.single ((1 : GL (Fin m) (_root_.AdelicSymplecticBasics.Fv F w)), d.out) (1 : S) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := T₁f)
        (fun c hc => hT1.mem_toFinset.2 (he c (hTf.mem_toFinset.1 hc)).2.2), Finset.smul_sum]
      refine _root_.Finset.sum_congr rfl fun d hd => ?_
      have e1 : ∑ c ∈ Tf with f c = d, _root_.MonoidAlgebra.single ((1 : GL (Fin m) (_root_.AdelicSymplecticBasics.Fv F w)), (f c).out) (1 : S) =
          ∑ c ∈ Tf with f c = d, _root_.MonoidAlgebra.single ((1 : GL (Fin m) (_root_.AdelicSymplecticBasics.Fv F w)), d.out) (1 : S) :=
        _root_.Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.1 hc).2]
      have hcard : (Tf.filter fun c => f c = d).card = Ideal.absNorm w.asIdeal ^ (k * m) := by
        rw [← hcnt d (hT1.mem_toFinset.1 hd), fib d, ← Set.ncard_coe_finset]
        congr 1; ext c; simp [hTfd]
      rw [e1, Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul S]
      push_cast; rfl
    rw [h3] at h2
    exact h2
theorem locSatQ2_holds : LocSatQ2 := locSatQ2_of SiegelCosetCount.qCount2_holds
end WeightedShifting
end
end
