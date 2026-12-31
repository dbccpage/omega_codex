import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.GroupActions
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.ParabolicSubgroup
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.IwasawaCosets
section
open scoped Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ParahoricBlockLemmas
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {m : ℕ}
theorem norm_le_one_iff_valued_le_one (x : Fv F w) : ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 := ArithmeticGroupCohomology.HeightProductBounds.norm_le_one_iff w x
theorem smallMul {x y : Fv F w} (hx : Valued.v x ≤ 1) (hy : Valued.v y < 1) : Valued.v (x * y) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' hx) hy
theorem smallMul' {x y : Fv F w} (hx : Valued.v x < 1) (hy : Valued.v y ≤ 1) : Valued.v (x * y) < 1 := by
  rw [mul_comm]; exact smallMul hy hx
theorem smallSum {ι : Type} [Fintype ι] (f : ι → Fv F w) (h : ∀ i, Valued.v (f i) < 1) :
    Valued.v (∑ i, f i) < 1 :=
  Valuation.map_sum_lt _ one_ne_zero fun i _ => h i
theorem intMul {x y : Fv F w} (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) : Valued.v (x * y) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' hx hy
theorem intSum {ι : Type} [Fintype ι] (f : ι → Fv F w) (h : ∀ i, Valued.v (f i) ≤ 1) :
    Valued.v (∑ i, f i) ≤ 1 :=
  Valuation.map_sum_le _ fun i _ => h i
theorem mulSmall {ι κ ν : Type} [Fintype κ] (x : Matrix ι κ (Fv F w)) (y : Matrix κ ν (Fv F w))
    (hx : ∀ i j, Valued.v (x i j) ≤ 1) (hy : ∀ i j, Valued.v (y i j) < 1) : ∀ i j, Valued.v ((x * y) i j) < 1 :=
  fun i j => by rw [Matrix.mul_apply]; exact smallSum _ fun l => smallMul (hx _ _) (hy _ _)
theorem mulSmall' {ι κ ν : Type} [Fintype κ] (x : Matrix ι κ (Fv F w)) (y : Matrix κ ν (Fv F w))
    (hx : ∀ i j, Valued.v (x i j) < 1) (hy : ∀ i j, Valued.v (y i j) ≤ 1) : ∀ i j, Valued.v ((x * y) i j) < 1 :=
  fun i j => by rw [Matrix.mul_apply]; exact smallSum _ fun l => smallMul' (hx _ _) (hy _ _)
theorem mulInt {ι κ ν : Type} [Fintype κ] (x : Matrix ι κ (Fv F w)) (y : Matrix κ ν (Fv F w))
    (hx : ∀ i j, Valued.v (x i j) ≤ 1) (hy : ∀ i j, Valued.v (y i j) ≤ 1) : ∀ i j, Valued.v ((x * y) i j) ≤ 1 :=
  fun i j => by rw [Matrix.mul_apply]; exact intSum _ fun l => intMul (hx _ _) (hy _ _)
theorem subMul {R : Type} [CommRing R] (x y : Matrix (Fin (m + m)) (Fin (m + m)) R) (f g : Fin m → Fin (m + m)) :
    (x * y).submatrix f g = x.submatrix f (Fin.castAdd m) * y.submatrix (Fin.castAdd m) g +
      x.submatrix f (Fin.natAdd m) * y.submatrix (Fin.natAdd m) g := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_add]
theorem valuation_entries_le_one_of_mem_integralGL {ι : Type} [Fintype ι] [DecidableEq ι] {g : GL ι (Fv F w)} (hg : g ∈ SymplecticTransfer.IntegralGLSubgroup w ι) :
    (∀ i j, Valued.v (g.val i j) ≤ 1) ∧ ∀ i j, Valued.v ((g⁻¹).val i j) ≤ 1 := by
  obtain ⟨h1, h2⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 hg
  exact ⟨fun i j => (norm_le_one_iff_valued_le_one _).1 (h1 i j), fun i j => (norm_le_one_iff_valued_le_one _).1 (h2 i j)⟩
theorem mem_integralGL_of_valuation_le_one {ι : Type} [Fintype ι] [DecidableEq ι] {g : GL ι (Fv F w)}
    (h1 : ∀ i j, Valued.v (g.val i j) ≤ 1) (h2 : ∀ i j, Valued.v ((g⁻¹).val i j) ≤ 1) : g ∈ SymplecticTransfer.IntegralGLSubgroup w ι :=
  SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => (norm_le_one_iff_valued_le_one _).2 (h1 i j), fun i j => (norm_le_one_iff_valued_le_one _).2 (h2 i j)⟩
theorem par_le (b : Fin m → ℕ) : TameTaylorWilesSystems.Par w b ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin m) := by
  refine (Subgroup.closure_le _).2 fun g hg => mem_integralGL_of_valuation_le_one (fun i j => (hg.1 i j).1) fun i j => (hg.1 i j).2
theorem iwahoriPowerSubgroup_le₃ (M : ℕ) : NormFunctor.IwahoriPowerSubgroup (v := w) m M ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin m) := fun g hg => par_le _ hg.1
end ParahoricBlockLemmas
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace AuxiliaryCharacterStatement
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
def ThetaCharacterWithInertiaFacts : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime] (M : Fld) (S : Finset (Pl L)) (N₀ : ℕ)
  (c : G), FiniteDimensional ℚ M → AutomorphicRepresentationsGL.IsCx c → ∃ (l₂ : ℕ) (q₂ : Pl L) (Q₂ : Ideal Zb) (θ : G → (Ol l)ˣ),
    l₂.Prime ∧ N₀ < l₂ ∧ l₂ ≠ l ∧ q₂ ∉ S ∧ cP q₂ ∉ S ∧ cP q₂ ≠ q₂ ∧ TameTaylorWilesSystems.Ov q₂ Q₂ ∧
    (∀ g ∈ Gal L, ∀ h ∈ Gal L, θ (g * h) = θ g * θ h) ∧ (∀ g ∈ Gal L, θ g ^ l₂ = 1) ∧
    (∃ K' : Fld, FiniteDimensional ℚ K' ∧ ∀ g ∈ Gal L ⊓ Gal K', θ g = 1) ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ AutomorphyLiftingStatement.Same L Q₂ P → ∀ g ∈ Ine P ⊓ Gal L, θ g = 1) ∧
    (∃ τ ∈ Ine Q₂ ⊓ Gal L, θ τ ≠ 1) ∧
    ∀ g ∈ Ine Q₂ ⊓ Gal L, g ∈ Gal M ⊓ (Gal L ⊓ ⨅ n : ℕ, Gal (cyc (l ^ n))) ∧
      c⁻¹ * g * c ∈ Gal M ⊓ (Gal L ⊓ ⨅ n : ℕ, Gal (cyc (l ^ n))) ∧ c * g * c⁻¹ ∈ Gal L ∧
      θ (c * g * c⁻¹) = 1 ∧ θ (c⁻¹ * g * c) = 1
end AuxiliaryCharacterStatement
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
namespace OnePlusSmallMatrixUnit
open ParahoricBlockLemmas
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {m : ℕ}
theorem detOne (X : Matrix (Fin m) (Fin m) (Fv F w)) (hX : ∀ i j, Valued.v (X i j) < 1) :
    Valued.v (1 + X).det = 1 := by
  have h := TameTaylorWilesSystems.S1.det_congr (w := (Valued.v : Valuation (Fv F w) (WithZero (Multiplicative ℤ))))
    (x := (1 + X : Matrix (Fin m) (Fin m) (Fv F w))) (y := (1 : Matrix (Fin m) (Fin m) (Fv F w))) (fun i j => ?_) (fun i j => ?_) (fun i j => by simpa using hX i j)
  · rw [Matrix.det_one] at h
    have h1 : Valued.v ((1 + X : Matrix (Fin m) (Fin m) (Fv F w)).det - 1) < Valued.v (1 : Fv F w) := by rwa [map_one]
    exact (Valuation.map_eq_of_sub_lt _ h1).trans (map_one _)
  · by_cases e : i = j
    · subst e; simp only [Matrix.add_apply, Matrix.one_apply_eq]
      exact le_trans (Valuation.map_add _ _ _) (max_le (by rw [map_one]) (hX i i).le)
    · simp only [Matrix.add_apply, Matrix.one_apply_ne e, zero_add]; exact (hX i j).le
  · by_cases e : i = j
    · subst e; simp
    · simp [Matrix.one_apply_ne e]
theorem one_add_mem_iwahoriPowerSubgroup (M : ℕ) (X : Matrix (Fin m) (Fin m) (Fv F w)) (hX : ∀ i j, Valued.v (X i j) < 1) :
    ∃ U ∈ NormFunctor.IwahoriPowerSubgroup (v := w) m M, U.val = 1 + X := by
  have hd := detOne X hX
  have hu : IsUnit (1 + X) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 fun h => by
    rw [h, map_zero] at hd; exact zero_ne_one hd)
  set U : GL (Fin m) (Fv F w) := hu.unit with hU
  have hv : U.val = 1 + X := hu.unit_spec
  have hint : ∀ i j, Valued.v (U.val i j) ≤ 1 := fun i j => by
    rw [hv]
    by_cases e : i = j
    · subst e; simp only [Matrix.add_apply, Matrix.one_apply_eq]
      exact le_trans (Valuation.map_add _ _ _) (max_le (by rw [map_one]) (hX i i).le)
    · simp only [Matrix.add_apply, Matrix.one_apply_ne e, zero_add]; exact (hX i j).le
  have hinv : ∀ i j, Valued.v ((U⁻¹).val i j) ≤ 1 := fun i j => by
    rw [Matrix.coe_units_inv, hv, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, map_mul]
    have ha : Valued.v ((1 + X).adjugate i j) ≤ 1 := by
      have := SymplecticTransfer.IsIntegralMatrix₃.adjugate (v := w) (g := 1 + X) (fun a b => (norm_le_one_iff_valued_le_one _).2 (by rw [← hv]; exact hint a b))
      exact (norm_le_one_iff_valued_le_one _).1 (this i j)
    have hr : Valued.v (Ring.inverse (1 + X).det) = 1 := by
      rw [Ring.inverse_eq_inv', map_inv₀, hd, inv_one]
    rw [hr, one_mul]; exact ha
  have hIw : U ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w m := Subgroup.subset_closure ⟨fun i j => ⟨hint i j, hinv i j⟩, fun i j hij => by
    have hne : i ≠ j := fun e => by subst e; exact lt_irrefl _ hij
    rw [hv, Matrix.add_apply, Matrix.one_apply_ne hne, zero_add]; exact hX i j⟩
  refine ⟨U, ⟨hIw, Subgroup.subset_closure ⟨hIw, fun i => ⟨1, map_one _, ?_⟩⟩⟩, hv⟩
  rw [hv, one_pow, Matrix.add_apply, Matrix.one_apply_eq, add_sub_cancel_left]; exact hX i i
end OnePlusSmallMatrixUnit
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
namespace ParahoricSubgroupBlocks
open ParahoricBlockLemmas OnePlusSmallMatrixUnit
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {m M : ℕ}
theorem natAdd_ne_castAdd₄ (i j : Fin m) : Fin.natAdd m i ≠ Fin.castAdd m j := fun e => by
  have := congrArg Fin.val e; simp at this; omega
theorem eq_submatrix_upperLeft {g : GL (Fin (m + m)) (Fv F w)} {A : GL (Fin m) (Fv F w)}
    (eA : ∀ i j, A.val i j = g.val (Fin.castAdd m i) (Fin.castAdd m j)) : A.val = g.val.submatrix (Fin.castAdd m) (Fin.castAdd m) :=
  Matrix.ext fun i j => eA i j
theorem unitCancel {ι κ : Type} [Fintype κ] [DecidableEq κ] (P : Matrix ι κ (Fv F w)) (A : GL κ (Fv F w)) :
    P * A.val * (A⁻¹).val = P := by
  rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
theorem mulQ {g h : GL (Fin (m + m)) (Fv F w)} (hg : InParQ w m M g) (hh : InParQ w m M h) : InParQ w m M (g * h) := by
  obtain ⟨gK, gL, A, hA, eA⟩ := hg
  obtain ⟨hK, hL, B, hB, eB⟩ := hh
  have gi := (valuation_entries_le_one_of_mem_integralGL gK).1
  have hi := (valuation_entries_le_one_of_mem_integralGL hK).1
  refine ⟨mul_mem gK hK, fun i j => ?_, ?_⟩
  · have e : (g * h).val (Fin.natAdd m i) (Fin.castAdd m j) =
        ((g.val * h.val).submatrix (Fin.natAdd m) (Fin.castAdd m)) i j := by rw [Units.val_mul]; rfl
    rw [e, subMul, Matrix.add_apply]
    exact Valuation.map_add_lt _ (mulSmall' _ _ (fun a b => gL a b) (fun a b => hi _ _) i j)
      (mulSmall _ _ (fun a b => gi _ _) (fun a b => hL a b) i j)
  · set E := g.val.submatrix (Fin.castAdd m) (Fin.natAdd m) * h.val.submatrix (Fin.natAdd m) (Fin.castAdd m) with hE
    have hEs : ∀ a b, Valued.v (E a b) < 1 := mulSmall _ _ (fun a b => gi _ _) (fun a b => hL a b)
    set P := A * B with hP
    have hPi := (valuation_entries_le_one_of_mem_integralGL (iwahoriPowerSubgroup_le₃ M (mul_mem hA hB))).2
    set X := (P⁻¹).val * E with hX
    obtain ⟨U, hU, hUv⟩ := one_add_mem_iwahoriPowerSubgroup M X (mulSmall _ _ hPi hEs)
    refine ⟨P * U, mul_mem (mul_mem hA hB) hU, fun i j => ?_⟩
    have key : (P * U).val = (g.val * h.val).submatrix (Fin.castAdd m) (Fin.castAdd m) := by
      rw [Units.val_mul, hUv, Matrix.mul_add, Matrix.mul_one, hX, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, Matrix.one_mul, subMul, hP, Units.val_mul, eq_submatrix_upperLeft eA, eq_submatrix_upperLeft eB]
    rw [key, Units.val_mul]; rfl
theorem inParahoric_inv {g : GL (Fin (m + m)) (Fv F w)} (hg : InParQ w m M g) : InParQ w m M g⁻¹ := by
  obtain ⟨gK, gL, A, hA, eA⟩ := hg
  have gi := (valuation_entries_le_one_of_mem_integralGL gK).1
  have gi' := (valuation_entries_le_one_of_mem_integralGL gK).2
  have hAi := (valuation_entries_le_one_of_mem_integralGL (iwahoriPowerSubgroup_le₃ M hA)).2
  have hZ : (g⁻¹).val * g.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  refine ⟨inv_mem gK, fun i j => ?_, ?_⟩
  · set Y := (g⁻¹).val.submatrix (Fin.natAdd m) (Fin.natAdd m) * g.val.submatrix (Fin.natAdd m) (Fin.castAdd m) with hY
    have hYs : ∀ a b, Valued.v (Y a b) < 1 := mulSmall _ _ (fun a b => gi' _ _) (fun a b => gL a b)
    have h0 : (g⁻¹).val.submatrix (Fin.natAdd m) (Fin.castAdd m) * A.val + Y = 0 := by
      rw [eq_submatrix_upperLeft eA, hY, ← subMul, hZ]
      ext a b; rw [Matrix.submatrix_apply, Matrix.one_apply_ne (natAdd_ne_castAdd₄ a b)]; rfl
    have h1 : (g⁻¹).val.submatrix (Fin.natAdd m) (Fin.castAdd m) = -Y * (A⁻¹).val := by
      rw [← eq_neg_of_add_eq_zero_left h0, unitCancel]
    have := congrFun (congrFun h1 i) j
    rw [Matrix.submatrix_apply] at this
    rw [this]
    exact mulSmall' _ _ (fun a b => by rw [Matrix.neg_apply, Valuation.map_neg]; exact hYs a b) hAi i j
  · set Z := (g⁻¹).val.submatrix (Fin.castAdd m) (Fin.natAdd m) * g.val.submatrix (Fin.natAdd m) (Fin.castAdd m) with hZd
    have hZs : ∀ a b, Valued.v (Z a b) < 1 := mulSmall _ _ (fun a b => gi' _ _) (fun a b => gL a b)
    have h0 : (g⁻¹).val.submatrix (Fin.castAdd m) (Fin.castAdd m) * A.val + Z = 1 := by
      rw [eq_submatrix_upperLeft eA, hZd, ← subMul, hZ]
      ext a b; simp [Matrix.one_apply]
    obtain ⟨U, hU, hUv⟩ := one_add_mem_iwahoriPowerSubgroup M (-Z) (fun a b => by rw [Matrix.neg_apply, Valuation.map_neg]; exact hZs a b)
    refine ⟨U * A⁻¹, mul_mem hU (inv_mem hA), fun i j => ?_⟩
    have key : (U * A⁻¹).val = (g⁻¹).val.submatrix (Fin.castAdd m) (Fin.castAdd m) := by
      rw [Units.val_mul, hUv, ← sub_eq_add_neg, ← h0, add_sub_cancel_right, unitCancel]
    rw [key]; rfl
theorem one_mem_taylorWilesParahoric : InParQ w m M 1 := by
  refine ⟨one_mem _, fun i j => ?_, 1, one_mem _, fun i j => ?_⟩
  · rw [Units.val_one, Matrix.one_apply_ne (natAdd_ne_castAdd₄ i j), map_zero]; exact zero_lt_one
  · simp [Matrix.one_apply]
def taylorWilesParahoric (w : Pl F) (m M : ℕ) : Subgroup (GL (Fin (m + m)) (Fv F w)) where
  carrier := {g | InParQ w m M g}
  one_mem' := one_mem_taylorWilesParahoric
  mul_mem' := mulQ
  inv_mem' := inParahoric_inv
end ParahoricSubgroupBlocks
theorem parQEx_holds : ParQEx := fun F _ _ w m M => ⟨ParahoricSubgroupBlocks.taylorWilesParahoric w m M, fun g => Iff.rfl⟩
end WeightedShifting
end
end
section
open scoped Matrix Topology
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace IwahoriPowerSubgroupOpenCompact
open ParahoricBlockLemmas OnePlusSmallMatrixUnit
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {m : ℕ}
theorem smallOpen : IsOpen {g : GL (Fin m) (Fv F w) | ∀ i j, ‖(g.val - 1) i j‖ < 1} := by
  have e : {g : GL (Fin m) (Fv F w) | ∀ i j, ‖(g.val - 1) i j‖ < 1} =
      ⋂ i, ⋂ j, {g : GL (Fin m) (Fv F w) | ‖(g.val - 1) i j‖ < 1} := by
    ext g; simp [Set.mem_iInter]
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_lt ((Units.continuous_val.sub continuous_const).matrix_elem i j).norm continuous_const
theorem isOpen_kone (M : ℕ) : IsOpen (NormFunctor.IwahoriPowerSubgroup (v := w) m M : Set (GL (Fin m) (Fv F w))) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (smallOpen.mem_nhds ?_) fun g hg => ?_)
  · intro i j; simp
  · obtain ⟨U, hU, hUv⟩ := one_add_mem_iwahoriPowerSubgroup M (g.val - 1) fun i j => (Valued.toNormedField.norm_lt_one_iff).1 (hg i j)
    have e : U = g := Units.ext (by rw [hUv]; abel)
    rw [← e]; exact hU
theorem isCompact_kone (M : ℕ) : IsCompact (NormFunctor.IwahoriPowerSubgroup (v := w) m M : Set (GL (Fin m) (Fv F w))) :=
  (SymplecticTransfer.integralGLSubgroup_compact (v := w) (ι := Fin m)).of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (isOpen_kone M)) (iwahoriPowerSubgroup_le₃ M)
theorem orbFin (M : ℕ) (y : GL (Fin m) (Fv F w)) :
    (MulAction.orbit (NormFunctor.IwahoriPowerSubgroup (v := w) m M) (y : GL (Fin m) (Fv F w) ⧸ NormFunctor.IwahoriPowerSubgroup (v := w) m M)).Finite :=
  (UnitarySimilitudeShimura.B1.finite_doubleCoset_of_isOpen_isCompact _ (isOpen_kone M) (isCompact_kone M) y).subset (by rintro _ ⟨a, rfl⟩; exact ⟨a.1, a.2, rfl⟩)
end IwahoriPowerSubgroupOpenCompact
end WeightedShifting
end
end
section
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace WeightedShifting
namespace ParahoricCosetStatements
def blockDiagUniformizer {F : Type} [Field F] [NumberField F] (w : Pl F) (m k : ℕ) (ϖ : (Fv F w)ˣ) : GL (Fin (m + m)) (Fv F w) :=
  AutomorphicCohomology.blockDiagonalGL m m (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k), 1)
def SiegelCosetRepresentative₂ : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (m M k : ℕ)
  (K : Subgroup (GL (Fin (m + m)) (Fv F w))) (p : AutomorphicCohomology.parJ (Fv F w) (m + m) m →* GL (Fin m) (Fv F w) × GL (Fin m) (Fv F w))
  (ϖ : (Fv F w)ˣ), (∀ g, g ∈ K ↔ InParQ w m M g) → AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection m m p → TameTaylorWilesSystems.Unif ϖ → k ≤ m →
  ∀ x ∈ K, ∃ y : AutomorphicCohomology.parJ (Fv F w) (m + m) m, y.1⁻¹ * (x * blockDiagUniformizer w m k ϖ) ∈ K ∧
    (∃ a ∈ NormFunctor.IwahoriPowerSubgroup (v := w) m M, (p y).1 = a * TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k)) ∧ (p y).2 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m)
def QCount : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (m M k : ℕ)
  (K : Subgroup (GL (Fin (m + m)) (Fv F w))) (p : AutomorphicCohomology.parJ (Fv F w) (m + m) m →* GL (Fin m) (Fv F w) × GL (Fin m) (Fv F w))
  (ϖ : (Fv F w)ˣ), (∀ g, g ∈ K ↔ InParQ w m M g) → AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection m m p → TameTaylorWilesSystems.Unif ϖ → k ≤ m →
  (MulAction.orbit (NormFunctor.IwahoriPowerSubgroup (v := w) m M)
    ((TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k) : GL (Fin m) (Fv F w)) : GL (Fin m) (Fv F w) ⧸ NormFunctor.IwahoriPowerSubgroup (v := w) m M)).Finite ∧
  ∀ d ∈ MulAction.orbit (NormFunctor.IwahoriPowerSubgroup (v := w) m M)
    ((TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k) : GL (Fin m) (Fv F w)) : GL (Fin m) (Fv F w) ⧸ NormFunctor.IwahoriPowerSubgroup (v := w) m M),
    Set.ncard {c : GL (Fin (m + m)) (Fv F w) ⧸ K | c ∈ MulAction.orbit K ((blockDiagUniformizer w m k ϖ : GL (Fin (m + m)) (Fv F w)) :
        GL (Fin (m + m)) (Fv F w) ⧸ K) ∧ ∃ y : AutomorphicCohomology.parJ (Fv F w) (m + m) m, y.1⁻¹ * c.out ∈ K ∧
      (((p y).1 : GL (Fin m) (Fv F w)) : GL (Fin m) (Fv F w) ⧸ NormFunctor.IwahoriPowerSubgroup (v := w) m M) = d} = Ideal.absNorm w.asIdeal ^ (k * m)
end ParahoricCosetStatements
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
namespace ParahoricLeviProjection
section gp
variable {S G : Type} [CommRing S] [Group G]
theorem single_sub_single_mem_ideal_of_inv_mul_mem (K : Subgroup G) {g g' : G} (h : g'⁻¹ * g ∈ K) :
    MonoidAlgebra.single g (1 : S) - MonoidAlgebra.single g' 1 ∈ (Level.triv S K).ideal := by
  have e : MonoidAlgebra.single g (1 : S) - MonoidAlgebra.single g' 1 =
      MonoidAlgebra.single g' 1 * (MonoidAlgebra.single (g'⁻¹ * g) (1 : S) - MonoidAlgebra.single 1 1) := by
    rw [mul_sub, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
    simp
  rw [e]
  refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨_, h⟩, ?_⟩)
  simp [Level.triv]
  rfl
theorem mapSumQ {H : Type} [Group H] (f : G →* H) {ι : Type} (s : Finset ι) (e : ι → G) :
    MonoidAlgebra.mapDomain f (∑ c ∈ s, MonoidAlgebra.single (e c) (1 : S)) = ∑ c ∈ s, MonoidAlgebra.single (f (e c)) (1 : S) := by
  have : MonoidAlgebra.mapDomain f (∑ c ∈ s, MonoidAlgebra.single (e c) (1 : S)) =
    MonoidAlgebra.mapDomainAlgHom S S f (∑ c ∈ s, MonoidAlgebra.single (e c) (1 : S)) := rfl
  rw [this, map_sum]
  exact Finset.sum_congr rfl fun c _ => MonoidAlgebra.mapDomain_single
theorem transQ {R : Type} [Ring R] {I : Ideal R} {x y z : R} (h : x - y ∈ I) (h' : y - z ∈ I) : x - z ∈ I := by
  have := add_mem h h'
  rwa [sub_add_sub_cancel] at this
end gp
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {m M : ℕ}
theorem leviProj_fst_mem_kone {K : Subgroup (GL (Fin (m + m)) (Fv F w))} {p : AutomorphicCohomology.parJ (Fv F w) (m + m) m →* GL (Fin m) (Fv F w) × GL (Fin m) (Fv F w)}
    (hK : ∀ g, g ∈ K ↔ InParQ w m M g) (hp : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection m m p) {z : AutomorphicCohomology.parJ (Fv F w) (m + m) m} (hz : z.1 ∈ K) :
    (p z).1 ∈ NormFunctor.IwahoriPowerSubgroup (v := w) m M := by
  obtain ⟨-, -, A, hA, eA⟩ := (hK _).1 hz
  have e : (p z).1 = A := Units.ext (Matrix.ext fun i j => by rw [(hp z).1 i j, eA])
  rw [e]; exact hA
theorem exists_blockDiagonal_proj_eq {p : AutomorphicCohomology.parJ (Fv F w) (m + m) m →* GL (Fin m) (Fv F w) × GL (Fin m) (Fv F w)} (hp : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection m m p)
    (x : GL (Fin m) (Fv F w)) : ∃ h : AutomorphicCohomology.parJ (Fv F w) (m + m) m, h.1 = AutomorphicCohomology.blockDiagonalGL m m (x, 1) ∧ p h = (x, 1) := by
  refine ⟨⟨AutomorphicCohomology.blockDiagonalGL m m (x, 1), AutomorphicCohomology.UnipotentCoordinateConjugation.blockDiagonalGL_mem_maximalParabolic _ _⟩, rfl, ?_⟩
  have e := AutomorphicCohomology.UnipotentCoordinateConjugation.leviProjection_blockDiagonalGL (R := Fv F w) (a := m) (b := m) ⟨AutomorphicCohomology.blockDiagonalGL m m (x, 1), AutomorphicCohomology.UnipotentCoordinateConjugation.blockDiagonalGL_mem_maximalParabolic _ _⟩ x 1 rfl
  refine Prod.ext (Units.ext (Matrix.ext fun i j => ?_)) (Units.ext (Matrix.ext fun i j => ?_))
  · rw [(hp _).1 i j]; exact congrArg (fun z : GL (Fin m) (Fv F w) × GL (Fin m) (Fv F w) => z.1.val i j) e
  · rw [(hp _).2 i j]; exact congrArg (fun z : GL (Fin m) (Fv F w) × GL (Fin m) (Fv F w) => z.2.val i j) e
end ParahoricLeviProjection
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
namespace LowerBlockUnipotentMatrices
open ParahoricBlockLemmas OnePlusSmallMatrixUnit ParahoricSubgroupBlocks ParahoricLeviProjection AutomorphicCohomology.BlockMatrixDecomposition
section gen
variable {R : Type} [CommRing R] {m : ℕ}
def lowerUnipotentBlock₃ (Z : Matrix (Fin m) (Fin m) R) : GL (Fin (m + m)) R where
  val := AutomorphicCohomology.UnipotentRadicalStructureProof.rx R m m (Matrix.fromBlocks 1 0 Z 1)
  inv := AutomorphicCohomology.UnipotentRadicalStructureProof.rx R m m (Matrix.fromBlocks 1 0 (-Z) 1)
  val_inv := by rw [← map_mul, Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  inv_val := by rw [← map_mul, Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
theorem lowerUnipotentBlock_inv (Z : Matrix (Fin m) (Fin m) R) : (lowerUnipotentBlock₃ Z)⁻¹ = lowerUnipotentBlock₃ (-Z) := by
  refine Units.ext ?_
  show AutomorphicCohomology.UnipotentRadicalStructureProof.rx R m m (Matrix.fromBlocks 1 0 (-Z) 1) = _
  rfl
theorem reindex_forall_entry (Mx : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) (P : R → Prop) (h : ∀ x y, P (Mx x y)) :
    ∀ i j, P (AutomorphicCohomology.UnipotentRadicalStructureProof.rx R m m Mx i j) := by
  intro i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rw [rx_finSumFinEquiv]; exact h _ _
theorem reindex_fromBlocks_castAdd_castAdd (A B C D : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    AutomorphicCohomology.UnipotentRadicalStructureProof.rx R m m (Matrix.fromBlocks A B C D) (Fin.castAdd m i) (Fin.castAdd m j) = A i j := by
  simpa using rx_finSumFinEquiv (Matrix.fromBlocks A B C D) (Sum.inl i) (Sum.inl j)
theorem reindex_fromBlocks_natAdd_castAdd (A B C D : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    AutomorphicCohomology.UnipotentRadicalStructureProof.rx R m m (Matrix.fromBlocks A B C D) (Fin.natAdd m i) (Fin.castAdd m j) = C i j := by
  simpa using rx_finSumFinEquiv (Matrix.fromBlocks A B C D) (Sum.inr i) (Sum.inl j)
theorem reindex_fromBlocks_natAdd_natAdd (A B C D : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    AutomorphicCohomology.UnipotentRadicalStructureProof.rx R m m (Matrix.fromBlocks A B C D) (Fin.natAdd m i) (Fin.natAdd m j) = D i j := by
  simpa using rx_finSumFinEquiv (Matrix.fromBlocks A B C D) (Sum.inr i) (Sum.inr j)
theorem reindex_fromBlocks_castAdd_natAdd (A B C D : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    AutomorphicCohomology.UnipotentRadicalStructureProof.rx R m m (Matrix.fromBlocks A B C D) (Fin.castAdd m i) (Fin.natAdd m j) = B i j := by
  simpa using rx_finSumFinEquiv (Matrix.fromBlocks A B C D) (Sum.inl i) (Sum.inr j)
theorem blockZero {g : Matrix (Fin (m + m)) (Fin (m + m)) R} (hg : ∀ i j, g (Fin.natAdd m i) (Fin.castAdd m j) = 0) :
    g.BlockTriangular (fun x => decide (m ≤ x.val)) := by
  intro i j h₀
  have h : decide (m ≤ j.val) < decide (m ≤ i.val) := h₀
  have hi : m ≤ i.val := by
    by_contra q
    rw [decide_eq_false q] at h
    exact absurd h (by cases decide (m ≤ j.val) <;> decide)
  have hj : j.val < m := by
    by_contra q
    have q' : m ≤ j.val := by omega
    rw [decide_eq_true q'] at h
    exact absurd h (by cases decide (m ≤ i.val) <;> decide)
  have ei : i = Fin.natAdd m ⟨i.val - m, by omega⟩ := Fin.ext (by simp; omega)
  have ej : j = Fin.castAdd m ⟨j.val, hj⟩ := Fin.ext (by simp)
  rw [ei, ej]
  exact hg _ _
end gen
end LowerBlockUnipotentMatrices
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
namespace IntegralBlockConjugation
open ParahoricBlockLemmas OnePlusSmallMatrixUnit ParahoricSubgroupBlocks ParahoricLeviProjection LowerBlockUnipotentMatrices AutomorphicCohomology.BlockMatrixDecomposition
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {m M : ℕ}
theorem vOne (i j : Fin m) : Valued.v ((1 : Matrix (Fin m) (Fin m) (Fv F w)) i j) ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp
theorem blocksInt (Z : Matrix (Fin m) (Fin m) (Fv F w)) (hZ : ∀ i j, Valued.v (Z i j) ≤ 1) :
    ∀ i j, Valued.v (AutomorphicCohomology.UnipotentRadicalStructureProof.rx (Fv F w) m m (Matrix.fromBlocks 1 0 Z 1) i j) ≤ 1 :=
  reindex_forall_entry _ (fun t => Valued.v t ≤ 1) fun x y => by
    rcases x with x | x <;> rcases y with y | y
    · exact vOne x y
    · simp
    · exact hZ x y
    · exact vOne x y
theorem lowerUnipotentBlock_mem_parahoric {K : Subgroup (GL (Fin (m + m)) (Fv F w))} (hK : ∀ g, g ∈ K ↔ InParQ w m M g)
    (Z : Matrix (Fin m) (Fin m) (Fv F w)) (hZ : ∀ i j, Valued.v (Z i j) < 1) : lowerUnipotentBlock₃ Z ∈ K := by
  refine (hK _).2 ⟨mem_integralGL_of_valuation_le_one (blocksInt Z fun i j => (hZ i j).le) (blocksInt (-Z) fun i j => ?_), fun i j => ?_, 1, one_mem _,
    fun i j => ?_⟩
  · rw [Matrix.neg_apply, Valuation.map_neg]; exact (hZ i j).le
  · show Valued.v (AutomorphicCohomology.UnipotentRadicalStructureProof.rx (Fv F w) m m (Matrix.fromBlocks 1 0 Z 1) (Fin.natAdd m i) (Fin.castAdd m j)) < 1
    rw [reindex_fromBlocks_natAdd_castAdd]; exact hZ i j
  · show (1 : Matrix (Fin m) (Fin m) (Fv F w)) i j = AutomorphicCohomology.UnipotentRadicalStructureProof.rx (Fv F w) m m (Matrix.fromBlocks 1 0 Z 1) (Fin.castAdd m i) (Fin.castAdd m j)
    rw [reindex_fromBlocks_castAdd_castAdd]
theorem conjLow (d : GL (Fin m) (Fv F w)) (Z : Matrix (Fin m) (Fin m) (Fv F w)) :
    (AutomorphicCohomology.blockDiagonalGL m m (d, 1))⁻¹ * lowerUnipotentBlock₃ Z * AutomorphicCohomology.blockDiagonalGL m m (d, 1) = lowerUnipotentBlock₃ (Z * d.val) := by
  have hi : (AutomorphicCohomology.blockDiagonalGL m m (d, 1))⁻¹ = AutomorphicCohomology.blockDiagonalGL m m (d⁻¹, 1) := by rw [← map_inv, Prod.inv_mk, inv_one]
  refine Units.ext ?_
  rw [hi, Units.val_mul, Units.val_mul, blockDiagonalGL_val, blockDiagonalGL_val]
  show AutomorphicCohomology.UnipotentRadicalStructureProof.rx (Fv F w) m m _ * AutomorphicCohomology.UnipotentRadicalStructureProof.rx (Fv F w) m m (Matrix.fromBlocks 1 0 Z 1) * AutomorphicCohomology.UnipotentRadicalStructureProof.rx (Fv F w) m m _ =
    AutomorphicCohomology.UnipotentRadicalStructureProof.rx (Fv F w) m m (Matrix.fromBlocks 1 0 (Z * d.val) 1)
  rw [← map_mul, ← map_mul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1
  simp [Units.inv_mul]
theorem valuation_diagonalPowerOnSet_le_one {ϖ : (Fv F w)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) (S : Finset (Fin m)) : ∀ i j, Valued.v ((TameTaylorWilesSystems.diagonalPowerOnSet ϖ S).val i j) ≤ 1 := by
  intro i j
  show Valued.v ((Matrix.diagonal fun i => ((ϖ ^ (if i ∈ S then (1 : ℤ) else 0) : (Fv F w)ˣ) : Fv F w)) i j) ≤ 1
  rw [Matrix.diagonal_apply]
  split_ifs with h1 h2
  · rw [zpow_one]
    have h : Valued.v (ϖ : Fv F w) = WithZero.exp (-1 : ℤ) := hϖ
    rw [h, ← WithZero.exp_zero, WithZero.exp_le_exp]; norm_num
  · simp
  · simp
end IntegralBlockConjugation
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
namespace ParahoricCosetRepresentatives
open ParahoricBlockLemmas OnePlusSmallMatrixUnit ParahoricSubgroupBlocks ParahoricLeviProjection LowerBlockUnipotentMatrices IntegralBlockConjugation AutomorphicCohomology.BlockMatrixDecomposition
theorem nn_one {R : Type} [CommRing R] {m : ℕ} :
    (1 : Matrix (Fin (m + m)) (Fin (m + m)) R).submatrix (Fin.natAdd m) (Fin.natAdd m) = 1 := by
  ext a b
  rw [Matrix.submatrix_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [Matrix.one_apply_ne, Matrix.one_apply_ne h]
    intro e; apply h; apply Fin.ext; have := congrArg Fin.val e; simp at this; omega
theorem qRep_holds : ParahoricCosetStatements.SiegelCosetRepresentative₂ := by
  intro F _ _ w m M k K p ϖ hK hp hϖ hk x hx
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
  set δ := AutomorphicCohomology.blockDiagonalGL m m (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k), 1) with hδd
  have pδ : p ⟨δ, AutomorphicCohomology.UnipotentCoordinateConjugation.blockDiagonalGL_mem_maximalParabolic _ _⟩ = (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k), 1) := by
    obtain ⟨h, h1, h2⟩ := exists_blockDiagonal_proj_eq hp (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k))
    have e : (⟨δ, AutomorphicCohomology.UnipotentCoordinateConjugation.blockDiagonalGL_mem_maximalParabolic _ _⟩ : AutomorphicCohomology.parJ (Fv F w) (m + m) m) = h := Subtype.ext h1.symm
    rw [e, h2]
  refine ⟨⟨y₀, hy₀P⟩ * ⟨δ, AutomorphicCohomology.UnipotentCoordinateConjugation.blockDiagonalGL_mem_maximalParabolic _ _⟩, ?_, ⟨(p ⟨y₀, hy₀P⟩).1, leviProj_fst_mem_kone hK hp hy₀K, ?_⟩, ?_⟩
  · show (y₀ * δ)⁻¹ * (x * δ) ∈ K
    have e : (y₀ * δ)⁻¹ * (x * δ) = δ⁻¹ * lowerUnipotentBlock₃ (-Z) * δ := by
      rw [← lowerUnipotentBlock_inv]; simp only [hy₀d, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    rw [e, hδd, conjLow]
    exact lowerUnipotentBlock_mem_parahoric hK _ (mulSmall' _ _ (fun a b => by rw [Matrix.neg_apply, Valuation.map_neg]; exact hZs a b) (valuation_diagonalPowerOnSet_le_one hϖ _))
  · rw [map_mul, Prod.fst_mul, pδ]
  · rw [map_mul, Prod.snd_mul, pδ, mul_one]
    have hy₀G := ((hK y₀).1 hy₀K).1
    refine mem_integralGL_of_valuation_le_one (fun i j => ?_) (fun i j => ?_)
    · rw [(hp _).2 i j]; exact (valuation_entries_le_one_of_mem_integralGL hy₀G).1 _ _
    · rw [← Prod.snd_inv, ← map_inv, (hp _).2 i j]; exact (valuation_entries_le_one_of_mem_integralGL hy₀G).2 _ _
end ParahoricCosetRepresentatives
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
namespace BlockTriangularMembership
open ParahoricBlockLemmas OnePlusSmallMatrixUnit ParahoricSubgroupBlocks ParahoricLeviProjection LowerBlockUnipotentMatrices IntegralBlockConjugation UnitaryTraceFormula UnitaryTraceFormula.ParabolicDescentClasses
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {m M : ℕ}
theorem blkAll {R : Type} (P : R → Prop) (g : Matrix (Fin (m + m)) (Fin (m + m)) R)
    (h1 : ∀ i j, P (g (Fin.castAdd m i) (Fin.castAdd m j))) (h2 : ∀ i j, P (g (Fin.castAdd m i) (Fin.natAdd m j)))
    (h3 : ∀ i j, P (g (Fin.natAdd m i) (Fin.castAdd m j))) (h4 : ∀ i j, P (g (Fin.natAdd m i) (Fin.natAdd m j))) :
    ∀ i j, P (g i j) := by
  intro i j
  refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i <;> refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
  · exact h1 i' j'
  · exact h2 i' j'
  · exact h3 i' j'
  · exact h4 i' j'
theorem blockTriangular_mem_parabolic {R : Type} [Field R] (x y : GL (Fin m) R) (n : Matrix (Fin m) (Fin m) R) : gB x y n ∈ AutomorphicCohomology.parJ R (m + m) m := by
  refine ⟨blockZero fun i j => ?_, ?_⟩
  · rw [val_blockTriangularGL, blockTriangular_natAdd_castAdd₂]
  · rw [blockTriangularGL_inv]
    exact blockZero fun i j => by rw [val_blockTriangularGL, blockTriangular_natAdd_castAdd₂]
theorem leviProj_blockTriangular {R : Type} [Field R] {p : AutomorphicCohomology.parJ R (m + m) m →* GL (Fin m) R × GL (Fin m) R} (hp : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection m m p)
    (x y : GL (Fin m) R) (n : Matrix (Fin m) (Fin m) R) : p ⟨gB x y n, blockTriangular_mem_parabolic x y n⟩ = (x, y) := by
  refine Prod.ext (Units.ext (Matrix.ext fun i j => ?_)) (Units.ext (Matrix.ext fun i j => ?_))
  · rw [(hp _).1 i j]; show (gB x y n).val _ _ = _; rw [val_blockTriangularGL, blockTriangular_castAdd_castAdd₃]
  · rw [(hp _).2 i j]; show (gB x y n).val _ _ = _; rw [val_blockTriangularGL, blockTriangular_natAdd_natAdd₃]
theorem blockMatrix_valued_le_one (x y n : Matrix (Fin m) (Fin m) (Fv F w)) (hx : ∀ i j, Valued.v (x i j) ≤ 1) (hy : ∀ i j, Valued.v (y i j) ≤ 1)
    (hn : ∀ i j, Valued.v (n i j) ≤ 1) : ∀ i j, Valued.v (bm x y n i j) ≤ 1 :=
  blkAll (fun t => Valued.v t ≤ 1) _ (fun i j => by rw [blockTriangular_castAdd_castAdd₃]; exact hx i j) (fun i j => by rw [blockTriangular_castAdd_natAdd]; exact hn i j)
    (fun i j => by rw [blockTriangular_natAdd_castAdd₂, map_zero]; exact zero_le') (fun i j => by rw [blockTriangular_natAdd_natAdd₃]; exact hy i j)
theorem blockTriangular_mem_integralGL {x y : GL (Fin m) (Fv F w)} (hx : x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (hy : y ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m)) {n : Matrix (Fin m) (Fin m) (Fv F w)}
    (hn : ∀ i j, Valued.v (n i j) ≤ 1) : gB x y n ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (m + m)) := by
  have x1 := valuation_entries_le_one_of_mem_integralGL hx
  have y1 := valuation_entries_le_one_of_mem_integralGL hy
  refine mem_integralGL_of_valuation_le_one (by rw [val_blockTriangularGL]; exact blockMatrix_valued_le_one _ _ _ x1.1 y1.1 hn) ?_
  rw [blockTriangularGL_inv, val_blockTriangularGL]
  refine blockMatrix_valued_le_one _ _ _ x1.2 y1.2 fun i j => ?_
  rw [Matrix.neg_apply, Valuation.map_neg]
  exact mulInt _ _ (mulInt _ _ x1.2 hn) y1.2 i j
theorem gBinK {K : Subgroup (GL (Fin (m + m)) (Fv F w))} (hK : ∀ g, g ∈ K ↔ InParQ w m M g) {x y : GL (Fin m) (Fv F w)}
    (hx : x ∈ NormFunctor.IwahoriPowerSubgroup (v := w) m M) (hy : y ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m)) {n : Matrix (Fin m) (Fin m) (Fv F w)}
    (hn : ∀ i j, Valued.v (n i j) ≤ 1) : gB x y n ∈ K :=
  (hK _).2 ⟨blockTriangular_mem_integralGL (iwahoriPowerSubgroup_le₃ M hx) hy hn, fun i j => by rw [val_blockTriangularGL, blockTriangular_natAdd_castAdd₂, map_zero]; exact zero_lt_one, x, hx,
    fun i j => by rw [val_blockTriangularGL, blockTriangular_castAdd_castAdd₃]⟩
theorem blockDiagUniformizer_eq (ϖ : (Fv F w)ˣ) (k : ℕ) : ParahoricCosetStatements.blockDiagUniformizer w m k ϖ = gB (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k)) 1 0 := by
  refine Units.ext ?_
  rw [val_blockTriangularGL]
  show (AutomorphicCohomology.blockDiagonalGL m m (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k), 1)).val = _
  rw [AutomorphicCohomology.BlockMatrixDecomposition.blockDiagonalGL_val]
  simp [bm, Matrix.reindexAlgEquiv_apply]
end BlockTriangularMembership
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
namespace BlockHeckeDoubleCoset
open ParahoricBlockLemmas OnePlusSmallMatrixUnit ParahoricSubgroupBlocks ParahoricLeviProjection LowerBlockUnipotentMatrices IntegralBlockConjugation BlockTriangularMembership UnitaryTraceFormula UnitaryTraceFormula.ParabolicDescentClasses UnitaryTraceFormula.HeckeDoubleCosetSums AutomorphicCohomology.ParabolicCosetFibres
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {m M : ℕ}
theorem normPi {ϖ : (Fv F w)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) : ‖(ϖ : Fv F w)‖ = (SymplecticTransfer.qv w)⁻¹ := by
  rw [SymplecticTransfer.norm_of_val w (k := -1) (hϖ : Valued.v (ϖ : Fv F w) = WithZero.exp (-1 : ℤ)), zpow_neg_one]
theorem heckeElt_inv_mul_diag_mem_integralGL {ϖ : (Fv F w)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) (k : ℕ) :
    (tk w m k)⁻¹ * TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k) ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m) := by
  have e : (tk w m k)⁻¹ * TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k) =
      SymplecticTransfer.dg (fun i : Fin m => (SymplecticTransfer.unif w ^ (if (i : ℕ) < k then (1 : ℤ) else 0))⁻¹ * ϖ ^ (if (i : ℕ) < k then (1 : ℤ) else 0)) := by
    have et : tk w m k = SymplecticTransfer.dg (fun i : Fin m => SymplecticTransfer.unif w ^ (if (i : ℕ) < k then (1 : ℤ) else 0)) := rfl
    rw [et, ← SymplecticTransfer.diagonalGL_inv₃]
    refine Units.ext ?_
    rw [Units.val_mul, SymplecticTransfer.diagonalGL_val]
    show Matrix.diagonal _ * Matrix.diagonal _ = _
    rw [Matrix.diagonal_mul_diagonal, SymplecticTransfer.diagonalGL_val]
    congr 1
    funext i
    simp [TameTaylorWilesSystems.firstS]
    split_ifs <;> simp
  rw [e, SymplecticTransfer.diagonal_mem_integralGL_iff]
  intro i
  by_cases h : (i : ℕ) < k
  · simp only [h, if_true, zpow_one, Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv, SymplecticTransfer.norm_unif, normPi hϖ]
    rw [inv_inv, mul_inv_cancel₀ (SymplecticTransfer.residueCard_ne_zero₄ w)]
  · simp [h]
theorem one_mem_heckeDoubleCoset : (1 : GL (Fin m) (Fv F w)) ∈ DoubleCosetEntryConditions w m 0 := by
  rw [← mk_mem_doubleCoset_iff_mem_Cp (Nat.zero_le m)]
  refine ⟨(tk w m 0)⁻¹, ?_, by rw [inv_mul_cancel]⟩
  have e : tk w m 0 = 1 := by
    show SymplecticTransfer.tμ m w 0 = 1
    exact SymplecticTransfer.tμ_zero
  rw [e, inv_one]; exact one_mem _
theorem mul_diag_mul_mem_heckeDoubleCoset {ϖ : (Fv F w)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) {k : ℕ} (hk : k ≤ m) {b κ : GL (Fin m) (Fv F w)}
    (hb : b ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (hκ : κ ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m)) : b * TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k) * κ ∈ DoubleCosetEntryConditions w m k := by
  rw [← mk_mem_doubleCoset_iff_mem_Cp hk]
  refine ⟨b, hb, QuotientGroup.eq.2 ?_⟩
  have e : (b * TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k) * κ)⁻¹ * (b * tk w m k) = ((tk w m k)⁻¹ * TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k) * κ)⁻¹ := by
    group
  rw [e]
  exact inv_mem (mul_mem (heckeElt_inv_mul_diag_mem_integralGL hϖ k) hκ)
theorem valued_le_one_of_mem_heckeDoubleCoset {N k : ℕ} {c : GL (Fin N) (Fv F w)} (h : c ∈ DoubleCosetEntryConditions w N k) : ∀ i j, Valued.v (c.val i j) ≤ 1 := by
  have h2 := h.2.1
  rw [mul_inv_cancel_left] at h2
  exact fun i j => (norm_le_one_iff_valued_le_one _).1 (h2 i j)
theorem blockTriangular_heckeElt_one_zero {k : ℕ} (hk : k ≤ m) : gB (tk w m k) 1 0 = tk w (m + m) k := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [val_blockTriangularGL]
  show bm (SymplecticTransfer.dg fun i : Fin m => SymplecticTransfer.unif w ^ (if (i : ℕ) < k then (1 : ℤ) else 0)).val (1 : GL (Fin m) (Fv F w)).val 0 i j =
    (SymplecticTransfer.dg fun i : Fin (m + m) => SymplecticTransfer.unif w ^ (if (i : ℕ) < k then (1 : ℤ) else 0)).val i j
  rw [SymplecticTransfer.diagonalGL_val, SymplecticTransfer.diagonalGL_val, Units.val_one]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [blockTriangular_castAdd_castAdd₃]
    by_cases h : i = j
    · subst h; simp
    · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ fun e => h (Fin.castAdd_injective _ _ e)]
  · rw [blockTriangular_castAdd_natAdd, Matrix.diagonal_apply_ne _ (natAdd_ne_castAdd₄ j i).symm, Matrix.zero_apply]
  · rw [blockTriangular_natAdd_castAdd₂, Matrix.diagonal_apply_ne _ (natAdd_ne_castAdd₄ i j)]
  · rw [blockTriangular_natAdd_natAdd₃]
    by_cases h : i = j
    · subst h
      have : ¬ ((Fin.natAdd m i : Fin (m + m)) : ℕ) < k := by simp; omega
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, if_neg this, zpow_zero, Units.val_one]
    · rw [Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ fun e => h (Fin.natAdd_injective _ _ e)]
theorem blockTriangular_mem_heckeDoubleCoset {ϖ : (Fv F w)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) {k : ℕ} (hk : k ≤ m) {b κ : GL (Fin m) (Fv F w)}
    (hb : b ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (hκ : κ ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m)) {u : Matrix (Fin m) (Fin m) (Fv F w)}
    (hu : ∀ i j, Valued.v (u i j) ≤ 1) : gB (b * TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k) * κ) 1 u ∈ DoubleCosetEntryConditions w (m + m) k := by
  rw [← mk_mem_doubleCoset_iff_mem_Cp (by omega : k ≤ m + m)]
  refine ⟨gB b 1 u, blockTriangular_mem_integralGL hb (one_mem _) hu, QuotientGroup.eq.2 ?_⟩
  have h1 : gB (b * TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k) * κ) 1 u =
      gB b 1 u * tk w (m + m) k * gB ((tk w m k)⁻¹ * TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k) * κ) 1 0 := by
    rw [← blockTriangular_heckeElt_one_zero hk, blockTriangularGL_mul, blockTriangularGL_mul]
    simp only [Matrix.mul_zero, zero_add, mul_one, Units.val_one, Matrix.mul_one]
    congr 1
    group
  rw [h1, show ∀ X t Y : GL (Fin (m + m)) (Fv F w), (X * t * Y)⁻¹ * (X * t) = Y⁻¹ from fun X t Y => by group]
  exact inv_mem (blockTriangular_mem_integralGL (mul_mem (heckeElt_inv_mul_diag_mem_integralGL hϖ k) hκ) (one_mem _) fun i j => by rw [Matrix.zero_apply, map_zero]; exact zero_le')
end BlockHeckeDoubleCoset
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
namespace BlockDiagonalIntegrality
open ParahoricBlockLemmas OnePlusSmallMatrixUnit ParahoricSubgroupBlocks ParahoricLeviProjection LowerBlockUnipotentMatrices IntegralBlockConjugation BlockTriangularMembership BlockHeckeDoubleCoset UnitaryTraceFormula UnitaryTraceFormula.ParabolicDescentClasses
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {m M k : ℕ}
theorem outT1 {ϖ : (Fv F w)ˣ} {d : GL (Fin m) (Fv F w) ⧸ NormFunctor.IwahoriPowerSubgroup (v := w) m M}
    (hd : d ∈ MulAction.orbit (NormFunctor.IwahoriPowerSubgroup (v := w) m M)
      ((TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k) : GL (Fin m) (Fv F w)) : GL (Fin m) (Fv F w) ⧸ NormFunctor.IwahoriPowerSubgroup (v := w) m M)) :
    ∃ b ∈ NormFunctor.IwahoriPowerSubgroup (v := w) m M, ∃ κ ∈ NormFunctor.IwahoriPowerSubgroup (v := w) m M, d.out = b * TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k) * κ := by
  obtain ⟨b, rfl⟩ := hd
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (NormFunctor.IwahoriPowerSubgroup (v := w) m M) (b.1 * TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k))
  exact ⟨b.1, b.2, h.1, h.2, hh⟩
theorem yBlk {p : AutomorphicCohomology.parJ (Fv F w) (m + m) m →* GL (Fin m) (Fv F w) × GL (Fin m) (Fv F w)} (hp : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection m m p)
    (y : AutomorphicCohomology.parJ (Fv F w) (m + m) m) :
    y.1 = gB (p y).1 (p y).2 (Matrix.of fun i j => y.1.val (Fin.castAdd m i) (Fin.natAdd m j)) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [val_blockTriangularGL]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [blockTriangular_castAdd_castAdd₃, (hp y).1]
  · rw [blockTriangular_castAdd_natAdd]; rfl
  · rw [blockTriangular_natAdd_castAdd₂]; exact AutomorphicCohomology.BlockMatrixDecomposition.low_zero y.2.1 i j
  · rw [blockTriangular_natAdd_natAdd₃, (hp y).2]
theorem levi2 {K : Subgroup (GL (Fin (m + m)) (Fv F w))} (hK : ∀ g, g ∈ K ↔ InParQ w m M g)
    {p : AutomorphicCohomology.parJ (Fv F w) (m + m) m →* GL (Fin m) (Fv F w) × GL (Fin m) (Fv F w)} (hp : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection m m p)
    {z : AutomorphicCohomology.parJ (Fv F w) (m + m) m} (hz : z.1 ∈ K) : (p z).2 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m) := by
  have hG := ((hK _).1 hz).1
  refine mem_integralGL_of_valuation_le_one (fun i j => ?_) (fun i j => ?_)
  · rw [(hp _).2 i j]; exact (valuation_entries_le_one_of_mem_integralGL hG).1 _ _
  · rw [← Prod.snd_inv, ← map_inv, (hp _).2 i j]; exact (valuation_entries_le_one_of_mem_integralGL hG).2 _ _
theorem blockDiagUniformizer_valued_le_one {ϖ : (Fv F w)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) : ∀ i j, Valued.v ((ParahoricCosetStatements.blockDiagUniformizer w m k ϖ).val i j) ≤ 1 := by
  rw [blockDiagUniformizer_eq, val_blockTriangularGL]
  exact blockMatrix_valued_le_one _ _ _ (valuation_diagonalPowerOnSet_le_one hϖ _) (fun i j => by rw [Units.val_one]; exact vOne i j)
    (fun i j => by rw [Matrix.zero_apply, map_zero]; exact zero_le')
theorem zInt : ∀ i j, Valued.v ((0 : Matrix (Fin m) (Fin m) (Fv F w)) i j) ≤ 1 :=
  fun i j => by rw [Matrix.zero_apply, map_zero]; exact zero_le'
end BlockDiagonalIntegrality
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
namespace ParahoricFiberRepresentatives
open ParahoricBlockLemmas OnePlusSmallMatrixUnit ParahoricSubgroupBlocks ParahoricLeviProjection LowerBlockUnipotentMatrices IntegralBlockConjugation BlockTriangularMembership BlockHeckeDoubleCoset BlockDiagonalIntegrality UnitaryTraceFormula UnitaryTraceFormula.ParabolicDescentClasses
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {m M k : ℕ}
theorem memFib {K : Subgroup (GL (Fin (m + m)) (Fv F w))} (hK : ∀ g, g ∈ K ↔ InParQ w m M g)
    {p : AutomorphicCohomology.parJ (Fv F w) (m + m) m →* GL (Fin m) (Fv F w) × GL (Fin m) (Fv F w)} (hp : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection m m p)
    {ϖ : (Fv F w)ˣ} {d : GL (Fin m) (Fv F w) ⧸ NormFunctor.IwahoriPowerSubgroup (v := w) m M}
    (hd : d ∈ MulAction.orbit (NormFunctor.IwahoriPowerSubgroup (v := w) m M)
      ((TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k) : GL (Fin m) (Fv F w)) : GL (Fin m) (Fv F w) ⧸ NormFunctor.IwahoriPowerSubgroup (v := w) m M))
    {u : Matrix (Fin m) (Fin m) (Fv F w)} (hu : ∀ i j, Valued.v (u i j) ≤ 1) :
    ((gB d.out 1 u : GL (Fin (m + m)) (Fv F w)) : GL (Fin (m + m)) (Fv F w) ⧸ K) ∈
        MulAction.orbit K ((ParahoricCosetStatements.blockDiagUniformizer w m k ϖ : GL (Fin (m + m)) (Fv F w)) : GL (Fin (m + m)) (Fv F w) ⧸ K) ∧
      ∃ y : AutomorphicCohomology.parJ (Fv F w) (m + m) m, y.1⁻¹ * (((gB d.out 1 u : GL (Fin (m + m)) (Fv F w)) :
        GL (Fin (m + m)) (Fv F w) ⧸ K)).out ∈ K ∧
        (((p y).1 : GL (Fin m) (Fv F w)) : GL (Fin m) (Fv F w) ⧸ NormFunctor.IwahoriPowerSubgroup (v := w) m M) = d := by
  obtain ⟨b, hb, κ, hκ, ed⟩ := outT1 hd
  have hX : gB b 1 u ∈ K := gBinK hK hb (one_mem _) hu
  have hY : gB κ 1 0 ∈ K := gBinK hK hκ (one_mem _) zInt
  refine ⟨⟨⟨gB b 1 u, hX⟩, ?_⟩, ⟨gB d.out 1 u, blockTriangular_mem_parabolic _ _ _⟩, ?_, ?_⟩
  · show ((gB b 1 u * ParahoricCosetStatements.blockDiagUniformizer w m k ϖ : GL (Fin (m + m)) (Fv F w)) : GL (Fin (m + m)) (Fv F w) ⧸ K) = _
    have e : gB d.out 1 u = gB b 1 u * ParahoricCosetStatements.blockDiagUniformizer w m k ϖ * gB κ 1 0 := by
      rw [blockDiagUniformizer_eq, blockTriangularGL_mul, blockTriangularGL_mul, ed]
      simp only [Matrix.mul_zero, zero_add, mul_one, Units.val_one, Matrix.mul_one]
    rw [e]
    refine QuotientGroup.eq.2 ?_
    rw [show ∀ X Y : GL (Fin (m + m)) (Fv F w), X⁻¹ * (X * Y) = Y from fun X Y => by group]
    exact hY
  · obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K (gB d.out 1 u)
    show (gB d.out 1 u)⁻¹ * _ ∈ K
    rw [hh, inv_mul_cancel_left]; exact h.2
  · rw [leviProj_blockTriangular hp]; exact QuotientGroup.out_eq' d
theorem fibRep {K : Subgroup (GL (Fin (m + m)) (Fv F w))} (hK : ∀ g, g ∈ K ↔ InParQ w m M g)
    {p : AutomorphicCohomology.parJ (Fv F w) (m + m) m →* GL (Fin m) (Fv F w) × GL (Fin m) (Fv F w)} (hp : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection m m p)
    {ϖ : (Fv F w)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) (hk : k ≤ m) (d : GL (Fin m) (Fv F w) ⧸ NormFunctor.IwahoriPowerSubgroup (v := w) m M)
    {c : GL (Fin (m + m)) (Fv F w) ⧸ K}
    (hc : c ∈ MulAction.orbit K ((ParahoricCosetStatements.blockDiagUniformizer w m k ϖ : GL (Fin (m + m)) (Fv F w)) : GL (Fin (m + m)) (Fv F w) ⧸ K))
    (y : AutomorphicCohomology.parJ (Fv F w) (m + m) m) (hy : y.1⁻¹ * c.out ∈ K)
    (hyd : (((p y).1 : GL (Fin m) (Fv F w)) : GL (Fin m) (Fv F w) ⧸ NormFunctor.IwahoriPowerSubgroup (v := w) m M) = d) :
    ∃ u : Matrix (Fin m) (Fin m) (Fv F w), (∀ i j, Valued.v (u i j) ≤ 1) ∧
      c = ((gB d.out 1 u : GL (Fin (m + m)) (Fv F w)) : GL (Fin (m + m)) (Fv F w) ⧸ K) := by
  obtain ⟨x, rfl⟩ := hc
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K (x.1 * ParahoricCosetStatements.blockDiagUniformizer w m k ϖ)
  have hco : (x • ((ParahoricCosetStatements.blockDiagUniformizer w m k ϖ : GL (Fin (m + m)) (Fv F w)) : GL (Fin (m + m)) (Fv F w) ⧸ K)).out =
      x.1 * ParahoricCosetStatements.blockDiagUniformizer w m k ϖ * h := hh
  obtain ⟨y', hy'1, -, hy'2⟩ := ParahoricCosetRepresentatives.qRep_holds F w m M k K p ϖ hK hp hϖ hk x.1 x.2
  rw [hco] at hy
  have hz : (y'⁻¹ * y).1 ∈ K := by
    have e : (y'⁻¹ * y).1 = (y'.1⁻¹ * (x.1 * ParahoricCosetStatements.blockDiagUniformizer w m k ϖ)) * h.1 * (y.1⁻¹ * (x.1 * ParahoricCosetStatements.blockDiagUniformizer w m k ϖ * h))⁻¹ := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
    rw [e]; exact mul_mem (mul_mem hy'1 h.2) (inv_mem hy)
  have hD : (p y).2 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m) := by
    have e : y = y' * (y'⁻¹ * y) := by group
    rw [e, map_mul, Prod.snd_mul]; exact mul_mem hy'2 (levi2 hK hp hz)
  have hκ₁ : d.out⁻¹ * (p y).1 ∈ NormFunctor.IwahoriPowerSubgroup (v := w) m M := QuotientGroup.eq.1 ((QuotientGroup.out_eq' d).trans hyd.symm)
  have hxG := ((hK _).1 x.2).1
  have hyInt : ∀ i j, Valued.v (y.1.val i j) ≤ 1 := by
    have e : y.1 = (x.1 * ParahoricCosetStatements.blockDiagUniformizer w m k ϖ * h) * (y.1⁻¹ * (x.1 * ParahoricCosetStatements.blockDiagUniformizer w m k ϖ * h))⁻¹ := by group
    rw [e, Units.val_mul, Units.val_mul, Units.val_mul]
    exact mulInt _ _ (mulInt _ _ (mulInt _ _ (valuation_entries_le_one_of_mem_integralGL hxG).1 (blockDiagUniformizer_valued_le_one hϖ)) (valuation_entries_le_one_of_mem_integralGL ((hK _).1 h.2).1).1)
      (valuation_entries_le_one_of_mem_integralGL ((hK _).1 (inv_mem hy)).1).1
  set N : Matrix (Fin m) (Fin m) (Fv F w) := Matrix.of fun i j => y.1.val (Fin.castAdd m i) (Fin.natAdd m j) with hN
  refine ⟨N * ((p y).2⁻¹).val, mulInt _ _ (fun i j => hyInt _ _) (valuation_entries_le_one_of_mem_integralGL hD).2, ?_⟩
  have e : y.1 = gB d.out 1 (N * ((p y).2⁻¹).val) * gB (d.out⁻¹ * (p y).1) (p y).2 0 := by
    rw [yBlk hp y, blockTriangularGL_mul]
    congr 1
    · rw [mul_inv_cancel_left]
    · rw [one_mul]
    · rw [Matrix.mul_zero, zero_add, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
  have e2 : (x • ((ParahoricCosetStatements.blockDiagUniformizer w m k ϖ : GL (Fin (m + m)) (Fv F w)) : GL (Fin (m + m)) (Fv F w) ⧸ K)) =
      ((y.1 : GL (Fin (m + m)) (Fv F w)) : GL (Fin (m + m)) (Fv F w) ⧸ K) := by
    rw [← QuotientGroup.out_eq' (x • _), hco]
    exact (QuotientGroup.eq.2 (by have := inv_mem hy; rwa [mul_inv_rev, inv_inv] at this)).symm
  beta_reduce
  rw [e2, e]
  refine QuotientGroup.eq.2 ?_
  rw [show ∀ X Y : GL (Fin (m + m)) (Fv F w), (X * Y)⁻¹ * X = Y⁻¹ from fun X Y => by group]
  exact inv_mem (gBinK hK hκ₁ hD zInt)
end ParahoricFiberRepresentatives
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
namespace ParahoricCosetCount
open ParahoricBlockLemmas OnePlusSmallMatrixUnit ParahoricSubgroupBlocks ParahoricLeviProjection LowerBlockUnipotentMatrices IntegralBlockConjugation BlockTriangularMembership BlockHeckeDoubleCoset BlockDiagonalIntegrality ParahoricFiberRepresentatives UnitaryTraceFormula UnitaryTraceFormula.ParabolicDescentClasses AutomorphicCohomology.ParabolicCosetFibres
theorem qCount_holds : ParahoricCosetStatements.QCount := by
  intro F _ _ w m M k K p ϖ hK hp hϖ hk
  classical
  refine ⟨IwahoriPowerSubgroupOpenCompact.orbFin M _, fun d hd => ?_⟩
  obtain ⟨b, hb, κ, hκ, ed⟩ := outT1 hd
  have hCp : ∀ u : Matrix (Fin m) (Fin m) (Fv F w), (∀ i j, Valued.v (u i j) ≤ 1) → gB d.out 1 u ∈ DoubleCosetEntryConditions w (m + m) k :=
    fun u hu => by rw [ed]; exact blockTriangular_mem_heckeDoubleCoset hϖ hk (iwahoriPowerSubgroup_le₃ M hb) (iwahoriPowerSubgroup_le₃ M hκ) hu
  have hInt : ∀ u : Matrix (Fin m) (Fin m) (Fv F w), gB d.out 1 u ∈ DoubleCosetEntryConditions w (m + m) k → ∀ i j, Valued.v (u i j) ≤ 1 :=
    fun u h i j => by
      have := valued_le_one_of_mem_heckeDoubleCoset h (Fin.castAdd m i) (Fin.natAdd m j)
      rwa [val_blockTriangularGL, blockTriangular_castAdd_natAdd] at this
  set Θ : GL (Fin (m + m)) (Fv F w) ⧸ K → GL (Fin (m + m)) (Fv F w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin (m + m)) :=
    fun c => ((c.out : GL (Fin (m + m)) (Fv F w)) : GL (Fin (m + m)) (Fv F w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin (m + m))) with hΘd
  have hΘ : ∀ g : GL (Fin (m + m)) (Fv F w), Θ (g : GL (Fin (m + m)) (Fv F w) ⧸ K) =
      (g : GL (Fin (m + m)) (Fv F w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin (m + m))) := fun g => by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K g
    simp only [hΘd]
    rw [hh]
    exact QuotientGroup.eq.2 (by rw [mul_inv_rev, inv_mul_cancel_right]; exact inv_mem ((hK _).1 h.2).1)
  set Sh : Set (GL (Fin (m + m)) (Fv F w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin (m + m))) :=
    {c' | ∃ u, gB d.out 1 u ∈ DoubleCosetEntryConditions w (m + m) k ∧
      c' = ((gB d.out 1 u : GL (Fin (m + m)) (Fv F w)) : GL (Fin (m + m)) (Fv F w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin (m + m)))} with hShd
  set Φ := {c : GL (Fin (m + m)) (Fv F w) ⧸ K | c ∈ MulAction.orbit K ((ParahoricCosetStatements.blockDiagUniformizer w m k ϖ : GL (Fin (m + m)) (Fv F w)) :
        GL (Fin (m + m)) (Fv F w) ⧸ K) ∧ ∃ y : AutomorphicCohomology.parJ (Fv F w) (m + m) m, y.1⁻¹ * c.out ∈ K ∧
      (((p y).1 : GL (Fin m) (Fv F w)) : GL (Fin m) (Fv F w) ⧸ NormFunctor.IwahoriPowerSubgroup (v := w) m M) = d} with hΦd
  have himg : Θ '' Φ = Sh := by
    ext c'
    constructor
    · rintro ⟨c, ⟨hcT, y, hy, hyd⟩, rfl⟩
      obtain ⟨u, hu, rfl⟩ := fibRep hK hp hϖ hk d hcT y hy hyd
      exact ⟨u, hCp u hu, hΘ _⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨_, memFib hK hp hd (hInt u hu), hΘ _⟩
  have hinj : Set.InjOn Θ Φ := by
    rintro c₁ ⟨h1T, y1, hy1, hyd1⟩ c₂ ⟨h2T, y2, hy2, hyd2⟩ e
    obtain ⟨u₁, hu₁, rfl⟩ := fibRep hK hp hϖ hk d h1T y1 hy1 hyd1
    obtain ⟨u₂, hu₂, rfl⟩ := fibRep hK hp hϖ hk d h2T y2 hy2 hyd2
    rw [hΘ, hΘ] at e
    have hG := QuotientGroup.eq.1 e
    refine QuotientGroup.eq.2 ?_
    rw [blockTriangularGL_inv, blockTriangularGL_mul, inv_mul_cancel, inv_one, one_mul] at hG ⊢
    exact (hK _).2 ⟨hG, fun i j => by rw [val_blockTriangularGL, blockTriangular_natAdd_castAdd₂, map_zero]; exact zero_lt_one, 1, one_mem _,
      fun i j => by rw [val_blockTriangularGL, blockTriangular_castAdd_castAdd₃]⟩
  have hSd : Sh ⊆ ↑(AutomorphicCohomology.CosetSumFormula.SphericalCosetFinset w (m + m) k) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [Finset.mem_coe, AutomorphicCohomology.CosetSumFormula.mem_Sd' (by omega)]
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (SymplecticTransfer.IntegralGLSubgroup w (Fin (m + m))) (gB d.out 1 u)
    rw [hh]; exact mul_mem_Cp_of_mem_Kw hu h.2
  set Sf := (AutomorphicCohomology.CosetSumFormula.SphericalCosetFinset w (m + m) k).filter (· ∈ Sh) with hSfd
  have hSf : (Sf : Set (GL (Fin (m + m)) (Fv F w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin (m + m)))) = Sh := by
    ext c
    simp only [hSfd, Finset.coe_filter]
    exact ⟨fun h => h.2, fun h => ⟨hSd h, h⟩⟩
  have hcard := card_fibre_eq_qv_zpow (w := w) (a := m) (b := m) (A := d.out) (B := 1) (i := k) (j := 0) hk (Nat.zero_le m)
    (by rw [ed]; exact mul_diag_mul_mem_heckeDoubleCoset hϖ hk (iwahoriPowerSubgroup_le₃ M hb) (iwahoriPowerSubgroup_le₃ M hκ)) one_mem_heckeDoubleCoset Sf (fun c => by rw [← Finset.mem_coe, hSf]; rfl)
  rw [← Set.ncard_image_of_injOn hinj, himg, ← hSf, Set.ncard_coe_finset]
  have h2 : ((Sf.card : ℕ) : ℝ) = ((Ideal.absNorm w.asIdeal ^ (k * m) : ℕ) : ℝ) := by
    rw [hcard, Nat.cast_zero, sub_zero, ← Nat.cast_mul, zpow_natCast]
    push_cast
    rfl
  exact_mod_cast h2
end ParahoricCosetCount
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
namespace ParahoricLocalSatake
open ParahoricLeviProjection ParahoricCosetStatements
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {m M k : ℕ}
theorem exists_siegel_coset_representative (hR : SiegelCosetRepresentative₂) {K : Subgroup (GL (Fin (m + m)) (Fv F w))}
    {p : AutomorphicCohomology.parJ (Fv F w) (m + m) m →* GL (Fin m) (Fv F w) × GL (Fin m) (Fv F w)} {ϖ : (Fv F w)ˣ}
    (hK : ∀ g, g ∈ K ↔ InParQ w m M g) (hp : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection m m p) (hϖ : TameTaylorWilesSystems.Unif ϖ) (hk : k ≤ m)
    (c : GL (Fin (m + m)) (Fv F w) ⧸ K) (hc : c ∈ MulAction.orbit K ((blockDiagUniformizer w m k ϖ : GL (Fin (m + m)) (Fv F w)) : GL (Fin (m + m)) (Fv F w) ⧸ K)) :
    ∃ y : AutomorphicCohomology.parJ (Fv F w) (m + m) m, y.1⁻¹ * c.out ∈ K ∧
      (((p y).1 : GL (Fin m) (Fv F w)) : GL (Fin m) (Fv F w) ⧸ NormFunctor.IwahoriPowerSubgroup (v := w) m M) ∈ MulAction.orbit (NormFunctor.IwahoriPowerSubgroup (v := w) m M)
        ((TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k) : GL (Fin m) (Fv F w)) : GL (Fin m) (Fv F w) ⧸ NormFunctor.IwahoriPowerSubgroup (v := w) m M) ∧ (p y).2 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m) := by
  obtain ⟨x, rfl⟩ := hc
  obtain ⟨y, hy1, ⟨a, ha, hpa⟩, hy2⟩ := hR F w m M k K p ϖ hK hp hϖ hk x.1 x.2
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K (x.1 * blockDiagUniformizer w m k ϖ)
  refine ⟨y, ?_, ⟨⟨a, ha⟩, ?_⟩, hy2⟩
  · have e : (x • ((blockDiagUniformizer w m k ϖ : GL (Fin (m + m)) (Fv F w)) : GL (Fin (m + m)) (Fv F w) ⧸ K)) =
        ((x.1 * blockDiagUniformizer w m k ϖ : GL (Fin (m + m)) (Fv F w)) : GL (Fin (m + m)) (Fv F w) ⧸ K) := rfl
    beta_reduce
    rw [e, hh, ← mul_assoc]
    exact mul_mem hy1 h.2
  · rw [hpa]; rfl
end ParahoricLocalSatake
namespace ParahoricLocalSatake
open ParahoricLeviProjection ParahoricCosetStatements
theorem locSatQ_of (hR : SiegelCosetRepresentative₂) (hC : QCount) : LocSatQ := by
  intro F _ _ w S _ m M k K p ϖ hK hp hϖ hk
  classical
  refine ⟨?_, fun u s hu => exists_blockDiagonal_proj_eq hp _⟩
  obtain ⟨hT1, hcnt⟩ := hC F w m M k K p ϖ hK hp hϖ hk
  set T := MulAction.orbit K ((blockDiagUniformizer w m k ϖ : GL (Fin (m + m)) (Fv F w)) : GL (Fin (m + m)) (Fv F w) ⧸ K) with hT
  set T₁ := MulAction.orbit (NormFunctor.IwahoriPowerSubgroup (v := w) m M)
    ((TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k) : GL (Fin m) (Fv F w)) : GL (Fin m) (Fv F w) ⧸ NormFunctor.IwahoriPowerSubgroup (v := w) m M) with hT₁
  have hrep := fun c (hc : c ∈ T) => exists_siegel_coset_representative hR hK hp hϖ hk c hc
  set e : GL (Fin (m + m)) (Fv F w) ⧸ K → AutomorphicCohomology.parJ (Fv F w) (m + m) m :=
    fun c => if h : c ∈ T then Classical.choose (hrep c h) else 1 with hedef
  have he : ∀ c ∈ T, (e c).1⁻¹ * c.out ∈ K ∧ (((p (e c)).1 : GL (Fin m) (Fv F w)) : GL (Fin m) (Fv F w) ⧸ NormFunctor.IwahoriPowerSubgroup (v := w) m M) ∈ T₁ ∧
      (p (e c)).2 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m) :=
    fun c h => by simp only [hedef, dif_pos h]; exact Classical.choose_spec (hrep c h)
  set f : GL (Fin (m + m)) (Fv F w) ⧸ K → GL (Fin m) (Fv F w) ⧸ NormFunctor.IwahoriPowerSubgroup (v := w) m M :=
    fun c => (((p (e c)).1 : GL (Fin m) (Fv F w)) : GL (Fin m) (Fv F w) ⧸ NormFunctor.IwahoriPowerSubgroup (v := w) m M) with hfdef
  have fib : ∀ d, {c : GL (Fin (m + m)) (Fv F w) ⧸ K | c ∈ T ∧ ∃ y : AutomorphicCohomology.parJ (Fv F w) (m + m) m, y.1⁻¹ * c.out ∈ K ∧
      (((p y).1 : GL (Fin m) (Fv F w)) : GL (Fin m) (Fv F w) ⧸ NormFunctor.IwahoriPowerSubgroup (v := w) m M) = d} = {c | c ∈ T ∧ f c = d} := by
    intro d
    ext c
    refine ⟨fun ⟨hc, y, hy, hyd⟩ => ⟨hc, ?_⟩, fun ⟨hc, hfd⟩ => ⟨hc, e c, (he c hc).1, hfd⟩⟩
    rw [← hyd, hfdef]
    refine QuotientGroup.eq.2 ?_
    have hz : ((e c)⁻¹ * y).1 ∈ K := by
      have := mul_mem (he c hc).1 (inv_mem hy)
      simpa [mul_assoc] using this
    have := leviProj_fst_mem_kone hK hp hz
    simpa using this
  have hq : Ideal.absNorm w.asIdeal ^ (k * m) ≠ 0 :=
    pow_ne_zero _ fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have hTf : T.Finite := by
    refine (hT1.biUnion fun d hd => Set.finite_of_ncard_ne_zero (s := {c | c ∈ T ∧ f c = d}) ?_).subset ?_
    · rw [← fib d, hcnt d hd]; exact hq
    · intro c hc
      exact Set.mem_biUnion (he c hc).2.1 ⟨hc, rfl⟩
  set Tf := hTf.toFinset with hTfd
  set T₁f := hT1.toFinset with hT1d
  have hdbl : ArithmeticGroupCohomology.dbl S (MonoidHom.id _) K (AutomorphicCohomology.blockDiagonalGL m m (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k), 1)) =
      ∑ c ∈ Tf, MonoidAlgebra.single c.out (1 : S) := by
    unfold ArithmeticGroupCohomology.dbl; exact finsum_mem_eq_finite_toFinset_sum _ hTf
  have hdbl1 : ArithmeticGroupCohomology.dbl S (MonoidHom.id _) (NormFunctor.IwahoriPowerSubgroup (v := w) m M) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k)) =
      ∑ d ∈ T₁f, MonoidAlgebra.single d.out (1 : S) := by
    unfold ArithmeticGroupCohomology.dbl; exact finsum_mem_eq_finite_toFinset_sum _ hT1
  refine ⟨∑ c ∈ Tf, MonoidAlgebra.single (e c) (1 : S), ?_, ?_⟩
  · rw [hdbl, mapSumQ, ← Finset.sum_sub_distrib]
    exact Ideal.sum_mem _ fun c hc => single_sub_single_mem_ideal_of_inv_mul_mem _ (he c (hTf.mem_toFinset.1 hc)).1
  · rw [mapSumQ, hdbl1, mapSumQ]
    have h2 : ∑ c ∈ Tf, MonoidAlgebra.single (p (e c)) (1 : S) -
        ∑ c ∈ Tf, MonoidAlgebra.single ((f c).out, (1 : GL (Fin m) (Fv F w))) (1 : S) ∈
        (Level.triv S ((NormFunctor.IwahoriPowerSubgroup (v := w) m M).prod (SymplecticTransfer.IntegralGLSubgroup w (Fin m)))).ideal := by
      rw [← Finset.sum_sub_distrib]
      refine Ideal.sum_mem _ fun c hc => single_sub_single_mem_ideal_of_inv_mul_mem _ (Subgroup.mem_prod.2 ⟨?_, ?_⟩)
      · exact QuotientGroup.eq.1 (QuotientGroup.out_eq' (f c))
      · simpa using (he c (hTf.mem_toFinset.1 hc)).2.2
    have h3 : ∑ c ∈ Tf, MonoidAlgebra.single ((f c).out, (1 : GL (Fin m) (Fv F w))) (1 : S) =
        ((Ideal.absNorm w.asIdeal : S) ^ (k * m)) • ∑ d ∈ T₁f, MonoidAlgebra.single (d.out, (1 : GL (Fin m) (Fv F w))) (1 : S) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := T₁f)
        (fun c hc => hT1.mem_toFinset.2 (he c (hTf.mem_toFinset.1 hc)).2.1), Finset.smul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have e1 : ∑ c ∈ Tf with f c = d, MonoidAlgebra.single ((f c).out, (1 : GL (Fin m) (Fv F w))) (1 : S) =
          ∑ c ∈ Tf with f c = d, MonoidAlgebra.single (d.out, (1 : GL (Fin m) (Fv F w))) (1 : S) :=
        Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.1 hc).2]
      have hcard : (Tf.filter fun c => f c = d).card = Ideal.absNorm w.asIdeal ^ (k * m) := by
        rw [← hcnt d (hT1.mem_toFinset.1 hd), fib d, ← Set.ncard_coe_finset]
        congr 1; ext c; simp [hTfd]
      rw [e1, Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul S]
      push_cast; rfl
    rw [h3] at h2
    exact h2
end ParahoricLocalSatake
theorem locSatQ_holds : LocSatQ := ParahoricLocalSatake.locSatQ_of ParahoricCosetRepresentatives.qRep_holds ParahoricCosetCount.qCount_holds
end WeightedShifting
end
end
