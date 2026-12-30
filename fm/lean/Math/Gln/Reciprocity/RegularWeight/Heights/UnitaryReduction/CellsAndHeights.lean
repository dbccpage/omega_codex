import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.GeometricData
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.Heights.UnitaryU22.ProductFormula
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.GroupActions
import Gln.Functoriality.SmallRank.GroupTheory.ArithmeticGroups.ReductionTheoryPGL2
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.MatrixInequalities
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalDensity.Statement
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
section
open NumberField Matrix
open scoped ComplexOrder
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅ prodGL IsLev atC absF finiteLatticeHeight)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq UUa rationalToAdelicUnitary₂ unitaryProductLevel₂)
open IntegralDuality (IsGeneralLinearLevel IsUnitaryLevel standardHermitianForm)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.UnitarySymmetricSpace₂
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
section gen
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def congruenceByInverse (g : GL ι ℂ) (Q : Matrix ι ι ℂ) : Matrix ι ι ℂ := (g⁻¹).valᴴ * Q * (g⁻¹).val
def archimedeanHeight (Q : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ) (v : ι → E) : ℝ :=
  ∏ w, (star (fun i => AutomorphicRepresentationsGL.coE w (v i)) ⬝ᵥ (Q w *ᵥ fun i => AutomorphicRepresentationsGL.coE w (v i))).re
def archimedeanDetNormSq (γ : GL ι E) : ℝ := ∏ w : AutomorphicRepresentationsGL.CP E, ‖(atC w γ).val.det‖ ^ 2
def detF (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : ℝ := ∏ᶠ u : Pl E, (absF u (AutomorphicRepresentationsGL.ev u g.val.det) : ℝ)
abbrev rationalToFiniteAdelic (γ : GL ι E) : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) γ
theorem congruenceByInverse_one (Q : Matrix ι ι ℂ) : congruenceByInverse 1 Q = Q := by simp [congruenceByInverse]
theorem congruenceByInverse_mul (g h : GL ι ℂ) (Q : Matrix ι ι ℂ) : congruenceByInverse (g * h) Q = congruenceByInverse g (congruenceByInverse h Q) := by
  simp only [congruenceByInverse, _root_.mul_inv_rev, Units.val_mul, conjTranspose_mul, Matrix.mul_assoc]
end gen
variable (E) in
def PosDefHermitianCell (N : ℕ) : Type := {Q : AutomorphicRepresentationsGL.CP E → Matrix (Fin N) (Fin N) ℂ // (∀ w, (Q w).PosDef) ∧ ∏ w, (Q w).det = 1}
instance (N : ℕ) : TopologicalSpace (PosDefHermitianCell E N) := instTopologicalSpaceSubtype
def actionNormalisingFactor {N : ℕ} (γ : GLq E N) : ℝ := archimedeanDetNormSq γ ^ ((N * Fintype.card (AutomorphicRepresentationsGL.CP E) : ℝ))⁻¹
theorem archimedeanDetNormSq_pos {ι : Type} [Fintype ι] [DecidableEq ι] (γ : GL ι E) : 0 < archimedeanDetNormSq γ :=
  Finset.prod_pos fun _ _ => pow_pos (ArithmeticGroupCohomology.CMEmbeddingDeterminant.norm_det_pos _) 2
theorem archimedeanDetNormSq_mul {ι : Type} [Fintype ι] [DecidableEq ι] (a b : GL ι E) : archimedeanDetNormSq (a * b) = archimedeanDetNormSq a * archimedeanDetNormSq b := by
  simp only [archimedeanDetNormSq, ArithmeticGroupCohomology.atC_mul, Units.val_mul, det_mul, norm_mul, mul_pow, Finset.prod_mul_distrib]
theorem actionNormalisingFactor_pos {N : ℕ} (γ : GLq E N) : 0 < actionNormalisingFactor γ := Real.rpow_pos_of_pos (archimedeanDetNormSq_pos γ) _
theorem actionNormalisingFactor_one {N : ℕ} : actionNormalisingFactor (1 : GLq E N) = 1 := by simp [actionNormalisingFactor, archimedeanDetNormSq, ArithmeticGroupCohomology.atC_one]
theorem actionNormalisingFactor_mul {N : ℕ} (a b : GLq E N) : actionNormalisingFactor (a * b) = actionNormalisingFactor a * actionNormalisingFactor b := by
  rw [actionNormalisingFactor, archimedeanDetNormSq_mul, Real.mul_rpow (archimedeanDetNormSq_pos a).le (archimedeanDetNormSq_pos b).le]; rfl
theorem actionNormalisingFactor_pow {N : ℕ} (γ : GLq E N) : actionNormalisingFactor γ ^ (N * Fintype.card (AutomorphicRepresentationsGL.CP E)) = archimedeanDetNormSq γ := by
  rcases Nat.eq_zero_or_pos (N * Fintype.card (AutomorphicRepresentationsGL.CP E)) with h | h
  · rw [h, pow_zero]
    rcases Nat.mul_eq_zero.1 h with rfl | h'
    · simp [archimedeanDetNormSq]
    · have := Fintype.card_eq_zero_iff.1 h'
      simp [archimedeanDetNormSq]
  · rw [actionNormalisingFactor, ← Nat.cast_mul, Real.rpow_inv_natCast_pow (archimedeanDetNormSq_pos γ).le h.ne']
theorem normSq_det_mul_det_congruenceByInverse {ι : Type} [Fintype ι] [DecidableEq ι] (g : GL ι ℂ) (Q : Matrix ι ι ℂ) :
    ((‖g.val.det‖ ^ 2 : ℝ) : ℂ) * (congruenceByInverse g Q).det = Q.det := by
  have h : g.val.det * (g⁻¹).val.det = 1 := by rw [← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one]
  have h' := congrArg star h
  rw [star_mul', star_one] at h'
  rw [congruenceByInverse, det_mul, det_mul, det_conjTranspose, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  change star g.val.det * g.val.det * _ = _
  linear_combination (Q.det * (g.val.det * (g⁻¹).val.det)) * h' + Q.det * h
instance actG (N : ℕ) : MulAction (GLq E N) (PosDefHermitianCell E N) where
  smul γ Q := ⟨fun w => (actionNormalisingFactor γ : ℂ) • congruenceByInverse (atC w γ) (Q.1 w), fun w =>
    (ArithmeticGroupCohomology.CMEmbeddingDeterminant.posDef_conj (Q.2.1 w) _).smul (Complex.zero_lt_real.2 (actionNormalisingFactor_pos γ)), by
      simp only [det_smul, Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      rw [← pow_mul, ← Complex.ofReal_pow, actionNormalisingFactor_pow, archimedeanDetNormSq, Complex.ofReal_prod, ← Finset.prod_mul_distrib,
        Finset.prod_congr rfl fun w _ => normSq_det_mul_det_congruenceByInverse (atC w γ) (Q.1 w)]
      exact Q.2.2⟩
  one_smul Q := Subtype.ext (funext fun w => by
    show (actionNormalisingFactor (1 : GLq E N) : ℂ) • congruenceByInverse (atC w 1) _ = _
    rw [actionNormalisingFactor_one, ArithmeticGroupCohomology.atC_one, congruenceByInverse_one]; simp)
  mul_smul a b Q := Subtype.ext (funext fun w => by
    show (actionNormalisingFactor (a * b) : ℂ) • congruenceByInverse (atC w (a * b)) _ = (actionNormalisingFactor a : ℂ) • congruenceByInverse (atC w a) ((actionNormalisingFactor b : ℂ) • congruenceByInverse (atC w b) _)
    rw [actionNormalisingFactor_mul, ArithmeticGroupCohomology.atC_mul, congruenceByInverse_mul]
    simp only [congruenceByInverse, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Complex.ofReal_mul])
theorem posDefHermitianCell_smul_val {N : ℕ} (γ : GLq E N) (Q : PosDefHermitianCell E N) (w : AutomorphicRepresentationsGL.CP E) :
    (γ • Q).1 w = (actionNormalisingFactor γ : ℂ) • congruenceByInverse (atC w γ) (Q.1 w) := rfl
def normalizedHeightGL {N : ℕ} (Q : PosDefHermitianCell E N) (g : GLa E N) (v : Fin N → E) : ℝ := archimedeanHeight Q.1 v * finiteLatticeHeight g v * detF g ^ (N : ℝ)⁻¹
section unit
variable [Rank]
variable (E) in
def MajorantCell : Type := {Q : AutomorphicRepresentationsGL.CP E → Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ //
  ∀ w, (Q w).PosDef ∧ Q w * UnitaryLift.EvenFormMatrix Rank.r ℂ * Q w = UnitaryLift.EvenFormMatrix Rank.r ℂ}
instance : TopologicalSpace (MajorantCell E) := instTopologicalSpaceSubtype
theorem complex_component_rational_unitary (w : AutomorphicRepresentationsGL.CP E) (γ : UUq E) :
    (atC w γ.1).val * UnitaryLift.EvenFormMatrix Rank.r ℂ * (atC w γ.1).valᴴ = UnitaryLift.EvenFormMatrix Rank.r ℂ := by
  have h : UnitaryLift.mat γ * UnitaryLift.EvenFormMatrix Rank.r E * (UnitaryLift.mat γ)ᴴ = UnitaryLift.EvenFormMatrix Rank.r E := γ.2
  have hc : ((UnitaryLift.mat γ)ᴴ).map (AutomorphicRepresentationsGL.coE w) = ((UnitaryLift.mat γ).map (AutomorphicRepresentationsGL.coE w))ᴴ := by
    ext i j
    simp [conjTranspose_apply, ArithmeticGroupCohomology.CMEmbeddingDeterminant.coE_star]
  have := congrArg (fun M => M.map (AutomorphicRepresentationsGL.coE w)) h
  simp only [Matrix.map_mul, UnitaryLift.evenFormMatrix_map, hc] at this
  exact this
instance actU : MulAction (UUq E) (MajorantCell E) where
  smul γ Q := ⟨fun w => congruenceByInverse (atC w γ.1) (Q.1 w), fun w => ⟨ArithmeticGroupCohomology.CMEmbeddingDeterminant.posDef_conj (Q.2 w).1 _, by
    obtain ⟨h1, h2⟩ := ArithmeticGroupCohomology.CMEmbeddingDeterminant.inv_unitary UnitaryLift.evenFormMatrix_mul_self _ (complex_component_rational_unitary w γ)
    calc _ = ((atC w γ.1)⁻¹).valᴴ * (Q.1 w * (((atC w γ.1)⁻¹).val * UnitaryLift.EvenFormMatrix Rank.r ℂ * ((atC w γ.1)⁻¹).valᴴ) * Q.1 w) *
        ((atC w γ.1)⁻¹).val := by simp only [congruenceByInverse, Matrix.mul_assoc]
      _ = _ := by rw [h1, (Q.2 w).2, h2]⟩⟩
  one_smul Q := Subtype.ext (funext fun w => by
    show congruenceByInverse (atC w (1 : UUq E).1) _ = _
    rw [show (1 : UUq E).1 = 1 from rfl, ArithmeticGroupCohomology.atC_one, congruenceByInverse_one])
  mul_smul a b Q := Subtype.ext (funext fun w => by
    show congruenceByInverse (atC w (a * b).1) _ = congruenceByInverse (atC w a.1) (congruenceByInverse (atC w b.1) _)
    rw [show (a * b).1 = a.1 * b.1 from rfl, ArithmeticGroupCohomology.atC_mul, congruenceByInverse_mul])
theorem majorantCell_smul_val (γ : UUq E) (Q : MajorantCell E) (w : AutomorphicRepresentationsGL.CP E) : (γ • Q).1 w = congruenceByInverse (atC w γ.1) (Q.1 w) := rfl
end unit
def HtAll : Prop := ∀ (E ι : Type) [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι],
  (∀ (Q : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ) (v : ι → E), (∀ w, (Q w).PosDef) → v ≠ 0 → 0 < archimedeanHeight Q v) ∧
  (∀ (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (v : ι → E), v ≠ 0 → 0 < finiteLatticeHeight g v) ∧
  (∀ (Q : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ) (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (v : ι → E) (c : E), c ≠ 0 →
    archimedeanHeight Q (c • v) * finiteLatticeHeight g (c • v) = archimedeanHeight Q v * finiteLatticeHeight g v) ∧
  (∀ (g k : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (v : ι → E), k ∈ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w ι) → finiteLatticeHeight (g * k) v = finiteLatticeHeight g v ∧ detF k = 1) ∧
  (∀ h : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E), ∃ c : ℝ, 0 < c ∧ ∀ (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (v : ι → E), finiteLatticeHeight (g * h) v ≤ c * finiteLatticeHeight g v) ∧
  (∀ v : ι → E, Continuous fun Q : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ => archimedeanHeight Q v) ∧
  (∀ g h : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E), 0 < detF g ∧ detF (g * h) = detF g * detF h) ∧
  (∀ γ : GL ι E, detF (rationalToFiniteAdelic γ) * archimedeanDetNormSq γ = 1) ∧
  ∀ (γ : GL ι E) (Q : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ) (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (v : ι → E),
    archimedeanHeight (fun w => congruenceByInverse (atC w γ) (Q w)) (γ.val *ᵥ v) = archimedeanHeight Q v ∧ finiteLatticeHeight (rationalToFiniteAdelic γ * g) (γ.val *ᵥ v) = finiteLatticeHeight g v
def NorthcottProperty : Prop := ∀ (E ι : Type) [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι] (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
  (C : Set (AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ)) (B : ℝ), IsCompact C → (∀ Q ∈ C, ∀ w, (Q w).PosDef) →
  {ℓ : Projectivization E (ι → E) | ∃ Q ∈ C, archimedeanHeight Q ℓ.rep * finiteLatticeHeight g ℓ.rep < B}.Finite
def PropAll : Prop := ∀ (E ι : Type) [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  (C C' : Set (AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ)) (g g' : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)), IsCompact C → IsCompact C' →
  (∀ Q ∈ C, ∀ w, (Q w).PosDef) → (∀ Q ∈ C', ∀ w, (Q w).PosDef) →
  {γ : GL ι E | (∃ Q ∈ C, (fun w => congruenceByInverse (atC w γ) (Q w)) ∈ C') ∧
    g'⁻¹ * (rationalToFiniteAdelic γ * g) ∈ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w ι)}.Finite
def CntAll : Prop := (∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (K : Subgroup (GLa E N)), IsGeneralLinearLevel K →
    Countable (GLa E N ⧸ K)) ∧
  ∀ [Rank] (E : Type) [Field E] [NumberField E] [IsCMField E] (K : Subgroup (UUa E)), IsUnitaryLevel K → Countable (UUa E ⧸ K)
def GeneralLinearCellProperty : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ), 0 < N →
  Nonempty (PosDefHermitianCell E N ≃ₜ (Fin (Fintype.card (AutomorphicRepresentationsGL.CP E) * N ^ 2 - 1) → ℝ))
def OrientationGeneralLinear : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ), ContinuousConstSMul (GLq E N) (PosDefHermitianCell E N) ∧
  ∀ m : ℕ, 0 < m → ∀ γ : GLq E N, ∃ h ∈ Subgroup.closure (Set.range fun h : PosDefHermitianCell E N ≃ₜ PosDefHermitianCell E N => h ^ m),
    ∀ x, h x = γ • x
def SmallG : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (Q : PosDefHermitianCell E N) (g : GLa E N), 0 < N →
  Submodule.span E {v : Fin N → E | normalizedHeightGL Q g v < 1} ≠ ⊤
def GeneralLinearConvexity : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), ∃ (r : ℕ) (φ : PosDefHermitianCell E (n + 1) → Fin r → ℝ),
  Topology.IsEmbedding φ ∧ ∀ c : ℝ, 0 < c →
    (∀ x : Fin (n + 1) → E, x (Fin.last n) = 0 → Convex ℝ (φ '' {Q | archimedeanHeight Q.1 x < c})) ∧
    ∀ s : Finset (Fin (n + 1) → E), (∀ x ∈ s, x (Fin.last n) = 0) → ∃ Q : PosDefHermitianCell E (n + 1), ∀ x ∈ s, archimedeanHeight Q.1 x < c
def GeneralLinearCoreCompactness : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (K : Subgroup (GLa E N)), 0 < N → IsGeneralLinearLevel K →
  ∀ ε : ℝ, 0 < ε → ∃ C : Set (PosDefHermitianCell E N), IsCompact C ∧ ∃ s : Finset (GLa E N), ∀ (g : GLa E N) (x : PosDefHermitianCell E N),
    (∀ v, v ≠ 0 → ε ≤ normalizedHeightGL x g v) → ∃ γ : GLq E N, γ • x ∈ C ∧ ∃ y ∈ s, y⁻¹ * (rationalToAdelicGL₅ E N γ * g) ∈ K
def UnitaryCellProperty : Prop := ∀ [Rank] (E : Type) [Field E] [NumberField E] [IsCMField E],
  Nonempty (MajorantCell E ≃ₜ (Fin (2 * Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E)) → ℝ))
def OrientationUnitary : Prop := ∀ [Rank] (E : Type) [Field E] [NumberField E] [IsCMField E], ContinuousConstSMul (UUq E) (MajorantCell E) ∧
  ∀ m : ℕ, 0 < m → ∀ γ : UUq E, ∃ h ∈ Subgroup.closure (Set.range fun h : MajorantCell E ≃ₜ MajorantCell E => h ^ m), ∀ x, h x = γ • x
def SmallU : Prop := ∀ [Rank] (E : Type) [Field E] [NumberField E] [IsCMField E],
  (∀ (Q : MajorantCell E) (g : UUa E) (v v' : UnitaryLift.EvenUnitaryIndex Rank.r → E), archimedeanHeight Q.1 v * finiteLatticeHeight g.1 v < 1 → archimedeanHeight Q.1 v' * finiteLatticeHeight g.1 v' < 1 →
    standardHermitianForm v v' = 0) ∧
  ∀ W : Submodule E (UnitaryLift.EvenUnitaryIndex Rank.r → E), (∀ v ∈ W, ∀ v' ∈ W, standardHermitianForm v v' = 0) →
    ∃ γ : UUq E, ∀ v ∈ W, ∀ i, (UnitaryLift.mat γ *ᵥ v) (Sum.inr i) = 0
def UnitaryConvexity : Prop := ∀ [Rank] (E : Type) [Field E] [NumberField E] [IsCMField E], ∃ (r : ℕ) (φ : MajorantCell E → Fin r → ℝ),
  Topology.IsEmbedding φ ∧ ∀ c : ℝ, 0 < c →
    (∀ x : Fin Rank.r → E, Convex ℝ (φ '' {Q | archimedeanHeight Q.1 (Sum.elim x (0 : Fin Rank.r → E)) < c})) ∧
    ∀ s : Finset (Fin Rank.r → E), ∃ Q : MajorantCell E, ∀ x ∈ s, archimedeanHeight Q.1 (Sum.elim x (0 : Fin Rank.r → E)) < c
def UnitaryCoreCompactness : Prop := ∀ [Rank] (E : Type) [Field E] [NumberField E] [IsCMField E] (K : Subgroup (UUa E)), UnitaryLift.Unr E →
  IsUnitaryLevel K → ∀ ε : ℝ, 0 < ε → ∃ C : Set (MajorantCell E), IsCompact C ∧ ∃ s : Finset (UUa E), ∀ (g : UUa E) (x : MajorantCell E),
    (∀ v, v ≠ 0 → ε ≤ archimedeanHeight x.1 v * finiteLatticeHeight g.1 v) → ∃ γ : UUq E, γ • x ∈ C ∧ ∃ y ∈ s, y⁻¹ * (rationalToAdelicUnitary₂ E γ * g) ∈ K
end UnitaryCusps.UnitarySymmetricSpace₂
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa localComponentGL prodGL IsLev)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent unitaryProductLevel₂ reindexGL₃ ix4)
open IntegralDuality (IsGeneralLinearLevel IsUnitaryLevel)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.UnitarySymmetricSpace₂
namespace RationalHeightInvariance

theorem cnt_open {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace.SeparableSpace G] (H : Subgroup G) (ho : IsOpen (H : Set G)) : Countable (G ⧸ H) := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun q : G ⧸ H => {g : G | (g : G ⧸ H) = q}) ?_ ?_ ?_
  · intro a b hab
    exact Set.disjoint_left.2 fun g ha hb => hab (ha.symm.trans hb)
  · intro q
    have e : {g : G | (g : G ⧸ H) = q} = (fun g => g⁻¹ * q.out) ⁻¹' (H : Set G) := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe]
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      exact QuotientGroup.eq
    rw [e]; exact ho.preimage (continuous_inv.mul continuous_const)
  · intro q; exact ⟨q.out, QuotientGroup.out_eq' q⟩

theorem cnt_prod {G P : Type} [Group G] [Countable P] {H : P → Type} [∀ u, Group (H u)]
    (c : ∀ u, G →* H u) (J : ∀ u, Subgroup (H u)) [∀ u, Countable (H u ⧸ J u)]
    (hf : ∀ g, {u | c u g ∉ J u}.Finite) (K : Subgroup G) (hK : ⨅ u, (J u).comap (c u) ≤ K) :
    Countable (G ⧸ K) := by
  classical
  let F : G → Set (Σ u, H u ⧸ J u) := fun g => {x | c x.1 g ∉ J x.1 ∧ x.2 = (c x.1 g : H x.1 ⧸ J x.1)}
  have hF : ∀ g, (F g).Finite := fun g => ((hf g).image fun u => (⟨u, (c u g : H u ⧸ J u)⟩ : Σ u, H u ⧸ J u)).subset (by
    rintro ⟨u, q⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    exact ⟨u, h1, by rw [h2]⟩)
  have key : ∀ g h, F g = F h → g⁻¹ * h ∈ K := by
    intro g h e
    refine hK (Subgroup.mem_iInf.2 fun u => ?_)
    rw [Subgroup.mem_comap, map_mul, map_inv, ← QuotientGroup.eq]
    by_contra hne
    by_cases hg : c u g ∈ J u
    · have hh : c u h ∉ J u := fun hh => hne (QuotientGroup.eq.2 ((J u).mul_mem ((J u).inv_mem hg) hh))
      have : (⟨u, (c u h : H u ⧸ J u)⟩ : Σ u, H u ⧸ J u) ∈ F h := ⟨hh, rfl⟩
      rw [← e] at this
      exact this.1 hg
    · have : (⟨u, (c u g : H u ⧸ J u)⟩ : Σ u, H u ⧸ J u) ∈ F g := ⟨hg, rfl⟩
      rw [e] at this
      exact hne this.2
  let f : Finset (Σ u, H u ⧸ J u) → G ⧸ K := fun s =>
    if h : ∃ g, (hF g).toFinset = s then ((Classical.choose h : G) : G ⧸ K) else ((1 : G) : G ⧸ K)
  refine Function.Surjective.countable (f := f) fun q => ⟨(hF q.out).toFinset, ?_⟩
  have h : ∃ g, (hF g).toFinset = (hF q.out).toFinset := ⟨q.out, rfl⟩
  simp only [f, dif_pos h]
  have e := Classical.choose_spec h
  rw [Set.Finite.toFinset_inj] at e
  conv_rhs => rw [← QuotientGroup.out_eq' q]
  exact QuotientGroup.eq.2 (key _ _ e)

section cm
variable {E : Type} [Field E] [NumberField E]

theorem finite_setOf_component_not_integral {ι : Type} [Fintype ι] [DecidableEq ι] (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    {u : Pl E | localComponentGL u g ∉ SymplecticTransfer.IntegralGLSubgroup u ι}.Finite := by
  refine Filter.eventually_cofinite.1 ?_
  have h1 := Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ArithmeticGroupCohomology.LatticeHeightProductFormula.int_ae (E := E) (g.val i j)
  have h2 := Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
    ArithmeticGroupCohomology.LatticeHeightProductFormula.int_ae (E := E) ((g⁻¹).val i j)
  filter_upwards [h1, h2] with u a b
  rw [SymplecticTransfer.mem_integralGLSubgroup]
  refine ⟨fun i j => a i j, fun i j => ?_⟩
  rw [← map_inv]; exact b i j

theorem ae_lev {ι : Type} [Fintype ι] [DecidableEq ι] {J : ∀ w : Pl E, Subgroup (GL ι (Fv E w))} (hJ : IsLev J)
    (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : {u : Pl E | localComponentGL u g ∉ J u}.Finite := by
  refine (hJ.2.union (finite_setOf_component_not_integral g)).subset fun u hu => ?_
  by_cases e : J u = SymplecticTransfer.IntegralGLSubgroup u ι
  · right; show localComponentGL u g ∉ SymplecticTransfer.IntegralGLSubgroup u ι; rw [← e]; exact hu
  · left; exact e

theorem cnt_loc {ι : Type} [Fintype ι] [DecidableEq ι] {J : ∀ w : Pl E, Subgroup (GL ι (Fv E w))} (hJ : IsLev J)
    (u : Pl E) : Countable (GL ι (Fv E u) ⧸ J u) := cnt_open (J u) (hJ.1 u).1

theorem countable_adelicGL_quotient_level (N : ℕ) (K : Subgroup (GLa E N)) (hK : IsGeneralLinearLevel K) : Countable (GLa E N ⧸ K) := by
  obtain ⟨J, hJ, hle⟩ := hK.2
  have := cnt_loc hJ
  exact cnt_prod (fun u => localComponentGL u) J (ae_lev hJ) K hle

variable [IsCMField E] [Rank]

theorem countable_unitary_quotient (K : Subgroup (UUa E)) (hK : IsUnitaryLevel K) : Countable (UUa E ⧸ K) := by
  obtain ⟨J, hJ, hle⟩ := hK.2
  have := cnt_loc hJ
  refine cnt_prod (fun u => unitaryLocalComponent u) J (fun g => ?_) K hle
  refine (hJ.2.union (finite_setOf_component_not_integral g.1)).subset fun u hu => ?_
  by_cases e : J u = SymplecticTransfer.IntegralGLSubgroup u (Fin (2 * Rank.r))
  · right
    intro hk
    apply hu
    show unitaryLocalComponent u g ∈ J u
    rw [e, SymplecticTransfer.mem_integralGLSubgroup]
    rw [SymplecticTransfer.mem_integralGLSubgroup] at hk
    refine ⟨fun i j => hk.1 _ _, fun i j => ?_⟩
    have : (unitaryLocalComponent u g)⁻¹ = reindexGL₃ (localComponentGL u g.1)⁻¹ := by rw [map_inv]; rfl
    rw [this]
    exact hk.2 _ _
  · left; exact e
end cm
end RationalHeightInvariance
end UnitaryCusps.UnitarySymmetricSpace₂
end
end
section
open NumberField Matrix
open scoped ComplexOrder
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (absF finiteLatticeHeight prodGL atC)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.UnitarySymmetricSpace₂
namespace RationalHeightInvariance
open ArithmeticGroupCohomology.LatticeHeightProductFormula (matrixQuadraticForm matrixQuadraticForm_pos matrixQuadraticForm_smul vectorAtComplexPlace vectorAtComplexPlace_ne_zero vectorAtComplexPlace_smul continuous_matrixQuadraticForm)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem archimedeanHeight_eq (Q : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ) (v : ι → E) : archimedeanHeight Q v = ∏ w, matrixQuadraticForm (Q w) (vectorAtComplexPlace w v) := rfl

theorem archimedeanHeight_pos {Q : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ} (hQ : ∀ w, (Q w).PosDef) {v : ι → E} (hv : v ≠ 0) :
    0 < archimedeanHeight Q v :=
  Finset.prod_pos fun w _ => matrixQuadraticForm_pos (hQ w) (vectorAtComplexPlace_ne_zero w hv)

theorem archimedeanHeight_smul (Q : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ) (v : ι → E) (c : E) :
    archimedeanHeight Q (c • v) = (∏ w, ‖AutomorphicRepresentationsGL.coE w c‖ ^ 2) * archimedeanHeight Q v := by
  rw [archimedeanHeight_eq, archimedeanHeight_eq, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun w _ => by rw [vectorAtComplexPlace_smul, matrixQuadraticForm_smul]

theorem ht_smul (Q : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ) (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (v : ι → E) {c : E} (hc : c ≠ 0) :
    archimedeanHeight Q (c • v) * finiteLatticeHeight g (c • v) = archimedeanHeight Q v * finiteLatticeHeight g v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rw [archimedeanHeight_smul, ArithmeticGroupCohomology.LatticeHeightProductFormula.finiteLatticeHeight_smul _ hv hc]
  have e := ArithmeticGroupCohomology.LatticeHeightProductFormula.fin_of_ne hc
  calc _ = ((∏ᶠ u : Pl E, ‖algebraMap E (Fv E u) c‖) * ∏ w, ‖AutomorphicRepresentationsGL.coE w c‖ ^ 2) * (archimedeanHeight Q v * finiteLatticeHeight g v) := by
        ring
    _ = _ := by rw [e, one_mul]

theorem finiteHeight_mul_integral (g k : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (hk : k ∈ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w ι)) (v : ι → E) :
    finiteLatticeHeight (g * k) v = finiteLatticeHeight g v := by
  refine ArithmeticGroupCohomology.LatticeHeightProductFormula.finiteLatticeHeight_mul_inv g k (fun u y => ?_) v
  have h := Subgroup.mem_iInf.1 hk u
  rw [Subgroup.mem_comap] at h
  have h' := (SymplecticTransfer.IntegralGLSubgroup u ι).inv_mem h
  rw [← map_inv] at h'
  exact ArithmeticGroupCohomology.LatticeHeightProductFormula.finitePlaceMaxNorm_mulVec_of_integral h' y

theorem archimedeanHeight_cont (v : ι → E) : Continuous fun Q : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ => archimedeanHeight Q v :=
  continuous_finsetProd _ fun w _ => continuous_matrixQuadraticForm (continuous_apply w) _

theorem det_unit (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : g.val.det * (g⁻¹).val.det = 1 := by
  rw [← det_mul, Units.mul_inv, det_one]

theorem finite_det_norm_pos (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : 0 < detF g := by
  have hfin := ArithmeticGroupCohomology.HeightRationalInvariance.finite_mulSupport_absF _ _ (det_unit g)
  unfold detF
  rw [finprod_eq_prod _ hfin]
  refine Finset.prod_pos fun u _ => ?_
  rw [ArithmeticGroupCohomology.HeightRationalInvariance.coe_absF_eq_norm, norm_pos_iff]
  intro h0
  have := congrArg (AutomorphicRepresentationsGL.ev u) (det_unit g)
  rw [map_mul, h0, zero_mul, map_one] at this
  exact zero_ne_one this

theorem finite_det_norm_mul (g h : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : detF (g * h) = detF g * detF h := by
  unfold detF
  rw [Units.val_mul, det_mul]
  exact ArithmeticGroupCohomology.HeightRationalInvariance.finprod_absF_mul _ _ _ _ (det_unit g) (det_unit h)

theorem finite_det_norm_eq_one_of_integral {k : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (hk : k ∈ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w ι)) : detF k = 1 := by
  unfold detF
  have h : ∀ u : Pl E, (absF u (AutomorphicRepresentationsGL.ev u k.val.det) : ℝ) = 1 := fun u => by
    have hu := Subgroup.mem_iInf.1 hk u
    rw [Subgroup.mem_comap] at hu
    have e : (ArithmeticGroupCohomology.localComponentGL u k).val.det = AutomorphicRepresentationsGL.ev u k.val.det := (RingHom.map_det (AutomorphicRepresentationsGL.ev u) k.val).symm
    rw [ArithmeticGroupCohomology.HeightRationalInvariance.coe_absF_eq_norm, ← e]
    exact SymplecticTransfer.norm_det_integralGLSubgroup hu
  rw [finprod_congr h, finprod_one]

theorem finite_det_norm_mul_archimedeanDetNormSq (γ : GL ι E) : detF (rationalToFiniteAdelic γ) * archimedeanDetNormSq γ = 1 := by
  have hd : γ.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)).ne_zero
  have key := ArithmeticGroupCohomology.prodF E _ hd
  have e1 : ∀ u : Pl E, AutomorphicRepresentationsGL.ev u (rationalToFiniteAdelic γ).val.det = algebraMap E (Fv E u) γ.val.det := fun u => by
    rw [show (rationalToFiniteAdelic γ).val.det = algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) γ.val.det from (RingHom.map_det _ _).symm]
    rfl
  have e2 : ∀ w : AutomorphicRepresentationsGL.CP E, (atC w γ).val.det = AutomorphicRepresentationsGL.coE w γ.val.det := fun w => (RingHom.map_det (AutomorphicRepresentationsGL.coE w) γ.val).symm
  unfold detF archimedeanDetNormSq
  simp only [e1, e2]
  exact key

theorem archimedeanHeight_rat (γ : GL ι E) (Q : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ) (v : ι → E) :
    archimedeanHeight (fun w => congruenceByInverse (atC w γ) (Q w)) (γ.val *ᵥ v) = archimedeanHeight Q v := by
  unfold archimedeanHeight
  refine Finset.prod_congr rfl fun w _ => ?_
  dsimp only [congruenceByInverse]
  rw [ArithmeticGroupCohomology.HeightRationalInvariance.coE_mulVec]
  have : γ.val.map (AutomorphicRepresentationsGL.coE w) = (atC w γ).val := rfl
  rw [this, ArithmeticGroupCohomology.HeightRationalInvariance.quad_conj]

theorem finiteLatticeHeight_rat (γ : GL ι E) (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (v : ι → E) : finiteLatticeHeight (rationalToFiniteAdelic γ * g) (γ.val *ᵥ v) = finiteLatticeHeight g v :=
  ArithmeticGroupCohomology.HeightRationalInvariance.finiteLatticeHeight_rat γ g v

end RationalHeightInvariance
end UnitaryCusps.UnitarySymmetricSpace₂
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.UnitarySymmetricSpace₂

theorem htAll : HtAll := by
  intro E ι _ _ _ _ _
  exact ⟨fun Q v hQ hv => RationalHeightInvariance.archimedeanHeight_pos hQ hv, fun g v hv => ArithmeticGroupCohomology.LatticeHeightProductFormula.finiteLatticeHeight_pos g hv,
    fun Q g v c hc => RationalHeightInvariance.ht_smul Q g v hc, fun g k v hk => ⟨RationalHeightInvariance.finiteHeight_mul_integral g k hk v, RationalHeightInvariance.finite_det_norm_eq_one_of_integral hk⟩,
    fun h => ArithmeticGroupCohomology.LatticeHeightProductFormula.finiteLatticeHeight_shift h, fun v => RationalHeightInvariance.archimedeanHeight_cont v,
    fun g h => ⟨RationalHeightInvariance.finite_det_norm_pos g, RationalHeightInvariance.finite_det_norm_mul g h⟩, fun γ => RationalHeightInvariance.finite_det_norm_mul_archimedeanDetNormSq γ,
    fun γ Q g v => ⟨RationalHeightInvariance.archimedeanHeight_rat γ Q v, RationalHeightInvariance.finiteLatticeHeight_rat γ g v⟩⟩

theorem cntAll : CntAll :=
  ⟨fun _ _ _ _ N K hK => RationalHeightInvariance.countable_adelicGL_quotient_level N K hK, fun _ _ _ _ K hK => RationalHeightInvariance.countable_unitary_quotient K hK⟩

end UnitaryCusps.UnitarySymmetricSpace₂
end
end
section
open NumberField Matrix Function
open scoped ComplexOrder
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (prodGL atC absF finiteLatticeHeight)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.UnitarySymmetricSpace₂.NorthcottLocalFiniteness
open ArithmeticGroupCohomology.HeightQuadraticForm ArithmeticGroupCohomology.HeightProductBounds
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem int_of_prod {k : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (hk : k ∈ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w ι)) (u : Pl E) (a b : ι) :
    ‖AutomorphicRepresentationsGL.ev u (k.val a b)‖ ≤ 1 := by
  have h1 : ArithmeticGroupCohomology.localComponentGL u k ∈ SymplecticTransfer.IntegralGLSubgroup u ι := Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 hk u)
  exact (SymplecticTransfer.mem_integralGLSubgroup.1 h1).1 a b

theorem northcott_lines_of_height_properties (hH : HtAll) (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (C : Set (AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ)) (B : ℝ) (hC : IsCompact C)
    (hpd : ∀ Q ∈ C, ∀ w, (Q w).PosDef) :
    {ℓ : Projectivization E (ι → E) | ∃ Q ∈ C, archimedeanHeight Q ℓ.rep * finiteLatticeHeight g ℓ.rep < B}.Finite := by
  obtain ⟨hposA, -, hscal, -, hshift, -⟩ := hH E ι
  obtain ⟨c0, hc0, hcb⟩ := hshift g⁻¹
  obtain ⟨δ, hδ, -, hb⟩ := exists_coercive_family_of_isCompact_posDef C hC hpd
  refine ((vec_fin (κ := ι) (1 + c0 * B / δ ^ Fintype.card (AutomorphicRepresentationsGL.CP E))).preimage
    (f := fun ℓ : Projectivization E (ι → E) => normalizeCoordinate ℓ.rep) fun ℓ _ ℓ' _ h => ?_).subset ?_
  · obtain ⟨c, hc, e⟩ := exists_eq_smul_of_nrmz_eq _ _ ℓ.rep_nonzero ℓ'.rep_nonzero h
    rw [← Projectivization.mk_rep ℓ, ← Projectivization.mk_rep ℓ', Projectivization.mk_eq_mk_iff']
    exact ⟨c, e.symm⟩
  rintro ℓ ⟨Q, hQ, hlt⟩
  obtain ⟨i0, h0, c, hc, hv⟩ := exists_nrmz_eq_one_and_eq_smul ℓ.rep ℓ.rep_nonzero
  have hv0 : normalizeCoordinate ℓ.rep ≠ 0 := fun h => by rw [h] at h0; exact zero_ne_one h0
  have e1 : archimedeanHeight Q (normalizeCoordinate ℓ.rep) * finiteLatticeHeight g (normalizeCoordinate ℓ.rep) = archimedeanHeight Q ℓ.rep * finiteLatticeHeight g ℓ.rep := by
    rw [hv]; exact hscal Q g _ c hc
  have hF : finiteLatticeHeight (1 : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (normalizeCoordinate ℓ.rep) ≤ c0 * finiteLatticeHeight g (normalizeCoordinate ℓ.rep) := by
    have := hcb g (normalizeCoordinate ℓ.rep); rwa [mul_inv_cancel] at this
  have hA := hposA Q (normalizeCoordinate ℓ.rep) (hpd Q hQ) hv0
  have key : archimedeanHeight Q (normalizeCoordinate ℓ.rep) * finiteLatticeHeight (1 : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (normalizeCoordinate ℓ.rep) < c0 * B := by
    calc _ ≤ archimedeanHeight Q (normalizeCoordinate ℓ.rep) * (c0 * finiteLatticeHeight g (normalizeCoordinate ℓ.rep)) := mul_le_mul_of_nonneg_left hF hA.le
      _ = c0 * (archimedeanHeight Q (normalizeCoordinate ℓ.rep) * finiteLatticeHeight g (normalizeCoordinate ℓ.rep)) := by ring
      _ < c0 * B := mul_lt_mul_of_pos_left (e1 ▸ hlt) hc0
  exact ⟨i0, h0, core (normalizeCoordinate ℓ.rep) i0 h0 Q δ hδ (fun w z => hb Q hQ w z) (c0 * B) key⟩

theorem arch_G (C C' : Set (AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ)) (hC : IsCompact C) (hC' : IsCompact C')
    (hpd' : ∀ Q ∈ C', ∀ w, (Q w).PosDef) : ∃ B : ℝ, ∀ γ : GL ι E,
    (∃ Q ∈ C, (fun w => congruenceByInverse (atC w γ) (Q w)) ∈ C') → ∀ w i j, ‖AutomorphicRepresentationsGL.coE w (γ.val i j)‖ ≤ B := by
  obtain ⟨δ, hδ, -, hb⟩ := exists_coercive_family_of_isCompact_posDef C' hC' hpd'
  obtain ⟨M, -, hM⟩ := diag_bd (E := E) (fun Q : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ => Q) continuous_id C hC
  refine ⟨max 1 (M / δ), fun γ ⟨Q, hQ, hγQ⟩ w i j => ?_⟩
  have h1 := entry_sq_le (atC w γ) (Q w) 1 δ (fun z => by
    rw [Complex.ofReal_one, one_smul]; exact hb _ hγQ w z) hδ.le i j
  have e : (atC w γ).val i j = AutomorphicRepresentationsGL.coE w (γ.val i j) := rfl
  rw [e] at h1
  refine le_of_sq_le ?_ (norm_nonneg _)
  rw [le_div_iff₀ hδ]
  nlinarith [hM Q hQ w j]

theorem prop_of (C C' : Set (AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ)) (g g' : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (hC : IsCompact C)
    (hC' : IsCompact C') (hpd' : ∀ Q ∈ C', ∀ w, (Q w).PosDef) :
    {γ : GL ι E | (∃ Q ∈ C, (fun w => congruenceByInverse (atC w γ) (Q w)) ∈ C') ∧
      g'⁻¹ * (rationalToFiniteAdelic γ * g) ∈ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w ι)}.Finite := by
  obtain ⟨Ba, hBa⟩ := arch_G C C' hC hC' hpd'
  obtain ⟨Bf, -, hBf⟩ := conj_bd g g'
  have hS : (Set.univ.pi fun _ : ι => Set.univ.pi fun _ : ι =>
      {x : E | (∀ u : Pl E, (absF u (algebraMap E (Fv E u) x) : ℝ) ≤ max Ba Bf) ∧
        ∀ w : AutomorphicRepresentationsGL.CP E, ‖AutomorphicRepresentationsGL.coE w x‖ ≤ max Ba Bf}).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => finite_setOf_bounded_at_all_places (max Ba Bf)
  refine (hS.preimage (f := fun γ : GL ι E => fun i j => γ.val i j) ?_).subset ?_
  · intro a _ b _ h
    exact Units.ext (Matrix.ext fun i j => congrFun (congrFun h i) j)
  · rintro γ ⟨hx, hk⟩
    refine fun i _ j _ => ⟨fun u => ?_, fun w => (hBa γ hx w i j).trans (le_max_left _ _)⟩
    rw [absF_coe_eq_norm]
    exact (hBf (rationalToFiniteAdelic γ) _ rfl (fun u a b => int_of_prod hk u a b) u i j).trans (le_max_right _ _)

end UnitaryCusps.UnitarySymmetricSpace₂.NorthcottLocalFiniteness
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.UnitarySymmetricSpace₂

theorem lfinAll (h : HtAll) : NorthcottProperty := by
  intro E ι _ _ _ _ _ g C B hC hpd
  exact NorthcottLocalFiniteness.northcott_lines_of_height_properties h g C B hC hpd

theorem propAll : PropAll := by
  intro E ι _ _ _ _ _ C C' g g' hC hC' _ hpd'
  exact NorthcottLocalFiniteness.prop_of C C' g g' hC hC' hpd'

end UnitaryCusps.UnitarySymmetricSpace₂
end
end
section
open NumberField Matrix
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.UnitarySymmetricSpace₂
namespace MajorantHeightValues
section gen
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def hermitianQuadraticValue₂ (M : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ := (star x ⬝ᵥ (M *ᵥ x)).re

theorem qv_congruenceByInverse (g : GL ι ℂ) (Q : Matrix ι ι ℂ) (y : ι → ℂ) :
    hermitianQuadraticValue₂ (congruenceByInverse g Q) y = hermitianQuadraticValue₂ Q ((g⁻¹).val *ᵥ y) := by
  unfold hermitianQuadraticValue₂ congruenceByInverse
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]

theorem qv_real_smul (c : ℝ) (Q : Matrix ι ι ℂ) (y : ι → ℂ) : hermitianQuadraticValue₂ ((c : ℂ) • Q) y = c * hermitianQuadraticValue₂ Q y := by
  unfold hermitianQuadraticValue₂
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

theorem congruenceByInverse_smul (g : GL ι ℂ) (c : ℂ) (Q : Matrix ι ι ℂ) : congruenceByInverse g (c • Q) = c • congruenceByInverse g Q := by
  simp only [congruenceByInverse, Matrix.mul_smul, Matrix.smul_mul]

theorem congruenceByInverse_one_of_unitary {k : GL ι ℂ} (hk : k.val * k.valᴴ = 1) : congruenceByInverse k 1 = 1 := by
  have hi : (k⁻¹).val = k.valᴴ := left_inv_eq_right_inv k.inv_mul hk
  rw [congruenceByInverse, hi, conjTranspose_conjTranspose, Matrix.mul_one, hk]

theorem congruenceByInverse_one_eq_diagonal (g : GL ι ℂ) (a : ι → ℂ) (hg : (g⁻¹).val = diagonal a) :
    congruenceByInverse g 1 = diagonal fun i => ((‖a i‖ ^ 2 : ℝ) : ℂ) := by
  rw [congruenceByInverse, hg, diagonal_conjTranspose, Matrix.mul_one, diagonal_mul_diagonal]
  congr 1
  funext i
  rw [Pi.star_apply, mul_comm, Complex.ofReal_pow]
  exact Complex.mul_conj' (a i)

theorem posDef_diag {f : ι → ℝ} (hf : ∀ i, 0 < f i) : (diagonal fun i => (f i : ℂ)).PosDef :=
  Matrix.posDef_diagonal_iff.2 fun i => Complex.zero_lt_real.2 (hf i)

theorem qv_diagonal_single [LinearOrder ι] (f : ι → ℝ) (i₀ : ι) : hermitianQuadraticValue₂ (diagonal fun i => (f i : ℂ)) (Pi.single i₀ 1) = f i₀ := by
  unfold hermitianQuadraticValue₂
  rw [mulVec_single_one]
  simp [dotProduct, Pi.single_apply, diagonal_apply]

end gen
section tri
variable {n : ℕ}
def UTc (g : Matrix (Fin n) (Fin n) ℂ) : Prop := ∀ i j, j ≤ i → g i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j

theorem det_eq_one_of_unitriangular {g : Matrix (Fin n) (Fin n) ℂ} (h : UTc g) : g.det = 1 := by
  rw [det_of_isUpperTriangular (fun i j (hij : j < i) => (h i j hij.le).trans (one_apply_ne hij.ne'))]
  exact Finset.prod_eq_one fun i _ => (h i i le_rfl).trans (one_apply_eq i)

theorem inv_mulVec_single_zero_of_unitriangular {g : GL (Fin (n + 1)) ℂ} (h : UTc g.val) : (g⁻¹).val *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  have h1 : g.val *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
    rw [mulVec_single_one]
    funext i
    show g.val i 0 = _
    rw [h i 0 (Fin.zero_le i)]
    simp [one_apply, Pi.single_apply]
  calc (g⁻¹).val *ᵥ Pi.single 0 1 = (g⁻¹).val *ᵥ (g.val *ᵥ Pi.single 0 1) := by rw [h1]
    _ = _ := by rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]

theorem det_congruenceByInverse_of_unitriangular {g : GL (Fin n) ℂ} (h : UTc g.val) (Q : Matrix (Fin n) (Fin n) ℂ) : (congruenceByInverse g Q).det = Q.det := by
  have := normSq_det_mul_det_congruenceByInverse g Q
  rwa [det_eq_one_of_unitriangular h, norm_one, one_pow, Complex.ofReal_one, one_mul] at this
end tri

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem posDefHermitianCell_eq {n : ℕ} (x y : PosDefHermitianCell E n) (c : ℝ) (hc : 0 < c) (h : ∀ w, x.1 w = (c : ℂ) • y.1 w) (hn : 0 < n) :
    x = y := by
  have hN : 0 < Fintype.card (AutomorphicRepresentationsGL.CP E) :=
    Fintype.card_pos_iff.2 ⟨⟨Classical.arbitrary _, NumberField.IsTotallyComplex.isComplex _⟩⟩
  have e : (∏ w, (x.1 w).det) = (c : ℂ) ^ (n * Fintype.card (AutomorphicRepresentationsGL.CP E)) * ∏ w, (y.1 w).det := by
    simp only [h, det_smul, Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, pow_mul]
  rw [x.2.2, y.2.2, mul_one, ← Complex.ofReal_pow] at e
  have e' : c ^ (n * Fintype.card (AutomorphicRepresentationsGL.CP E)) = 1 := by exact_mod_cast e.symm
  have c1 : c = 1 := (pow_eq_one_iff_of_nonneg hc.le (Nat.mul_pos hn hN).ne').1 e'
  exact Subtype.ext (funext fun w => by rw [h w, c1, Complex.ofReal_one, one_smul])
end MajorantHeightValues
end UnitaryCusps.UnitarySymmetricSpace₂
end
end
section
open NumberField Matrix
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.UnitarySymmetricSpace₂
namespace MajorantHeightValues
open LocalHarmonicAnalysis.FlathNumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem glmap_cont {A B : Type} [CommRing A] [CommRing B] [TopologicalSpace A] [TopologicalSpace B]
    {ι : Type} [Fintype ι] [DecidableEq ι] (f : A →+* B) (hf : Continuous f) :
    Continuous (GeneralLinearGroup.map f : GL ι A → GL ι B) :=
  Units.continuous_iff.2 ⟨Units.continuous_val.matrix_map hf, Units.continuous_coe_inv.matrix_map hf⟩

theorem continuous_congruenceByInverse {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι] {f : X → GL ι ℂ}
    {g : X → Matrix ι ι ℂ} (hf : Continuous f) (hg : Continuous g) : Continuous fun x => congruenceByInverse (f x) (g x) := by
  have h1 : Continuous fun x => ((f x)⁻¹).val := Units.continuous_coe_inv.comp hf
  exact (h1.matrix_conjTranspose.matrix_mul hg).matrix_mul h1

def av (d : Fin n → (AdeleRingProduct E)ˣ) (t : Fin n → ℝ) (w : AutomorphicRepresentationsGL.CP E) (i : Fin n) : ℂ :=
  eC w ((d i)⁻¹).val * (Real.exp (-t i) : ℂ)

theorem inv_torus_element_eq_diagonal (d : Fin n → (AdeleRingProduct E)ˣ) (t : Fin n → ℝ) (w : AutomorphicRepresentationsGL.CP E) :
    ((GeneralLinearGroup.map (eC w) (aT t * LocalHarmonicAnalysis.Red.dU d))⁻¹).val = diagonal (av d t w) := by
  rw [← map_inv, _root_.mul_inv_rev]
  show ((((LocalHarmonicAnalysis.Red.dU d)⁻¹).val * ((aT t)⁻¹).val).map (eC w)) = _
  show ((diagonal fun i => ((d i)⁻¹).val) * (diagonal fun i => (eA (-t i) : AdeleRingProduct E))).map (eC w) = _
  rw [diagonal_mul_diagonal, diagonal_map (map_zero _)]
  congr 1

theorem inv_torus_entry_ne_zero (d : Fin n → (AdeleRingProduct E)ˣ) (t : Fin n → ℝ) (w : AutomorphicRepresentationsGL.CP E) (i : Fin n) : av d t w i ≠ 0 :=
  mul_ne_zero (((d i)⁻¹).isUnit.map (eC w)).ne_zero (by exact_mod_cast (Real.exp_pos _).ne')

theorem continuous_inv_torus_entry (w : AutomorphicRepresentationsGL.CP E) (i : Fin n) :
    Continuous fun p : (Fin n → (AdeleRingProduct E)ˣ) × (Fin n → ℝ) => av p.1 p.2 w i := by
  unfold av
  have h1 : Continuous fun p : (Fin n → (AdeleRingProduct E)ˣ) × (Fin n → ℝ) => eC w ((p.1 i)⁻¹).val :=
    (continuous_complexComponent w).comp (Units.continuous_coe_inv.comp ((continuous_apply i).comp continuous_fst))
  have h2 : Continuous fun p : (Fin n → (AdeleRingProduct E)ˣ) × (Fin n → ℝ) => ((Real.exp (-p.2 i) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp ((continuous_apply i).comp continuous_snd).neg)
  exact h1.mul h2

theorem normSq_inv_torus_entry_shift (d : Fin n → (AdeleRingProduct E)ˣ) (t t' : Fin n → ℝ) (m : ℝ) (ht : ∀ i, t' i = t i - m) (w : AutomorphicRepresentationsGL.CP E)
    (i : Fin n) : ‖av d t' w i‖ ^ 2 = Real.exp m ^ 2 * ‖av d t w i‖ ^ 2 := by
  rw [av, av, norm_mul, norm_mul, ht, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le, neg_sub, Real.exp_sub, Real.exp_neg]
  field_simp

theorem normSq_inv_torus_entry_eq_mul_exp (d : Fin n → (AdeleRingProduct E)ˣ) (t : Fin n → ℝ) (w : AutomorphicRepresentationsGL.CP E) (i : Fin n) :
    ‖av d t w i‖ ^ 2 = ‖av d 0 w i‖ ^ 2 * Real.exp (-t i) ^ 2 := by
  rw [av, av, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le, Pi.zero_apply, neg_zero, Real.exp_zero]
  ring

def UnnormalisedForm (p : GL (Fin n) (AdeleRingProduct E) × (Fin n → (AdeleRingProduct E)ˣ) × (Fin n → ℝ)) (w : AutomorphicRepresentationsGL.CP E) : Matrix (Fin n) (Fin n) ℂ :=
  congruenceByInverse (GeneralLinearGroup.map (eC w) p.1) (diagonal fun i => ((‖av p.2.1 p.2.2 w i‖ ^ 2 : ℝ) : ℂ))

theorem unnormalisedForm_posDef (p : GL (Fin n) (AdeleRingProduct E) × (Fin n → (AdeleRingProduct E)ˣ) × (Fin n → ℝ)) (w : AutomorphicRepresentationsGL.CP E) : (UnnormalisedForm p w).PosDef :=
  ArithmeticGroupCohomology.CMEmbeddingDeterminant.posDef_conj (posDef_diag fun i => pow_pos (norm_pos_iff.2 (inv_torus_entry_ne_zero _ _ w i)) 2) _

theorem continuous_unnormalisedForm (w : AutomorphicRepresentationsGL.CP E) : Continuous fun p : GL (Fin n) (AdeleRingProduct E) × (Fin n → (AdeleRingProduct E)ˣ) × (Fin n → ℝ) => UnnormalisedForm p w :=
  continuous_congruenceByInverse ((glmap_cont _ (continuous_complexComponent w)).comp continuous_fst) (Continuous.matrix_diagonal (continuous_pi fun i =>
    Complex.continuous_ofReal.comp (((continuous_inv_torus_entry w i).comp continuous_snd).norm.pow 2)))

theorem det_real {ι : Type} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℂ} (h : Q.PosDef) :
    Q.det = ((Q.det.re : ℝ) : ℂ) ∧ 0 < Q.det.re := by
  obtain ⟨h1, h2⟩ := Complex.pos_iff.1 h.det_pos
  exact ⟨Complex.ext rfl (by rw [Complex.ofReal_im]; exact h2.symm), h1⟩
end MajorantHeightValues
end UnitaryCusps.UnitarySymmetricSpace₂
end
end
section
open NumberField Matrix
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.UnitarySymmetricSpace₂
namespace MajorantHeightValues
open LocalHarmonicAnalysis.FlathNumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

abbrev Pt (E : Type) [Field E] [NumberField E] (n : ℕ) : Type := GL (Fin n) (AdeleRingProduct E) × (Fin n → (AdeleRingProduct E)ˣ) × (Fin n → ℝ)

theorem prod_det_unnormalisedForm_pos (p : Pt E n) : 0 < ∏ w, (UnnormalisedForm p w).det.re := Finset.prod_pos fun w _ => (det_real (unnormalisedForm_posDef p w)).2

def lam (p : Pt E n) : ℝ := (∏ w, (UnnormalisedForm p w).det.re) ^ (-((n * Fintype.card (AutomorphicRepresentationsGL.CP E) : ℕ) : ℝ)⁻¹)

theorem lam_pos (p : Pt E n) : 0 < lam p := Real.rpow_pos_of_pos (prod_det_unnormalisedForm_pos p) _

theorem lam_cont : Continuous (lam (E := E) (n := n)) :=
  (continuous_finsetProd _ fun w _ => Complex.continuous_re.comp (continuous_unnormalisedForm w).matrix_det).rpow_const
    fun p => Or.inl (prod_det_unnormalisedForm_pos p).ne'

theorem card_pos : 0 < Fintype.card (AutomorphicRepresentationsGL.CP E) :=
  Fintype.card_pos_iff.2 ⟨⟨Classical.arbitrary _, NumberField.IsTotallyComplex.isComplex _⟩⟩

theorem lam_pow (p : Pt E (n + 1)) :
    lam p ^ ((n + 1) * Fintype.card (AutomorphicRepresentationsGL.CP E)) * ∏ w, (UnnormalisedForm p w).det.re = 1 := by
  have hK : (((n + 1) * Fintype.card (AutomorphicRepresentationsGL.CP E) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos n.succ_pos (card_pos (E := E))).ne'
  rw [lam, ← Real.rpow_mul_natCast (prod_det_unnormalisedForm_pos p).le, neg_mul, inv_mul_cancel₀ hK, Real.rpow_neg_one,
    inv_mul_cancel₀ (prod_det_unnormalisedForm_pos p).ne']

def Phi (p : Pt E (n + 1)) : PosDefHermitianCell E (n + 1) :=
  ⟨fun w => ((lam p : ℝ) : ℂ) • UnnormalisedForm p w, fun w => (unnormalisedForm_posDef p w).smul (Complex.zero_lt_real.2 (lam_pos p)), by
    simp only [det_smul, Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    rw [Finset.prod_congr rfl fun w _ => (det_real (unnormalisedForm_posDef p w)).1, ← Complex.ofReal_prod, ← pow_mul,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, lam_pow, Complex.ofReal_one]⟩

theorem Phi_cont : Continuous (Phi (E := E) (n := n)) :=
  continuous_induced_rng.2 (continuous_pi fun w => (Complex.continuous_ofReal.comp lam_cont).smul (continuous_unnormalisedForm w))

theorem phi_eq (x : PosDefHermitianCell E (n + 1)) (p : Pt E (n + 1)) (c : ℝ) (hc : 0 < c) (h : ∀ w, x.1 w = (c : ℂ) • UnnormalisedForm p w) :
    x = Phi p :=
  posDefHermitianCell_eq x (Phi p) (c / lam p) (div_pos hc (lam_pos p)) (fun w => by
    rw [h w]
    show _ = _ • (((lam p : ℝ) : ℂ) • UnnormalisedForm p w)
    rw [smul_smul, Complex.ofReal_div, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (lam_pos p).ne')]) n.succ_pos

theorem unnormalisedForm_shift (u : GL (Fin n) (AdeleRingProduct E)) (d : Fin n → (AdeleRingProduct E)ˣ) (t t' : Fin n → ℝ) (m : ℝ) (ht : ∀ i, t' i = t i - m)
    (w : AutomorphicRepresentationsGL.CP E) : UnnormalisedForm (u, d, t') w = ((Real.exp m ^ 2 : ℝ) : ℂ) • UnnormalisedForm (u, d, t) w := by
  unfold UnnormalisedForm
  rw [← congruenceByInverse_smul]
  congr 1
  ext i j
  simp only [diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with hij
  · subst hij
    rw [normSq_inv_torus_entry_shift d t t' m ht]
    push_cast
    ring
  · simp

theorem upperTriangular_complex_of_adelic {u : GL (Fin n) (AdeleRingProduct E)} (hu : LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL u) (w : AutomorphicRepresentationsGL.CP E) : UTc (GeneralLinearGroup.map (eC w) u).val :=
  fun i j h => by
    show eC w (u.val i j) = _
    rw [hu i j h, one_apply, one_apply]
    split_ifs <;> simp

theorem det_unnormalisedForm {u : GL (Fin n) (AdeleRingProduct E)} (hu : LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL u) (d : Fin n → (AdeleRingProduct E)ˣ) (t : Fin n → ℝ) (w : AutomorphicRepresentationsGL.CP E) :
    (UnnormalisedForm (u, d, t) w).det.re = ∏ i, ‖av d t w i‖ ^ 2 := by
  rw [UnnormalisedForm, det_congruenceByInverse_of_unitriangular (upperTriangular_complex_of_adelic hu w), det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]

theorem archimedeanHeight_e0 (Q : AutomorphicRepresentationsGL.CP E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    archimedeanHeight Q (Pi.single 0 1) = ∏ w, hermitianQuadraticValue₂ (Q w) (Pi.single 0 1) := by
  unfold archimedeanHeight hermitianQuadraticValue₂
  congr 1
  funext w
  have : (fun i => AutomorphicRepresentationsGL.coE w ((Pi.single 0 1 : Fin (n + 1) → E) i)) = Pi.single 0 1 := by
    funext i
    by_cases h : i = 0 <;> simp [h]
  rw [this]

def normalisingFactorAtZero (d : Fin (n + 1) → (AdeleRingProduct E)ˣ) : ℝ :=
  (∏ w, ∏ i, ‖av d 0 w i‖ ^ 2) ^ (-(((n + 1) * Fintype.card (AutomorphicRepresentationsGL.CP E) : ℕ) : ℝ)⁻¹)
def Psi (d : Fin (n + 1) → (AdeleRingProduct E)ˣ) : ℝ := normalisingFactorAtZero d ^ Fintype.card (AutomorphicRepresentationsGL.CP E) * ∏ w, ‖av d 0 w 0‖ ^ 2

theorem Psi_cont : Continuous (Psi (E := E) (n := n)) := by
  have h0 : ∀ (w : AutomorphicRepresentationsGL.CP E) (i : Fin (n + 1)), Continuous fun d : Fin (n + 1) → (AdeleRingProduct E)ˣ => ‖av d 0 w i‖ ^ 2 :=
    fun w i => ((continuous_inv_torus_entry w i).comp (continuous_id.prodMk continuous_const)).norm.pow 2
  have hp : ∀ d : Fin (n + 1) → (AdeleRingProduct E)ˣ, 0 < ∏ w, ∏ i, ‖av d 0 w i‖ ^ 2 := fun d =>
    Finset.prod_pos fun w _ => Finset.prod_pos fun i _ => pow_pos (norm_pos_iff.2 (inv_torus_entry_ne_zero _ _ w i)) 2
  refine (((continuous_finsetProd _ fun w _ => continuous_finsetProd _ fun i _ => h0 w i).rpow_const
    fun d => Or.inl (hp d).ne').pow _).mul (continuous_finsetProd _ fun w _ => h0 w 0)

theorem lam_eq {u : GL (Fin (n + 1)) (AdeleRingProduct E)} (hu : LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL u) (d : Fin (n + 1) → (AdeleRingProduct E)ˣ) (t : Fin (n + 1) → ℝ)
    (ht : ∑ i, t i = 0) : lam (u, d, t) = normalisingFactorAtZero d := by
  unfold lam normalisingFactorAtZero
  congr 1
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [det_unnormalisedForm hu]
  simp only [normSq_inv_torus_entry_eq_mul_exp d t w, Finset.prod_mul_distrib]
  have : ∏ i, Real.exp (-t i) ^ 2 = 1 := by
    rw [Finset.prod_pow, ← Real.exp_sum, Finset.sum_neg_distrib, ht, neg_zero, Real.exp_zero, one_pow]
  rw [this, mul_one]

theorem archimedeanHeight_Phi_single_zero {u : GL (Fin (n + 1)) (AdeleRingProduct E)} (hu : LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL u) (d : Fin (n + 1) → (AdeleRingProduct E)ˣ) (t : Fin (n + 1) → ℝ)
    (ht : ∑ i, t i = 0) :
    archimedeanHeight (Phi (u, d, t)).1 (Pi.single 0 1) = (Real.exp (-t 0) ^ 2) ^ Fintype.card (AutomorphicRepresentationsGL.CP E) * Psi d := by
  rw [archimedeanHeight_e0]
  have : ∀ w, hermitianQuadraticValue₂ ((Phi (u, d, t)).1 w) (Pi.single 0 1) = normalisingFactorAtZero d * (‖av d 0 w 0‖ ^ 2 * Real.exp (-t 0) ^ 2) := by
    intro w
    show hermitianQuadraticValue₂ (((lam (u, d, t) : ℝ) : ℂ) • UnnormalisedForm (u, d, t) w) _ = _
    rw [qv_real_smul, UnnormalisedForm, qv_congruenceByInverse, inv_mulVec_single_zero_of_unitriangular (upperTriangular_complex_of_adelic hu w), qv_diagonal_single, lam_eq hu d t ht, normSq_inv_torus_entry_eq_mul_exp]
  simp only [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Psi]
  ring
end MajorantHeightValues
end UnitaryCusps.UnitarySymmetricSpace₂
end
end
section
open NumberField Matrix
open scoped ComplexOrder
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅ prodGL atC finiteLatticeHeight)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.UnitarySymmetricSpace₂
namespace MajorantHeightValues
open LocalHarmonicAnalysis.FlathNumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem posDef_cholesky_factor {ι : Type} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℂ} (hQ : Q.PosDef) :
    ∃ h : GL ι ℂ, congruenceByInverse h 1 = Q := by
  obtain ⟨C, hC⟩ := UnitaryCusps.ComplexMatrixInequalities.exists_fact hQ.posSemidef
  have hd : C.det ≠ 0 := by
    intro h0
    have := hQ.det_pos
    rw [hC, det_mul, h0, mul_zero] at this
    exact lt_irrefl _ this
  refine ⟨(GeneralLinearGroup.mkOfDetNeZero C hd)⁻¹, ?_⟩
  rw [congruenceByInverse, inv_inv, Matrix.mul_one, hC]
  rfl

theorem complex_component_rational (χ : ArchimedeanCompletionProduct E →ₐ[ℝ] ℂ) (w : AutomorphicRepresentationsGL.CP E) (γ : GL (Fin n) E) :
    GeneralLinearGroup.map (eC w) ((adK χ).rat γ) = atC w γ := Units.ext rfl

theorem finite_part_rational (χ : ArchimedeanCompletionProduct E →ₐ[ℝ] ℂ) (γ : GL (Fin n) E) :
    pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) ((adK χ).rat γ) = rationalToAdelicGL₅ E n γ := Units.ext rfl

theorem finite_part_real_torus (t : Fin n → ℝ) : pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (aT t) = 1 := by
  refine Units.ext ?_
  ext i j
  by_cases h : i = j
  · subst h; simp [LocalHarmonicAnalysis.FlathNumberField.aT, LocalHarmonicAnalysis.Red.dU, LocalHarmonicAnalysis.FlathNumberField.eU, LocalHarmonicAnalysis.FlathNumberField.eA]
  · simp [LocalHarmonicAnalysis.FlathNumberField.aT, LocalHarmonicAnalysis.Red.dU, LocalHarmonicAnalysis.FlathNumberField.eU, LocalHarmonicAnalysis.FlathNumberField.eA, h, one_apply]

theorem complex_component_unitary_of_mem_maximalCompact {k : GL (Fin n) (AdeleRingProduct E)} (hk : k ∈ AdelicMaximalCompact₂ E (Fin n)) (w : AutomorphicRepresentationsGL.CP E) :
    (GeneralLinearGroup.map (eC w) k).val * (GeneralLinearGroup.map (eC w) k).valᴴ = 1 :=
  (mem_adelicMaximalCompact_iff.1 hk).1.2 w

def GG (h : AutomorphicRepresentationsGL.CP E → GL (Fin n) ℂ) (g : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : GL (Fin n) (AdeleRingProduct E) := jG ((fun _ => 1, h), g)
theorem complex_component_of_components (h : AutomorphicRepresentationsGL.CP E → GL (Fin n) ℂ) (g : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (w : AutomorphicRepresentationsGL.CP E) :
    GeneralLinearGroup.map (eC w) (GG h g) = h w := rfl
theorem finite_part_of_components (h : AutomorphicRepresentationsGL.CP E → GL (Fin n) ℂ) (g : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (GG h g) = g := rfl

theorem key (χ : ArchimedeanCompletionProduct E →ₐ[ℝ] ℂ) (x : PosDefHermitianCell E (n + 1)) (hh : AutomorphicRepresentationsGL.CP E → GL (Fin (n + 1)) ℂ)
    (hx : ∀ w, x.1 w = congruenceByInverse (hh w) 1) (g : GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (γ : GLq E (n + 1))
    (u : GL (Fin (n + 1)) (AdeleRingProduct E)) (t : Fin (n + 1) → ℝ) (d : Fin (n + 1) → (AdeleRingProduct E)ˣ) (k : GL (Fin (n + 1)) (AdeleRingProduct E))
    (hk : k ∈ AdelicMaximalCompact₂ E (Fin (n + 1))) (e : (adK χ).rat γ * GG hh g = u * aT t * (LocalHarmonicAnalysis.Red.dU d * k))
    (t' : Fin (n + 1) → ℝ) (m : ℝ) (ht : ∀ i, t' i = t i - m) : γ • x = Phi (u, d, t') := by
  have e' : (adK χ).rat γ * GG hh g = u * (aT t * LocalHarmonicAnalysis.Red.dU d) * k := by rw [e]; group
  refine phi_eq _ _ (actionNormalisingFactor γ * Real.exp (-m) ^ 2) (mul_pos (actionNormalisingFactor_pos γ) (pow_pos (Real.exp_pos _) 2)) fun w => ?_
  rw [posDefHermitianCell_smul_val, hx w, ← congruenceByInverse_mul, ← complex_component_rational χ w γ, ← complex_component_of_components hh g w, ← map_mul, e', map_mul, map_mul, congruenceByInverse_mul,
    congruenceByInverse_mul, congruenceByInverse_one_of_unitary (complex_component_unitary_of_mem_maximalCompact hk w), congruenceByInverse_one_eq_diagonal _ _ (inv_torus_element_eq_diagonal d t w),
    show congruenceByInverse (GeneralLinearGroup.map (eC w) u) _ = UnnormalisedForm (u, d, t) w from rfl,
    unnormalisedForm_shift u d t' t (-m) (fun i => by rw [ht]; ring), smul_smul, Complex.ofReal_mul]

theorem continuous_finite_part : Continuous (pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (ι := Fin n)) :=
  glmap_cont (RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) continuous_snd

theorem S_cpt {ω : Set (GL (Fin n) (AdeleRingProduct E))} {Es : Set (Fin n → (AdeleRingProduct E)ˣ)} (hω : IsCompact ω) (hE : IsCompact Es) :
    IsCompact ((fun p : GL (Fin n) (AdeleRingProduct E) × (Fin n → (AdeleRingProduct E)ˣ) × GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) =>
      pF p.1 * (pF (LocalHarmonicAnalysis.Red.dU p.2.1) * p.2.2)) '' (ω ×ˢ Es ×ˢ (AutomorphicRepresentationsGL.Loc.Kf E (Fin n) : Set _))) := by
  refine (hω.prod (hE.prod AutomorphicRepresentationsGL.Loc.Kf_compact)).image ?_
  have h1 : Continuous fun p : GL (Fin n) (AdeleRingProduct E) × (Fin n → (AdeleRingProduct E)ˣ) × GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) =>
      pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) p.1 := continuous_finite_part.comp continuous_fst
  have h2 : Continuous fun p : GL (Fin n) (AdeleRingProduct E) × (Fin n → (AdeleRingProduct E)ˣ) × GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) =>
      pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (LocalHarmonicAnalysis.Red.dU p.2.1) :=
    continuous_finite_part.comp (LocalHarmonicAnalysis.Red.continuous_dU.comp (continuous_fst.comp continuous_snd))
  have h3 : Continuous fun p : GL (Fin n) (AdeleRingProduct E) × (Fin n → (AdeleRingProduct E)ˣ) × GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) => p.2.2 :=
    continuous_snd.comp continuous_snd
  exact h1.mul (h2.mul h3)

theorem archimedeanHeight_smul {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℝ) (Q : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ) (v : ι → E) :
    archimedeanHeight (fun w => (c : ℂ) • Q w) v = c ^ Fintype.card (AutomorphicRepresentationsGL.CP E) * archimedeanHeight Q v := by
  unfold archimedeanHeight
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]

theorem normalizedHeightGL_inv (h : HtAll) {N : ℕ} (hN : 0 < N) (γ : GLq E N) (x : PosDefHermitianCell E N) (g : GLa E N) (v : Fin N → E) :
    normalizedHeightGL (γ • x) (rationalToAdelicGL₅ E N γ * g) (γ.val *ᵥ v) = normalizedHeightGL x g v := by
  obtain ⟨-, -, -, -, -, -, h7, h8, h9⟩ := h E (Fin N)
  have a : archimedeanHeight (γ • x).1 (γ.val *ᵥ v) = actionNormalisingFactor γ ^ Fintype.card (AutomorphicRepresentationsGL.CP E) * archimedeanHeight x.1 v := by
    rw [show (γ • x).1 = fun w => ((actionNormalisingFactor γ : ℝ) : ℂ) • congruenceByInverse (atC w γ) (x.1 w) from rfl, archimedeanHeight_smul, (h9 γ x.1 g v).1]
  have b : finiteLatticeHeight (rationalToAdelicGL₅ E N γ * g) (γ.val *ᵥ v) = finiteLatticeHeight g v := (h9 γ x.1 g v).2
  have c : detF (rationalToAdelicGL₅ E N γ * g) = detF (rationalToFiniteAdelic γ) * detF g := (h7 _ _).2
  have d1 : 0 < detF (rationalToFiniteAdelic γ) := (h7 _ 1).1
  have dg : 0 < detF g := (h7 _ 1).1
  have X : actionNormalisingFactor γ ^ Fintype.card (AutomorphicRepresentationsGL.CP E) * detF (rationalToFiniteAdelic γ) ^ (N : ℝ)⁻¹ = 1 := by
    have hX : 0 ≤ actionNormalisingFactor γ ^ Fintype.card (AutomorphicRepresentationsGL.CP E) * detF (rationalToFiniteAdelic γ) ^ (N : ℝ)⁻¹ :=
      mul_nonneg (pow_nonneg (actionNormalisingFactor_pos γ).le _) (Real.rpow_nonneg d1.le _)
    refine (pow_eq_one_iff_of_nonneg hX hN.ne').1 ?_
    rw [mul_pow, ← pow_mul, mul_comm (Fintype.card _) N, actionNormalisingFactor_pow, Real.rpow_inv_natCast_pow d1.le hN.ne', mul_comm]
    exact h8 γ
  unfold normalizedHeightGL
  rw [a, b, c, Real.mul_rpow d1.le dg.le]
  linear_combination (archimedeanHeight x.1 v * finiteLatticeHeight g v * detF g ^ (N : ℝ)⁻¹) * X

theorem s_le {ε s B Fm P F : ℝ} {N : ℕ} (hε : 0 < ε) (hN : 1 ≤ N) (hP : P ≤ B) (hB0 : 0 ≤ B) (hF0 : 0 ≤ F)
    (hF : F ≤ Fm) (h : ε ≤ Real.exp (-s) ^ N * P * F) : s ≤ max 0 (B * Fm / ε) := by
  rcases le_or_gt s 0 with hs | hs
  · exact hs.trans (le_max_left _ _)
  refine le_max_of_le_right ?_
  have X0 : 0 < Real.exp (-s) := Real.exp_pos _
  have X1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hXN : Real.exp (-s) ^ N ≤ Real.exp (-s) := pow_le_of_le_one X0.le X1 (by omega)
  have h' : ε ≤ Real.exp (-s) ^ N * (P * F) := by rw [← mul_assoc]; exact h
  have hPF : 0 ≤ P * F := by
    by_contra hc
    have hc : P * F < 0 := lt_of_not_ge hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (pow_pos X0 N).le hc.le]
  have h1 : ε ≤ Real.exp (-s) * (B * Fm) :=
    h'.trans (mul_le_mul hXN (mul_le_mul hP hF hF0 hB0) hPF X0.le)
  have h2 : Real.exp s * ε ≤ B * Fm := by
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos s).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
  have h3 := Real.add_one_le_exp s
  rw [le_div_iff₀ hε]
  nlinarith
end MajorantHeightValues
end UnitaryCusps.UnitarySymmetricSpace₂
end
end
section
open NumberField Matrix
open scoped ComplexOrder
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅ prodGL atC finiteLatticeHeight)
open IntegralDuality (IsGeneralLinearLevel)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.UnitarySymmetricSpace₂
namespace MajorantHeightValues

theorem covby_succ {n k : ℕ} (hk : k + 1 < n + 1) :
    (⟨k, by omega⟩ : Fin (n + 1)) ⋖ ⟨k + 1, hk⟩ :=
  ⟨Fin.mk_lt_mk.2 (by omega), fun c h1 h2 => by rw [Fin.lt_def] at h1 h2; simp at h1 h2; omega⟩

theorem t_bounds {n : ℕ} (t : Fin (n + 1) → ℝ) (c T0 : ℝ) (hc : 0 ≤ c) (hT : 0 ≤ T0) (h0 : t 0 ≤ T0)
    (hs : ∀ k (hk : k + 1 < n + 1), t ⟨k + 1, hk⟩ ≤ t ⟨k, by omega⟩ + c) (hsum : ∑ i, t i = 0) (i : Fin (n + 1)) :
    t i ∈ Set.Icc (-((n + 1) * (T0 + n * c))) ((n + 1) * (T0 + n * c)) := by
  have up : ∀ k (hk : k < n + 1), t ⟨k, hk⟩ ≤ T0 + k * c := by
    intro k
    induction k with
    | zero => intro hk; simpa using h0
    | succ k ih =>
      intro hk
      have := hs k hk
      have := ih (by omega)
      push_cast
      linarith
  have hU : ∀ j : Fin (n + 1), t j ≤ T0 + n * c := fun j => by
    have := up j.val j.isLt
    have hj : (j.val : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 j.isLt
    nlinarith
  have hU0 : 0 ≤ T0 + n * c := add_nonneg hT (mul_nonneg (Nat.cast_nonneg _) hc)
  have e := Finset.add_sum_erase Finset.univ t (Finset.mem_univ i)
  have s1 : ∑ j ∈ Finset.univ.erase i, t j ≤ (Finset.univ.erase i).card • (T0 + n * c) :=
    Finset.sum_le_card_nsmul _ _ _ fun j _ => hU j
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s1
  push_cast at s1
  constructor <;> nlinarith [hU i]

end MajorantHeightValues

open LocalHarmonicAnalysis.FlathNumberField MajorantHeightValues in
theorem generalLinearCoreCompactness_of_heights (h : HtAll) : GeneralLinearCoreCompactness := by
  intro E _ _ _ N K hN hK ε hε
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨hKmax, J, hJ, hJK⟩ := hK
  obtain ⟨-, h2, -, h4, -, -, h7, -, -⟩ := h E (Fin (n + 1))
  obtain ⟨χ, hχ⟩ := exists_chi (K := E) (ι := Fin (n + 1))
  let P : KD (adK χ) (Fin (n + 1)) := ⟨AdelicMaximalCompact₂ E _, isCompact_adelicMaximalCompact₂ χ, iwasawa_adelicGL, hχ⟩
  obtain ⟨ω, Es, c, hω, hE, hUT, hsieg⟩ := LocalHarmonicAnalysis.FlathNumberField.siegel P
  obtain ⟨R, hR, hc⟩ := ModularityOverCMFields.PGLTwoReductionCM.reps (MonoidHom.id _) (prodGL J) (prodGL J) (ModularityOverCMFields.PGLTwoReductionCM.prodGL_open hJ) le_rfl
    (S_cpt hω hE)
  have obj63 : (Pi.single 0 1 : Fin (n + 1) → E) ≠ 0 := fun h0 => by
    have := congrFun h0 0
    simp at this
  let F : GLa E (n + 1) → ℝ := fun r => finiteLatticeHeight r (Pi.single 0 1) * detF r ^ (((n + 1 : ℕ) : ℝ))⁻¹
  have hF0 : ∀ r, 0 ≤ F r := fun r => mul_nonneg (h2 r _ obj63).le (Real.rpow_nonneg (h7 r 1).1.le _)
  obtain ⟨B, hB⟩ := hE.exists_bound_of_continuousOn (Psi_cont (E := E) (n := n)).continuousOn
  classical
  let Fm := ∑ r ∈ hR.toFinset, F r
  let T0 := max 0 (B * Fm / ε)
  let L := (n + 1) * (T0 + n * max c 0)
  refine ⟨Phi '' (ω ×ˢ Es ×ˢ Set.pi Set.univ (fun _ => Set.Icc (-L) L)),
    (hω.prod (hE.prod (isCompact_univ_pi fun _ => isCompact_Icc))).image Phi_cont, hR.toFinset, fun g x hx => ?_⟩
  choose hh hhx using fun w => posDef_cholesky_factor (x.2.1 w)
  obtain ⟨γ, u, hu, t, d, hd, k, hk, ht, e⟩ := hsieg (GG hh g)
  set m := (∑ i, t i) / ((n : ℝ) + 1) with hm
  set t' : Fin (n + 1) → ℝ := fun i => t i - m with ht'
  have ht'0 : ∑ i, t' i = 0 := by
    rw [ht', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm]
    push_cast
    field_simp
    ring
  have hγx : γ • x = Phi (u, d, t') := key χ x hh (fun w => (hhx w).symm) g γ u t d k hk e t' m fun i => rfl
  have ef : rationalToAdelicGL₅ E (n + 1) γ * g = pF u * (pF (LocalHarmonicAnalysis.Red.dU d) * pF k) := by
    have := congrArg (pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E)) e
    rwa [map_mul, map_mul, map_mul, map_mul, finite_part_rational, finite_part_of_components, finite_part_real_torus, mul_one] at this
  obtain ⟨r, hr, k', hk', er⟩ := hc (rationalToAdelicGL₅ E (n + 1) γ * g) ⟨(u, d, pF k), ⟨hu, hd, ModularityOverCMFields.PGLTwoReductionCM.pF_mem_Kf hk⟩, ef.symm⟩
  have hk'K : k' ∈ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) := hKmax (hJK hk')
  set v := (γ⁻¹).val *ᵥ (Pi.single 0 1 : Fin (n + 1) → E) with hv'
  have hv : γ.val *ᵥ v = Pi.single 0 1 := by
    rw [hv', mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  have hv0 : v ≠ 0 := fun h0 => obj63 (by rw [← hv, h0, mulVec_zero])
  have hl := hx v hv0
  rw [← normalizedHeightGL_inv h n.succ_pos γ x g v, hv, hγx, er] at hl
  unfold normalizedHeightGL at hl
  rw [archimedeanHeight_Phi_single_zero (hUT u hu) d t' ht'0, (h4 r k' _ hk'K).1, (h7 r k').2, (h4 r k' (Pi.single 0 1) hk'K).2, mul_one] at hl
  have hPs : Psi d ≤ B := (Real.le_norm_self _).trans (hB d hd)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB d hd)
  have hFr : F r ≤ Fm := Finset.single_le_sum (fun r _ => hF0 r) (hR.mem_toFinset.2 hr)
  have hs : 2 * t' 0 ≤ T0 := s_le hε (card_pos (E := E)) hPs hB0 (hF0 r) hFr (by
    refine hl.trans_eq ?_
    rw [show Real.exp (-(2 * t' 0)) = Real.exp (-t' 0) ^ 2 by rw [sq, ← Real.exp_add]; ring_nf]
    simp only [F]
    ring)
  have hT : 0 ≤ T0 := le_max_left _ _
  have hbox := t_bounds t' (max c 0) T0 (le_max_right _ _) hT (by linarith) (fun j hj => by
    have := ht ⟨j, by omega⟩ ⟨j + 1, hj⟩ (covby_succ hj)
    simp only [ht']
    linarith [le_max_left c 0]) ht'0
  refine ⟨γ, ⟨(u, d, t'), ⟨hu, hd, fun i _ => hbox i⟩, hγx.symm⟩, r, hR.mem_toFinset.2 hr, ?_⟩
  rw [er, inv_mul_cancel_left]
  exact hJK hk'
end UnitaryCusps.UnitarySymmetricSpace₂
end
end
section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅ prodGL IsLev atC absF finiteLatticeHeight alg_star)
open IwahoriModel.VH (UUq UUa rationalToAdelicUnitary₂ unitaryProductLevel₂)
open IntegralDuality (IsGeneralLinearLevel IsUnitaryLevel)
noncomputable section
namespace UnitaryCusps
namespace SiegelSetCover
variable [Rank]
theorem majorant_form_conj_eq_inv {Q : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ} (h : Q * UnitaryLift.EvenFormMatrix Rank.r ℂ * Q = UnitaryLift.EvenFormMatrix Rank.r ℂ) :
    UnitaryLift.EvenFormMatrix Rank.r ℂ * Q * UnitaryLift.EvenFormMatrix Rank.r ℂ = Q⁻¹ := by
  have e : Q * (UnitaryLift.EvenFormMatrix Rank.r ℂ * Q * UnitaryLift.EvenFormMatrix Rank.r ℂ) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, UnitaryLift.evenFormMatrix_mul_self]
  exact (Matrix.inv_eq_right_inv e).symm
theorem exists_sqrt_majorant {Q : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ} (hQ : Q.PosDef) (h : Q * UnitaryLift.EvenFormMatrix Rank.r ℂ * Q = UnitaryLift.EvenFormMatrix Rank.r ℂ) :
    ∃ P : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ, Pᴴ = P ∧ P * P = Q ∧ P * UnitaryLift.EvenFormMatrix Rank.r ℂ * P = UnitaryLift.EvenFormMatrix Rank.r ℂ := by
  have hQ0 : 0 ≤ Q := hQ.posSemidef.nonneg
  have hP0 : 0 ≤ CFC.sqrt Q := CFC.sqrt_nonneg Q
  have hPP : CFC.sqrt Q * CFC.sqrt Q = Q := CFC.sqrt_mul_sqrt_self Q hQ0
  have hPh : (CFC.sqrt Q)ᴴ = CFC.sqrt Q := hP0.posSemidef.1
  have hQi0 : 0 ≤ Q⁻¹ := hQ.posSemidef.inv.nonneg
  have hyp287 : 0 ≤ UnitaryLift.EvenFormMatrix Rank.r ℂ * CFC.sqrt Q * UnitaryLift.EvenFormMatrix Rank.r ℂ := by
    have := hP0.posSemidef.conjTranspose_mul_mul_same (UnitaryLift.EvenFormMatrix Rank.r ℂ)
    rw [UnitaryLift.evenFormMatrix_conjTranspose] at this
    exact this.nonneg
  have e1 : CFC.sqrt Q⁻¹ = UnitaryLift.EvenFormMatrix Rank.r ℂ * CFC.sqrt Q * UnitaryLift.EvenFormMatrix Rank.r ℂ := by
    rw [CFC.sqrt_eq_iff _ _ hQi0 hyp287, ← majorant_form_conj_eq_inv h]
    conv_rhs => rw [← hPP]
    calc UnitaryLift.EvenFormMatrix Rank.r ℂ * CFC.sqrt Q * UnitaryLift.EvenFormMatrix Rank.r ℂ * (UnitaryLift.EvenFormMatrix Rank.r ℂ * CFC.sqrt Q * UnitaryLift.EvenFormMatrix Rank.r ℂ)
        = UnitaryLift.EvenFormMatrix Rank.r ℂ * CFC.sqrt Q * (UnitaryLift.EvenFormMatrix Rank.r ℂ * UnitaryLift.EvenFormMatrix Rank.r ℂ) * CFC.sqrt Q * UnitaryLift.EvenFormMatrix Rank.r ℂ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [UnitaryLift.evenFormMatrix_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have e2 : UnitaryLift.EvenFormMatrix Rank.r ℂ * CFC.sqrt Q * UnitaryLift.EvenFormMatrix Rank.r ℂ = (CFC.sqrt Q)⁻¹ := by
    rw [← e1, hQ.posSemidef.inv_sqrt]
  have hdQ : Q.det ≠ 0 := hQ.det_pos.ne'
  have hdet : IsUnit (CFC.sqrt Q).det := by
    refine isUnit_iff_ne_zero.2 fun h0 => hdQ ?_
    rw [← hPP, Matrix.det_mul, h0, zero_mul]
  have e3 : CFC.sqrt Q * (UnitaryLift.EvenFormMatrix Rank.r ℂ * CFC.sqrt Q * UnitaryLift.EvenFormMatrix Rank.r ℂ) = 1 := by
    rw [e2, Matrix.mul_nonsing_inv _ hdet]
  refine ⟨CFC.sqrt Q, hPh, hPP, ?_⟩
  calc CFC.sqrt Q * UnitaryLift.EvenFormMatrix Rank.r ℂ * CFC.sqrt Q = CFC.sqrt Q * UnitaryLift.EvenFormMatrix Rank.r ℂ * CFC.sqrt Q * (UnitaryLift.EvenFormMatrix Rank.r ℂ * UnitaryLift.EvenFormMatrix Rank.r ℂ) := by
        rw [UnitaryLift.evenFormMatrix_mul_self, Matrix.mul_one]
    _ = CFC.sqrt Q * (UnitaryLift.EvenFormMatrix Rank.r ℂ * CFC.sqrt Q * UnitaryLift.EvenFormMatrix Rank.r ℂ) * UnitaryLift.EvenFormMatrix Rank.r ℂ := by simp only [Matrix.mul_assoc]
    _ = UnitaryLift.EvenFormMatrix Rank.r ℂ := by rw [e3, Matrix.one_mul]
theorem majorant_transitive {Q : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ} (hQ : Q.PosDef) (h : Q * UnitaryLift.EvenFormMatrix Rank.r ℂ * Q = UnitaryLift.EvenFormMatrix Rank.r ℂ) :
    ∃ g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ, g.val * UnitaryLift.EvenFormMatrix Rank.r ℂ * g.valᴴ = UnitaryLift.EvenFormMatrix Rank.r ℂ ∧ UnitarySymmetricSpace₂.congruenceByInverse g 1 = Q := by
  obtain ⟨P, hPh, hPP, hPS⟩ := exists_sqrt_majorant hQ h
  have hdQ : Q.det ≠ 0 := hQ.det_pos.ne'
  have hdet : IsUnit P.det := by
    refine isUnit_iff_ne_zero.2 fun h0 => hdQ ?_
    rw [← hPP, Matrix.det_mul, h0, zero_mul]
  set u : GL (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ := Matrix.nonsingInvUnit P hdet
  have hu : u.val = P := rfl
  have hui : (u⁻¹).val = P⁻¹ := rfl
  refine ⟨u⁻¹, ?_, ?_⟩
  · rw [hui, Matrix.conjTranspose_nonsing_inv, hPh]
    calc P⁻¹ * UnitaryLift.EvenFormMatrix Rank.r ℂ * P⁻¹ = P⁻¹ * (P * UnitaryLift.EvenFormMatrix Rank.r ℂ * P) * P⁻¹ := by rw [hPS]
      _ = (P⁻¹ * P) * UnitaryLift.EvenFormMatrix Rank.r ℂ * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
      _ = UnitaryLift.EvenFormMatrix Rank.r ℂ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet,
            Matrix.one_mul, Matrix.mul_one]
  · rw [UnitarySymmetricSpace₂.congruenceByInverse, inv_inv, hu, hPh, Matrix.mul_one, hPP]
end SiegelSetCover
end UnitaryCusps
end
end
section
open NumberField Matrix
open scoped ComplexOrder
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eR)
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅ prodGL IsLev atC absF finiteLatticeHeight alg_star)
open IwahoriModel.VH (UUq UUa rationalToAdelicUnitary₂ unitaryProductLevel₂)
open IntegralDuality (IsGeneralLinearLevel IsUnitaryLevel)
noncomputable section
namespace UnitaryCusps
namespace SiegelSetCover
variable [Rank]
abbrev AdelicUnitaryGroup₂ (E : Type) [Field E] [NumberField E] [IsCMField E] : Type := UnitaryLift.EvenUnitaryGroup Rank.r (AdeleRingProduct E)
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def pfU : AdelicUnitaryGroup₂ E →* UUa E := UnitaryLift.mapH (RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (fun _ => rfl)
theorem unitary_finite_part_val (g : AdelicUnitaryGroup₂ E) (i j : UnitaryLift.EvenUnitaryIndex Rank.r) : (pfU g).1.val i j = (g.1.val i j).2 := rfl
theorem continuous_unitary_finite_part : Continuous (pfU (E := E)) :=
  continuous_induced_rng.2 (by exact (SymplecticTransfer.glMap_cont continuous_snd).comp continuous_subtype_val)
def pcU (w : AutomorphicRepresentationsGL.CP E) : AdelicUnitaryGroup₂ E →* GL (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ := (GeneralLinearGroup.map (eC w)).comp (Subgroup.subtype _)
theorem unitary_complex_component_val (w : AutomorphicRepresentationsGL.CP E) (g : AdelicUnitaryGroup₂ E) (i j : UnitaryLift.EvenUnitaryIndex Rank.r) : (pcU w g).val i j = eC w (g.1.val i j) := rfl
theorem continuous_unitary_complex_component (w : AutomorphicRepresentationsGL.CP E) : Continuous (pcU (E := E) w) :=
  (SymplecticTransfer.glMap_cont (LocalHarmonicAnalysis.FlathNumberField.continuous_complexComponent w)).comp continuous_subtype_val
theorem unitary_complex_component_unitary (w : AutomorphicRepresentationsGL.CP E) (g : AdelicUnitaryGroup₂ E) :
    (pcU w g).val * UnitaryLift.EvenFormMatrix Rank.r ℂ * (pcU w g).valᴴ = UnitaryLift.EvenFormMatrix Rank.r ℂ := by
  have h : g.1.val * UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct E) * g.1.valᴴ = UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct E) := g.2
  show g.1.val.map (eC w) * UnitaryLift.EvenFormMatrix Rank.r ℂ * (g.1.val.map (eC w))ᴴ = UnitaryLift.EvenFormMatrix Rank.r ℂ
  rw [← conjTranspose_map _ (UnitaryLift.eC_map_star w), ← UnitaryLift.evenFormMatrix_map (n := Rank.r) (A := AdeleRingProduct E) (eC w), ← Matrix.map_mul,
    ← Matrix.map_mul, h]
def mkM (h : AutomorphicRepresentationsGL.CP E → Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) (g : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AdeleRingProduct E) :=
  Matrix.of fun i j => ((fun _ => (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℝ) i j, fun w => h w i j), g i j)
theorem mat_ext {X Y : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AdeleRingProduct E)} (h1 : ∀ w, X.map (eR w) = Y.map (eR w))
    (h2 : ∀ w, X.map (eC w) = Y.map (eC w))
    (h3 : X.map (RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) = Y.map (RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) : X = Y := by
  refine Matrix.ext fun i j => ?_
  exact LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => congrFun (congrFun (h1 w) i) j) (fun w => congrFun (congrFun (h2 w) i) j)
    (congrFun (congrFun h3 i) j)
theorem matrix_of_components_unitary (h : AutomorphicRepresentationsGL.CP E → Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) (hh : ∀ w, h w * UnitaryLift.EvenFormMatrix Rank.r ℂ * (h w)ᴴ = UnitaryLift.EvenFormMatrix Rank.r ℂ)
    (g : UUa E) : mkM h g.1.val * UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct E) * (mkM h g.1.val)ᴴ = UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct E) := by
  apply mat_ext
  · intro w
    have e : (mkM h g.1.val).map (eR w) = 1 := by ext i j; rfl
    rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map (eR w) (fun _ => rfl), e, UnitaryLift.evenFormMatrix_map]
    simp
  · intro w
    have e : (mkM h g.1.val).map (eC w) = h w := by ext i j; rfl
    rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map (eC w) (UnitaryLift.eC_map_star w), e, UnitaryLift.evenFormMatrix_map]
    exact hh w
  · have e : (mkM h g.1.val).map (RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) = g.1.val := by ext i j; rfl
    rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map (RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (fun _ => rfl), e, UnitaryLift.evenFormMatrix_map]
    exact g.2
def mkG (h : AutomorphicRepresentationsGL.CP E → GL (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) (hh : ∀ w, (h w).val * UnitaryLift.EvenFormMatrix Rank.r ℂ * (h w).valᴴ = UnitaryLift.EvenFormMatrix Rank.r ℂ) (g : UUa E) :
    AdelicUnitaryGroup₂ E := UnitaryLift.mkU UnitaryLift.evenFormMatrix_mul_self (mkM (fun w => (h w).val) g.1.val) (matrix_of_components_unitary _ hh g)
theorem unitary_finite_part_of_components (h : AutomorphicRepresentationsGL.CP E → GL (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) (hh : ∀ w, (h w).val * UnitaryLift.EvenFormMatrix Rank.r ℂ * (h w).valᴴ = UnitaryLift.EvenFormMatrix Rank.r ℂ)
    (g : UUa E) : pfU (mkG h hh g) = g := Subtype.ext (Units.ext (by ext i j; rfl))
theorem unitary_complex_component_of_components (h : AutomorphicRepresentationsGL.CP E → GL (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) (hh : ∀ w, (h w).val * UnitaryLift.EvenFormMatrix Rank.r ℂ * (h w).valᴴ = UnitaryLift.EvenFormMatrix Rank.r ℂ)
    (g : UUa E) (w : AutomorphicRepresentationsGL.CP E) : pcU w (mkG h hh g) = h w := Units.ext (by ext i j; rfl)
theorem empty_case : IsEmpty (AutomorphicRepresentationsGL.RP E) :=
  ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1)) w.2⟩
theorem complex_place_nonempty : Nonempty (AutomorphicRepresentationsGL.CP E) := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  exact ⟨⟨w, IsTotallyComplex.isComplex w⟩⟩
theorem gam_rat {γ : AdelicUnitaryGroup₂ E} (hγ : γ ∈ UnitaryWhittaker.ΓU (UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct E))) :
    ∃ γ0 : UUq E, pfU γ = rationalToAdelicUnitary₂ E γ0 ∧ ∀ w, pcU w γ = atC w γ0.1 := by
  rw [UnitaryWhittaker.ΓU, Subgroup.mem_subgroupOf] at hγ
  obtain ⟨γ', hγ'⟩ := hγ
  have ent : ∀ i j, γ.1.val i j = φK E (γ'.val i j) := fun i j => by rw [← hγ']; rfl
  have e : γ'.val.map (φK E) = γ.1.val := by
    refine Matrix.ext fun i j => ?_
    rw [ent]; rfl
  have hst : ∀ x : E, φK E (star x) = star (φK E x) := fun x =>
    LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => (empty_case.false w).elim) (fun w => ArithmeticGroupCohomology.CMEmbeddingDeterminant.coE_star w x) (alg_star E x)
  have key : (γ'.val * UnitaryLift.EvenFormMatrix Rank.r E * γ'.valᴴ).map (φK E) = (UnitaryLift.EvenFormMatrix Rank.r E).map (φK E) := by
    rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map (φK E) hst, UnitaryLift.evenFormMatrix_map, e]
    exact γ.2
  have : Nontrivial (AdeleRingProduct E) := ⟨⟨0, 1, fun h => zero_ne_one (α := ArchimedeanCompletionProduct E) (congrArg Prod.fst h)⟩⟩
  have hu : γ' ∈ UnitaryLift.UG (UnitaryLift.EvenFormMatrix Rank.r E) := Matrix.map_injective (RingHom.injective (φK E)) key
  refine ⟨⟨γ', hu⟩, Subtype.ext (Units.ext ?_), fun w => Units.ext ?_⟩
  · ext i j; rw [unitary_finite_part_val, ent]; rfl
  · ext i j; rw [unitary_complex_component_val, ent]; rfl
theorem col_inv {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (W : GL ι R) (i0 : ι)
    (h : ∀ b, b ≠ i0 → W.val b i0 = 0) :
    (W⁻¹).val i0 i0 * W.val i0 i0 = 1 ∧ ∀ b, b ≠ i0 → (W⁻¹).val b i0 = 0 := by
  have e : ∀ b, (W⁻¹).val b i0 * W.val i0 i0 = (1 : Matrix ι ι R) b i0 := by
    intro b
    have := congrFun (congrFun (Units.inv_mul W) b) i0
    rw [mul_apply, Finset.sum_eq_single i0 (fun k _ hk => by rw [h k hk, mul_zero])
      (by simp)] at this
    exact this
  have e0 := e i0
  rw [one_apply_eq] at e0
  refine ⟨e0, fun b hb => ?_⟩
  have eb := e b
  rw [one_apply_ne hb] at eb
  calc (W⁻¹).val b i0 = (W⁻¹).val b i0 * ((W⁻¹).val i0 i0 * W.val i0 i0) := by rw [e0, mul_one]
    _ = ((W⁻¹).val b i0 * W.val i0 i0) * (W⁻¹).val i0 i0 := by ring
    _ = 0 := by rw [eb, zero_mul]
theorem maximalCompact_complex_component_unitary {k : AdelicUnitaryGroup₂ E} (hk : k ∈ UnitaryWhittaker.UnitaryAdelicMaximalCompact (UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct E))) (w : AutomorphicRepresentationsGL.CP E) :
    (pcU w k).val * (pcU w k).valᴴ = 1 := by
  rw [UnitaryWhittaker.UnitaryAdelicMaximalCompact, Subgroup.mem_subgroupOf] at hk
  exact (LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.1 hk).1.2 w
theorem congruenceByInverse_mul_maximalCompact {k : AdelicUnitaryGroup₂ E} (hk : k ∈ UnitaryWhittaker.UnitaryAdelicMaximalCompact (UnitaryLift.EvenFormMatrix Rank.r (AdeleRingProduct E))) (w : AutomorphicRepresentationsGL.CP E) (g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) :
    UnitarySymmetricSpace₂.congruenceByInverse (g * pcU w k) 1 = UnitarySymmetricSpace₂.congruenceByInverse g 1 := by
  have hu := maximalCompact_complex_component_unitary hk w
  have hi : ((pcU w k)⁻¹).val = (pcU w k).valᴴ := by
    calc ((pcU w k)⁻¹).val = ((pcU w k)⁻¹).val * ((pcU w k).val * (pcU w k).valᴴ) := by rw [hu, Matrix.mul_one]
      _ = (((pcU w k)⁻¹).val * (pcU w k).val) * (pcU w k).valᴴ := by rw [Matrix.mul_assoc]
      _ = (pcU w k).valᴴ := by rw [Units.inv_mul, Matrix.one_mul]
  rw [UnitarySymmetricSpace₂.congruenceByInverse_mul]
  congr 1
  rw [UnitarySymmetricSpace₂.congruenceByInverse, hi, conjTranspose_conjTranspose, Matrix.mul_one, hu]
theorem complex_component_exp (w : AutomorphicRepresentationsGL.CP E) (τ : ℝ) : eC w (LocalHarmonicAnalysis.FlathNumberField.eA τ : AdeleRingProduct E) = ((Real.exp τ : ℝ) : ℂ) := by
  simp [LocalHarmonicAnalysis.FlathNumberField.eA, eC]
theorem unitary_finite_part_diagonal {a : AdelicUnitaryGroup₂ E} {t : UnitaryLift.EvenUnitaryIndex Rank.r → ℝ} (ha : a.1.val = diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t i)) : pfU a = 1 := by
  refine Subtype.ext (Units.ext ?_)
  ext i j
  rw [unitary_finite_part_val, ha]
  by_cases h : i = j
  · subst h; simp [LocalHarmonicAnalysis.FlathNumberField.eA]
  · simp [diagonal_apply_ne _ h, one_apply_ne h]
theorem unitary_complex_component_diagonal {a : AdelicUnitaryGroup₂ E} {t : UnitaryLift.EvenUnitaryIndex Rank.r → ℝ} (ha : a.1.val = diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t i)) (w : AutomorphicRepresentationsGL.CP E) :
    (pcU w a).val = diagonal fun i => ((Real.exp (t i) : ℝ) : ℂ) := by
  ext i j
  rw [unitary_complex_component_val, ha]
  by_cases h : i = j
  · subst h; simp [complex_component_exp]
  · simp [diagonal_apply_ne _ h]
theorem unitary_complex_component_diagonal_inv {a : AdelicUnitaryGroup₂ E} {t : UnitaryLift.EvenUnitaryIndex Rank.r → ℝ} (ha : a.1.val = diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t i))
    (w : AutomorphicRepresentationsGL.CP E) : ((pcU w a)⁻¹).val = diagonal fun i => ((Real.exp (-t i) : ℝ) : ℂ) := by
  have e : (pcU w a).val * diagonal (fun i => ((Real.exp (-t i) : ℝ) : ℂ)) = 1 := by
    rw [unitary_complex_component_diagonal ha, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  calc ((pcU w a)⁻¹).val = ((pcU w a)⁻¹).val * ((pcU w a).val * diagonal (fun i => ((Real.exp (-t i) : ℝ) : ℂ))) := by
        rw [e, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
theorem congruenceByInverse_complex_component_diagonal {a : AdelicUnitaryGroup₂ E} {t : UnitaryLift.EvenUnitaryIndex Rank.r → ℝ} (ha : a.1.val = diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t i)) (w : AutomorphicRepresentationsGL.CP E) :
    UnitarySymmetricSpace₂.congruenceByInverse (pcU w a) 1 = diagonal fun i => ((Real.exp (-2 * t i) : ℝ) : ℂ) := by
  rw [UnitarySymmetricSpace₂.congruenceByInverse, unitary_complex_component_diagonal_inv ha, diagonal_conjTranspose, Matrix.mul_one, diagonal_mul_diagonal]
  congr 1; funext i
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2; ring
end SiegelSetCover
end UnitaryCusps
end
end
section
open NumberField Matrix
open scoped ComplexOrder
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅ prodGL atC absF finiteLatticeHeight IsTorsionFreeLevel)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq UUa rationalToAdelicUnitary₂ unitaryProductLevel₂ unitaryLocalComponent reindexGL₃ ix4)
open IntegralDuality (IsUnitaryLevel standardHermitianForm)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.UnitarySymmetricSpace₂
namespace UnitaryCellGeometry
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Rank]

theorem mem_prodGL_integral_of_mem_prodUU {k : UUa E} (hk : k ∈ unitaryProductLevel₂ (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))) :
    k.1 ∈ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w (UnitaryLift.EvenUnitaryIndex Rank.r)) := by
  refine Subgroup.mem_iInf.2 fun u => Subgroup.mem_comap.2 ?_
  have h1 : unitaryLocalComponent u k ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin (2 * Rank.r)) := Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 hk u)
  have h2 : unitaryLocalComponent u k⁻¹ ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin (2 * Rank.r)) := by rw [map_inv]; exact inv_mem h1
  refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun a b => ?_, fun a b => ?_⟩
  · have h := (SymplecticTransfer.mem_integralGLSubgroup.1 h1).1 (ix4 a) (ix4 b)
    have e : (unitaryLocalComponent u k).val (ix4 a) (ix4 b) = (ArithmeticGroupCohomology.localComponentGL u k.1).val a b := by
      simp [unitaryLocalComponent, reindexGL₃, ArithmeticGroupCohomology.localComponentGL]
    rwa [e] at h
  · have h := (SymplecticTransfer.mem_integralGLSubgroup.1 h2).1 (ix4 a) (ix4 b)
    have e : (unitaryLocalComponent u k⁻¹).val (ix4 a) (ix4 b) = ((ArithmeticGroupCohomology.localComponentGL u k.1)⁻¹).val a b := by
      rw [← map_inv]
      simp [unitaryLocalComponent, reindexGL₃, ArithmeticGroupCohomology.localComponentGL]
    rwa [e] at h

theorem rat_val (γ : UUq E) : (rationalToAdelicUnitary₂ E γ).1 = rationalToFiniteAdelic γ.1 := rfl

theorem out_mul (K : Subgroup (UUa E)) (g : UUa E) :
    ∃ k ∈ K, Quotient.out (s := QuotientGroup.leftRel K) (IntegralDuality.cosMk (rationalToAdelicUnitary₂ E) K g : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicUnitary₂ E) K) = g * k := by
  refine ⟨g⁻¹ * Quotient.out (s := QuotientGroup.leftRel K) (IntegralDuality.cosMk (rationalToAdelicUnitary₂ E) K g : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicUnitary₂ E) K), ?_,
    by rw [mul_inv_cancel_left]⟩
  have h : (QuotientGroup.mk (Quotient.out (s := QuotientGroup.leftRel K)
      (IntegralDuality.cosMk (rationalToAdelicUnitary₂ E) K g : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicUnitary₂ E) K)) : UUa E ⧸ K) = QuotientGroup.mk g := Quotient.out_eq' _
  exact QuotientGroup.eq.1 h.symm

theorem smul_cos (K : Subgroup (UUa E)) (γ : UUq E) (g : UUa E) :
    (γ • IntegralDuality.cosMk (rationalToAdelicUnitary₂ E) K g : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicUnitary₂ E) K) = IntegralDuality.cosMk (rationalToAdelicUnitary₂ E) K (rationalToAdelicUnitary₂ E γ * g) := rfl

theorem cos_surj (K : Subgroup (UUa E)) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicUnitary₂ E) K) :
    IntegralDuality.cosMk (rationalToAdelicUnitary₂ E) K (Quotient.out (s := QuotientGroup.leftRel K) σ) = σ := Quotient.out_eq' σ

def rightOrthogonal₂ (B : Set (UnitaryLift.EvenUnitaryIndex Rank.r → E)) : Submodule E (UnitaryLift.EvenUnitaryIndex Rank.r → E) where
  carrier := {w | ∀ v ∈ B, standardHermitianForm v w = 0}
  add_mem' {a b} ha hb v hv := by
    have := ha v hv; have := hb v hv
    simp_all [standardHermitianForm, mulVec_add, dotProduct_add]
  zero_mem' v _ := by simp [standardHermitianForm]
  smul_mem' c a ha v hv := by
    have := ha v hv
    simp_all [standardHermitianForm, mulVec_smul, dotProduct_smul]

def orthL (B : Set (UnitaryLift.EvenUnitaryIndex Rank.r → E)) : Submodule E (UnitaryLift.EvenUnitaryIndex Rank.r → E) where
  carrier := {v | ∀ w ∈ B, standardHermitianForm v w = 0}
  add_mem' {a b} ha hb w hw := by
    have := ha w hw; have := hb w hw
    simp_all [standardHermitianForm, star_add, add_dotProduct]
  zero_mem' w _ := by simp [standardHermitianForm]
  smul_mem' c a ha w hw := by
    have := ha w hw
    simp_all [standardHermitianForm, star_smul, smul_dotProduct]


variable (E) in
abbrev HermitianSpaceLine : Type :=
  IntegralDuality.RepresentationLines ((IntegralDuality.unitaryStandardRep E).comp (MonoidHom.id (UUq E)))

theorem sub_le {ℓ : Projectivization E (UnitaryLift.EvenUnitaryIndex Rank.r → E)} {P : Submodule E (UnitaryLift.EvenUnitaryIndex Rank.r → E)}
    (h : Projectivization.rep ℓ ∈ P) : Projectivization.submodule ℓ ≤ P := by
  rw [Projectivization.submodule_eq]
  exact (Submodule.span_singleton_le_iff_mem _ _).2 h

theorem mem_unitaryIsotropicSubspaces_of_hermS_eq_zero {A : Set (HermitianSpaceLine E)}
    (h : ∀ ℓ ∈ A, ∀ ℓ' ∈ A, standardHermitianForm (Projectivization.rep ℓ) (Projectivization.rep ℓ') = 0) :
    (IntegralDuality.unitaryIsotropicSubspaces E (MonoidHom.id (UUq E))).spanDownwardFamily.mem A := by
  have h1 : IntegralDuality.spn A ≤ rightOrthogonal₂ (Projectivization.rep '' A) :=
    iSup₂_le fun ℓ hℓ => sub_le fun _ ⟨ℓ', hℓ', e⟩ => e ▸ h ℓ' hℓ' ℓ hℓ
  have h2 : IntegralDuality.spn A ≤ orthL (IntegralDuality.spn A) := iSup₂_le fun ℓ hℓ => sub_le fun w hw => h1 hw _ ⟨ℓ, hℓ, rfl⟩
  exact fun v hv w hw => h2 hv w hw

theorem starHull_of {D : Type} [TopologicalSpace D] {U C : Set D} {r : ℕ} {φ : D → Fin r → ℝ}
    (hφ : Topology.IsEmbedding φ) (hU : Convex ℝ (φ '' U)) (hne : U.Nonempty) (hC : IsCompact C) (hCU : C ⊆ U) :
    ArithmeticGroupCohomology.Top.StarHull U C := by
  obtain ⟨x0, hx0⟩ := hne
  set a := φ x0
  set f : ℝ × D → Fin r → ℝ := fun p => a + p.1 • (φ p.2 - a)
  set K := f '' (Set.Icc (0 : ℝ) 1 ×ˢ insert x0 C)
  have hf : Continuous f := by
    have := hφ.continuous
    fun_prop
  have hK : IsCompact K := (isCompact_Icc.prod (hC.insert x0)).image hf
  have hC1 : insert x0 C ⊆ U := Set.insert_subset hx0 hCU
  have hKU : K ⊆ φ '' U := by
    rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
    exact hU.segment_subset ⟨x0, hx0, rfl⟩ ⟨y, hC1 hy, rfl⟩ (by rw [segment_eq_image']; exact ⟨t, ht, rfl⟩)
  have hKr : K ⊆ Set.range φ := hKU.trans (Set.image_subset_range _ _)
  have him : φ '' (φ ⁻¹' K) = K := Set.image_preimage_eq_of_subset hKr
  refine ⟨φ ⁻¹' K, hφ.isInducing.isCompact_iff.2 (by rw [him]; exact hK),
    fun y hy => ⟨(1, y), ⟨⟨zero_le_one, le_rfl⟩, Set.mem_insert_of_mem _ hy⟩, by simp [f]⟩, fun y hy => ?_, r, φ, hφ,
    x0, ⟨(0, x0), ⟨⟨le_rfl, zero_le_one⟩, Set.mem_insert _ _⟩, by simp [f, a]⟩, fun y hy => ?_⟩
  · obtain ⟨z, hz, e⟩ := hKU hy
    exact hφ.injective e ▸ hz
  · rw [him]
    obtain ⟨⟨t, y'⟩, ⟨ht, hy'⟩, e⟩ := hy
    rw [segment_eq_image']
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨(s * t, y'), ⟨⟨mul_nonneg hs.1 ht.1, mul_le_one₀ hs.2 ht.1 ht.2⟩, hy'⟩, ?_⟩
    rw [← e]
    simp only [f, a, add_sub_cancel_left, smul_smul]

end UnitaryCellGeometry
end UnitaryCusps.UnitarySymmetricSpace₂
end
end
