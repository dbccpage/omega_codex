import Gln.Reciprocity.RegularWeight.Families.Classicality.Lemmas
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.LocalDatum
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.BruhatDecomposition
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.TriangularModMaximalIdeal
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
section

open Classicality Classicality.BruhatCellStatements Matrix
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.UnipotentCellStatements

section defs
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  (L : LocalDataAtPrime p O E) (m : ℕ)

abbrev UpperRightBlockIndex₂ : Type := Σ v : L.V, Fin m × Fin m × Fin (L.d v)
abbrev UpperRightBlocks : Type := ∀ v, Matrix (Fin m) (Fin m) (L.K v)

def eTwo : Fin m ⊕ Fin m ≃ Fin (2 * m) := finSumFinEquiv.trans (finCongr (two_mul m).symm)

def UpperRightBlockCoordinateEquiv : (UpperRightBlockIndex₂ L m → ℚ_[p]) ≃ₗ[ℚ_[p]] UpperRightBlocks L m where
  toFun x v i j := ∑ k, x ⟨v, i, j, k⟩ • L.bs v k
  invFun X s := (L.bs s.1).repr (X s.1 s.2.1 s.2.2.1) s.2.2.2
  map_add' x y := by
    funext v i j
    change ∑ k, (x + y) ⟨v, i, j, k⟩ • L.bs v k = ∑ k, x ⟨v, i, j, k⟩ • L.bs v k + ∑ k, y ⟨v, i, j, k⟩ • L.bs v k
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by
    funext v i j
    change ∑ k, (a • x) ⟨v, i, j, k⟩ • L.bs v k = a • ∑ k, x ⟨v, i, j, k⟩ • L.bs v k
    simp [Finset.smul_sum, smul_smul]
  left_inv x := by funext s; obtain ⟨v, i, j, k⟩ := s; simp [Module.Basis.repr_sum_self, Finsupp.single_apply]
  right_inv X := by funext v i j; simp [Module.Basis.sum_repr]

def isScaledEntry (c : Cx L m) (v : L.V) (i j : Fin m) : Prop := perm m (c v) (posB m true j) < perm m (c v) (posB m false i)

def entryScalingFactor (c : Cx L m) (v : L.V) (i j : Fin m) : (L.K v)ˣ := if isScaledEntry L m c v i j then L.ϖ v else 1

def CellScalingEquiv (c : Cx L m) : UpperRightBlocks L m ≃ₗ[ℚ_[p]] UpperRightBlocks L m where
  toFun X v i j := (entryScalingFactor L m c v i j : L.K v) * X v i j
  invFun X v i j := ((entryScalingFactor L m c v i j)⁻¹ : (L.K v)ˣ) * X v i j
  map_add' X Y := by
    funext v i j
    change (entryScalingFactor L m c v i j : L.K v) * (X v i j + Y v i j) = (entryScalingFactor L m c v i j : L.K v) * X v i j + (entryScalingFactor L m c v i j : L.K v) * Y v i j
    rw [mul_add]
  map_smul' a X := by
    funext v i j
    change (entryScalingFactor L m c v i j : L.K v) * (a • X v i j) = a • ((entryScalingFactor L m c v i j : L.K v) * X v i j)
    rw [mul_smul_comm]
  left_inv X := by funext v i j; simp
  right_inv X := by funext v i j; simp

variable {m} in
def upperRightBlockIndexEquivFin {ρ : ℕ} (hρ : Fintype.card (UpperRightBlockIndex₂ L m) = ρ) : Fin ρ ≃ UpperRightBlockIndex₂ L m := (Fintype.equivFinOfCardEq hρ).symm

def CoCell {ρ : ℕ} (hρ : Fintype.card (UpperRightBlockIndex₂ L m) = ρ) (c : Cx L m) : (Fin ρ → ℚ_[p]) ≃ₗ[ℚ_[p]] UpperRightBlocks L m :=
  (LinearEquiv.funCongrLeft ℚ_[p] ℚ_[p] (upperRightBlockIndexEquivFin L hρ).symm).trans ((UpperRightBlockCoordinateEquiv L m).trans (CellScalingEquiv L m c))

def coordinatePlace {ρ : ℕ} (hρ : Fintype.card (UpperRightBlockIndex₂ L m) = ρ) (l : Fin ρ) : L.V := (upperRightBlockIndexEquivFin L hρ l).1

def uMat {K : Type} [Field K] (X : Matrix (Fin m) (Fin m) K) : Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
  (fromBlocks 1 X 0 1).submatrix (eTwo m).symm (eTwo m).symm

theorem unipotentBlockMatrix_mul {K : Type} [Field K] (X Y : Matrix (Fin m) (Fin m) K) : uMat m X * uMat m Y = uMat m (X + Y) := by
  rw [uMat, uMat, uMat, Matrix.submatrix_mul_equiv, fromBlocks_multiply]
  simp [add_comm]

theorem blockUnipotentMatrix_zero {K : Type} [Field K] : uMat m (0 : Matrix (Fin m) (Fin m) K) = 1 := by
  rw [uMat, fromBlocks_one, Matrix.submatrix_one_equiv]

theorem e2_inl (i : Fin m) : eTwo m (Sum.inl i) = posB m false i := by
  ext; simp [eTwo, posB]
theorem e2_inr (i : Fin m) : eTwo m (Sum.inr i) = posB m true i := by
  ext; simp [eTwo, posB]; omega

def uGrp (X : UpperRightBlocks L m) : L.G (2 * m) := fun v =>
  ⟨uMat m (X v), uMat m (-X v), by rw [unipotentBlockMatrix_mul, add_neg_cancel, blockUnipotentMatrix_zero], by rw [unipotentBlockMatrix_mul, neg_add_cancel, blockUnipotentMatrix_zero]⟩

theorem blockUnipotent_mem_parabolic (X : UpperRightBlocks L m) : uGrp L m X ∈ L.Par m := by
  refine Subgroup.subset_closure fun v i j => ?_
  show uMat m (X v) _ _ = 0
  rw [← e2_inr, ← e2_inl, uMat, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, fromBlocks_apply₂₁]
  rfl

def unip : Multiplicative (UpperRightBlocks L m) →* L.Par m where
  toFun X := ⟨uGrp L m (Multiplicative.toAdd X), blockUnipotent_mem_parabolic L m _⟩
  map_one' := by
    apply Subtype.ext; funext v; apply Units.ext
    show uMat m (0 : Matrix (Fin m) (Fin m) (L.K v)) = 1
    exact blockUnipotentMatrix_zero m
  map_mul' X Y := by
    apply Subtype.ext; funext v; apply Units.ext
    show uMat m ((Multiplicative.toAdd X + Multiplicative.toAdd Y) v) = uMat m _ * uMat m _
    rw [unipotentBlockMatrix_mul]; rfl

def yCell {ρ : ℕ} (hρ : Fintype.card (UpperRightBlockIndex₂ L m) = ρ) (c : Cx L m) : Multiplicative (Fin ρ → ℚ_[p]) →* L.Par m :=
  (unip L m).comp (CoCell L m hρ c).toLinearMap.toAddMonoidHom.toMultiplicative

def adLin : L.dbl.G m →* Module.End ℚ_[p] (UpperRightBlocks L m) where
  toFun g := { toFun := fun X v => (g (v, false)).val * X v * (g (v, true))⁻¹.val
               map_add' := fun X Y => by funext v; simp [Matrix.mul_add, Matrix.add_mul]
               map_smul' := fun a X => by funext v; simp [Matrix.smul_mul] }
  map_one' := by ext X v : 2; simp
  map_mul' g h := by ext X v : 2; simp [Matrix.mul_assoc]

def AdCell {ρ : ℕ} (hρ : Fintype.card (UpperRightBlockIndex₂ L m) = ρ) (c : Cx L m) : L.dbl.G m →* Matrix (Fin ρ) (Fin ρ) ℚ_[p] where
  toFun g := LinearMap.toMatrix' ((CoCell L m hρ c).symm.toLinearMap ∘ₗ adLin L m g ∘ₗ (CoCell L m hρ c).toLinearMap)
  map_one' := by
    rw [map_one, ← LinearMap.toMatrix'_id]; congr 1; refine LinearMap.ext fun x => ?_; simp
  map_mul' g h := by
    rw [← LinearMap.toMatrix'_mul]; congr 1; refine LinearMap.ext fun x => ?_; simp [map_mul]
end defs

section chi
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  (L : LocalDataAtPrime p O E) (m : ℕ)

theorem uP_norm {q : ℚ_[p]} (hq : q ≠ 0) : ‖q * (p : ℚ_[p]) ^ (-q.valuation)‖ = 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [norm_mul, norm_zpow, Padic.norm_eq_zpow_neg_valuation hq, Padic.norm_p, _root_.inv_zpow]
  exact mul_inv_cancel₀ (zpow_ne_zero _ hp.ne')

def uPart : ℚ_[p]ˣ →* ℤ_[p]ˣ where
  toFun q := PadicInt.mkUnits (uP_norm q.ne_zero)
  map_one' := by
    apply Units.ext; apply Subtype.ext
    simp
  map_mul' a b := by
    apply Units.ext; apply Subtype.ext
    simp only [PadicInt.mkUnits_eq, Units.val_mul, PadicInt.coe_mul, Padic.valuation_mul a.ne_zero b.ne_zero]
    rw [neg_add, zpow_add₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)]
    ring

def blockDetNormHom (v : L.V) (b : Bool) : L.dbl.G m →* ℚ_[p]ˣ :=
  (Units.map (Algebra.norm ℚ_[p] : L.K v →* ℚ_[p])).comp
    (Matrix.GeneralLinearGroup.det.comp (Pi.evalMonoidHom (fun w : L.dbl.V => GL (Fin m) (L.dbl.K w)) (v, b)))

def UnipotentModulusCharacter (o : L.V → Bool) : L.dbl.G m →* ℚ_[p]ˣ :=
  ∏ v ∈ Finset.univ.filter (fun v => o v = true), (blockDetNormHom L m v false ^ m * (blockDetNormHom L m v true)⁻¹ ^ m)

def invUnitPartNormCharacter (o : L.V → Bool) : L.dbl.G m →* ℤ_[p]ˣ := ((uPart (p := p)).comp (UnipotentModulusCharacter L m o))⁻¹

def projectionMonoidRestrict {Γ Γ' σt : Type} [Group Γ] [Group Γ'] {Q : HeckeMonoidDatum Γ (L.Par m) σt} {Pw : HeckeMonoidDatum Γ' (L.dbl.G m) σt}
    (pr : L.Par m →* L.dbl.G m) (h : ∀ x ∈ Q.Δ, pr x ∈ Pw.Δ) : Q.Δ →* Pw.Δ where
  toFun δ := ⟨pr δ, h _ δ.2⟩
  map_one' := Subtype.ext (map_one pr)
  map_mul' a b := Subtype.ext (map_mul pr _ _)
end chi

def CoordinateCardEq : Prop := ∀ {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  (L : LocalDataAtPrime p O E) (m ρ : ℕ) {Γ Γ' : Type} [Group Γ] [Group Γ'] (π : Γ →* Γ') (ιP : Γ →* L.Par m),
  KernelSpansUnipotentBlocks π ιP ρ → Fintype.card (UpperRightBlockIndex₂ L m) = ρ
def CoordinatePlacesStatement : Prop := ∀ {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  (L : LocalDataAtPrime p O E) (m ρ : ℕ) (hρ : Fintype.card (UpperRightBlockIndex₂ L m) = ρ) (v : L.V),
  (Finset.univ.filter (coordinatePlace L m hρ · = v)).card = m ^ 2 * L.d v
def CellUnipotentRadicalStatement : Prop := ∀ {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  (L : LocalDataAtPrime p O E) (m ρ : ℕ) (hρ : Fintype.card (UpperRightBlockIndex₂ L m) = ρ) {Γ Γ' σt σ : Type} [Group Γ] [Group Γ'] (π : Γ →* Γ')
  (s : Γ' →* Γ) (ιP : Γ →* L.Par m) (Pt : HeckeMonoidDatum Γ (L.G (2 * m)) σt) (PG : HeckeMonoidDatum Γ' (L.dbl.G m) σ)
  (ex : σt → L.V → Fin (2 * m) → ℤ) (a₀ : σt) (o : L.V → Bool) (mm : σt → σ →₀ ℕ), CeS L m ρ π s ιP Pt PG ex a₀ o mm →
  ∀ (pr : L.Par m →* L.dbl.G m) (sc : L.dbl.G m →* L.Par m), IsPr pr → IsSc sc →
  ∀ (c : Cx L m) (Q : HeckeMonoidDatum Γ (L.Par m) σt), Q.ι = ιP → Q.K = CellIwahoriSubgroup L m c → UnipotentRadicalData p π s Q PG pr sc (yCell L m hρ c) (AdCell L m hρ c)
def MainCellExtremal : Prop := ∀ {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  (L : LocalDataAtPrime p O E) (m ρ : ℕ) (hρ : Fintype.card (UpperRightBlockIndex₂ L m) = ρ) {Γ Γ' σt σ : Type} [Group Γ] [Group Γ'] (π : Γ →* Γ')
  (s : Γ' →* Γ) (ιP : Γ →* L.Par m) (Pt : HeckeMonoidDatum Γ (L.G (2 * m)) σt) (PG : HeckeMonoidDatum Γ' (L.dbl.G m) σ)
  (ex : σt → L.V → Fin (2 * m) → ℤ) (a₀ : σt) (o : L.V → Bool) (mm : σt → σ →₀ ℕ), CeS L m ρ π s ιP Pt PG ex a₀ o mm →
  ∀ (pr : L.Par m →* L.dbl.G m) (sc : L.dbl.G m →* L.Par m), IsPr pr → IsSc sc →
  ∀ (Q : HeckeMonoidDatum Γ (L.Par m) σt), Q.ι = ιP → Q.K = CellIwahoriSubgroup L m (cO L m o) → Q.Δ = CellDominantMonoid L m (cO L m o) →
  (∀ a, cj L m (cO L m o) (Q.t a) = L.tor (ex a)) → ∀ (Pw : HeckeMonoidDatum Γ' (L.dbl.G m) σt), Pw.ι = PG.ι → Pw.K = PG.K →
  Pw.Δ = (CellDominantMonoid L m (cO L m o)).map pr → (∀ a, (Pw.t a : L.dbl.G m) = L.dbl.tor (fun v i => ex a v.1 (cellBlockPosition m (o v.1) v.2 i))) →
  ∀ (h : ∀ x ∈ Q.Δ, pr x ∈ Pw.Δ), Unip p Q Pw pr sc (AdCell L m hρ (cO L m o)) (Finset.univ.filter (fun l => o (coordinatePlace L m hρ l)))
    (projectionMonoidRestrict L m pr h) ((invUnitPartNormCharacter L m o).comp Pw.Δ.subtype)
def CharacterOnTorusFormula : Prop := ∀ {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  (L : LocalDataAtPrime p O E) (m : ℕ) (o : L.V → Bool) (b : L.V → Fin (2 * m) → ℤ), (∀ v, Antitone (b v)) →
  ∃ k : ℕ, ((invUnitPartNormCharacter L m o (L.dbl.tor (fun v i => b v.1 (cellBlockPosition m (o v.1) v.2 i))) : ℤ_[p]) : ℚ_[p]) *
    ∏ v ∈ Finset.univ.filter (fun v => o v), Algebra.norm ℚ_[p] (L.ϖ v : L.K v) ^
      ((m : ℤ) * ∑ i, (b v (posB m false i) - b v (posB m true i))) = (p : ℚ_[p]) ^ k
def CharacterOnIwahoriFormula : Prop := ∀ {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  (L : LocalDataAtPrime p O E) (m : ℕ) (o : L.V → Bool) (g : L.dbl.G m), g ∈ L.dbl.SemilocalIwahoriSubgroup m →
  ((invUnitPartNormCharacter L m o g : ℤ_[p]) : ℚ_[p]) * ∏ v ∈ Finset.univ.filter (fun v => o v),
    (Algebra.norm ℚ_[p] (g (v, false)).val.det ^ m * (Algebra.norm ℚ_[p] (g (v, true)).val.det)⁻¹ ^ m) = 1
def AdjointScalarSequenceLimits : Prop := ∀ {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  (L : LocalDataAtPrime p O E) (m ρ : ℕ) (hρ : Fintype.card (UpperRightBlockIndex₂ L m) = ρ) (U : Ultrafilter ℕ) (g : ℕ → L.dbl.G m)
  (z : ∀ v : L.dbl.V, (L.dbl.K v)ˣ), 0 < m → (∀ n, g n ∈ L.dbl.SemilocalIwahoriSubgroup m) → ScLim U g z →
  (∀ c, ∃ Z : Matrix (Fin ρ) (Fin ρ) ℤ_[p], IsUnit Z.det ∧ MatrixUltralimit₂ U (fun n => AdCell L m hρ c (g n)) Z) ∧
  ∀ ζ : L.V → ℤ_[p]ˣ, (∀ v, (z (v, false)).val = algebraMap ℚ_[p] (L.K v) (ζ v : ℤ_[p]) * (z (v, true)).val) →
    ∀ c, MatrixUltralimit₂ U (fun n => AdCell L m hρ c (g n)) (Matrix.diagonal fun l => (ζ (coordinatePlace L m hρ l) : ℤ_[p]))

theorem cellUnipotentRadicals_of (h0 : CoordinateCardEq) (h1 : CoordinatePlacesStatement) (h2 : CellUnipotentRadicalStatement) (h3 : MainCellExtremal) (h4 : CharacterOnTorusFormula) (h5 : CharacterOnIwahoriFormula) (h6 : AdjointScalarSequenceLimits) : T.CellUnipotentRadicals := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO m ρ Γ Γ' σt σ _ _ π s ιP Pt PG ex a₀ o mm hS c₀ hc₀ pr sc hpr hsc Q hQ Pw hPι hPK
    hPΔ hPt
  subst hc₀
  have hρ := h0 L m ρ π ιP hS.lat
  have hmem : ∀ x ∈ (Q (cO L m o)).Δ, pr x ∈ Pw.Δ := fun x hx => by
    rw [hPΔ]; exact Submonoid.mem_map_of_mem pr (by rw [← (hQ _).2.2.1]; exact hx)
  refine ⟨yCell L m hρ, AdCell L m hρ, coordinatePlace L m hρ, projectionMonoidRestrict L m pr hmem, (invUnitPartNormCharacter L m o).comp Pw.Δ.subtype,
    fun c => h2 L m ρ hρ π s ιP Pt PG ex a₀ o mm hS pr sc hpr hsc c (Q c) (hQ c).1 (hQ c).2.1, h1 L m ρ hρ,
    h3 L m ρ hρ π s ιP Pt PG ex a₀ o mm hS pr sc hpr hsc (Q _) (hQ _).1 (hQ _).2.1 (hQ _).2.2.1 (hQ _).2.2.2 Pw hPι hPK
      hPΔ hPt hmem, fun a => ?_, fun δ hδ => ?_, fun U γ z hK hz => ?_⟩
  · simp only [MonoidHom.comp_apply, Submonoid.coe_subtype, hPt a]
    exact h4 L m o (ex a) (hS.tt a).2
  · rw [hS.kg.1] at hδ
    exact h5 L m o δ hδ
  · exact h6 L m ρ hρ U _ z hS.mpos (fun n => hS.kg.1 ▸ hK n) hz
end PhiModuleTheory.UnipotentCellStatements
end
end
section

open Classicality Classicality.BruhatCellStatements Matrix PhiModuleTheory.UnipotentCellStatements
open scoped Classical

noncomputable section
namespace PhiModuleTheory.CellCoordinateIntegrality

theorem pCard : CoordinateCardEq := by
  intro p _ O E _ _ _ _ L m ρ Γ Γ' _ _ π ιP h
  obtain ⟨e, B, -, -⟩ := h
  have h1 := (B.trans (UpperRightBlockCoordinateEquiv L m).symm).finrank_eq
  rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card] at h1
  exact h1.symm

theorem coordinatePlacesStatement_holds : CoordinatePlacesStatement := by
  intro p _ O E _ _ _ _ L m ρ hρ v
  rw [← Fintype.card_subtype, Fintype.card_congr ((upperRightBlockIndexEquivFin L hρ).subtypeEquiv (p := fun l => coordinatePlace L m hρ l = v)
    (q := fun s : UpperRightBlockIndex₂ L m => s.1 = v) (fun l => Iff.rfl)), Fintype.card_subtype, Finset.card_filter,
    Fintype.sum_sigma]
  simp
  simp only [apply_ite Finset.card, Finset.card_univ, Finset.card_empty, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Fintype.card_prod, Fintype.card_fin]
  ring

section
variable {p : ℕ} [Fact p.Prime]

theorem chi_val (q : ℚ_[p]ˣ) : (((uPart q)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (q : ℚ_[p]) = (p : ℚ_[p]) ^ (q : ℚ_[p]).valuation := by
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h1 : ((uPart q : ℤ_[p]) : ℚ_[p]) = q * (p : ℚ_[p]) ^ (-(q : ℚ_[p]).valuation) := rfl
  have h2 : ((((uPart q)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * ((uPart q : ℤ_[p]) : ℚ_[p]) = 1 := by
    rw [← PadicInt.coe_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, PadicInt.coe_one]
  rw [h1] at h2
  have hq : (q : ℚ_[p]) ≠ 0 := q.ne_zero
  calc _ = ((((uPart q)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * (q * (p : ℚ_[p]) ^ (-(q : ℚ_[p]).valuation)) *
        (p : ℚ_[p]) ^ (q : ℚ_[p]).valuation := by
          rw [mul_assoc, mul_assoc, ← zpow_add₀ hp, neg_add_cancel, zpow_zero, mul_one]
    _ = _ := by rw [h2, one_mul]

theorem val_nonneg {q : ℚ_[p]} (hq : q ≠ 0) (h : ‖q‖ ≤ 1) : 0 ≤ q.valuation := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [Padic.norm_eq_zpow_neg_valuation hq] at h
  by_contra hc
  have : (1 : ℝ) < (p : ℝ) ^ (-q.valuation) := one_lt_zpow₀ hp (by omega)
  linarith

theorem val_zero {q : ℚ_[p]} (hq : ‖q‖ = 1) : q.valuation = 0 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  rw [Padic.norm_eq_zpow_neg_valuation hq0] at hq
  have := (zpow_right_injective₀ (by linarith : (0 : ℝ) < p) hp.ne') (hq.trans (zpow_zero _).symm)
  omega

theorem det_int {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℚ_[p]) (h : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  let M' : Matrix n n ℤ_[p] := fun i j => ⟨M i j, h i j⟩
  have : M.det = PadicInt.Coe.ringHom M'.det := by
    rw [RingHom.map_det]; rfl
  rw [this]
  exact (M'.det).2
end

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)

theorem localBasis_mem_valuationSubring (v : L.V) (k : Fin (L.d v)) : L.bs v k ∈ L.Ov v := by
  rw [L.int]; intro i
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> simp

theorem norm_int {v : L.V} {x : L.K v} (hx : x ∈ L.Ov v) : ‖Algebra.norm ℚ_[p] x‖ ≤ 1 := by
  rw [Algebra.norm_eq_matrix_det (L.bs v)]
  refine det_int _ fun i j => ?_
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  exact (L.int v _).mp (mul_mem hx (localBasis_mem_valuationSubring L v j)) i

theorem norm_unit {v : L.V} {x : (L.K v)ˣ} (hx : (x : L.K v) ∈ L.Ov v) (hx' : ((x⁻¹ : (L.K v)ˣ) : L.K v) ∈ L.Ov v) :
    ‖Algebra.norm ℚ_[p] (x : L.K v)‖ = 1 := by
  have h1 := norm_int L hx
  have h2 := norm_int L hx'
  have h3 : ‖Algebra.norm ℚ_[p] (x : L.K v)‖ * ‖Algebra.norm ℚ_[p] ((x⁻¹ : (L.K v)ˣ) : L.K v)‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  have h4 := norm_nonneg (Algebra.norm ℚ_[p] (x : L.K v))
  have h5 := norm_nonneg (Algebra.norm ℚ_[p] ((x⁻¹ : (L.K v)ˣ) : L.K v))
  nlinarith
end
end PhiModuleTheory.CellCoordinateIntegrality
end

open Classicality Classicality.BruhatCellStatements Matrix PhiModuleTheory.UnipotentCellStatements PhiModuleTheory.CellCoordinateIntegrality
open scoped Classical

noncomputable section
namespace PhiModuleTheory.CellCoordinateIntegrality

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E) (m : ℕ)

theorem normCharacter_coe_eq_prod_norm_det (o : L.V → Bool) (g : L.dbl.G m) : ((UnipotentModulusCharacter L m o g : ℚ_[p]ˣ) : ℚ_[p]) =
    ∏ v ∈ Finset.univ.filter (fun v => o v = true),
      (Algebra.norm ℚ_[p] (g (v, false)).val.det ^ m * (Algebra.norm ℚ_[p] (g (v, true)).val.det)⁻¹ ^ m) := by
  rw [UnipotentModulusCharacter, MonoidHom.finsetProd_apply, Units.coe_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp [blockDetNormHom, Matrix.GeneralLinearGroup.val_det_apply]

theorem invUnitPartNormCharacter_mul_eq_pow_valuation (o : L.V → Bool) (g : L.dbl.G m) : ((invUnitPartNormCharacter L m o g : ℤ_[p]) : ℚ_[p]) * ((UnipotentModulusCharacter L m o g : ℚ_[p]ˣ) : ℚ_[p]) =
    (p : ℚ_[p]) ^ ((UnipotentModulusCharacter L m o g : ℚ_[p]ˣ) : ℚ_[p]).valuation := chi_val _

theorem det_mem {n : Type} [Fintype n] [DecidableEq n] {v : L.V} (M : Matrix n n (L.K v)) (h : ∀ i j, M i j ∈ L.Ov v) :
    M.det ∈ L.Ov v := by
  let M' : Matrix n n (L.Ov v) := fun i j => ⟨M i j, h i j⟩
  have : M.det = (L.Ov v).subtype M'.det := by rw [RingHom.map_det]; rfl
  rw [this]; exact (M'.det).2

theorem characterOnIwahoriFormula_holds : CharacterOnIwahoriFormula := by
  intro p _ O E _ _ _ _ L m o g hg
  rw [PhiModuleTheory.IwahoriTorusMembership.mem_iwahori_iff_forall_place₂] at hg
  have hn : ‖((UnipotentModulusCharacter L m o g : ℚ_[p]ˣ) : ℚ_[p])‖ = 1 := by
    have hb : ∀ v b, ‖Algebra.norm ℚ_[p] (g (v, b)).val.det‖ = 1 := fun v b => by
      have h1 := det_mem L (g (v, b)).val fun i j => (hg (v, b) i j).1
      have h2 := det_mem L (g (v, b))⁻¹.val fun i j => (hg (v, b) i j).2.1
      have := norm_unit L (x := Matrix.GeneralLinearGroup.det (g (v, b)))
        (by rw [Matrix.GeneralLinearGroup.val_det_apply]; exact h1)
        (by rw [← map_inv, Matrix.GeneralLinearGroup.val_det_apply]; exact h2)
      rwa [Matrix.GeneralLinearGroup.val_det_apply] at this
    rw [normCharacter_coe_eq_prod_norm_det, norm_prod]
    exact Finset.prod_eq_one fun v _ => by simp [norm_mul, norm_pow, norm_inv, hb]
  rw [← normCharacter_coe_eq_prod_norm_det]
  have := invUnitPartNormCharacter_mul_eq_pow_valuation L m o g
  rwa [val_zero hn, zpow_zero] at this
end

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E) (m : ℕ)

theorem zpow_sum' {ι G : Type} [CommGroup G] (a : G) (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, _root_.zpow_add, ih]

theorem det_tor (a : L.dbl.V → Fin m → ℤ) (v : L.V) (b : Bool) :
    Matrix.GeneralLinearGroup.det ((L.dbl.tor a) (v, b)) = (L.ϖ v) ^ (∑ i, a (v, b) i) := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, PhiModuleTheory.IwahoriTorusMembership.tor_val L.dbl a (v, b), det_diagonal, ← Units.coe_prod,
    ← zpow_sum']

theorem blockDetNormHom_torus (a : L.dbl.V → Fin m → ℤ) (v : L.V) (b : Bool) :
    blockDetNormHom L m v b (L.dbl.tor a) = (Units.map (Algebra.norm ℚ_[p] : L.K v →* ℚ_[p]) (L.ϖ v)) ^ (∑ i, a (v, b) i) := by
  rw [← map_zpow, ← det_tor]; rfl

theorem normCharacter_torus_eq_prod (o : L.V → Bool) (b : L.V → Fin (2 * m) → ℤ) :
    ((UnipotentModulusCharacter L m o (L.dbl.tor (fun v i => b v.1 (cellBlockPosition m (o v.1) v.2 i))) : ℚ_[p]ˣ) : ℚ_[p]) =
      ∏ v ∈ Finset.univ.filter (fun v => o v = true), Algebra.norm ℚ_[p] (L.ϖ v : L.K v) ^
        ((m : ℤ) * ∑ i, (b v (posB m false i) - b v (posB m true i))) := by
  rw [UnipotentModulusCharacter, MonoidHom.finsetProd_apply, Units.coe_prod]
  refine Finset.prod_congr rfl fun v hv => ?_
  have hv' : o v = true := (Finset.mem_filter.mp hv).2
  rw [MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.pow_apply, MonoidHom.inv_apply, blockDetNormHom_torus, blockDetNormHom_torus,
    ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_neg, ← _root_.zpow_mul, ← _root_.zpow_add,
    Units.val_zpow_eq_zpow_val]
  congr 1
  simp only [cellBlockPosition, hv', if_true, Finset.sum_sub_distrib]
  ring

theorem characterOnTorusFormula_holds : CharacterOnTorusFormula := by
  intro p _ O E _ _ _ _ L m o b hb
  set t := L.dbl.tor (fun v i => b v.1 (cellBlockPosition m (o v.1) v.2 i))
  have hq := normCharacter_torus_eq_prod L m o b
  have he : ∀ v, 0 ≤ (m : ℤ) * ∑ i, (b v (posB m false i) - b v (posB m true i)) := fun v =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hb v (by simp [posB, Fin.le_def])))
  have hn : ‖((UnipotentModulusCharacter L m o t : ℚ_[p]ˣ) : ℚ_[p])‖ ≤ 1 := by
    rw [hq, norm_prod]
    refine Finset.prod_le_one₀ (fun v _ => norm_nonneg _) fun v _ => ?_
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (he v)
    rw [hk, zpow_natCast, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_int L (L.mem v).1)
  have hv := val_nonneg (Units.ne_zero _) hn
  refine ⟨((UnipotentModulusCharacter L m o t : ℚ_[p]ˣ) : ℚ_[p]).valuation.toNat, ?_⟩
  rw [← hq, invUnitPartNormCharacter_mul_eq_pow_valuation, ← zpow_natCast, Int.toNat_of_nonneg hv]
end
end PhiModuleTheory.CellCoordinateIntegrality
end

open Classicality Classicality.BruhatCellStatements Matrix PhiModuleTheory.UnipotentCellStatements PhiModuleTheory.CellCoordinateIntegrality
open scoped Classical

noncomputable section
namespace PhiModuleTheory.CellCoordinateIntegrality

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
  (m : ℕ) {ρ : ℕ} (hρ : Fintype.card (UpperRightBlockIndex₂ L m) = ρ)

theorem Co_symm_apply (c : Cx L m) (X : UpperRightBlocks L m) (l : Fin ρ) : (CoCell L m hρ c).symm X l =
    (L.bs (upperRightBlockIndexEquivFin L hρ l).1).repr ((((entryScalingFactor L m c (upperRightBlockIndexEquivFin L hρ l).1 (upperRightBlockIndexEquivFin L hρ l).2.1 (upperRightBlockIndexEquivFin L hρ l).2.2.1)⁻¹ : (L.K _)ˣ) : L.K _) *
      X (upperRightBlockIndexEquivFin L hρ l).1 (upperRightBlockIndexEquivFin L hρ l).2.1 (upperRightBlockIndexEquivFin L hρ l).2.2.1) (upperRightBlockIndexEquivFin L hρ l).2.2.2 := rfl

theorem Ad_apply (c : Cx L m) (g : L.dbl.G m) (l l' : Fin ρ) :
    AdCell L m hρ c g l l' = (CoCell L m hρ c).symm (adLin L m g (CoCell L m hρ c (Pi.single l' 1))) l := by
  simp [AdCell, LinearMap.toMatrix'_apply]

theorem ent_mem (c : Cx L m) (X : UpperRightBlocks L m) (hX : ∀ l, ‖(CoCell L m hρ c).symm X l‖ ≤ 1) (v : L.V) (i j : Fin m) :
    (((entryScalingFactor L m c v i j)⁻¹ : (L.K v)ˣ) : L.K v) * X v i j ∈ L.Ov v := by
  rw [L.int]
  intro k
  have := hX ((upperRightBlockIndexEquivFin L hρ).symm ⟨v, i, j, k⟩)
  rwa [Co_symm_apply, Equiv.apply_symm_apply] at this

theorem smul_int (c : Cx L m) (μ : ∀ v, L.K v) (X : UpperRightBlocks L m) (k : ℕ) (hX : ∀ l, ‖(CoCell L m hρ c).symm X l‖ ≤ 1)
    (hμ : ∀ v, μ v * (algebraMap ℚ_[p] (L.K v) p ^ k)⁻¹ ∈ L.Ov v) (l : Fin ρ) :
    ‖(CoCell L m hρ c).symm (fun v => μ v • X v) l‖ ≤ ‖(p : ℚ_[p])‖ ^ k := by
  rw [Co_symm_apply]
  set s := upperRightBlockIndexEquivFin L hρ l
  have hw := ent_mem L m hρ c X hX s.1 s.2.1 s.2.2.1
  have hp : (algebraMap ℚ_[p] (L.K s.1) p ^ k) ≠ 0 :=
    pow_ne_zero _ ((map_ne_zero _).mpr (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  have he : (((entryScalingFactor L m c s.1 s.2.1 s.2.2.1)⁻¹ : (L.K s.1)ˣ) : L.K s.1) * (μ • X) s.1 s.2.1 s.2.2.1 =
      algebraMap ℚ_[p] (L.K s.1) ((p : ℚ_[p]) ^ k) * ((μ s.1 * (algebraMap ℚ_[p] (L.K s.1) p ^ k)⁻¹) *
        ((((entryScalingFactor L m c s.1 s.2.1 s.2.2.1)⁻¹ : (L.K s.1)ˣ) : L.K s.1) * X s.1 s.2.1 s.2.2.1)) := by
    rw [map_pow]
    change _ * (μ s.1 * X s.1 s.2.1 s.2.2.1) = _
    field_simp
  change ‖(L.bs s.1).repr ((((entryScalingFactor L m c s.1 s.2.1 s.2.2.1)⁻¹ : (L.K s.1)ˣ) : L.K s.1) * (μ • X) s.1 s.2.1 s.2.2.1)
    s.2.2.2‖ ≤ _
  rw [he, ← Algebra.smul_def, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) ((L.int _ _).mp (mul_mem (hμ _) hw) _)

theorem smul_alg (c : Cx L m) (q : L.V → ℚ_[p]) (X : UpperRightBlocks L m) (l : Fin ρ) :
    (CoCell L m hρ c).symm (fun v => algebraMap ℚ_[p] (L.K v) (q v) • X v) l = q (coordinatePlace L m hρ l) * (CoCell L m hρ c).symm X l := by
  rw [Co_symm_apply, Co_symm_apply]
  set s := upperRightBlockIndexEquivFin L hρ l
  change (L.bs s.1).repr ((((entryScalingFactor L m c s.1 s.2.1 s.2.2.1)⁻¹ : (L.K s.1)ˣ) : L.K s.1) *
      (algebraMap ℚ_[p] (L.K s.1) (q s.1) * X s.1 s.2.1 s.2.2.1)) s.2.2.2 =
    q s.1 * (L.bs s.1).repr ((((entryScalingFactor L m c s.1 s.2.1 s.2.2.1)⁻¹ : (L.K s.1)ˣ) : L.K s.1) * X s.1 s.2.1 s.2.2.1) s.2.2.2
  rw [mul_left_comm, ← Algebra.smul_def, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
end
end PhiModuleTheory.CellCoordinateIntegrality
end

end
section

open Classicality
open scoped Classical

noncomputable section
namespace PhiModuleTheory.ScalarElementAdjointLimit

section val
variable {K : Type} [Field K] (A : ValuationSubring K) (ϖ : Kˣ)

theorem val_pi_lt (h1 : (ϖ : K) ∈ A) (h2 : ((ϖ⁻¹ : Kˣ) : K) ∉ A) : A.valuation (ϖ : K) < 1 := by
  refine lt_of_le_of_ne ((A.valuation_le_one_iff _).mpr h1) fun h => h2 ?_
  rw [← A.valuation_le_one_iff, Units.val_inv_eq_inv_val, map_inv₀, h, inv_one]

theorem unit_of_close {x z : K} (hx0 : x ≠ 0) (hx : x ∈ A) (hx' : x⁻¹ ∈ A) (hxz : (x - z) * ((ϖ⁻¹ : Kˣ) : K) ∈ A)
    (h1 : (ϖ : K) ∈ A) (h2 : ((ϖ⁻¹ : Kˣ) : K) ∉ A) : z ∈ A ∧ z⁻¹ ∈ A ∧ z ≠ 0 := by
  set w := (x - z) * ((ϖ⁻¹ : Kˣ) : K) with hw
  have hz : z = x * (1 - x⁻¹ * w * ϖ) := by
    rw [hw, Units.val_inv_eq_inv_val]; field_simp; ring
  have ht : A.valuation (x⁻¹ * w * ϖ) < 1 := by
    rw [map_mul]
    calc A.valuation (x⁻¹ * w) * A.valuation (ϖ : K) ≤ 1 * A.valuation (ϖ : K) := by
          gcongr; exact (A.valuation_le_one_iff _).mpr (mul_mem hx' hxz)
      _ = A.valuation (ϖ : K) := one_mul _
      _ < 1 := val_pi_lt A ϖ h1 h2
  have h1t : A.valuation (1 - x⁻¹ * w * ϖ) = 1 := Valuation.map_one_sub_of_lt _ ht
  have hne : (1 - x⁻¹ * w * ϖ) ≠ 0 := fun h => by rw [h, map_zero] at h1t; exact zero_ne_one h1t
  refine ⟨?_, ?_, ?_⟩
  · rw [← A.valuation_le_one_iff, hz, map_mul, h1t, mul_one]; exact (A.valuation_le_one_iff _).mpr hx
  · rw [← A.valuation_le_one_iff, hz, mul_inv, map_mul, map_inv₀ _ (1 - x⁻¹ * w * ϖ), h1t, inv_one, mul_one]
    exact (A.valuation_le_one_iff _).mpr hx'
  · rw [hz]; exact mul_ne_zero hx0 hne
end val

section pp
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)

theorem p_pow (v : L.V) : ∃ e : ℕ, ∀ (k : ℕ) (y : L.K v), y * (((L.ϖ v)⁻¹ ^ (e * k) : (L.K v)ˣ) : L.K v) ∈ L.Ov v →
    y * (algebraMap ℚ_[p] (L.K v) p ^ k)⁻¹ ∈ L.Ov v := by
  have hp0 : algebraMap ℚ_[p] (L.K v) p ≠ 0 := (map_ne_zero _).mpr (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  obtain ⟨k0, u, hu, hu', he⟩ := L.fac v (Units.mk0 _ hp0)
  have hk0 : 0 ≤ k0 := by
    by_contra hc
    apply (L.mem v).2
    have h1 : (L.ϖ v)⁻¹ = (L.ϖ v ^ k0 * u) * (L.ϖ v ^ (-k0 - 1) * u⁻¹) := by
      rw [mul_mul_mul_comm, ← _root_.zpow_add, mul_inv_cancel, mul_one, show k0 + (-k0 - 1) = -1 by ring, zpow_neg_one]
    rw [h1, ← he, Units.val_mul, Units.val_mul, ← mul_assoc]
    refine mul_mem (mul_mem ?_ (PhiModuleTheory.IwahoriTriangularSubgroups.zpow_mem (L := L) (v := v) (by omega))) hu'
    rw [Units.val_mk0, map_natCast]
    exact natCast_mem _ _
  obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
  refine ⟨e, fun k y hy => ?_⟩
  have h2 : (algebraMap ℚ_[p] (L.K v) p ^ k)⁻¹ = (((L.ϖ v)⁻¹ ^ (e * k) * u⁻¹ ^ k : (L.K v)ˣ) : L.K v) := by
    have : algebraMap ℚ_[p] (L.K v) p = ((L.ϖ v ^ (e : ℤ) * u : (L.K v)ˣ) : L.K v) := by rw [← he]; rfl
    rw [this, ← Units.val_pow_eq_pow_val, ← Units.val_inv_eq_inv_val]
    congr 1
    rw [zpow_natCast, mul_pow, ← pow_mul, mul_inv, inv_pow, inv_pow]
  rw [h2, Units.val_mul, ← mul_assoc]
  exact mul_mem hy (by rw [Units.val_pow_eq_pow_val]; exact pow_mem hu' k)
end pp
end PhiModuleTheory.ScalarElementAdjointLimit
end

open Classicality Classicality.BruhatCellStatements Matrix PhiModuleTheory.UnipotentCellStatements
open scoped Classical

noncomputable section
namespace PhiModuleTheory.ScalarElementAdjointLimit

theorem scalar_inv {K : Type} [Field K] {m : ℕ} (hm : 0 < m) (h : GL (Fin m) K) (x : K)
    (hx : h.val = Matrix.scalar (Fin m) x) : x ≠ 0 ∧ (h⁻¹).val = Matrix.scalar (Fin m) x⁻¹ := by
  have h1 : h.val * (h⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [hx] at h1
  have hx0 : x ≠ 0 := by
    rintro rfl
    have := congrFun (congrFun h1 ⟨0, hm⟩) ⟨0, hm⟩
    simp at this
  refine ⟨hx0, Matrix.ext fun i j => ?_⟩
  have := congrFun (congrFun h1 i) j
  simp only [Matrix.scalar_apply, diagonal_mul, one_apply] at this
  simp only [Matrix.scalar_apply, diagonal_apply]
  split_ifs at this ⊢ with hij
  · field_simp; rw [mul_comm]; exact this
  · exact (mul_eq_zero.mp this).resolve_left hx0

theorem adjointAction_of_scalar {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
    (L : LocalDataAtPrime p O E) {m : ℕ} (hm : 0 < m) (g : L.dbl.G m) (x : ∀ v : L.dbl.V, L.dbl.K v)
    (hg : ∀ v, (g v).val = Matrix.scalar (Fin m) (x v)) (X : UpperRightBlocks L m) :
    adLin L m g X = fun v => (x (v, false) * (x (v, true))⁻¹) • X v := by
  funext v
  change (g (v, false)).val * X v * (g (v, true))⁻¹.val = _
  rw [hg, (scalar_inv hm _ _ (hg (v, true))).2]
  ext i j
  simp [Matrix.scalar_apply, diagonal_mul, mul_diagonal]
  ring

theorem diff_mem {K : Type} [Field K] {A : ValuationSubring K} {xf xt zf zt c : K} (hxt : xt ≠ 0) (hzt : zt ≠ 0)
    (h1 : (xf - zf) * c ∈ A) (h2 : (xt - zt) * c ∈ A) (h3 : xt⁻¹ ∈ A) (h4 : zt⁻¹ ∈ A) (h5 : zf ∈ A) :
    (xf * xt⁻¹ - zf * zt⁻¹) * c ∈ A := by
  have : (xf * xt⁻¹ - zf * zt⁻¹) * c = ((xf - zf) * c) * xt⁻¹ - zf * ((xt - zt) * c) * xt⁻¹ * zt⁻¹ := by
    field_simp; ring
  rw [this]
  exact sub_mem (mul_mem h1 h3) (mul_mem (mul_mem (mul_mem h5 h2) h3) h4)

theorem pi_mono {K : Type} [Field K] {A : ValuationSubring K} {ϖ : Kˣ} (hϖ : (ϖ : K) ∈ A) {y : K} {k k' : ℕ}
    (hk : k' ≤ k) (h : y * ((ϖ⁻¹ ^ k : Kˣ) : K) ∈ A) : y * ((ϖ⁻¹ ^ k' : Kˣ) : K) ∈ A := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have : ((ϖ⁻¹ ^ k' : Kˣ) : K) = ((ϖ⁻¹ ^ (k' + d) : Kˣ) : K) * (ϖ : K) ^ d := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel, one_pow, mul_one]
  rw [this, ← mul_assoc]
  exact mul_mem h (pow_mem hϖ d)

def padicIntOfNormLe {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) (h : ‖x‖ ≤ 1) : ℤ_[p] := ⟨x, h⟩

theorem coe_padicIntOfNormLe {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) (h : ‖x‖ ≤ 1) : ((padicIntOfNormLe x h : ℤ_[p]) : ℚ_[p]) = x := rfl

theorem int_unit {p : ℕ} [Fact p.Prime] {ρ : ℕ} (M N : Matrix (Fin ρ) (Fin ρ) ℚ_[p]) (hM : ∀ l l', ‖M l l'‖ ≤ 1)
    (hN : ∀ l l', ‖N l l'‖ ≤ 1) (hMN : M * N = 1) :
    IsUnit (Matrix.of fun l l' => padicIntOfNormLe (M l l') (hM l l')).det := by
  refine Matrix.isUnit_det_of_right_inverse (B := Matrix.of fun l l' => padicIntOfNormLe (N l l') (hN l l')) ?_
  ext l l'
  apply Subtype.ext
  have := congrFun (congrFun hMN l) l'
  rw [Matrix.mul_apply] at this
  change (((Matrix.of fun l l' => padicIntOfNormLe (M l l') (hM l l')) * Matrix.of fun l l' => padicIntOfNormLe (N l l') (hN l l')) l l' : ℚ_[p]) =
    ((1 : Matrix (Fin ρ) (Fin ρ) ℤ_[p]) l l' : ℚ_[p])
  rw [Matrix.mul_apply, PadicInt.coe_sum]
  simp only [Matrix.of_apply, PadicInt.coe_mul, coe_padicIntOfNormLe]
  rw [this]
  by_cases h : l = l' <;> simp [one_apply, h]
end PhiModuleTheory.ScalarElementAdjointLimit
end

open Classicality Classicality.BruhatCellStatements Matrix PhiModuleTheory.UnipotentCellStatements PhiModuleTheory.CellCoordinateIntegrality PhiModuleTheory.ScalarElementAdjointLimit PhiModuleTheory.ScalarElementAdjointLimit
open scoped Classical

noncomputable section
namespace PhiModuleTheory.ScalarElementAdjointLimit

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
  {m : ℕ}

def gScal (z : ∀ v : L.dbl.V, (L.dbl.K v)ˣ) : L.dbl.G m := fun v =>
  Units.map (Matrix.scalar (Fin m) : L.dbl.K v →+* Matrix (Fin m) (Fin m) (L.dbl.K v)).toMonoidHom (z v)

theorem scalarElement_val (z : ∀ v : L.dbl.V, (L.dbl.K v)ˣ) (v : L.dbl.V) :
    ((gScal L z : L.dbl.G m) v).val = Matrix.scalar (Fin m) (z v : L.dbl.K v) := rfl

theorem scalarElement_inv_val (z : ∀ v : L.dbl.V, (L.dbl.K v)ˣ) (v : L.dbl.V) :
    (((gScal L z : L.dbl.G m))⁻¹ v).val = Matrix.scalar (Fin m) (((z v)⁻¹ : (L.dbl.K v)ˣ) : L.dbl.K v) := rfl

theorem single_int {ρ : ℕ} (l l' : Fin ρ) : ‖(Pi.single l' (1 : ℚ_[p]) : Fin ρ → ℚ_[p]) l‖ ≤ 1 := by
  by_cases h : l = l' <;> simp [Pi.single_apply, h]

theorem Ad_sc (hm : 0 < m) {ρ : ℕ} (hρ : Fintype.card (UpperRightBlockIndex₂ L m) = ρ) (c : Cx L m) (x : ∀ v : L.dbl.V, L.dbl.K v)
    (g : L.dbl.G m) (hg : ∀ v, (g v).val = Matrix.scalar (Fin m) (x v)) (l l' : Fin ρ) :
    AdCell L m hρ c g l l' = (CoCell L m hρ c).symm
      (fun v => (x (v, false) * (x (v, true))⁻¹) • (CoCell L m hρ c (Pi.single l' 1)) v) l := by
  rw [Ad_apply, adjointAction_of_scalar L hm g x hg]

theorem lim_core (hm : 0 < m) {ρ : ℕ} (hρ : Fintype.card (UpperRightBlockIndex₂ L m) = ρ) (U : Ultrafilter ℕ) (g : ℕ → L.dbl.G m)
    (z : ∀ v : L.dbl.V, (L.dbl.K v)ˣ) (x : ℕ → ∀ v : L.dbl.V, L.dbl.K v)
    (hx : ∀ n v, (g n v).val = Matrix.scalar (Fin m) (x n v))
    (hlim : ∀ k : ℕ, ∀ᶠ n in (U : Filter ℕ), ∀ v, (x n v - z v) * ((L.dbl.ϖ v)⁻¹ ^ k : (L.dbl.K v)ˣ) ∈ L.dbl.Ov v)
    (hxu : ∀ n v, x n v ≠ 0 ∧ (x n v)⁻¹ ∈ L.dbl.Ov v) (hzu : ∀ v, (z v : L.dbl.K v) ∈ L.dbl.Ov v ∧
      ((z v : L.dbl.K v))⁻¹ ∈ L.dbl.Ov v) (c : Cx L m) (Z : Matrix (Fin ρ) (Fin ρ) ℤ_[p])
    (hZ : ∀ l l', (Z l l' : ℚ_[p]) = AdCell L m hρ c (gScal L z) l l') : MatrixUltralimit₂ U (fun n => AdCell L m hρ c (g n)) Z := by
  intro k
  choose e he using fun v => p_pow L v
  filter_upwards [hlim ((∑ v, e v) * k)] with n hn
  intro l l'
  rw [hZ, Ad_sc L hm hρ c (x n) (g n) (hx n), Ad_sc L hm hρ c (fun v => (z v : L.dbl.K v)) (gScal L z) (scalarElement_val L z),
    ← Pi.sub_apply, ← map_sub]
  set Y := CoCell L m hρ c (Pi.single l' 1)
  have hsub : ((fun v => (x n (v, false) * (x n (v, true))⁻¹) • Y v) - fun v =>
      ((z (v, false) : L.K v) * ((z (v, true) : L.K v))⁻¹) • Y v) = fun v =>
      (x n (v, false) * (x n (v, true))⁻¹ - (z (v, false) : L.K v) * ((z (v, true) : L.K v))⁻¹) • Y v := by
    funext v; exact (sub_smul _ _ _).symm
  rw [hsub]
  refine smul_int L m hρ c _ Y k (fun l => ?_) (fun v => ?_) l
  · rw [LinearEquiv.symm_apply_apply]; exact single_int l l'
  · apply he v k
    refine pi_mono (L.mem v).1 (Nat.mul_le_mul_right k
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))) ?_
    exact diff_mem (hxu n (v, true)).1 (Units.ne_zero _) (hn (v, false)) (hn (v, true)) (hxu n (v, true)).2
      (hzu (v, true)).2 (hzu (v, false)).1
end

theorem pLim : AdjointScalarSequenceLimits := by
  intro p _ O E _ _ _ _ L m ρ hρ U g z hm hK hz
  obtain ⟨x, hx, hlim⟩ := hz
  have hxu : ∀ n v, x n v ≠ 0 ∧ x n v ∈ L.dbl.Ov v ∧ (x n v)⁻¹ ∈ L.dbl.Ov v := fun n v => by
    have hi := (PhiModuleTheory.IwahoriTorusMembership.mem_iwahori_iff_forall_place₂ L.dbl (g n)).mp (hK n) v ⟨0, hm⟩ ⟨0, hm⟩
    obtain ⟨h0, hinv⟩ := scalar_inv hm (g n v) (x n v) (hx n v)
    rw [hx n v, hinv] at hi
    simp only [Matrix.scalar_apply, diagonal_apply_eq] at hi
    exact ⟨h0, hi.1, hi.2.1⟩
  have hzu : ∀ v, (z v : L.dbl.K v) ∈ L.dbl.Ov v ∧ ((z v : L.dbl.K v))⁻¹ ∈ L.dbl.Ov v := fun v => by
    obtain ⟨n, hn⟩ := (hlim 1).exists
    have h1 := hn v
    rw [pow_one] at h1
    have := unit_of_close (L.dbl.Ov v) (L.dbl.ϖ v) (hxu n v).1 (hxu n v).2.1 (hxu n v).2.2 h1 (L.dbl.mem v).1
      (L.dbl.mem v).2
    exact ⟨this.1, this.2.1⟩
  have hxu' : ∀ n v, x n v ≠ 0 ∧ (x n v)⁻¹ ∈ L.dbl.Ov v := fun n v => ⟨(hxu n v).1, (hxu n v).2.2⟩
  have hM : ∀ c l l', ‖AdCell L m hρ c (gScal L z) l l'‖ ≤ 1 := fun c l l' => by
    rw [Ad_sc L hm hρ c (fun v => (z v : L.dbl.K v)) (gScal L z) (scalarElement_val L z)]
    have := smul_int L m hρ c (fun v => (z (v, false) : L.K v) * ((z (v, true) : L.K v))⁻¹)
      (CoCell L m hρ c (Pi.single l' 1)) 0 (fun l => by rw [LinearEquiv.symm_apply_apply]; exact single_int l l')
      (fun v => by rw [pow_zero, inv_one, mul_one]; exact mul_mem (hzu (v, false)).1 (hzu (v, true)).2) l
    rwa [pow_zero] at this
  have hN : ∀ c l l', ‖AdCell L m hρ c (gScal L z)⁻¹ l l'‖ ≤ 1 := fun c l l' => by
    rw [Ad_sc L hm hρ c (fun v => (((z v)⁻¹ : (L.dbl.K v)ˣ) : L.dbl.K v)) _ (scalarElement_inv_val L z)]
    have := smul_int L m hρ c (fun v => (((z (v, false))⁻¹ : (L.K v)ˣ) : L.K v) *
        ((((z (v, true))⁻¹ : (L.K v)ˣ) : L.K v))⁻¹)
      (CoCell L m hρ c (Pi.single l' 1)) 0 (fun l => by rw [LinearEquiv.symm_apply_apply]; exact single_int l l')
      (fun v => by
        rw [pow_zero, inv_one, mul_one, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, inv_inv]
        exact mul_mem (hzu (v, false)).2 (hzu (v, true)).1) l
    rwa [pow_zero] at this
  have hMN : ∀ c, AdCell L m hρ c (gScal L z) * AdCell L m hρ c (gScal L z)⁻¹ = 1 := fun c => by
    rw [← map_mul, mul_inv_cancel, map_one]
  refine ⟨fun c => ⟨Matrix.of fun l l' => padicIntOfNormLe _ (hM c l l'), int_unit _ _ (hM c) (hN c) (hMN c),
    lim_core L hm hρ U g z x hx hlim hxu' hzu c _ fun l l' => rfl⟩, fun ζ hζ c =>
    lim_core L hm hρ U g z x hx hlim hxu' hzu c _ fun l l' => ?_⟩
  rw [Ad_sc L hm hρ c (fun v => (z v : L.dbl.K v)) (gScal L z) (scalarElement_val L z)]
  have hl : (fun v => ((z (v, false) : L.K v) * ((z (v, true) : L.K v))⁻¹) • CoCell L m hρ c (Pi.single l' 1) v) =
      fun v => algebraMap ℚ_[p] (L.K v) ((ζ v : ℤ_[p]) : ℚ_[p]) • CoCell L m hρ c (Pi.single l' 1) v := by
    funext v
    rw [hζ v, mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), mul_one]
  rw [hl, smul_alg, LinearEquiv.symm_apply_apply]
  by_cases h : l = l' <;> simp [diagonal_apply, Pi.single_apply, h]
end PhiModuleTheory.ScalarElementAdjointLimit
end

end
section

open Classicality Classicality.BruhatCellStatements Matrix PhiModuleTheory.UnipotentCellStatements
open scoped Classical

noncomputable section
namespace PhiModuleTheory.BlockLatticePermutation

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
  {m : ℕ}

theorem sub_e2 {K : Type} (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) (s t : Fin m ⊕ Fin m) :
    M.submatrix (eTwo m).symm (eTwo m).symm (eTwo m s) (eTwo m t) = M s t := by
  simp [submatrix_apply]

theorem e2_posB (b : Bool) (i : Fin m) : posB m b i = eTwo m (if b then Sum.inr i else Sum.inl i) := by
  cases b <;> simp [e2_inl, e2_inr]

theorem sc_val {sc : L.dbl.G m →* L.Par m} (hsc : IsSc sc) (g : L.dbl.G m) (v : L.V) :
    ((sc g).1 v).val = (fromBlocks (g (v, false)).val 0 0 (g (v, true)).val).submatrix (eTwo m).symm (eTwo m).symm := by
  ext a b
  obtain ⟨s, rfl⟩ := (eTwo m).surjective a
  obtain ⟨t, rfl⟩ := (eTwo m).surjective b
  rw [sub_e2]
  cases s with
  | inl i => cases t with
    | inl j => rw [e2_inl, e2_inl, hsc]; simp
    | inr j => rw [e2_inl, e2_inr, hsc]; simp
  | inr i => cases t with
    | inl j => rw [e2_inr, e2_inl, hsc]; simp
    | inr j => rw [e2_inr, e2_inr, hsc]; simp

theorem blockUnipotent_val_eq_fromBlocks (X : UpperRightBlocks L m) (v : L.V) : (uGrp L m X v).val =
    (fromBlocks 1 (X v) 0 1).submatrix (eTwo m).symm (eTwo m).symm := rfl

theorem unip_val (X : UpperRightBlocks L m) (v : L.V) : ((unip L m (Multiplicative.ofAdd X)).1 v).val =
    (fromBlocks 1 (X v) 0 1).submatrix (eTwo m).symm (eTwo m).symm := rfl

theorem uGrp_upperRight_apply (X : UpperRightBlocks L m) (v : L.V) (i j : Fin m) : (uGrp L m X v).val (posB m false i) (posB m true j) = X v i j := by
  rw [blockUnipotent_val_eq_fromBlocks, ← e2_inl, ← e2_inr, sub_e2]; rfl

theorem ker_unip {pr : L.Par m →* L.dbl.G m} (hpr : IsPr pr) (x : L.Par m) (hx : pr x = 1) :
    x = unip L m (Multiplicative.ofAdd fun v i j => ((x : L.G (2 * m)) v).val (posB m false i) (posB m true j)) := by
  apply Subtype.ext; funext v; apply Units.ext
  refine Eq.trans ?_ (unip_val L _ v).symm
  ext a b
  obtain ⟨s, rfl⟩ := (eTwo m).surjective a
  obtain ⟨t, rfl⟩ := (eTwo m).surjective b
  rw [sub_e2]
  have hd : ∀ (b : Bool) (i j : Fin m), ((x : L.G (2 * m)) v).val (posB m b i) (posB m b j) = (1 : Matrix (Fin m) (Fin m) (L.K v)) i j := by
    intro b i j
    rw [← hpr x (v, b) i j, hx]; rfl
  cases s with
  | inl i => cases t with
    | inl j => rw [e2_inl, e2_inl, hd]; rfl
    | inr j => rw [e2_inl, e2_inr]; rfl
  | inr i => cases t with
    | inl j =>
      rw [e2_inr, e2_inl]
      exact PhiModuleTheory.WeylConjugateParabolic.par_blk L m x.2 v _ _ (by simp [posB]) (by simp [posB])
    | inr j => rw [e2_inr, e2_inr, hd]; rfl

theorem pr_unip_eq_one {pr : L.Par m →* L.dbl.G m} (hpr : IsPr pr) (X : UpperRightBlocks L m) : pr (unip L m (Multiplicative.ofAdd X)) = 1 := by
  funext vb; obtain ⟨v, b⟩ := vb; apply Units.ext; ext i j
  rw [hpr, unip_val, e2_posB, e2_posB, sub_e2]
  cases b <;> rfl

theorem sc_inv {sc : L.dbl.G m →* L.Par m} (g : L.dbl.G m) : (sc g)⁻¹ = sc g⁻¹ := (map_inv sc g).symm
end
end PhiModuleTheory.BlockLatticePermutation
end

open Classicality Classicality.BruhatCellStatements Matrix PhiModuleTheory.UnipotentCellStatements PhiModuleTheory.BlockLatticePermutation
open scoped Classical

noncomputable section
namespace PhiModuleTheory.BlockLatticePermutation

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
  {m : ℕ}

theorem u_sec {pr : L.Par m →* L.dbl.G m} {sc : L.dbl.G m →* L.Par m} (hpr : IsPr pr) (hsc : IsSc sc) (g : L.dbl.G m) :
    pr (sc g) = g := by
  funext vb; obtain ⟨v, b⟩ := vb; apply Units.ext; ext i j
  rw [hpr, hsc]; simp

theorem y_val {ρ : ℕ} (hρ : Fintype.card (UpperRightBlockIndex₂ L m) = ρ) (c : Cx L m) (x : Multiplicative (Fin ρ → ℚ_[p])) (v : L.V) :
    ((yCell L m hρ c x).1 v).val = (fromBlocks 1 (CoCell L m hρ c (Multiplicative.toAdd x) v) 0 1).submatrix (eTwo m).symm (eTwo m).symm :=
  rfl

theorem yCell_injective {ρ : ℕ} (hρ : Fintype.card (UpperRightBlockIndex₂ L m) = ρ) (c : Cx L m) : Function.Injective (yCell L m hρ c) := by
  intro a b h
  have : CoCell L m hρ c (Multiplicative.toAdd a) = CoCell L m hρ c (Multiplicative.toAdd b) := by
    funext v; ext i j
    have := congrArg (fun x : L.Par m => ((x : L.G (2 * m)) v).val (posB m false i) (posB m true j)) h
    rwa [y_val, y_val, ← e2_inl, ← e2_inr, sub_e2, sub_e2] at this
  exact (CoCell L m hρ c).injective this

theorem u_ker {pr : L.Par m →* L.dbl.G m} (hpr : IsPr pr) {ρ : ℕ} (hρ : Fintype.card (UpperRightBlockIndex₂ L m) = ρ) (c : Cx L m) :
    (yCell L m hρ c).range = pr.ker := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact pr_unip_eq_one L hpr _
  · intro hx
    have hk := ker_unip L hpr x hx
    set X : UpperRightBlocks L m := fun v i j => ((x : L.G (2 * m)) v).val (posB m false i) (posB m true j) with hX
    refine ⟨Multiplicative.ofAdd ((CoCell L m hρ c).symm X), ?_⟩
    calc yCell L m hρ c (Multiplicative.ofAdd ((CoCell L m hρ c).symm X))
        = unip L m (Multiplicative.ofAdd (CoCell L m hρ c ((CoCell L m hρ c).symm X))) := rfl
      _ = unip L m (Multiplicative.ofAdd X) := by rw [LinearEquiv.apply_symm_apply]
      _ = x := hk.symm

theorem u_ad {sc : L.dbl.G m →* L.Par m} (hsc : IsSc sc) {ρ : ℕ} (hρ : Fintype.card (UpperRightBlockIndex₂ L m) = ρ) (c : Cx L m)
    (g : L.dbl.G m) (x : Fin ρ → ℚ_[p]) : sc g * yCell L m hρ c (Multiplicative.ofAdd x) * (sc g)⁻¹ =
      yCell L m hρ c (Multiplicative.ofAdd ((AdCell L m hρ c g).mulVec x)) := by
  rw [sc_inv]
  apply Subtype.ext; funext v; apply Units.ext
  show ((sc g).1 v).val * ((yCell L m hρ c (Multiplicative.ofAdd x)).1 v).val * ((sc g⁻¹).1 v).val =
    ((yCell L m hρ c (Multiplicative.ofAdd ((AdCell L m hρ c g).mulVec x))).1 v).val
  have hA : (AdCell L m hρ c g).mulVec x = (CoCell L m hρ c).symm (adLin L m g (CoCell L m hρ c x)) := by
    show (LinearMap.toMatrix' _).mulVec x = _
    rw [LinearMap.toMatrix'_mulVec]; rfl
  rw [sc_val L hsc, sc_val L hsc, y_val, y_val, hA]
  simp only [toAdd_ofAdd, LinearEquiv.apply_symm_apply]
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, fromBlocks_multiply, fromBlocks_multiply]
  congr 1
  have h1 : (g (v, false)).val * (g⁻¹ (v, false)).val = 1 := by
    rw [Pi.inv_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h2 : (g (v, true)).val * (g⁻¹ (v, true)).val = 1 := by
    rw [Pi.inv_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, h1, h2]
  rfl

section cellCondition
variable {ρ : ℕ} {Γ Γ' σt σ : Type} [Group Γ] [Group Γ'] {π : Γ →* Γ'} {s : Γ' →* Γ} {ιP : Γ →* L.Par m}
  {Pt : HeckeMonoidDatum Γ (L.G (2 * m)) σt} {PG : HeckeMonoidDatum Γ' (L.dbl.G m) σ} {ex : σt → L.V → Fin (2 * m) → ℤ} {a₀ : σt}
  {o : L.V → Bool} {mm : σt → σ →₀ ℕ}

theorem projection_comp_embedding_eq (hS : CeS L m ρ π s ιP Pt PG ex a₀ o mm) {pr : L.Par m →* L.dbl.G m} (hpr : IsPr pr) (γ : Γ) :
    pr (ιP γ) = PG.ι (π γ) := by
  funext vb; apply Units.ext; ext i j
  rw [hpr, hS.blk]

theorem u_iota_section (hS : CeS L m ρ π s ιP Pt PG ex a₀ o mm) {sc : L.dbl.G m →* L.Par m} (hsc : IsSc sc) (γ : Γ') :
    ιP (s γ) = sc (PG.ι γ) := by
  apply Subtype.ext; funext v; apply Units.ext
  rw [sc_val L hsc]
  ext a b
  obtain ⟨u, rfl⟩ := (eTwo m).surjective a
  obtain ⟨t, rfl⟩ := (eTwo m).surjective b
  rw [sub_e2]
  have hd : ∀ (b : Bool) (i j : Fin m), ((ιP (s γ) : L.G (2 * m)) v).val (posB m b i) (posB m b j) =
      (PG.ι γ (v, b)).val i j := fun b i j => by rw [← hS.blk (s γ) (v, b) i j, hS.sec]
  cases u with
  | inl i => cases t with
    | inl j => rw [e2_inl, e2_inl, hd]; rfl
    | inr j => rw [e2_inl, e2_inr, hS.lev]; rfl
  | inr i => cases t with
    | inl j =>
      rw [e2_inr, e2_inl]
      exact PhiModuleTheory.WeylConjugateParabolic.par_blk L m (ιP (s γ)).2 v _ _ (by simp [posB]) (by simp [posB])
    | inr j => rw [e2_inr, e2_inr, hd]; rfl
end cellCondition
end
end PhiModuleTheory.BlockLatticePermutation
end

open Classicality Classicality.BruhatCellStatements Matrix PhiModuleTheory.UnipotentCellStatements PhiModuleTheory.BlockLatticePermutation PhiModuleTheory.BlockLatticePermutation
open scoped Classical

noncomputable section
namespace PhiModuleTheory.BlockLatticePermutation

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
  {m : ℕ} {ρ : ℕ} {Γ Γ' σt σ : Type} [Group Γ] [Group Γ'] {π : Γ →* Γ'} {s : Γ' →* Γ} {ιP : Γ →* L.Par m}
  {Pt : HeckeMonoidDatum Γ (L.G (2 * m)) σt} {PG : HeckeMonoidDatum Γ' (L.dbl.G m) σ} {ex : σt → L.V → Fin (2 * m) → ℤ} {a₀ : σt}
  {o : L.V → Bool} {mm : σt → σ →₀ ℕ}

theorem iota_e (hS : CeS L m ρ π s ιP Pt PG ex a₀ o mm) {pr : L.Par m →* L.dbl.G m} (hpr : IsPr pr)
    (e : Multiplicative (Fin ρ → ℚ) →* Γ) (B : (Fin ρ → ℚ_[p]) ≃ₗ[ℚ_[p]] ∀ v, Matrix (Fin m) (Fin m) (L.K v))
    (he : e.range = π.ker) (hB : ∀ x v i j, ((ιP (e (Multiplicative.ofAdd x))).1 v).val (posB m false i) (posB m true j) =
      B (fun i => (x i : ℚ_[p])) v i j) (hρ : Fintype.card (UpperRightBlockIndex₂ L m) = ρ) (c : Cx L m) (x : Fin ρ → ℚ) :
    ιP (e (Multiplicative.ofAdd x)) = yCell L m hρ c (Multiplicative.ofAdd ((B.trans (CoCell L m hρ c).symm) fun i => (x i : ℚ_[p]))) := by
  have hk : pr (ιP (e (Multiplicative.ofAdd x))) = 1 := by
    have hm : e (Multiplicative.ofAdd x) ∈ π.ker := he ▸ (⟨_, rfl⟩ : e (Multiplicative.ofAdd x) ∈ e.range)
    rw [projection_comp_embedding_eq L hS hpr, MonoidHom.mem_ker.mp hm, map_one]
  rw [ker_unip L hpr _ hk]
  show _ = unip L m (Multiplicative.ofAdd (CoCell L m hρ c ((CoCell L m hρ c).symm (B _))))
  rw [LinearEquiv.apply_symm_apply]
  congr 2
  funext v i j
  exact hB x v i j

theorem det_unit (T : (Fin ρ → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin ρ → ℚ_[p])) : IsUnit (LinearMap.toMatrix' T.toLinearMap).det := by
  refine Matrix.isUnit_det_of_right_inverse (B := LinearMap.toMatrix' T.symm.toLinearMap) ?_
  rw [← LinearMap.toMatrix'_mul, ← LinearMap.toMatrix'_id]
  congr 1
  exact LinearMap.ext fun x => by simp

theorem approx (T : (Fin ρ → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin ρ → ℚ_[p])) (x : Fin ρ → ℚ_[p]) (k : ℕ) :
    ∃ q : Fin ρ → ℚ, ∀ l, ‖T (fun i => (q i : ℚ_[p])) l - x l‖ ≤ ‖(p : ℚ_[p])‖ ^ k := by
  set M := LinearMap.toMatrix' T.toLinearMap
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (∑ l, ∑ i, ‖M l i‖) hp1
  have hε : (0 : ℝ) < ‖(p : ℚ_[p])‖ ^ (k + N) := by
    apply pow_pos; rw [Padic.norm_p]; positivity
  choose q hq using fun i => Padic.rat_dense p (T.symm x i) hε
  refine ⟨q, fun l => ?_⟩
  have hT : T (fun i => (q i : ℚ_[p])) - x = T ((fun i => (q i : ℚ_[p])) - T.symm x) := by
    rw [map_sub, LinearEquiv.apply_symm_apply]
  rw [← Pi.sub_apply, hT]
  change ‖(T.toLinearMap) ((fun i => (q i : ℚ_[p])) - T.symm x) l‖ ≤ _
  rw [← LinearMap.toMatrix'_mulVec]
  change ‖∑ i, M l i * ((q i : ℚ_[p]) - T.symm x i)‖ ≤ _
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  rw [norm_mul]
  have h1 : ‖M l i‖ ≤ (p : ℝ) ^ N := le_trans (le_trans (Finset.single_le_sum (fun i _ => norm_nonneg (M l i))
    (Finset.mem_univ i)) (Finset.single_le_sum (f := fun l => ∑ i, ‖M l i‖) (fun l _ => Finset.sum_nonneg
      fun i _ => norm_nonneg (M l i)) (Finset.mem_univ l))) hN.le
  have h2 : ‖(q i : ℚ_[p]) - T.symm x i‖ ≤ ‖(p : ℚ_[p])‖ ^ (k + N) := by
    rw [norm_sub_rev]; exact (hq i).le
  calc ‖M l i‖ * ‖(q i : ℚ_[p]) - T.symm x i‖ ≤ (p : ℝ) ^ N * ‖(p : ℚ_[p])‖ ^ (k + N) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = ‖(p : ℚ_[p])‖ ^ k := by
        rw [Padic.norm_p, pow_add, inv_pow, inv_pow]
        have : (p : ℝ) ^ N ≠ 0 := by positivity
        field_simp
end
end PhiModuleTheory.BlockLatticePermutation
end

open Matrix PhiModuleTheory.IwahoriMatrixLift

noncomputable section
namespace PhiModuleTheory.BlockLatticePermutation

section
variable {K : Type} [Field K] {A : ValuationSubring K} {ϖ : Kˣ} {m : ℕ}

def IsInCellLattice (A : ValuationSubring K) (ϖ : Kˣ) (B : Fin m → Fin m → Prop) (Y : Matrix (Fin m) (Fin m) K) : Prop :=
  ∀ i j, Y i j ∈ A ∧ (B i j → Y i j * ((ϖ⁻¹ : Kˣ) : K) ∈ A)

theorem lat_mul {B : Fin m → Fin m → Prop} (hB : ∀ i j k, B i j → k ≤ j → B i k) {Y : Matrix (Fin m) (Fin m) K}
    (hY : IsInCellLattice A ϖ B Y) {D : GL (Fin m) K} (hD : IsIwahoriMatrix₂ A ϖ D) : IsInCellLattice A ϖ B (Y * D.val) := by
  intro i j
  refine ⟨mul_mem_A (fun a b => (hY a b).1) (fun a b => (hD a b).1) i j, fun hij => ?_⟩
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine A.toSubring.sum_mem fun k _ => ?_
  rcases le_or_gt k j with hk | hk
  · rw [mul_right_comm]
    exact mul_mem ((hY i k).2 (hB i j k hij hk)) (hD k j).1
  · rw [mul_assoc]
    exact mul_mem (hY i k).1 ((hD k j).2.2 hk)

theorem lat_iff (hϖ : (ϖ : K) ∈ A) {B : Fin m → Fin m → Prop} (hB : ∀ i j k, B i j → k ≤ j → B i k)
    {Ag D : GL (Fin m) K} (hA : IsIwahoriMatrix₂ A ϖ Ag) (hD : IsIwahoriMatrix₂ A ϖ D) (X : Matrix (Fin m) (Fin m) K) :
    (∀ i j, (X * D.val) i j ∈ A ∧ (Ag⁻¹.val * X) i j ∈ A ∧ (B i j → (X * D.val) i j * ((ϖ⁻¹ : Kˣ) : K) ∈ A)) ↔
      IsInCellLattice A ϖ B X := by
  constructor
  · intro h
    have hY : IsInCellLattice A ϖ B (X * D.val) := fun i j => ⟨(h i j).1, (h i j).2.2⟩
    have := lat_mul hB hY (hD.inv hϖ)
    rwa [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one] at this
  · intro h i j
    have hY := lat_mul hB h hD
    exact ⟨(hY i j).1, mul_mem_A (fun a b => (hA a b).2.1) (fun a b => (h a b).1) i j, (hY i j).2⟩

theorem iwahoriMatrix_perm_conj {n : ℕ} (τ : Fin n ≃ Fin n) (g h : GL (Fin n) K) (hg : ∀ a b, g.val a b = h.val (τ a) (τ b))
    (hg' : ∀ a b, (g⁻¹).val a b = (h⁻¹).val (τ a) (τ b)) : IsIwahoriMatrix₂ A ϖ g ↔
      ∀ r s, h.val r s ∈ A ∧ (h⁻¹).val r s ∈ A ∧ (τ.symm s < τ.symm r → h.val r s * ((ϖ⁻¹ : Kˣ) : K) ∈ A) := by
  constructor
  · intro H r s
    have := H (τ.symm r) (τ.symm s)
    rwa [hg, hg', Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  · intro H a b
    have := H (τ a) (τ b)
    rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← hg, ← hg'] at this
end
end PhiModuleTheory.BlockLatticePermutation
end

end
section

open Classicality Classicality.BruhatCellStatements Matrix PhiModuleTheory.UnipotentCellStatements PhiModuleTheory.CellCoordinateIntegrality PhiModuleTheory.BlockLatticePermutation PhiModuleTheory.BlockLatticePermutation PhiModuleTheory.BlockLatticePermutation PhiModuleTheory.IwahoriMatrixLift
open scoped Classical

noncomputable section
namespace PhiModuleTheory.AdjointIntegrality

theorem cellPerm_firstBlock_lt_iff {m : ℕ} (I : Sub m) (i j : Fin m) :
    perm m I (posB m false j) < perm m I (posB m false i) ↔ j < i := by
  rw [PhiModuleTheory.BlockPatternLeviProjection.perm_false, PhiModuleTheory.BlockPatternLeviProjection.perm_false]; exact (I.1.orderEmbOfFin I.2).lt_iff_lt

theorem perm_lt_tt {m : ℕ} (I : Sub m) (i j : Fin m) :
    perm m I (posB m true j) < perm m I (posB m true i) ↔ j < i := by
  rw [PhiModuleTheory.BlockPatternLeviProjection.perm_true, PhiModuleTheory.BlockPatternLeviProjection.perm_true]; exact OrderEmbedding.lt_iff_lt _

theorem ent_posB {K : Type} {m : ℕ} (F : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) (b b' : Bool) (i j : Fin m) :
    F.submatrix (eTwo m).symm (eTwo m).symm (posB m b i) (posB m b' j) =
      F (if b then Sum.inr i else Sum.inl i) (if b' then Sum.inr j else Sum.inl j) := by
  rw [e2_posB, e2_posB, sub_e2]

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
  {m : ℕ}

theorem bad_mono (c : Cx L m) (v : L.V) (i j k : Fin m) (h : isScaledEntry L m c v i j) (hk : k ≤ j) : isScaledEntry L m c v i k := by
  unfold isScaledEntry at *
  refine lt_of_le_of_lt ?_ h
  rw [PhiModuleTheory.BlockPatternLeviProjection.perm_true, PhiModuleTheory.BlockPatternLeviProjection.perm_true]; exact OrderEmbedding.le_iff_le _ |>.mpr hk

theorem blkMul1 {sc : L.dbl.G m →* L.Par m} (hsc : IsSc sc) {ρ : ℕ} (hρ : Fintype.card (UpperRightBlockIndex₂ L m) = ρ) (c : Cx L m)
    (x : Fin ρ → ℚ_[p]) (g : L.dbl.G m) (v : L.V) :
    (((yCell L m hρ c (Multiplicative.ofAdd x) * sc g : L.Par m) : L.G (2 * m)) v).val =
      (fromBlocks (g (v, false)).val (CoCell L m hρ c x v * (g (v, true)).val) 0 (g (v, true)).val).submatrix
        (eTwo m).symm (eTwo m).symm := by
  show ((yCell L m hρ c (Multiplicative.ofAdd x)).1 v).val * ((sc g).1 v).val = _
  rw [y_val, sc_val L hsc, Matrix.submatrix_mul_equiv, fromBlocks_multiply]
  simp

theorem blkMul2 {sc : L.dbl.G m →* L.Par m} (hsc : IsSc sc) {ρ : ℕ} (hρ : Fintype.card (UpperRightBlockIndex₂ L m) = ρ) (c : Cx L m)
    (x : Fin ρ → ℚ_[p]) (g : L.dbl.G m) (v : L.V) :
    ((((yCell L m hρ c (Multiplicative.ofAdd x) * sc g)⁻¹ : L.Par m) : L.G (2 * m)) v).val =
      (fromBlocks (g (v, false))⁻¹.val (-((g (v, false))⁻¹.val * CoCell L m hρ c x v)) 0 (g (v, true))⁻¹.val).submatrix
        (eTwo m).symm (eTwo m).symm := by
  rw [_root_.mul_inv_rev, sc_inv, ← map_inv]
  show ((sc g⁻¹).1 v).val * ((yCell L m hρ c (Multiplicative.ofAdd x)⁻¹).1 v).val = _
  rw [y_val, sc_val L hsc, Matrix.submatrix_mul_equiv, fromBlocks_multiply]
  have : CoCell L m hρ c (Multiplicative.toAdd (Multiplicative.ofAdd x)⁻¹) v = -(CoCell L m hρ c x v) := by
    rw [toAdd_inv, toAdd_ofAdd, map_neg]; rfl
  rw [this]
  simp [Matrix.mul_neg]
end
end PhiModuleTheory.AdjointIntegrality
end

open Classicality Classicality.BruhatCellStatements Matrix PhiModuleTheory.UnipotentCellStatements PhiModuleTheory.CellCoordinateIntegrality PhiModuleTheory.BlockLatticePermutation PhiModuleTheory.BlockLatticePermutation PhiModuleTheory.BlockLatticePermutation PhiModuleTheory.AdjointIntegrality
  PhiModuleTheory.IwahoriMatrixLift PhiModuleTheory.TwistedWeylPermutation
open scoped Classical

noncomputable section
namespace PhiModuleTheory.AdjointIntegrality

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
  {m : ℕ}

theorem mem_cellIwahori_iff (c : Cx L m) (h : L.Par m) : h ∈ CellIwahoriSubgroup L m c ↔ ∀ v r s, ((h : L.G (2 * m)) v).val r s ∈ L.Ov v ∧
    (((h⁻¹ : L.Par m) : L.G (2 * m)) v).val r s ∈ L.Ov v ∧
    (perm m (c v) s < perm m (c v) r → ((h : L.G (2 * m)) v).val r s * ((L.ϖ v)⁻¹ : (L.K v)ˣ) ∈ L.Ov v) := by
  show cj L m c h ∈ L.SemilocalIwahoriSubgroup (2 * m) ↔ _
  rw [PhiModuleTheory.IwahoriTorusMembership.mem_iwahori_iff_forall_place₂]
  refine forall_congr' fun v => ?_
  have hg' : ∀ a b, ((cj L m c h v)⁻¹).val a b = (((h : L.G (2 * m)) v)⁻¹).val (twPerm L m c v a) (twPerm L m c v b) :=
    fun a b => by rw [← Pi.inv_apply, ← map_inv]; exact cellConj_apply₂ L m c h⁻¹ v a b
  rw [iwahoriMatrix_perm_conj (twPerm L m c v) (cj L m c h v) ((h : L.G (2 * m)) v) (fun a b => cellConj_apply₂ L m c h v a b) hg']
  simp only [twPerm, Equiv.symm_symm]
  rfl

theorem coord_iff {ρ : ℕ} (hρ : Fintype.card (UpperRightBlockIndex₂ L m) = ρ) (c : Cx L m) (x : Fin ρ → ℚ_[p]) :
    (∀ i, ‖x i‖ ≤ 1) ↔ ∀ v, IsInCellLattice (L.Ov v) (L.ϖ v) (isScaledEntry L m c v) (CoCell L m hρ c x v) := by
  constructor
  · intro hx v i j
    have := ent_mem L m hρ c (CoCell L m hρ c x) (fun l => by rw [LinearEquiv.symm_apply_apply]; exact hx l) v i j
    unfold entryScalingFactor at this
    by_cases hb : isScaledEntry L m c v i j
    · rw [if_pos hb] at this
      refine ⟨?_, fun _ => by rwa [mul_comm]⟩
      have h2 := mul_mem this (L.mem v).1
      rwa [mul_comm, ← mul_assoc, Units.mul_inv, one_mul] at h2
    · rw [if_neg hb, inv_one, Units.val_one, one_mul] at this
      exact ⟨this, fun h => absurd h hb⟩
  · intro hL l
    have hx : x = (CoCell L m hρ c).symm (CoCell L m hρ c x) := (LinearEquiv.symm_apply_apply _ x).symm
    rw [hx, Co_symm_apply]
    apply (L.int _ _).mp
    set s := upperRightBlockIndexEquivFin L hρ l
    have := hL s.1 s.2.1 s.2.2.1
    unfold entryScalingFactor
    by_cases hb : isScaledEntry L m c s.1 s.2.1 s.2.2.1
    · rw [if_pos hb, mul_comm]; exact this.2 hb
    · rw [if_neg hb, inv_one, Units.val_one, one_mul]; exact this.1

theorem u_lev {sc : L.dbl.G m →* L.Par m} (hsc : IsSc sc) {ρ : ℕ} (hρ : Fintype.card (UpperRightBlockIndex₂ L m) = ρ) (c : Cx L m)
    (x : Fin ρ → ℚ_[p]) (g : L.dbl.G m) :
    yCell L m hρ c (Multiplicative.ofAdd x) * sc g ∈ CellIwahoriSubgroup L m c ↔ (∀ i, ‖x i‖ ≤ 1) ∧ g ∈ L.dbl.SemilocalIwahoriSubgroup m := by
  rw [mem_cellIwahori_iff, coord_iff L hρ c x, PhiModuleTheory.IwahoriTorusMembership.mem_iwahori_iff_forall_place₂ L.dbl]
  simp only [blkMul1 L hsc, blkMul2 L hsc]
  constructor
  · intro H
    have hA : ∀ v, IsIwahoriMatrix₂ (L.Ov v) (L.ϖ v) (g (v, false)) := fun v i j => by
      have := H v (posB m false i) (posB m false j)
      simp only [ent_posB, Bool.false_eq_true, if_false, fromBlocks_apply₁₁, cellPerm_firstBlock_lt_iff] at this
      exact this
    have hD : ∀ v, IsIwahoriMatrix₂ (L.Ov v) (L.ϖ v) (g (v, true)) := fun v i j => by
      have := H v (posB m true i) (posB m true j)
      simp only [ent_posB, if_true, fromBlocks_apply₂₂, perm_lt_tt] at this
      exact this
    refine ⟨fun v => (lat_iff (L.mem v).1 (bad_mono L c v) (hA v) (hD v) _).mp fun i j => ?_, fun vb => ?_⟩
    · have := H v (posB m false i) (posB m true j)
      simp only [ent_posB, Bool.false_eq_true, if_false, if_true, fromBlocks_apply₁₂] at this
      exact ⟨this.1, by have := this.2.1; rwa [Matrix.neg_apply, neg_mem_iff] at this, this.2.2⟩
    · obtain ⟨v, b⟩ := vb
      cases b
      exacts [hA v, hD v]
  · rintro ⟨hL, hg⟩ v r s
    have hA := hg (v, false)
    have hD := hg (v, true)
    obtain ⟨b, i, rfl⟩ := PhiModuleTheory.LeviMonomialWeight.posB_surj m r
    obtain ⟨b', j, rfl⟩ := PhiModuleTheory.LeviMonomialWeight.posB_surj m s
    have hB := (lat_iff (L.mem v).1 (bad_mono L c v) hA hD _).mpr (hL v) i j
    cases b <;> cases b' <;>
      simp only [ent_posB, Bool.false_eq_true, if_false, if_true, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.neg_apply, neg_mem_iff, cellPerm_firstBlock_lt_iff, perm_lt_tt]
    · exact hA i j
    · exact hB
    · simp
    · exact hD i j
end
end PhiModuleTheory.AdjointIntegrality
end

open Classicality Classicality.BruhatCellStatements Matrix PhiModuleTheory.UnipotentCellStatements PhiModuleTheory.ScalarElementAdjointLimit PhiModuleTheory.BlockLatticePermutation PhiModuleTheory.BlockLatticePermutation PhiModuleTheory.AdjointIntegrality
open scoped Classical

noncomputable section
namespace PhiModuleTheory.AdjointIntegrality

theorem pUnip0 : CellUnipotentRadicalStatement := by
  intro p _ O E _ _ _ _ L m ρ hρ Γ Γ' σt σ _ _ π s ιP Pt PG ex a₀ o mm hS pr sc hpr hsc c Q hQι hQK
  obtain ⟨e, B, he, hB⟩ := hS.lat
  set T := B.trans (CoCell L m hρ c).symm with hT
  refine ⟨u_sec L hpr hsc, yCell_injective L hρ c, u_ker L hpr hρ c, u_ad L hsc hρ c,
    fun γ => by rw [hQι]; exact projection_comp_embedding_eq L hS hpr γ, fun γ => by rw [hQι]; exact u_iota_section L hS hsc γ,
    fun γ hγ h1 => hS.injU γ hγ (by rw [← hQι]; exact h1), fun x k => ?_,
    ⟨e, LinearMap.toMatrix' T.toLinearMap, he, det_unit T, fun x => ?_⟩,
    fun x g => by rw [hQK, hS.kg.1]; exact u_lev L hsc hρ c x g⟩
  · obtain ⟨q, hq⟩ := approx T x k
    have hp : (0 : ℝ) < ‖(p : ℚ_[p])‖ ^ k := by
      apply pow_pos; rw [Padic.norm_p]; exact inv_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
    have hz : ∀ l, ‖((p : ℚ_[p]) ^ k)⁻¹ * (T (fun i => (q i : ℚ_[p])) l - x l)‖ ≤ 1 := fun l => by
      rw [norm_mul, norm_inv, norm_pow]
      exact (inv_mul_le_iff₀ hp).mpr (by rw [mul_one]; exact hq l)
    refine ⟨e (Multiplicative.ofAdd q), he ▸ ⟨_, rfl⟩, fun l => padicIntOfNormLe _ (hz l), ?_⟩
    rw [hQι, iota_e L hS hpr e B he hB hρ c q]
    congr 2
    funext l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coe_padicIntOfNormLe]
    have hp0 : ((p : ℚ_[p]) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    field_simp
    ring
  · rw [hQι, iota_e L hS hpr e B he hB hρ c x, LinearMap.toMatrix'_mulVec]
    rfl
end PhiModuleTheory.AdjointIntegrality
end

open Classicality Classicality.BruhatCellStatements Matrix PhiModuleTheory.UnipotentCellStatements PhiModuleTheory.CellCoordinateIntegrality PhiModuleTheory.BlockLatticePermutation PhiModuleTheory.AdjointIntegrality
open scoped Classical

noncomputable section
namespace PhiModuleTheory.AdjointIntegrality

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
  {m : ℕ} {ρ : ℕ} (hρ : Fintype.card (UpperRightBlockIndex₂ L m) = ρ)

theorem cellCoordinates_apply (c : Cx L m) (x : Fin ρ → ℚ_[p]) (v : L.V) (i j : Fin m) : CoCell L m hρ c x v i j =
    (entryScalingFactor L m c v i j : L.K v) * ∑ k, x ((upperRightBlockIndexEquivFin L hρ).symm ⟨v, i, j, k⟩) • L.bs v k := rfl

theorem cellCoordinates_single_of_ne (c : Cx L m) (k : Fin ρ) (v : L.V) (hv : v ≠ coordinatePlace L m hρ k) :
    CoCell L m hρ c (Pi.single k 1) v = 0 := by
  ext i j
  rw [cellCoordinates_apply]
  refine (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k' _ => ?_))
  rw [Pi.single_apply, if_neg, zero_smul]
  intro h
  apply hv
  rw [coordinatePlace, ← h, Equiv.apply_symm_apply]

theorem Ad_off (c : Cx L m) (g : L.dbl.G m) (i k : Fin ρ) (h : coordinatePlace L m hρ i ≠ coordinatePlace L m hρ k) :
    AdCell L m hρ c g i k = 0 := by
  rw [Ad_apply, Co_symm_apply]
  have : adLin L m g (CoCell L m hρ c (Pi.single k 1)) (upperRightBlockIndexEquivFin L hρ i).1 = 0 := by
    change (g (_, false)).val * CoCell L m hρ c (Pi.single k 1) (upperRightBlockIndexEquivFin L hρ i).1 * (g (_, true))⁻¹.val = 0
    rw [cellCoordinates_single_of_ne L hρ c k (upperRightBlockIndexEquivFin L hρ i).1 h, Matrix.mul_zero, Matrix.zero_mul]
  rw [this]
  simp

theorem Ad_local (c : Cx L m) (g g' : L.dbl.G m) (i k : Fin ρ) (h : ∀ b, g (coordinatePlace L m hρ i, b) = g' (coordinatePlace L m hρ i, b)) :
    AdCell L m hρ c g i k = AdCell L m hρ c g' i k := by
  rw [Ad_apply, Ad_apply, Co_symm_apply, Co_symm_apply]
  have : adLin L m g (CoCell L m hρ c (Pi.single k 1)) (upperRightBlockIndexEquivFin L hρ i).1 =
      adLin L m g' (CoCell L m hρ c (Pi.single k 1)) (upperRightBlockIndexEquivFin L hρ i).1 := by
    change (g (_, false)).val * _ * (g (_, true))⁻¹.val = (g' (_, false)).val * _ * (g' (_, true))⁻¹.val
    have h0 : g ((upperRightBlockIndexEquivFin L hρ i).1, false) = g' ((upperRightBlockIndexEquivFin L hρ i).1, false) := h false
    have h1 : g ((upperRightBlockIndexEquivFin L hρ i).1, true) = g' ((upperRightBlockIndexEquivFin L hρ i).1, true) := h true
    rw [h0, h1]
  rw [this]

theorem isInCellLattice_iff_inv_factor_mul_mem (c : Cx L m) (v : L.V) (Z : Matrix (Fin m) (Fin m) (L.K v)) :
    IsInCellLattice (L.Ov v) (L.ϖ v) (isScaledEntry L m c v) Z ↔ ∀ i j, (((entryScalingFactor L m c v i j)⁻¹ : (L.K v)ˣ) : L.K v) * Z i j ∈ L.Ov v := by
  constructor
  · intro hL i j
    unfold entryScalingFactor
    by_cases hb : isScaledEntry L m c v i j
    · rw [if_pos hb, mul_comm]; exact (hL i j).2 hb
    · rw [if_neg hb, inv_one, Units.val_one, one_mul]; exact (hL i j).1
  · intro h i j
    have := h i j
    unfold entryScalingFactor at this
    by_cases hb : isScaledEntry L m c v i j
    · rw [if_pos hb] at this
      refine ⟨?_, fun _ => by rwa [mul_comm]⟩
      have h2 := mul_mem this (L.mem v).1
      rwa [mul_comm, ← mul_assoc, Units.mul_inv, one_mul] at h2
    · rw [if_neg hb, inv_one, Units.val_one, one_mul] at this
      exact ⟨this, fun h => absurd h hb⟩

theorem ad_int (c : Cx L m) (g : L.dbl.G m) (i : Fin ρ)
    (hg : ∀ Y : UpperRightBlocks L m, IsInCellLattice (L.Ov _) (L.ϖ _) (isScaledEntry L m c (coordinatePlace L m hρ i)) (Y (coordinatePlace L m hρ i)) →
      IsInCellLattice (L.Ov _) (L.ϖ _) (isScaledEntry L m c (coordinatePlace L m hρ i)) (adLin L m g Y (coordinatePlace L m hρ i))) (k : Fin ρ) :
    ‖AdCell L m hρ c g i k‖ ≤ 1 := by
  rw [Ad_apply, Co_symm_apply]
  set Y := CoCell L m hρ c (Pi.single k 1)
  have hY : IsInCellLattice (L.Ov _) (L.ϖ _) (isScaledEntry L m c (coordinatePlace L m hρ i)) (Y (coordinatePlace L m hρ i)) := by
    rw [isInCellLattice_iff_inv_factor_mul_mem]
    exact ent_mem L m hρ c Y (fun l => by rw [LinearEquiv.symm_apply_apply]; exact PhiModuleTheory.ScalarElementAdjointLimit.single_int l k) _
  have := (isInCellLattice_iff_inv_factor_mul_mem L c _ _).mp (hg Y hY)
  exact (L.int _ _).mp (this _ _) _
end
end PhiModuleTheory.AdjointIntegrality
end

end
section

open Classicality Classicality.BruhatCellStatements PhiModuleTheory.ParabolicBlockPattern PhiModuleTheory.TriangularPatternInduction PhiModuleTheory.TwistedWeylPermutation PhiModuleTheory.BlockPatternLeviProjection PhiModuleTheory.PatternIwahoriProjection
open scoped Classical Matrix

noncomputable section
namespace PhiModuleTheory.CellTripleFactorisation

variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E) {m : ℕ}

theorem exists_parabolic_iwahori_torus_factorization (o : L.V → Bool) (x : L.Par m) (hx : x ∈ CellDominantMonoid L m (cO L m o)) :
    ∃ X₁ T X₂ : L.Par m, x = X₁ * T * X₂ ∧ cj L m (cO L m o) X₁ ∈ L.SemilocalIwahoriSubgroup (2 * m) ∧ cj L m (cO L m o) X₂ ∈ L.SemilocalIwahoriSubgroup (2 * m) ∧
      ∃ a : L.V → Fin (2 * m) → ℤ, (∀ v, Antitone (a v)) ∧ cj L m (cO L m o) T = L.tor a := by
  have hIw : ∀ g, g ∈ L.SemilocalIwahoriSubgroup (2 * m) ↔ ∀ v i j, (g v).val i j ∈ L.Ov v ∧ (g v)⁻¹.val i j ∈ L.Ov v ∧
      (j < i → (g v).val i j * ((L.ϖ v)⁻¹ : (L.K v)ˣ) ∈ L.Ov v) := fun g => PhiModuleTheory.IwahoriTorusMembership.mem_iwahori_iff_forall_place₂ L g
  have hF := PhiModuleTheory.IwahoriFactorMembership.iwFac (L := L) (N := 2 * m)
  have hKp := fun g => PhiModuleTheory.IwahoriFactorMembership.mem_upperUnipotentIwahori_iff (L := L) (N := 2 * m) g
  have hx' : cj L m (cO L m o) x ∈ L.IwahoriDominantMonoid (2 * m) := hx
  obtain ⟨k, hk, t, ht, k', hk', he⟩ := (PhiModuleTheory.IwahoriTorusDoubleCoset.mem_iwahoriMonoid_iff _).1 hx'
  obtain ⟨a, ha, rfl⟩ := (PhiModuleTheory.IwahoriTorusMembership.mem_dominantTorus_iff L t).1 ht
  obtain ⟨n₁, hn₁, y₁, hy₁, rfl⟩ := hF.fac k hk
  obtain ⟨n₂, hn₂, y₂, hy₂, rfl⟩ := hF.fac k' hk'
  have ec : cj L m (cO L m o) x = n₁ * L.tor a * ((L.tor a)⁻¹ * y₁ * L.tor a * (n₂ * y₂)) := by rw [he]; group
  have eo : cj L m (cO L m o) x = n₁ * y₁ * (L.tor a * n₂ * (L.tor a)⁻¹) * L.tor a * y₂ := by rw [he]; group
  have iBc : (L.tor a)⁻¹ * y₁ * L.tor a * (n₂ * y₂) ∈ L.SemilocalIwahoriSubgroup (2 * m) := mul_mem (hF.lm (hF.cm _ ht _ hy₁)) hk'
  have iAo : n₁ * y₁ * (L.tor a * n₂ * (L.tor a)⁻¹) ∈ L.SemilocalIwahoriSubgroup (2 * m) := mul_mem hk (hF.lp (hF.cp _ ht _ hn₂))
  have up₁ := ((hKp _).1 hn₁).2
  have up₁' := ((hKp _).1 (inv_mem hn₁)).2
  have lo₂ := lowerTriangular_of_iwahoriFactorization L hIw hF _ hy₂
  have lo₂' := lowerTriangular_of_iwahoriFactorization L hIw hF _ (inv_mem hy₂)
  have pc := cj_mem_blockTriangularSubgroup L m (cO L m o) x
  have pt := inv_mem (tor_mem_blockTriangularSubgroup L m (cO L m o) a)
  set A := mixAt L o n₁ (n₁ * y₁ * (L.tor a * n₂ * (L.tor a)⁻¹)) with hA
  set B := mixAt L o ((L.tor a)⁻¹ * y₁ * L.tor a * (n₂ * y₂)) y₂ with hB
  have eAB : cj L m (cO L m o) x = A * L.tor a * B := by
    funext v
    show _ = A v * L.tor a v * B v
    cases hv : o v
    · rw [hA, hB, mix_f L o _ _ v hv, mix_f L o _ _ v hv]; exact congrFun eo v
    · rw [hA, hB, mix_t L o _ _ v hv, mix_t L o _ _ v hv]; exact congrFun ec v
  have pA : A ∈ blockTriangularSubgroup L (2 * m) (conjParabolicPattern L m (cO L m o)) := by
    apply mem_blockTriangularSubgroup_of_forall
    intro v
    cases hv : o v
    · rw [hA, mix_f L o _ _ v hv, show n₁ * y₁ * (L.tor a * n₂ * (L.tor a)⁻¹) =
        cj L m (cO L m o) x * y₂⁻¹ * (L.tor a)⁻¹ by rw [eo]; group]
      exact ((blockTriangular_of_mem_blockTriangularSubgroup L pc v).mul (blockTriangular_conjParabolicPattern_of_lower L o v hv _ fun i j h => lo₂' v (OrderDual.toDual_lt_toDual.2 h))).mul (blockTriangular_of_mem_blockTriangularSubgroup L pt v)
    · rw [hA, mix_t L o _ _ v hv]
      exact blockTriangular_conjParabolicPattern_of_upper L o v hv _ fun i j h => (up₁ v i j).1 h
  have pB : B ∈ blockTriangularSubgroup L (2 * m) (conjParabolicPattern L m (cO L m o)) := by
    apply mem_blockTriangularSubgroup_of_forall
    intro v
    cases hv : o v
    · rw [hB, mix_f L o _ _ v hv]
      exact blockTriangular_conjParabolicPattern_of_lower L o v hv _ fun i j h => lo₂ v (OrderDual.toDual_lt_toDual.2 h)
    · rw [hB, mix_t L o _ _ v hv, show (L.tor a)⁻¹ * y₁ * L.tor a * (n₂ * y₂) =
        (L.tor a)⁻¹ * n₁⁻¹ * cj L m (cO L m o) x by rw [ec]; group]
      exact ((blockTriangular_of_mem_blockTriangularSubgroup L pt v).mul (blockTriangular_conjParabolicPattern_of_upper L o v hv _ fun i j h => (up₁' v i j).1 h)).mul (blockTriangular_of_mem_blockTriangularSubgroup L pc v)
  obtain ⟨X₁, hX₁⟩ := exists_cellConj_eq_of_blockTriangular L m _ A pA
  obtain ⟨T, hT⟩ := exists_cellConj_eq_of_blockTriangular L m _ _ (tor_mem_blockTriangularSubgroup L m (cO L m o) a)
  obtain ⟨X₂, hX₂⟩ := exists_cellConj_eq_of_blockTriangular L m _ B pB
  refine ⟨X₁, T, X₂, cellConj_injective L m _ (by rw [map_mul, map_mul, hX₁, hT, hX₂]; exact eAB), ?_, ?_, a, ha, hT⟩
  · rw [hX₁]; exact placewiseMix_mem_iwahori L hIw o _ _ (hF.lp hn₁) iAo
  · rw [hX₂]; exact placewiseMix_mem_iwahori L hIw o _ _ iBc (hF.lm hy₂)
end PhiModuleTheory.CellTripleFactorisation
end

open Classicality Classicality.BruhatCellStatements Matrix PhiModuleTheory.UnipotentCellStatements PhiModuleTheory.BlockLatticePermutation PhiModuleTheory.AdjointIntegrality PhiModuleTheory.AdjointIntegrality PhiModuleTheory.IwahoriMatrixLift
open scoped Classical

noncomputable section
namespace PhiModuleTheory.CellTripleFactorisation

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
  {m : ℕ}

theorem divisibleEntry_orientedCell_iff (o : L.V → Bool) (v : L.V) (i j : Fin m) : isScaledEntry L m (cO L m o) v i j ↔ o v = false := by
  unfold isScaledEntry
  rw [PhiModuleTheory.BlockPatternLeviProjection.cellPerm_orientedCell_blockPosition, PhiModuleTheory.BlockPatternLeviProjection.cellPerm_orientedCell_blockPosition]
  cases o v <;> simp [cellBlockPosition, posB, Fin.lt_def] <;> omega

theorem divisibleEntry_orientedCell_eq (o : L.V → Bool) (v : L.V) : isScaledEntry L m (cO L m o) v = fun _ _ => o v = false := by
  funext i j; exact propext (divisibleEntry_orientedCell_iff L o v i j)

theorem isInCellLattice_const_mul_mul {K : Type} [Field K] {A : ValuationSubring K} {ϖ : Kˣ} (b : Prop) {P Q Z : Matrix (Fin m) (Fin m) K}
    (hP : ∀ i j, P i j ∈ A) (hQ : ∀ i j, Q i j ∈ A) (hZ : IsInCellLattice A ϖ (fun _ _ => b) Z) :
    IsInCellLattice A ϖ (fun _ _ => b) (P * Z * Q) := by
  intro i j
  refine ⟨mul_mem_A (mul_mem_A hP (fun a b => (hZ a b).1)) hQ i j, fun hb => ?_⟩
  have h1 : (P * Z * Q) i j * ((ϖ⁻¹ : Kˣ) : K) = (P * (((ϖ⁻¹ : Kˣ) : K) • Z) * Q) i j := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_comm]
  rw [h1]
  exact mul_mem_A (mul_mem_A hP (fun a b => by rw [Matrix.smul_apply, smul_eq_mul, mul_comm]; exact (hZ a b).2 hb)) hQ i j

theorem entries_integral_of_conj_mem_iwahori (c : Cx L m) (X : L.Par m) (hX : cj L m c X ∈ L.SemilocalIwahoriSubgroup (2 * m)) (v : L.V) (r s : Fin (2 * m)) :
    ((X : L.G (2 * m)) v).val r s ∈ L.Ov v ∧ (((X⁻¹ : L.Par m) : L.G (2 * m)) v).val r s ∈ L.Ov v :=
  ⟨((mem_cellIwahori_iff L c X).mp hX v r s).1, ((mem_cellIwahori_iff L c X).mp hX v r s).2.1⟩

theorem adjointAction_leviProjection_apply {pr : L.Par m →* L.dbl.G m} (hpr : IsPr pr) (X : L.Par m) (Y : UpperRightBlocks L m) (v : L.V) :
    adLin L m (pr X) Y v = (Matrix.of fun i j => ((X : L.G (2 * m)) v).val (posB m false i) (posB m false j)) * Y v *
      Matrix.of fun i j => (((X⁻¹ : L.Par m) : L.G (2 * m)) v).val (posB m true i) (posB m true j) := by
  change (pr X (v, false)).val * Y v * (pr X (v, true))⁻¹.val = _
  have : (pr X (v, true))⁻¹ = pr X⁻¹ (v, true) := by rw [map_inv]; rfl
  rw [this]
  congr 2 <;> ext i j <;> rw [hpr] <;> rfl

theorem pres_X (c : Cx L m) {pr : L.Par m →* L.dbl.G m} (hpr : IsPr pr) (X : L.Par m) (hX : cj L m c X ∈ L.SemilocalIwahoriSubgroup (2 * m))
    (v : L.V) (b : Prop) (Y : UpperRightBlocks L m) (hY : IsInCellLattice (L.Ov v) (L.ϖ v) (fun _ _ => b) (Y v)) :
    IsInCellLattice (L.Ov v) (L.ϖ v) (fun _ _ => b) (adLin L m (pr X) Y v) := by
  rw [adjointAction_leviProjection_apply L hpr]
  exact isInCellLattice_const_mul_mul b (fun i j => (entries_integral_of_conj_mem_iwahori L c X hX v _ _).1) (fun i j => (entries_integral_of_conj_mem_iwahori L c X hX v _ _).2) hY

theorem adLin_tor (e : L.dbl.V → Fin m → ℤ) (Y : UpperRightBlocks L m) (v : L.V) (i j : Fin m) :
    adLin L m (L.dbl.tor e) Y v i j = ((L.ϖ v ^ (e (v, false) i - e (v, true) j) : (L.K v)ˣ) : L.K v) * Y v i j := by
  change ((L.dbl.tor e (v, false)).val * Y v * (L.dbl.tor e (v, true))⁻¹.val) i j = _
  rw [PhiModuleTheory.IwahoriTorusMembership.tor_val L.dbl e, show ((L.dbl.tor e (v, true))⁻¹).val = _ from PhiModuleTheory.IwahoriTorusMembership.tor_inv_val L.dbl e (v, true),
]
  simp only [mul_diagonal, diagonal_mul]
  rw [mul_right_comm, ← Units.val_mul, ← _root_.zpow_add, ← sub_eq_add_neg]

theorem pres_tor (e : L.dbl.V → Fin m → ℤ) (v : L.V) (he : ∀ i j, 0 ≤ e (v, false) i - e (v, true) j)
    (B : Fin m → Fin m → Prop) (Y : UpperRightBlocks L m) (hY : IsInCellLattice (L.Ov v) (L.ϖ v) B (Y v)) :
    IsInCellLattice (L.Ov v) (L.ϖ v) B (adLin L m (L.dbl.tor e) Y v) := by
  intro i j
  rw [adLin_tor]
  have hz := PhiModuleTheory.IwahoriTriangularSubgroups.zpow_mem (L := L) (v := v) (he i j)
  exact ⟨mul_mem hz (hY i j).1, fun hb => by rw [mul_assoc]; exact mul_mem hz ((hY i j).2 hb)⟩
end
end PhiModuleTheory.CellTripleFactorisation
end

open Classicality Classicality.BruhatCellStatements Matrix PhiModuleTheory.UnipotentCellStatements PhiModuleTheory.BlockLatticePermutation PhiModuleTheory.AdjointIntegrality PhiModuleTheory.CellTripleFactorisation
open scoped Classical

noncomputable section
namespace PhiModuleTheory.CellTripleFactorisation

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
  {m : ℕ} {ρ : ℕ} (hρ : Fintype.card (UpperRightBlockIndex₂ L m) = ρ)

theorem u_con (o : L.V → Bool) {pr : L.Par m →* L.dbl.G m} (hpr : IsPr pr) (x : L.Par m) (hx : x ∈ CellDominantMonoid L m (cO L m o))
    (i : Fin ρ) (hi : o (coordinatePlace L m hρ i) = true) (k : Fin ρ) : ‖AdCell L m hρ (cO L m o) (pr x) i k‖ ≤ 1 := by
  obtain ⟨X₁, T, X₂, rfl, h₁, h₂, a, ha, hT⟩ := PhiModuleTheory.CellTripleFactorisation.exists_parabolic_iwahori_torus_factorization L o x hx
  apply ad_int L hρ _ _ i
  intro Y hY
  rw [divisibleEntry_orientedCell_eq] at hY ⊢
  rw [map_mul, map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
  apply pres_X L _ hpr X₁ h₁
  rw [PhiModuleTheory.BlockPatternLeviProjection.pr_eq_tor_of_cj_eq_tor L o pr hpr T a hT]
  refine pres_tor L _ _ (fun i' j' => ?_) _ _ (pres_X L _ hpr X₂ h₂ _ _ Y hY)
  simp only [cellBlockPosition, hi, if_true]
  exact sub_nonneg.mpr (ha _ (by simp [posB, Fin.le_def]; omega))

theorem u_exp (o : L.V → Bool) {pr : L.Par m →* L.dbl.G m} (hpr : IsPr pr) (x : L.Par m) (hx : x ∈ CellDominantMonoid L m (cO L m o))
    (i : Fin ρ) (hi : o (coordinatePlace L m hρ i) = false) (k : Fin ρ) : ‖AdCell L m hρ (cO L m o) (pr x)⁻¹ i k‖ ≤ 1 := by
  obtain ⟨X₁, T, X₂, rfl, h₁, h₂, a, ha, hT⟩ := PhiModuleTheory.CellTripleFactorisation.exists_parabolic_iwahori_torus_factorization L o x hx
  have h₁' : cj L m (cO L m o) X₁⁻¹ ∈ L.SemilocalIwahoriSubgroup (2 * m) := by rw [map_inv]; exact inv_mem h₁
  have h₂' : cj L m (cO L m o) X₂⁻¹ ∈ L.SemilocalIwahoriSubgroup (2 * m) := by rw [map_inv]; exact inv_mem h₂
  apply ad_int L hρ _ _ i
  intro Y hY
  rw [divisibleEntry_orientedCell_eq] at hY ⊢
  rw [map_mul, map_mul, _root_.mul_inv_rev, _root_.mul_inv_rev, ← map_inv pr X₁, ← map_inv pr X₂,
    PhiModuleTheory.BlockPatternLeviProjection.pr_eq_tor_of_cj_eq_tor L o pr hpr T a hT, PhiModuleTheory.IwahoriTriangularSubgroups.tor_inv, map_mul, map_mul, Module.End.mul_apply,
    Module.End.mul_apply]
  apply pres_X L _ hpr _ h₂'
  refine pres_tor L _ _ (fun i' j' => ?_) _ _ (pres_X L _ hpr _ h₁' _ _ Y hY)
  simp only [cellBlockPosition, hi, Bool.false_eq_true, if_false, Bool.not_false, Bool.not_true, Pi.neg_apply]
  have : posB m false j' ≤ posB m true i' := by simp [posB, Fin.le_def]; omega
  linarith [ha (coordinatePlace L m hρ i) this]

theorem u_blk (c : Cx L m) (o : L.V → Bool) (g : L.dbl.G m) (i k : Fin ρ)
    (h : ¬ (i ∈ Finset.univ.filter (fun l => o (coordinatePlace L m hρ l)) ↔ k ∈ Finset.univ.filter (fun l => o (coordinatePlace L m hρ l)))) :
    AdCell L m hρ c g i k = 0 :=
  Ad_off L hρ c g i k fun he => h (by simp [he])

theorem leviSection_leviProjection_of_blockDiagonal {pr : L.Par m →* L.dbl.G m} {sc : L.dbl.G m →* L.Par m} (hpr : IsPr pr) (hsc : IsSc sc) (x : L.Par m)
    (hx : ∀ v i j, ((x : L.G (2 * m)) v).val (posB m false i) (posB m true j) = 0) : sc (pr x) = x := by
  apply Subtype.ext; funext v; apply Units.ext; ext r s
  obtain ⟨b, i, rfl⟩ := PhiModuleTheory.LeviMonomialWeight.posB_surj m r
  obtain ⟨b', j, rfl⟩ := PhiModuleTheory.LeviMonomialWeight.posB_surj m s
  rw [hsc]
  by_cases hb : b = b'
  · subst hb; rw [if_pos rfl, hpr]
  · rw [if_neg hb]
    cases b <;> cases b'
    · exact absurd rfl hb
    · exact (hx v i j).symm
    · exact (PhiModuleTheory.WeylConjugateParabolic.par_blk L m x.2 v _ _ (by simp [posB]) (by simp [posB])).symm
    · exact absurd rfl hb

theorem u_tt (o : L.V → Bool) {pr : L.Par m →* L.dbl.G m} {sc : L.dbl.G m →* L.Par m} (hpr : IsPr pr) (hsc : IsSc sc)
    (x : L.Par m) (b : L.V → Fin (2 * m) → ℤ) (hx : cj L m (cO L m o) x = L.tor b) (t : L.dbl.G m)
    (ht : t = L.dbl.tor (fun v i => b v.1 (cellBlockPosition m (o v.1) v.2 i))) : x = sc t := by
  rw [ht, ← PhiModuleTheory.BlockPatternLeviProjection.pr_eq_tor_of_cj_eq_tor L o pr hpr x b hx, leviSection_leviProjection_of_blockDiagonal L hpr hsc x]
  intro v i j
  have h := PhiModuleTheory.TwistedWeylPermutation.cellConj_apply₂ L m (cO L m o) x v (perm m (cO L m o v) (posB m false i)) (perm m (cO L m o v) (posB m true j))
  simp only [PhiModuleTheory.TwistedWeylPermutation.twPerm, Equiv.symm_apply_apply] at h
  rw [← h, hx, PhiModuleTheory.IwahoriTorusMembership.tor_val, diagonal_apply_ne]
  intro he
  have := (perm m (cO L m o v)).injective he
  simp [posB, Fin.ext_iff] at this
  omega
end
end PhiModuleTheory.CellTripleFactorisation
end

end
section

open Matrix

noncomputable section
namespace PhiModuleTheory.UnipotentDeterminantCharacter

section field
variable {K : Type} [Field K] {m : ℕ}

def rMul (B : Matrix (Fin m) (Fin m) K) : Matrix (Fin m) (Fin m) K →ₗ[K] Matrix (Fin m) (Fin m) K where
  toFun X := X * B
  map_add' X Y := Matrix.add_mul X Y B
  map_smul' a X := Matrix.smul_mul a X B

def lMul (A : Matrix (Fin m) (Fin m) K) : Matrix (Fin m) (Fin m) K →ₗ[K] Matrix (Fin m) (Fin m) K where
  toFun X := A * X
  map_add' X Y := Matrix.mul_add A X Y
  map_smul' a X := Matrix.mul_smul A a X

theorem det_rMul (B : Matrix (Fin m) (Fin m) K) : LinearMap.det (rMul B) = B.det ^ m := by
  have h : rMul B = ((Matrix.ofLinearEquiv K : (Fin m → Fin m → K) ≃ₗ[K] Matrix (Fin m) (Fin m) K) :
      (Fin m → Fin m → K) →ₗ[K] Matrix (Fin m) (Fin m) K) ∘ₗ
      LinearMap.pi (fun i : Fin m => (Matrix.toLin' Bᵀ).comp (LinearMap.proj i)) ∘ₗ
      ((Matrix.ofLinearEquiv K : (Fin m → Fin m → K) ≃ₗ[K] Matrix (Fin m) (Fin m) K).symm :
        Matrix (Fin m) (Fin m) K →ₗ[K] (Fin m → Fin m → K)) := by
    refine LinearMap.ext fun X => ?_
    ext i j
    simp [rMul, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm, LinearMap.pi_apply, Matrix.toLin'_apply]
  rw [h, LinearMap.det_conj, LinearMap.det_pi, LinearMap.det_toLin', det_transpose, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem det_lMul (A : Matrix (Fin m) (Fin m) K) : LinearMap.det (lMul A) = A.det ^ m := by
  have h : lMul A = ((transposeLinearEquiv (Fin m) (Fin m) K K).symm : Matrix (Fin m) (Fin m) K →ₗ[K] _) ∘ₗ rMul Aᵀ ∘ₗ
      ((transposeLinearEquiv (Fin m) (Fin m) K K).symm.symm : Matrix (Fin m) (Fin m) K →ₗ[K] _) := by
    ext X i j
    simp [lMul, rMul, Matrix.mul_apply, mul_comm]
  rw [h, LinearMap.det_conj, det_rMul, det_transpose]
end field

theorem detMul {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] {m : ℕ}
    (A D : GL (Fin m) K) :
    LinearMap.det ((lMul A.val ∘ₗ rMul (D⁻¹).val).restrictScalars ℚ_[p]) =
      Algebra.norm ℚ_[p] A.val.det ^ m * (Algebra.norm ℚ_[p] D.val.det)⁻¹ ^ m := by
  rw [LinearMap.det_restrictScalars, LinearMap.det_comp, det_lMul, det_rMul, map_mul, map_pow, map_pow]
  congr 2
  have h1 : D.val.det * (D⁻¹).val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one]
  have h2 := congrArg (Algebra.norm ℚ_[p]) h1
  rw [map_mul, map_one] at h2
  exact (eq_inv_of_mul_eq_one_right h2)
end PhiModuleTheory.UnipotentDeterminantCharacter
end

open Classicality Classicality.BruhatCellStatements Matrix PhiModuleTheory.UnipotentCellStatements PhiModuleTheory.CellCoordinateIntegrality PhiModuleTheory.AdjointIntegrality PhiModuleTheory.UnipotentDeterminantCharacter
open scoped Classical

noncomputable section
namespace PhiModuleTheory.UnipotentDeterminantCharacter

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
  {m : ℕ}

def locEq (c : Cx L m) (v : L.V) : Matrix (Fin m) (Fin m) (L.K v) ≃ₗ[ℚ_[p]] (Fin m × Fin m × Fin (L.d v) → ℚ_[p]) where
  toFun Z a := (L.bs v).repr ((((entryScalingFactor L m c v a.1 a.2.1)⁻¹ : (L.K v)ˣ) : L.K v) * Z a.1 a.2.1) a.2.2
  invFun z i j := (entryScalingFactor L m c v i j : L.K v) * ∑ k, z (i, j, k) • L.bs v k
  map_add' Z W := by funext a; simp [mul_add]
  map_smul' r Z := by funext a; simp [mul_smul_comm]
  left_inv Z := by
    funext i j
    simp only [Module.Basis.sum_repr, Units.mul_inv_cancel_left]
  right_inv z := by
    funext a
    obtain ⟨i, j, k⟩ := a
    simp [Module.Basis.repr_sum_self, Finsupp.single_apply]

def cellBasisAtPlace (c : Cx L m) (v : L.V) : Module.Basis (Fin m × Fin m × Fin (L.d v)) ℚ_[p] (Matrix (Fin m) (Fin m) (L.K v)) :=
  Module.Basis.ofEquivFun (locEq L c v)

def localAdjointMap (g : L.dbl.G m) (v : L.V) : Matrix (Fin m) (Fin m) (L.K v) →ₗ[ℚ_[p]] Matrix (Fin m) (Fin m) (L.K v) :=
  (lMul (g (v, false)).val ∘ₗ rMul (g (v, true))⁻¹.val).restrictScalars ℚ_[p]

theorem localAdjointMap_apply (g : L.dbl.G m) (Y : UpperRightBlocks L m) (v : L.V) : localAdjointMap L g v (Y v) = adLin L m g Y v := by
  change (g (v, false)).val * (Y v * (g (v, true))⁻¹.val) = (g (v, false)).val * Y v * (g (v, true))⁻¹.val
  rw [Matrix.mul_assoc]

theorem Co_symm_loc {ρ : ℕ} (hρ : Fintype.card (UpperRightBlockIndex₂ L m) = ρ) (c : Cx L m) (X : UpperRightBlocks L m) (s : UpperRightBlockIndex₂ L m) :
    (CoCell L m hρ c).symm X ((upperRightBlockIndexEquivFin L hρ).symm s) = locEq L c s.1 (X s.1) s.2 := by
  have key : ∀ l, upperRightBlockIndexEquivFin L hρ l = s → (CoCell L m hρ c).symm X l = locEq L c s.1 (X s.1) s.2 := by
    rintro l rfl; rfl
  exact key _ (Equiv.apply_symm_apply _ _)

theorem Ad_blk {ρ : ℕ} (hρ : Fintype.card (UpperRightBlockIndex₂ L m) = ρ) (c : Cx L m) (g : L.dbl.G m) :
    (AdCell L m hρ c g).submatrix (upperRightBlockIndexEquivFin L hρ).symm (upperRightBlockIndexEquivFin L hρ).symm =
      blockDiagonal' fun v => LinearMap.toMatrix (cellBasisAtPlace L c v) (cellBasisAtPlace L c v) (localAdjointMap L g v) := by
  ext ⟨v, a⟩ ⟨v', a'⟩
  rw [submatrix_apply]
  by_cases hv : v = v'
  · subst hv
    rw [blockDiagonal'_apply_eq, LinearMap.toMatrix_apply, Ad_apply, Co_symm_loc]
    have hY : CoCell L m hρ c (Pi.single ((upperRightBlockIndexEquivFin L hρ).symm ⟨v, a'⟩) 1) v = cellBasisAtPlace L c v a' := by
      funext i j
      rw [cellCoordinates_apply, cellBasisAtPlace, Module.Basis.coe_ofEquivFun]
      change _ = (entryScalingFactor L m c v i j : L.K v) * ∑ k, (Function.update (0 : Fin m × Fin m × Fin (L.d v) → ℚ_[p]) a' 1 (i, j, k)) • L.bs v k
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      simp only [Pi.single_apply, Function.update_apply, Pi.zero_apply, (upperRightBlockIndexEquivFin L hρ).symm.injective.eq_iff]
      simp
    rw [← hY, cellBasisAtPlace, Module.Basis.ofEquivFun_repr_apply, localAdjointMap_apply]
  · rw [blockDiagonal'_apply_ne _ _ _ hv]
    apply Ad_off
    simpa [coordinatePlace] using hv
end
end PhiModuleTheory.UnipotentDeterminantCharacter
end

open Classicality Classicality.BruhatCellStatements Matrix PhiModuleTheory.UnipotentCellStatements PhiModuleTheory.CellCoordinateIntegrality PhiModuleTheory.CellCoordinateIntegrality PhiModuleTheory.AdjointIntegrality PhiModuleTheory.CellTripleFactorisation PhiModuleTheory.UnipotentDeterminantCharacter
  PhiModuleTheory.UnipotentDeterminantCharacter
open scoped Classical

noncomputable section
namespace PhiModuleTheory.UnipotentDeterminantCharacter

theorem det_split {R : Type} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n))
    (h : ∀ i k, i ∉ S → k ∈ S → M i k = 0) :
    M.det = (M.submatrix ((↑) : S → Fin n) (↑)).det * (M.submatrix (fun i : {a // a ∉ S} => i.1) (fun i => i.1)).det := by
  have hz : (M.submatrix (Equiv.sumCompl (· ∈ S)) (Equiv.sumCompl (· ∈ S))).toBlocks₂₁ = 0 := by
    ext i k
    exact h _ _ i.2 k.2
  rw [← det_submatrix_equiv_self (Equiv.sumCompl (· ∈ S)), ← fromBlocks_toBlocks (M.submatrix _ _), hz,
    det_fromBlocks_zero₂₁]
  rfl

theorem det_blockDiag {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] {κ : ι → Type} [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (M : ∀ i, Matrix (κ i) (κ i) R) : (blockDiagonal' M).det = ∏ i, (M i).det := by
  letI : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have hB : (blockDiagonal' M).BlockTriangular Sigma.fst := by
    rintro ⟨k, i⟩ ⟨k', j⟩ h
    exact blockDiagonal'_apply_ne M i j (ne_of_gt h)
  rw [hB.det]
  have hsq : ∀ a, (toSquareBlock (blockDiagonal' M) Sigma.fst a).det = (M a).det := by
    intro a
    have hbij : Function.Bijective (fun i : κ a => (⟨⟨a, i⟩, rfl⟩ : {x : Σ i, κ i // x.1 = a})) := by
      refine ⟨fun i j h => ?_, ?_⟩
      · have := congrArg (fun x : {x : Σ i, κ i // x.1 = a} => x.1) h
        exact sigma_mk_injective this
      · rintro ⟨⟨a', i⟩, h⟩
        obtain rfl : a' = a := h
        exact ⟨i, rfl⟩
    rw [← det_submatrix_equiv_self (Equiv.ofBijective _ hbij)]
    congr 1
    ext i j
    change blockDiagonal' M ⟨a, i⟩ ⟨a, j⟩ = M a i j
    exact blockDiagonal'_apply_eq M a i j
  simp only [hsq]
  refine Finset.prod_subset (Finset.subset_univ _) fun v _ hv => ?_
  haveI : IsEmpty (κ v) := ⟨fun i => hv (Finset.mem_image.mpr ⟨⟨v, i⟩, Finset.mem_univ _, rfl⟩)⟩
  exact det_isEmpty

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
  {m : ℕ} {ρ : ℕ} (hρ : Fintype.card (UpperRightBlockIndex₂ L m) = ρ)

theorem det_Ad (c : Cx L m) (g : L.dbl.G m) : (AdCell L m hρ c g).det = ∏ v, LinearMap.det (localAdjointMap L g v) := by
  rw [← det_submatrix_equiv_self (upperRightBlockIndexEquivFin L hρ).symm, Ad_blk, det_blockDiag]
  simp only [LinearMap.det_toMatrix]

theorem det_localAdjointMap (g : L.dbl.G m) (v : L.V) : LinearMap.det (localAdjointMap L g v) =
    Algebra.norm ℚ_[p] (g (v, false)).val.det ^ m * (Algebra.norm ℚ_[p] (g (v, true)).val.det)⁻¹ ^ m := by
  have : FiniteDimensional ℚ_[p] (L.K v) := Module.Finite.of_basis (L.bs v)
  exact detMul (K := L.K v) (g (v, false)) (g (v, true))

theorem chi_det (o : L.V → Bool) (g : L.dbl.G m) :
    ((AdCell L m hρ (cO L m o) g).submatrix (fun i : ↥(Finset.univ.filter (fun l => o (coordinatePlace L m hρ l))) => i.1)
      (fun i => i.1)).det = ((UnipotentModulusCharacter L m o g : ℚ_[p]ˣ) : ℚ_[p]) := by
  set g' : L.dbl.G m := fun vb => if o vb.1 then g vb else 1 with hg'
  set S := Finset.univ.filter (fun l => o (coordinatePlace L m hρ l)) with hS
  have h1 : (AdCell L m hρ (cO L m o) g).submatrix (fun i : ↥S => i.1) (fun i : ↥S => i.1) =
      (AdCell L m hρ (cO L m o) g').submatrix (fun i : ↥S => i.1) (fun i : ↥S => i.1) := by
    ext i k
    exact Ad_local L hρ _ g g' i k fun b => by simp [hg', (Finset.mem_filter.mp i.2).2]
  have h2 : (AdCell L m hρ (cO L m o) g').submatrix (fun i : {a // a ∉ S} => i.1) (fun i : {a // a ∉ S} => i.1) = 1 := by
    ext i k
    have hi : o (coordinatePlace L m hρ i.1) = false := by simpa [hS] using i.2
    rw [submatrix_apply, Ad_local L hρ _ g' 1 i k (fun b => by simp [hg', hi]), map_one]
    simp [one_apply, Subtype.ext_iff]
  have h3 := det_split (AdCell L m hρ (cO L m o) g') S
    (fun i k hi hk => Ad_off L hρ _ g' i k fun he => hi (by simpa [hS, he] using hk))
  rw [h2, det_one, mul_one] at h3
  rw [h1, ← h3, det_Ad, normCharacter_coe_eq_prod_norm_det, Finset.prod_filter]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [det_localAdjointMap]
  cases hv : o v <;> simp [hg', hv]
end
end PhiModuleTheory.UnipotentDeterminantCharacter
end

open Classicality Classicality.BruhatCellStatements Matrix PhiModuleTheory.UnipotentCellStatements PhiModuleTheory.CellCoordinateIntegrality PhiModuleTheory.CellCoordinateIntegrality PhiModuleTheory.CellTripleFactorisation PhiModuleTheory.UnipotentDeterminantCharacter
open scoped Classical

noncomputable section
namespace PhiModuleTheory.UnipotentDeterminantCharacter

theorem pUnip : MainCellExtremal := by
  intro p _ O E _ _ _ _ L m ρ hρ Γ Γ' σt σ _ _ π s ιP Pt PG ex a₀ o mm hS pr sc hpr hsc Q hQι hQK hQΔ hQt Pw hPι hPK
    hPΔ hPt h
  have hmem : ∀ δ ∈ Pw.Δ, ∃ x ∈ CellDominantMonoid L m (cO L m o), pr x = δ := fun δ hδ => by rw [hPΔ] at hδ; exact hδ
  refine ⟨fun δ => rfl, fun a => u_tt L o hpr hsc _ (ex a) (hQt a) _ (hPt a),
    fun δ _ i k hik => u_blk L hρ _ o δ i k hik, fun δ hδ i hi k => ?_, fun δ hδ i hi k => ?_, fun δ => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hmem δ hδ
    exact u_con L hρ o hpr x hx i (by simpa using hi) k
  · obtain ⟨x, hx, rfl⟩ := hmem δ hδ
    exact u_exp L hρ o hpr x hx i (by simpa using hi) k
  · obtain ⟨x, hx, hxδ⟩ := hmem δ δ.2
    have hdet := chi_det L hρ o (δ : L.dbl.G m)
    have hint : ‖((UnipotentModulusCharacter L m o δ : ℚ_[p]ˣ) : ℚ_[p])‖ ≤ 1 := by
      rw [← hdet]
      refine det_int _ fun i k => ?_
      rw [submatrix_apply, ← hxδ]
      exact u_con L hρ o hpr x hx i.1 (Finset.mem_filter.mp i.2).2 k.1
    have hv := val_nonneg (Units.ne_zero _) hint
    refine ⟨(((UnipotentModulusCharacter L m o δ : ℚ_[p]ˣ) : ℚ_[p]).valuation).toNat, ?_⟩
    simp only [MonoidHom.comp_apply, Submonoid.coe_subtype]
    erw [hdet]
    rw [PhiModuleTheory.CellCoordinateIntegrality.invUnitPartNormCharacter_mul_eq_pow_valuation, ← zpow_natCast, Int.toNat_of_nonneg hv]
end PhiModuleTheory.UnipotentDeterminantCharacter
end

end
section

noncomputable section
namespace Classicality

theorem cellUnipotentRadicals_holds : T.CellUnipotentRadicals :=
  PhiModuleTheory.UnipotentCellStatements.cellUnipotentRadicals_of PhiModuleTheory.CellCoordinateIntegrality.pCard PhiModuleTheory.CellCoordinateIntegrality.coordinatePlacesStatement_holds PhiModuleTheory.AdjointIntegrality.pUnip0 PhiModuleTheory.UnipotentDeterminantCharacter.pUnip
    PhiModuleTheory.CellCoordinateIntegrality.characterOnTorusFormula_holds PhiModuleTheory.CellCoordinateIntegrality.characterOnIwahoriFormula_holds PhiModuleTheory.ScalarElementAdjointLimit.pLim

end Classicality
end
end
section

open NumberField IsDedekindDomain WeilDeligneTheory.F PhiModuleTheory.PadicCompletionRank PhiModuleTheory.CompletionNormExtension AutomorphyLiftingStatement
open scoped Classical

noncomputable section
namespace PhiModuleTheory
namespace ConjugatePlaceRank
variable {l : ℕ} [Fact l.Prime] {L : Type} [Field L] [NumberField L]

lemma place_iff₂ {w : HeightOneSpectrum (𝓞 L)} (h : (l : 𝓞 L) ∈ w.asIdeal) (τ : letI := completionPadicAlgebra h; FinitePlaceCompletion w →ₐ[ℚ_[l]] Ql l)
    (a : 𝓞 L) : a ∈ w.asIdeal ↔ ‖τ (algebraMap L (FinitePlaceCompletion w) a)‖ < 1 := by
  let _ := completionPadicAlgebra h
  have ev : Valued.v (algebraMap L (FinitePlaceCompletion w) a) = w.valuation L (algebraMap (𝓞 L) L a) := val_alg w _
  constructor
  · intro ha
    refine norm_lt h τ ?_
    rw [ev, HeightOneSpectrum.valuation_lt_one_iff_mem]; exact ha
  · intro hn
    by_contra ha
    have h1 : Valued.v (algebraMap L (FinitePlaceCompletion w) a) = 1 := by
      rw [ev]
      refine le_antisymm (w.valuation_le_one a) (not_lt.1 fun hl => ha ?_)
      exact (HeightOneSpectrum.valuation_lt_one_iff_mem w a).1 hl
    have hy : algebraMap L (FinitePlaceCompletion w) a ≠ 0 := fun e => by rw [e, map_zero] at h1; exact zero_ne_one h1
    have h2 : ‖τ (algebraMap L (FinitePlaceCompletion w) a)⁻¹‖ ≤ 1 := norm_le h τ (by rw [map_inv₀, h1, inv_one])
    have h3 : τ (algebraMap L (FinitePlaceCompletion w) a) * τ (algebraMap L (FinitePlaceCompletion w) a)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hy, map_one]
    have := congrArg norm h3
    rw [norm_mul, norm_one] at this
    nlinarith [norm_nonneg (τ (algebraMap L (FinitePlaceCompletion w) a)), norm_nonneg (τ (algebraMap L (FinitePlaceCompletion w) a)⁻¹)]

lemma place_eq_of_embedding {w w' : HeightOneSpectrum (𝓞 L)} (h : (l : 𝓞 L) ∈ w.asIdeal) (h' : (l : 𝓞 L) ∈ w'.asIdeal)
    (τ : letI := completionPadicAlgebra h; FinitePlaceCompletion w →ₐ[ℚ_[l]] Ql l) (τ' : letI := completionPadicAlgebra h'; FinitePlaceCompletion w' →ₐ[ℚ_[l]] Ql l)
    (e : ∀ x : L, τ (algebraMap L (FinitePlaceCompletion w) x) = τ' (algebraMap L (FinitePlaceCompletion w') x)) : w = w' :=
  HeightOneSpectrum.ext (Ideal.ext fun a => by rw [place_iff₂ h τ, place_iff₂ h' τ', e])

variable [IsCMField L]

lemma mem_conjugatePlace_iff {w : HeightOneSpectrum (𝓞 L)} (a : 𝓞 L) :
    a ∈ (UnitaryLift.cP w).asIdeal ↔ IsCMField.ringOfIntegersComplexConj L a ∈ w.asIdeal := Iff.rfl

omit [Fact l.Prime] in
lemma natCast_mem_conjugatePlace {w : HeightOneSpectrum (𝓞 L)} (h : (l : 𝓞 L) ∈ w.asIdeal) : (l : 𝓞 L) ∈ (UnitaryLift.cP w).asIdeal := by
  rw [mem_conjugatePlace_iff, map_natCast]; exact h

lemma place_star {w w' : HeightOneSpectrum (𝓞 L)} (h : (l : 𝓞 L) ∈ w.asIdeal) (h' : (l : 𝓞 L) ∈ w'.asIdeal)
    (τ : letI := completionPadicAlgebra h; FinitePlaceCompletion w →ₐ[ℚ_[l]] Ql l) (τ' : letI := completionPadicAlgebra h'; FinitePlaceCompletion w' →ₐ[ℚ_[l]] Ql l)
    (e : ∀ x : L, τ (algebraMap L (FinitePlaceCompletion w) x) = τ' (algebraMap L (FinitePlaceCompletion w') (star x))) : w = UnitaryLift.cP w' := by
  refine HeightOneSpectrum.ext (Ideal.ext fun a => ?_)
  rw [place_iff₂ h τ, e, mem_conjugatePlace_iff, place_iff₂ h' τ']
  rw [IsCMField.coe_ringOfIntegersComplexConj]
  rfl

lemma finrank_conjugatePlace {w : HeightOneSpectrum (𝓞 L)} (h : (l : 𝓞 L) ∈ w.asIdeal) :
    (letI := completionPadicAlgebra h; Module.finrank ℚ_[l] (FinitePlaceCompletion w)) =
      (letI := completionPadicAlgebra (natCast_mem_conjugatePlace h); Module.finrank ℚ_[l] (FinitePlaceCompletion (UnitaryLift.cP w))) := by
  let _ := completionPadicAlgebra h
  let _ := completionPadicAlgebra (natCast_mem_conjugatePlace h)
  let f : FinitePlaceCompletion w →+* FinitePlaceCompletion (UnitaryLift.cP w) := UnitaryLift.cL (rfl : UnitaryLift.cP w = UnitaryLift.cP w)
  let g : FinitePlaceCompletion (UnitaryLift.cP w) →+* FinitePlaceCompletion w := UnitaryLift.cL (UnitaryLift.conjPlace_conjPlace₆ w)
  have hfg : ∀ x, g (f x) = x := UnitaryLift.cL_cL' rfl (UnitaryLift.conjPlace_conjPlace₆ w)
  have hgf : ∀ x, f (g x) = x := UnitaryLift.cL_cL' (UnitaryLift.conjPlace_conjPlace₆ w) rfl
  have hc : f.comp (padicToCompletion₂ h) = padicToCompletion₂ (natCast_mem_conjugatePlace h) :=
    LocalDegreeSum.phi_uniq (natCast_mem_conjugatePlace h) _ ((UnitaryLift.cL_cont rfl).comp (phi_cont h))
  let F : FinitePlaceCompletion w ≃ₐ[ℚ_[l]] FinitePlaceCompletion (UnitaryLift.cP w) :=
    { toFun := f
      invFun := g
      left_inv := hfg
      right_inv := hgf
      map_mul' := map_mul f
      map_add' := map_add f
      commutes' := fun q => RingHom.congr_fun hc q }
  exact F.toLinearEquiv.finrank_eq

end ConjugatePlaceRank
end PhiModuleTheory
end
end
section

open NumberField IsDedekindDomain WeilDeligneTheory.F AutomorphyLiftingStatement
open scoped Classical

noncomputable section
namespace PhiModuleTheory
namespace ConjugatePlaceRepresentative
variable {L : Type} [Field L] [NumberField L] [IsCMField L]

def representativePlace (w₀ w : HeightOneSpectrum (𝓞 L)) : HeightOneSpectrum (𝓞 L) :=
  if w = w₀ ∨ w = UnitaryLift.cP w₀ then w₀ else (UnitaryLift.chosenPlaceAbove₂ (UnitaryLift.orb w)).1

lemma orbit_conjugatePlace (w : HeightOneSpectrum (𝓞 L)) : UnitaryLift.orb (UnitaryLift.cP w) = UnitaryLift.orb w :=
  Subtype.ext (by simp only [UnitaryLift.orb, UnitaryLift.conjPlace_conjPlace₆]; exact Finset.pair_comm _ _)

lemma representativePlace_conjugatePlace (w₀ w : HeightOneSpectrum (𝓞 L)) : representativePlace w₀ (UnitaryLift.cP w) = representativePlace w₀ w := by
  unfold representativePlace
  by_cases hw : w = w₀ ∨ w = UnitaryLift.cP w₀
  · rw [if_pos hw, if_pos]
    rcases hw with hw | hw
    · exact Or.inr (hw ▸ rfl)
    · exact Or.inl (by rw [hw, UnitaryLift.conjPlace_conjPlace₆])
  · rw [if_neg hw, if_neg, orbit_conjugatePlace]
    rintro (h | h)
    · exact hw (Or.inr (by rw [← h, UnitaryLift.conjPlace_conjPlace₆]))
    · exact hw (Or.inl (by rw [← UnitaryLift.conjPlace_conjPlace₆ w, h, UnitaryLift.conjPlace_conjPlace₆]))

lemma rep_mem (w₀ w : HeightOneSpectrum (𝓞 L)) : representativePlace w₀ w = w ∨ representativePlace w₀ w = UnitaryLift.cP w := by
  unfold representativePlace
  by_cases hw : w = w₀ ∨ w = UnitaryLift.cP w₀
  · rw [if_pos hw]
    rcases hw with hw | hw
    · exact Or.inl hw.symm
    · exact Or.inr (by rw [hw, UnitaryLift.conjPlace_conjPlace₆])
  · rw [if_neg hw]
    have := (UnitaryLift.chosenPlaceAbove₂ (UnitaryLift.orb w)).2
    simp only [UnitaryLift.orb, Finset.mem_insert, Finset.mem_singleton] at this
    exact this

lemma rep_rep (w₀ w : HeightOneSpectrum (𝓞 L)) : representativePlace w₀ (representativePlace w₀ w) = representativePlace w₀ w := by
  rcases rep_mem w₀ w with h | h
  · rw [h, h]
  · rw [h, representativePlace_conjugatePlace, h]

lemma rep_self (w₀ : HeightOneSpectrum (𝓞 L)) : representativePlace w₀ w₀ = w₀ := by
  unfold representativePlace; rw [if_pos (Or.inl rfl)]

lemma cP_representativePlace {w₀ w : HeightOneSpectrum (𝓞 L)} (hr : ¬ representativePlace w₀ w = w) : UnitaryLift.cP (representativePlace w₀ w) = w := by
  rcases rep_mem w₀ w with h | h
  · exact absurd h hr
  · rw [h, UnitaryLift.conjPlace_conjPlace₆]

variable (π : ∀ w : HeightOneSpectrum (𝓞 L), (FinitePlaceCompletion w)ˣ)

def conjCompatibleUniformizer (w₀ w : HeightOneSpectrum (𝓞 L)) : (FinitePlaceCompletion w)ˣ :=
  if hr : representativePlace w₀ w = w then π w else Units.map (UnitaryLift.cL (cP_representativePlace hr)).toMonoidHom (π (representativePlace w₀ w))

lemma cL_congr {a a' b : HeightOneSpectrum (𝓞 L)} (e : a = a') (h : UnitaryLift.cP a = b) (h' : UnitaryLift.cP a' = b) :
    UnitaryLift.cL h (π a : FinitePlaceCompletion a) = UnitaryLift.cL h' (π a' : FinitePlaceCompletion a') := by
  subst e; rfl

lemma od_uniW_eq_one (hπ : ∀ w, od (π w) = 1) (w₀ w : HeightOneSpectrum (𝓞 L)) : od (conjCompatibleUniformizer π w₀ w) = 1 := by
  unfold conjCompatibleUniformizer
  split_ifs with hr
  · exact hπ w
  · rw [completion_ord_eq_iff, Units.coe_map]
    show Valued.v (DefiniteUnitaryGroup.cw (UnitaryLift.cA L) (cP_representativePlace hr) (π (representativePlace w₀ w) : FinitePlaceCompletion (representativePlace w₀ w))) = _
    rw [DefiniteUnitaryGroup.valuation_localConj, ← completion_ord_eq_iff]
    exact hπ _

lemma conjCompatibleUniformizer_conjugatePlace (w₀ w w' : HeightOneSpectrum (𝓞 L)) (hw : UnitaryLift.cP w ≠ w) (h : UnitaryLift.cP w = w') :
    (conjCompatibleUniformizer π w₀ w' : FinitePlaceCompletion w') = UnitaryLift.cL h (conjCompatibleUniformizer π w₀ w : FinitePlaceCompletion w) := by
  subst h
  unfold conjCompatibleUniformizer
  by_cases hr : representativePlace w₀ w = w
  · have hr' : ¬ representativePlace w₀ (UnitaryLift.cP w) = UnitaryLift.cP w := by rw [representativePlace_conjugatePlace, hr]; exact fun e => hw e.symm
    rw [dif_neg hr', dif_pos hr, Units.coe_map]
    exact cL_congr π (by rw [representativePlace_conjugatePlace, hr]) _ _
  · have hr' : representativePlace w₀ (UnitaryLift.cP w) = UnitaryLift.cP w := by
      rw [representativePlace_conjugatePlace]; rcases rep_mem w₀ w with e | e
      · exact absurd e hr
      · exact e
    rw [dif_pos hr', dif_neg hr, Units.coe_map]
    show (π (UnitaryLift.cP w) : FinitePlaceCompletion (UnitaryLift.cP w)) = UnitaryLift.cL rfl (UnitaryLift.cL (cP_representativePlace hr) (π (representativePlace w₀ w) : FinitePlaceCompletion (representativePlace w₀ w)))
    rw [cL_congr π (show representativePlace w₀ w = UnitaryLift.cP w by rwa [representativePlace_conjugatePlace] at hr') (cP_representativePlace hr) (UnitaryLift.conjPlace_conjPlace₆ w)]
    exact (UnitaryLift.cL_cL' (UnitaryLift.conjPlace_conjPlace₆ w) rfl _).symm

end ConjugatePlaceRepresentative
end PhiModuleTheory
end
end
