import Mathlib
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.PurityStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.SteinbergForms
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.UnramifiedCharacterNorm
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.IsomorphismInvariance
section

open scoped Matrix Kronecker

set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility.AdjointKroneckerConj
variable {F : Type} [Field F] [CharZero F]

def slTr (F : Type) [Field F] : Submodule F (Matrix (Fin 2) (Fin 2) F) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin 2) F F)

theorem mem_slTr {X : Matrix (Fin 2) (Fin 2) F} : X ∈ slTr F ↔ X.trace = 0 := Iff.rfl

theorem finrank_mat : Module.finrank F (Matrix (Fin 2) (Fin 2) F) = 4 := by
  simp [Module.finrank_matrix]

theorem finrank_traceZero_eq_three : Module.finrank F (slTr F) = 3 := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin 2) F F)
  have hr : LinearMap.range (Matrix.traceLinearMap (Fin 2) F F) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    refine ⟨Matrix.diagonal fun i => if i = 0 then c else 0, ?_⟩
    simp [Matrix.trace]
  rw [hr, finrank_top, Module.finrank_self, finrank_mat] at h
  change Module.finrank F (slTr F) = 3
  unfold slTr
  omega

theorem trace_conj (b : GL (Fin 2) F) (X : Matrix (Fin 2) (Fin 2) F) :
    (b.val * X * b⁻¹.val).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have : (b⁻¹.val * b.val) = 1 := by
    exact Units.inv_mul b
  rw [this, Matrix.one_mul]

theorem conj_mem_traceZero (b : GL (Fin 2) F) {X : Matrix (Fin 2) (Fin 2) F} (h : X ∈ slTr F) :
    b.val * X * b⁻¹.val ∈ slTr F := by
  rw [mem_slTr, trace_conj]; exact h

variable {ι : Type} {S : Set ι} {a b : ι → GL (Fin 2) F} {W : Submodule F (Matrix (Fin 2) (Fin 2) F)}
  {f : W →ₗ[F] Matrix (Fin 2) (Fin 2) F}

def IsAdjointZeroIrreducibleOn (S : Set ι) (b : ι → GL (Fin 2) F) : Prop := ∀ W' : Submodule F (Matrix (Fin 2) (Fin 2) F),
  (∀ X ∈ W', X.trace = 0) → (∀ g ∈ S, ∀ X ∈ W', (b g).val * X * (b g)⁻¹.val ∈ W') → W' = ⊥ ∨ ∀ X, X.trace = 0 → X ∈ W'

def IsStableEquivariantOn (S : Set ι) (a b : ι → GL (Fin 2) F) (W : Submodule F (Matrix (Fin 2) (Fin 2) F))
    (f : W →ₗ[F] Matrix (Fin 2) (Fin 2) F) : Prop :=
  ∀ g ∈ S, ∀ X : W, ∃ h : (b g).val * X.1 * (b g)⁻¹.val ∈ W, f ⟨_, h⟩ = (a g).val * f X * (a g)⁻¹.val

theorem range_eq (hr : ∀ X, X.trace = 0 ↔ X ∈ LinearMap.range f) : LinearMap.range f = slTr F := by
  ext X; rw [mem_slTr, hr]

theorem three_le (hr : ∀ X, X.trace = 0 ↔ X ∈ LinearMap.range f) : 3 ≤ Module.finrank F W := by
  have h := LinearMap.finrank_range_le f
  rw [range_eq hr, finrank_traceZero_eq_three] at h
  exact h

theorem traceZero_le_of_equivariant (hr : ∀ X, X.trace = 0 ↔ X ∈ LinearMap.range f) (hst : IsStableEquivariantOn S a b W f) (hirr : IsAdjointZeroIrreducibleOn S b) :
    slTr F ≤ W := by
  rcases hirr (slTr F ⊓ W) (fun X hX => hX.1) (fun g hg X hX => ⟨conj_mem_traceZero _ hX.1, (hst g hg ⟨X, hX.2⟩).1⟩) with h | h
  · exfalso
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (slTr F) W
    have h2 := Submodule.finrank_le (slTr F ⊔ W)
    rw [h, finrank_bot, finrank_traceZero_eq_three] at h1
    rw [finrank_mat] at h2
    have := three_le hr
    omega
  · intro X hX
    exact (h X hX).2

theorem fz_inj (hr : ∀ X, X.trace = 0 ↔ X ∈ LinearMap.range f) (hst : IsStableEquivariantOn S a b W f) (hirr : IsAdjointZeroIrreducibleOn S b) :
    Function.Injective (f ∘ₗ Submodule.inclusion (traceZero_le_of_equivariant hr hst hirr)) := by
  set hle := traceZero_le_of_equivariant hr hst hirr
  set f₀ := f ∘ₗ Submodule.inclusion hle with hf₀
  have hf₀a : ∀ Y : slTr F, f₀ Y = f ⟨Y.1, hle Y.2⟩ := fun Y => rfl
  rcases hirr ((LinearMap.ker f₀).map (slTr F).subtype)
    (fun X hX => by obtain ⟨Y, -, rfl⟩ := hX; exact Y.2)
    (fun g hg X hX => by
      obtain ⟨Y, hY, rfl⟩ := hX
      refine ⟨⟨_, conj_mem_traceZero (b g) Y.2⟩, ?_, rfl⟩
      have hY' : f₀ Y = 0 := hY
      show f₀ _ = 0
      obtain ⟨h, he⟩ := hst g hg ⟨Y.1, hle Y.2⟩
      rw [hf₀a]
      change f ⟨_, h⟩ = 0
      rw [he, ← hf₀a, hY', Matrix.mul_zero, Matrix.zero_mul]) with h | h
  · rw [← LinearMap.ker_eq_bot]
    rw [eq_bot_iff]
    intro Y hY
    have : (Y : Matrix (Fin 2) (Fin 2) F) ∈ (LinearMap.ker f₀).map (slTr F).subtype := ⟨Y, hY, rfl⟩
    rw [h, Submodule.mem_bot] at this
    rw [Submodule.mem_bot]
    exact Subtype.ext this
  · exfalso
    have hL : Submodule.comap W.subtype (slTr F) ≤ LinearMap.ker f := by
      intro Z hZ
      obtain ⟨Y, hY, hYZ⟩ := h Z.1 hZ
      have hY' : f₀ Y = 0 := hY
      show f Z = 0
      have : Z = ⟨Y.1, hle Y.2⟩ := Subtype.ext hYZ.symm
      rw [this, ← hf₀a, hY']
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    have h2 := Submodule.finrank_mono hL
    have h3 := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
    have h4 := Submodule.finrank_le W
    rw [range_eq hr, finrank_traceZero_eq_three] at h1
    rw [finrank_traceZero_eq_three] at h3
    rw [finrank_mat] at h4
    omega

theorem trace_prj (X : Matrix (Fin 2) (Fin 2) F) :
    (X - (2⁻¹ : F) • (Matrix.traceLinearMap (Fin 2) F F X • (1 : Matrix (Fin 2) (Fin 2) F))).trace = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one]
  simp only [Matrix.traceLinearMap_apply, Fintype.card_fin, smul_eq_mul]
  push_cast
  field_simp
  ring

def traceZeroProjection (F : Type) [Field F] [CharZero F] : Matrix (Fin 2) (Fin 2) F →ₗ[F] slTr F :=
  LinearMap.codRestrict (slTr F) (LinearMap.id - (2⁻¹ : F) •
    (Matrix.traceLinearMap (Fin 2) F F).smulRight (1 : Matrix (Fin 2) (Fin 2) F)) fun X => trace_prj X

theorem prj_val (X : Matrix (Fin 2) (Fin 2) F) :
    (traceZeroProjection F X).1 = X - (2⁻¹ : F) • (X.trace • (1 : Matrix (Fin 2) (Fin 2) F)) := rfl

theorem conj_smul_one (b : GL (Fin 2) F) (c : F) :
    b.val * (c • (1 : Matrix (Fin 2) (Fin 2) F)) * b⁻¹.val = c • 1 := by
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Units.mul_inv]

theorem trace_smul_one (c : F) : (c • (1 : Matrix (Fin 2) (Fin 2) F)).trace = 2 * c := by
  rw [Matrix.trace_smul, Matrix.trace_one]; simp [mul_comm]

def traceZeroExtension (hle : slTr F ≤ W) (f : W →ₗ[F] Matrix (Fin 2) (Fin 2) F) :
    Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 2) (Fin 2) F :=
  f ∘ₗ Submodule.inclusion hle ∘ₗ traceZeroProjection F +
    (2⁻¹ : F) • (Matrix.traceLinearMap (Fin 2) F F).smulRight (1 : Matrix (Fin 2) (Fin 2) F)

theorem traceZeroExtension_apply (hle : slTr F ≤ W) (X : Matrix (Fin 2) (Fin 2) F) :
    traceZeroExtension hle f X = f ⟨(traceZeroProjection F X).1, hle (traceZeroProjection F X).2⟩ + (2⁻¹ : F) • (X.trace • (1 : Matrix (Fin 2) (Fin 2) F)) := rfl

theorem traceZeroExtension_injective (hr : ∀ X, X.trace = 0 ↔ X ∈ LinearMap.range f) (hst : IsStableEquivariantOn S a b W f) (hirr : IsAdjointZeroIrreducibleOn S b) :
    Function.Injective (traceZeroExtension (traceZero_le_of_equivariant hr hst hirr) f) := by
  set hle := traceZero_le_of_equivariant hr hst hirr
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro X hX
  have h0 : traceZeroExtension hle f X = 0 := hX
  rw [traceZeroExtension_apply] at h0
  have htr : (f ⟨(traceZeroProjection F X).1, hle (traceZeroProjection F X).2⟩).trace = 0 := (hr _).2 ⟨_, rfl⟩
  have ht : X.trace = 0 := by
    have := congrArg Matrix.trace h0
    rw [Matrix.trace_add, htr, Matrix.trace_zero, smul_smul, trace_smul_one] at this
    have h2 : (2 : F) ≠ 0 := two_ne_zero
    field_simp at this
    simpa using this
  rw [ht, zero_smul, smul_zero, add_zero] at h0
  have hinj := fz_inj hr hst hirr
  have hp : traceZeroProjection F X = 0 := hinj (by rw [map_zero]; exact h0)
  have hv := prj_val X
  rw [hp, ht, zero_smul, smul_zero, sub_zero] at hv
  rw [Submodule.mem_bot]
  exact hv.symm

theorem traceZeroExtension_conj (hle : slTr F ≤ W) (hst : IsStableEquivariantOn S a b W f) {g : ι} (hg : g ∈ S) (X : Matrix (Fin 2) (Fin 2) F) :
    traceZeroExtension hle f ((b g).val * X * (b g)⁻¹.val) = (a g).val * traceZeroExtension hle f X * (a g)⁻¹.val := by
  rw [traceZeroExtension_apply, traceZeroExtension_apply, trace_conj]
  obtain ⟨h, he⟩ := hst g hg ⟨(traceZeroProjection F X).1, hle (traceZeroProjection F X).2⟩
  have hv : (traceZeroProjection F ((b g).val * X * (b g)⁻¹.val)).1 = (b g).val * (traceZeroProjection F X).1 * (b g)⁻¹.val := by
    rw [prj_val, prj_val, trace_conj, Matrix.mul_sub, Matrix.sub_mul]
    simp only [smul_smul]
    rw [conj_smul_one]
  have he' : f ⟨(traceZeroProjection F ((b g).val * X * (b g)⁻¹.val)).1, hle (traceZeroProjection F _).2⟩ = f ⟨_, h⟩ := by
    congr 1; exact Subtype.ext hv
  rw [he', he, Matrix.mul_add, Matrix.add_mul]
  simp only [smul_smul]
  rw [conj_smul_one]

theorem psi_ex (hr : ∀ X, X.trace = 0 ↔ X ∈ LinearMap.range f) (hst : IsStableEquivariantOn S a b W f) (hirr : IsAdjointZeroIrreducibleOn S b) :
    ∃ ψ : Matrix (Fin 2) (Fin 2) F ≃ₗ[F] Matrix (Fin 2) (Fin 2) F, ∀ g ∈ S, ∀ X,
      ψ ((b g).val * X * (b g)⁻¹.val) = (a g).val * ψ X * (a g)⁻¹.val :=
  ⟨LinearEquiv.ofInjectiveEndo _ (traceZeroExtension_injective hr hst hirr), fun _ hg X => by
    exact traceZeroExtension_conj _ hst hg X⟩

omit [CharZero F] in
def rowMajorVecEquiv (F : Type) [Field F] : Matrix (Fin 2) (Fin 2) F ≃ₗ[F] (Fin (2 * 2) → F) where
  toFun X k := X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun v i j := v (finProdFinEquiv (i, j))
  map_add' X Y := rfl
  map_smul' c X := rfl
  left_inv X := by ext i j; simp
  right_inv v := by ext k; simp

def kroneckerAdjoint (M : GL (Fin 2) F) : Matrix (Fin (2 * 2)) (Fin (2 * 2)) F :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (M.val ⊗ₖ M⁻¹.valᵀ)

theorem kron_mulVec (M B X : Matrix (Fin 2) (Fin 2) F) :
    Matrix.reindex finProdFinEquiv finProdFinEquiv (M ⊗ₖ B) *ᵥ rowMajorVecEquiv F X = rowMajorVecEquiv F (M * X * Bᵀ) := by
  funext k
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  change ∑ x, _ * X (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 =
    (M * X * Bᵀ) (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun q : Fin 2 × Fin 2 => M (finProdFinEquiv.symm k).1 q.1 * B (finProdFinEquiv.symm k).2 q.2 * X q.1 q.2)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply]
  ring

theorem kroneckerAdjoint_mulVec (M : GL (Fin 2) F) (X : Matrix (Fin 2) (Fin 2) F) :
    kroneckerAdjoint M *ᵥ rowMajorVecEquiv F X = rowMajorVecEquiv F (M.val * X * M⁻¹.val) := by
  rw [kroneckerAdjoint, kron_mulVec, Matrix.transpose_transpose]

theorem exists_kroneckerAdjoint_conj (ψ : Matrix (Fin 2) (Fin 2) F ≃ₗ[F] Matrix (Fin 2) (Fin 2) F)
    (hψ : ∀ g ∈ S, ∀ X, ψ ((b g).val * X * (b g)⁻¹.val) = (a g).val * ψ X * (a g)⁻¹.val) :
    ∃ Z : GL (Fin (2 * 2)) F, ∀ g ∈ S, kroneckerAdjoint (a g) = Z.val * kroneckerAdjoint (b g) * Z⁻¹.val := by
  let L : (Fin (2 * 2) → F) ≃ₗ[F] (Fin (2 * 2) → F) := (rowMajorVecEquiv F).symm.trans (ψ.trans (rowMajorVecEquiv F))
  let Z : GL (Fin (2 * 2)) F := ⟨LinearMap.toMatrix' L.toLinearMap, LinearMap.toMatrix' L.symm.toLinearMap,
    by rw [← LinearMap.toMatrix'_comp]; simp, by rw [← LinearMap.toMatrix'_comp]; simp⟩
  refine ⟨Z, fun g hg => ?_⟩
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v => ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hZ : ∀ w, Z.val *ᵥ w = L w := fun w => LinearMap.toMatrix'_mulVec _ w
  have hZi : ∀ w, Z⁻¹.val *ᵥ w = L.symm w := fun w => LinearMap.toMatrix'_mulVec _ w
  rw [hZi]
  have h1 : L.symm v = rowMajorVecEquiv F (ψ.symm ((rowMajorVecEquiv F).symm v)) := rfl
  rw [h1, kroneckerAdjoint_mulVec, hZ]
  have h2 : L (rowMajorVecEquiv F ((b g).val * ψ.symm ((rowMajorVecEquiv F).symm v) * (b g)⁻¹.val)) =
      rowMajorVecEquiv F (ψ ((b g).val * ψ.symm ((rowMajorVecEquiv F).symm v) * (b g)⁻¹.val)) := by
    simp [L]
  rw [h2, hψ g hg, LinearEquiv.apply_symm_apply]
  conv_lhs => rw [← (rowMajorVecEquiv F).apply_symm_apply v]
  rw [kroneckerAdjoint_mulVec]

theorem kroneckerAdjoint_conj (hr : ∀ X, X.trace = 0 ↔ X ∈ LinearMap.range f) (hst : IsStableEquivariantOn S a b W f) (hirr : IsAdjointZeroIrreducibleOn S b) :
    ∃ Z : GL (Fin (2 * 2)) F, ∀ g ∈ S, kroneckerAdjoint (a g) = Z.val * kroneckerAdjoint (b g) * Z⁻¹.val :=
  let ⟨_, hψ⟩ := psi_ex hr hst hirr
  exists_kroneckerAdjoint_conj _ hψ

end SemistableCompatibility.AdjointKroneckerConj
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial

noncomputable section
namespace SemistableCompatibility.IsoOfNotSeparated
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F
variable {p : ℕ} [Fact p.Prime]

theorem tau_two {F : Type} [Field F] (u : GL (Fin 2) F) :
    u.val.trace * u⁻¹.val.trace = u.val.trace ^ 2 / u.val.det := by
  have hd : u.val.det ≠ 0 := (Matrix.isUnits_det_units u).ne_zero
  rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
  simp only [Matrix.trace_smul, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul]
  field_simp
  ring

def traceDetSeparatingPoly (p : ℕ) [Fact p.Prime] : MvPolynomial ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) (Ql p) :=
  let x : Fin 2 → Fin 2 → MvPolynomial ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) (Ql p) :=
    fun i j => MvPolynomial.X (Sum.inl (i, j))
  let y : Fin 2 → Fin 2 → MvPolynomial ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) (Ql p) :=
    fun i j => MvPolynomial.X (Sum.inr (i, j))
  ((x 0 0 + x 1 1) ^ 2 - 4 * (x 0 0 * x 1 1 - x 0 1 * x 1 0)) *
    ((x 0 0 + x 1 1) ^ 2 * (y 0 0 * y 1 1 - y 0 1 * y 1 0) - (y 0 0 + y 1 1) ^ 2 * (x 0 0 * x 1 1 - x 0 1 * x 1 0))

theorem eval_traceDetSeparatingPoly (M M' : Matrix (Fin 2) (Fin 2) (Ql p)) :
    MvPolynomial.eval (co2 M M') (traceDetSeparatingPoly p) = (M.trace ^ 2 - 4 * M.det) * (M.trace ^ 2 * M'.det - M'.trace ^ 2 * M.det) := by
  simp [traceDetSeparatingPoly, co2, Matrix.trace_fin_two, Matrix.det_fin_two]

theorem rep_one {K : Fld} {A : Rep 2 (Ol p)} (hA : IsRep (Gal K) A) : A 1 = 1 := by
  have h := hA.1 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at h
  exact (mul_eq_left.mp h.symm)

theorem gen_one {K : Fld} {A : Rep 2 (Ol p)} (hA : IsRep (Gal K) A) : gen A 1 = 1 := by
  simp [gen, rep_one hA]

theorem rep_inv {K : Fld} {A : Rep 2 (Ol p)} (hA : IsRep (Gal K) A) {h : G} (hh : h ∈ Gal K) :
    gen A h⁻¹ = (gen A h)⁻¹ := by
  have e := hA.1 h hh h⁻¹ (inv_mem hh)
  rw [mul_inv_cancel, rep_one hA] at e
  have : A h⁻¹ = (A h)⁻¹ := eq_inv_of_mul_eq_one_right e.symm
  simp [gen, this]

theorem tau_eq {K : Fld} {A : Rep 2 (Ol p)} (hA : IsRep (Gal K) A) {h : G} (hh : h ∈ Gal K) :
    tau A h = (gen A h).val.trace ^ 2 / (gen A h).val.det := by
  rw [tau, rep_inv hA hh, tau_two]

theorem det_ne {A : Rep 2 (Ol p)} (h : G) : (gen A h).val.det ≠ 0 :=
  (Matrix.isUnits_det_units (gen A h)).ne_zero

theorem eval_zero {K : Fld} {A A' : Rep 2 (Ol p)} (hA : IsRep (Gal K) A) (hA' : IsRep (Gal K) A') {h : G}
    (hh : h ∈ Gal K) (ht : tau A h ≠ 4 → tau A h = tau A' h) :
    MvPolynomial.eval (co2 (gen A h).val (gen A' h).val) (traceDetSeparatingPoly p) = 0 := by
  rw [eval_traceDetSeparatingPoly]
  rw [tau_eq hA hh, tau_eq hA' hh] at ht
  have hd := det_ne (A := A) h
  have hd' := det_ne (A := A') h
  by_cases h4 : (gen A h).val.trace ^ 2 / (gen A h).val.det = 4
  · rw [div_eq_iff hd] at h4
    rw [h4]; ring
  · have := ht h4
    rw [div_eq_div_iff hd hd'] at this
    rw [this]; ring

theorem eps_one : eps p (1 : G) = 1 := by
  have e : AlgEquiv.toRingEquiv (1 : G) = 1 := rfl
  simp [eps, e]

theorem gal_sup {K N : Fld} {g : G} (hg : g ∈ Gal (K ⊔ N)) : g ∈ Gal K :=
  IntermediateField.fixingSubgroup_antitone le_sup_left hg

theorem not_dens {K : Fld} {A A' : Rep 2 (Ol p)} (hA : IsRep (Gal K) A) (hA' : IsRep (Gal K) A')
    (hs : ¬ DeRhamReciprocity.F.Sep K A A') (hD : Dens K A A') : False := by
  unfold DeRhamReciprocity.F.Sep at hs
  push Not at hs
  obtain ⟨N, hN, hv⟩ := hs
  have h1 : (1 : G) ∈ CyclotomicTowerGalois p (K ⊔ N) := ⟨one_mem _, eps_one⟩
  let s : Matrix (Fin 2) (Fin 2) (Ql p) := !![2, 0; 0, 2⁻¹]
  have hsd : s.det = 1 := by simp [s, Matrix.det_fin_two]
  have := hD N hN 1 (one_mem _) (traceDetSeparatingPoly p) (fun g hg => by
    rw [one_mul]
    exact eval_zero hA hA' (gal_sup hg.1) (hv g hg.1)) 1 h1 s hsd
  rw [one_mul, gen_one hA, gen_one hA', Units.val_one, Matrix.one_mul, eval_traceDetSeparatingPoly] at this
  simp [s, Matrix.trace_fin_two, Matrix.det_fin_two] at this
  norm_num at this

theorem iso_of_not_sep (h0 : DeRhamReciprocity.JointDensityDichotomy) (h1 : DeRhamReciprocity.JointDensityByDimension) {K : Fld} {A A' : Rep 2 (Ol p)} (hK : FiniteDimensional ℚ K)
    (hA : IsRep (Gal K) A) (hA' : IsRep (Gal K) A') (bA : HasBigAdjointImage K A) (bA' : HasBigAdjointImage K A') (hs : ¬ DeRhamReciprocity.F.Sep K A A') :
    ∃ N : Fld, K ≤ N ∧ FiniteDimensional ℚ N ∧ ∃ Z : GL (Fin (2 * 2)) (Ql p), ∀ g ∈ Gal N,
      AdjointKroneckerConj.kroneckerAdjoint (gen A g) = Z.val * AdjointKroneckerConj.kroneckerAdjoint (gen A' g) * Z⁻¹.val := by
  obtain ⟨-, N, hKN, hN, hirr, hsc⟩ := bA
  rcases h0 p 2 2 K N A A' le_rfl hKN hN hA hA' hirr hsc with hD | ⟨W, f, -, hr, hst⟩
  · exact (not_dens hA hA' hs hD).elim
  · have hirr' := ((h1 h0 p 2 2 K A' A hK hA' hA bA').2.2.2 N hKN hN).1
    exact ⟨N, hKN, hN, AdjointKroneckerConj.kroneckerAdjoint_conj (S := (Gal N : Set G)) (a := gen A) (b := gen A') hr hst hirr'⟩

end SemistableCompatibility.IsoOfNotSeparated
end
end
section

open scoped TensorProduct Matrix Kronecker
open PadicHodge Polynomial

namespace SemistableCompatibility.AdjointHodgeTateContradiction
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def rankTwoDualRep (ρ : LRep p 2) : LRep p 2 := fun γ =>
  ⟨(ρ γ)⁻¹.valᵀ, (ρ γ).valᵀ, by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩

theorem kroneckerAdjoint_det (M : GL (Fin 2) (Qp p)) : IsUnit (AdjointKroneckerConj.kroneckerAdjoint M).det := by
  rw [AdjointKroneckerConj.kroneckerAdjoint, Matrix.det_reindex_self, Matrix.det_kronecker]
  exact ((Matrix.isUnits_det_units M).pow _).mul ((Matrix.isUnits_det_units (rankTwoDualRep (fun _ => M) 1)).pow _)

def adjointLocalRep (ρ : LRep p 2) : LRep p (2 * 2) := fun γ => Matrix.nonsingInvUnit (AdjointKroneckerConj.kroneckerAdjoint (ρ γ)) (kroneckerAdjoint_det (ρ γ))

theorem adjointLocalRep_val (ρ : LRep p 2) (γ : Γ p) : (adjointLocalRep ρ γ).val = AdjointKroneckerConj.kroneckerAdjoint (ρ γ) := rfl

theorem adjointLocalRep_val_eq_reindex_kronecker (ρ : LRep p 2) (γ : Γ p) :
    (adjointLocalRep ρ γ).val = Matrix.reindex finProdFinEquiv finProdFinEquiv ((ρ γ).val ⊗ₖ (rankTwoDualRep ρ γ).val) := rfl

theorem adjointLocalRep_val_eq_kronecker_dualL (ρ : LRep p 2) (γ : Γ p) : (adjointLocalRep ρ γ).val = reindexedKronecker₂ (ρ γ).val (rankTwoDualRep ρ γ).val := rfl

theorem ht_ad (hLL : PadicHodge.T.HodgeTateDeRhamProperties p) {H : Subgroup (Γ p)} {ρ : LRep p 2} (hd : DeR H ρ) {a b : ℤ}
    (hh : HasHT H ρ 1 {a, b}) : IsHodgeTateLocal H (adjointLocalRep ρ) ∧
      HasHT H (adjointLocalRep ρ) 1 (({a, b} : Multiset ℤ).bind fun x => (({a, b} : Multiset ℤ).map fun y => -y).map (x + ·)) := by
  have hdu := hLL.dual 2 H ρ (rankTwoDualRep ρ) (fun _ _ => rfl)
  have hten := hLL.tens 2 2 H ρ (rankTwoDualRep ρ) (adjointLocalRep ρ) (fun _ _ => rfl)
  have htl := hLL.hodgeTateOfDeRham _ _ _ hd
  obtain ⟨htl', hmap⟩ := hdu.2.2 htl
  obtain ⟨hA, hf⟩ := hten.2.2 htl htl'
  exact ⟨hA, hf 1 _ _ hh (hmap 1 _ hh)⟩

theorem crys_ad (hLL : PadicHodge.T.HodgeTateDeRhamProperties p) {H : Subgroup (Γ p)} {ρ : LRep p 2} (hc : Crys H ρ) : Crys H (adjointLocalRep ρ) :=
  (hLL.tens 2 2 H ρ (rankTwoDualRep ρ) (adjointLocalRep ρ) (fun _ _ => rfl)).1 hc ((hLL.dual 2 H ρ (rankTwoDualRep ρ) (fun _ _ => rfl)).1 hc)

theorem wd_ad (hW : SemistableCompatibility.T.WeilDeligneLaws p) {H : Subgroup (Γ p)} {ρ : LRep p 2} {r : Γ p → Matrix (Fin 2) (Fin 2) (Qp p)}
    {N : Matrix (Fin 2) (Fin 2) (Qp p)} (h : IsWeilDeligneRepOf H ρ r N) :
    IsWeilDeligneRepOf H (adjointLocalRep ρ) (fun g => reindexedKronecker₂ (r g) (r g)⁻¹ᵀ) (reindexedKronecker₂ N 1 + reindexedKronecker₂ 1 (-Nᵀ)) :=
  hW.tens 2 2 H ρ (rankTwoDualRep ρ) (adjointLocalRep ρ) r N _ _ (fun _ _ => rfl) h (hW.dual 2 H ρ (rankTwoDualRep ρ) r N (fun _ _ => rfl) h)

theorem res_one (hLL : PadicHodge.T.HodgeTateDeRhamProperties p) {n : ℕ} {H H' : Subgroup (Γ p)} {ρ ρ' : LRep p n} (X : GL (Fin n) (Qp p))
    (hop : IsOpen (H' : Set (Γ p))) (hle : H' ≤ H) (hc : ∀ g ∈ H', ρ' g = X * ρ g * X⁻¹) :
    (Crys H ρ → Crys H' ρ') ∧ (IsHodgeTateLocal H ρ → ∀ M, HasHT H ρ 1 M → HasHT H' ρ' 1 M) ∧
      ∀ r N, IsWeilDeligneRepOf H ρ r N → IsWeilDeligneRepOf H' ρ' r N := by
  have h := hLL.res n H H' ρ ρ' X 1 hop (fun g hg => by simpa using hle hg) (fun g hg => by simpa using hc g hg)
  refine ⟨h.1, fun hH M hM => ?_, fun r N hr => by simpa using h.2.2.2.2 r N hr⟩
  have := (h.2.2.2.1 hH).2 1 M
  rw [one_mul] at this
  exact this.1 hM

theorem adjoint_jordanBlock_ne_zero : reindexedKronecker₂ (((jordanBlock₂ 2).map (Int.castRingHom (Qp p)))) (1 : Matrix (Fin 2) (Fin 2) (Qp p)) +
    reindexedKronecker₂ 1 (-((jordanBlock₂ 2).map (Int.castRingHom (Qp p)))ᵀ) ≠ 0 := by
  intro h
  have := congrFun (congrFun h (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)))) (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)))
  simp [reindexedKronecker₂, Matrix.reindex_apply, Matrix.submatrix_apply, jordanBlock₂] at this

theorem abs_of_bind {a b a' b' : ℤ}
    (h : (({a, b} : Multiset ℤ).bind fun x => (({a, b} : Multiset ℤ).map fun y => -y).map (x + ·)) =
      ({a', b'} : Multiset ℤ).bind fun x => (({a', b'} : Multiset ℤ).map fun y => -y).map (x + ·)) :
    |a - b| = |a' - b'| := by
  have h1 : a - b ∈ (({a, b} : Multiset ℤ).bind fun x => (({a, b} : Multiset ℤ).map fun y => -y).map (x + ·)) := by
    simp; omega
  have h2 : a' - b' ∈ (({a', b'} : Multiset ℤ).bind fun x => (({a', b'} : Multiset ℤ).map fun y => -y).map (x + ·)) := by
    simp; omega
  rw [h] at h1
  rw [← h] at h2
  simp at h1 h2
  rw [abs_eq_abs]
  omega

theorem ht_uniq {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {γ : Γ p} {M M' : Multiset ℤ} (h : HasHT H ρ γ M)
    (h' : HasHT H ρ γ M') : M = M' :=
  Multiset.ext.mpr fun i => (h i).trans (h' i).symm

open CharactersWithLocalConditions AutomorphyLiftingStatement in
theorem loc_false (hLL : PadicHodge.T.HodgeTateDeRhamProperties p) (hW : SemistableCompatibility.T.WeilDeligneLaws p) (hLW : PadicHodge.T.WeilDeligneProperties p) (hT : PadicHodge.T.Trans p) {N : Fld}
    (hN : FiniteDimensional ℚ N) {A A' : Rep 2 (Ol p)} {P : Ideal Zb} {j : Qb →+* Ql p} (hInd : PadicHodge.Ind j P)
    {H : Subgroup (Γ p)} (Z : GL (Fin (2 * 2)) (Qp p))
    (hZ : ∀ g ∈ Gal N, AdjointKroneckerConj.kroneckerAdjoint (gen A g) = Z.val * AdjointKroneckerConj.kroneckerAdjoint (gen A' g) * Z⁻¹.val)
    (hyp : (TyL (jordanBlock₂ 2) H (localPullbackRep j A) ∧ Crys H (localPullbackRep j A')) ∨
      ∃ a b a' b' : ℤ, DeR H (localPullbackRep j A) ∧ DeR H (localPullbackRep j A') ∧ HasHT H (localPullbackRep j A) 1 {a, b} ∧
        HasHT H (localPullbackRep j A') 1 {a', b'} ∧ |a - b| ≠ |a' - b'|) : False := by
  have hHo : IsOpen (H : Set (Γ p)) := by
    rcases hyp with ⟨-, hc⟩ | ⟨_, _, _, _, hd, -⟩
    · exact hc.1.1
    · exact hd.1.1
  have hUo := (hT.op P j N hInd hN).1
  set H' := H ⊓ localGaloisComap j N P with hH'
  have hop : IsOpen (H' : Set (Γ p)) := by rw [Subgroup.coe_inf]; exact hHo.inter hUo
  have hrel : ∀ g ∈ H', adjointLocalRep (localPullbackRep j A) g = Z * adjointLocalRep (localPullbackRep j A') g * Z⁻¹ := by
    intro g hg
    ext1
    rw [Units.val_mul, Units.val_mul, adjointLocalRep_val, adjointLocalRep_val]
    exact hZ _ hg.2.2
  have hrel' : ∀ g ∈ H', adjointLocalRep (localPullbackRep j A') g = Z⁻¹ * adjointLocalRep (localPullbackRep j A) g * Z⁻¹⁻¹ := by
    intro g hg
    rw [hrel g hg]; group
  rcases hyp with ⟨⟨r, hr⟩, hc⟩ | ⟨a, b, a', b', hdA, hdA', hhA, hhA', hne⟩
  · have w := wd_ad hW hr
    have w' := (res_one hLL Z⁻¹ hop inf_le_left hrel').2.2 _ _ w
    have c' := (res_one hLL (ρ := adjointLocalRep (localPullbackRep j A')) (ρ' := adjointLocalRep (localPullbackRep j A')) 1 hop inf_le_left (fun g _ => by simp)).1 (crys_ad hLL hc)
    exact adjoint_jordanBlock_ne_zero ((hLW.cris _ H' _ _ _ w').1.1 ⟨H', le_rfl, c'⟩)
  · obtain ⟨iA, tA⟩ := ht_ad hLL hdA hhA
    obtain ⟨iA', tA'⟩ := ht_ad hLL hdA' hhA'
    have h1 := (res_one hLL (ρ := adjointLocalRep (localPullbackRep j A)) (ρ' := adjointLocalRep (localPullbackRep j A)) 1 hop inf_le_left (fun g _ => by simp)).2.1 iA _ tA
    have h2 := (res_one hLL Z hop inf_le_left hrel).2.1 iA' _ tA'
    exact hne (abs_of_bind (ht_uniq h1 h2))

end
end SemistableCompatibility.AdjointHodgeTateContradiction
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace SemistableCompatibility
open DeRhamReciprocity DeRhamReciprocity.F

theorem sepL (h0 : DeRhamReciprocity.JointDensityDichotomy) (h1 : DeRhamReciprocity.JointDensityByDimension) (hL : SemistableCompatibility.T.SemistableLocalLaws)
    (hPH : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p ∧ PadicHodge.T.WeilDeligneProperties p ∧ PadicHodge.T.Trans p) : SemistableCompatibility.T.SeparationByMonodromyOrWeightGap := by
  intro p _ K A A' P j H hK hA hA' bA bA' _ hInd _ hyp
  obtain ⟨hLL, hLW, hT⟩ := hPH p
  have hW := (hL p).2.1
  constructor
  · by_contra hs
    obtain ⟨N, -, hN, Z, hZ⟩ := IsoOfNotSeparated.iso_of_not_sep h0 h1 hK hA hA' bA bA' hs
    exact AdjointHodgeTateContradiction.loc_false hLL hW hLW hT hN hInd Z hZ hyp
  · by_contra hs
    obtain ⟨N, -, hN, Z, hZ⟩ := IsoOfNotSeparated.iso_of_not_sep h0 h1 hK hA' hA bA' bA hs
    refine AdjointHodgeTateContradiction.loc_false hLL hW hLW hT hN hInd Z⁻¹ (fun g hg => ?_) hyp
    rw [hZ g hg, inv_inv, Matrix.mul_assoc Z.val, ← Matrix.mul_assoc (Z⁻¹.val), Units.inv_mul, Matrix.one_mul,
      Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

end SemistableCompatibility
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F
namespace ProductPolarisationSign
variable {p s D : ℕ} [Fact p.Prime]

theorem genericFibre_val_eq_smul_tensor_symMat {H : Subgroup G} {θ : G → (Ol p)ˣ} {Y : Fin s → Rep 2 (Ol p)} {k : Fin s → ℕ}
    {e : Fin D ≃ ∀ t, Fin (k t + 1)} {Z : Rep D (Ol p)} (hZ : IsPrd H θ Y k e Z) {g : G} (hg : g ∈ H) :
    (gen Z g).val = (((θ g : Ol p)) : Ql p) • TensorMatrix.tensorMatrix₃ e (fun t => symMat (k t) (gen (Y t) g).val) := by
  ext u v
  have h1 : (gen Z g).val u v = algebraMap (Ol p) (Ql p) ((Z g).val u v) := rfl
  have h2 : ∀ t, (gen (Y t) g).val = (Y t g).val.map (algebraMap (Ol p) (Ql p)) := fun t => rfl
  simp only [h1, hZ g hg, map_mul, map_prod, h2, PhiModuleTheory.G.SymmetricPowerMatrixProperties.symMat_map, TensorMatrix.tensorMatrix₃, Matrix.smul_apply,
    smul_eq_mul, Matrix.map_apply]
  rfl

theorem c1_entry (θ : G → (Ol p)ˣ) (g : G) : (gen (c1 θ) g).val 0 0 = (((θ g : Ol p)) : Ql p) := by
  simp [gen, c1, TensorProductLifting.dg]

theorem zpow_split (a : Ql p) (ha : a ≠ 0) (wθ : ℤ) (k : Fin s → ℕ) (w : Fin s → ℤ) :
    a ^ (wθ + ∑ t, (k t : ℤ) * w t) = a ^ wθ * ∏ t, (a ^ w t) ^ k t := by
  rw [zpow_add₀ ha, TensorMatrix.zpow_sum' a ha]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [mul_comm, zpow_mul, zpow_natCast]

theorem sign_one (k : Fin s → ℕ) (ε : Fin s → ℤˣ) (hε : ∏ t, ε t ^ k t = 1) :
    ∏ t, (((ε t : ℤ) : Ql p)) ^ k t = 1 := by
  have h := congrArg (fun u : ℤˣ => ((u : ℤ) : Ql p)) hε
  simp only [Units.coe_prod, Units.val_pow_eq_pow_val, Int.cast_prod, Int.cast_pow, Units.val_one,
    Int.cast_one] at h
  exact h

end ProductPolarisationSign
open ProductPolarisationSign in
theorem polQ : T.SymmetricPowerProductSign := by
  intro p s D _ M Y w ε θ wθ k eZ Z hM hY hθ hZ hε
  rw [DeRhamReciprocity.IsomorphismInvariance.pol_iff] at hθ
  rw [DeRhamReciprocity.IsomorphismInvariance.pol_iff]
  intro c hc
  choose X hXs hXd hXp using fun t => hY t c hc
  obtain ⟨Jθ, -, hJd, hJp⟩ := hθ c hc
  have hj0 : Jθ 0 0 ≠ 0 := by rwa [Matrix.det_unique] at hJd
  set P : ∀ t, Matrix (Fin (k t + 1)) (Fin (k t + 1)) (Ql p) :=
    fun t => SymmetricPowerTransposeRelation.inverseBinomialDiagonal (k t) * symMat (k t) (X t) with hPdef
  choose Q hQ using fun t => SymmetricPowerTransposeRelation.sym_inv (k t) (X t) (hXd t)
  refine ⟨Jθ 0 0 • TensorMatrix.tensorMatrix₃ eZ P, ?_, ?_, ?_⟩
  · show (Jθ 0 0 • TensorMatrix.tensorMatrix₃ eZ P)ᵀ = _
    have hP : (fun t => (P t)ᵀ) = fun t => (((ε t : ℤ) : Ql p)) ^ k t • P t :=
      funext fun t => SymmetricPowerTransposeRelation.sym_symm _ _ _ (hXs t)
    rw [Matrix.transpose_smul, TensorMatrix.tensorMatrix_transpose, hP, TensorMatrix.tensorMatrix_smul, sign_one k ε hε, one_smul]
  · have hm : (Jθ 0 0 • TensorMatrix.tensorMatrix₃ eZ P) * ((Jθ 0 0)⁻¹ • TensorMatrix.tensorMatrix₃ eZ Q) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, TensorMatrix.tensorMatrix_mul₂, smul_smul, mul_inv_cancel₀ hj0, one_smul,
        show (fun t => P t * Q t) = fun t => 1 from funext hQ, TensorMatrix.tensorMatrix_one₂]
    intro h0
    have := congrArg Matrix.det hm
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  · intro g hg
    have hcg := DeRhamReciprocity.IsomorphismInvariance.conj_mem hM hc hg
    have hne : eps p g ≠ 0 := by
      unfold AutomorphyLiftingStatement.eps
      rw [Ne, map_eq_zero_iff _ (algebraMap ℚ_[p] (Ql p)).injective, PadicInt.coe_eq_zero]
      exact Units.ne_zero _
    have hYt : ∀ t, ((gen (Y t) g).val)ᵀ * X t * (gen (Y t) (c * g * c)).val = (eps p g ^ w t)⁻¹ • X t :=
      fun t => ((inv_smul_eq_iff₀ (zpow_ne_zero _ hne)).2 (hXp t g hg).symm).symm
    have hS : (fun t => (symMat (k t) (gen (Y t) g).val)ᵀ * P t * symMat (k t) (gen (Y t) (c * g * c)).val) =
        fun t => ((eps p g ^ w t)⁻¹) ^ k t • P t := funext fun t => SymmetricPowerTransposeRelation.sym_pair _ _ _ _ _ (hYt t)
    have h1 := congrFun (congrFun (hJp g hg) 0) 0
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one, c1_entry,
      smul_eq_mul] at h1
    rw [genericFibre_val_eq_smul_tensor_symMat hZ hg, genericFibre_val_eq_smul_tensor_symMat hZ hcg, Matrix.transpose_smul, TensorMatrix.tensorMatrix_transpose, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [TensorMatrix.tensorMatrix_mul₂]
    rw [hS, TensorMatrix.tensorMatrix_smul]
    simp only [smul_smul]
    congr 1
    have hE : ∏ t, (eps p g ^ w t) ^ k t ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun t _ => pow_ne_zero _ (zpow_ne_zero _ hne)
    rw [zpow_split _ hne, show ∏ t, ((eps p g ^ w t)⁻¹) ^ k t = (∏ t, (eps p g ^ w t) ^ k t)⁻¹ by
      rw [← Finset.prod_inv_distrib]; simp only [inv_pow]]
    calc _ = (eps p g ^ wθ * (((θ g : Ol p) : Ql p) * Jθ 0 0 * ((θ (c * g * c) : Ol p) : Ql p))) *
          ((∏ t, (eps p g ^ w t) ^ k t) * (∏ t, (eps p g ^ w t) ^ k t)⁻¹) := by ring
      _ = Jθ 0 0 := by rw [h1, mul_inv_cancel₀ hE, mul_one]

end SemistableCompatibility
end
end
