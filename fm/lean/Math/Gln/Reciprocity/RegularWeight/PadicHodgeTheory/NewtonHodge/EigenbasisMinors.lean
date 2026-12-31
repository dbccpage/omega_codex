import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
open scoped TensorProduct Classical Matrix
open PadicHodge PadicHodge.Z PadicHodge.W PadicHodge.G Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.InvariantEigenbasisMinors
variable {p : ℕ} [Fact p.Prime]

theorem exists_minor_ne_zero_of_linearIndependent₄ {K κ : Type} [Field K] [Fintype κ] {k : ℕ} (R : Matrix (Fin k) κ K)
    (hli : LinearIndependent K R.row) : ∃ σ : Fin k → κ, (R.submatrix id σ).det ≠ 0 := by
  have hr : Module.finrank K (Submodule.span K (Set.range R.col)) = k := by
    rw [← rank_eq_finrank_span_cols, hli.rank_matrix, Fintype.card_fin]
  obtain ⟨f, hf, -, hi⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range R.col)
  choose σ hσ using hf
  refine ⟨fun i => σ (Fin.cast hr.symm i), ?_⟩
  have : LinearIndependent K (R.submatrix id fun i => σ (Fin.cast hr.symm i)).col := by
    have := hi.comp (Fin.cast hr.symm) (Fin.cast_injective _)
    have e : (R.submatrix id fun i => σ (Fin.cast hr.symm i)).col = f ∘ Fin.cast hr.symm := by
      ext i j; simp [← hσ]
    rw [e]; exact this
  exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 this)).ne_zero

instance instIsDomainBdR : IsDomain (BdR p) := by
  have := D_loc (p := p)
  exact IsLocalization.isDomain_of_le_nonZeroDivisors (BdR p)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (xB_ne_zero (p := p)))

theorem minor_ne {N : ℕ} (d : GL (Fin N) (TT p)) (δ : Γ p) {k : ℕ} (c : Fin k → Fin N) (hc : Function.Injective c) :
    ∃ R : Fin k → Fin N, evT δ (d.val.submatrix R c).det ≠ 0 := by
  let K := FractionRing (BdR p)
  let ψ : TT p →+* K := (algebraMap (BdR p) K).comp (evT δ)
  set M := d.val.map ψ
  have hM : IsUnit M := (isUnit_iff_isUnit_det _).2 (by
    rw [show M.det = ψ d.val.det from (RingHom.map_det ψ d.val).symm]
    exact (d.isUnit.map (Matrix.detMonoidHom)).map ψ)
  obtain ⟨σ, hσ⟩ := exists_minor_ne_zero_of_linearIndependent₄ ((M.submatrix id c)ᵀ) (by
    have := (linearIndependent_cols_iff_isUnit.2 hM).comp c hc
    exact this)
  refine ⟨σ, fun h => hσ ?_⟩
  rw [show (M.submatrix id c)ᵀ.submatrix id σ = ((d.val.submatrix σ c).map ψ)ᵀ by ext i j; rfl, det_transpose]
  have := RingHom.map_det ψ (d.val.submatrix σ c)
  change _ = ((d.val.submatrix σ c).map ψ).det at this
  rw [← this]
  simp [ψ, h]

theorem minor_phi {N : ℕ} (d : GL (Fin N) (TT p)) (b : Fin N → Qp p)
    (hd : d.val.map SemistableCompatibility.frobeniusTensor = d.val * diagonal (fun l => algebraMap (Qp p) (TT p) (b l))) {k : ℕ}
    (R c : Fin k → Fin N) :
    algClosureTensorMap φT (d.val.submatrix R c).det = algebraMap (Qp p) (TT p) (∏ i, b (c i)) * (d.val.submatrix R c).det := by
  have e : (d.val.submatrix R c).map SemistableCompatibility.frobeniusTensor = d.val.submatrix R c * diagonal (fun i => algebraMap (Qp p) (TT p) (b (c i))) := by
    ext i j
    have := congrFun (congrFun hd (R i)) (c j)
    simpa [mul_diagonal] using this
  have := RingHom.map_det (SemistableCompatibility.frobeniusTensor (p := p) : TT p →+* TT p) (d.val.submatrix R c)
  change algClosureTensorMap φT _ = _ at this
  rw [this, RingHom.mapMatrix_apply]
  change ((d.val.submatrix R c).map SemistableCompatibility.frobeniusTensor).det = _
  rw [e, det_mul, det_diagonal, map_prod, mul_comm]
end NonPolarizableAndCovers.InvariantEigenbasisMinors
