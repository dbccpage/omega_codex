import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.GelfandInvariantsPrincipalSeries
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.CasimirTensors
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.LocalCalculus
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.ExteriorAlgebraWeights
import Gln.Functoriality.SmallRank.RepresentationTheory.WeylCharacterFormula.StableSubspaces
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.CayleyTransform
import Gln.Functoriality.SmallRank.HarmonicAnalysis.UnitaryRepresentations.SchurOrthogonality
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Defs
section
open Matrix Complex Module
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.CasimirEigenKFinite
open UnitaryBaseChange UnitaryBaseChange.Wt UnitaryBaseChange.Sy
section gen
variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] A)
def HolomorphicPartLinear : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] A where
  toFun := HolomorphicPart D
  map_add' := map_add _
  map_smul' c X := Hm_complex_smul D c X
def AntiholomorphicAdjointLinear : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] A where
  toFun X := AntiholomorphicPart D Xᴴ
  map_add' X Y := by rw [conjTranspose_add, map_add]
  map_smul' c X := by
    rw [conjTranspose_smul, Am_c]
    simp
theorem hL_eq_hm (X) : HolomorphicPartLinear D X = HolomorphicPart D X := rfl
theorem aL_eq_am_conjTranspose (X) : AntiholomorphicAdjointLinear D X = AntiholomorphicPart D Xᴴ := rfl
theorem apply_eq_holomorphic_add_antiholomorphic (i) : D (HermitianBasisMatrix₂ i) = HolomorphicPartLinear D (HermitianBasisMatrix₂ i) + AntiholomorphicAdjointLinear D (HermitianBasisMatrix₂ i) := by
  rw [hL_eq_hm, aL_eq_am_conjTranspose, hermitian_conjTranspose_Yv]; exact D_eq D _
theorem dX (a) : D (SkewHermitianBasisMatrix a) = HolomorphicPartLinear D (SkewHermitianBasisMatrix a) - AntiholomorphicAdjointLinear D (SkewHermitianBasisMatrix a) := by
  rw [hL_eq_hm, aL_eq_am_conjTranspose, conjTranspose_Xv_eq_neg, map_neg, sub_neg_eq_add]; exact D_eq D _
theorem tr_hol : (holomorphicPartMatrix D ^ 2).trace = ∑ c, ∑ e, HolomorphicPartLinear D (single e c 1) * HolomorphicPartLinear D (single c e 1) := by
  rw [Finset.sum_comm]
  simp only [pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply, holE_eq_holomorphicPart, hL_eq_hm]
theorem tr_anti : (antiholomorphicPartMatrix D ^ 2).trace = ∑ c, ∑ e, AntiholomorphicAdjointLinear D (single e c 1) * AntiholomorphicAdjointLinear D (single c e 1) := by
  simp only [pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply, antiE_eq_antiholomorphicPart, aL_eq_am_conjTranspose, conjTranspose_single, star_one]
theorem casimir_eq_trace_sq_add_trace_sq : ∑ i, D (HermitianBasisMatrix₂ i) * D (HermitianBasisMatrix₂ i) - ∑ a, D (SkewHermitianBasisMatrix a) * D (SkewHermitianBasisMatrix a) =
    (2 : ℂ) • (holomorphicPartMatrix D ^ 2).trace + (2 : ℂ) • (antiholomorphicPartMatrix D ^ 2).trace := by
  have e1 : ∑ i, D (HermitianBasisMatrix₂ i) * D (HermitianBasisMatrix₂ i) = ∑ i, HolomorphicPartLinear D (HermitianBasisMatrix₂ i) * HolomorphicPartLinear D (HermitianBasisMatrix₂ i) + ∑ i, HolomorphicPartLinear D (HermitianBasisMatrix₂ i) * AntiholomorphicAdjointLinear D (HermitianBasisMatrix₂ i) +
      ∑ i, AntiholomorphicAdjointLinear D (HermitianBasisMatrix₂ i) * HolomorphicPartLinear D (HermitianBasisMatrix₂ i) + ∑ i, AntiholomorphicAdjointLinear D (HermitianBasisMatrix₂ i) * AntiholomorphicAdjointLinear D (HermitianBasisMatrix₂ i) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [apply_eq_holomorphic_add_antiholomorphic D i]; simp only [mul_add, add_mul]; abel
  have e2 : ∑ a, D (SkewHermitianBasisMatrix a) * D (SkewHermitianBasisMatrix a) = ∑ i, HolomorphicPartLinear D (SkewHermitianBasisMatrix i) * HolomorphicPartLinear D (SkewHermitianBasisMatrix i) - ∑ i, HolomorphicPartLinear D (SkewHermitianBasisMatrix i) * AntiholomorphicAdjointLinear D (SkewHermitianBasisMatrix i) -
      ∑ i, AntiholomorphicAdjointLinear D (SkewHermitianBasisMatrix i) * HolomorphicPartLinear D (SkewHermitianBasisMatrix i) + ∑ i, AntiholomorphicAdjointLinear D (SkewHermitianBasisMatrix i) * AntiholomorphicAdjointLinear D (SkewHermitianBasisMatrix i) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dX D i]; simp only [mul_sub, sub_mul]; abel
  rw [e1, e2, sum_Yv_casimir_tensor, sum_Yv_casimir_tensor, sum_Yv_casimir_tensor, sum_Yv_casimir_tensor, sum_Xv_casimir_tensor, sum_Xv_casimir_tensor, sum_Xv_casimir_tensor, sum_Xv_casimir_tensor, tr_hol, tr_anti]
  simp only [two_smul]
  abel
end gen
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.E LocalHarmonicAnalysis.NumberFieldFlath
variable {n : ℕ} (σ : SymplecticTransfer.URep (GL (Fin n) ℂ)) {k : Fin n → ℤ} {u : Fin n → ℂ} {a : σ.E}
theorem eig_of (ha : a ≠ 0) (h : Maps (MonoidHom.id _) (Submodule.span ℂ (principalSeriesKFinite fun i => chC (k i) (u i))) (MatrixCoefficientModule σ a)) :
    (∀ m (v : KFiniteVectorSpace σ), (holomorphicPartMatrix (A := End ℂ (KFiniteVectorSpace σ)) (RealLieAction σ) ^ m).trace v = UnitaryWhittaker.pp (fun i => u i + (k i : ℂ) / 2) m • v) ∧
    ∀ m (v : KFiniteVectorSpace σ), (antiholomorphicPartMatrix (A := End ℂ (KFiniteVectorSpace σ)) (RealLieAction σ) ^ m).trace v = UnitaryWhittaker.pp (fun i => u i - (k i : ℂ) / 2) m • v := by
  obtain ⟨T, t, f, hf, f0⟩ := h
  rw [span_principalSeriesKFinite] at t hf
  obtain ⟨S, s1, s2⟩ := S_ex σ (k := k) (u := u) ha t
  have w0 : S ⟨f, hf⟩ ≠ 0 := fun e => f0 (by rw [← s1 ⟨f, hf⟩, e, map_zero])
  refine ⟨fun m v => ?_, fun m v => ?_⟩
  · have c1 := intertwine_trace_pow S (E := holomorphicPartMatrix (A := End ℂ (PP k u)) (RealLinearDerivedAction (gk _)))
      (E' := holomorphicPartMatrix (A := End ℂ (KFiniteVectorSpace σ)) (RealLieAction σ)) (fun a' b' v' => intertwines_holE S s2 a' b' v') m ⟨f, hf⟩
    rw [gelfandInvariant_holE_principalSeries, map_smul] at c1
    exact eig_all σ (fun k hk => hol_K σ hk m) (fun X => hol_comm (realLieAction_lie σ) m X) w0 c1.symm v
  · have c1 := intertwine_trace_pow S (E := antiholomorphicPartMatrix (A := End ℂ (PP k u)) (RealLinearDerivedAction (gk _)))
      (E' := antiholomorphicPartMatrix (A := End ℂ (KFiniteVectorSpace σ)) (RealLieAction σ)) (fun a' b' v' => intertwines_antiE S s2 a' b' v') m ⟨f, hf⟩
    rw [gelfandInvariant_antiE_principalSeries, map_smul] at c1
    exact eig_all σ (fun k hk => anti_K σ hk m) (fun X => anti_comm (realLieAction_lie σ) m X) w0 c1.symm v
theorem casimir_apply_kFinite (ha : a ≠ 0) (h : Maps (MonoidHom.id _) (Submodule.span ℂ (principalSeriesKFinite fun i => chC (k i) (u i))) (MatrixCoefficientModule σ a)) (v : KFiniteVectorSpace σ) :
    ∑ i, DL σ (HermitianBasisMatrix₂ i) (DL σ (HermitianBasisMatrix₂ i) v) - ∑ a, DL σ (SkewHermitianBasisMatrix a) (DL σ (SkewHermitianBasisMatrix a) v) =
      ((2 : ℂ) * UnitaryWhittaker.pp (fun i => u i + (k i : ℂ) / 2) 2 + 2 * UnitaryWhittaker.pp (fun i => u i - (k i : ℂ) / 2) 2) • v := by
  obtain ⟨h1, h2⟩ := eig_of σ ha h
  have := LinearMap.congr_fun (casimir_eq_trace_sq_add_trace_sq (A := End ℂ (KFiniteVectorSpace σ)) (RealLieAction σ)) v
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    h1, h2, realLieAction_ap] at this
  rw [this, add_smul, mul_smul, mul_smul]
end AutomorphicCohomology.CasimirEigenKFinite
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.PermutedWeightBasis
open UnitaryBaseChange.ExteriorWeightCohomology UnitaryTraceFormula.WeylCharacterFormula₂
variable {n : ℕ}
theorem sum_le_pos (κ : Fin n → ℤ) (S : Finset (Fin n × Fin n)) :
    ∑ x ∈ S, (κ x.1 - κ x.2) ≤ ∑ x ∈ positivePairs κ, (κ x.1 - κ x.2) := by
  classical
  have h0 : ∑ x ∈ S.filter (fun x => ¬ 0 < κ x.1 - κ x.2), (κ x.1 - κ x.2) ≤ 0 :=
    Finset.sum_nonpos fun x hx => by
      have := (Finset.mem_filter.1 hx).2
      omega
  have h1 : ∑ x ∈ S, (κ x.1 - κ x.2) ≤ ∑ x ∈ S.filter (fun x => 0 < κ x.1 - κ x.2), (κ x.1 - κ x.2) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun x => 0 < κ x.1 - κ x.2)]
    linarith
  refine h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x hx _ => ?_)
  · have := (Finset.mem_filter.1 hx).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
  · have := (Finset.mem_filter.1 hx).2
    omega
theorem card_lt (n : ℕ) : (Finset.univ.filter fun x : Fin n × Fin n => x.1 < x.2).card = n * (n - 1) / 2 := by
  rw [Finset.card_filter, Fintype.sum_prod_type_right, ← Finset.sum_range_id, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.card_filter, Finset.filter_gt_eq_Iio, Fin.card_Iio]
theorem card_pos (π : Equiv.Perm (Fin n)) : (positivePairs (twoRhoArrangement π)).card = n * (n - 1) / 2 := by
  rw [← card_lt]
  refine Finset.card_bij (fun x _ => (π x.1, π x.2)) (fun x hx => ?_) (fun x _ y _ e => ?_) (fun y hy => ?_)
  · have := (Finset.mem_filter.1 hx).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    simp only [twoRhoArrangement] at this
    show ((π x.1 : ℕ)) < (π x.2 : ℕ)
    omega
  · have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    exact Prod.ext (π.injective e1) (π.injective e2)
  · have h : y.1 < y.2 := (Finset.mem_filter.1 hy).2
    refine ⟨(π.symm y.1, π.symm y.2), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    have h' : (y.1 : ℕ) < (y.2 : ℕ) := h
    simp only [twoRhoArrangement, Equiv.apply_symm_apply]
    omega
theorem card_diagonal_part_le (S : Finset (Fin n × Fin n)) : (dgS S).card ≤ n := by
  have := Finset.card_le_card_of_injOn (s := dgS S) (t := (Finset.univ : Finset (Fin n))) (fun x => x.1)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun x hx y hy e => ?_)
  · simpa using this
  · have a := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
    have b := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
    have e' : x.1 = y.1 := e
    exact Prod.ext e' (by rw [← a, ← b, e'])
theorem card_bd (π : Equiv.Perm (Fin n)) (S : Finset (Fin n × Fin n)) (h : ∀ c, wtS S c = twoRhoArrangement π c) :
    n * (n - 1) / 2 ≤ S.card ∧ S.card ≤ n * (n + 1) / 2 := by
  have e1 := off_eq (twoRhoArrangement_inj π) (twoRhoArrangement_wt π) h
  have e2 : S.card = (offDiagonalPart S).card + (dgS S).card := by
    rw [add_comm]
    have := Finset.card_filter_add_card_filter_not (s := S) (fun x => x.1 = x.2)
    simpa [offDiagonalPart, dgS] using this.symm
  have e3 := card_diagonal_part_le S
  rw [e1, card_pos] at e2
  have e4 : n * (n + 1) = n * (n - 1) + 2 * n := by
    cases n with
    | zero => simp
    | succ m => simp; ring
  omega
def rr (n : ℕ) (i : Fin n) : ℤ := (n : ℤ) - 1 - 2 * ((i : ℕ) : ℤ)
theorem strictAnti_rr : StrictAnti (rr n) := fun a b h => by
  have : (a : ℕ) < (b : ℕ) := h
  simp only [rr]; omega
theorem rr_rev_eq_neg (i : Fin n) : rr n i.rev = - rr n i := by
  have := i.2
  simp only [rr, Fin.val_rev]
  omega
theorem twoRhoArrangement_eq_rr (π : Equiv.Perm (Fin n)) (c) : twoRhoArrangement π c = rr n (π c) := rfl
theorem force (π : Equiv.Perm (Fin n)) (S : Finset (Fin n × Fin n)) {X Y a b : Fin n → ℤ}
    (hX : ∑ c, X c * rr n (π c) ≤ pr a (rr n)) (hY : ∑ c, Y c * rr n (π c).rev ≤ pr b (rr n))
    (w : ∀ c, wtS S c + X c - Y c = a (π c) - b (π c).rev + twoRhoArrangement π c) :
    ∑ c, X c * rr n (π c) = pr a (rr n) ∧ ∑ c, Y c * rr n (π c).rev = pr b (rr n) := by
  have s := sum_le_pos (twoRhoArrangement π) S
  rw [pair_wt, pair_wt] at s
  have t : ∑ c, twoRhoArrangement π c * wtS (positivePairs (twoRhoArrangement π)) c = ∑ c, twoRhoArrangement π c * twoRhoArrangement π c :=
    Finset.sum_congr rfl fun c _ => by rw [← twoRhoArrangement_wt]
  have ea : ∑ c, a (π c) * twoRhoArrangement π c = pr a (rr n) := Equiv.sum_comp π fun i => a i * rr n i
  have eb : ∑ c, b (π c).rev * twoRhoArrangement π c = - pr b (rr n) := by
    have := Equiv.sum_comp (π.trans Fin.revPerm) fun i => b i * rr n i
    simp only [Equiv.trans_apply, Fin.revPerm_apply] at this
    rw [pr, ← this, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [rr_rev_eq_neg, twoRhoArrangement_eq_rr]; ring
  have ey : ∑ c, Y c * rr n (π c).rev = - ∑ c, Y c * twoRhoArrangement π c := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [rr_rev_eq_neg, twoRhoArrangement_eq_rr]; ring
  have ex : ∑ c, X c * rr n (π c) = ∑ c, X c * twoRhoArrangement π c := rfl
  have m : ∑ c, twoRhoArrangement π c * wtS S c + ∑ c, X c * twoRhoArrangement π c - ∑ c, Y c * twoRhoArrangement π c =
      ∑ c, a (π c) * twoRhoArrangement π c - ∑ c, b (π c).rev * twoRhoArrangement π c + ∑ c, twoRhoArrangement π c * twoRhoArrangement π c := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    linear_combination (twoRhoArrangement π c) * w c
  rw [ey] at hY ⊢
  rw [ex] at hX ⊢
  rw [ea, eb] at m
  rw [t] at s
  constructor <;> linarith
variable {d : ℕ} {l : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ}
def pw (σ : Equiv.Perm (Fin n)) : GL (Fin n) ℂ :=
  ⟨(1 : Matrix (Fin n) (Fin n) ℂ).submatrix σ id, (1 : Matrix (Fin n) (Fin n) ℂ).submatrix id σ, by
    ext i j; simp [Matrix.mul_apply, Matrix.one_apply], by
    rw [Matrix.submatrix_mul_equiv _ _ id σ id]; simp⟩
theorem perm_conj_diagonal (σ : Equiv.Perm (Fin n)) {g : GL (Fin n) ℂ} {y : Fin n → ℂ} (e : g.val = diagonal y) :
    ((pw σ)⁻¹ * g * pw σ).val = diagonal fun i => y (σ.symm i) := by
  have e1 : ((pw σ)⁻¹).val = (1 : Matrix (Fin n) (Fin n) ℂ).submatrix id σ := rfl
  have e2 : (pw σ).val = (1 : Matrix (Fin n) (Fin n) ℂ).submatrix σ id := rfl
  have e3 : diagonal y = (diagonal fun i => y (σ.symm i)).submatrix σ σ := by
    rw [Matrix.submatrix_diagonal_equiv]
    exact congrArg _ (funext fun i => by simp)
  rw [Units.val_mul, Units.val_mul, e, e1, e2, e3, Matrix.submatrix_mul_equiv _ _ id σ σ, Matrix.submatrix_mul_equiv _ _ id σ id]
  simp
theorem perm_basis (h : DefiniteUnitaryGroup.IsHighestWeightRep l ξ) (σ : Equiv.Perm (Fin n)) : ∃ (B B' : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → Fin n → ℤ) (k0 : Fin d),
    B * B' = 1 ∧ B' * B = 1 ∧ (∀ c, x k0 c = l (σ c)) ∧ (∀ k, ∀ f : Fin n → ℤ, Antitone f → ∑ c, x k c * f (σ c) ≤ pr l f) ∧
    (∀ k, k ≠ k0 → ∀ f : Fin n → ℤ, StrictAnti f → ∑ c, x k c * f (σ c) < pr l f) ∧
    ∀ (g : GL (Fin n) ℂ) (y : Fin n → ℂ), g.val = diagonal y → ξ g * B = B * diagonal fun k => ∏ c, y c ^ x k c := by
  obtain ⟨P, P', x, k0, h1, h2, h3, h4, h5, -, h7⟩ := basis_ex h
  have hw : ξ (pw σ) * ξ (pw σ)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hw' : ξ (pw σ)⁻¹ * ξ (pw σ) = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have es : ∀ (f : Fin n → ℤ) k, ∑ c, x k (σ c) * f (σ c) = pr (x k) f := fun f k =>
    Equiv.sum_comp σ fun i => x k i * f i
  refine ⟨ξ (pw σ) * P, P' * ξ (pw σ)⁻¹, fun k c => x k (σ c), k0, ?_, ?_, fun c => by show x k0 (σ c) = _; rw [h3], fun k f hf => ?_, fun k hk f hf => ?_, fun g y e => ?_⟩
  · calc ξ (pw σ) * P * (P' * ξ (pw σ)⁻¹) = ξ (pw σ) * (P * P') * ξ (pw σ)⁻¹ := by simp only [mul_assoc]
      _ = 1 := by rw [h1, mul_one]; exact hw
  · calc P' * ξ (pw σ)⁻¹ * (ξ (pw σ) * P) = P' * (ξ (pw σ)⁻¹ * ξ (pw σ)) * P := by simp only [mul_assoc]
      _ = 1 := by rw [hw', mul_one]; exact h2
  · rw [es]; exact h4 k f hf
  · rw [es]; exact h5 k hk f hf
  · have e1 : g * pw σ = pw σ * ((pw σ)⁻¹ * g * pw σ) := by group
    have e2 : (fun k => ∏ i, y (σ.symm i) ^ x k i) = fun k => ∏ c, y c ^ x k (σ c) := funext fun k => by
      rw [← Equiv.prod_comp σ fun i => y (σ.symm i) ^ x k i]
      simp
    calc ξ g * (ξ (pw σ) * P) = ξ (g * pw σ) * P := by rw [map_mul]; exact (mul_assoc _ _ _).symm
      _ = ξ (pw σ) * (ξ ((pw σ)⁻¹ * g * pw σ) * P) := by rw [e1, map_mul]; exact mul_assoc _ _ _
      _ = ξ (pw σ) * (P * diagonal fun k => ∏ i, y (σ.symm i) ^ x k i) := by rw [h7 _ _ (perm_conj_diagonal σ e)]
      _ = _ := by rw [e2]; exact (mul_assoc _ _ _).symm
end AutomorphicCohomology.PermutedWeightBasis
end
end
section
open Matrix Complex Module
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.CasimirScalarDensity
open UnitaryBaseChange UnitaryBaseChange.Wt UnitaryBaseChange.Sy UnitaryBaseChange.SmoothVectorEstimates AutomorphicCohomology.CasimirEigenKFinite
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.E LocalHarmonicAnalysis.NumberFieldFlath
variable {n : ℕ} (σ : SymplecticTransfer.URep (GL (Fin n) ℂ))
theorem kFiniteVectors_dense : Dense ((KFiniteVectorSpace σ : Submodule ℂ σ.E) : Set σ.E) :=
  (WhittakerFunctionals.dense_kFinite_vectors σ (UnitaryMaximalCompact ℂ (Fin n)) isCompact_unitaryMaximalCompact).mono fun u hu => hu
theorem eq_zero_of_inner_kFinite_eq_zero {w : σ.E} (h : ∀ u : KFiniteVectorSpace σ, ⟪w, u.1⟫_ℂ = 0) : w = 0 := by
  have : w ∈ {x : σ.E | ⟪w, x⟫_ℂ = 0} := closure_minimal (fun u hu => h ⟨u, hu⟩)
    (isClosed_eq (by fun_prop) continuous_const) (kFiniteVectors_dense σ w)
  exact inner_self_eq_zero.1 this
theorem two (Z : (complexGLSymmetricSpace n).g) (y : SmoothVectors₄ (complexGLSymmetricSpace n) (LocalHarmonicAnalysis.ur σ)) (u : KFiniteVectorSpace σ) :
    ⟪(D (complexGLSymmetricSpace n) (LocalHarmonicAnalysis.ur σ) Z (D (complexGLSymmetricSpace n) (LocalHarmonicAnalysis.ur σ) Z y)).1, u.1⟫_ℂ = ⟪y.1, (DL σ Z.1 (DL σ Z.1 u)).1⟫_ℂ := by
  have h : ∀ (y : SmoothVectors₄ (complexGLSymmetricSpace n) (LocalHarmonicAnalysis.ur σ)) (u : KFiniteVectorSpace σ),
      ⟪(D (complexGLSymmetricSpace n) (LocalHarmonicAnalysis.ur σ) Z y).1, u.1⟫_ℂ = -⟪y.1, (DL σ Z.1 u).1⟫_ℂ := fun y u => inner_DL_eq_neg_inner y.2 (hasDerivAt_lieAction σ Z.1 u)
  rw [h, h, neg_neg]
theorem casSc_of (r : ℝ)
    (h : ∀ v : KFiniteVectorSpace σ, ∑ i, DL σ (HermitianBasisMatrix₂ i) (DL σ (HermitianBasisMatrix₂ i) v) - ∑ a, DL σ (SkewHermitianBasisMatrix a) (DL σ (SkewHermitianBasisMatrix a) v) = (r : ℂ) • v) :
    (complexGLSymmetricSpace n).CasimirActsByScalar (LocalHarmonicAnalysis.ur σ) r := fun v hv => by
  let x : SmoothVectors₄ (complexGLSymmetricSpace n) (LocalHarmonicAnalysis.ur σ) := ⟨v, hv⟩
  rw [← Cas_coe x, ← sub_eq_zero]
  refine eq_zero_of_inner_kFinite_eq_zero σ fun u => ?_
  have e : ⟪(CasimirOnSmoothVectors (complexGLSymmetricSpace n) (LocalHarmonicAnalysis.ur σ) x).1, u.1⟫_ℂ = ⟪v, (((r : ℂ) • u : KFiniteVectorSpace σ)).1⟫_ℂ := by
    rw [← h u]
    simp only [CasimirOnSmoothVectors, LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply, Submodule.coe_sub, Submodule.coe_sum,
      inner_sub_left, inner_sub_right, sum_inner, inner_sum]
    exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ => two σ _ x u) (Finset.sum_congr rfl fun i _ => two σ _ x u)
  rw [inner_sub_left, e, inner_smul_left, Submodule.coe_smul, inner_smul_right, Complex.conj_ofReal, sub_self]
end AutomorphicCohomology.CasimirScalarDensity
end
end
section
open Matrix Complex Module
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.GelfandTranspose
open UnitaryBaseChange UnitaryBaseChange.Wt
section gen
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Ring A] [Algebra ℂ A] (D : Matrix ι ι ℂ →ₗ[ℝ] A)
def NegTransposeComposite : Matrix ι ι ℂ →ₗ[ℝ] A where
  toFun X := D (-Xᵀ)
  map_add' X Y := by rw [transpose_add, neg_add, map_add]
  map_smul' r X := by rw [transpose_smul, ← smul_neg, map_smul]; rfl
theorem dt_apply₂ (X) : NegTransposeComposite D X = D (-Xᵀ) := rfl
variable {D} in
theorem lieR_dt (h : IsRealLieHom D) : IsRealLieHom (NegTransposeComposite D) := fun X Y => by
  rw [dt_apply₂, dt_apply₂, dt_apply₂, ← h]
  congr 1
  rw [transpose_sub, transpose_mul, transpose_mul]
  simp only [neg_mul_neg]
  abel
theorem antiE_dt (a b : ι) : antiholomorphicPartMatrix (NegTransposeComposite D) a b = -antiholomorphicPartMatrix D b a := by
  have e1 : NegTransposeComposite D (single a b 1) = -D (single b a 1) := by
    rw [dt_apply₂, transpose_single, map_neg]
  have e2 : NegTransposeComposite D (I • single a b 1) = -D (I • single b a 1) := by
    rw [dt_apply₂, transpose_smul, transpose_single, map_neg]
  rw [antiE_eq_antiholomorphicPart, antiE_eq_antiholomorphicPart, Am_ap, Am_ap, e1, e2]
  module
end gen
section adj
variable {ι V : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {H E : Matrix ι ι (End ℂ V)}
theorem adj_pow (h : ∀ a b u v, ⟪H a b u, v⟫_ℂ = ⟪u, E b a v⟫_ℂ) (k : ℕ) :
    ∀ a b u v, ⟪(H ^ k) a b u, v⟫_ℂ = ⟪u, (E ^ k) b a v⟫_ℂ := by
  induction k with
  | zero =>
    intro a b u v
    by_cases e : a = b
    · subst e; simp
    · simp [e, Ne.symm e]
  | succ k ih =>
    intro a b u v
    rw [pow_succ, pow_succ']
    simp only [Matrix.mul_apply, LinearMap.sum_apply, sum_inner, inner_sum, Module.End.mul_apply]
    exact Finset.sum_congr rfl fun c _ => (ih a c _ v).trans (h c b u _)
theorem adj_tr (h : ∀ a b u v, ⟪H a b u, v⟫_ℂ = ⟪u, E b a v⟫_ℂ) (k : ℕ) (u v) :
    ⟪(H ^ k).trace u, v⟫_ℂ = ⟪u, (E ^ k).trace v⟫_ℂ := by
  simp only [Matrix.trace, Matrix.diag, LinearMap.sum_apply, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun c _ => adj_pow h k c c u v
end adj
theorem conj_pp_eq_pp_conj {ι : Type} [Fintype ι] [DecidableEq ι] (lam : ι → ℂ) (k : ℕ) :
    starRingEnd ℂ (UnitaryWhittaker.pp lam k) = UnitaryWhittaker.pp (fun i => starRingEnd ℂ (lam i)) k := by
  have : ∀ a : ℂ, PowerSeries.map (starRingEnd ℂ) (UnitaryWhittaker.PP.g a) = UnitaryWhittaker.PP.g (starRingEnd ℂ a) := fun a => by
    ext n; simp [UnitaryWhittaker.PP.g]
  rw [UnitaryWhittaker.PP.pp_eq_neg_coeff_prod, UnitaryWhittaker.PP.pp_eq_neg_coeff_prod, map_neg, ← PowerSeries.coeff_map, map_prod]
  simp only [map_sub, map_mul, map_one, PowerSeries.map_X, this, map_add, map_div₀, map_natCast, map_ofNat]
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.E
variable {n : ℕ} {k : Fin n → ℤ} {u : Fin n → ℂ}
theorem anti_off {a b : Fin n} (e : a < b) (w : PP k u) :
    ev (antiholomorphicPartMatrix (A := End ℂ (PP k u)) (RealLinearDerivedAction (gk (ch k u))) a b w) = 0 := by
  obtain ⟨h1, h2⟩ := ev_off (k := k) (u := u) e w
  rw [smul_single] at h2
  simp [antiholomorphicPartMatrix, DR_eq_DD, h1, h2]
theorem eval_antiholomorphicPart_diagonal (a : Fin n) (w : PP k u) :
    ev (antiholomorphicPartMatrix (A := End ℂ (PP k u)) (RealLinearDerivedAction (gk (ch k u))) a a w) = LocalHarmonicAnalysis.Lr.E.qq k u a * ev w := by
  obtain ⟨h1, h2⟩ := ev_DD_single_diag (k := k) (u := u) a w
  simp only [antiholomorphicPartMatrix, DR_eq_DD, of_apply, LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add, h1, h2, smul_eq_mul]
  linear_combination ((LocalHarmonicAnalysis.Lr.E.pp k u a - LocalHarmonicAnalysis.Lr.E.qq k u a) / 2 * ev w) * I_mul_I
theorem rho_rev (a : Fin n) : rhoB n a.rev = -rhoB n a := by
  have : ((a.rev : ℕ) : ℂ) + (a : ℕ) + 1 = n := by
    have := a.2
    have e := Fin.val_rev a
    exact_mod_cast (by omega : (a.rev : ℕ) + (a : ℕ) + 1 = n)
  simp only [rhoB]
  linear_combination -this
abbrev Et (k : Fin n → ℤ) (u : Fin n → ℂ) : Matrix (Fin n) (Fin n) (End ℂ (PP k u)) :=
  antiholomorphicPartMatrix (A := End ℂ (PP k u)) (NegTransposeComposite (RealLinearDerivedAction (gk (ch k u))))
def lt (k : Fin n → ℤ) (u : Fin n → ℂ) (a : Fin n) : ℂ := -(u a.rev - (k a.rev : ℂ) / 2)
theorem ev_t (m) (v : PP k u) : ev ((Et k u ^ m).trace v) = UnitaryWhittaker.pp (lt k u) m * ev v := by
  have := highestWeight_trace_pow_eq_pp_smul (satisfiesGlRelations_submatrix (satisfiesGlRelations_antiE (lieR_dt (lieR_DD (gk (ch k u))))) Fin.revPerm) (tv v)
    (fun a => -LocalHarmonicAnalysis.Lr.E.qq k u a.rev) (fun a b x e => ?_) (fun a x => ?_) m 1
  · rw [tr_sub] at this
    have l : (fun a : Fin n => -LocalHarmonicAnalysis.Lr.E.qq k u a.rev - rhoB n a) = lt k u := by
      funext a
      simp only [LocalHarmonicAnalysis.Lr.E.qq, lt, rho_rev]
      ring
    rw [l] at this
    simpa [tv_apply₂] using this
  · simp only [submatrix_apply, Fin.revPerm_apply, tv_apply₂, Module.End.mul_apply, antiE_dt, LinearMap.neg_apply, map_neg]
    rw [anti_off (Fin.rev_lt_rev.2 e), neg_zero]
  · simp only [submatrix_apply, Fin.revPerm_apply, tv_apply₂, Module.End.mul_apply, antiE_dt, LinearMap.neg_apply, map_neg]
    rw [eval_antiholomorphicPart_diagonal, smul_eq_mul, neg_mul]
theorem rR_mul_trace_et_pow_comm (x : MaximalCompactGL ℂ n) (m) : RR (gk (ch k u)) x * (Et k u ^ m).trace = (Et k u ^ m).trace * RR (gk (ch k u)) x :=
  Am_conj (R' := RR (gk (ch k u)) x⁻¹) (g := ((x.1⁻¹).val)ᵀ) (g' := (x.1.val)ᵀ)
    (by rw [← transpose_mul, gv.1, transpose_one]) (by rw [← transpose_mul, gv.2, transpose_one])
    (LinearMap.ext (RR_apply_RR_inv _ x)) (LinearMap.ext (RR_inv_apply_RR _ x)) (fun X => by
      rw [dt_apply₂, dt_apply₂, RR_mul_DR_mul_RR_inv]
      congr 1
      rw [transpose_mul, transpose_mul, transpose_transpose, transpose_transpose]
      simp [Matrix.mul_assoc]) m
theorem trace_et_pow_apply (m) (v : PP k u) : (Et k u ^ m).trace v = UnitaryWhittaker.pp (lt k u) m • v :=
  Subtype.ext (principalSeries_ext_maximalCompact (Subtype.coe_prop _) (Subtype.coe_prop (_ • v)) fun x => by
    have e := LinearMap.congr_fun (rR_mul_trace_et_pow_comm (k := k) (u := u) x m) v
    simp only [Module.End.mul_apply] at e
    rw [← ev_RR_eq_apply, e, ev_t, ev_RR_eq_apply]; rfl)
end AutomorphicCohomology.GelfandTranspose
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace LatticeHeightWordBound
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (Cusps)
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A]
  [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Group Gf]
  [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} {Γ : Subgroup (G × Gf)} {Kf : Subgroup Gf} {m : ℕ}
theorem height_bddAbove_on_lattice (C : Cusps S Γ Kf m) (j : Fin m) : ∃ B, ∀ γ ∈ Γ, C.b j γ ≤ B := by
  set t := |C.b j 1| + 1 with ht
  have t0 : 0 ≤ t := by positivity
  set z := (C.par j).flow t (1 : G × Gf) with hz
  have zp : 0 < C.b j z := by
    have := C.up j 1 t t0
    have := neg_abs_le (C.b j 1)
    linarith
  obtain ⟨c, hc⟩ := C.lip {z} isCompact_singleton
  refine ⟨max c (C.b j 1), fun γ hγ => ?_⟩
  by_cases h : C.b j γ ≤ c
  · exact h.trans (le_max_left _ _)
  · have h1 := abs_le.1 (hc j γ z rfl)
    have h2 : 0 < C.b j (γ * z) := by linarith [not_le.1 h]
    have h3 := C.inv j γ hγ (C.uniq j γ hγ z zp h2) 1
    rw [mul_one] at h3
    rw [h3]
    exact le_max_right _ _
theorem heights_uniformly_bddAbove_on_lattice (C : Cusps S Γ Kf m) : ∃ B, ∀ j, ∀ γ ∈ Γ, C.b j γ ≤ B := by
  choose B hB using height_bddAbove_on_lattice C
  obtain ⟨B1, h⟩ := (Set.finite_range B).bddAbove
  exact ⟨B1, fun j γ hγ => (hB j γ hγ).trans (h ⟨j, rfl⟩)⟩
theorem word {H : Type} [Group H] {h : H → ℝ} {Q : Set H} {c : ℝ} (hc : ∀ x, ∀ q ∈ Q, |h (x * q) - h x| ≤ c) {q : H} (hq : q ∈ Q)
    (x : H) (m : ℕ) : h (x * q ^ m) ≤ h x + m * c := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := abs_le.1 (hc (x * q ^ m) q hq)
    rw [pow_succ, ← mul_assoc]
    push_cast
    linarith [this.2]
end LatticeHeightWordBound
end AutomorphicCohomology
end
end
