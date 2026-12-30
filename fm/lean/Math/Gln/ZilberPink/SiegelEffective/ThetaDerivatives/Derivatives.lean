import Gln.ZilberPink.SiegelEffective.ThetaDerivatives.Jets

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.P
open SiegelZilberPink Matrix Complex Filter Topology
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace UpperTriangleIndex sym upperTriangleCoords HS)
variable {g : ℕ}

theorem sym_symm (v : SymmetricCoordinateSpace g) (i j : Fin g) : sym v j i = sym v i j := by
  simp only [sym, of_apply]
  split_ifs with h1 h2 h2
  · obtain rfl := le_antisymm h1 h2; rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge h1) h2
theorem sym_T (v : SymmetricCoordinateSpace g) : (sym v)ᵀ = sym v := by ext i j; exact sym_symm v i j
theorem sym_crd_of_transpose_eq {X : Pt g} (h : Xᵀ = X) : sym (upperTriangleCoords X) = X := by
  ext i j; simp only [sym, upperTriangleCoords, of_apply]; split_ifs
  · rfl
  · exact congrFun (congrFun h i) j
theorem analyticAt_sym_entry₂ (i j : Fin g) (v : SymmetricCoordinateSpace g) : AnalyticAt ℂ (fun u => sym u i j) v := by
  simp only [sym, of_apply]; split_ifs <;> exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : UpperTriangleIndex g => ℂ) _).analyticAt v

def AnalyticAtWithDirDeriv (v Δ : SymmetricCoordinateSpace g) (f : SymmetricCoordinateSpace g → ℂ) (f' : ℂ) : Prop := AnalyticAt ℂ f v ∧ fderiv ℂ f v Δ = f'
namespace AnalyticAtWithDirDeriv
variable {v Δ : SymmetricCoordinateSpace g} {f h : SymmetricCoordinateSpace g → ℂ} {f' h' : ℂ}
theorem const (z : ℂ) : AnalyticAtWithDirDeriv v Δ (fun _ => z) 0 := ⟨analyticAt_const, by simp⟩
theorem eq (a : AnalyticAtWithDirDeriv v Δ f f') (e : f' = h') : AnalyticAtWithDirDeriv v Δ f h' := e ▸ a
theorem congr (a : AnalyticAtWithDirDeriv v Δ f f') (e : f =ᶠ[𝓝 v] h) : AnalyticAtWithDirDeriv v Δ h f' := ⟨a.1.congr e, by rw [← e.fderiv_eq]; exact a.2⟩
theorem add (a : AnalyticAtWithDirDeriv v Δ f f') (b : AnalyticAtWithDirDeriv v Δ h h') : AnalyticAtWithDirDeriv v Δ (fun u => f u + h u) (f' + h') :=
  ⟨a.1.fun_add b.1, by rw [fderiv_fun_add a.1.differentiableAt b.1.differentiableAt]; simp [a.2, b.2]⟩
theorem mul (a : AnalyticAtWithDirDeriv v Δ f f') (b : AnalyticAtWithDirDeriv v Δ h h') : AnalyticAtWithDirDeriv v Δ (fun u => f u * h u) (f' * h v + f v * h') :=
  ⟨a.1.fun_mul b.1, by rw [fderiv_fun_mul a.1.differentiableAt b.1.differentiableAt]; simp [a.2, b.2]; ring⟩
theorem sum {ι : Type} (s : Finset ι) {F : ι → SymmetricCoordinateSpace g → ℂ} {F' : ι → ℂ} (a : ∀ i, AnalyticAtWithDirDeriv v Δ (F i) (F' i)) :
    AnalyticAtWithDirDeriv v Δ (fun u => ∑ i ∈ s, F i u) (∑ i ∈ s, F' i) :=
  ⟨Finset.analyticAt_fun_sum _ fun i _ => (a i).1, by
    rw [fderiv_fun_sum fun i _ => (a i).1.differentiableAt]; simp [fun i => (a i).2]⟩
theorem comp (a : AnalyticAtWithDirDeriv v Δ f f') {k : ℂ → ℂ} {k' : ℂ} (hk : AnalyticAt ℂ k (f v)) (d : HasDerivAt k k' (f v)) :
    AnalyticAtWithDirDeriv v Δ (fun u => k (f u)) (k' * f') :=
  ⟨hk.comp a.1, by
    have := (d.comp_hasFDerivAt v a.1.differentiableAt.hasFDerivAt).fderiv
    rw [show (fun u => k (f u)) = k ∘ f from rfl, this]; simp [a.2]⟩
theorem div (a : AnalyticAtWithDirDeriv v Δ f f') (b : AnalyticAtWithDirDeriv v Δ h h') (n : h v ≠ 0) :
    AnalyticAtWithDirDeriv v Δ (fun u => f u / h u) (f' / h v - f v / h v * (h' / h v)) := by
  simp only [div_eq_mul_inv]
  exact (a.mul (b.comp (analyticAt_inv n) (hasDerivAt_inv n))).eq (by ring)
end AnalyticAtWithDirDeriv
def MatrixAnalyticAtWithDirDeriv {m n : Type} (v Δ : SymmetricCoordinateSpace g) (F : SymmetricCoordinateSpace g → Matrix m n ℂ) (F' : Matrix m n ℂ) : Prop :=
  ∀ i j, AnalyticAtWithDirDeriv v Δ (fun u => F u i j) (F' i j)
theorem MatrixAnalyticAtWithDirDeriv.mul {m n k : Type} [Fintype n] {v Δ : SymmetricCoordinateSpace g} {F : SymmetricCoordinateSpace g → Matrix m n ℂ} {H : SymmetricCoordinateSpace g → Matrix n k ℂ} {F' H'}
    (a : MatrixAnalyticAtWithDirDeriv v Δ F F') (b : MatrixAnalyticAtWithDirDeriv v Δ H H') : MatrixAnalyticAtWithDirDeriv v Δ (fun u => F u * H u) (F' * H v + F v * H') := fun i j =>
  (AnalyticAtWithDirDeriv.sum _ fun l => (a i l).mul (b l j)).eq (by simp [Matrix.mul_apply, Finset.sum_add_distrib])
theorem MatrixAnalyticAtWithDirDeriv.const {m n : Type} {v Δ : SymmetricCoordinateSpace g} (A : Matrix m n ℂ) : MatrixAnalyticAtWithDirDeriv v Δ (fun _ => A) 0 := fun _ _ => AnalyticAtWithDirDeriv.const _
theorem MatrixAnalyticAtWithDirDeriv.blocks {v Δ : SymmetricCoordinateSpace g} {A B C D : SymmetricCoordinateSpace g → Pt g} {A' B' C' D'} (a : MatrixAnalyticAtWithDirDeriv v Δ A A') (b : MatrixAnalyticAtWithDirDeriv v Δ B B') (c : MatrixAnalyticAtWithDirDeriv v Δ C C')
    (d : MatrixAnalyticAtWithDirDeriv v Δ D D') : MatrixAnalyticAtWithDirDeriv v Δ (fun u => fromBlocks (A u) (B u) (C u) (D u)) (fromBlocks A' B' C' D') := by
  rintro (i | i) (j | j)
  exacts [a i j, b i j, c i j, d i j]
theorem analyticAt_matrix_det {n : Type} [Fintype n] [DecidableEq n] {v : SymmetricCoordinateSpace g} {F : SymmetricCoordinateSpace g → Matrix n n ℂ}
    (a : ∀ i j, AnalyticAt ℂ (fun u => F u i j) v) : AnalyticAt ℂ (fun u => (F u).det) v := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul (Finset.analyticAt_fun_prod _ fun i _ => a _ _)
theorem inv_entry {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) (i j : n) :
    B⁻¹ i j = B.det⁻¹ * (B.updateRow j (Pi.single i 1)).det := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
theorem MatrixAnalyticAtWithDirDeriv.inv {v Δ : SymmetricCoordinateSpace g} {B : SymmetricCoordinateSpace g → Pt g} {B'} (b : MatrixAnalyticAtWithDirDeriv v Δ B B') (n : (B v).det ≠ 0) :
    MatrixAnalyticAtWithDirDeriv v Δ (fun u => (B u)⁻¹) (-((B v)⁻¹ * B' * (B v)⁻¹)) := by
  have d := analyticAt_matrix_det fun i j => (b i j).1
  have a : MatrixAnalyticAtWithDirDeriv v Δ (fun u => (B u)⁻¹) (of fun i j => fderiv ℂ (fun u => (B u)⁻¹ i j) v Δ) := fun i j => ⟨by
    refine ((d.fun_inv n).fun_mul (analyticAt_matrix_det (F := fun u => (B u).updateRow j (Pi.single i 1)) fun k l => ?_)).congr
      (Eventually.of_forall fun u => (inv_entry (B u) i j).symm)
    simp only [updateRow_apply]; split_ifs
    exacts [analyticAt_const, (b k l).1], rfl⟩
  have e : _ = (0 : Pt g) := Matrix.ext fun i j => ((a.mul b i j).congr (h := fun _ => (1 : Pt g) i j)
    ((d.continuousAt.eventually_ne n).mono fun u hu => by simp only [nonsing_inv_mul _ hu.isUnit])).2.symm.trans (AnalyticAtWithDirDeriv.const _).2
  convert a using 1
  rw [← neg_mul, ← eq_neg_of_add_eq_zero_left e, Matrix.mul_assoc, mul_nonsing_inv _ n.isUnit, Matrix.mul_one]

theorem fromBlocks_product_identity {τ A B A' B' h E ρ ρ' β : Pt g} (h1 : A * B = 1) (h2 : B * A = 1) (h3 : A' * B' = 1) :
    ((fromBlocks 0 (A * E * A') 0 0 : Mat g ℂ) * (fromBlocks 1 0 (B' * h * B) 1 : Mat g ℂ) + (fromBlocks 1 τ 0 1 : Mat g ℂ) *
      (fromBlocks 0 0 (B' * (β + h * E * h) * B) 0 : Mat g ℂ)) * (fromBlocks A 0 0 B' : Mat g ℂ) +
      (fromBlocks 1 τ 0 1 : Mat g ℂ) * (fromBlocks 1 0 (B' * h * B) 1 : Mat g ℂ) *
        (fromBlocks (-(A * (ρ + E * h))) 0 0 (B' * (ρ' + h * E)) : Mat g ℂ) =
    (fromBlocks 1 τ 0 1 : Mat g ℂ) * (fromBlocks 1 0 (B' * h * B) 1 : Mat g ℂ) * (fromBlocks A 0 0 B' : Mat g ℂ) *
      (fromBlocks (-ρ) E β ρ' : Mat g ℂ) := by
  have k2 : ∀ X : Pt g, B * (A * X) = X := fun X => by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have k3 : ∀ X : Pt g, A' * (B' * X) = X := fun X => by rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
  simp only [fromBlocks_multiply, fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero,
    zero_add, mul_add, add_mul, mul_neg, neg_add, Matrix.mul_assoc, k2, k3, h2, h3, fromBlocks_inj]
  refine ⟨by abel, by abel, by abel, by abel⟩

variable {M : ℕ}
structure Jets (M : ℕ) (μ : (ComplexVec g → ℂ) → SymmetricCoordinateSpace g → ℂ) : Prop where
  f : IsHeatFunctional μ
  j1 : ∀ i, IsPolynomialOnReducedSet (ph M) 1 fun v => μ (ut M v i) v / T0 M v
  j2 : ∀ i j, IsPolynomialOnReducedSet (ph M) 90 fun v => μ (w2 M v i j) v / T0 M v
  j3 : ∀ i j k, IsPolynomialOnReducedSet (ph M) 90 fun v => μ (w3 M v i j k) v / T0 M v
  j4 : ∀ i j k l, IsPolynomialOnReducedSet (ph M) 90 fun v => μ (w4 M v i j k l) v / T0 M v
section
variable (mom : GaussianMomentCalculus)
include mom
theorem t_w2 (v : SymmetricCoordinateSpace g) (i j : Fin g) : IsExpGrowthTestFunction (w2 M v i j) :=
  t_sub mom (t_mul mom (isExpGrowthTestFunction_ut mom M v i) (isExpGrowthTestFunction_ut mom M v j)) (t_const mom _)
theorem t_w3 (v : SymmetricCoordinateSpace g) (i j k : Fin g) : IsExpGrowthTestFunction (w3 M v i j k) :=
  have c := fun z i => t_mul mom (t_const mom z) (isExpGrowthTestFunction_ut mom M v i)
  t_sub mom (t_mul mom (t_mul mom (isExpGrowthTestFunction_ut mom M v i) (isExpGrowthTestFunction_ut mom M v j)) (isExpGrowthTestFunction_ut mom M v k))
    (t_add mom (t_add mom (c _ _) (c _ _)) (c _ _))
theorem isExpGrowthTestFunction_w4 (v : SymmetricCoordinateSpace g) (i j k l : Fin g) : IsExpGrowthTestFunction (w4 M v i j k l) :=
  have c := fun z i j => t_mul mom (t_const mom z) (t_w2 (M := M) mom v i j)
  t_sub mom (t_sub mom (t_mul mom (t_w2 mom v i j) (t_w2 mom v k l))
    (t_add mom (t_add mom (t_add mom (c _ _ _) (c _ _ _)) (c _ _ _)) (c _ _ _))) (t_const mom _)
theorem jets_weightedThetaChar (jt : ThetaJetPolynomial) (hM : IsLargeLevel g M) (c : LevelCharacteristic g M) : Jets M (WeightedThetaChar M c) :=
  ⟨isHeatFunctional_weightedThetaChar mom M c, fun i => IsPolynomialOnReducedSet.var (φ := ph M) (.inr (.inl (c, i))), fun i j => (jt g M hM c i j i i).1,
    fun i j k => (jt g M hM c i j k i).2.1, fun i j k l => (jt g M hM c i j k l).2.2⟩
theorem jets_Th (cmb : CongruenceCharacterExpansion) (jt : ThetaJetPolynomial) (hM : IsLargeLevel g M) (k : Fin g → ℤ) (c : SymplecticIndex g → ℕ) : Jets M (WeightedThetaHalfLevel M k c) := by
  obtain ⟨z, -, hz⟩ := cmb g M k c hM.pos hM.two
  have t : ∀ {b} {F : SymmetricCoordinateSpace g → ComplexVec g → ℂ}, (∀ v, IsExpGrowthTestFunction (F v)) → (∀ d, IsPolynomialOnReducedSet (ph M) b fun v => WeightedThetaChar M d (F v) v / T0 M v) →
      IsPolynomialOnReducedSet (ph M) b fun v => WeightedThetaHalfLevel M k c (F v) v / T0 M v := fun h1 h2 =>
    (IsPolynomialOnReducedSet.sum Finset.univ fun d => (h2 d).const_mul₃ (z d)).congr fun v hv => by
      rw [hz _ (h1 v) v (mem_HS_of_mem_Rd mom hv), Finset.sum_div]; simp only [mul_div_assoc]
  have J := jets_weightedThetaChar mom jt hM
  exact ⟨f_Th mom hM k c, fun i => t (fun v => isExpGrowthTestFunction_ut mom M v i) fun d => (J d).j1 i,
    fun i j => t (fun v => t_w2 mom v i j) fun d => (J d).j2 i j,
    fun i j k => t (fun v => t_w3 mom v i j k) fun d => (J d).j3 i j k,
    fun i j k l => t (fun v => isExpGrowthTestFunction_w4 mom v i j k l) fun d => (J d).j4 i j k l⟩

variable {μ : (ComplexVec g → ℂ) → SymmetricCoordinateSpace g → ℂ} (f : IsHeatFunctional μ) {v : SymmetricCoordinateSpace g} (hv : v ∈ SiegelReducedSet g)
include f hv
theorem contr {F : ComplexVec g → ℂ} (hF : IsExpGrowthTestFunction F) (k : Fin g) :
    μ (fun u => F u * ut M v k u) v = ∑ j, μ (fun u => F u * u j) v * (BB M v)⁻¹ j k := by
  simp only [mul_comm (μ _ v)]
  rw [← f.sum mom (mem_HS_of_mem_Rd mom hv) _ _ fun j => t_mul mom hF (t_co mom j)]
  congr 1; funext u
  simp only [ut, vecMul, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring
omit f in
theorem w2_zero (es : ThetaQuotientEstimate) (hM : IsLargeLevel g M) (i j : Fin g) : WeightedThetaHalfLevel M 0 0 (w2 M v i j) v = 0 := by
  have := (f_Th mom hM 0 0).sum mom (mem_HS_of_mem_Rd mom hv) Finset.univ ![1 / 4, -1 / 4]
    fun r => isExpGrowthTestFunction_hermiteJetPolynomial (M := M) mom (![Pi.single i 1 + Pi.single j 1, Pi.single i 1 - Pi.single j 1] r) v 2
  simp only [weightedThetaHalfLevel_hermiteJetPolynomial_two mom es hM _ hv, mul_zero, Finset.sum_const_zero] at this
  rw [← this]; congr 1; funext u
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cons_val_zero, cons_val_succ, HermiteJetPolynomial, yw_eq_sum_mul_ut, hw, w2, mulVec_add, mulVec_sub,
    dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, Pi.add_apply, Pi.sub_apply, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp [Pi.single_apply, hh_swap_indices M v i j]; ring
theorem derivative_normalised_moment (es : ThetaQuotientEstimate) (hM : IsLargeLevel g M) (p : UpperTriangleIndex g) {F : ComplexVec g → ℂ} (hF : IsExpGrowthTestFunction F) :
    AnalyticAtWithDirDeriv v (XX M p v) (fun u => μ F u / T0 M u) (∑ q : Fin g × Fin g, Real.pi * I * sym (Pi.single p 1) q.1 q.2 *
      (μ (fun u => w2 M v q.1 q.2 u * F u) v / T0 M v)) := by
  have hH := mem_HS_of_mem_Rd mom hv
  have e : ∀ u : ComplexVec g, u ⬝ᵥ sym (XX M p v) *ᵥ u = ∑ q : Fin g × Fin g, sym (Pi.single p 1) q.1 q.2 * w2 M v q.1 q.2 u +
      ∑ q : Fin g × Fin g, sym (Pi.single p 1) q.1 q.2 * hh M v q.1 q.2 := fun u => by
    rw [XX, sym_crd_of_transpose_eq (by simp [transpose_mul, sym_T, Matrix.mul_assoc]), ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec u, mulVec_transpose, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
    simp only [dotProduct, mulVec, Finset.mul_sum, w2, ut]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have d : ∀ {μ}, IsHeatFunctional μ → ∀ {F}, IsExpGrowthTestFunction F → AnalyticAtWithDirDeriv v (XX M p v) (μ F) (Real.pi * I * (∑ q : Fin g × Fin g,
      sym (Pi.single p 1) q.1 q.2 * μ (fun u => w2 M v q.1 q.2 u * F u) v +
      (∑ q : Fin g × Fin g, sym (Pi.single p 1) q.1 q.2 * hh M v q.1 q.2) * μ F v)) := fun f F hF =>
    ⟨f.an F hF v hH, by
      have t := fun q : Fin g × Fin g => t_mul mom (t_w2 (M := M) mom v q.1 q.2) hF
      rw [f.heatEquation F hF v hH, ← f.sum mom hH _ _ t, ← f.const_mul₄ _ F,
        ← f.add' hH (t_sum mom _ fun q => t_mul mom (t_const mom _) (t q)) (t_mul mom (t_const mom _) hF)]
      simp only [e, add_mul, Finset.sum_mul _ _ (F _), mul_assoc]⟩
  have h0 : T0 M v ≠ 0 := T0_ne es hM hv 0
  refine ((d f hF).div (d (f_Th mom hM 0 0) (t_one mom)) h0).eq ?_
  have z := w2_zero mom hv es hM
  simp only [Pi.one_apply, mul_one, z, mul_zero, Finset.sum_const_zero, zero_add, mul_assoc, ← Finset.mul_sum,
    ← mul_div_assoc, ← Finset.sum_div]
  change _ / T0 M v - _ * (_ * (_ * (_ * T0 M v))) / T0 M v = _
  change _ - _ / T0 M v * _ / _ = _
  field_simp; ring
end

end SiegelEffective.P
