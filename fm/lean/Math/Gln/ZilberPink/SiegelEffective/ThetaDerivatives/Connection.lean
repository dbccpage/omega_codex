import Gln.ZilberPink.SiegelEffective.ThetaDerivatives.Derivatives

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.P
open SiegelZilberPink Matrix Complex Filter Topology
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace UpperTriangleIndex sym upperTriangleCoords HS)
variable {g M : ℕ}

abbrev SymmetricBasisMatrix (p : UpperTriangleIndex g) : Pt g := sym (Pi.single p 1)
def cE (p : UpperTriangleIndex g) (f : Fin g → Fin g → ℂ) : ℂ := ∑ q : Fin g × Fin g, Real.pi * I * SymmetricBasisMatrix p q.1 q.2 * f q.1 q.2
theorem pl_cE_of_entries {ν : Type} {φ : ν → SymmetricCoordinateSpace g → ℂ} {b : ℕ} (p : UpperTriangleIndex g) {f : Fin g → Fin g → SymmetricCoordinateSpace g → ℂ} (h : ∀ i j, IsPolynomialOnReducedSet φ b (f i j)) :
    IsPolynomialOnReducedSet φ b fun v => cE p fun i j => f i j v := IsPolynomialOnReducedSet.sum _ fun q => (h q.1 q.2).const_mul₃ _
theorem cE_map_add (p : UpperTriangleIndex g) (f f' : Fin g → Fin g → ℂ) : cE p (fun i j => f i j + f' i j) = cE p f + cE p f' := by
  simp only [cE, mul_add, Finset.sum_add_distrib]
theorem connectionEntry_sum_mul (p : UpperTriangleIndex g) (f : Fin g → Fin g → Fin g → ℂ) (a : Fin g → ℂ) :
    ∑ k, cE p (f k) * a k = cE p fun i j => ∑ k, f k i j * a k := by
  simp only [cE, Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
theorem cE_symmetrized_eq_dotProduct (p : UpperTriangleIndex g) (x y : Fin g → ℂ) :
    cE p (fun i j => y i * x j + y j * x i) = 2 * Real.pi * I * (x ⬝ᵥ SymmetricBasisMatrix p *ᵥ y) := by
  have h : ∀ x y : Fin g → ℂ, cE p (fun i j => y j * x i) = Real.pi * I * (x ⬝ᵥ SymmetricBasisMatrix p *ᵥ y) := fun x y => by
    simp only [cE, Fintype.sum_prod_type, dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [cE_map_add, h]
  simp only [mul_comm (y _)]
  rw [h, dotProduct_mulVec y, ← mulVec_transpose, sym_T, dotProduct_comm]; ring

section
variable (mom : GaussianMomentCalculus) (es : ThetaQuotientEstimate) (hM : IsLargeLevel g M) (p : UpperTriangleIndex g) {μ : (ComplexVec g → ℂ) → SymmetricCoordinateSpace g → ℂ} (f : IsHeatFunctional μ) {v : SymmetricCoordinateSpace g} (hv : v ∈ SiegelReducedSet g)
include mom es hM f hv
theorem hd0 : AnalyticAtWithDirDeriv v (XX M p v) (fun u => μ 1 u / T0 M u) (cE p fun i j => μ (w2 M v i j) v / T0 M v) := by
  simpa only [Pi.one_apply, mul_one, cE] using derivative_normalised_moment mom f hv es hM p (t_one mom)
theorem hd1 : ∃ d : Fin g → ℂ, (∀ j, AnalyticAtWithDirDeriv v (XX M p v) (fun u => μ (fun x => x j) u / T0 M u) (d j)) ∧
    ∀ k, (d ᵥ* (BB M v)⁻¹) k = cE p (fun i j => μ (w3 M v i j k) v / T0 M v) +
      ((fun l => μ (ut M v l) v / T0 M v) ᵥ* (SymmetricBasisMatrix p * (2 * Real.pi * I : ℂ) • hh M v)) k := by
  refine ⟨fun l => cE p fun i j => μ (fun u => w2 M v i j u * u l) v / T0 M v,
    fun j => derivative_normalised_moment mom f hv es hM p (t_co mom j), fun k => ?_⟩
  have c := fun z i => t_mul mom (t_const mom z) (isExpGrowthTestFunction_ut mom M v i)
  have e : ∀ i j, ∑ l, μ (fun u => w2 M v i j u * u l) v / T0 M v * (BB M v)⁻¹ l k = μ (w3 M v i j k) v / T0 M v +
      (hh M v i k * (μ (ut M v j) v / T0 M v) + hh M v j k * (μ (ut M v i) v / T0 M v)) := fun i j => by
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← mul_div_assoc, ← add_div]
    rw [← contr mom f hv (t_w2 mom v i j), ← f.const_mul₄, ← f.const_mul₄, ← f.add' (mem_HS_of_mem_Rd mom hv) (c _ _) (c _ _),
      ← f.add' (mem_HS_of_mem_Rd mom hv) (t_w3 mom v i j k) (t_add mom (c _ _) (c _ _))]
    congr 2; funext u; simp only [w2, w3]; ring
  refine (connectionEntry_sum_mul p (fun l i j => μ (fun u => w2 M v i j u * u l) v / T0 M v) _).trans ?_
  simp only [e]
  rw [cE_map_add, cE_symmetrized_eq_dotProduct p _ fun i => hh M v i k, Matrix.mul_smul, vecMul_smul]
  rfl
end

theorem der_of : ThetaDerivativeOfInputs := by
  intro mom cmb es jt g M hM
  have JT := jets_Th mom cmb jt hM
  have JC := jets_weightedThetaChar mom jt hM
  have nb : ∀ v ∈ SiegelReducedSet g, ∀ᶠ u in 𝓝 v, u ∈ SiegelReducedSet g := fun v hv => (mom g).2.2.2.2.1.mem_nhds hv
  have ne : ∀ v ∈ SiegelReducedSet g, ∀ i j c, WeightedThetaHalfLevel M (ee i + ee j) c 1 v ≠ 0 := fun v hv => ((es g M hM).2.2 v hv).1
  have n1 : ∀ v ∈ SiegelReducedSet g, ∀ i, WeightedThetaHalfLevel M (ee (some i)) 0 1 v ≠ 0 := fun v hv i => by simpa [ee] using ne v hv (some i) none 0
  have n0 : ∀ v ∈ SiegelReducedSet g, T0 M v ≠ 0 := fun v hv => T0_ne es hM hv 0
  have nB : ∀ v ∈ SiegelReducedSet g, (BB M v).det ≠ 0 := fun v hv => ((es g M hM).2.2 v hv).2.1
  let o : LevelCharacteristic g M := fun _ => ⟨0, hM.pos⟩
  have iv : ∀ i j, IsPolynomialOnReducedSet (ph M) 1 fun v => T0 M v / WeightedThetaHalfLevel M (ee i + ee j) 0 1 v := fun i j =>
    IsPolynomialOnReducedSet.var (φ := ph M) (.inr (.inr ((i, j), o)))
  have i1 : ∀ i, IsPolynomialOnReducedSet (ph M) 1 fun v => T0 M v / WeightedThetaHalfLevel M (ee (some i)) 0 1 v := fun i => by simpa [ee] using iv (some i) none
  have heckeOperator_eq_doubleCosetKernel : ∀ {μ}, IsHeatFunctional μ → ∀ v ∈ SiegelReducedSet g, ∀ k, μ (ut M v k) v / T0 M v =
      ∑ j, μ (fun x => x j) v / T0 M v * (BB M v)⁻¹ j k := fun f v hv k => by
    have := contr (M := M) mom f hv (t_one mom) k
    simp only [Pi.one_apply, one_mul] at this
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← this]
  let d2 := fun (p : UpperTriangleIndex g) (μ : (ComplexVec g → ℂ) → SymmetricCoordinateSpace g → ℂ) v => cE p fun i j => μ (w2 M v i j) v / T0 M v
  let d3 := fun (p : UpperTriangleIndex g) (μ : (ComplexVec g → ℂ) → SymmetricCoordinateSpace g → ℂ) k v => cE p fun i j => μ (w3 M v i j k) v / T0 M v
  let ρ : UpperTriangleIndex g → SymmetricCoordinateSpace g → Pt g := fun p v => of fun l k => (d3 p (WeightedThetaHalfLevel M (ee (some l)) 0) k v -
    (1 : Pt g) l k * d2 p (WeightedThetaHalfLevel M (ee (some l)) 0) v) * (T0 M v / WeightedThetaHalfLevel M (ee (some l)) 0 1 v)
  have pρ : ∀ p l k, IsPolynomialOnReducedSet (ph M) 91 fun v => ρ p v l k := fun p l k =>
    ((pl_cE_of_entries p fun i j => (JT _ _).j3 i j k).sub ((pl_cE_of_entries p (JT _ _).j2).const_mul₃ _)).mul (i1 l)
  let h : SymmetricCoordinateSpace g → Pt g := fun v => (2 * Real.pi * I : ℂ) • hh M v
  have dB : ∀ p, ∀ v ∈ SiegelReducedSet g, MatrixAnalyticAtWithDirDeriv v (XX M p v) (BB M) ((ρ p v + SymmetricBasisMatrix p * h v) * BB M v) := fun p v hv => by
    have hB := mul_nonsing_inv _ (nB v hv).isUnit
    choose d hd e using fun l => hd1 mom es hM p (JT (ee (some l)) 0).f hv
    have k : MatrixAnalyticAtWithDirDeriv v (XX M p v) (BB M) (of fun l j => (d l j - BB M v l j * d2 p (WeightedThetaHalfLevel M (ee (some l)) 0) v) *
        (T0 M v / WeightedThetaHalfLevel M (ee (some l)) 0 1 v)) := fun l j => by
      have a := n1 v hv l
      have b := n0 v hv
      refine (((hd l j).div (hd0 mom es hM p (JT _ _).f hv) (div_ne_zero a b)).congr
        ((nb v hv).mono fun u hu => div_div_div_cancel_right₀ (n0 u hu) _ _)).eq ?_
      simp only [BB, of_apply, d2]; field_simp
    convert k using 1
    refine Eq.trans (congrArg (· * BB M v) (Eq.symm ?_)) (nonsing_inv_mul_cancel_right _ _ (nB v hv).isUnit)
    ext l k
    have a := n1 v hv l
    have b := n0 v hv
    have q : (fun i => WeightedThetaHalfLevel M (ee (some l)) 0 (ut M v i) v / T0 M v) =
        (WeightedThetaHalfLevel M (ee (some l)) 0 1 v / T0 M v) • Pi.single l 1 := by
      funext i
      rw [heckeOperator_eq_doubleCosetKernel (JT _ _).f v hv, Pi.smul_apply, Pi.single_apply, smul_eq_mul, if_congr eq_comm rfl rfl, ← Matrix.one_apply,
        ← hB, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [BB, of_apply]; field_simp
    have e' := e l k
    rw [q, smul_vecMul, single_one_vecMul, Pi.smul_apply, smul_eq_mul] at e'
    have : (of (fun l j => (d l j - BB M v l j * d2 p (WeightedThetaHalfLevel M (ee (some l)) 0) v) * (T0 M v / WeightedThetaHalfLevel M (ee (some l)) 0 1 v)) *
        (BB M v)⁻¹) l k = ((d l ᵥ* (BB M v)⁻¹) k - (BB M v * (BB M v)⁻¹) l k * d2 p (WeightedThetaHalfLevel M (ee (some l)) 0) v) *
          (T0 M v / WeightedThetaHalfLevel M (ee (some l)) 0 1 v) := by
      simp only [Matrix.mul_apply, of_apply, vecMul, dotProduct, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hB, e']
    simp only [Matrix.add_apply, ρ, of_apply, d3, h, Matrix.row]; field_simp; ring
  have dA : ∀ p, ∀ v ∈ SiegelReducedSet g, MatrixAnalyticAtWithDirDeriv v (XX M p v) (fun u => (BB M u)⁻¹) (-((BB M v)⁻¹ * (ρ p v + SymmetricBasisMatrix p * h v))) := fun p v hv => by
    simpa only [Matrix.mul_assoc, mul_nonsing_inv _ (nB v hv).isUnit, Matrix.mul_one] using (dB p v hv).inv (nB v hv)
  have dφ : ∀ p a, ∃ D, IsPolynomialOnReducedSet (ph M) 200 D ∧ ∀ v ∈ SiegelReducedSet g, AnalyticAtWithDirDeriv v (XX M p v) (ph M a) (D v) := by
    rintro p (c | ⟨c, k⟩ | ⟨⟨i, j⟩, c⟩)
    · exact ⟨_, (pl_cE_of_entries p (JC c).j2).mono, fun v hv => hd0 mom es hM p (JC c).f hv⟩
    · refine ⟨_, ((pl_cE_of_entries p fun i j => (JC c).j3 i j k).mono.sub (IsPolynomialOnReducedSet.sum Finset.univ fun l => ((JC c).j1 l).mul (pρ p l k))).mono,
        fun v hv => ?_⟩
      obtain ⟨d, hd, e⟩ := hd1 mom es hM p (JC c).f hv
      refine ((AnalyticAtWithDirDeriv.sum Finset.univ fun j => (hd j).mul (dA p v hv j k)).congr
        ((nb v hv).mono fun u hu => (heckeOperator_eq_doubleCosetKernel (JC c).f u hu k).symm)).eq ?_
      have q : (fun l => WeightedThetaChar M c (ut M v l) v / T0 M v) = (fun j => WeightedThetaChar M c (fun x => x j) v / T0 M v) ᵥ* (BB M v)⁻¹ :=
        funext (heckeOperator_eq_doubleCosetKernel (JC c).f v hv)
      rw [Finset.sum_add_distrib]
      change (d ᵥ* _) k + ((fun j => WeightedThetaChar M c (fun x => x j) v / T0 M v) ᵥ* _) k =
        _ - ((fun l => WeightedThetaChar M c (ut M v l) v / T0 M v) ᵥ* ρ p v) k
      rw [vecMul_neg, ← vecMul_vecMul, ← q, vecMul_add, e]
      simp only [Pi.neg_apply, Pi.add_apply, h]; ring
    · let a : N0 g M := .inr (.inr ((i, j), c))
      refine ⟨_, (((pl_cE_of_entries p (JT (ee i + ee j) fun i => c i).j2).mul ((IsPolynomialOnReducedSet.var a).mul (IsPolynomialOnReducedSet.var a))).neg).mono, fun v hv => ?_⟩
      have a1 := ne v hv i j fun i => c i
      have b := n0 v hv
      refine (((AnalyticAtWithDirDeriv.const 1).div (hd0 mom es hM p (JT _ _).f hv) (div_ne_zero a1 b)).congr
        (Eventually.of_forall fun u => one_div_div _ _)).eq ?_
      simp only [a, ph]; field_simp; ring
  refine ⟨fun a v hv => ?_, fun p => ⟨fun a => ?_, fun k => ?_, ?_⟩⟩
  · rcases a with c | ⟨c, k⟩ | ⟨⟨i, j⟩, c⟩
    · exact ((JC c).f.an _ (t_one mom) v (mem_HS_of_mem_Rd mom hv)).fun_div ((JT 0 0).f.an _ (t_one mom) v (mem_HS_of_mem_Rd mom hv)) (n0 v hv)
    · obtain ⟨D, -, hD⟩ := dφ ⟨(k, k), le_rfl⟩ (.inr (.inl (c, k)))
      exact (hD v hv).1
    · exact ((JT 0 0).f.an _ (t_one mom) v (mem_HS_of_mem_Rd mom hv)).fun_div ((JT _ _).f.an _ (t_one mom) v (mem_HS_of_mem_Rd mom hv))
        (ne v hv i j _)
  · obtain ⟨D, h1, h2⟩ := dφ p a
    exact h1.congr fun v hv => (h2 v hv).2
  · refine (((((pl_cE_of_entries p (JT (ee (some k.1.1) + ee (some k.1.2)) 0).j2).mul (iv (some k.1.1) (some k.1.2))).sub
      ((pl_cE_of_entries p (JT (ee (some k.1.1)) 0).j2).mul (i1 k.1.1))).sub
      ((pl_cE_of_entries p (JT (ee (some k.1.2)) 0).j2).mul (i1 k.1.2))).const_mul₃ (2 * Real.pi * I)⁻¹).mono.congr fun v hv => ?_
    have an := fun q => ((es g M hM).1 q v hv).1
    have s : AnalyticAtWithDirDeriv v (XX M p v) (fun u => u k + psi M u k) (VectorFieldJacobian M v p k) := (AnalyticAtWithDirDeriv.add
      ⟨(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : UpperTriangleIndex g => ℂ) k).analyticAt v, rfl⟩ ⟨an k, rfl⟩).eq (by
        rw [ContinuousLinearMap.fderiv, VectorFieldJacobian, of_apply, Pi.add_apply,
          fderiv_pi (φ := fun q u => psi M u q) fun q => (an q).differentiableAt]
        rfl)
    have x := ((AnalyticAtWithDirDeriv.const (2 * Real.pi * I)).mul s).comp analyticAt_cexp (hasDerivAt_exp _)
    have H := fun k => hd0 mom es hM p (JT k 0).f hv
    have a1 := n1 v hv k.1.1
    have a2 := n1 v hv k.1.2
    have a3 := ne v hv (some k.1.1) (some k.1.2) 0
    have b := n0 v hv
    have y := ((H (ee (some k.1.1) + ee (some k.1.2))).div ((H _).mul (H _))
      (mul_ne_zero (div_ne_zero a1 b) (div_ne_zero a2 b))).congr (h := fun u => ex (u k + psi M u k))
      ((nb v hv).mono fun u hu => by
        have := n0 u hu; have := n1 u hu k.1.1; have := n1 u hu k.1.2
        simp only [((es g M hM).2.2 u hu).2.2.2 k]; field_simp)
    have z := x.2.symm.trans y.2
    have w : exp (2 * Real.pi * I * (v k + psi M v k)) = _ := ((es g M hM).2.2 v hv).2.2.2 k
    rw [w, zero_mul, zero_add] at z
    have t := two_pi_I_ne_zero
    generalize 2 * (Real.pi : ℂ) * I = κ at t z ⊢
    field_simp at z ⊢
    linear_combination z
  · let β : SymmetricCoordinateSpace g → Pt g := fun v => of fun k l => 2 * Real.pi * I * cE p fun i j => WeightedThetaHalfLevel M 0 0 (w4 M v i j k l) v / T0 M v
    refine ⟨fun v => fromBlocks (-ρ p v) (SymmetricBasisMatrix p) (β v) (ρ p v)ᵀ, ?_, fun v hv i j => ?_⟩
    · rintro (i | i) (j | j)
      exacts [(pρ p i j).neg.mono, IsPolynomialOnReducedSet.const _, ((pl_cE_of_entries p fun a b => (JT 0 0).j4 a b i j).const_mul₃ _).mono, (pρ p j i).mono]
    have h1 := nonsing_inv_mul _ (nB v hv).isUnit
    have h2 := mul_nonsing_inv _ (nB v hv).isUnit
    have h3 : (BB M v)⁻¹ᵀ * (BB M v)ᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
    have h4 : (BB M v)ᵀ * (BB M v)⁻¹ᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
    have un : ∀ X : Pt g, (BB M v)ᵀ * ((BB M v)⁻¹ᵀ * X * (BB M v)⁻¹) * BB M v = X := fun X => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h4, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
    have eH : (2 * Real.pi * I : ℂ) • mm M v = (BB M v)ᵀ * h v * BB M v := by
      simp only [h, hh, Matrix.mul_smul, Matrix.smul_mul, un]
    have hT : (h v)ᵀ = h v := by ext i j; simp only [h, transpose_apply, Matrix.smul_apply, hh_swap_indices M v i j]
    have dτ : MatrixAnalyticAtWithDirDeriv v (XX M p v) sym ((BB M v)⁻¹ * SymmetricBasisMatrix p * (BB M v)⁻¹ᵀ) := fun i j => ⟨analyticAt_sym_entry₂ i j v, by
      rw [← sym_crd_of_transpose_eq (X := _ * _ * _) (by simp [transpose_mul, sym_T, Matrix.mul_assoc])]
      change _ = sym (XX M p v) i j
      generalize XX M p v = Δ
      simp only [sym, of_apply]
      split_ifs <;> exact DFunLike.congr_fun (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : UpperTriangleIndex g => ℂ) _).fderiv Δ⟩
    have dH : MatrixAnalyticAtWithDirDeriv v (XX M p v) (fun u => (2 * Real.pi * I : ℂ) • mm M u) ((BB M v)ᵀ * (β v + h v * SymmetricBasisMatrix p * h v) * BB M v) := by
      have f := (JT 0 0).f
      have hH := mem_HS_of_mem_Rd mom hv
      let D : Pt g := of fun k l => cE p fun i j => WeightedThetaHalfLevel M 0 0 (fun u => w2 M v i j u * (u k * u l)) v / T0 M v
      have e : (2 * Real.pi * I : ℂ) • ((BB M v)⁻¹ᵀ * D * (BB M v)⁻¹) = β v + h v * SymmetricBasisMatrix p * h v := by
        ext k l
        have c := fun z i j => t_mul mom (t_const mom z) (t_w2 (M := M) mom v i j)
        have e1 : ∀ i j, ∑ b, (∑ a, WeightedThetaHalfLevel M 0 0 (fun u => w2 M v i j u * (u a * u b)) v / T0 M v * (BB M v)⁻¹ a k) *
            (BB M v)⁻¹ b l = WeightedThetaHalfLevel M 0 0 (w4 M v i j k l) v / T0 M v + (hh M v i l * hh M v k j + hh M v j l * hh M v k i) := by
          intro i j
          have b := n0 v hv
          have r : ∀ b, ∑ a, WeightedThetaHalfLevel M 0 0 (fun u => w2 M v i j u * (u a * u b)) v * (BB M v)⁻¹ a k =
              WeightedThetaHalfLevel M 0 0 (fun u => w2 M v i j u * ut M v k u * u b) v := fun b => by
            have := contr (M := M) mom f hv (t_mul mom (t_w2 (M := M) mom v i j) (t_co mom b)) k
            refine (Finset.sum_congr rfl fun a _ => ?_).trans (this.symm.trans ?_)
            · congr 2; funext u; ring
            · congr 1; funext u; ring
          simp only [div_mul_eq_mul_div, ← Finset.sum_div, r]
          rw [← contr mom f hv (t_mul mom (t_w2 mom v i j) (isExpGrowthTestFunction_ut mom M v k)), div_add' _ _ _ b]
          have s := f.sum mom hH Finset.univ ![1, hh M v i k, hh M v i l, hh M v j k, hh M v j l, hh M v k l,
            hh M v i l * hh M v k j + hh M v j l * hh M v k i]
            (F := ![w4 M v i j k l, w2 M v j l, w2 M v j k, w2 M v i l, w2 M v i k, w2 M v i j, 1]) fun r => by
              fin_cases r
              exacts [isExpGrowthTestFunction_w4 mom v _ _ _ _, t_w2 mom v _ _, t_w2 mom v _ _, t_w2 mom v _ _, t_w2 mom v _ _, t_w2 mom v _ _,
                t_one mom]
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cons_val_zero, cons_val_succ, w2_zero mom hv es hM, mul_zero,
            zero_add, add_zero, one_mul] at s
          rw [T0, ← s]; congr 2; funext u
          simp only [w4, w2, Pi.one_apply, hh_swap_indices M v j k, hh_swap_indices M v i k]; ring
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply (M := _ * D), Matrix.mul_apply (N := D), transpose_apply, D,
          of_apply, mul_comm ((BB M v)⁻¹ _ k), connectionEntry_sum_mul, e1]
        rw [cE_map_add, cE_symmetrized_eq_dotProduct p (fun j => hh M v k j) fun i => hh M v i l, mul_add, Matrix.mul_assoc]
        simp only [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        rfl
      rw [← e, Matrix.mul_smul, Matrix.smul_mul, un]
      exact fun k l => ((AnalyticAtWithDirDeriv.const _).mul (derivative_normalised_moment mom f hv es hM p (t_mul mom (t_co mom k) (t_co mom l)))).eq (by
        rw [zero_mul, zero_add]; rfl)
    have dT : MatrixAnalyticAtWithDirDeriv v (XX M p v) (fun u => (BB M u)ᵀ) ((BB M v)ᵀ * ((ρ p v)ᵀ + h v * SymmetricBasisMatrix p)) := fun i j =>
      (dB p v hv j i).eq (by
        rw [← transpose_apply (_ * _), transpose_mul, transpose_add, transpose_mul, hT, sym_T])
    have := ((((MatrixAnalyticAtWithDirDeriv.const 1).blocks dτ (MatrixAnalyticAtWithDirDeriv.const 0) (MatrixAnalyticAtWithDirDeriv.const 1)).mul ((MatrixAnalyticAtWithDirDeriv.const 1).blocks (MatrixAnalyticAtWithDirDeriv.const 0) dH (MatrixAnalyticAtWithDirDeriv.const 1))).mul
      ((dA p v hv).blocks (MatrixAnalyticAtWithDirDeriv.const 0) (MatrixAnalyticAtWithDirDeriv.const 0) dT) i j).2
    rw [eH, fromBlocks_product_identity h1 h2 h3, ← eH] at this
    exact this

end SiegelEffective.P
