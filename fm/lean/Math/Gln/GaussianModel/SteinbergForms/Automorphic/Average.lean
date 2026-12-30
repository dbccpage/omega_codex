import Gln.GaussianModel.SteinbergForms.Automorphic.Coefficient
import Gln.GaussianModel.SteinbergRankThree.Automorphic.CompactImage.PeterWeyl

noncomputable section
namespace SteinbergForms.Analysis
open Filter Topology Finset MeasureTheory ComplexConjugate GaussianFoundations Automorphic SteinbergRankThree.Analysis.Image
open Complex (exp I)

theorem exponential_mem {V M : Submodule ℂ (ℝ → ℂ)} [FiniteDimensional ℂ V] {f : ℝ → ℂ} (c : Continuous f) (h : ∀ t, (f <| t + ·) ∈ V)
    (m : ∀ (k : ℕ) (z : ℂ), (fun t : ℝ => t ^ k * exp (z * t)) ∈ M) : f ∈ M := by
  let W : Submodule ℂ (ℝ → ℂ) := ⟨⟨⟨{f | Continuous f ∧ ∀ t, (f <| t + ·) ∈ V}, fun a b => ⟨a.1.add b.1, fun t => V.add_mem (a.2 t) (b.2 t)⟩⟩,
    continuous_const, fun _ => V.zero_mem⟩, fun c _ a => ⟨a.1.const_smul c, fun t => V.smul_mem c (a.2 t)⟩⟩
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le (S₂ := V) fun f m => by simpa using m.2 0
  let U : Submodule ℂ (ℝ → ℂ) := ⟨⟨⟨{F | ∃ f : W, ∀ t, HasDerivAt F (f.1 t) t}, fun ⟨f, a⟩ ⟨g, b⟩ => ⟨f + g, fun t => (a t).add (b t)⟩⟩,
    0, fun _ => hasDerivAt_const ..⟩, fun c _ ⟨f, a⟩ => ⟨c • f, fun t => (a t).const_smul c⟩⟩
  obtain ⟨D, d⟩ : ∃ D : U →ₗ[ℂ] W, ∀ F t, HasDerivAt F.1 ((D F).1 t) t := by
    choose D d using fun F : U => F.2
    exact ⟨⟨⟨D, fun F G => by ext t; exact (d _ t).unique ((d F t).add (d G t))⟩, fun c F => by ext t; exact (d _ t).unique ((d F t).const_smul c)⟩, d⟩
  have : FiniteDimensional ℂ U := .of_injective (D.prod (.proj 0 ∘ₗ U.subtype)) <| (injective_iff_map_eq_zero _).2 fun F e => by
    have z : D F = 0 := congr(($e).1)
    ext t; exact (is_const_of_deriv_eq_zero (fun t => (d F t).differentiableAt) (fun t => by simp [(d F t).deriv, z]) t 0).trans congr(($e).2)
  have le : W ≤ U := fun f m => by
    obtain ⟨F, d⟩ : ∃ F : ℝ → ℂ, ∀ t, HasDerivAt F (f t) t := ⟨_, fun t => (m.1.integral_hasStrictDerivAt 0 t).hasDerivAt⟩
    refine U.closed_of_finiteDimensional.mem_of_tendsto (tendsto_pi_nhds.2 fun t => (d t).tendsto_slope_zero) (.of_forall fun s => ?_)
    exact U.smul_of_tower_mem s⁻¹ (U.sub_mem (x := (F <| · + s)) ⟨⟨(f <| · + s), m.1.comp (by fun_prop), fun t => by simpa [add_right_comm] using m.2 (t + s)⟩,
      fun t => (d _).comp_add_const t s⟩ ⟨⟨f, m⟩, d⟩)
  obtain ⟨D, d⟩ : ∃ D : Module.End ℂ W, ∀ F t, HasDerivAt F.1 ((D F).1 t) t := ⟨D ∘ₗ Submodule.inclusion le, fun F => d ⟨F, le F.2⟩⟩
  refine D.iSup_maxGenEigenspace_eq_top.ge.trans (iSup_le (a := M.comap W.subtype) fun z f k => ?_) (Submodule.mem_top (x := ⟨f, c, h⟩))
  obtain ⟨k, e⟩ := (D.mem_maxGenEigenspace z f).1 k
  have (k : ℕ) (f : W) (e : ((D - z • 1) ^ k) f = 0) : ∃ a : Fin k → ℂ, ∀ t : ℝ, f.1 t = (∑ i, a i * t ^ i.1) * exp (z * t) := by
    induction k generalizing f with
    | zero => simp_all
    | succ k ih =>
      obtain ⟨a, e⟩ := ih ((D - z • 1) f) (by rwa [pow_succ] at e)
      have (t : ℝ) : HasDerivAt (fun t : ℝ => f.1 t / exp (z * t) - ∑ i, a i / (i + 1) * (t : ℂ) ^ (i.1 + 1)) 0 t := by
        have x : HasDerivAt Complex.ofReal 1 t := (hasDerivAt_id t).ofReal_comp
        refine (((d f t).fun_div (x.const_mul z).cexp (by simp)).fun_sub (.fun_sum fun i _ => (x.fun_pow _).const_mul _)).congr_deriv ?_
        simp [← mul_assoc, Nat.cast_add_one_ne_zero, eq_add_of_sub_eq (e t)]; field_simp; ring
      refine ⟨Fin.cons (f.1 0) fun i => a i / (i + 1), fun t => (div_eq_iff (by simp)).1 ?_⟩
      simpa [Fin.sum_univ_succ, sub_eq_iff_eq_add] using is_const_of_deriv_eq_zero (fun t => (this t).differentiableAt) (fun t => (this t).deriv) t 0
  obtain ⟨a, e⟩ := this k f e
  show f.1 ∈ M
  convert sum_mem fun i (_ : i ∈ univ) => M.smul_mem (a i) (m i z)
  ext; simp [e, sum_mul, mul_assoc]

theorem exists_entries {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K] [T2Space K] [MeasurableSpace K]
    [BorelSpace K] (μ : Measure K) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (V : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ V] : ∃ (d : ℕ) (e : Fin d → C(K, ℂ)),
    (∀ i, e i ∈ StarAlgebra.adjoin ℂ (entries K)) ∧ ∀ f ∈ translating V, ∀ x, f x = ∑ i, (∫ y, f y * conj (e i y) ∂μ) * e i x := by
  obtain ⟨d, e, m, one, sum⟩ : ∃ (d : ℕ) (e : Fin d → C(K, ℂ)), (∀ i, e i ∈ translating V) ∧ (∀ i j, ∫ y, e i y * conj (e j y) ∂μ = if j = i then 1 else 0) ∧
      ∀ f ∈ translating V, ∑ i, (∫ y, f y * conj (e i y) ∂μ) • e i = f := by
    have B := stdOrthonormalBasis ℂ ((translating V).map (ContinuousMap.toLp (E := ℂ) 2 μ ℂ).toLinearMap)
    choose e m k using fun i => (B i).2
    replace k (i) : ContinuousMap.toLp 2 μ ℂ (e i) = B i := k i
    refine ⟨_, e, m, fun i j => ?_, fun f m => ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ ?_⟩
    · rw [← ContinuousMap.inner_toLp, k, k]; exact B.inner_eq_ite j i
    · simpa only [map_sum, map_smul, ← ContinuousMap.inner_toLp, k, Submodule.coe_sum] using! congrArg Subtype.val (B.sum_repr' ⟨_, f, m, rfl⟩)
  replace sum (f : C(K, ℂ)) (m : f ∈ translating V) (x) : f x = ∑ i, (∫ y, f y * conj (e i y) ∂μ) * e i x := by simpa using congr($(sum f m) x).symm
  let ρ (g : K) : Matrix (Fin d) (Fin d) ℂ := .of fun i j => ∫ y, e i (g * y) * conj (e j y) ∂μ
  have mul (i g x) : e i (g * x) = ∑ j, ρ g i j * e j x := sum ((e i).comp (.mulLeft g)) (fun k => by simpa [mul_assoc] using m i (g * k)) x
  let R : K →* Matrix (Fin d) (Fin d) ℂ := ⟨⟨ρ, by ext; simp [ρ, one, Matrix.one_apply, eq_comm]⟩, fun g h => by
    ext i j
    show ∫ y, _ ∂μ = _
    simp only [mul_assoc, mul i g, sum_mul]
    exact (integral_finsetSum _ fun _ _ => integrable μ (by fun_prop)).trans (sum_congr rfl fun _ _ => integral_const_mul ..)⟩
  have u (g) : R g ∈ Matrix.unitaryGroup _ ℂ := Matrix.mem_unitaryGroup_iff.2 <| .trans (congrArg _ <| by
    ext i j
    refine integral_conj.symm.trans (.trans ?_ (integral_mul_left_eq_self _ g)); simp [mul_comm]) (map_mul_eq_one R (mul_inv_cancel g))
  have c : Continuous R := continuous_matrix fun i j => by
    simpa using! continuous_parametric_integral_of_continuous (μ := μ) (f := fun g y => e i (g * y) * conj (e j y)) (by fun_prop) isCompact_univ
  refine ⟨d, e, fun i => ?_, sum⟩
  rw [show e i = ∑ j, e j 1 • ⟨_, c.matrix_elem i j⟩ by ext g; simpa [mul_comm] using! mul i g 1]
  exact sum_mem fun j _ => SMulMemClass.smul_mem _ (StarAlgebra.subset_adjoin _ _ ⟨_, _, _, R, c, u, i, j, fun _ => rfl⟩)

theorem exists_average {Z : Flow} {H : Subgroup Z} (o : IsOpen (H : Set Z)) {φ : H → ℂ} (h : IsCoefficient φ) {M : Submodule ℂ (H → ℂ)}
    (m : ∀ (k : ℕ) (x : ℝ) {d f}, IsChar d f → (fun g : H => Z.pos g ^ k * exp (x * Z.pos g) * f g) ∈ M) :
    ∃ Φ ∈ M, ∀ u c, (∀ g, φ (g * u * g⁻¹) = c) → Φ u = c := by
  let K := (Z.posHom.comp H.subtype).ker
  have : CompactSpace K := isCompact_iff_compactSpace.1 ((H.isClosed_of_isOpen o).isClosedEmbedding_subtypeVal.isCompact_preimage Z.isCompact_ker)
  let μ : Measure K := .haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let r : C(ℝ, H) := ⟨fun t => ⟨_, Automorphic.Curve.real_mem o t⟩, by fun_prop⟩
  have comm (t g) : Commute (r t) g := Subtype.ext (Z.real_comm ..)
  have add (s t) : r (s + t) = r s * r t := Subtype.ext (Z.real_add ..)
  obtain ⟨q, split⟩ : ∃ q : H →ₜ* K, ∀ g : H, r (Z.pos g) * q g = g := ⟨⟨.mk' (fun g => ⟨(r (Z.pos g))⁻¹ * g, show Z.pos _ = 0 by simp [r]⟩) fun g k => Subtype.ext <| by
    simp only [Subgroup.coe_mul, Z.pos_mul, add_comm (Z.pos g), add, mul_inv_rev]; exact (comm _ g).inv_left.mul_mul_mul_comm .., .subtype_mk (by fun_prop) _⟩,
    fun _ => mul_inv_cancel_left ..⟩
  clear_value r
  obtain ⟨_, b, a, -, fin, -⟩ := h.exists_basis
  have c := h.continuous
  have span {X : Type} {n} (b : Fin n → X → ℂ) := FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
  obtain ⟨d, e, mem, sum⟩ := exists_entries μ (.span ℂ (.range fun i (x : K) => b i x))
  replace sum (t) (x : K) : φ (r t * x) = ∑ i, (∫ y, φ (r t * y) * conj (e i y) ∂μ) * e i x := sum ⟨fun x => φ (r t * x), by fun_prop⟩
    (fun g => (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨(a · (r t * g)), by ext; simp [← fin, mul_assoc]⟩) x
  refine ⟨∑ i, fun g : H => (∫ y, φ (r (Z.pos g) * y) * conj (e i y) ∂μ) * ∫ x, e i (x⁻¹ * q g * x) ∂μ, sum_mem fun i _ => ?_, fun u z k => ?_⟩
  · let B : (ℝ → ℂ) →ₗ[ℂ] (K → ℂ) →ₗ[ℂ] H → ℂ := (LinearMap.mul ℂ _).compl₁₂ (.funLeft ℂ ℂ (Z.pos ·.1)) (.funLeft ℂ ℂ q)
    refine exponential_mem (M := M.comap (B.flip fun g => ∫ x, e i (x⁻¹ * g * x) ∂μ)) (f := fun t => ∫ y, φ (r t * y) * conj (e i y) ∂μ)
      (V := .span ℂ (.range fun j t => ∫ y, b j (r t * y) * conj (e i y) ∂μ)) ?_ (fun t => (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨(a · (r t)), ?_⟩) fun k z =>
      (Submodule.span_le (p := M.comap (B fun t => t ^ k * exp (z * t)))).2 ?_ (average_mem μ (mem i))
    · simpa using continuous_parametric_integral_of_continuous (μ := μ) (f := fun t y => φ (r t * y) * conj (e i y)) (by fun_prop) isCompact_univ
    · ext s
      simp only [add, mul_assoc, fin (r t), sum_mul, Finset.sum_apply]
      exact ((integral_finsetSum _ fun _ _ => integrable μ (by fun_prop)).trans (sum_congr rfl fun _ _ => integral_const_mul ..)).symm
    rintro f ⟨_, char⟩
    have w : IsChar 1 fun g : H => exp ((z.im * Z.pos g : ℝ) * I) :=
      isChar_one_iff.2 ⟨by fun_prop, fun _ => Complex.norm_exp_ofReal_mul_I _, by simp [mul_add, add_mul, Complex.exp_add]⟩
    show (fun g : H => Z.pos g ^ k * exp (z * Z.pos g) * f (q g)) ∈ M
    convert m k z.re (w.mul (char.comp q.1 q.2)) using 2
    conv_lhs => rw [← z.re_add_im, add_mul, Complex.exp_add]
    simp; ring_nf
  have (x : K) : φ (r (Z.pos u) * ↑(x⁻¹ * q u * x)) = z := by
    simp only [Subgroup.coe_mul, ← mul_assoc]
    rw [comm, mul_assoc _ (r _), split]; simpa using k x⁻¹
  simp only [Finset.sum_apply, ← integral_const_mul]
  rw [← integral_finsetSum _ fun _ _ => integrable μ (by fun_prop)]
  simp only [← sum, this]; simp

end SteinbergForms.Analysis
