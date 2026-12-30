import Gln.GaussianModel.MaassForms.Adelic.SmoothFunctions
import Gln.GaussianModel.MaassForms.Adelic.HilbertSchmidt
import Gln.GaussianModel.MaassForms.Adelic.Operators.Unfolding

noncomputable section
namespace Maass.Adelic
open Filter Topology MeasureTheory Set Operators
open scoped MatrixGroups RealInnerProductSpace Pointwise
variable (ℓ : ℕ) [Fact ℓ.Prime]

abbrev L2 := Lp ℝ 2 (volume : Measure (Edges ℓ))

variable {ℓ} in
def FromVertex (odd : Bool) (f : Edges ℓ → ℝ) : Prop := ∀ γ ∈ Γv ℓ odd.toInt, ∀ᵐ g : G ℓ, f ↑(g * γ) = f g

def harmonic : Submodule ℝ (L2 ℓ) := (Submodule.span ℝ {f : L2 ℓ | ∃ odd, FromVertex odd f})ᗮ

instance : CompleteSpace (harmonic ℓ) := Submodule.instOrthogonalCompleteSpace _

def H : Type := harmonic ℓ
instance : NormedAddCommGroup (H ℓ) := inferInstanceAs (NormedAddCommGroup (harmonic ℓ))
instance : InnerProductSpace ℝ (H ℓ) := inferInstanceAs (InnerProductSpace ℝ (harmonic ℓ))
instance : CompleteSpace (H ℓ) := inferInstanceAs (CompleteSpace (harmonic ℓ))

variable {ℓ} {φ ψ : G ℓ → ℝ}

def H.toLp : H ℓ →ₗᵢ[ℝ] L2 ℓ := (harmonic ℓ).subtypeₗᵢ
theorem H.range_toLp : range (H.toLp (ℓ := ℓ)) = harmonic ℓ := Subtype.range_coe

theorem mem_harmonic {f : L2 ℓ} : f ∈ harmonic ℓ ↔ ∀ odd, ∀ᵐ g : G ℓ, ∑ i, f (g * rat (slToRationalGL (adjacentEdgeMatrix ℓ odd i)) : G ℓ) = 0 := by
  have i : Integrable f := (Lp.memLp f).integrable one_le_two
  refine ⟨fun h odd => ?_, fun h => ?_⟩
  · have := (integral_around odd i).1.ae_eq_zero_of_forall_setIntegral_eq_zero fun t m _ => by
      have m' := (measurePreserving_endOf odd).measurable m
      obtain ⟨k, e⟩ : ∃ k : L2 ℓ, k =ᵐ[volume] (endOf odd ⁻¹' t).indicator fun _ => 1 := ⟨indicatorConstLp 2 m' (by finiteness) 1, indicatorConstLp_coeFn⟩
      have v : FromVertex odd k := fun γ a => by
        have e := (ae_quotient _).1 e
        filter_upwards [e, (measurePreserving_mul_right volume γ).quasiMeasurePreserving.ae e] with g x y
        classical simp only [x, y, indicator_apply, mem_preimage, endOf_mk, QuotientGroup.mk_mul_of_mem _ a]
      rw [← h k (Submodule.subset_span ⟨odd, v⟩), L2.inner_def, ← integral_indicator m]
      refine (integral_congr_ae (.of_forall fun x => ?_)).trans ((integral_around odd (i.indicator m')).2.trans (integral_congr_ae (e.mono fun x e => ?_)))
      · classical simp [around, indicator_apply, QuotientGroup.mk_mul_of_mem _ (rat_adjacentEdgeMatrix_mem odd _)]
      · classical simp [e, indicator_apply]
    filter_upwards [(ae_quotient _).1 this] with g h
    obtain ⟨γ, e⟩ := QuotientGroup.mk_out_eq_mul (Γv ℓ odd.toInt) g
    rwa [e, around_mul _ _ γ.2] at h
  · refine Submodule.isOrtho_span.2 ?_ (Submodule.mem_span_singleton_self f)
    rintro f rfl k ⟨odd, v⟩
    rw [L2.inner_def, ← (integral_around odd (L2.integrable_inner f k)).2]
    refine integral_eq_zero_of_ae (ae_out _ (P := (around odd _ · = 0)) ?_)
    filter_upwards [h odd, ae_all_iff.2 fun i => v _ (rat_adjacentEdgeMatrix_mem odd i)] with g a b
    simp only [around, b, ← sum_inner, a, inner_zero_left]

theorem H.integral_eq_zero (v : H ℓ) : ∫ x, v.toLp x = 0 := by
  rw [← (integral_around false ((Lp.memLp _).integrable one_le_two)).2]
  exact integral_eq_zero_of_ae (ae_out _ (mem_harmonic.1 (H.range_toLp.le ⟨v, rfl⟩) false))
theorem H.secondCountable : SecondCountableTopology (H ℓ) :=
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  (H.toLp (ℓ := ℓ)).isometry.isEmbedding.secondCountableTopology
attribute [instance] H.secondCountable

theorem exists_rep : ∃ π : G ℓ →* H ℓ →L[ℝ] H ℓ, ∀ g v, (π g v).toLp =ᵐ[volume] fun x => v.toLp (g⁻¹ • x) := by
  have m (g : G ℓ) (v : H ℓ) : DomMulAct.mk g⁻¹ • v.toLp ∈ range H.toLp := H.range_toLp.ge <| mem_harmonic.2 fun odd => by
    filter_upwards [(measurePreserving_mul_left volume g⁻¹).quasiMeasurePreserving.ae (mem_harmonic.1 (H.range_toLp.le ⟨v, rfl⟩) odd),
      ae_all_iff.2 fun i => (measurePreserving_mul_right volume (rat (slToRationalGL (adjacentEdgeMatrix ℓ odd i)))).quasiMeasurePreserving.ae
        ((ae_quotient _).1 (DomMulAct.smul_Lp_ae_eq (.mk g⁻¹) v.toLp))] with x a b
    simpa only [b, Equiv.symm_apply_apply, MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc] using a
  choose π e using m
  have j := (H.toLp (ℓ := ℓ)).injective
  let P g : H ℓ →L[ℝ] H ℓ := LinearMap.mkContinuous ⟨⟨π g, fun _ _ => j (by simp [e])⟩, fun c v => j (by simp [e, smul_comm _ c])⟩ 1
    fun v => by rw [← H.toLp.norm_map]; simp only [LinearMap.coe_mk, AddHom.coe_mk, e]; simp
  have e g v : (P g v).toLp = DomMulAct.mk g⁻¹ • v.toLp := e g v
  clear_value P
  exact ⟨⟨⟨P, by ext; apply j; simp only [e, inv_one, DomMulAct.mk_one, one_smul]; rfl⟩, fun a b => by
    ext v; apply j; simp only [mul_apply_eq_comp, e, mul_inv_rev, DomMulAct.mk_mul, smul_smul]⟩, fun g v => e g v ▸ DomMulAct.smul_Lp_ae_eq ..⟩

def rep : G ℓ →* H ℓ →L[ℝ] H ℓ := exists_rep.choose

theorem rep_ae (g) (v : H ℓ) : (rep g v).toLp =ᵐ[volume] fun x => v.toLp (g⁻¹ • x) := exists_rep.choose_spec g v
theorem toLp_rep (g) (v : H ℓ) : (rep g v).toLp = DomMulAct.mk g⁻¹ • v.toLp := Lp.ext ((rep_ae g v).trans (DomMulAct.smul_Lp_ae_eq (.mk g⁻¹) _).symm)
@[simp] theorem norm_rep (g) (v : H ℓ) : ‖rep g v‖ = ‖v‖ := by rw [← H.toLp.norm_map, toLp_rep, DomMulAct.norm_smul_Lp, H.toLp.norm_map]
@[simp] theorem inner_rep (g) (v w : H ℓ) : ⟪rep g v, rep g w⟫ = ⟪v, w⟫ := LinearIsometry.inner_map_map ⟨(rep g).1, norm_rep g⟩ v w
theorem adjoint_rep (g : G ℓ) : (rep g).adjoint = rep g⁻¹ :=
  .symm <| (ContinuousLinearMap.eq_adjoint_iff ..).2 fun v w => by rw [← inner_rep g, ← mul_apply_eq_comp, ← map_mul]; simp
theorem continuous_rep (v : H ℓ) : Continuous (rep · v) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  simp only [H.toLp.isometry.isEmbedding.continuous_iff, Function.comp_def, toLp_rep]
  have := Lp.instContinuousSMulDomMulAct (M := G ℓ) (X := Edges ℓ) (E := ℝ) (μ := volume) (p := 2)
  exact (DomMulAct.continuous_mk.comp continuous_inv).smul continuous_const

open Classical in
def op (φ : G ℓ → ℝ) : H ℓ →L[ℝ] H ℓ := if h : ∃ A : H ℓ →L[ℝ] H ℓ, ∀ v, A v = ∫ g, φ g • rep g v then h.choose else 0

theorem integrable_rep (h : Integrable φ) (v) : Integrable fun g => φ g • rep g v :=
  h.smul_bdd ‖v‖ (continuous_rep v).aestronglyMeasurable (by simp)

theorem norm_integral_rep_le (φ : G ℓ → ℝ) (v) : ‖∫ g, φ g • rep g v‖ ≤ (∫ g, |φ g|) * ‖v‖ :=
  (norm_integral_le_integral_norm _).trans (by simp [norm_smul, integral_mul_const])

theorem op_apply (h : Integrable φ) (v) : op φ v = ∫ g, φ g • rep g v := by
  have : ∃ A : H ℓ →L[ℝ] H ℓ, ∀ v, A v = ∫ g, φ g • rep g v := ⟨LinearMap.mkContinuous ⟨⟨fun v => ∫ g, φ g • rep g v,
    fun v w => by simp [integral_add, integrable_rep h]⟩, fun c v => by simp [smul_comm _ c, integral_smul]⟩ _ (norm_integral_rep_le φ), fun _ => rfl⟩
  simp only [op, this, ↓reduceDIte, this.choose_spec]

theorem inner_op (h : Integrable φ) (v w) : ⟪w, op φ v⟫ = ∫ g, φ g * ⟪w, rep g v⟫ := by
  simp only [op_apply h, ← integral_inner (integrable_rep h v), inner_smul_right]
theorem norm_op_le (h : Integrable φ) : ‖op φ‖ ≤ ∫ g, |φ g| :=
  (op φ).opNorm_le_bound (by positivity) fun v => op_apply h v ▸ norm_integral_rep_le φ v
theorem op_add (h : Integrable φ) (k : Integrable ψ) : op (φ + ψ) = op φ + op ψ := by
  ext v; simp [op_apply, h, k, h.add k, add_smul, integral_add, integrable_rep]
theorem op_sub (h : Integrable φ) (k : Integrable ψ) : op (φ - ψ) = op φ - op ψ := by
  rw [eq_sub_iff_add_eq, ← op_add (h.sub k) k, sub_add_cancel]
theorem op_smul (h : Integrable φ) (c : ℝ) : op (c • φ) = c • op φ := by
  ext v; simp [op_apply, h, h.smul c, mul_smul, integral_smul]
theorem op_sum {ι : Type} {s : Finset ι} {φ : ι → G ℓ → ℝ} (h : ∀ i ∈ s, Integrable (φ i)) : op (fun g => ∑ i ∈ s, φ i g) = ∑ i ∈ s, op (φ i) := by
  ext v
  simp +contextual [op_apply (integrable_finsetSum s h), op_apply, h, Finset.sum_smul, integral_finsetSum s fun i m => integrable_rep (h i m) v]
theorem op_translate (h : Integrable φ) (a b) : op (fun g => φ (a * g * b)) = rep a⁻¹ * op φ * rep b⁻¹ := by
  ext v
  simp only [mul_apply_eq_comp, op_apply h, op_apply ((h.comp_mul_right b).comp_mul_left a), ← (rep a⁻¹).integral_comp_comm (integrable_rep h _)]
  rw [eq_comm, ← integral_mul_right_eq_self _ b, ← integral_mul_left_eq_self _ a]
  simp only [← mul_apply_eq_comp, ← map_mul, map_smul, mul_inv_cancel_right, inv_mul_cancel_left]
theorem op_inv (h : Integrable φ) : op (fun g => φ g⁻¹) = (op φ).adjoint := (ContinuousLinearMap.eq_adjoint_iff ..).2 fun v w => by
  rw [real_inner_comm, inner_op h, inner_op h.comp_inv, ← integral_inv_eq_self]
  simp only [inv_inv, ← adjoint_rep, ContinuousLinearMap.adjoint_inner_right, real_inner_comm v]

theorem integrable_conv_prod (h : Integrable φ) (k : Integrable ψ) : Integrable (fun p : G ℓ × G ℓ => φ p.1 * ψ (p.1⁻¹ * p.2)) (volume.prod volume) :=
  (measurePreserving_prod_inv_mul volume volume).integrable_comp_of_integrable (h.mul_prod k)

theorem op_conv (h : Integrable φ) (k : Integrable ψ) : op (conv φ ψ) = op φ * op ψ := by
  ext v
  have i := integrable_conv_prod h k
  simp only [mul_apply_eq_comp, op_apply h, op_apply (φ := conv φ ψ) i.integral_prod_right, conv, ← integral_smul_const]
  rw [← integral_integral_swap (i.smul_bdd ‖v‖ (continuous_rep v).snd'.aestronglyMeasurable (by simp))]
  congr 1; ext u
  simpa [op_apply (k.comp_mul_left u⁻¹), mul_smul, integral_smul] using congr(φ u • $(op_translate k u⁻¹ 1) v)

def value (φ : G ℓ → ℝ) (v : H ℓ) (x : Edges ℓ) : ℝ := ∫ u, φ u * v.toLp (u⁻¹ • x)

theorem op_ae (c : Continuous φ) (s : HasCompactSupport φ) (v) : (op φ v).toLp =ᵐ[volume] value φ v := by
  have h : Integrable φ := c.integrable_of_hasCompactSupport s
  have j (v : H ℓ) : Integrable v.toLp := (Lp.memLp _).integrable one_le_two
  have i : Integrable (fun p : G ℓ × Edges ℓ => φ p.1 * v.toLp (p.1⁻¹ • p.2)) (volume.prod volume) :=
    ((MeasurePreserving.id volume).skew_product (g := fun (u : G ℓ) (x : Edges ℓ) => u⁻¹ • x) (continuous_fst.inv.smul continuous_snd).measurable
      (.of_forall fun u => (measurePreserving_smul u⁻¹ volume).map_eq)).integrable_comp_of_integrable (h.mul_prod (j v))
  refine (j _).ae_eq_of_forall_setIntegral_eq _ _ i.integral_prod_right fun t m f => ?_
  have e (w : H ℓ) : ∫ x in t, w.toLp x = ⟪H.toLp.toContinuousLinearMap.adjoint (indicatorConstLp 2 m f.ne (1 : ℝ)), w⟫ := by
    rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_indicatorConstLp_one]; rfl
  unfold value
  rw [e, inner_op h, ← integral_integral_swap (i.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))]
  simp only [← e, integral_const_mul, integral_congr_ae (rep_ae _ v).restrict]

theorem value_eq_integral (φ v) (g : G ℓ) : value φ v g = ∫ y, φ (g * y⁻¹) * v.toLp (y : G ℓ) := by
  rw [value, ← integral_mul_left_eq_self _ g, ← integral_inv_eq_self]; simp

theorem integrable_mul_toLp (c : Continuous φ) (s : HasCompactSupport φ) (g : G ℓ) (v : H ℓ) : Integrable fun y => φ (g * y⁻¹) * v.toLp (y : G ℓ) :=
  (locallyIntegrable_comp_mk _ ((Lp.memLp v.toLp).integrable one_le_two)).integrable_smul_left_of_hasCompactSupport (by fun_prop)
    (s.comp_homeomorph ((Homeomorph.inv _).trans (.mulLeft g)))

theorem exists_kernel (c : Continuous φ) (s : HasCompactSupport φ) : ∃ k : Edges ℓ → H ℓ, Continuous k ∧ ∀ v x, value φ v x = ⟪k x, v⟫ := by
  have j (v : H ℓ) := locallyIntegrable_comp_mk _ ((Lp.memLp v.toLp).integrable one_le_two)
  have i := integrable_mul_toLp c s
  have b {K : Set (G ℓ)} (k : IsCompact K) : ∃ C > 0, ∀ (f : G ℓ → ℝ), ∀ ε ≥ 0, (∀ y ∈ K, ‖f y‖ ≤ ε) → (∀ y ∉ K, f y = 0) →
      ∀ v : H ℓ, ‖∫ y, f y * v.toLp (y : G ℓ)‖ ≤ ε * C * ‖v‖ := by
    obtain ⟨C, p, l⟩ := exists_setIntegral_le k
    refine ⟨C, p, fun f ε n a z v => ?_⟩
    grw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun y m => by simp [z y m], mul_assoc, ← H.toLp.norm_map, ← l, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (((j v).integrableOn_isCompact k).norm.const_mul ε)
      (ae_restrict_of_forall_mem k.measurableSet fun y m => by grw [norm_mul, a y m])
  have z {K : Set (G ℓ)} {g y} (m : g ∈ K) (n : y ∉ (tsupport φ)⁻¹ * K) : φ (g * y⁻¹) = 0 :=
    not_not.1 fun e => n ⟨_, inv_mem_inv.2 (subset_tsupport φ e), g, m, by simp⟩
  have : ∀ x, ∃ k : H ℓ, ∀ v, value φ v x = ⟪k, v⟫ := QuotientGroup.forall_mk.2 fun g => by
    obtain ⟨C, -, l⟩ := b (s.isCompact.inv.mul (isCompact_singleton (x := g)))
    obtain ⟨B, a⟩ := s.exists_bound_of_continuous c
    refine ⟨(InnerProductSpace.toDual ℝ _).symm (LinearMap.mkContinuous ⟨⟨fun v => ∫ y, φ (g * y⁻¹) * v.toLp (y : G ℓ), fun v w => ?_⟩, fun c v => ?_⟩ _
      (l _ B ((norm_nonneg _).trans (a 1)) (fun _ _ => a _) fun _ => z rfl)), fun v => by simp [value_eq_integral]⟩
    · rw [map_add, ← integral_add (i g v) (i g w)]
      exact integral_congr_ae (((ae_quotient _).1 (Lp.coeFn_add v.toLp w.toLp)).mono fun y e => by simp only [e, Pi.add_apply, mul_add])
    · simp only [map_smul, ← integral_smul]
      exact integral_congr_ae (((ae_quotient _).1 (Lp.coeFn_smul c v.toLp)).mono fun y e => by simp [e, mul_left_comm])
  choose k e using this
  refine ⟨k, QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff.1 (Metric.continuous_iff'.2 fun g ε p => ?_), fun v x => e x v⟩
  obtain ⟨K, q, n⟩ := exists_compact_mem_nhds g
  have q := s.isCompact.inv.mul q
  obtain ⟨C, p', l⟩ := b q
  filter_upwards [n, q.eventually_forall_of_forall_eventually (x₀ := g) (P := fun x y => ‖φ (x * y⁻¹) - φ (g * y⁻¹)‖ ≤ ε / 2 / C) fun y _ =>
    (Continuous.tendsto' (by fun_prop) _ 0 (by simp)).eventually_le_const (by positivity)] with x m a
  rw [dist_eq_norm, ← innerSL_apply_norm ℝ]
  refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_).trans_lt (half_lt_self p)
  have := l _ _ (by positivity) a (fun y h => by rw [z m h, z (mem_of_mem_nhds n) h, sub_self]) v
  simpa [sub_mul, integral_sub, i, ← value_eq_integral, e, p'.ne'] using this

theorem sum_value (c : Continuous φ) (s : HasCompactSupport φ) (v odd) (g : G ℓ) : ∑ i, value φ v (g * rat (slToRationalGL (adjacentEdgeMatrix ℓ odd i)) : G ℓ) = 0 := by
  simp only [value]
  rw [← integral_finsetSum, ← integral_mul_left_eq_self _ g, ← integral_inv_eq_self]
  · exact integral_eq_zero_of_ae ((mem_harmonic.1 (H.range_toLp.le ⟨v, rfl⟩) odd).mono fun y e => by simp [← Finset.mul_sum, mul_assoc, e])
  · intro i _
    generalize g * _ = x
    simpa using ((integrable_mul_toLp c s x v).comp_mul_right x).comp_inv

theorem Smooth.lipschitz (h : Smooth φ) : ∃ C, ∀ r : SL(2, ℝ), ‖rep (real r) * op φ - op φ‖ ≤ C * ∑ i, ∑ j, |(r.1 - 1) i j| :=
  h.inv.integral_sub_le.imp fun C l r => by
    have i := h.integrable
    have j := i.comp_mul_left (real r)⁻¹
    have := op_translate i (real r)⁻¹ 1
    simp only [inv_inv, inv_one, map_one, mul_one] at this
    grw [← this, ← op_sub j i, norm_op_le (j.sub i), ← l, ← integral_inv_eq_self]; simp

variable (ℓ) in
def heckeOp (M p : ℕ) : H ℓ →L[ℝ] H ℓ := ∑ i, rep (hecke ℓ M p i)

theorem op_hecke (h : Integrable φ) (M p) : op (fun g => ∑ i, φ (g * hecke ℓ M p i)) = op φ * (heckeOp ℓ M p).adjoint := by
  rw [op_sum fun i _ => h.comp_mul_right _, heckeOp, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simpa [adjoint_rep] using op_translate h 1 (hecke ℓ M p i)
theorem inner_heckeOp {M p} (h : p.Prime) (d : ¬p ∣ M * ℓ) {v w} (a : ∀ u ∈ U ℓ M, rep u v = v) (b : ∀ u ∈ U ℓ M, rep u w = w) :
    ⟪heckeOp ℓ M p v, w⟫ = ⟪v, heckeOp ℓ M p w⟫ ∧ ∀ t ∈ heckeSet ℓ M p, ⟪v, heckeOp ℓ M p w⟫ = (p + 1) * ⟪v, rep t w⟫ := by
  have e t (m : t ∈ heckeSet ℓ M p) : ⟪v, rep t w⟫ = ⟪v, rep (finPart !![1, 0; 0, p]) w⟫ := by
    obtain ⟨x, i, y, j, rfl⟩ := DoubleCoset.mem_doubleCoset.1 m
    rw [eq_comm, ← inner_rep x, a x i]; simp only [map_mul, mul_apply_eq_comp, b y j]
  have f i := e _ (hecke_mem h d i)
  refine ⟨?_, fun t m => by simp [heckeOp, inner_sum, f, e t m, -Fintype.sum_option]⟩
  simp only [heckeOp, _root_.sum_apply, inner_sum, sum_inner, ← ContinuousLinearMap.adjoint_inner_right, adjoint_rep, f,
    e _ (inv_mem_heckeSet h d (hecke_mem h d _))]

end Maass.Adelic
