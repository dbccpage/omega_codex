import Gln.GaussianModel.TensorProducts.CuspForms.Smooth.Germs
import Gln.GaussianModel.FormsAsCovers.SheafTests.CuspForms.TameSmoothing
import Gln.GaussianModel.MaassForms.Adelic.Operators.SmoothFamily

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianTensorProducts.Cusp.Smooth
open Grand.𝔸 Filter Topology MeasureTheory
open Grand (𝔸)
open Grand.Cusp (IsForm Decays)
open RamanujanBound.Cusp (GA)
open RamanujanBound.Cusp.Bounded (IsBump IsKernel conv)
open RamanujanBound.Cusp.Spectrum (principal rightBy Fn)
open scoped ContDiff Pointwise BoundedContinuousFunction

open Maass.Adelic.Operators in
theorem contDiff_integral {X E F G : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (μ : Measure X)
    [IsFiniteMeasureOnCompacts μ] {Φ : X → E → F} (h : IsFamily Φ) {L : X → F →L[ℝ] G} (c : Continuous L) {K} (k : IsCompact K) :
    ContDiff ℝ ∞ fun m => ∫ x in K, L x (Φ x m) ∂μ := by
  refine contDiff_infty.2 fun n => ?_
  induction n using Nat.strong_induction_on generalizing F G with | h n ih
  have I (m) : IntegrableOn (fun x => L x (Φ x m)) K μ := (c.clm_apply (h.continuous.uncurry_right m)).continuousOn.integrableOn_compact k
  have D (p) : HasFDerivAt (fun m => ∫ x in K, L x (Φ x m) ∂μ) (∫ x in K, L x ∘L fderiv ℝ (Φ x) p ∂μ) p := by
    obtain ⟨C, l⟩ := h.fderiv.exists_bound k p
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun m x => L x ∘L fderiv ℝ (Φ x) m) (Metric.closedBall_mem_nhds p one_pos)
      (.of_forall fun m => (I m).1) (I p) ((c.clm_comp (h.fderiv.continuous.uncurry_right p)).continuousOn.integrableOn_compact k).1
      ((ae_restrict_mem k.measurableSet).mono fun x a m b => ((L x).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (l x a m b) (norm_nonneg _)))
      ((c.norm.continuousOn.integrableOn_compact k).mul_const C)
      (.of_forall fun x m _ => (L x).hasFDerivAt.comp m ((h.contDiff x).differentiable (by simp) m).hasFDerivAt)
  cases n with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun p => (D p).continuousAt)
  | succ n => exact contDiff_succ_iff_hasFDerivAt.2 ⟨_, ih n n.lt_succ_self h.fderiv ((ContinuousLinearMap.compL ℝ E F G).continuous.comp c), D⟩

variable {n N : ℕ} {S : Finset (GaussianFoundations.Ideles.Place ℚ)} {α : GaussianFoundations.Ideles.Place ℚ → Fin n → ℂ} {φ : GA n ℚ → ℂ} {g : GA n ℚ}

open scoped Matrix.Norms.Operator in
theorem eventually_mem {V : Set (GA n ℚ)} (m : V ∈ 𝓝 1) :
    ∀ᶠ x : Mat n in 𝓝 0, ∀ X : GL (Fin n) ℝ, X.1 = 1 + .of x → toGL (Grand.Chain.join X 1) ∈ V := by
  have c : Continuous fun X : GL (Fin n) ℝ => toGL (Grand.Chain.join X 1) := toGL.continuous.comp (continuous_joinGL continuous_id continuous_const)
  have d : Continuous fun x : Mat n => 1 + Matrix.of x := continuous_const.add continuous_id
  filter_upwards [d.tendsto' 0 1 (by simp) (Units.isOpenMap_val.image_mem_nhds (c.tendsto' 1 1 (by simp) m))] with x ⟨Y, m, e⟩ X k
  exact Units.ext (e.trans k.symm) ▸ m

theorem mem_principal (ne : N ≠ 0) {k : GL (Fin n) Zhat} (d : ∀ i j, (N : Zhat) ∣ (k.1 - 1) i j) : toGL (Grand.Chain.join 1 k) ∈ principal n N ℚ := by
  have key {k : GL (Fin n) Zhat} {i j} (d : (N : Zhat) ∣ (k.1 - 1) i j) : ((toGL (Grand.Chain.join 1 k)).1 - 1) i j ∈ RamanujanBound.Cusp.Spectrum.multiple N ℚ := by
    obtain ⟨a, e⟩ := d
    have : ((Grand.Chain.join 1 k).1 - 1) i j = (0, ((k.1 - 1) i j).1) := by
      change (((1 : Matrix _ _ ℝ) i j, (k.1 i j).1) : 𝔸) - (1 : Matrix _ _ 𝔸) i j = _
      by_cases e : i = j <;> ext <;> simp [Matrix.one_apply, e]
    rw [val_toGL, ← Matrix.map_one _ (map_zero toAdele) (map_one _), ← Matrix.map_sub _ (map_sub _), Matrix.map_apply, this, e]
    exact ⟨((norm_arch_toAdele _).trans abs_zero).le, (toAdele_mem_multiples ne).2 ⟨a, a.2, by simp [Algebra.smul_def]⟩⟩
  refine ⟨fun i j => key (d i j), fun i j => ?_⟩
  have := key (k := k⁻¹) (i := i) (j := j) <| by
    rw [← k.inv_mul, ← mul_one_sub, ← neg_sub, Matrix.mul_apply]
    exact Finset.dvd_sum fun l _ => (d l j).neg_right.mul_left _
  rwa [← inv_one (G := GL (Fin n) ℝ), ← join_inv, map_inv] at this

theorem exists_nhds (c : IsForm S α φ) (d : Decays φ) (ne : φ g ≠ 0) :
    ∃ V ∈ 𝓝 1, IsCompact V ∧ ∀ {β}, IsBump V β → IsForm S α (conv β φ) ∧ Decays (conv β φ) ∧ conv β φ g ≠ 0 := by
  obtain ⟨V, m, near⟩ := RamanujanBound.Cusp.Bounded.exists_conv_near c.continuous g (half_pos (norm_pos_iff.2 ne))
  obtain ⟨W, m, sub, w⟩ := local_compact_nhds (inter_mem m ((Grand.Cusp.isOpen_unitsOff (S := ∅)).mem_nhds (one_mem _)))
  refine ⟨W, m, w, fun b => ⟨c.conv b (sub.trans Set.inter_subset_right), FormsAsCovers.Tests.Cusp.decays_conv d c.continuous b w, fun z => ?_⟩⟩
  exact (half_lt_self (norm_pos_iff.2 ne)).not_ge (by simpa [z] using near _ ⟨b.1, b.2, b.3, fun h z => (sub (b.4 h z)).1⟩)

theorem exists_uniform (c : IsForm S α φ) (ne : φ g ≠ 0) : ∃ Φ : Fn n ℚ, IsForm S α Φ ∧ Decays Φ ∧ Φ g ≠ 0 ∧ Continuous fun y => rightBy y Φ := by
  obtain ⟨φ, c, d, one⟩ := c.exists_decays_at ne
  obtain ⟨V, m, -, h⟩ := exists_nhds c d (one ▸ one_ne_zero)
  obtain ⟨β, b⟩ := RamanujanBound.Cusp.Bounded.exists_bump m
  obtain ⟨φ, rfl⟩ := c.exists_bounded
  obtain ⟨c, d, ne⟩ := h b
  obtain ⟨Φ, e⟩ := c.exists_bounded
  refine ⟨Φ, e ▸ c, e ▸ d, e ▸ ne, continuous_iff_continuousAt.2 fun y => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_⟩
  filter_upwards [((continuous_const_mul y⁻¹).tendsto' y 1 (by simp)).eventually (Grand.Cusp.eventually_conv b.1 φ p)] with x l
  exact (BoundedContinuousFunction.dist_le p.le).2 fun g => by simpa [e, dist_eq_norm, mul_assoc] using l (g * y)

def re : GA n ℚ →* GL (Fin n) ℝ := .mk' (fun y => realGL (toGL.symm y)) (by simp)
def fin : GA n ℚ →* GA n ℚ := .mk' (fun y => toGL (joinGL 1 (finiteGL (toGL.symm y)))) fun _ _ => by rw [← map_mul toGL, joinGL_mul]; simp

theorem continuous_re : Continuous fun y : GA n ℚ => (re y).1 := Units.continuous_val.comp (continuous_realGL.comp toGL.symm.continuous)
theorem continuous_fin : Continuous (fin (n := n)) :=
  toGL.continuous.comp (continuous_joinGL continuous_const (continuous_finiteGL.comp toGL.symm.continuous))

@[simp] theorem re_join (X : GL (Fin n) ℝ) (k) : re (toGL (Grand.Chain.join X k)) = X := by simp [re, Grand.Chain.join]
@[simp] theorem fin_join (X : GL (Fin n) ℝ) (k) : fin (toGL (Grand.Chain.join X k)) = toGL (Grand.Chain.join 1 k) := by simp [fin, Grand.Chain.join]

def kernel (β : GA n ℚ → ℝ) (b : Mat n → ℝ) (y : GA n ℚ) : ℝ := b (Matrix.of.symm ((re y).1 - 1)) * β (fin y)

theorem isSmooth_conv {β : GA n ℚ → ℝ} {b : Mat n → ℝ} {Φ : Fn n ℚ} (c : Continuous β) (d : ContDiff ℝ ∞ b) (u : Continuous fun y => rightBy y Φ)
    {V} (m : V ∈ 𝓝 1) (k : IsCompact V) (supp : ∀ y, kernel β b y ≠ 0 → y ∈ V) (r : ℝ) : IsSmooth fun h => conv (r * kernel β b ·) Φ (toGL h)⁻¹ := by
  let H (p x : Mat n) := b (Matrix.of.symm ((1 + .of x) * .of p - 1))
  have smooth : ContDiff ℝ ∞ H.uncurry := d.comp <| contDiff_pi.2 fun i => contDiff_pi.2 fun j => by
    simp only [Matrix.of_symm_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.of_apply]; fun_prop
  have family : Maass.Adelic.Operators.IsFamily fun y : GA n ℚ => H (Matrix.of.symm (re y).1) := fun y =>
    ⟨H, _, smooth, rfl, fun s m => mem_of_superset (continuous_re.tendsto y m) fun _ m => ⟨_, m, rfl⟩⟩
  have L := (ContinuousLinearMap.smulRightL ℝ ℝ (Fn n ℚ) (.id ..)).continuous.comp (((c.comp continuous_fin).const_mul r).smul u)
  let T : Fn n ℚ →L[ℝ] GL (Fin n) 𝔸 →ᵇ ℂ := BoundedContinuousFunction.compContinuousCLM ℂ ℝ ⟨fun h => (toGL h)⁻¹, toGL.continuous.inv⟩
  refine ⟨_, (T.contDiff.comp (contDiff_integral .haar family L (k.inv.mul k))).contDiffAt, ?_⟩
  filter_upwards [eventually_unit, eventually_mem m] with x ⟨X, e⟩ mem h
  refine ((BoundedContinuousFunction.evalCLM ℝ (toGL h)⁻¹).integral_comp_comm (μ := Measure.haar.restrict (V⁻¹ * V))
    ((L.clm_apply (family.continuous.uncurry_right x)).continuousOn.integrableOn_compact (k.inv.mul k))).symm.trans ?_
  rw [germ_eq e, map_mul, mul_inv_rev, RamanujanBound.Cusp.Bounded.conv_mul, inv_inv]
  refine .trans (integral_congr_ae (.of_forall fun y => ?_)) (setIntegral_eq_integral_of_forall_compl_eq_zero fun y o => ?_)
  · simp [kernel, H, e]; ring
  · have : kernel β b (toGL (Grand.Chain.join X 1) * y) = 0 := by_contra fun z => o ⟨_, Set.inv_mem_inv.2 (mem X e), _, supp _ z, inv_mul_cancel_left ..⟩
    simp [this]

theorem exists_smooth (c : IsForm S α φ) (ne : φ g ≠ 0) :
    ∃ N ≠ 0, ∃ F : GL (Fin n) 𝔸 → ℂ, HasLevel N F ∧ IsSmooth F ∧ IsForm S α (old F) ∧ Decays (old F) ∧ old F g ≠ 0 := by
  obtain ⟨Φ, c, d, ne, u⟩ := exists_uniform c ne
  obtain ⟨V, near, k, h⟩ := exists_nhds c d ne
  obtain ⟨W, m, mul⟩ := exists_nhds_one_split near
  obtain ⟨N, ne, β, cont, pos, nz, supp, level, -⟩ := FormsAsCovers.Tests.Cusp.exists_kernel m
  obtain ⟨b, sub, -, smooth, range, one⟩ := exists_contDiff_tsupport_subset (n := ⊤) (eventually_mem m)
  have supp (y) (z : kernel β b y ≠ 0) : y ∈ V := by
    convert mul _ (sub (subset_tsupport _ (left_ne_zero_of_mul z)) (re y) (by simp)) _ (supp _ (right_ne_zero_of_mul z))
    simp [fin, re, ← map_mul toGL, Grand.Chain.join, joinGL_mul]
  have bump := IsKernel.isBump (f := kernel β b) ⟨(smooth.continuous.comp (continuous_re.sub continuous_const)).mul (cont.comp continuous_fin),
    .intro k fun g => not_imp_comm.1 (supp g)⟩ (fun _ => mul_nonneg (range ⟨_, rfl⟩).1 (pos _))
    (mul_ne_zero (by rw [map_one, Units.val_one, sub_self]; exact one.trans_ne one_ne_zero) (by simpa)) supp
  generalize (∫ h, kernel β b h ∂Measure.haar)⁻¹ = r at bump
  refine ⟨N, ne, _, fun k d h => ?_, isSmooth_conv cont smooth u near k supp r, by unfold old; simpa using h bump⟩
  simp [RamanujanBound.Cusp.Bounded.conv_mul, kernel, level _ (mem_principal ne d)]

end GaussianTensorProducts.Cusp.Smooth
