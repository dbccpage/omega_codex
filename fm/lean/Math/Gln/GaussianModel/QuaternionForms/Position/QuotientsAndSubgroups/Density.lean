import Gln.GaussianModel.QuaternionForms.Position.Defs
import Gln.GaussianModel.QuaternionForms.Position.UnitQuaternions.UnitQuaternionTheorems

noncomputable section
namespace QuaternionForms
open Set Function Filter Topology MeasureTheory Quaternion
open scoped ENNReal

variable {D D' : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D']
  {σ τ : D}

theorem isOpen_unequal (a b : ℍ) : IsOpen (unequal D a b) := isOpen_ne_fun (by fun_prop) continuous_const

theorem unequal_self {a : ℍ} (n : a ≠ 0) : unequal D a a = {σ | pos σ ≠ 0} := by
  ext σ; simp [unequal, n]

namespace Supplement

theorem unequal_congr {a b a' b' : ℍ} (h : ‖a‖ = ‖a'‖) (k : ‖b‖ = ‖b'‖) : unequal D a b = unequal D a' b' := by simp only [unequal, h, k]

theorem preimage_unequal (π : ScaledHom D D') (a b : ℍ) : π ⁻¹' unequal D' a b = unequal D a b := by ext; simp [unequal]

theorem mem_unequal {a b : ℍ} (m : a ≠ 0) (n : b ≠ 0) : σ ∈ unequal D a b ↔ pos σ ≠ Real.log (‖b‖ ^ 2 / ‖a‖ ^ 2) := by
  rw [← Real.exp_injective.ne_iff, Real.exp_log (by positivity), Ne, eq_div_iff (by positivity)]; rfl

theorem ofReal_inv_sq {a : ℍ} (n : a ≠ 0) : ENNReal.ofReal (‖a‖ ^ 2)⁻¹ = (‖a‖ₑ ^ 2)⁻¹ := by
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem exists_unit {a b : ℍ} (h : ‖a‖ = ‖b‖) : ∃ g : S3, b = g.1 * a := by
  obtain ⟨p, e⟩ := Spin.exists_polar a
  obtain ⟨q, f⟩ := Spin.exists_polar b
  refine ⟨q * p⁻¹, ?_⟩
  rw [e, mul_smul_comm, ← Metric.unitSphere.coe_mul, inv_mul_cancel_right, h, ← f]

def Rep (Z : Shape D) (σ : D) (w : ℍ) : Prop := ∃ q, (σ, q) ∈ Z.graph ∧ w = Real.exp (pos σ / 2) • q.1

variable {Z : Shape D} {w w' : ℍ}

theorem rep_u (Z : Shape D) (σ : D) : Rep Z σ (Z.u σ) := ⟨_, Z.rot_mem σ, rfl⟩
theorem rep_one (Z : Shape D) : Rep Z 1 1 := ⟨1, one_mem _, by simp⟩
theorem rep_one_iff : Rep Z 1 w ↔ ∃ g ∈ Z.H, w = g.1 := by simp only [Rep, pos_one, zero_div, Real.exp_zero, one_smul, Shape.mem_H]

namespace Rep

theorem mul (h : Rep Z σ w) (k : Rep Z τ w') : Rep Z (σ * τ) (w * w') := by
  obtain ⟨p, m, rfl⟩ := h
  obtain ⟨q, n, rfl⟩ := k
  exact ⟨p * q, mul_mem m n, by rw [smul_mul_smul_comm, pos_mul, add_div, Real.exp_add]; rfl⟩

theorem inv (h : Rep Z σ w) : Rep Z σ⁻¹ w⁻¹ := by
  obtain ⟨p, m, rfl⟩ := h
  exact ⟨p⁻¹, inv_mem m, by rw [smul_inv₀, pos_inv, neg_div, Real.exp_neg]; rfl⟩

theorem pow (h : Rep Z σ w) (n : ℕ) : Rep Z (σ ^ n) (w ^ n) := by
  induction n with
  | zero => simpa using rep_one Z
  | succ n k => simpa only [pow_succ] using k.mul h

theorem norm (h : Rep Z σ w) : ‖w‖ = Real.exp (pos σ / 2) := by
  obtain ⟨p, -, rfl⟩ := h; simp [norm_smul]

theorem ne_zero (h : Rep Z σ w) : w ≠ 0 := norm_ne_zero_iff.1 (by simp [h.norm])

theorem density (h : Rep Z σ w) (a b : ℍ) : Z.density a b σ = newton Z.H a (b * w⁻¹) := by
  obtain ⟨p, m, rfl⟩ := h
  rw [Z.density_eq, Z.newton_rot m, smul_inv₀, mul_smul_comm, smul_mul_assoc, neg_div, Real.exp_neg]

theorem newton_mul (h : Rep Z σ w) (a b : ℍ) : newton Z.H (a * w) (b * w) = .ofReal (expo σ)⁻¹ * newton Z.H a b := by
  obtain ⟨p, m, rfl⟩ := h
  rw [mul_smul_comm, mul_smul_comm, newton_smul _ _ _ (Real.exp_ne_zero _), newton_mul_normalizer (Z.mem_normalizer m), sq, ← Real.exp_add,
    add_halves, expo]

theorem eq_u (h : Rep Z σ w) (e : Z.H = ⊥) : Z.u σ = w := by
  obtain ⟨p, m, rfl⟩ := h
  rw [Shape.u, (Z.mem_graph_of_bot e).1 m]

end Rep
end Supplement
open Supplement

namespace Shape
variable (Z : Shape D) (a b : ℍ)

abbrev push (π : ScaledHom D D') (s : Surjective π) : Shape D' := Z.map (π : D →* D') π.isProperMap s

abbrev pull (π : ScaledHom D' D) : Shape D' := Z.comap (π : D' →* D) π.continuous

@[simp] theorem push_H (π : ScaledHom D D') (s : Surjective π) : (Z.push π s).H = Z.image (π : D →* D').ker := Z.map_H ..
@[simp] theorem pull_H (π : ScaledHom D' D) : (Z.pull π).H = Z.H := Z.comap_H ..

@[simp] theorem push_image (π : ScaledHom D D') (s : Surjective π) : (Z.push π s).image (inertia D') = Z.image (inertia D) :=
  (Z.map_image ..).trans (congrArg _ (by ext; simp))

theorem pull_image (π : ScaledHom D' D) (s : Surjective π) : (Z.pull π).image (inertia D') = Z.image (inertia D) :=
  (Z.comap_image ..).trans (congrArg _ (Eq.trans (congrArg _ (by ext; simp)) (Subgroup.map_comap_eq_self_of_surjective (f := (π : D' →* D)) s _)))

@[fun_prop] theorem continuous_density {X : Type*} [TopologicalSpace X] {a b : X → ℍ} {σ : X → D} (ca : Continuous a) (cb : Continuous b)
    (cσ : Continuous σ) : Continuous fun x => Z.density (a x) (b x) (σ x) := by
  simp only [density_eq]
  exact Z.continuous_newton ca (by fun_prop) cσ

@[fun_prop] theorem measurable_density : Measurable (Z.density a b) := (Z.continuous_density continuous_const continuous_const continuous_id).measurable

theorem density_pos (σ : D) : 0 < Z.density a b σ := newton_pos ..

theorem mem_unequal {a b : ℍ} : σ ∈ unequal D a b ↔ ‖a‖ ≠ ‖b * (Z.u σ)⁻¹‖ := by
  rw [Ne, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_mul, norm_inv, mul_pow, inv_pow, norm_u_sq, eq_mul_inv_iff_mul_eq₀ (discExp_ne_zero σ), mul_comm]
  rfl

theorem density_ne_top {a b : ℍ} (m : σ ∈ unequal D a b) : Z.density a b σ ≠ ⊤ := newton_ne_top (Z.mem_unequal.1 m)

theorem density_one_one (σ : D) : Z.density 1 1 σ = newton Z.H 1 (Real.exp (-pos σ / 2) • (Z.rot σ).1) := by
  rw [density, one_mul, u_inv, newton_one_inv]

theorem density_of_bot (e : Z.H = ⊥) (σ : D) : Z.density a b σ = (‖a - b * (Z.u σ)⁻¹‖ₑ ^ 2)⁻¹ := by rw [density, e, newton_bot]

theorem density_of_top (e : Z.H = ⊤) (σ : D) : Z.density a b σ = min (‖a‖ₑ ^ 2)⁻¹ (.ofReal (expo σ) * (‖b‖ₑ ^ 2)⁻¹) := by
  rw [density, e, newton_top, enorm_mul, mul_pow, ENNReal.mul_inv (by simp) (by simp), ← ofReal_inv_sq (inv_ne_zero (Z.u_ne_zero σ)), norm_inv,
    inv_pow, inv_inv, norm_u_sq, mul_comm]

theorem density_mul_left {q : ℍ} (n : q ≠ 0) (σ : D) : Z.density (q * a) (q * b) σ = (‖q‖ₑ ^ 2)⁻¹ * Z.density a b σ := by
  rw [density, mul_assoc, newton_mul_left _ _ _ _ n, density]

theorem density_move_right (σ τ : D) : Z.density a (b * (Z.u τ)⁻¹) σ = Z.density a b (σ * τ) := by
  rw [((rep_u Z σ).mul (rep_u Z τ)).density, density, mul_inv_rev, mul_assoc]

theorem density_move_left (σ τ : D) : Z.density (a * (Z.u τ)⁻¹) b σ = .ofReal (expo τ) * Z.density a b (τ⁻¹ * σ) := by
  rw [((rep_u Z τ).inv.mul (rep_u Z σ)).density, ← inv_inv (expo τ), ← discExp_inv, ← (rep_u Z τ).inv.newton_mul]
  simp [density, mul_assoc]

theorem density_comm (σ : D) : Z.density b a σ = .ofReal (expo σ) * Z.density a b σ⁻¹ := by
  rw [← mul_one σ⁻¹, ← density_move_left, (rep_one Z).density, density, newton_comm, inv_one, mul_one]

theorem density_conj (g : S3) : (Z.conj g).density (a * g.1⁻¹) (b * g.1⁻¹) = Z.density a b := by
  ext σ; rw [density_eq, density_eq, ← smul_mul_assoc, newton_conj]

theorem density_pull (π : ScaledHom D' D) (σ : D') : (Z.pull π).density a b σ = Z.density a b (π σ) := by
  rw [density_eq, density_eq, π.pos_map]; exact Z.newton_comap ..

theorem density_push (π : ScaledHom D D') (s : Surjective π) (σ : D) :
    (Z.push π s).density a b (π σ) = newton (Z.image (π : D →* D').ker) a (b * (Z.u σ)⁻¹) := by
  rw [density_eq, u_inv, mul_smul_comm, ← smul_mul_assoc, π.pos_map]; exact Z.newton_map (π : D →* D') ..

theorem measure_push (π : ScaledHom D D') (s : Surjective π) : (Z.push π s).measure a b = (Z.measure a b).map π := by
  let N := (π : D →* D').ker
  have : CompactSpace N := isCompact_iff_compactSpace.1 π.isCompact_ker
  have : BorelSpace N := inferInstanceAs (BorelSpace (N : Set D))
  let μ : Measure N := .haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  ext V m
  have m' := π.continuous.measurable m
  have e (σ : D) : (Z.push π s).density a b (π σ) = ∫⁻ τ, Z.density a b (τ.1 * σ) ∂μ := by
    have z (τ : N) : pos (τ.1 * σ) = pos σ := by rw [pos_mul, mem_inertia.1 (Scaled.le_inertia N τ.2), zero_add]
    rw [density_push, u_inv, mul_smul_comm, ← smul_mul_assoc]
    simp only [density_eq, z]
    exact (Z.lintegral_newton_right' μ ..).symm
  have f (τ : N) : ∫⁻ σ in π ⁻¹' V, Z.density a b (τ.1 * σ) ∂haar D = ∫⁻ σ in π ⁻¹' V, Z.density a b σ ∂haar D := by
    rw [← (measurePreserving_mul_left (haar D) τ.1).setLIntegral_comp_preimage m' (Z.measurable_density a b)]
    congr 2; ext σ; simp [show π τ.1 = 1 from τ.2]
  rw [Measure.map_apply π.continuous.measurable m, measure, measure, withDensity_apply _ m, withDensity_apply _ m',
    ← (π.measurePreserving s).setLIntegral_comp_preimage m (by fun_prop)]
  simp only [e]
  rw [lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))]
  simp [f]

theorem measure_pull (π : ScaledHom D' D) (o : IsOpenEmbedding π) : (Z.pull π).measure a b = (π.index : ℝ≥0∞) • (Z.measure a b).comap π := by
  ext V m
  have e := o.measurableEmbedding
  have m' := e.measurableSet_image.2 m
  have : ∫⁻ σ in π '' V, Z.density a b σ ∂(haar D').map π = ∫⁻ σ in V, Z.density a b (π σ) ∂haar D' := by
    rw [setLIntegral_map m' (by fun_prop) e.measurable, o.injective.preimage_image]
  rw [Measure.smul_apply, e.comap_apply, measure, measure, withDensity_apply _ m, withDensity_apply _ m']
  simp only [density_pull]
  rw [← this, π.map_haar_of_isOpenMap o.isOpenMap, Measure.restrict_smul, lintegral_smul_measure,
    Measure.restrict_restrict_of_subset (image_subset_range ..)]

abbrev base : Shape (D ⧸ inertia D) := Z.push (.quotient (inertia D)) (ScaledHom.surjective_quotient _)

theorem _root_.QuaternionForms.Supplement.ker_quotient : (ScaledHom.quotient (inertia D) : D →* D ⧸ inertia D).ker = inertia D := QuotientGroup.ker_mk' _

theorem base_H : Z.base.H = Z.image (inertia D) := (Z.map_H ..).trans (by rw [ker_quotient])

theorem measure_base {V : Set ℝ} (m : MeasurableSet V) : Z.base.measure a b (pos ⁻¹' V) = Z.measure a b (pos ⁻¹' V) := by
  rw [measure_push, Measure.map_apply (ScaledHom.continuous _).measurable (continuous_pos.measurable m)]; rfl

theorem _root_.QuaternionForms.Supplement.injective_pos : Injective (pos : D ⧸ inertia D → ℝ) := by
  rintro ⟨σ⟩ ⟨τ⟩ (e : pos σ = pos τ)
  exact QuotientGroup.eq.2 (by simp [pos_mul, e])

theorem measure_coset {ℓ : ℝ} (h : Scaled.Cyclic D ℓ) (σ : D) :
    Z.measure a b {τ | pos τ = pos σ} = newton (Z.image (inertia D)) a (b * (Z.u σ)⁻¹) := by
  let π := ScaledHom.quotient (inertia D)
  have e : {τ : D ⧸ inertia D | pos τ = pos (π σ)} = {π σ} := Set.ext fun _ => injective_pos.eq_iff
  have o := ((π.cyclic_iff (ScaledHom.surjective_quotient _)).1 h).haar_fibre (π σ)
  refine (Z.measure_base a b (measurableSet_singleton (pos σ))).symm.trans ?_
  change Z.base.measure a b {τ | pos τ = pos (π σ)} = _
  rw [e] at o ⊢
  rw [measure, withDensity_apply _ (measurableSet_singleton _), lintegral_singleton, o, mul_one, density_push, ker_quotient]

theorem measure_mul_left {q : ℍ} (n : q ≠ 0) : Z.measure (q * a) (q * b) = (‖q‖ₑ ^ 2)⁻¹ • Z.measure a b := by
  rw [measure, measure, ← withDensity_smul _ (by fun_prop)]
  exact congrArg _ (funext (Z.density_mul_left a b n))

@[simp] theorem measure_rotate (g : S3) : Z.measure (g.1 * a) (g.1 * b) = Z.measure a b := by
  rw [Z.measure_mul_left a b (ne_zero_of_mem_unit_sphere g), ← ofReal_norm]; simp

theorem measure_move_right (τ : D) : Z.measure a (b * (Z.u τ)⁻¹) = (Z.measure a b).map (· * τ⁻¹) := by
  ext V m
  rw [Measure.map_apply (by fun_prop) m, measure, measure, withDensity_apply _ m, withDensity_apply _ (m.preimage (by fun_prop)),
    ← (measurePreserving_mul_right (haar D) τ⁻¹).setLIntegral_comp_preimage m (by fun_prop)]
  simp [density_move_right]

theorem measure_move_left (τ : D) : Z.measure (a * (Z.u τ)⁻¹) b = ENNReal.ofReal (expo τ) • (Z.measure a b).map (τ * ·) := by
  ext V m
  rw [Measure.smul_apply, Measure.map_apply (by fun_prop) m, measure, measure, withDensity_apply _ m, withDensity_apply _ (m.preimage (by fun_prop)),
    ← (measurePreserving_mul_left (haar D) τ).setLIntegral_comp_preimage m (by fun_prop)]
  simp [density_move_left, lintegral_const_mul']

theorem lintegral_measure (P : Profile D) : ∫⁻ σ, .ofReal (P σ) ∂Z.measure a b = ∫⁻ σ, Z.density a b σ ∂P.measure := by
  rw [measure, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop), P.lintegral_measure]
  simp only [Pi.mul_apply, mul_comm]

theorem finiteAt_measure {a b : ℍ} (h : Z.density a b σ ≠ ⊤) : (Z.measure a b).FiniteAtFilter (𝓝 σ) := by
  obtain ⟨C, l, t⟩ := exists_between h.lt_top
  obtain ⟨V, m, o, f⟩ := (haar D).exists_isOpen_measure_lt_top σ
  have o' : IsOpen (V ∩ {τ | Z.density a b τ < C}) := o.inter (isOpen_lt (by fun_prop) continuous_const)
  refine ⟨_, o'.mem_nhds ⟨m, l⟩, ?_⟩
  rw [measure, withDensity_apply _ o'.measurableSet]
  refine (setLIntegral_mono (g := fun _ => C) measurable_const fun _ k => k.2.le).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top t ((measure_mono inter_subset_left).trans_lt f)

theorem measure_lt_top {a b : ℍ} (K : Set D) (s : K ⊆ unequal D a b) (c : IsCompact K) : Z.measure a b K < ⊤ :=
  c.measure_lt_top_of_nhdsWithin fun _ m => (Z.finiteAt_measure (Z.density_ne_top (s m))).inf_of_left

theorem u_mul (e : Z.H = ⊥) (σ τ : D) : Z.u (σ * τ) = Z.u σ * Z.u τ := ((rep_u Z σ).mul (rep_u Z τ)).eq_u e
theorem u_one (e : Z.H = ⊥) : Z.u 1 = 1 := (rep_one Z).eq_u e

theorem continuous_u (e : Z.H = ⊥) : Continuous Z.u := by
  have : Continuous Z.rot := Z.continuous_hom e
  unfold u; fun_prop

end Shape
end QuaternionForms
