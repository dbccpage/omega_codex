import Gln.GaussianModel.QuaternionForms.Tree.NormalSubgroupsAndDiscs
import Gln.GaussianModel.QuaternionForms.Position.GenericPointsQuotientsSubgroups

noncomputable section
namespace QuaternionForms
open Set Function MeasureTheory Topology Filter Ram Quaternion
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false

variable {F E D : Type} [VField F] [VComplete F] [VField E] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Scaled.Discrete D]
  {S : Scaling F D} {Δ : Disc S} {r s : ℝ} {c : Const F →ᵣ 𝒪 E} {x y z : Point c} {σ γ γ' γ'' : D} {Z : Shape D} {a b : ℍ} {q : S3}

namespace Ram

attribute [local simp] ne_zero_of_mem_unit_sphere

theorem mem_ram_one (m : σ ∈ inertia D) : σ ∈ Δ.ram 1 ↔ (mixing Δ).map (· * σ) = mixing Δ := by
  lift σ to inertia D using m
  rw [← map_mixing, map_measureOnInertia, ← mem_stab_measureFunctional (by simp), functional_mixing_eq_gd, tip, greenDistribution_move, stab_lt, mem_ram, Rays.L_eq _ one_pos]; rfl

theorem eqOn_density {f g : D → ℝ≥0∞} {U : Set D} (o : IsOpen U) (c : Continuous f) (k : Continuous g) :
    ((haar D).withDensity f).restrict U = ((haar D).withDensity g).restrict U ↔ EqOn f g U := by
  rw [restrict_withDensity', restrict_withDensity', withDensity_eq_iff_of_sigmaFinite c.aemeasurable k.aemeasurable]
  exact ⟨fun h => Measure.eqOn_open_of_ae_eq h o c.continuousOn k.continuousOn, fun h => (ae_restrict_mem o.measurableSet).mono h⟩

theorem map_density {f : D → ℝ≥0∞} (c : Continuous f) (σ τ : inertia D) : (((haar D).withDensity f).restrict (inertia D)).map (σ.1 * · * τ) =
    ((haar D).withDensity fun x => f (σ.1⁻¹ * x * τ.1⁻¹)).restrict (inertia D) := by
  have m := (measurePreserving_mul_right (haar D) τ.1).comp (measurePreserving_mul_left _ σ.1)
  ext A k
  rw [Measure.map_apply (by fun_prop) k, Measure.restrict_apply' measurableSet_inertia, Measure.restrict_apply k, withDensity_apply', withDensity_apply',
    ← m.setLIntegral_comp_preimage (k.inter measurableSet_inertia) (by fun_prop)]
  congr 1; (congr 1; ext; simp); simp [mul_assoc]

theorem rot_mem_iff : Z.rot σ ∈ Z.H ↔ (σ, 1) ∈ Z.graph := by simp [Z.mem_graph (σ := σ), -Shape.mem_H]

theorem density_inertia (m : σ ∈ inertia D) (g : (σ, q) ∈ Z.graph) : Z.density a 1 σ = newton Z.H (a * q.1) 1 := by
  simpa [Z.density_eq, mem_inertia.1 m] using (Z.newton_rot g a 1).trans (newton_mul_inv (Z.mem_normalizer g) a 1)

theorem map_eq_iff (t : Z.image (inertia D) = ⊤) (n : a ≠ 0) (m : σ ∈ inertia D) :
    ((Z.measure a 1).restrict (inertia D)).map (· * σ) = (Z.measure a 1).restrict (inertia D) ↔ Z.rot σ ∈ Z.H := by
  have e := map_density (f := Z.density a 1) (by fun_prop) 1 ⟨σ, m⟩
  simp only [OneMemClass.coe_one, one_mul, inv_one] at e
  rw [Shape.measure, e, eqOn_density Scaled.Discrete.isOpen (by fun_prop) (by fun_prop)]
  refine ⟨fun e => ?_, fun e τ k => (density_inertia (mul_mem (M := D) (S := Subgroup D) k (inv_mem m))
    (by simpa using mul_mem (Z.rot_mem τ) (inv_mem (rot_mem_iff.1 e)))).trans (density_inertia k (Z.rot_mem τ)).symm⟩
  obtain ⟨p, o⟩ : ∃ p : S3, ‖a‖ • p.1 = a := ⟨⟨‖a‖⁻¹ • a, by simp [norm_smul, n]⟩, by simp [n]⟩
  simpa only [inv_one, one_mul] using (newton_source (H := Z.H) (K := Z.H) (p := 1) (q := Z.rot σ) (norm_ne_zero_iff.2 n) (ae_of_all _ fun g => by
    obtain ⟨τ, k, l⟩ := Z.mem_image.1 (t.ge (Subgroup.mem_top (p⁻¹ * g)))
    have := (density_inertia k l).symm.trans ((e k).symm.trans (density_inertia (mul_mem k (inv_mem m)) (mul_mem l (Z.rot_inv_mem σ))))
    rw [← o] at this
    rw [← newton_mul_normalizer (inv_mem (Z.rot_mem_normalizer σ)) _ (Z.rot σ).1]
    simpa [mul_assoc] using this)).2

theorem mem_center (h : ∀ p : S3, q * p * q⁻¹ * p⁻¹ ∈ Subgroup.center S3) : q ∈ Subgroup.center S3 := by
  have k (p : ℍ) (n : normSq p = 1) (z : 0 < p.re) : q.1 * p = p * q.1 := by
    lift p to S3 using (by rw [normSq_eq_norm_mul_self] at n; simp; nlinarith [norm_nonneg p])
    obtain e | e := Spin.mem_center.1 (h p) <;> rw [mul_inv_eq_iff_eq_mul] at e
    · exact congrArg Subtype.val (mul_inv_eq_iff_eq_mul.1 (e.trans (one_mul p)))
    · have := congrArg (spinChar 1) e
      rw [spinChar_mul_comm, inv_mul_cancel_left] at this
      simp at this; linarith
  have a := k ⟨3 / 5, 4 / 5, 0, 0⟩ (by norm_num [normSq_def']) (by simp)
  have b := k ⟨3 / 5, 0, 4 / 5, 0⟩ (by norm_num [normSq_def']) (by simp)
  have e : q.1 = q.1.re := by
    have x := congr(($a).imJ); have y := congr(($a).imK); have z := congr(($b).imK)
    rw [Quaternion.imJ_mul, Quaternion.imJ_mul] at x; rw [Quaternion.imK_mul, Quaternion.imK_mul] at y z
    ext <;> simp at x y z ⊢ <;> linarith
  exact Subgroup.mem_center_iff.2 fun p => Subtype.ext (show p.1 * q.1 = q.1 * p.1 by rw [e, coe_commutes])

theorem le_center (t : Z.image (inertia D) = ⊤) (n : Z.H ≠ ⊤) : Z.H = ⊥ ∨ Z.H = .center S3 := by
  have := Z.normal_H t; simpa [n] using Spin.normal Z.H

theorem mixing_central (Δ : Disc S) (σ : inertia D) : (mixing Δ).map (σ.1 * · * σ.1⁻¹) = mixing Δ := by
  have := (functional_eq_iff_map_eq_restrict_inertia (μ := mixing Δ) (by simp) (onI (mixing Δ)) ⟨(σ * · * σ⁻¹), by fun_prop⟩ (g := (σ.1 * · * σ.1⁻¹)) (by fun_prop) fun _ => rfl).1 fun φ => by
    have e (r) : ∫ τ, φ (τ * σ * σ⁻¹) ∂prob ((rays Δ).L r) = ∫ τ, φ (σ * τ * σ⁻¹) ∂prob ((rays Δ).L r) := by
      have c := IsTopologicalGroup.continuous_conj σ
      conv_lhs => rw [← Subgroup.Normal.map_conj_eq ((rays Δ).L r) σ, ← map_prob ((rays Δ).descends.compact r) _ c]
      simpa using! integral_map c.aemeasurable φ.continuous.aestronglyMeasurable
    simpa only [fn_add, add_apply, (rays Δ).fn_spread one_le_two, rightTranslate_apply₈, lt_apply, add_left_inj, rightTranslate_rightTranslate₁₅ (σ := σ), mul_inv_cancel, rightTranslate_one₁₉, mul_one,
      ← e, mul_inv_cancel_right] using! ((centred Δ one_lt_two).central one_lt_two σ (rt σ⁻¹ φ)).symm
  rwa [← map_measureOnInertia, map_mixing] at this

end Ram

namespace PreDisc.Obeys
variable (h : Δ.Obeys Z)
include h

theorem image_inertia : Z.image (inertia D) = ⊤ := h.image_eq_top (Scaled.Discrete.cyclic D).choose_spec fun σ p => by
  have d : (Point.id F).depth = 1 := by simp [Point.depth]
  have := Δ.overlap_of_ne (x := .id F) (y := S.move σ (.id F)) (by simp [d, eq_comm (a := (1 : ℝ≥0∞)), p.ne'])
  rw [overlap, Δ.green_move_right (by simp [d]), Measure.map_apply (by fun_prop) measurableSet_inertia] at this
  rw [PreDisc.crossing, Measure.restrict_eq_self _ (by simpa using p.ne)]
  convert this using 2
  · ext; simp [add_neg_eq_zero]
  · simp [d, expo, p.le]

theorem exists_mixing : ∃ q : S3, mixing Δ = (Z.measure q.1 1).restrict (inertia D) := by
  have g := generic_tensor_tip Δ
  have d : (Point.id F).depthAt (.ground F) = 1 := by simp [Point.depth]
  have a := h.ae_sheet h.image_inertia (.tensor _) _ d
  rw [← Δ.zeros_min_t one_pos, (Δ.riesz_congr (w := cap Δ (.tensor _) (unit D) (.id F) 1) fun p m => ?_).2, ← omega, ← g.eq] at a
  · obtain ⟨σ, m, τ, n, e⟩ := ((ae_prob isCompact_inertia).and (ae_of_ae_map (continuous_mv g.mem).aemeasurable a)).exists
    rw [greenAt_mv, Δ.greenAt_eq,
      S.map_move, Δ.green_move_left (.inr (((depthAt_of_mem_space g.mem).trans d).trans_ne ENNReal.one_ne_top)), ← Δ.greenAt_eq, discExp_eq_one_iff_pos_eq_zero.2 m] at e
    have e := congr((Measure.map (σ⁻¹ * ·) $e).restrict (inertia D))
    have k := mul_mem (inv_mem m) n
    simp (disch := fun_prop) only [ENNReal.ofReal_one, one_smul, Measure.map_map, comp_def, ← mul_assoc, inv_mul_cancel, one_mul, Measure.map_id'] at e
    generalize σ⁻¹ * τ = γ at e k
    refine ⟨(Z.rot γ)⁻¹, e.trans ?_⟩
    have e := map_density (f := Z.density 1 1) (by fun_prop) ⟨γ, k⟩ 1
    simp only [OneMemClass.coe_one, mul_one, inv_one] at e
    rw [Measure.restrict_map (by fun_prop) measurableSet_inertia, show (γ * ·) ⁻¹' inertia D = inertia D by ext; simp [mem_inertia.1 k], Shape.measure, e]
    refine (eqOn_density Scaled.Discrete.isOpen (by fun_prop) (by fun_prop)).2 fun τ l => ?_
    exact (density_inertia (mul_mem (inv_mem k) l) (mul_mem (Z.rot_inv_mem γ) (Z.rot_mem τ))).trans (by simp [density_inertia l (Z.rot_mem τ)])
  · simpa only [cap, Δ.greenAt_eq_green_map, G_unit, overlap_origin Δ Δ.residue.depth_origin] using! (min_overlap Δ (y := Δ.residue.origin _)
      ((overlap_origin Δ Δ.residue.depth_origin).trans ((depthAt_of_mem_space m).trans (d.trans ENNReal.ofReal_one.symm))).ge _).symm

theorem mixing_eq : mixing Δ = (Z.measure 1 1).restrict (inertia D) := by
  obtain ⟨q, e⟩ := h.exists_mixing
  have t := h.image_inertia
  suffices m : q ∈ Z.H by 
    rw [e, Shape.measure, show Z.density q.1 1 = Z.density 1 1 from funext fun σ => by simpa [Shape.density] using newton_mul_mem_left m 1 (Z.u σ)⁻¹]; rfl
  by_contra n
  have o : Z.H ≠ ⊤ := fun e => n (e ▸ trivial)
  have c : q ∈ Subgroup.center S3 := mem_center fun p => (le_center t o).elim (·.trans_le bot_le) le_of_eq <| by
    obtain ⟨σ, m, a⟩ := Z.mem_image.1 (t.ge (Subgroup.mem_top p⁻¹))
    obtain ⟨τ, k, b⟩ := Z.mem_image.1 (t.ge (Subgroup.mem_top q⁻¹))
    have := (map_density (f := Z.density q.1 1) (by fun_prop) ⟨σ, m⟩ ⟨σ, m⟩⁻¹).symm.trans (e ▸ mixing_central Δ ⟨σ, m⟩)
    have := (density_inertia (σ := σ⁻¹ * τ * σ⁻¹⁻¹) (q := p⁻¹⁻¹ * q⁻¹ * p⁻¹⁻¹⁻¹) (by simpa using k) (mul_mem (mul_mem (inv_mem a) b) (inv_mem (inv_mem a)))).symm.trans
      (((eqOn_density Scaled.Discrete.isOpen (by fun_prop) (by fun_prop)).1 this k).trans (density_inertia k b))
    obtain ⟨g, m, e⟩ := (newton_eq_top_iff o).1 (this.trans ((newton_eq_top_iff o).2 ⟨1, one_mem _, by simp [ne_zero_of_mem_unit_sphere]⟩))
    convert m; exact Subtype.ext (by simpa [mul_assoc] using e)
  have b := (le_center t o).resolve_right fun e => n (e ▸ c)
  obtain rfl := (Spin.mem_center.1 c).resolve_left fun e => n (e ▸ one_mem _)
  let φ : C(inertia D, ℝ) := ⟨fun σ => -spinChar 1 (Z.rot σ), Z.continuous_comp_rot (f := fun _ q => -spinChar 1 q) (by fun_prop) continuous_subtype_val
    fun _ _ m => by rw [(Z.mem_graph_of_bot b).1 m]⟩
  have m (σ τ) : Z.rot (σ * τ) = Z.rot σ * Z.rot τ := map_mul (Z.hom b) σ τ
  have u : Continuous Z.rot := Z.continuous_comp_rot (f := fun _ q => q) continuous_snd continuous_id fun _ _ m => ((Z.mem_graph_of_bot b).1 m).symm
  have v : (prob (inertia D)).map Z.rot = haarOn ⊤ := by
    refine (map_prob isCompact_inertia (Z.hom b) u).trans ?_
    rw [← Z.image_of_bot, t]; exact eq_haarOn (by simp) fun _ => map_mul_left_prob isCompact_univ
  have x (σ) : du (mixing Δ) (lt σ φ) = -φ σ / 2 := calc
    _ = ∫ τ, -spinChar 1 (Z.rot σ * Z.rot τ) ∂(prob (inertia D)).withDensity fun τ => newton ⊥ 1 (-Z.rot τ).1 := by
      rw [← withDensity_congr_ae (f := Z.density (-1 : S3).1 1) ((ae_prob isCompact_inertia).mono fun τ k => by simp [density_inertia k (Z.rot_mem τ), b, newton_comm]),
        prob_inertia, ← restrict_withDensity', ← Shape.measure, ← e]
      conv_rhs => rw [← map_mixing, emb.integral_map]
      simp only [du, fn_apply, ← m]; rfl
    _ = ∫ q, spinChar 1 (Z.rot σ * (-1 * q)) * (newton ⊥ 1 (-1 * q).1).toReal ∂haarOn ⊤ := by
      rw [integral_withDensity_eq_integral_toReal_smul (f := fun τ => newton ⊥ 1 (-Z.rot τ).1) (by fun_prop) 
        ((ae_of_ae_map u.aemeasurable (v ▸ ae_newton_lt_top (H := ⊥) one_ne_zero (-1))).mono fun τ l => (congrArg (newton ⊥ 1) (neg_one_mul (Z.rot τ).1).symm).trans_lt l),
        ← v, integral_map u.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
      congr; ext; simp; ring
    _ = _ := by
      rw [integral_mul_left_eq_self (fun q => spinChar 1 (Z.rot σ * q) * (newton ⊥ 1 q.1).toReal)]
      simpa [φ, spinCoeff, one_add_one_eq_two] using integral_spinChar_newton (H := ⊥) zero_le_one le_rfl 1 (Z.rot σ)
  have p : (1 : ℝ) < 3 / 2 := by norm_num
  have y (σ) : fn (spread (rays Δ).L (Ioc 1 (3 / 2))) (lt σ φ) = φ σ / 2 := by
    rw [(rays Δ).fn_spread p.le, intervalIntegral.integral_congr (g := fun _ => φ σ) fun r k => ?_]
    · simp; ring
    refine (integral_congr_ae (g := fun _ => φ σ) ((ae_prob ((rays Δ).descends.compact r)).mono fun τ l => ?_)).trans (by simp)
    have l := Δ.descends_ram.anti (uIcc_of_le p.le ▸ k).1 ((mem_ram Δ).2 l)
    rw [mem_ram_one τ.2, e, map_eq_iff t (by simp) τ.2, b, Subgroup.mem_bot] at l
    simp [φ, m, l]
  obtain ⟨γ, k⟩ := (rays Δ).exists_centred_self p
  have := (apply_le_top _ _ (rays Δ).exists_base.choose).trans <| (rays Δ).top_nonpos (φ := φ) one_pos p.le <| by
    rw [← top_lt (σ := γ), (centred Δ p).unique p k, fn_add, ← du]; exact ciSup_le fun σ => by rw [add_apply, x, y]; linarith
  have x := x 1
  rw [functional_mixing_eq_gd, tip, greenDistribution_move, lt_one] at x
  have := x.ge.trans this
  norm_num [φ, show Z.rot 1 = 1 from map_one (Z.hom b)] at this

theorem mem_ram_iff (p : 0 < s) (l : s ≤ 1) : σ ∈ Δ.ram s ↔ pos σ = 0 ∧ Z.rot σ ∈ Z.H := by
  refine ⟨fun m => ⟨m.1, ?_⟩, fun ⟨m, k⟩ => Δ.descends_ram.anti l ?_⟩
  · obtain ⟨θ, k⟩ := exists_lt_pos (D := D) (-Real.log s)
    have k : expo θ⁻¹ < s := (Real.lt_log_iff_exp_lt p).1 (by simp; linarith)
    generalize θ⁻¹ = θ at k
    have d : (Point.id F).depth = 1 := by simp [Point.depth]
    obtain ⟨a, b, e⟩ := h.exists_eq ![S.move θ (.id F), .id F] (j := 1) (q := 1) (by simp [d]) (by simp [d]) (by simp [d])
    have u : ↑(inertia D) ⊆ unequal D (a 0) (a 1) := fun τ n => b.mem_unequal.2 (by simp [d, discExp_eq_one_iff_pos_eq_zero.2 n, eq_comm (a := (1 : ℝ≥0∞)), (k.trans_le l).ne])
    have g := Measure.restrict_congr_mono u (b.green 0 1)
    rw [← map_eq_iff h.image_inertia (b.ne_zero 0) m.1, ← e, ← g]
    exact m.2 _ _ d ((Δ.overlap_of_ne (by simp [d, (k.trans_le l).ne])).trans_le (min_le_of_left_le (by simpa [d] using ENNReal.ofReal_le_ofReal k.le)))
  · rwa [mem_ram_one m, h.mixing_eq, map_eq_iff h.image_inertia one_ne_zero m]

theorem rot_mem (p : 0 < s) (m : σ ∈ Δ.ram s) : Z.rot σ ∈ Z.H := ((h.mem_ram_iff (lt_min p one_pos) (min_le_right ..)).1 (Δ.descends_ram.anti (min_le_left ..) m)).2

theorem plain_iff : Δ.Plain ↔ Z.H = ⊤ :=
  ⟨fun p => (Z.image_eq_H.2 fun _ m => h.rot_mem one_pos (p.ge m)).symm.trans h.image_inertia, fun e => by ext; simp [h.mem_ram_iff, e]⟩

theorem exists_sheet (t : y.depth = 1) (d : 1 < Δ.overlap x y) (f : Δ.overlap x y ≠ ∞) : ∃ γ, Δ.Sheet ((Z.measure 1 1).restrict (inertia D)) x y γ :=
  let ⟨γ, k⟩ := exists_isSheetOrPole Δ t d; ⟨γ, h.mixing_eq ▸ k.resolve_left fun e => by simp [e, overlap_self Δ (t.trans_ne one_ne_zero)] at f⟩

theorem sheet_mul (t : y.depth = 1) (p : 1 < s) (d : .ofReal s ≤ Δ.overlap x y) (d' : .ofReal s ≤ Δ.overlap y z)
    (a : Δ.Sheet ((Z.measure 1 1).restrict (inertia D)) x y γ) (b : Δ.Sheet ((Z.measure 1 1).restrict (inertia D)) y z γ')
    (k : Δ.Sheet ((Z.measure 1 1).restrict (inertia D)) x z γ'') : γ''⁻¹ * (γ * γ') ∈ Δ.ram s := by
  rw [← h.mixing_eq] at a b k
  exact isSheetOrPole_mul Δ (γ := ⟨γ, a.1⟩) (γ' := ⟨γ', b.1⟩) (γ'' := ⟨γ'', k.1⟩) t p d d' (.inr a) (.inr b) (.inr k)

theorem crossing_inertia : Δ.crossing.restrict (inertia D) = ((Z.measure 1 1).restrict (inertia D) + spread Δ.ram (Ioi 1)).restrict {1}ᶜ :=
  h.mixing_eq ▸ Ram.crossing_inertia Δ

end PreDisc.Obeys
end QuaternionForms
