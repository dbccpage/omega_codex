import Gln.GaussianModel.QuaternionForms.Tree.GreenMeasureFormula

noncomputable section
namespace QuaternionForms
open Set Function MeasureTheory Topology Filter Ram
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false

variable {F E D : Type} [VField F] [VComplete F] [VField E] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Scaled.Discrete D]
  {S : Scaling F D} (Δ : Disc S) {r s t : ℝ} {c : Const F →ᵣ 𝒪 E} {x y z : Point c} {σ : D} {J : Subgroup D}

variable (E) in
theorem Ram.exists_rescale (p : 0 < t) : ∃ (E' : Type) (_ : VField E') (φ : 𝒪 E →ᵣ 𝒪 E'), φ.depth = .ofReal t :=
  ⟨_, inferInstance, ((Pt.ground E).scale t).hom, ((Point.id E).depthAt_scale (p := .ground E) p).trans (by rw [Pt.ground, Point.depthAt_pt]; simp [Point.depth])⟩

instance Disc.normal_ram : (Δ.ram s).Normal := by
  refine ⟨fun σ m δ => ⟨by simp [m.1], fun E _ c x y t l => ?_⟩⟩
  obtain ⟨E', _, φ, d⟩ := exists_rescale E (expPosition_pos δ)
  have o : ENNReal.ofReal (expo δ) * .ofReal (expo δ⁻¹) = 1 := by rw [← ENNReal.ofReal_mul (by simp)]; simp
  have e : Δ.green ((S.move δ⁻¹ x).map φ) ((S.move δ⁻¹ y).map φ) = (Δ.green x y).map (δ⁻¹ * · * δ) := by
    rw [Δ.green_map φ (by simp [d]) (by simp [d]), Δ.green_move_left (by simp [t]), Δ.green_move_right (by simp [t]), smul_smul, d, o,
      Measure.map_map (by fun_prop) (by fun_prop)]
    simp [comp_def, mul_assoc]
  have i : (δ⁻¹ * · * δ) ⁻¹' (inertia D : Set D) = inertia D := by ext; simp
  have := m.2 ((S.move δ⁻¹ x).map φ) ((S.move δ⁻¹ y).map φ) ((NHom.depth_comp _ φ (by simp [d])).trans (by rwa [← Point.depth, S.depth_move, t, d, mul_one]))
    (by rwa [PreDisc.overlap, e, Measure.map_apply (by fun_prop) measurableSet_inertia, i])
  rw [e, Measure.restrict_map (by fun_prop) measurableSet_inertia, i] at this
  simpa (disch := fun_prop) [Measure.map_map, comp_def, mul_assoc] using congr(Measure.map (δ * · * δ⁻¹) $this)

theorem Disc.isFiltration_ram : Local.IsFiltration fun s => if s ≤ 1 then inertia D else Δ.ram s where
  anti r s l := by dsimp; split_ifs; exacts [le_rfl, by linarith, Δ.ram_le _, Δ.descends_ram.anti l]
  start l := by simp [l]
  isOpen := by simpa using Scaled.Discrete.isOpen
  compact s := by split_ifs; exacts [isCompact_inertia, Δ.descends_ram.compact s]
  normal s := by split_ifs <;> simp [Subgroup.normalizer_eq_top]
  left {s σ} h := by
    have this (r) (l : r < s) : σ ∈ inertia D := by have := h r l; split_ifs at this; exacts [this, this.1]
    split_ifs with l; · exact this (s - 1) (by simp)
    refine Δ.descends_ram.left fun r k => ?_
    obtain ⟨t, a, b⟩ := exists_between (max_lt k (not_le.1 l))
    exact Δ.descends_ram.anti (max_lt_iff.1 a).1.le (by simpa [(max_lt_iff.1 a).2.not_ge] using h t b)
  eq_one h := Δ.eq_one_of_mem_ram fun s => Δ.descends_ram.anti (le_max_left s 2) (by simpa using h (max s 2))

theorem Ram.green_uniform (e : Δ.ram r = inertia D) (t : y.depth = 1) (l : Δ.overlap x y ≤ .ofReal r) :
    (Δ.green x y).restrict (inertia D) = Δ.overlap x y • prob (inertia D) := by
  obtain z | z := eq_or_ne (Δ.overlap x y) 0
  · simp [z, Measure.restrict_eq_zero.2 z]
  have f := ne_top_of_le_ne_top ENNReal.ofReal_ne_top l
  have : IsProbabilityMeasure ((Δ.overlap x y)⁻¹ • (Δ.green x y).restrict (inertia D)) := ⟨by simpa using! ENNReal.inv_mul_cancel z f⟩
  rw [eq_of_invariant (μ := prob (inertia D)) (ν := (Δ.overlap x y)⁻¹ • (Δ.green x y).restrict (inertia D))
    (Measure.ae_smul_measure ((ae_restrict_mem measurableSet_inertia).mono fun _ => map_mul_left_prob isCompact_inertia) _)
    ((ae_prob isCompact_inertia).mono fun σ m => by rw [Measure.map_smul _ (by fun_prop), (e.ge m).2 x y t l]), smul_smul, ENNReal.mul_inv_cancel z f, one_smul]

namespace PreDisc.Plain
variable {Δ} (h : Δ.Plain)
include h

theorem ram_eq (l : s ≤ 1) : Δ.ram s = inertia D := (Δ.ram_le s).antisymm (h.ge.trans (Δ.descends_ram.anti l))

theorem isFiltration : Local.IsFiltration Δ.ram := by convert Δ.isFiltration_ram; split_ifs with l; exacts [h.ram_eq l, rfl]

theorem mixing : mixing Δ = spread Δ.ram (Ioc 0 1) := by
  have g := generic_tensor_tip Δ
  have e := g.overlap_self
  rw [pot, Δ.greenAt_eq_green_map, G_unit] at e
  rw [Δ.descends_ram.spread_const measurableSet_Ioc fun r m => h.ram_eq m.2, Ram.mixing, Δ.greenAt_eq,
    green_uniform Δ h ((depthAt_of_mem_space g.mem).trans (by simp [Point.depth])) e.le, e]
  simp

theorem crossing_inertia : Δ.crossing.restrict (inertia D) = (spread Δ.ram (Ioi 0)).restrict {1}ᶜ := by
  rw [Ram.crossing_inertia, h.mixing, ← Δ.descends_ram.spread_union (by simp) measurableSet_Ioi, Ioc_union_Ioi_eq_Ioi zero_le_one]

theorem green_self (t : y.depth = 1) : (Δ.green y y).restrict (inertia D) = spread Δ.ram (Ioi 0) + ∞ • .dirac 1 := by
  have e := Δ.green_pole (x := y) (σ := 1) (t.trans_ne one_ne_zero) (by simp)
  refine Measure.ext_of_sUnion_eq_univ (S := {{1}, {1}ᶜ}) (by simp) (by simp) ?_
  rintro _ (rfl | rfl)
  · simp [e]
  · rw [← greenAt_ground, greenAt_self Δ (by simpa), Measure.restrict_comm (by simp), ← crossing, h.crossing_inertia]
    classical simp [restrict_dirac' (MeasurableSet.singleton (1 : D)).compl]

theorem green_eq {γ : inertia D} (t : y.depth = 1) (k : 1 < Δ.overlap x y → IsSheetOrPole Δ x y γ) : (Δ.green x y).restrict (inertia D) =
    (spread Δ.ram {r : ℝ | 0 < r ∧ ENNReal.ofReal r ≤ Δ.overlap x y} + (if Δ.overlap x y = ∞ then ∞ else 0) • Measure.dirac 1).map (γ.1 * ·) := by
  have e (f : Δ.overlap x y ≠ ∞) : {r : ℝ | 0 < r ∧ ENNReal.ofReal r ≤ Δ.overlap x y} = Ioc 0 (Δ.overlap x y).toReal := by ext; simp [ENNReal.ofReal_le_iff_le_toReal f]
  obtain l | l := le_or_gt (Δ.overlap x y) 1
  · have f := ne_top_of_le_ne_top ENNReal.one_ne_top l
    rw [e f, Δ.descends_ram.spread_const measurableSet_Ioc fun r m => h.ram_eq (m.2.trans (ENNReal.toReal_mono ENNReal.one_ne_top l)), green_uniform Δ h t (by simpa)]
    simp (disch := fun_prop) [f, ENNReal.ofReal_toReal f, Measure.map_smul, map_mul_left_prob isCompact_inertia γ.2]
  obtain rfl | k := k l
  · rw [Δ.green_move_left (by simp [t]), Measure.restrict_smul, Measure.restrict_map (by fun_prop) measurableSet_inertia,
      show (γ.1 * ·) ⁻¹' inertia D = inertia D by ext; simp]
    simp [h.green_self t, overlap_self Δ (t.trans_ne one_ne_zero), Ioi]
  · rw [k.green, h.mixing, ← Δ.descends_ram.spread_union (by simp) measurableSet_Ioc, e k.finite,
      Ioc_union_Ioc_eq_Ioc zero_le_one (ENNReal.toReal_mono k.finite l.le)]
    simp [k.finite]

theorem lower_eq (o : IsOpen (J : Set D)) (l : J ≤ inertia D) (m : pos σ = 0) :
    lower Δ.ram J σ = J.relIndex (inertia D) * Δ.green (.id F) (.id F) (σ • (J : Set D)) := by
  rw [← Measure.restrict_eq_self _ (t := inertia D) (by rintro _ ⟨τ, n, rfl⟩; simpa [m] using l n), h.green_self (by simp [Point.depth]), Measure.add_apply, mul_add,
    ← Δ.ram_zero, ← Ram.lower]
  by_cases n : σ ∈ J
  · rw [ENNReal.eq_top_of_forall_nnreal_le fun s => le_trans ?_ ((mem_iff_le_lower (s := s) h.isFiltration o (by simpa) (by simpa)).1 (Subgroup.mem_sup_right n)), top_add]
    simpa using ENNReal.ofReal_le_ofReal (h.isFiltration.le_psi o s.coe_nonneg)
  · simp [mem_smul_set_iff_inv_smul_mem, n]

end PreDisc.Plain
end QuaternionForms
