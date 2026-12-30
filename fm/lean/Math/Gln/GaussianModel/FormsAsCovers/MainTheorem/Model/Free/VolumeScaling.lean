import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Chart

noncomputable section
namespace FormsAsCovers.Summit
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Filter Topology

variable {K F E I : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] [Module ℚ E] {d : ℕ} {r v : ℝ}

theorem Free.isStable_scale {U : Ultrafilter I} {κ κ' : I → ℕ} {A : I → Set F} (h : IsStable K U κ A v) (p : 0 < r) (pos : ∀ i, 0 < κ i)
    (t : Tendsto (fun i => (κ' i / κ i : ℝ)) U (𝓝 r⁻¹)) : IsStable K U κ' A (r * v) := fun Λ q => by
  have z : 0 < r⁻¹ * Λ := by positivity
  have c : Tendsto (fun x => min 1 (v / x)) (𝓝 (r⁻¹ * Λ)) (𝓝 (min 1 (r * v / Λ))) := by
    rw [show r * v / Λ = v / (r⁻¹ * Λ) by field_simp]; exact tendsto_const_nhds.min (tendsto_const_nhds.div tendsto_id z.ne')
  have e i : (κ i : ℝ) * (κ' i / κ i * Λ) = κ' i * Λ := by have := pos i; field_simp
  refine tendsto_order.2 ⟨fun a l => ?_, fun a l => ?_⟩
  · obtain ⟨x, k, l⟩ := (c.eventually_const_lt l).exists_gt
    filter_upwards [(h x (z.trans k)).eventually_const_lt l, (t.mul_const Λ).eventually_le_const k] with i l k
    exact l.trans_le (excess_mono (by grw [← e, k]) le_rfl le_rfl)
  · obtain ⟨x, k, l, z⟩ := ((c.eventually_lt_const l).and (eventually_gt_nhds z)).exists_lt
    filter_upwards [(h x z).eventually_lt_const l, (t.mul_const Λ).eventually_const_le k] with i l k
    exact l.trans_le' (excess_mono (by grw [← e, k]) le_rfl le_rfl)

abbrev Padding.scale (A : Padding F E) (p : 0 < r) : Padding F E := { A with
  κ i := ⌈r⁻¹ * A.κ i⌉₊
  κ_pos i := by have := A.κ_pos i; positivity
  κ_top := tendsto_nat_ceil_atTop.comp ((tendsto_natCast_atTop_atTop.comp A.κ_top).const_mul_atTop (inv_pos.2 p)) }

theorem Padding.tendsto_scale (A : Padding F E) (p : 0 < r) : Tendsto (fun i => ((A.scale p).κ i / A.κ i : ℝ)) late (𝓝 r⁻¹) :=
  (tendsto_nat_ceil_mul_div_atTop (inv_pos.2 p).le).comp (tendsto_natCast_atTop_atTop.comp A.κ_top)

variable [HasPoints K F]

theorem Padding.sections_scale (A : Padding F E) (p : 0 < r) (D) : ((A.scale p).pads K).sections D = (A.pads K).sections D := by
  have key {κ κ' : ℕ → ℕ} {a ε : ℝ} (pos : ∀ i, 0 < κ i) (t : Tendsto (fun i => (κ' i / κ i : ℝ)) late (𝓝 a)) (q : 0 < ε) :
      ∃ δ > 0, ∀ᶠ i in late, ∀ S T : Set F, excess K (κ' i) S T ≤ δ → excess K (κ i) S T ≤ ε := by
    obtain ⟨c, o, l⟩ := ((eventually_ge_atTop 1).and (eventually_gt_atTop a)).exists
    refine ⟨ε / c, by positivity, (t.eventually_le_const l).mono fun i l S T h => (excess_le_mul o).trans ((le_div_iff₀' (by positivity)).1 ?_)⟩
    exact (excess_mono ((div_le_iff₀' (mod_cast pos i)).1 l) le_rfl le_rfl).trans h
  refine le_antisymm (tendsto_id'.1 ((A.pads K).tendsto_sections.2 ⟨Pads.eventually_finite _ D, fun t z ε q => ?_⟩))
    (tendsto_id'.1 (((A.scale p).pads K).tendsto_sections.2 ⟨(A.pads K).eventually_finite D, fun t z ε q => ?_⟩))
  · obtain ⟨δ, q, h⟩ := key A.κ_pos (A.tendsto_scale p) q
    exact ((((A.scale p).pads K).tendsto_sections.1 tendsto_id).2 t z δ q).mono fun _ k => (h.and k).mono fun _ h => h.1 _ _ h.2
  · obtain ⟨δ, q, h⟩ := key (A.scale p).κ_pos (((A.tendsto_scale p).inv₀ (by positivity)).congr fun _ => inv_div ..) q
    exact (((A.pads K).tendsto_sections.1 tendsto_id).2 t z δ q).mono fun _ k => (h.and k).mono fun _ h => h.1 _ _ h.2

namespace Chart
variable (A : Chart K F E d) (p : 0 < r) {D : Val E → ℝ}

theorem isStable_scale (q : IsPolytope D) : IsStable K late (A.toPadding.scale p).κ (A.variety.pad D) (r * A.variety.vol D) :=
  Free.isStable_scale (A.even D q) p A.κ_pos (A.tendsto_scale p)

theorem axioms_scale : ((A.toPadding.scale p).pads K).Axioms where
  stable t z := let ⟨_, q, h⟩ := A.axioms.stable t z; ⟨_, mul_pos p q, Free.isStable_scale h p A.κ_pos (A.tendsto_scale p)⟩
  narrow := A.sections_scale (K := K) p 0 ▸ A.axioms.narrow
  growth u := A.axioms.growth ((A.sections_scale p 0).ge u)

theorem vol_scale (q : IsPolytope D) : ((A.toPadding.scale p).pads K).vol D = r * A.variety.vol D :=
  tendsto_nhds_unique (((A.axioms_scale p).tendsto_dim D).comp tendsto_inv_nat) ((((A.axioms.tendsto_vol D).comp tendsto_inv_nat).const_mul r).congr fun n =>
    (ENNReal.toReal_ofReal (mul_nonneg p.le ENNReal.toReal_nonneg)).symm.trans
      (congrArg _ (Pads.Rk_space (X := (A.toPadding.scale p).pads K) (A.isStable_scale p (q.add (A.variety.isPolytope_narrow n)))).symm))

abbrev scale : Chart K F E d where
  toPadding := A.toPadding.scale p
  axioms := A.axioms_scale p
  even _ q := A.vol_scale p q ▸ A.isStable_scale p q
  numbers := ⟨r • A.numbers.num, fun D n => by simp [A.numbers.graded D n], fun a b => mul_nonneg p.le (A.numbers.nonneg a b)⟩
  vol_eq q := (A.vol_scale p q).trans ((congrArg _ (A.vol_eq q)).trans (mul_div_assoc ..).symm)

theorem Γ_eq (q : IsPolytope D) : A.variety.Γ D = Ambient.of K iteratedPairUltrafilter (A.κ ·.2) fun q => od '' A.variety.pad D q.2 :=
  ((Rk.closed_closure _).eq_of_le (A.variety.space_le_Γ D) bot_le ((A.variety.Rk_Γ D).trans (Pads.Rk_space (A.even D q)).symm).le
    (Rk_ne_top (A.axioms.fg_space D) _)).symm.trans (A.variety.space_eq D)

end Chart
end FormsAsCovers.Summit
