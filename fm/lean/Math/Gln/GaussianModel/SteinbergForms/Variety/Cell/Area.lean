import Gln.GaussianModel.SteinbergForms.Variety.Cell.Basic
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Lattice.HaarMeasure

noncomputable section

namespace SteinbergForms
open Maass Filter Topology Set MeasureTheory

variable {G : DimGroup} {I : Type*} {ψ φ A B C : Cell G} {u g : G} {a b s t w : Width} {c δ ε : ℝ} {V : Set G} {f : Profile G}

namespace DimGroup
variable (G)

instance : IsLocallyFiniteMeasure G.orders := by unfold orders; infer_instance

instance : IsFiniteMeasureOnCompacts G.jets := by unfold jets; infer_instance

theorem order_apply (a) : G.order a = max a 0 ^ G.m := rfl

theorem orders_Ioo (p : 0 ≤ a) (l : a ≤ b) : G.orders (univ.pi fun i => Ioo (a i) (b i)) = .ofReal (∏ i, (b i ^ G.m - a i ^ G.m)) := by
  rw [orders, Measure.pi_pi, ENNReal.ofReal_prod_of_nonneg fun i _ => sub_nonneg.2 (pow_le_pow_left₀ (p i) (l i) _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have k : Continuous G.order := (continuous_id.max continuous_const).pow _
  rw [StieltjesFunction.measure_Ioo, k.continuousWithinAt.leftLim_eq, order_apply, order_apply, max_eq_left (b := 0) (p i),
    max_eq_left (b := 0) (p.trans l i)]

theorem orders_box (p : 0 ≤ w) : G.orders {a | a.Pos ∧ ∀ i, a i < w i} = .ofReal (G.vol w) := by
  convert G.orders_Ioo le_rfl p using 2
  · ext; simp only [mem_univ_pi, mem_Ioo, forall_and]; rfl
  · simp [vol, G.m_pos.ne']

theorem map_orders (p : t.Pos) : G.orders.map (· * t) = ENNReal.ofReal (G.vol t⁻¹) • G.orders := by
  have e {c : ℝ} (p : 0 < c) : G.order.measure.map (· * c) = ENNReal.ofReal (c⁻¹ ^ G.m) • G.order.measure := by
    have k (a) : G.order (a / c) = c⁻¹ ^ G.m * G.order a := by
      rw [order_apply, order_apply, ← mul_pow, mul_max_of_nonneg _ _ (inv_pos.2 p).le, mul_zero, inv_mul_eq_div]
    refine .symm (Measure.ext_of_Ioc' _ _ (fun _ _ _ => by simp [ENNReal.mul_ne_top]) fun a b _ => ?_)
    rw [Measure.map_apply (by fun_prop) measurableSet_Ioc, preimage_mul_const_Ioc₀ _ _ p, Measure.smul_apply, StieltjesFunction.measure_Ioc,
      StieltjesFunction.measure_Ioc, k, k, ← mul_sub, ENNReal.ofReal_mul (by positivity), smul_eq_mul]
  have z (i) : SigmaFinite (G.order.measure.map (· * t i)) := (MeasurableEquiv.mulRight₀ (t i) (p i).ne').sigmaFinite_map
  refine (Measure.pi_map_pi (f := fun i a => a * t i) fun _ => by fun_prop).trans (Measure.pi_eq fun s _ => ?_)
  simp only [e (p _), Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, orders, Measure.pi_pi]
  rw [vol, ENNReal.ofReal_prod_of_nonneg fun i _ => (pow_pos (p.inv i) _).le]; rfl

end DimGroup

namespace Cell

theorem finite (ψ : Cell G) : G.jets ψ ≠ ⊤ := ((measure_mono subset_closure).trans_lt ψ.isCompact.measure_lt_top).ne

@[simp] theorem area_nonneg (ψ : Cell G) : 0 ≤ ψ.area := measureReal_nonneg

@[gcongr] theorem area_mono (l : ψ ≤ φ) : ψ.area ≤ φ.area := measureReal_mono l φ.finite

@[simp] theorem area_zero : (0 : Cell G).area = 0 := measureReal_empty

theorem area_sup_add_inf (ψ φ : Cell G) : (ψ ⊔ φ).area + (ψ ⊓ φ).area = ψ.area + φ.area :=
  measureReal_union_add_inter φ.isOpen.measurableSet ψ.finite φ.finite

theorem area_sup_le (ψ φ : Cell G) : (ψ ⊔ φ).area ≤ ψ.area + φ.area := by linarith [area_sup_add_inf ψ φ, (ψ ⊓ φ).area_nonneg]

theorem area_sup (d : Disjoint ψ φ) : (ψ ⊔ φ).area = ψ.area + φ.area := by simpa [d.eq_bot] using area_sup_add_inf ψ φ

theorem area_finsetSup {s : Finset I} {ψ : I → Cell G} (d : (s : Set I).PairwiseDisjoint ψ) : (s.sup ψ).area = ∑ i ∈ s, (ψ i).area := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s n h =>
    rw [Finset.sup_cons, Finset.sum_cons, ← h (d.subset (by simp)),
      area_sup (Finset.disjoint_sup_right.2 fun j m => d (by simp) (by simp [m]) (ne_of_mem_of_not_mem m n).symm)]

theorem area_inf_sub_le (B : Cell G) (l : A ≤ C) : (B ⊓ C).area - (B ⊓ A).area ≤ C.area - A.area := by
  have h := area_sup_add_inf (B ⊓ C) A
  rw [inf_assoc, inf_of_le_right l] at h
  linarith [area_mono (sup_le (inf_le_right (a := B)) l)]

theorem area_comap (ψ : Cell G) {e : G ≃ₜ G} (m : MeasurePreserving e) (t q) : (ψ.comap e t q).area = G.vol t⁻¹ * ψ.area := by
  have h := (m.prod ⟨measurable_mul_const t, G.map_orders q⟩).measureReal_preimage ψ.isOpen.nullMeasurableSet
  rwa [Measure.prod_smul_right, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (G.vol_pos q.inv).le] at h

@[simp] theorem area_translate (g : G) (ψ : Cell G) : (g • ψ).area = ψ.area :=
  (ψ.area_comap (e := .mulLeft g⁻¹) (measurePreserving_mul_left volume _) _ _).trans (by simp)

@[simp] theorem area_about (g : G) (ψ : Cell G) : (ψ.about g).area = ψ.area :=
  (ψ.area_comap (e := .mulRight g⁻¹) (measurePreserving_mul_right volume _) _ _).trans (by simp)

@[simp] theorem area_star (ψ : Cell G) : ψ.star.area = ψ.area :=
  have := SteinbergRankThree.Haar.isInvInvariant (volume : Measure G)
  (ψ.area_comap (e := .inv G) (Measure.measurePreserving_inv volume) _ _).trans (by simp)

theorem area_scale (p : t.Pos) (ψ : Cell G) : (t • ψ).area = G.vol t * ψ.area := by rw [scale_eq p, area_comap _ (.id _), inv_inv]

@[simp] theorem area_smul (c : ℝ) (ψ : Cell G) : (c • ψ).area = max c 0 ^ (2 * G.m) * ψ.area := by
  obtain p | p := le_or_gt c 0
  · simp [smul_of_nonpos, p, G.m_pos.ne']
  · rw [max_eq_left p.le, real_smul, area_scale fun _ => p, G.vol_const]

theorem area_box (f : Fin 2 → Profile G) : (box f).area = ∫ u, G.vol (f · u) := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => G.vol_nonneg fun _ => Divisor.nonneg ..) (Continuous.aestronglyMeasurable (by fun_prop)),
    area, Measure.real, DimGroup.jets, Measure.prod_apply (box f).isOpen.measurableSet]
  exact congrArg _ (lintegral_congr fun u => G.orders_box fun _ => Divisor.nonneg ..)

theorem area_cube (f : Profile G) : (cube f).area = ∫ u, f u ^ (2 * G.m) := by simp [cube, area_box]

private theorem jets_prod (V : Set G) (p : 0 ≤ w) : G.jets (V ×ˢ {a | a.Pos ∧ ∀ i, a i < w i}) = .ofReal (G.vol w) * volume V := by
  rw [DimGroup.jets, Measure.prod_prod, G.orders_box p, mul_comm]

theorem area_le (ψ : Cell G) : ψ.area ≤ G.vol ψ.peak * volume.real ψ.supp := by
  have h := (jets_prod ψ.supp ψ.peak_nonneg).le.trans' (measure_mono (s := ψ) fun _ m => ⟨mem_supp m, pos m, lt_peak m⟩)
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ψ.isCompact_supp.measure_ne_top) h).trans_eq
    (by simp [G.vol_nonneg ψ.peak_nonneg, Measure.real])

theorem le_area (p : w.Pos) (l : ∀ u ∈ V, (u, w) ∈ ψ) : G.vol w * volume.real V ≤ ψ.area := by
  have h := (jets_prod V p.le).ge.trans (measure_mono (t := ψ) fun _ m => mem_of_le (l _ m.1) m.2.1 fun i => (m.2.2 i).le)
  exact (ENNReal.toReal_mono ψ.finite h).trans_eq' (by simp [G.vol_nonneg p.le, Measure.real])

theorem area_pos : 0 < ψ.area ↔ ψ ≠ 0 := by
  refine ⟨by rintro p rfl; simp at p, fun n => ?_⟩
  obtain ⟨u, a, m⟩ := ne_zero.1 n
  refine (mul_pos (G.vol_pos (pos m)) (ENNReal.toReal_pos ?_ ?_)).trans_le (le_area (V := {u | (u, a) ∈ ψ}) (pos m) fun _ => id)
  · exact (ψ.isOpen.preimage (.prodMk_left a)).measure_ne_zero _ ⟨u, m⟩
  · exact measure_ne_top_of_subset (s := ψ.supp) (fun _ m => mem_supp m) ψ.isCompact_supp.measure_ne_top

theorem exists_lower_area (ψ : Cell G) (e : 0 < ε) : ∃ δ > 0, ψ.area - ε ≤ (ψ.lower δ).area := by
  have h := tendsto_measure_iUnion_atTop (μ := G.jets) (s := fun n : ℕ => ψ.lower (1 / (n + 1))) fun _ _ _ => lower_le_lower le_rfl (by gcongr)
  rw [show ⋃ n : ℕ, (ψ.lower (1 / (n + 1)) : Set (G × Width)) = ψ from (iUnion_subset fun _ => ψ.lower_le_self _).antisymm fun p m => by
    obtain ⟨δ, d, k⟩ := exists_add_mem m
    obtain ⟨n, l⟩ := exists_nat_one_div_lt d
    exact mem_iUnion.2 ⟨n, lower_le_lower le_rfl l.le ⟨pos m, by rwa [max_eq_left d.le]⟩⟩] at h
  obtain ⟨n, l⟩ := (((ENNReal.tendsto_toReal ψ.finite).comp h).eventually_const_le (sub_lt_self ψ.area e)).exists
  exact ⟨_, by positivity, l⟩

def areaDist (ψ φ : Cell G) : ℝ := 2 * (ψ ⊔ φ).area - ψ.area - φ.area

theorem areaDist_eq (ψ φ : Cell G) : ψ.areaDist φ = 2 * (ψ ⊔ φ).area - ψ.area - φ.area := rfl

theorem areaDist_of_le (l : ψ ≤ φ) : ψ.areaDist φ = φ.area - ψ.area := by rw [areaDist, sup_of_le_right l]; ring

theorem abs_area_sub_le (ψ φ : Cell G) : |ψ.area - φ.area| ≤ ψ.areaDist φ := by
  rw [areaDist, abs_le]; constructor <;> linarith [area_mono (le_sup_left (a := ψ) (b := φ)), area_mono (le_sup_right (a := ψ) (b := φ))]

theorem areaDist_le (a : A ≤ ψ) (b : A ≤ φ) : ψ.areaDist φ ≤ ψ.area + φ.area - 2 * A.area := by
  linarith [areaDist_eq ψ φ, area_sup_add_inf ψ φ, area_mono (le_inf a b)]

theorem tendsto_areaDist {l : Filter I} {φ : I → Cell G} (a : ∀ i, (φ i).area ≤ ψ.area) (h : ∀ δ > 0, ∀ᶠ i in l, ψ.lower δ ≤ φ i) :
    Tendsto (fun i => (φ i).areaDist ψ) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ n => .of_forall fun _ => n.trans_le ((abs_nonneg _).trans (abs_area_sub_le ..)), fun ε e => ?_⟩
  obtain ⟨δ, d, k⟩ := ψ.exists_lower_area (div_pos e three_pos)
  exact (h δ d).mono fun i h => by linarith [areaDist_le h (ψ.lower_le_self δ), a i]

theorem tendsto_areaDist_lower (ψ : Cell G) : Tendsto (fun δ => (ψ.lower δ).areaDist ψ) (𝓝 0) (𝓝 0) :=
  tendsto_areaDist (fun _ => area_mono (ψ.lower_le_self _)) fun _ d => (eventually_le_nhds d).mono fun _ => lower_le_lower le_rfl

theorem tendsto_area_of_areaDist {l : Filter I} {φ : I → Cell G} (t : Tendsto (fun i => (φ i).areaDist ψ) l (𝓝 0)) :
    Tendsto (fun i => (φ i).area) l (𝓝 ψ.area) := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_area_sub_le ..) t)

theorem tendsto_area_lower (ψ : Cell G) : Tendsto (fun δ => (ψ.lower δ).area) (𝓝 0) (𝓝 ψ.area) := tendsto_area_of_areaDist ψ.tendsto_areaDist_lower

end Cell
end SteinbergForms
