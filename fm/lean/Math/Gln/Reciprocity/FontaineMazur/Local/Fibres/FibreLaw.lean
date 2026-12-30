import Gln.Reciprocity.FontaineMazur.Local.Fibres.SectionValues
import Gln.Reciprocity.FontaineMazur.Fibres.SlopesToLengths

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice RealFiltration

namespace FontaineMazurTheory.Local

open Cover FontaineMazurTheory.Fibres Bundle

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K} {T : Sites K Λ}
  {z : Marking G g} {N : ℝ → ℝ} {U : G.Sub}
  {𝒞 : T.Curves G g} {x : Pt K} {h : RealFiltration G.Sub} {M R r X₀ δ ε κ : ℝ}

namespace Core

theorem integrable_one {A : Set T.Place} (hA : MeasurableSet A) (fin : volume A ≠ ⊤) :
    Integrable (A.indicator (1 : T.Place → ℝ)) := (integrableOn_const fin).integrable_indicator hA

theorem depth_nonneg {A : Set T.Place} (hA : MeasurableSet A) (fin : volume A ≠ ⊤) : 0 ≤ T.depth A :=
  T.chart.nonneg (integrable_one hA fin) (indicator_nonneg (by simp))

theorem size_depth {A : Set T.Place} (hA : MeasurableSet A) (fin : volume A ≠ ⊤) : size (T.depth A) = volume.real A :=
  (T.chart.size_eq (integrable_one hA fin)).trans (integral_indicator_one hA)

theorem isBounded_eta (size : z.HasSize M) (X : Pt K) : (z.eta T X).IsBounded (M ^ 2) :=
  isBounded_of_le (sq_nonneg M) ((const_mono (by nlinarith [size.nonneg, size.span_le])).trans
    (size.toHasOrder.const_le_eta T X)) (z.eta_le_zero T X)

theorem isBounded_sup_inf (hh : h.IsBounded R) (c : ℝ) :
    (h ⊔ const c).IsBounded (max R |c|) ∧ (h ⊓ const c).IsBounded (max R |c|) := by
  have a := hh.mono (le_max_left R |c|)
  have b : (const c : RealFiltration G.Sub).IsBounded (max R |c|) :=
    IsInterleaved.mono ⟨const_mono (neg_abs_le c), const_mono (le_abs_self c)⟩ (le_max_right ..)
  exact ⟨⟨le_sup_of_le_left a.1, sup_le a.2 b.2⟩, le_inf a.1 b.1, inf_le_of_left_le a.2⟩

end Core

open Core in
theorem Marking.IsFibre.law_le (H : z.IsFibre T 𝒞.bad x h r X₀ δ ε κ) (size : z.HasSize M) (hh : h.IsBounded R)
    (r0 : 0 < r) (δ0 : 0 < δ) (c : ℝ) : h.mean ≤ z.mean + ε ∧ weightAbove h c ≤ z.limitAbove T c + ε ∧
      (h ⊓ const c).mean ≤ z.mean - z.limitAbove T c + ε := by
  have top : Tendsto (fun n : ℕ => (n : ℝ)) (hyperfilter ℕ) atTop :=
    tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop
  have far : Tendsto (fun n : ℕ => (Pt.central n : Pt K)) (hyperfilter ℕ) (comap Pt.u atTop) := tendsto_comap_iff.2 top
  have key (F : RealFiltration G.Sub → ℝ) (hF : ∀ {y δ}, y.IsBounded (M ^ 2) → 0 ≤ δ →
      FontaineMazurTheory.size δ * (F h - F y) ≤ relVal (filtLat δ h) (filtLat δ y)) {a : ℝ}
      (lim : Tendsto (fun n : ℕ => F (z.eta T (.central n))) (hyperfilter ℕ) (𝓝 a)) : F h ≤ a + ε := by
    refine le_of_forall_pos_le_add fun e e0 => ge_of_tendsto ((lim.add_const ε).add_const e) ?_
    filter_upwards [far.eventually (𝒞.exists_places x r0 (max 1 (κ / e))),
      (tendsto_exp_atTop.comp top).eventually_ge_atTop X₀] with n ⟨B, hB, fin, large, mem⟩ hn
    have := H {()} (fun _ => B) (fun _ => .central n) (by simp) fun _ _ =>
      ⟨hB, fin, hn, fun v hv => ⟨(mem v hv).1, (mem v hv).2.1, 1, le_rfl, by simpa using (mem v hv).2.2⟩⟩
    simp only [Finset.sum_singleton] at this
    replace := (hF (isBounded_eta size _) (smul_nonneg δ0.le (depth_nonneg hB fin))).trans this
    rw [size_smul, size_depth hB fin, mul_assoc] at this
    rw [max_le_iff, div_le_iff₀ e0] at large
    exact le_of_mul_le_mul_left (by linarith [le_of_mul_le_mul_left this δ0]) (one_pos.trans_le large.1)
  have sub (Y Z : G.Lat) : val Y - val Z ≤ relVal Y Z := by linarith [val_sub_val Y Z, relVal_nonneg Z Y]
  have mean := (z.tendsto_mean_eta 𝒞).comp far
  refine ⟨key (·.mean) (fun hy hδ => ?_) mean, key (weightAbove · c) (fun hy hδ => ?_) (z.tendsto_limitAbove T c),
    key (fun y => (y ⊓ const c).mean) (fun hy hδ => ?_) ((mean.sub (z.tendsto_limitAbove T c)).congr fun n => ?_)⟩
  · rw [mul_sub, ← val_filtLat hδ hh, ← val_filtLat hδ hy]; exact sub ..
  · rw [weightAbove, weightAbove, sub_sub_sub_cancel_right, mul_sub, ← val_filtLat hδ (isBounded_sup_inf hh c).1,
      ← val_filtLat hδ (isBounded_sup_inf hy c).1, filtLat_sup_const hδ hh, filtLat_sup_const hδ hy]
    exact (sub ..).trans (relVal_sup_sup_le ..)
  · rw [mul_sub, ← val_filtLat hδ (isBounded_sup_inf hh c).2, ← val_filtLat hδ (isBounded_sup_inf hy c).2,
      filtLat_inf_const hδ hh, filtLat_inf_const hδ hy]
    exact (sub ..).trans ((relVal_inf_eq_of_le inf_le_right _).trans_le (relVal_mono inf_le_left le_rfl))
  · have := mean_sup_add_mean_inf (z.eta T (.central n)) (const c)
    rw [mean_const_of G.dim_eq] at this
    simp only [weightAbove, Function.comp_apply]; linarith

end FontaineMazurTheory.Local
