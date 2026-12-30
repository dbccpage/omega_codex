import Gln.GaussianModel.RationalPoints.ProfileCalculus.SlopeLowerBounds

noncomputable section
namespace GaussianFoundations.Points
open Lin.Sub Rules Filter Topology GaussianFoundations.Flow
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {A P U φ χ : Z → ℝ} {a m s t : ℝ} {z : Z}

variable (c) in
def GraphAbove (φ : Z → ℝ) (z : Z) (a s : ℝ) : Prop := ∀ η > 0, ∀ᶠ β in thinAt z, LayerAbove c φ β (a + η) (s - η)

variable (c) in
def GraphGain (A U : Z → ℝ) (z : Z) (t : ℝ) : Prop := ∀ {a s}, 0 ≤ a → GraphAbove c (A + U) z a s → GraphAbove c A z (a + mass U) (s + t)

variable [c.Spectral] [c.spectrum.Growth]

theorem GraphAbove.margin (h : GraphAbove c φ z a s) (p : Smooth φ) (q : Smooth χ) (n : 0 ≤ a) (e : c.spectrum.Margin (χ - φ) m m) :
    GraphAbove c χ z (a + m) (s - m) := fun η pos => by
  filter_upwards [h η pos, thinAt.smooth] with β h b
  exact (h.margin p q b (by positivity) e).mono (by linarith) (by linarith)

namespace GraphGain

theorem of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {A' U' : α → Z → ℝ} {t' : α → ℝ} (sA : Smooth A) (sU : Smooth U) (cA : Converges l A' A)
    (cU : Converges l U' U) (lim : Tendsto t' l (𝓝 t)) (h : ∀ᶠ i in l, Smooth (A' i) ∧ Smooth (U' i) ∧ GraphGain c (A' i) (U' i) z (t' i)) :
    GraphGain c A U z t := by
  intro a s n g η pos
  have p : 0 < η / 4 := by positivity
  obtain ⟨i, ⟨sA', sU', h⟩, m₁, m₂, l₁, l₂⟩ := (h.and <| (c.spectrum.eventually_margin (cA.add cU).sub_lim p).and <|
    (c.spectrum.eventually_margin (sub_self A ▸ (Converges.const sA.1).sub cA) p).and <|
    (cU.tendsto_mass.eventually_le_const (lt_add_of_pos_right _ p)).and (lim.eventually_const_le (sub_lt_self _ p))).exists
  have := sU'.profile.mass_nonneg
  exact ((h (by positivity) (g.margin (sA.add sU) (sA'.add sU') n m₁)).margin sA' sA (by positivity) m₂ _ p).mono fun β h =>
    h.mono (by linarith) (by linarith)

theorem of_within (sA : Smooth A) (kA : HasCompactSupport A) (sU : Smooth U) (kU : HasCompactSupport U) (sP : Smooth P) (w : Within P U)
    (far : z ∉ tsupport U) : GraphGain c A U z (Z.exp z * mass P - 2 * c.spectrum.eval P z + comass P - comass U) := fun {a s} n g η p => by
  filter_upwards [g _ (half_pos p), LayerAbove.cross (c := c) (a := a + η / 2) (s := s - η / 2) sA kA sU kU sP w far (by positivity)
    (sub_lt_self _ (half_pos p))] with β g h
  exact (h g).mono (by linarith) (by linarith)

theorem of_compact (sA : Smooth A) (kA : HasCompactSupport A) (sU : Smooth U) (kU : HasCompactSupport U) (far : z ∉ tsupport U) :
    GraphGain c A U z (Z.exp z * mass U - 2 * c.spectrum.eval U z) := by
  obtain ⟨ψ, sψ, kψ, sub, -, one⟩ := exists_smooth_bump (Zeros.Spectrum.Growth.lie c.spectrum) kU isOpen_compl_singleton
    (Set.subset_compl_singleton_iff.2 far)
  have lim : Converges (𝓝[>] (0 : ℝ)) (fun t => U + t • ψ) U := by
    simpa using (Converges.const sU.1).add ((Converges.const sψ.1).smul (l := 𝓝[>] (0 : ℝ)) (tendsto_id.mono_left nhdsWithin_le_nhds))
  rw [← add_sub_cancel_right (_ - _) (comass U)]
  intro a s
  refine of_tendsto (c := c) sA sU (.const sA.1) lim (lim.tendsto_comass.const_sub _) (eventually_nhdsWithin_of_forall fun t (p : 0 < t) => ?_)
  have s := sU.add (sψ.smul p.le)
  exact ⟨sA, s, of_within sA kA s (kU.add (kψ.smul_left (f := fun _ => t))) sU ⟨sU.profile.isProfile kU, sU.continuous, fun x m => by simpa [one x m]⟩
    fun m => (tsupport_add _ _ m).elim far fun m => sub (tsupport_smul_subset_right (fun _ => t) _ m) rfl⟩

theorem of_smooth (sA : Smooth A) (sU : Smooth U) (far : z ∉ tsupport U) : GraphGain c A U z (Z.exp z * mass U - 2 * c.spectrum.eval U z) := by
  obtain ⟨A', -, cA, hA⟩ := sA.exists_cutoffs
  obtain ⟨U', -, cU, hU⟩ := sU.exists_cutoffs
  intro a s
  refine of_tendsto (c := c) (t' := fun n => Z.exp z * mass (U' n) - 2 * c.spectrum.eval (U' n) z) sA sU cA cU
    ((cU.tendsto_mass.const_mul _).sub (.const_mul _ (Metric.tendsto_nhds.2 fun ε p => ?_))) (.of_forall fun n =>
    ⟨(hA n).1, (hU n).1, of_compact (hA n).1 (hA n).2.1 (hU n).1 (hU n).2.1 fun m => far (Zeros.tsupport_subset_of_le (hU n).1.2 (hU n).2.2.1 m)⟩)
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt p √(Z.exp z)
  exact (c.spectrum.eventually_eval cU q).mono fun n h => (h z).trans_lt (by linarith)

end GraphGain

namespace GraphAbove

theorem of_divisor (d : c.spectrum.Divisor φ) (p : 0 < a) (z : Z) : GraphAbove c φ z a (a * Z.exp z + 2 * c.spectrum.eval φ z) := by
  obtain ⟨U, u, e, small, high⟩ := c.spectrum.exists_divisor_high (-c.spectrum.classOf φ) (Z.pos z + 1) p
  have r := (d.1.add u.1).principal (by rw [c.spectrum.classOf_add d.1 u.1, e, add_neg_cancel])
  have e := (c.spectrum.eval_add d.1.1 u.1.1 z).symm.trans (r.eval z)
  have far : z ∉ tsupport U := notMem_tsupport_iff_eventuallyEq.2 (((Z.continuous_pos.tendsto z).eventually_le_const (lt_add_one _)).mono high)
  convert GraphGain.of_smooth (c := c) d.smooth u.smooth far (s := Z.exp z * (a - mass U)) (sub_nonneg.2 small) (fun η q => ?_) using 1
  · ring
  · linarith
  filter_upwards [LayerAbove.zero c (a := a - mass U + η) (s := Z.exp z * (a - mass U) - η) (z := z) (by linarith)
    (by nlinarith [Z.exp_pos z]), thinAt.smooth] with β h b
  exact h.congr .zero (d.smooth.add u.smooth) b (by simpa using r)

end GraphAbove

variable (c) in
theorem Smooth.layerAbove (h : Smooth φ) (p : 0 < a) (lt : s < a * Z.exp z + 2 * c.spectrum.eval φ z) : ∀ᶠ β in thinAt z, LayerAbove c φ β a s := by
  obtain ⟨χ, d, lim⟩ := c.spectrum.exists_divisor_tendsto h
  have small {x : ℝ} (b : ℝ) (p : 0 < x) : ∀ᶠ η in 𝓝[>] 0, b * η < x :=
    (((continuous_const_mul b).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds).eventually_lt_const p
  obtain ⟨η, l₁, l₂, (q : 0 < η)⟩ := ((small 2 p).and ((small (2 * Z.exp z + 2 * √(Z.exp z) + 2) (sub_pos.2 lt)).and self_mem_nhdsWithin)).exists
  obtain ⟨n, m, e⟩ := ((c.spectrum.eventually_margin (sub_self φ ▸ (Converges.const h.1).sub lim) q).and (c.spectrum.eventually_eval lim q)).exists
  exact ((GraphAbove.of_divisor (d n) (sub_pos.2 l₁) z).margin (d n).smooth h (by linarith) m η q).mono fun β h =>
    h.mono (by linarith) (by linarith [(abs_le.1 (e z)).1])

variable (c) in
theorem Smooth.layerAbove_nearby (h : Smooth φ) (p : 0 < a) (lt : s < a * Z.exp z + 2 * c.spectrum.eval φ z) :
    ∃ η > 0, ∀ᶠ β in thinAt z, ∀ χ, Smooth χ → c.spectrum.Margin (χ - φ) η η → LayerAbove c χ β a s := by
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) (Z.exp z + 1)
  obtain ⟨η, q, l⟩ := exists_between (lt_min pos p)
  rw [lt_min_iff] at l
  refine ⟨η, q, ?_⟩
  filter_upwards [h.layerAbove c (z := z) (s := s + η) (sub_pos.2 l.2) (by nlinarith [Z.exp_pos z]), thinAt.smooth] with β g b χ k m
  simpa using g.margin h k b (by linarith) m

end GaussianFoundations.Points
