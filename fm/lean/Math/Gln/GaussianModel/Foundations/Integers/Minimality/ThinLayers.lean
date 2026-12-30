import Gln.GaussianModel.Foundations.Integers.Minimality.RationalLayer
import Gln.GaussianModel.Foundations.Integers.Minimality.DivisorDifference
import Gln.GaussianModel.Foundations.Curve.PurePlaces

namespace GaussianFoundations.Integers.Minimal
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Set Graphs Curve
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z}

def Layers (P : Class L) (I : Set Z) (m : ℝ) (w T : c.Point → L.Place → ℝ) : Prop :=
  ∀ ⦃J' J⦄, c.MovingDivIn P J' → c.MovingDivIn P J → ∀ᶠ y in c.generic, (∀ᵐ v, J y v - J' y v ∈ Icc 0 (T y v)) →
    m * ∫ v in y.Ω I, (J y v - J' y v) ≤ ∫ v, (J y v - J' y v) * w y v

theorem tendsto_sum_unpair {t : ℕ → ℝ} (h : ∀ i, 0 ≤ t i) {i} (p : 0 < t i) : Tendsto (fun n => ∑ a ∈ Finset.range n, t a.unpair.1) atTop atTop :=
  (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ => h _).1 fun s => p.ne' <| by
    simpa [Function.comp_def] using s.tendsto_atTop_zero.comp (tendsto_atTop_mono (Nat.right_le_pair i) tendsto_id)

variable [RegularDivisors L] {P : Class L} [c.IsSubfield P] {I : Set Z} {w : c.Point → L.Place → ℝ} {T : ℕ → c.Point → L.Place → ℝ} {m M : ℝ}

theorem Layers.fill (h : ∀ i, Layers P I m w (T i)) (t : ∀ i, c.MovingDivIn P (T i)) (pos : ∀ᶠ y in c.generic, ∀ᵐ v, v ∈ y.Ω I → ∃ i, 0 < T i y v)
    (mi : MeasurableSet I) (hw : ∀ᶠ y in c.generic, AEMeasurable (w y) ∧ ∃ C, ∀ v, w y v ∈ Icc 0 C) (T') : Layers P I m w T' := by
  intro J' J j' j
  let G n y v := min (J y v) (J' y v + ∑ a ∈ Finset.range n, T a.unpair.1 y v)
  have g n : c.MovingDivIn P (G n) := j.inf <| by
    induction n with
    | zero => simpa
    | succ n ih => simp only [Finset.sum_range_succ, ← add_assoc]; exact ih.add (t _)
  filter_upwards [eventually_countable_forall.2 fun n => h n.unpair.1 (g n) (g (n + 1)), eventually_countable_forall.2 fun n => (g n).regular,
    eventually_countable_forall.2 fun n => (t n).regular, j.regular, j'.regular, pos, hw] with y h g t j j' pos ⟨mw, C, b⟩ l
  have t0 : ∀ᵐ v, ∀ n, 0 ≤ T n y v := ae_all_iff.2 fun n => (t n).nonneg
  have i {f f'} (a : c.Regular f) (a' : c.Regular f') : Integrable fun v => f v - f' v := a.integrable.sub a'.integrable
  have iw {f f'} (a : c.Regular f) (a' : c.Regular f') : Integrable fun v => (f v - f' v) * w y v :=
    (i a a').mul_bdd mw.aestronglyMeasurable (.of_forall fun v => (Real.norm_of_nonneg (b v).1).trans_le (b v).2)
  have key n : m * ∫ v in y.Ω I, (G n y v - J' y v) ≤ ∫ v, (G n y v - J' y v) * w y v := by
    induction n with
    | zero =>
      have e : ∀ᵐ v, G 0 y v - J' y v = 0 := l.mono fun v l => by simp [G, sub_nonneg.1 l.1]
      rw [integral_eq_zero_of_ae (ae_restrict_of_ae e), integral_eq_zero_of_ae (e.mono fun v e => by simp [e]), mul_zero]
    | succ n ih =>
      have := add_le_add (h n (t0.mono fun v p => by have := p n.unpair.1; simp only [G, Finset.sum_range_succ]; grind)) ih
      rw [← mul_add, ← integral_add (i (g _) (g _)).restrict (i (g _) j').restrict, ← integral_add (iw (g _) (g _)) (iw (g _) j')] at this
      simpa only [← add_mul, sub_add_sub_cancel]
  refine le_of_tendsto' (x := atTop) (Tendsto.const_mul m ?_) fun n => (key n).trans <| integral_mono (iw (g n) j') (iw j j') fun v =>
    mul_le_mul_of_nonneg_right (by simp [G]) (b v).1
  refine tendsto_integral_of_dominated_convergence _ (fun n => (i (g n) j').restrict.1) (i j j').restrict (fun n => ae_restrict_of_ae ?_)
    ((ae_restrict_iff' (y.measurableSet_Ω mi)).2 ?_)
  · filter_upwards [l, t0] with v l p
    have := (Finset.range n).sum_nonneg fun a _ => p a.unpair.1
    simp only [G, Real.norm_eq_abs]; grind
  · filter_upwards [pos, t0] with v pos p m
    obtain ⟨i, q⟩ := pos m
    exact tendsto_nhds_of_eventually_eq (((tendsto_sum_unpair p q).eventually_ge_atTop (J y v - J' y v)).mono fun n l => by simp [G]; linarith)

variable [MovingDivisors c] [PurePlaces c] {X X' S : L.Sub Unit}

theorem regular_off {J} (j : c.MovingDivIn P J) (mi : MeasurableSet I) : ∀ᶠ y in c.generic, c.Regular ((y.Ω I)ᶜ.indicator (J y)) := by
  filter_upwards [j.regular, j.coe_of, (Div.of J).coe_part mi] with y r e p
  exact regular_compl r (c.C.regularLaws.congr (Div.regular _ y) (p.trans e.indicator))

theorem Layers.thin (t : ∀ i, c.MovingDivIn P (T i)) (pos : ∀ i, ∀ᶠ y in c.generic, ∀ᵐ v, v ∈ y.Ω I → 0 < T i y v)
    (lim : ∀ᶠ y in c.generic, Tendsto (fun i => ∫ v, T i y v) atTop (𝓝 0)) (mi : MeasurableSet I) (x : c.Expr X) (x' : c.Alg X') (s : c.Alg S)
    (ox : On c.σ.sitesᶜ X) (ox' : On c.σ.sitesᶜ X') (os : On c.σ.sitesᶜ S) (r : rk X' = rk X) (hM : 0 ≤ M)
    (h : ∀ U, P U → m ≤ exc U S + M * exc X' U) (T') :
    Layers P I m (fun (y : c.Point) v => excessAtDepth X (y S) v 0 + M * (y.Ω I).indicator (excessAtDepth X (y X') · 0) v) T' := by
  let w (y : c.Point) v a := excessAtDepth X (y S) v a + M * (y.Ω I).indicator (excessAtDepth X (y X') · a) v
  have e y v a : w y v a = excessAtDepth X (y S) v a + M * ((y.Ω I).indicator 1 v * excessAtDepth X (y X') v a) := by by_cases m : v ∈ y.Ω I <;> simp [w, m]
  have mw y {f : L.Place → ℝ} (i : Integrable f) : AEMeasurable fun v => w y v (f v) := by
    have := measurable_one.indicator (β := ℝ) (y.measurableSet_Ω mi)
    have : Measurable fun p : L.Place × ℝ => w y p.1 p.2 := by simp only [e]; fun_prop
    exact this.comp_aemeasurable' (f := fun v => (v, f v)) (aemeasurable_id.prodMk i.aemeasurable)
  have b y v a : w y v a ∈ Icc 0 (1 + M * 1) := by
    have l Y : excessAtDepth X Y v a ≤ 1 := (excessAt_le_excess ..).trans ((excess_le_rk₂ ..).trans (rk_le_one _))
    exact ⟨add_nonneg (by simp) (mul_nonneg hM (indicator_nonneg (by simp) _)),
      add_le_add (l _) (mul_le_mul_of_nonneg_left (indicator_apply_le' (fun _ => l _) (by simp)) hM)⟩
  have nb y v a := (Real.norm_of_nonneg (b y v a).1).trans_le (b y v a).2
  have one i : Layers P I m (fun y v => w y v (T i y v)) (T i) := fun J' J j' j => by
    filter_upwards [layer j' j x x' s ox ox' os r hM h, regular_off j mi, j.regular, j'.regular, (t i).regular] with y key off j j' t l
    set G := J' y ⊔ (y.Ω I)ᶜ.indicator (J y)
    have g : c.Regular G := c.C.regularLaws.sup j' off
    have e : J y - G =ᵐ[volume] (y.Ω I).indicator fun v => J y v - J' y v := by
      filter_upwards [l, j'.nonneg] with v l (p : 0 ≤ J' y v)
      by_cases m : v ∈ y.Ω I <;> simp [G, m, p, sub_nonneg.1 l.1]
    have i₁ := integrable_excessUpToDepth X (y S) (j.integrable.sub j'.integrable)
    have i₂ := (integrable_excessUpToDepth X (y X') (j.integrable.sub g.integrable)).const_mul M
    rw [← integral_indicator (y.measurableSet_Ω mi), ← integral_congr_ae e]
    refine (key G g (.of_forall fun _ => le_sup_left) ?_).trans ?_
    · filter_upwards [l, j.nonneg] with v l p using sup_le (sub_nonneg.1 l.1) (indicator_apply_le' (fun _ => le_rfl) fun _ => p)
    rw [excMod, excMod, ← integral_const_mul, ← integral_add i₁ i₂]
    refine integral_mono_ae (i₁.add i₂) ((j.integrable.sub j'.integrable).mul_bdd (mw y t.integrable).aestronglyMeasurable (.of_forall fun _ => nb ..)) ?_
    filter_upwards [l, e] with v l e
    have k Y := (excessUpToDepth_le_mul X Y v l.1).trans (mul_le_mul_of_nonneg_left (monotone_excAt X Y v l.2) l.1)
    rw [e]; by_cases m : v ∈ y.Ω I <;> simp [w, m] <;> nlinarith [k (y S), k (y X')]
  intro J' J j' j
  have all i := Layers.fill (fun _ => one i) (fun _ => t i) (by simpa using pos i) mi
    ((t i).regular.mono fun y r => ⟨mw y r.integrable, _, fun _ => b ..⟩) T' j' j
  filter_upwards [eventually_countable_forall.2 all, eventually_countable_forall.2 fun i => (t i).regular, lim, j.regular, j'.regular]
    with y all t lim j j' l
  obtain ⟨f, -, lim⟩ := exists_subseq (fun i => (t i).integrable) (fun i => (t i).nonneg) lim
  have i := j.integrable.sub j'.integrable
  refine ge_of_tendsto' (x := atTop) ?_ fun n => all (f n) l
  refine tendsto_integral_of_dominated_convergence _ (fun n => i.1.mul (mw y (t _).integrable).aestronglyMeasurable) (i.norm.mul_const (1 + M * 1))
    (fun n => .of_forall fun v => norm_mul_le_of_le le_rfl (nb ..)) ?_
  filter_upwards [lim, ae_all_iff.2 fun n => (t (f n)).nonneg] with v lim p
  have k Y := (continuousWithinAt_excessAtDepth X Y v 0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨lim, .of_forall p⟩)
  refine .const_mul _ (show Tendsto _ _ (𝓝 (w y v 0)) from ?_)
  simp only [e]; exact (k _).add (((k _).const_mul _).const_mul _)

end GaussianFoundations.Integers.Minimal
