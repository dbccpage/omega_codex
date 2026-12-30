import Gln.Reciprocity.FontaineMazur.Ground.Limit.Filtration
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.BoundedLatticeVolumes
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Basic
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Height
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.AbstractPairings

noncomputable section

open Set Filter Topology MeasureTheory MetricLattice CompleteMetricLattice RealFiltration
open scoped NNReal ENNReal RealInnerProductSpace CatZeroCone

namespace FontaineMazurTheory.Scales.BundleLimit

variable {ι : Type} {c : Scales ι} {Λ : ι → DepthSpace} {Λ' : DepthSpace} {D : c.DepthLimit Λ Λ'}
  {E : ∀ i, Bundle (Λ i)} {E' : Bundle Λ'} {A : c.BundleLimit D E E'}
  {x y : ∀ i, RealFiltration (E i).Sub} {x' y' : RealFiltration E'.Sub} {a r r' R : ℝ}
  {δ : ∀ i, Λ i} {δ' : Λ'}

theorem HasFiltLim.of_htLE (sq : c.UniformSq x) (h : ∀ᶠ i in c.filter, HtLE (x i) (a * c.factor i)) :
    A.HasFiltLim x := .of_between sq fun s t lt => by
  obtain ⟨u, hu⟩ := skolem.1 (h.mono fun i h => h.exists_step lt)
  exact ⟨fun i => (x i).step (u i),
    .of_degGE (a := -(a / (t - s))) (hu.mono fun i h => ⟨h.2.1, le_of_eq_of_le (by ring) h.2.2⟩),
    hu.mono fun i h => ⟨antitone_step _ h.1.2.le, antitone_step _ h.1.1.le⟩⟩

theorem SubLim.height_le {S S'} (h : A.SubLim S S') {g : ℝ≥0∞}
    (lim : Tendsto (fun i => (S i).height / .ofReal (c.factor i)) c.filter (𝓝 g)) : S'.height ≤ g := by
  refine le_of_forall_gt fun b lt => ?_
  obtain ⟨t, ht, h₁, h₂⟩ := ENNReal.lt_iff_exists_real_btwn.1 lt
  refine lt_of_le_of_lt ((Bundle.Sub.height_le_iff ht).2 (h.degGE ?_)) h₂
  filter_upwards [lim.eventually_le_const h₁] with i le
  rw [neg_mul, ← Bundle.Sub.height_le_iff (mul_nonneg ht (c.factor_pos i).le), ENNReal.ofReal_mul ht]
  exact (ENNReal.div_le_iff (by simpa using c.factor_pos i) ENNReal.ofReal_ne_top).1 le

private theorem htLE_of_grid (h : A.FiltLim x x') {η : ℝ} (le : ∀ᶠ i in c.filter,
    (∀ t, (x i).step (⌈t / η⌉ * η) = (x i).step t) ∧ HtLE (x i) (a * c.factor i)) : HtLE x' a := by
  have nonneg : 0 ≤ a :=
    have ⟨i, h⟩ := le.exists; nonneg_of_mul_nonneg_left h.2.nonneg (c.factor_pos i)
  have closed : IsClosed {G : ℤ → ℝ≥0∞ | ∫⁻ t : ℝ, G ⌈t / η⌉ ≤ .ofReal a} :=
    IsSeqClosed.isClosed fun u G mem lim => calc
      ∫⁻ t : ℝ, G ⌈t / η⌉ = ∫⁻ t : ℝ, liminf (fun n => u n ⌈t / η⌉) atTop :=
        lintegral_congr fun t => (tendsto_pi_nhds.1 lim _).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ t : ℝ, u n ⌈t / η⌉) atTop := lintegral_liminf_le fun n => by fun_prop
      _ ≤ .ofReal a := liminf_le_of_frequently_le' (.of_forall mem)
  let g (i) (k : ℤ) := ((x i).step (k * η)).height / .ofReal (c.factor i)
  have : ∀ᶠ i in c.filter, ∫⁻ t : ℝ, g i ⌈t / η⌉ ≤ .ofReal a := le.mono fun i h => by
    simp only [g, h.1]
    simp only [div_eq_mul_inv, lintegral_mul_const _ (measurable_height_step _)]
    exact ENNReal.div_le_of_le_mul (h.2.le.trans (ENNReal.ofReal_mul nonneg).le)
  obtain ⟨G, mem, lim⟩ := closed.isCompact.ultrafilter_le_nhds (c.filter.map g) (le_principal_iff.2 this)
  refine ⟨nonneg, (lintegral_mono_ae (h.1.ae.mono fun t k => k.height_le ?_)).trans mem⟩
  exact (tendsto_pi_nhds.1 (show Tendsto g c.filter (𝓝 G) from lim) _).congr'
    (le.mono fun i h => by simp only [g, h.1])

section Neutral

variable [∀ i, (E i).IsNeutral]

variable (A) in
theorem exists_filtLim_htLE (sq : c.UniformSq x) (lt : r < r')
    (near : ∀ᶠ i in c.filter, ∃ y, dist (x i) y ≤ r ∧ HtLE y (a * c.factor i)) :
    ∃ y y', A.FiltLim y y' ∧ HtLE y' a ∧ ∀ᶠ i in c.filter, dist (x i) (y i) ≤ r' := by
  have pos := half_pos (sub_pos.2 lt)
  obtain ⟨R, hR⟩ := sq _ pos
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt pos √E'.dim
  obtain ⟨n, hn⟩ := exists_nat_ge (R / η)
  have : ∀ᶠ i in c.filter, ∃ z : RealFiltration (E i).Sub, z.IsBounded (n * η) ∧ dist (x i) z ≤ r' ∧
      (∀ t, z.step (⌈t / η⌉ * η) = z.step t) ∧ HtLE z (a * c.factor i) := by
    filter_upwards [near, hR, (A.tendsto_dim.sqrt.mul_const η).eventually_le_const small]
      with i ⟨y, near, ht⟩ hR small
    obtain ⟨z, close, bd, -, grid, -, -, ht⟩ :=
      (ht.truncate R).exists_round hη ((y.isBounded_truncate R).mono ((div_le_iff₀ hη).1 hn))
    have h₁ : dist ((x i).truncate R) (y.truncate R) ≤ _ := IsSortingLattice.dist_sup_le ..
    have h₂ := IsSortingLattice.dist_inf_le (x i) y (const R) (const R)
    have h₃ : _ ≤ η * √(E i).dim := close.dist_le hη.le
    rw [dist_self] at h₁ h₂
    exact ⟨z, bd, by linarith [dist_triangle4 (x i) ((x i).truncate R) (y.truncate R) z], grid, ht⟩
  obtain ⟨z, hz⟩ := skolem.1 this
  obtain ⟨z', lim⟩ : A.HasFiltLim z :=
    .of_htLE (.of_isBounded (hz.mono fun _ h => h.1)) (hz.mono fun _ h => h.2.2.2)
  exact ⟨z, z', lim, htLE_of_grid lim (hz.mono fun _ h => h.2.2), hz.mono fun _ h => h.2.1⟩

theorem HasFiltLim.of_approx_htLE (sq : c.UniformSq x)
    (near : ∀ ε > (0 : ℝ), ∃ a : ℝ, ∀ᶠ i in c.filter, ∃ y, dist (x i) y ≤ ε ∧ HtLE y (a * c.factor i)) :
    A.HasFiltLim x := .of_approx fun _ pos =>
  have ⟨_, near⟩ := near _ (half_pos pos)
  have ⟨y, _, lim, _, near⟩ := A.exists_filtLim_htLE sq (half_lt_self pos) near
  ⟨y, lim.hasFiltLim, near⟩

namespace FiltLim

theorem exists_htLE_near (h : A.FiltLim x x') (lt : r < r')
    (near : ∀ᶠ i in c.filter, ∃ y, dist (x i) y ≤ r ∧ HtLE y (a * c.factor i)) :
    ∃ y', dist x' y' ≤ r' ∧ HtLE y' a :=
  have ⟨_, y', lim, ht, near⟩ := A.exists_filtLim_htLE h.2 lt near
  ⟨y', h.dist_le lim near, ht⟩

theorem htLE_of_approx (h : A.FiltLim x x')
    (near : ∀ ε > (0 : ℝ), ∀ᶠ i in c.filter, ∃ y, dist (x i) y ≤ ε ∧ HtLE y ((a + ε) * c.factor i)) :
    HtLE x' a := .of_approx fun ε pos =>
  have ⟨y', near, ht⟩ := h.exists_htLE_near (half_lt_self pos) (near _ (half_pos pos))
  ⟨y', by rwa [dist_comm], ht.mono (by linarith)⟩

theorem htLE_of_tendsto (h : A.FiltLim x x') {b : ι → ℝ} (le : ∀ᶠ i in c.filter, HtLE (x i) (b i))
    (lim : Tendsto (fun i => b i / c.factor i) c.filter (𝓝 a)) : HtLE x' a :=
  h.htLE_of_approx fun ε pos => by
    filter_upwards [le, eventually_le_of_tendsto_div lim (lt_add_of_pos_right a pos)] with i h₁ h₂
    exact ⟨x i, by simpa using pos.le, h₁.mono h₂⟩

protected theorem htLE (h : A.FiltLim x x') (le : ∀ᶠ i in c.filter, HtLE (x i) (a * c.factor i)) :
    HtLE x' a := h.htLE_of_tendsto le (c.tendsto_mul_div a)

protected theorem htLE_zero (h : A.FiltLim x x') (le : ∀ᶠ i in c.filter, HtLE (x i) 0) : HtLE x' 0 :=
  h.htLE (by simpa only [zero_mul])

end FiltLim

end Neutral

namespace FiltLim

theorem tendsto_of_truncate (h : A.FiltLim x x') {F : ∀ i, RealFiltration (E i).Sub → ℝ}
    {F' : RealFiltration E'.Sub → ℝ} {C : ι → ℝ} {C' : ℝ} (hC : Tendsto C c.filter (𝓝 C'))
    (lip : ∀ᶠ i in c.filter, ∀ u, |F i (x i) - F i u| ≤ C i * dist (x i) u) (cont : ContinuousAt F' x')
    (lim : ∀ R, Tendsto (fun i => F i ((x i).truncate R)) c.filter (𝓝 (F' (x'.truncate R)))) :
    Tendsto (fun i => F i (x i)) c.filter (𝓝 (F' x')) := Metric.tendsto_nhds.2 fun ε pos => by
  have : Tendsto (fun R => C' * dist x' (x'.truncate R) + dist (F' (x'.truncate R)) (F' x')) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := x')).dist x'.tendsto_truncate).const_mul C').add
      ((cont.tendsto.comp x'.tendsto_truncate).dist (tendsto_const_nhds (x := F' x')))
  obtain ⟨R, lt⟩ := (this.eventually_lt_const pos).exists
  filter_upwards [lip, ((hC.mul (h.tendsto_dist (h.truncate R))).add
    ((lim R).dist tendsto_const_nhds)).eventually_lt_const lt] with i lip lt
  exact (dist_triangle _ (F i ((x i).truncate R)) _).trans_lt ((add_le_add (lip _) le_rfl).trans_lt lt)

theorem tendsto_lovasz_vol (h : A.FiltLim x x') {Y Y'} (hY : A.LatLim Y Y') (k : D.Lim δ δ')
    (bd : ∀ᶠ i in c.filter, (Y i).BoundedBy (δ i)) :
    Tendsto (fun i => (x i).lovasz (Y i).vol / c.factor i) c.filter (𝓝 (x'.lovasz Y'.vol)) := by
  obtain ⟨_, lip⟩ := Y'.exists_lipschitzWith_vol
  refine h.tendsto_of_truncate (F := fun i u => u.lovasz (Y i).vol / c.factor i)
    (k.tendsto_size.mul A.tendsto_dim.sqrt) (bd.mono fun i bd u => ?_)
    (Pairing.continuous_lovasz lip).continuousAt fun R => ?_
  · have pos := c.factor_pos i
    have lip : LipschitzWith ⟨_, size_nonneg bd.nonneg⟩ (Y i).vol := .of_dist_le_mul bd.abs_vol_sub_le
    have : _ ≤ size (δ i) * (√(E i).dim * _) := (Pairing.abs_lovasz_sub_le (x i) u lip).trans
      (mul_le_mul_of_nonneg_left (Pairing.relVal_add_relVal_le_dist ..) (size_nonneg bd.nonneg))
    rw [← sub_div, abs_div, abs_of_pos pos]
    exact (div_le_div_of_nonneg_right this pos.le).trans_eq (by ring)
  · simp only [div_eq_inv_mul, ← lovasz_const_mul]
    refine (h.1.truncate R).tendsto_lovasz (.of_forall fun _ => isBounded_truncate ..) (C := size δ' + 1) ?_
      fun S S' hS => by simpa only [div_eq_inv_mul] using hS.tendsto_vol hY
    filter_upwards [bd, eventually_le_of_tendsto_div k.tendsto_size (lt_add_one _)] with i bd le S T hST
    have pos := c.factor_pos i
    have := (le_abs_self _).trans ((bd.abs_vol_sub_le S T).trans (mul_le_mul_of_nonneg_right le dist_nonneg))
    rw [dist_of_le hST] at this
    dsimp only; field_simp; linarith

protected theorem filtLat (h : A.FiltLim x x') (k : D.Lim δ δ') (nonneg : ∀ᶠ i in c.filter, 0 ≤ δ i)
    (bd : ∀ᶠ i in c.filter, (x i).IsBounded R) :
    A.LatLim (fun i => filtLat (δ i) (x i)) (filtLat δ' x') := by
  have both := nonneg.and bd
  obtain ⟨Y', lim⟩ := A.lat_exists_lim (k.smul |R|)
    (both.mono fun i h => boundedBy_filtLat h.1 (h.2.mono (le_abs_self R)) (abs_nonneg R))
  suffices filtLat δ' x' = Y' from this ▸ lim
  have pos := k.nonneg nonneg
  refine eq_of_le_of_val_le ((filtLat_le_iff pos (h.isBounded bd)).2 fun a => ?_) ?_
  · have closed : IsClosed {b : ℝ | (x'.step a).cut (b • δ' +ᵥ E'.o) Y' ≤ Y'} :=
      isClosed_le (by fun_prop) continuous_const
    refine closure_minimal (s := Iio a) (fun b (lt : b < a) => ?_) closed (by simp)
    obtain ⟨t, ⟨h₁, h₂⟩, step⟩ := h.1.exists_step lt
    refine le_trans ?_ ((step.cut (A.lat_o.vadd (k.smul t)) lim).le lim
      (both.mono fun i h => (filtLat_le_iff h.1 h.2).1 le_rfl t))
    exact Bundle.Sub.cut_mono (x'.antitone_step h₂.le)
      (Bundle.Lat.vadd_le_vadd (smul_le_smul_of_nonneg_right h₁.le pos) le_rfl) le_rfl
  · rw [val_filtLat pos (h.isBounded bd)]
    exact le_of_tendsto_of_tendsto lim.tendsto_val (k.tendsto_size.mul h.tendsto_mean)
      (both.mono fun i h => by simp only [val_filtLat h.1 h.2, mul_div_right_comm, le_refl])

variable (hy : A.FiltLim y y') (hx : A.FiltLim x x') (k : D.Lim δ δ') (nonneg : ∀ᶠ i in c.filter, 0 ≤ δ i)
include hy hx k nonneg

theorem tendsto_pairing :
    Tendsto (fun i => pairing (δ i) (y i) (x i) / c.factor i) c.filter (𝓝 (pairing δ' y' x')) := by
  have pos := k.nonneg nonneg
  refine hx.tendsto_of_truncate (F := fun i u => pairing (δ i) (y i) u / c.factor i) (F' := pairing δ' y')
    (k.tendsto_size.mul hy.tendsto_norm) (nonneg.mono fun i h u => ?_)
    (tendsto_const_nhds.pairing tendsto_id pos) fun R => ?_
  · rw [← sub_div, abs_div, abs_of_pos (c.factor_pos i)]
    exact (div_le_div_of_nonneg_right (abs_pairing_sub_le h ..) (c.factor_pos i).le).trans_eq
      (by rw [dist_self]; ring)
  · rw [pairing_eq_lovasz_vol pos (x'.isBounded_truncate R)]
    exact (hy.tendsto_lovasz_vol ((hx.truncate R).filtLat k nonneg (.of_forall fun _ => isBounded_truncate ..))
      (k.smul R) (nonneg.mono fun i h => boundedBy_filtLat h (isBounded_truncate ..) R.2)).congr'
      (nonneg.mono fun i h => by simp only [pairing_eq_lovasz_vol h ((x i).isBounded_truncate R)])

theorem tendsto_defect :
    Tendsto (fun i => defect (δ i) (y i) (x i) / c.factor i) c.filter (𝓝 (defect δ' y' x')) :=
  ((k.tendsto_size.mul (((hy.tendsto_norm.pow 2).add (hx.tendsto_norm.pow 2)).div_const 2)).sub
    (hy.tendsto_pairing hx k nonneg)).congr fun i => by rw [defect]; ring

theorem pairing_eq (eq : ∀ᶠ i in c.filter, pairing (δ i) (y i) (x i) = a * c.factor i) :
    pairing δ' y' x' = a := eq_of_tendsto_div (hy.tendsto_pairing hx k nonneg) eq

theorem defect_le (le : ∀ᶠ i in c.filter, defect (δ i) (y i) (x i) ≤ a * c.factor i) :
    defect δ' y' x' ≤ a := le_of_tendsto_div (hy.tendsto_defect hx k nonneg) le

protected theorem congruentMod (h : ∀ᶠ i in c.filter, CongruentMod (δ i) (y i) (x i)) :
    CongruentMod δ' y' x' := (congruentMod_iff_defect (k.nonneg nonneg)).2 <| hy.defect_le hx k nonneg <|
  (nonneg.and h).mono fun i h => by rw [zero_mul]; exact (congruentMod_iff_defect h.1).1 h.2

end FiltLim

end FontaineMazurTheory.Scales.BundleLimit
