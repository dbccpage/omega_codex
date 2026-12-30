import Gln.Reciprocity.FontaineMazur.DeRham.Sections.RiemannRoch.PositivePartMean
import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.Chart
import Gln.Reciprocity.FontaineMazur.Cover.SheetGroup
import Gln.Reciprocity.FontaineMazur.Ground.Limit.HarderNarasimhanLattices

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice RealFiltration

namespace FontaineMazurTheory.DeRham

open Cover Cover.Places

variable {Λ : DepthSpace} {W : Bundle Λ} {ι : Type*} {P : PrimeDepths Λ} {s : Finset ι} {a : ι → ℝ}
  {K : Type} [Group K] [SheetGroup K] {law : FrobeniusLaw K} {V : Cover.Places P law}
  {D : ι → Pt K → ℝ} {y : ι → RealFiltration W.Sub} {L L' : Pt K → ℝ}

theorem _root_.FontaineMazurTheory.Cover.IsBump.isProfile (h : IsBump L) : IsProfile L :=
  ⟨h.isDivisor, fun _ pos => ⟨L, L, h, h, le_rfl, le_rfl, by linarith⟩⟩

theorem IsProfile.hasCompactSupport (h : IsProfile L) : HasCompactSupport L := by
  obtain ⟨_, g, -, hg, -, le, -⟩ := h.approx 1 one_pos
  exact hg.hasCompactSupport.mono fun x ne zero => ne (le_antisymm (zero ▸ le x) (h.nonneg x))

theorem IsProfile.right_sheet (h : IsProfile L) (κ : K) : IsProfile (right ⟨0, κ⟩ L) := by
  refine ⟨h.1.right _, fun ε pos => ?_⟩
  obtain ⟨f, g, hf, hg, ge, le, small⟩ := h.approx ε pos
  exact ⟨_, _, hf.right ⟨0, κ⟩, hg.right ⟨0, κ⟩, fun x => by simpa [right] using ge _, fun x => by simpa [right] using le _,
    by simpa using small⟩

namespace Roch

omit [Group K] [SheetGroup K] in
open Classical in
theorem cell_apply (I : Set ℝ) (κ : K) (x : Pt K) : cell I κ x = if x.u ∈ I ∧ x.sheet = κ then 1 else 0 := by
  simp [cell, indicator_apply]

theorem cell_eq_mul (I : Set ℝ) (κ : K) : cell I κ = fun x => I.indicator 1 x.u * ({κ} : Set K).indicator 1 x.sheet := by
  ext x; by_cases h : x.u ∈ I <;> by_cases h' : x.sheet = κ <;> simp [cell_apply, h, h']

theorem isDivisor_cell (u v : ℝ) (κ : K) : IsDivisor (cell (Ico u v) κ) := by
  refine ⟨indicator_nonneg fun _ _ => zero_le_one, ?_⟩
  rw [cell_eq_mul, Pt.integrable_iff]
  exact Integrable.mul_prod ((integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp)))
    ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton κ))

theorem deg_cell [Fintype K] (u v : ℝ) (κ : K) : deg (cell (Ico u v) κ) = max (v - u) 0 / Fintype.card K := by
  rw [cell_eq_mul, deg, Pt.integral_mul, integral_indicator_one measurableSet_Ico,
    integral_indicator_one (measurableSet_singleton κ), SheetGroup.volume_real_singleton]
  simp [div_eq_mul_inv]

theorem exists_bump_between [Finite K] {u v u' v' : ℝ} (hu : u' < u) (hv : v < v') (κ : K) :
    ∃ f, IsBump f ∧ cell (Ico u v) κ ≤ f ∧ f ≤ cell (Ico u' v') κ := by
  have compact : IsCompact {x : Pt K | x.u ∈ Icc u v ∧ x.sheet = κ} :=
    (Pt.isCompact_preimage_u isCompact_Icc).inter_right (isClosed_eq Pt.continuous_sheet continuous_const)
  have isOpen : IsOpen {x : Pt K | x.u ∈ Ioo u' v' ∧ x.sheet = κ} :=
    (isOpen_Ioo.preimage Pt.continuous_u).inter ((isOpen_discrete {κ}).preimage Pt.continuous_sheet)
  obtain ⟨f, one, zero, supp, mem⟩ := exists_continuous_one_zero_of_isCompact compact isOpen.isClosed_compl
    (disjoint_compl_right_iff_subset.2 fun x h => ⟨⟨hu.trans_le h.1.1, h.1.2.trans_lt hv⟩, h.2⟩)
  refine ⟨f, ⟨fun x => (mem x).1, f.continuous, supp⟩, fun x => ?_, fun x => ?_⟩ <;> rw [cell_apply] <;> split_ifs with h
  · exact (one ⟨Ico_subset_Icc_self h.1, h.2⟩).ge
  · exact (mem x).1
  · exact (mem x).2
  · exact (zero fun h' => h ⟨Ioo_subset_Ico_self h'.1, h'.2⟩).le

end Roch

theorem isProfile_cell [Finite K] (u v : ℝ) (κ : K) : IsProfile (cell (Ico u v) κ) := by
  have := Fintype.ofFinite K
  refine ⟨Roch.isDivisor_cell .., fun ε pos => ?_⟩
  obtain ⟨f, hf, low, ge⟩ := Roch.exists_bump_between (show u < u + ε / 4 by linarith) (show v - ε / 4 < v by linarith) κ
  obtain ⟨g, hg, le, high⟩ := Roch.exists_bump_between (show u - ε / 4 < u by linarith) (show v < v + ε / 4 by linarith) κ
  refine ⟨f, g, hf, hg, ge, le, ?_⟩
  grw [hg.isDivisor.deg_mono (Roch.isDivisor_cell ..) high, ← (Roch.isDivisor_cell ..).deg_mono hf.isDivisor low]
  rw [Roch.deg_cell, Roch.deg_cell]
  refine le_trans ?_ (add_le_add le_rfl (div_le_self pos.le (Nat.one_le_cast.2 (Fintype.card_pos (α := K)))))
  rw [← add_div]
  gcongr ?_ / _
  grind

namespace IsProfile

variable [Finite K] (V) (h : IsProfile L)
include h

theorem depthAt_nonneg (x : Pt K) : 0 ≤ V.depthAt L x :=
  finsum_nonneg fun p => (V.chart p).nonneg .of_finite (weight_nonneg h.nonneg x p)

theorem depthAt_mono (h' : IsProfile L') (le : L ≤ L') (x : Pt K) : V.depthAt L x ≤ V.depthAt L' x := by
  obtain ⟨N, a, b⟩ := ((V.eventually_depthAt_eq h.hasCompactSupport x).and (V.eventually_depthAt_eq h'.hasCompactSupport x)).exists
  rw [a, b]
  exact Finset.sum_le_sum fun p _ => (V.chart p).mono .of_finite .of_finite fun g =>
    mul_le_mul_of_nonneg_left (le _) (Pt.frequency_pos₂ _).le

theorem depthAt_inf_eq_zero (h' : IsProfile L') (zero : ∀ x, L x = 0 ∨ L' x = 0) (x : Pt K) :
    V.depthAt L x ⊓ V.depthAt L' x = 0 := by
  obtain ⟨N, a, b⟩ := ((V.eventually_depthAt_eq h.hasCompactSupport x).and (V.eventually_depthAt_eq h'.hasCompactSupport x)).exists
  have n := weight_nonneg h.nonneg x
  have n' := weight_nonneg h'.nonneg x
  rw [b]
  refine Depth.inf_sum_eq_zero (h.depthAt_nonneg V x) fun p hp => ?_
  rw [inf_comm, a]
  refine Depth.inf_sum_eq_zero ((V.chart p).nonneg .of_finite (n' p)) fun q hq => ?_
  obtain rfl | ne := eq_or_ne p q
  · refine (V.chart p).inf_eq_zero .of_finite .of_finite (funext fun g => le_antisymm ?_ (le_min (n' p g) (n p g)))
    rcases zero ((Pt.frob p g)⁻¹ * x) with e | e <;> simp [weight, e]
  · exact Depth.inf_eq_zero_of_le ((V.apart_chart (f := fun p => weight L x p + weight L' x p)
      (fun p _ => .of_finite) fun p _ => add_nonneg (n p) (n' p)).disjoint p hp q hq ne)
      ((V.chart p).nonneg .of_finite (n' p)) ((V.chart q).nonneg .of_finite (n q))
      ((V.chart p).mono .of_finite .of_finite (le_add_of_nonneg_left (n p)))
      ((V.chart q).mono .of_finite .of_finite (le_add_of_nonneg_right (n' q)))

theorem lim_farDepth (X : Scales ℕ) [law.Along X] :
    (X.farDepthLimit Λ).Lim (fun n => V.depthAt L (X.point n)) (X.farDepth V L) := by
  obtain ⟨δ, lim⟩ : ∃ δ, (X.farDepthLimit Λ).Lim (fun n => V.depthAt L (X.point n)) δ := by
    obtain ⟨_, g, -, hg, -, le, -⟩ := h.approx 1 one_pos
    refine (X.farDepthLimit Λ).exists_lim ((X.lim_farDepth V hg.2 hg.3).norm_le.mono fun n => le_trans ?_)
    rw [norm_eq_size (h.depthAt_nonneg V _), norm_eq_size (V.depthAt_nonneg hg _)]
    exact size_mono (h.depthAt_mono V hg.isProfile le _)
  suffices δ = X.farDepth V L from this ▸ lim
  refine inf_eq_sup.1 (Depth.eq_of_le_of_size_le inf_le_sup (le_of_forall_pos_le_add fun ε pos => ?_))
  obtain ⟨f, g, hf, hg, ge, le, small⟩ := h.approx ε pos
  have low := size_mono (le_inf ((X.lim_farDepth V hf.2 hf.3).le lim (.of_forall fun _ => hf.isProfile.depthAt_mono V h ge _))
    (X.farDepth_mono V hf.integrable h.integrable ge))
  have high := size_mono (sup_le (lim.le (X.lim_farDepth V hg.2 hg.3) (.of_forall fun _ => h.depthAt_mono V hg.isProfile le _))
    (X.farDepth_mono V h.integrable hg.integrable le))
  linarith [X.size_farDepth V hf.integrable, X.size_farDepth V hg.integrable]

end IsProfile

theorem Roch.dataLat_eq_meet {δ : ι → Λ} {R : ℝ} (apart : Depth.Apart s δ) (bd : ∀ i ∈ s, (y i).IsBounded R)
    (le : ∀ i ∈ s, y i ≤ 0) : dataLat s δ y = Fibres.meet s fun i => filtLat (δ i) (y i) :=
  eq_of_forall_le_iff fun _ => by rw [le_dataLat_iff apart bd le, Fibres.le_meet_iff]

theorem Roch.isBounded_marks (m : IsMarked s D y a) : ∀ i ∈ s, (y i).IsBounded (∑ i ∈ s, a i) := fun i hi =>
  (Fibres.isBounded_of_le (m.nonneg i hi) (m.mem i hi).1 (m.mem i hi).2).mono (Finset.single_le_sum m.nonneg hi)

namespace IsMarked

variable [Finite K]

variable (V) in
theorem apart_depthAt (m : IsMarked s D y a) (profile : ∀ i ∈ s, IsProfile (D i)) (x : Pt K) :
    Depth.Apart s fun i => V.depthAt (D i) x :=
  ⟨fun i hi => (profile i hi).depthAt_nonneg V x, fun i hi j hj ne =>
    (profile i hi).depthAt_inf_eq_zero V (profile j hj) (m.apart i hi j hj ne) x⟩

variable [IsSpace W]

theorem filtLim_etaAt (m : IsMarked s D y a) (profile : ∀ i ∈ s, IsProfile (D i)) (X : Scales ℕ) [X.IsFar]
    [law.Along X] : (X.farLimit W).FiltLim (fun n => etaAt V s D y (X.point n)) (farLat X V s D y).hn := by
  have apart n := m.apart_depthAt V profile (X.point n)
  have bd := Roch.isBounded_marks m
  have lim i hi := (profile i hi).lim_farDepth V X
  have old i := (X.farLimit W).filtLim_filtrationInLimit (y i)
  have le : ∀ i ∈ s, y i ≤ 0 := fun i hi => (m.mem i hi).2.trans const_zero.le
  have far : Depth.Apart s fun i => X.farDepth V (D i) := ⟨fun i hi => X.farDepth_nonneg V (m.divisor i hi),
    fun i hi j hj ne => (((lim i hi).inf (lim j hj)).congr (.of_forall fun n => (apart n).disjoint i hi j hj ne)).unique .zero⟩
  have : (X.farLimit W).LatLim (fun n => dataLat s (fun i => V.depthAt (D i) (X.point n)) y) (farLat X V s D y) := by
    rw [farLat, Roch.dataLat_eq_meet far (fun i hi => (old i).isBounded (.of_forall fun _ => bd i hi)) fun i hi c => by
      rw [← (X.farLimit W).filtrationInLimit_zero]
      exact OrderHomClass.mono (X.farLimit W).old (le i hi c)]
    simp only [Roch.dataLat_eq_meet (apart _) bd le]
    have each i hi := (old i).filtLat (lim i hi) (.of_forall fun n => (apart n).nonneg i hi) (.of_forall fun _ => bd i hi)
    clear * - each
    induction s using Finset.cons_induction with
    | empty => exact (X.farLimit W).lat_o
    | cons i s _ ih => simpa only [Fibres.meet_cons] using (each i (by simp)).inf (ih fun j hj => each j (by simp [hj]))
  simpa only [harderNarasimhan_dataLat_eq_barycentre (apart _) bd, etaAt, X.frequency_point] using this.hn ((Scales.DepthLimit.Lim.sum s lim).smul _)
    (.of_forall fun n => boundedBy_dataLat (apart n) bd (Finset.sum_nonneg m.nonneg))

theorem meanAbove_sub_le {y' : ι → RealFiltration W.Sub} {a' : ι → ℝ} (m : IsMarked s D y a)
    (m' : IsMarked s D y' a') (profile : ∀ i ∈ s, IsProfile (D i)) (x : Pt K) (c : ℝ) :
    x.freq * (meanAbove (etaAt V s D y x) c - meanAbove (etaAt V s D y' x) c) ≤
      ∑ i ∈ s, ((filtLat (V.depthAt (D i) x) (y i)).vol ((etaAt V s D y x).step c) -
        (filtLat (V.depthAt (D i) x) (y' i)).vol ((etaAt V s D y x).step c)) :=
  meanAbove_barycentre_sub_le (m.apart_depthAt V profile x) (Roch.isBounded_marks m) (Roch.isBounded_marks m') x.frequency_pos₂ rfl rfl c

end IsMarked

end FontaineMazurTheory.DeRham
