import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.CellClass.VanishingOrders
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.CellClass.VolumeLowerBound
import Gln.GaussianModel.SteinbergRankThree.Surface.Uniqueness.WidthAdditivity
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.WideVolume

noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Stars Filter Topology Finset Hodge Hodge.Variety
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) {ι : Type} [Fintype ι]
  {T : Frame Ω G P} {ζ α B : Profile G} {K : Ω.Sub Unit} {x : P} {ε W : ℝ}

def CellLeaf (x : P) (ζ : Profile G) (X : Sys Ω) (w t p : ℝ) : Prop := ∃ (T : Frame Ω G P) (K : _) (α χ B : Profile G), T ∈ v.frames ∧ v.const K ∧ α ≠ 0 ∧
  α.Inside χ ∧ S.Fits T χ ∧ S.bound * χ.peak ≤ p ∧ 0 ≤ t ∧ Margin χ (t • ζ) B ∧ K ≤ T.K x B ∧ exc K (T.K v.pt α) = T.unit * α.area ∧
    T.width = w ∧ sys K (T.K v.pt α) = X

theorem thin_leaf {t p : ℝ} (m : T ∈ v.frames) (n : 0 ≤ t) (i : (t • ζ).Inside B) (e : 0 < p) : ∀ᶠ α in thin G, ∀ x K, v.const K → K ≤ T.K x B →
    exc K (T.K v.pt α) = T.unit * α.area → v.CellLeaf x ζ (sys K (T.K v.pt α)) T.width t p := by
  filter_upwards [thin_ne_zero, thin_room ((S.thin_fits (v.subset m)).and (i.margin_left.and
    ((tendsto_peak_thin.const_mul S.bound).eventually_le_const (u := p) (by simpa)))) one_pos] with α z ⟨χ, ⟨f, b, l⟩, j, _⟩ x K k le r
  exact ⟨T, K, α, χ, B, m, k, z, j, f, l, n, b, le, r, rfl, rfl⟩

variable {v} [IsRich Ω] {X : ι → Sys Ω} {w t p : ι → ℝ}

theorem hull_leaves_le (h : ∀ i, v.CellLeaf x ζ (X i) (w i) (t i) (p i)) (m : T ∈ v.frames) (wide : ∑ i, p i ≤ T.width) (c : S.Fits T ((∑ i, t i) • ζ))
    (e : 0 < ε) : ∀ᶠ β : Profile G in thin G, ∀ Λ ≥ 0,
      β.area * (v.pad T β * ∏ i, X i).hull v.const Λ ≤ (T.width + ∑ i, (w i + p i)) ^ 2 - (∑ i, t i) ^ 2 * ζ.area + ε := by
  choose L K φ χ B l k z ins f pk t0 b le r width eq using h
  obtain rfl := funext eq
  obtain rfl := funext width
  have j := jets_pos L z
  generalize hM : (T.width + ∑ i, ((L i).width + p i)) ^ 2 - (∑ i, t i) ^ 2 * ζ.area = M
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (mul_pos e j) |M|
  obtain ⟨α, a, a', near⟩ : ∃ α : ι → Profile G, (∀ i, (φ i).Inside (α i)) ∧ (∀ i, α i ≤ χ i) ∧ Stars.jets L α - Stars.jets L φ ≤ δ := by
    obtain ⟨γ, α, g, a, n⟩ := exists_margins L φ d
    refine ⟨fun i => α i ⊓ χ i, fun i => ?_, fun _ => inf_le_right,
      (sub_le_sub (Stars.jets_mono L fun _ => inf_le_left) (Stars.jets_mono L fun i => (g i).le)).trans n⟩
    obtain ⟨⟨s, s0, a⟩, u, u0, b⟩ := And.intro (inside_iff.1 (a i)) (inside_iff.1 (ins i))
    exact inside_iff.2 ⟨_, lt_min s0 u0, fun g p => le_min (by grw [min_le_left, a g p]) (by grw [min_le_right, b g p])⟩
  have pk i : S.bound * (α i).peak ≤ p i := (mul_le_mul_of_nonneg_left (peak_mono (a' i)) S.bound_pos.le).trans (pk i)
  have s0 : 0 ≤ ∑ i, t i := sum_nonneg fun i _ => t0 i
  have sum : ∑ i, t i • ζ = (∑ i, t i) • ζ := by ext; simp [t0, s0, sum_mul]
  filter_upwards [eventually_all.2 fun i => (a i).inGraphs, S.thin_fits c.mem, thin_ne_zero] with β g fit β0 Λ n
  have h := v.rawHull_cells_le m l (fun i => (f i).mono (a' i)) ((mul_sum ..).trans_le ((sum_le_sum fun i _ => pk i).trans wide)) (sum ▸ c)
    (fun i => margin_mono (b i) (a' i) le_rfl le_rfl) le g n
  have rank : (∏ i, sys (K i) ((L i).K v.pt (φ i))).rank = Stars.jets L φ :=
    (map_prod (⟨⟨Sys.rank, Sys.rank_one⟩, Sys.rank_mul⟩ : Sys Ω →* ℝ) ..).trans (prod_congr rfl fun i _ => (Sys.rank_sys ..).trans (r i))
  have := T.unit_pos; have := area_pos.2 β0; have := jets_nonneg L α
  have l : (T.width + ∑ i, ((L i).width + S.bound * (α i).peak)) ^ 2 - (∑ i, t i • ζ).area ≤ M := by
    rw [← hM, sum, area_smul, max_eq_left s0]
    gcongr with i
    exacts [add_nonneg T.width_pos.le (sum_nonneg fun i _ => add_nonneg (L i).width_pos.le (mul_nonneg S.bound_pos.le (peak_nonneg _))), pk i]
  have o := mul_le_mul (le_abs_self M) near (sub_nonneg.2 (Stars.jets_mono L fun i => (a i).le)) (abs_nonneg _)
  grw [Sys.hull_eq_div, Sys.rank_mul, rank, v.rank_pad fit, h, l]
  linear_combination (norm := (apply le_of_eq; field)) (o + small.le) / Stars.jets L φ

variable [v.Pointed]

theorem CellLeaf.finite {X w t p} (h : v.CellLeaf x ζ X w t p) : v.variety.Finite X := by
  obtain ⟨T, K, α, χ, B, m, k, z, j, f, -, -, -, le, r, -, rfl⟩ := h
  exact finite_generating m (f.mono j.le) z k (le.trans (T.K_le ..)) r

theorem volume_leaves_le (h : ∀ i, v.CellLeaf x ζ (X i) (w i) (t i) (p i)) (s : tsupport ζ ⊆ S.nhd) (pos : 0 < W) (wide : ∑ i, p i ≤ W)
    (fit : S.bound * ((∑ i, t i) * ζ.peak) ≤ W) : (W • v.H + ∑ i, v.variety.cls (X i)) ⬝ (W • v.H + ∑ i, v.variety.cls (X i)) ≤
      (W + ∑ i, (w i + p i)) ^ 2 - (∑ i, t i) ^ 2 * ζ.area := by
  have s0 : 0 ≤ ∑ i, t i := sum_nonneg fun i _ => by obtain ⟨_, _, _, _, _, h⟩ := h i; tauto
  rw [← cls_prod fun i _ => (h i).finite]
  have nef := (v.tower.nef_H.smul pos.le).add (nef_cls (∏ i, X i))
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨m, vol, m0⟩ := ((frequently_hull_pad (V := v.variety) (v.tower.toPolarised_eq ▸ v.isAdditive v.tower.small) v.tower.H_dot_H
    (fun _ => v.tower.tendsto_pads) (.prod (s := univ) fun i _ => (h i).finite) pos (nef.dot_nonneg nef) (half_pos e)).and_eventually (eventually_gt_atTop 0)).exists
  obtain ⟨T, mem, width⟩ := v.exists_frame (w := W * m) (by positivity)
  have sum (f : ι → ℝ) : ∑ j : Fin m × ι, f j.2 = m * ∑ i, f i := by simp [Fintype.sum_prod_type]
  replace vol := v.tower.eventually_pads.1 vol T mem width
  rw [Level.thin_bot] at vol
  obtain ⟨β, hi, vol⟩ := ((hull_leaves_le (ε := m ^ 2 * (ε / 2)) (fun j : Fin m × ι => h j.2) mem (by rw [sum, width, mul_comm]; gcongr)
    ⟨v.subset mem, (tsupport_smul_subset ..).trans s, by
      rw [sum, width, peak_smul, max_eq_left (by positivity)]; linear_combination (m : ℝ) * fit⟩ (by positivity)).and vol).exists
  replace vol := (abs_le.1 vol).1
  have n := nef.dot_nonneg nef
  simp only [Fintype.prod_prod_type, prod_const, card_fin, sum t, sum fun i => w i + p i, width] at hi
  rw [min_self, le_sub_iff_add_le, one_div_mul_eq_div, div_div_eq_mul_div, le_div_iff₀ (by positivity), Stage.variety_const] at vol
  exact le_of_mul_le_mul_right (by linarith [hi _ (mul_nonneg (div_nonneg (sq_nonneg (m : ℝ)) β.area_nonneg) n)]) (by positivity : (0 : ℝ) < m ^ 2)

end SteinbergRankThree.Surface.Var
