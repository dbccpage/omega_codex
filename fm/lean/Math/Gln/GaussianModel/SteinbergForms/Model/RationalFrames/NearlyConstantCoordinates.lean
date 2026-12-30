import Gln.GaussianModel.SteinbergForms.Model.ChowTheorem.Defs
import Gln.GaussianModel.SteinbergForms.Frames.Shadows.Margins
import Gln.GaussianModel.SteinbergForms.Frames.NarrowSystems.LayerFiltration
import Gln.GaussianModel.SteinbergForms.Frames.PolynomialRates.HolderFunctions
import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.Balls.RealRepresentation

namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {v : S.Var}
  {T : Frame Ω G P} {Y B : Ω.Sub Unit} {ε θ η w : ℝ} {t : Width} {V : Set G}

variable (v) in
theorem exists_le_excess_thin_cell : ∃ K ≥ 0, ∃ C ≥ 1, ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∃ V ∈ 𝓝 (1 : G), ∀ T ∈ v.frames, ∀ ψ : Cell G, ψ.supp ⊆ V → ψ.peak ≤ (δ / C) • T.width →
    S.Fits T ψ ∧ ∀ Y ≤ T.space, v.const Y → (1 - 8 * G.m * δ - K * (exc T.space Y / rk T.space)) * (T.unit * ψ.area) ≤ exc Y (T.K v.pt ψ) := by
  have := SteinbergRankThree.plateau_neBot (G := G) one_pos
  obtain ⟨f, one, vol, e⟩ := (SteinbergRankThree.plateau_bounds.and ((plateau_slopes one_pos).and (eventually_plateau.1 (S.plateau_isCell Width.pos_one)))).exists
  rw [one_scale] at e
  have := e.pos
  obtain ⟨d, d0, w, grid⟩ := S.grids e.1
  obtain ⟨C, wide, big⟩ := exists_ge_ge w S.bound
  have C0 := S.bound_pos.trans_le big
  refine ⟨(d * (cube f).area)⁻¹, by positivity, C, S.one_le_bound.trans big, fun δ ⟨p, l⟩ => ?_⟩
  obtain ⟨V, n, margin⟩ := (cube f).exists_margin_lower p
  refine ⟨_, inter_mem n (inter_mem S.nhd_mem (inv_mem_nhds_one _ S.nhd_mem)), fun T m ψ s low => ?_⟩
  obtain ⟨t, q, width⟩ : ∃ t : Width, t.Pos ∧ T.width = C • t := ⟨_, T.width_pos.smul (inv_pos.2 C0), (smul_inv_smul₀ C0.ne' _).symm⟩
  rw [width, _root_.smul_smul, div_mul_cancel₀ _ C0.ne'] at low
  have fits {ψ : Cell G} (s : ψ.supp ⊆ S.nhd) (l : ψ.peak ≤ t) : S.Fits T ψ := ⟨v.subset m, s, width ▸ smul_le_smul big l S.bound_pos.le q.le⟩
  have fψ := fits (fun _ m => (s m).2.1) (low.trans fun i => mul_le_of_le_one_left (q i).le l)
  have fE := fits (e.scale q).1 (by rw [peak_scale q]; exact mul_le_of_le_one_right q.le (peak_cube_le one.2))
  refine ⟨fψ, fun Y le c => ?_⟩
  obtain ⟨n, many, onto⟩ := grid t q T fψ.mem (width ▸ smul_le_smul_of_nonneg_right wide q.le)
  have count : n * (T.unit * (t • cube f).area - exc Y (T.K v.pt (t • cube f))) ≤ exc T.space Y := le_of_forall_pos_le_add fun ε p => by
    obtain ⟨x, b⟩ := onto ε p
    grw [excess_triangle₄ _ Y, Jets.excess_finsetInf_le_sum₈, Finset.sum_le_card_nsmul _ _ (exc Y (T.K v.pt (t • cube f))) fun j _ => by
      simpa using v.excess_kernel_pow_le m fE c (x j)] at b
    simp only [Finset.card_fin, nsmul_eq_mul] at b; linarith
  have := sub_nonneg.2 ((excess_mono₃ le le_rfl).trans (S.exc_K fE v.pt).le)
  have := T.unit_pos; have := G.vol_pos q; have := ψ.area_nonneg
  grw [← many, show T.width / t = fun _ => C from funext fun i => by simp [width, (q i).ne'], G.vol_const] at count
  have thin := v.le_acts_narrow (e.scale q) m fψ (fun u m => by simpa using (s (a := u⁻¹) (by simpa [supp_star_eq] using m)).2.2) (margin q (fun _ m => (s m).1) low).1 le
  have edge := (excess_triangle₄ Y _ _).trans (add_le_add_right (T.exc_le v.pt (scale_mono t ((cube f).lower_le_self (δ + δ)))) _)
  have area := area_cube_le_lower one.2 (add_pos p p).le
  grw [vol.2.le] at area
  rw [v.acts_const_left (e.scale q) (v.field_K m ψ) c] at thin
  simp only [area_scale q] at count thin edge
  rw [T.rk_space, width, G.vol_smul]
  linear_combination (norm := (apply le_of_eq; field))
    (thin + ψ.area * (edge + T.unit * G.vol t * area + count / (d * C ^ (2 * G.m)))) / (G.vol t * (cube f).area)

section
variable (h : Sections (fun ψ => T.K v.pt (t • ψ)) V w θ ε Y B) (n : V ∈ 𝓝 1) (p : t.Pos) (e : 0 < ε) (width : T.width = w • t) (top : T.space = ⊤)
include h n p e width top
omit [IsRich Ω]

theorem plateau_of_sections (l : η ∈ Set.Ioc 0 θ) : ∀ᶠ ψ : Cell G in G.plateau (η • t), exc Y (T.mark v.pt ψ B) ≤ 2 * ε * (T.unit * ψ.area) := by
  have one := T.rk_space
  rw [top, show rk (⊤ : Ω.Sub Unit) = 1 by simp, width, G.vol_smul] at one
  refine eventually_plateau.2 ?_
  filter_upwards [SteinbergRankThree.plateau_support n, SteinbergRankThree.plateau_bounds, plateau_slopes one_pos] with f s le vol
  have k := h.jets s le.2 l
  have eq : (η / w) ^ (2 * G.m) = T.unit * G.vol (η • t) := by
    rw [div_pow, G.vol_smul, div_eq_iff fun z => by simp [z] at one]; linear_combination η ^ (2 * G.m) * one
  have := T.unit_pos; have := G.vol_pos (p.smul l.1)
  grw [eq, vol.2.le, show t • η • cube f = (η • t) • cube f from (scale_scale p (fun _ => η) _).trans (by rw [mul_comm]; rfl)] at k
  rw [T.excess_mark_right _ _ (by simp [top]), pow_unit, sup_comm, area_scale (p.smul l.1)]; linarith

theorem thin_of_sections (z : 0 < θ) : ∃ᶠ ψ : Cell G in G.thin, exc Y (T.mark v.pt ψ B) ≤ 2 * ε * (T.unit * ψ.area) := fun k => by
  obtain ⟨U, u, δ, d, k⟩ := Cell.eventually_thin.1 k
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt d ‖t‖
  have pos := p.smul (lt_min q z)
  obtain ⟨ψ, l, s, z, peak⟩ := ((plateau_of_sections h n p e width top ⟨lt_min q z, min_le_right ..⟩).and
    ((plateau_support u).and ((plateau_ne_zero pos).and (plateau_peak pos)))).exists
  exact k ψ z s (fun i => by have := p i; grw [peak, Pi.smul_apply, smul_eq_mul, min_le_left, t.le_norm i, mul_comm, small]) l

end

variable (v) in
theorem exists_acts_of_sections : ∃ K, ∃ C ≥ 1, ∀ {T t V w θ ε Y B η}, Sections (fun ψ => T.K v.pt (t • ψ)) V w θ ε Y B → V ∈ 𝓝 1 → Width.Pos t →
    ε ∈ Set.Ioc 0 1 → T ∈ v.frames → T.width = w • t → T.space = ⊤ → v.const Y → v.dom T B → η ∈ Set.Ioc 0 θ → η ≤ ε / C * w →
      ∀ᶠ ψ in G.plateau (η • t), v.acts ψ B B ≤ K * ε := by
  obtain ⟨K, K0, C, C1, fills⟩ := v.exists_le_excess_thin_cell
  refine ⟨5 + 8 * G.m + 4 * K, C, C1, fun {T t V w θ ε Y B η} h n p e m width top y b l low => ?_⟩
  obtain ⟨U, u, fills⟩ := fills ε e
  have thin := thin_of_sections h n p e.1 width top (l.1.trans_le l.2)
  have := T.unit_pos; have := e.1
  obtain ⟨X, c, o, i⟩ := v.rich.exists_isCompl_off (v.field_le_overfield_const b.1) T.countable b.2
  have sum : 1 = rk B + rk X := by simpa [i.inf_eq_bot, i.sup_eq_top] using rk_sup_add_inf B X
  have big : exc T.space (Y ⊔ X) / rk T.space ≤ 4 * ε := by
    obtain ⟨α, near, share⟩ := (thin.and_eventually (thin_rk_le Unit m e.1)).exists
    have x := share (v.const.inf y c) (by simp [top]) ((On _).inf b.2 o) (by
      rw [T.mark_inf _ _ b.2 o, Jets.excess_inf_of_le₅ (le_sup_of_le_right (by simp [top]))]; exact (excess_mono₃ inf_le_left le_rfl).trans near)
    simp [top, i.inf_eq_bot, exc] at x ⊢
    linarith [rk_sup_add_inf Y X, h.share]
  filter_upwards [plateau_of_sections h n p e.1 width top l, plateau_support u, plateau_peak (p.smul l.1), plateau_ne_zero (p.smul l.1)] with ψ near s peak z
  obtain ⟨f, full⟩ := fills T m ψ s (by rw [peak, width, _root_.smul_smul]; exact smul_le_smul_of_nonneg_right low p.le)
  have := area_pos.2 z
  replace full := full (Y ⊔ X) (by simp [top]) (v.const.sup y c)
  grw [big, excess_sup_le₂, excess_mono₃ (show X ≤ T.mark v.pt ψ X by simp [Frame.mark, top]) (pow_unit _).le, S.excess_mark_kernel f _ o] at full
  obtain ⟨α, small, jets, α0⟩ := (thin.and_eventually ((v.excess_jets_le_area_mul_excess_mark m f b (ε := ε * (T.unit * ψ.area)) (by positivity)).and Cell.thin_ne_zero)).exists
  have := area_pos.2 α0
  replace jets := jets v (.refl _) rfl Y y (by simp [top])
  grw [small] at jets
  have x := Hulls.excess_sup_eq_add₅ (T.mark v.pt ψ B) (T.K v.pt ψ) Y
  have k := S.excess_mark_kernel f v.pt b.2
  rw [pow_unit] at k
  rw [sup_comm, Hulls.excess_sup_eq_add₅, k, sup_eq_right.2 (show T.K v.pt ψ ≤ T.mark v.pt ψ B by simp [Frame.mark])] at x
  have le : exc (B ⊓ T.space.pow Unit) (v.jets T ψ B) ≤ exc (T.mark v.pt ψ B) (T.K v.pt ψ ⊔ Y) + exc Y (v.jets T ψ B) := by
    refine (excess_triangle₄ _ _ _).trans (add_le_add (excess_mono₃ le_sup_right le_rfl) ?_)
    grw [excess_sup_le₂, excess_eq_zero₂.2 (show T.K v.pt ψ ≤ _ by simpa using v.K_le_jets T ψ B), zero_add]
  rw [v.excess_jets_eq_acts m f b b.2] at le
  linear_combination (norm := (apply le_of_eq; field)) (le + jets + near + full - x) / (T.unit * ψ.area) - sum

theorem still_of_plateau (b : v.field B) (p : t.Pos) (e : 0 < ε) (l : 8 * G.m * ε < 1) (h : ∀ᶠ ψ in G.plateau t, v.acts ψ B B ≤ ε) :
    ∃ V ∈ 𝓝 (1 : G), ∀ ψ, S.IsCell ψ → ψ.supp ⊆ V → ψ.peak ≤ ε • t → v.acts ψ B B ≤ (8 * G.m + 2) * ε := by
  have := SteinbergRankThree.plateau_neBot (G := G) one_pos
  have near := ((v.act.continuous b).comp continuous_inv).tendsto' 1 B (by simp [v.act.one_apply b]) (Metric.closedBall_mem_nhds B e)
  obtain ⟨f, area, h, cell, near⟩ := ((plateau_lower (add_pos e e).le).and
    (eventually_plateau.1 (h.and ((S.plateau_isCell p).and (plateau_support near))))).exists
  obtain ⟨V, n, margin⟩ := (cube f).exists_margin_lower e
  refine ⟨_, inter_mem n (inv_mem_nhds_one _ S.nhd_mem), fun ψ c s low => ?_⟩
  replace area : (1 - 8 * G.m * ε) * (t • cube f).area ≤ (t • (cube f).lower (ε + ε)).area := by
    have := G.vol_pos p
    rw [area_scale p, area_scale p]; linear_combination G.vol t * area
  have le := scale_mono t ((cube f).lower_le_self (ε + ε))
  have := cell.pos
  have k := v.coacts_le_of_margin (c := v.acts ψ B B - ε) (cell.mono le (area_pos.1 (area.trans_lt' (by nlinarith)))) b cell c
    (fun u m => by simpa using (s (a := u⁻¹) (by simpa [supp_star_eq] using m)).2) (margin p (fun _ m => (s m).1) low).1 b (Class.top _) le_top fun u m => by
      linarith [v.acts_le_add c b b B (v.act u⁻¹ B), excess_self₃ B, excess_le_dist₂ B (v.act u⁻¹ B), show dist B (v.act u⁻¹ B) ≤ ε from Metric.mem_closedBall'.1 (near m)]
  have := exc_nonneg ⊤ B
  exact le_of_mul_le_mul_left (by
    linear_combination k + v.area_mul_acts_mono cell b le B + (t • cube f).area * (h + 8 * G.m * ε * (excess_le_rk₂ ⊤ B).trans (rk_le_one _)) + exc ⊤ B * area) cell.pos

namespace AreCoordinates
variable {I : Type} {B : I → Width → Ω.Sub Unit} (h : v.AreCoordinates B)
include h

omit h in
private theorem squares : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
  ((continuous_pow 2).tendsto' 0 0 (by simp)).inf (tendsto_principal_principal.2 fun _ p => pow_pos (M₀ := ℝ) p 2)

theorem plateau : ∃ C : ℕ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, ∀ t : Width, t.Pos → ∀ᶠ ψ in G.plateau (ε ^ C • t), v.acts ψ (B i t) (B i t) ≤ ε := by
  obtain ⟨D, k⟩ := h.sections
  obtain ⟨K, C, C1, acts⟩ := v.exists_acts_of_sections
  use 2 * D + 3
  filter_upwards [squares.eventually k, Ioc_mem_nhdsGT (show 0 < C⁻¹ by positivity), SteinbergRankThree.Balls.eventually_mul_le K one_pos] with ε k ⟨e, l⟩ small i t p
  obtain ⟨V, n, w, big, k⟩ := k i
  obtain ⟨T, m, width, top, o, Y, y, k⟩ := k t p
  have one := l.trans (inv_le_one_of_one_le₀ C1)
  refine (acts k n p ⟨by positivity, pow_le_one₀ e.le one⟩ m width top y ⟨h.mem i p, o⟩ ⟨by positivity, ?_⟩ ?_).mono fun _ l => l.trans (by nlinarith)
  · rw [← pow_mul]; exact pow_le_pow_of_le_one e.le one (by omega)
  · grw [← big.1, div_eq_mul_inv, ← l]; exact le_of_eq (by ring)

theorem still : ∃ C : ℕ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i g, ∀ t : Width, t.Pos →
    ∃ V ∈ 𝓝 (1 : G), ∀ ψ, S.IsCell ψ → ψ.supp ⊆ V → ψ.peak ≤ ε ^ C • t → v.acts ψ (v.act g (B i t)) (v.act g (B i t)) ≤ ε := by
  obtain ⟨C, k⟩ := h.plateau
  use 2 * (C + 1)
  filter_upwards [squares.eventually k, SteinbergRankThree.Balls.eventually_mul_le (8 * G.m + 2) one_pos, Ioo_mem_nhdsGT one_pos] with ε k l ⟨e, one⟩ i g t p
  obtain ⟨V, n, k⟩ := still_of_plateau (h.mem i p) (p.smul (by positivity)) (pow_pos e 2) (by nlinarith) (k i t p)
  refine ⟨_, Continuous.tendsto' (f := (g * · * g⁻¹)) (by fun_prop) 1 1 (by simp) (inter_mem n S.nhd_mem), fun ψ c s low => ?_⟩
  obtain ⟨a, b⟩ : ((g • ψ).about g⁻¹).supp ⊆ V ∧ ((g • ψ).about g⁻¹).supp ⊆ S.nhd := Set.subset_inter_iff.1 fun u m => by
    rw [supp_about_eq, supp_translate_eq] at m
    simpa using s m
  rw [acts_act_self c.1 b (h.mem i p)]
  exact (k _ ⟨b, area_pos.1 (by simpa using c.pos)⟩ a (by simpa [← mul_smul, pow_mul, _root_.pow_succ' (ε ^ 2)] using low)).trans (by nlinarith)

theorem hasRates (i g) (p : t.Pos) : v.HasRates fun s => v.act g (B i (s • t)) := by
  constructor
  · obtain ⟨C, k⟩ := h.sections
    use 2 * C + 1
    filter_upwards [squares.eventually k, Ioc_mem_nhdsGT one_half_pos, SteinbergRankThree.Balls.eventually_mul_le ‖t‖ one_pos] with ε k ⟨e, l⟩ small s q
    obtain ⟨V, n, w, big, k⟩ := k i
    obtain ⟨T, m, width, top, o, Y, y, k⟩ := k _ (p.smul q)
    have b := h.mem i (p.smul q)
    refine ⟨_, v.translate_mem m g, fun j => ?_, (v.dom_act (T := T) ⟨b, o⟩ g).2, Y, le_top.trans top.ge, y, ?_,
      (Scaling.inner g).tendsto_app_thin.frequently ((thin_of_sections k n (p.smul q) (by positivity) width top (by positivity)).mono fun α near => ?_)⟩
    · have := p j
      refine (congrFun width j).trans_le (show w * (s * t j) ≤ _ from ?_)
      grw [big.2, t.le_norm j, (le_div_iff₀ e).2 small]; exact le_of_eq (by ring)
    · rw [(v.act g).rk_eq b, show (T.translate g).space = ⊤ from top, show rk (⊤ : Ω.Sub Unit) = 1 by simp]; nlinarith [k.share]
    have K := v.field_K m α
    rw [T.excess_mark_right _ _ (by simp [top]), pow_unit, ← (v.act g).exc_apply_apply (v.const_le y) (v.field.sup b K), v.act_const g y, PHom.map_sup _ b K,
      v.act_K g m, T.K_smul] at near
    rw [Frame.excess_mark_right _ _ _ (by simp [top]), T.translate_K]
    simpa using near.trans (mul_le_mul_of_nonneg_right (show _ ≤ ε by nlinarith) (mul_nonneg T.unit_pos.le α.area_nonneg))
  obtain ⟨C, k⟩ := h.still
  use C + 1
  filter_upwards [k, Ioc_mem_nhdsGT p.least] with ε k ⟨e, l⟩
  obtain ⟨V, n, k⟩ := k i g t p
  filter_upwards [S.plateau_isCell fun _ => pow_pos e _, plateau_support n, plateau_peak fun _ => pow_pos e _] with ψ c s peak
  simpa using k ψ c s (peak.trans_le fun j => mul_le_mul_of_nonneg_left (l.trans (t.least_le j)) (pow_pos e C).le)

end AreCoordinates
end SteinbergForms.Variety.Var
