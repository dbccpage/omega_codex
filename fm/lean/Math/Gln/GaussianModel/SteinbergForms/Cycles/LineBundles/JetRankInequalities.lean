import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.FactorwiseInequality
import Gln.GaussianModel.SteinbergForms.Variety.Vanishing
import Gln.GaussianModel.SteinbergForms.Variety.Stars.Multiplicities

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Cell Stars

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P κ J : Type} [MulAction G P] [Finite κ] [Fintype J] {S : Variety Ω G P} (v : S.Var)
  {T M : Frame Ω G P} {A : Ω.Sub κ} {U : Set Site} {E ψ : Cell G} {ε V : ℝ} (m : T ∈ v.frames)

theorem thin_le {p : Cell G → Prop} (h : ∀ᶠ α in G.thin, p α) : ∀ᶠ α in G.thin, ∀ β ≤ α, β ≠ 0 → p β :=
  have ⟨V, v, δ, d, h⟩ := eventually_thin.1 h
  eventually_thin.2 ⟨V, v, δ, d, fun _ _ s k β l z => h β z ((supp_subset l).trans s) fun i => (peak_mono l i).trans (k i)⟩

theorem fits_root {L : J → Frame Ω G P} {α : J → Cell G} (s : S.IsStar T L α) (j) : S.Fits T (α j) := ⟨s.mem, (s.fits j).small,
  (smul_le_smul_of_nonneg_left (single_le_sum (f := fun j => (α j).peak) (fun j _ => (α j).peak_nonneg) (mem_univ j)) S.bound_pos.le).trans s.wide⟩

include m

theorem bounds_star {L : J → Frame Ω G P} {α : J → Cell G} (s : S.IsStar T L α) (l : ∀ j, L j ∈ v.frames) (z : ∀ j, α j ≠ 0) {w p : Width}
    (hw : T.width + ∑ j, (L j).width = w) (hp : S.bound • ∑ j, (α j).peak = p) (e : 0 < ε) (hi : G.vol (w + 2 * p) < V)
    (lo : V - ε * V < G.vol (w - p)) : 0 < V ∧ exc (T.space ⊓ spaces L) (starRelations T L α) ≤ V * (T.unit * jets L α) ∧ ∀ᶠ β : Cell G in G.thin,
      Bounds v.const (T.space ⊓ spaces L) (T.K v.pt β ⊔ kernels L α v.pt) (starRelations T L α) (V / β.area) (4 * ε * (T.unit * β.area * jets L α)) := by
  have a := jets_pos L z; have u := T.unit_pos
  have s0 : 0 ≤ ∑ j, (α j).peak := sum_nonneg fun j _ => (α j).peak_nonneg
  have p0 : 0 ≤ p := hp ▸ smul_nonneg S.bound_pos.le s0
  have p1 : p ≤ ∑ j, (L j).width := by rw [← hp, smul_sum]; exact sum_le_sum fun j _ => (s.fits j).wide
  have w0 : w.Pos := hw ▸ T.width_pos.add (p0.trans p1)
  have pos : 0 < V := (G.vol_pos (w0.add (by positivity))).trans hi
  have le : exc (T.space ⊓ spaces L) (starRelations T L α) ≤ V * (T.unit * jets L α) := by
    refine (S.star_le s).trans ?_
    rw [← jets]
    grw [sum_add_distrib, ← smul_sum, hp, ← add_assoc, hw, G.vol_mono (b := w + 2 * p) (w0.add p0).le (by simpa [two_mul]), hi]
    exact le_of_eq (by ring)
  refine ⟨pos, le, ?_⟩
  obtain ⟨δ, near, d⟩ := (((Stars.tendsto_jets L α).eventually (le_mem_nhds (sub_lt_self _ (mul_pos e a)))).and self_mem_nhdsWithin).exists
  have lim : Tendsto (fun β : Cell G => S.bound • (β.peak + ∑ j, (α j).peak)) G.thin (𝓝 p) := by
    simpa [hp] using (tendsto_peak_thin.add_const (∑ j, (α j).peak)).const_smul S.bound
  have ins := eventually_all.2 fun j => (α j).thin_inGraphs d
  filter_upwards [((G.continuous_vol.tendsto _).comp ((lim.const_mul 2).const_add w)).eventually (ge_mem_nhds hi),
    ((G.continuous_vol.tendsto _).comp (lim.const_sub w)).eventually (le_mem_nhds lo), S.thin_fits s.mem, thin_ne_zero, ins,
    tendsto_star_thin.eventually ((Cell.thin_support S.nhd_mem).and ins)] with β hi lo f b i j Y y n
  have b0 := area_pos.2 b
  have low (j) := (α j).lower_le_self δ
  have o := on_spaces s.root
  have k (φ) := on_kernels s.root φ v.pt
  have c : v.const (Y ⊔ T.space ⊓ spaces L ⊓ starRelations T L α) := Class.sup _ y (Class.inf _ (Class.inf _ (v.const_space m)
    (Class.finsetInf _ fun j _ => v.const_space (l j))) (Class.finsetSup _ fun j _ => v.const_D m (l j) (s.root j) (fits_root s j) (s.fits j)))
  have q1 : S.bound • (β.peak + ∑ j, (α j).peak) ≤ w := by rw [smul_add, hp, ← hw]; exact add_le_add f.wide p1
  have h := transfer (Y := Y ⊔ T.space ⊓ spaces L ⊓ starRelations T L α) (c := exc Y (T.K v.pt β ⊔ kernels L α v.pt) + ε * (T.unit * β.area * jets L α)) s hw rfl
    q1 f b j.1 low j.2 (sup_le (by simpa using n) inf_le_left) fun x => by
    have := v.excess_kernels_le_generic (L := (Option.elim · T L)) (α := (Option.elim · β α)) (Option.rec m l ·) (Option.rec f s.fits ·)
      (pairwise_option s) c x
    simp only [kernels_option] at this
    grw [this, excess_sup_le₂, starRelations_le i v.pt, excess_inf_eq_sub₄ (sup_le_sup_left (kernels_anti low _) _), excess_inf_sup_of_on_compl₂ T.on_space (T.on_K ..) o (k _),
      excess_inf_sup_of_on_compl₂ T.on_space (T.on_K ..) o (k _), excess_kernels_eq_jets s low, excess_kernels_eq_jets s fun _ => le_rfl, S.exc_K f, ← near]
    exact le_of_eq (by ring)
  have q0 : 0 ≤ S.bound • (β.peak + ∑ j, (α j).peak) := smul_nonneg S.bound_pos.le (add_nonneg β.peak_nonneg s0)
  simp only [Function.comp, pow_unit] at hi lo n
  generalize S.bound • (β.peak + ∑ j, (α j).peak) = q at *
  have x : exc (T.space ⊓ spaces L) (Y ⊔ T.space ⊓ spaces L ⊓ starRelations T L α) = exc (T.space ⊓ spaces L) (starRelations T L α) - exc Y (starRelations T L α) := by
    rw [excess_of_ge₂ (sup_le n inf_le_left), excess_eq_rank_sub_rank_inf₂ (_ ⊓ _), ← excess_inf_eq_of_le₂ (A := starRelations T L α) n, exc, inf_comm (starRelations ..)]; ring
  have m0 := G.vol_nonneg (sub_nonneg.2 q1)
  have m1 := G.vol_mono (sub_nonneg.2 q1) (sub_le_self w q0)
  have m2 := G.vol_mono w0.le (le_add_of_nonneg_right (mul_nonneg zero_le_two q0))
  have m3 : (V - 2 * ε * V) * jets L α ≤ G.vol (w - q) * jets L fun j => (α j).lower δ := by
    grw [← near]; nlinarith [mul_le_mul_of_nonneg_right (m1.trans (m2.trans hi)) (mul_pos e a).le]
  have := exc_nonneg Y (T.K v.pt β ⊔ kernels L α v.pt)
  grw [x, le, mul_assoc T.unit (G.vol _), ← m3, hi, ← m1, ← lo] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ b0]; linarith

theorem bounds_bot (p : 0 < ε) (h : G.vol T.width < V) :
    ∀ᶠ β : Cell G in G.thin, Bounds v.const T.space (T.K v.pt β) ⊥ (V / β.area) (ε * (T.unit * β.area)) := by
  have z := G.vol_pos T.width_pos
  obtain ⟨V', a, b⟩ := exists_between (lt_min h (lt_add_of_pos_right _ (show 0 < ε / 4 * G.vol T.width by positivity)))
  rw [lt_min_iff] at b
  filter_upwards [(bounds_star v m (L := Empty.elim) (α := Empty.elim) (w := T.width) (p := 0) (V := V') (ε := ε / 4)
    ⟨v.subset m, by simpa using T.width_pos.le, nofun, nofun, nofun⟩ nofun nofun (by simp) (by simp) (by positivity) (by simpa)
    (by rw [sub_zero]; nlinarith)).2.2] with β k Y y l
  have := β.area_nonneg; have := T.unit_pos; have := exc_nonneg Y (T.K v.pt β)
  grw [← b.1]
  simpa [starRelations, kernels, jets, mul_div_cancel₀] using k Y y (by simpa [spaces] using l)

theorem excess_diagonal_sup_kernel_le (n : M ∈ v.frames) (d : Disjoint T.sites M.sites) (f : S.Fits T ψ) (f' : S.Fits M ψ) (e : S.Fits T E) (y : P) {Y} (c : v.const Y) :
    exc Y (T.D M ψ ⊔ T.K y E) ≤ exc Y (T.D M ψ ⊔ T.K v.pt E) := by
  have r (x) : exc (T.D M ψ) (T.K x E) = rk M.space * (T.unit * E.area) - T.unit * E.area * (M.unit * ψ.area) := by
    rw [← S.excess_diagonal_jets f f' d e x, ← sup_inf_assoc_of_le _ (T.D_le_right ..), excess_inf_eq_of_le₂ inf_le_right, Jets.excess_sup_eq_sub₄, sup_eq_left.2 (T.D_le ..),
      ← S.exc_K e x, ← sup_bot_eq (T.K x E), excess_inf_sup_of_on_compl₂ T.on_space (T.on_K ..) (On.compl M.on_space d) (by simp)]
    simp [mul_comm]
  rw [Jets.excess_sup_eq_sub₄, Jets.excess_sup_eq_sub₄, r, r]
  simpa [kernels] using v.excess_kernels_le_generic (L := fun _ : Unit => T) (α := fun _ => E) (fun _ => m) (fun _ => e) Subsingleton.pairwise
    (Class.sup _ c (v.const_D m n d f f')) y

variable [IsRich Ω]

theorem bounds_jets (f : S.Fits T E) (z : E ≠ 0) (a : v.dom T A) (p : 0 < ε) :
    ∀ᶠ β : Cell G in G.thin, Bounds v.const T.space (A ⊔ (T.K v.pt β).pow κ) (v.jets T E A) (E.area / β.area) (ε * β.area) := by
  filter_upwards [v.excess_jets_le_area_mul_excess_mark m f a (mul_pos (area_pos.2 z) p), thin_ne_zero] with β h b Y y l
  have := area_pos.2 b
  exact (h v (.refl _) rfl Y y l).trans_eq (by rw [Frame.excess_mark_right _ _ _ l]; field_simp)

theorem bounds_thin (a : v.dom T A) (p : 0 < ε) : ∀ᶠ γ : Cell G in G.thin, ∀ᶠ β : Cell G in G.thin,
    Bounds v.const T.space (A ⊔ (T.K v.pt β).pow κ) (A ⊔ (T.K v.pt γ).pow κ) (γ.area / β.area) (ε * β.area) := by
  filter_upwards [S.thin_fits (v.subset m), thin_ne_zero, v.thin_dist_jets m a (half_pos p)] with γ f z d
  filter_upwards [bounds_jets v m f z a (half_pos p), thin_ne_zero] with β h b Y y l
  have := area_pos.2 b
  grw [← Frame.excess_mark_right _ _ _ l, excess_triangle₄ Y (v.jets T γ A), h Y y l, excess_le_dist₂ (v.jets ..), d]
  exact le_of_eq (by field_simp; ring)

def tame (u : T.sites ⊆ U) : Class Ω :=
  have dom {κ} [Finite κ] {A : Ω.Sub κ} (a : (v.field.toClass ⊓ On Uᶜ) A) : v.dom T A := ⟨a.1, On.mono a.2 (by simpa)⟩
  have fit := S.thin_fits (v.subset m)
  { Mem A := (v.field.toClass ⊓ On Uᶜ) A ∧ ∀ ε > 0, ∃ B, On Uᶜ B ∧ exc B A ≤ ε ∧ ∀ᶠ E in G.thin, v.jets T E A ≤ T.mark v.pt E B
    top := ⟨Class.top _, fun ε p => ⟨⊤, by simp [p.le, v.jets_le]⟩⟩
    inf := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨Class.inf _ a b, fun ε p => by
      obtain ⟨B, o, x, h⟩ := h _ (half_pos p)
      obtain ⟨C, q, y, k⟩ := k _ (half_pos p)
      refine ⟨B ⊓ C, by in_class, by grw [excess_inf_inf, x, y, add_halves], ?_⟩
      filter_upwards [h, k, fit] with E h k f
      grw [v.jets_inf m f (dom a) (dom b), h, k, Frame.mark_inf] <;> sites⟩
    map {_ _ _ _ g _} := fun ⟨a, h⟩ => ⟨Class.map _ a, fun ε p => by
      obtain ⟨B, o, x, h⟩ := h _ p
      refine ⟨B.map g, by in_class, by grw [excess_map_le₃, x], ?_⟩
      filter_upwards [h, fit] with E h f
      grw [v.jets_map m f (dom a), h, Frame.mark_map]; sites⟩
    comap {_ _ _ _ g _} := fun ⟨a, h⟩ => ⟨Class.comap _ a, fun ε p => by
      obtain ⟨B, o, x, h⟩ := h _ p
      refine ⟨B.comap g, by in_class, by grw [excess_comap_le₄, x], ?_⟩
      filter_upwards [h, fit] with E h f
      grw [v.jets_comap m f (dom a), h, Frame.mark_comap]; sites⟩ }

theorem exists_tame (u : T.sites ⊆ U) (c : U.Countable) (a : v.field A) (o : On Uᶜ A) (p : 0 < ε) : ∃ B, tame v m u B ∧ dist A B < ε := by
  obtain ⟨n, L, ψ, R, l, r, d⟩ : ∃ (n : ℕ) (L : Fin n → _) (ψ R : _), (∀ i, L i ∈ v.frames ∧ S.Fits (L i) (ψ i) ∧ S.Fits T (ψ i)) ∧ v.const R ∧
      dist A (relImage R (Frame.block L ψ v.pt)) < ε :=
    have ⟨n, g, q, R, c, d⟩ := SubField.exists_expr_pi (v.field_le_of_frequently (F := v.const.adjoin fun α : {α // S.Fits T α} => T.K v.pt α) m
      (fun _ _ _ => SubField.adjoin_const) ((S.thin_fits (v.subset m)).mono fun α f =>
        v.const.adjoin_self (fun α : {α // S.Fits T α} => T.K v.pt α) ⟨α, f⟩).frequently a) p
    ⟨n, fun i => T.move (g i), fun i => q i, R, fun i => ⟨v.move_mem m _, (q i).2.move _, (q i).2⟩, c, d⟩
  obtain ⟨W, w, k, o⟩ := On.exists_countable o
  obtain ⟨Z, z, q⟩ := exists_on R
  obtain ⟨g, fix, j⟩ := exists_perm_disjoint k (z.union (Set.countable_iUnion fun i => (L i).countable)) c (Set.subset_compl_iff_disjoint_left.1 w)
  refine ⟨perm g (R.relImage (Frame.block L ψ v.pt)), ?_, by rwa [← On.fixed o fix, Emb.dist_eq]⟩
  simp only [Set.image_union, Set.image_iUnion, Set.disjoint_union_right, Set.disjoint_iUnion_right] at j
  rw [Hom.map_relImage, Frame.block, Lax.map_pi]
  refine Class.relImage _ ?_ (Class.pi _ fun i => ?_)
  · have o := On.compl (On.image q g) j.1
    exact ⟨⟨v.const_le (v.const.perm_mem g r), o⟩, fun ε p => ⟨_, o, by simpa using p.le, (S.thin_fits (v.subset m)).mono fun E f =>
      (v.jets_const m f (v.const.perm_mem g r) (On.mono o (by simpa))).le⟩⟩
  have o (ψ) := On.compl (((L i).move g).on_K v.pt ψ) (j.2 i)
  have n := v.move_mem (l i).1 g
  refine ⟨⟨v.field_K n _, o _⟩, fun ε p => ?_⟩
  obtain ⟨δ, near, d⟩ := (((((L i).move g).eventually_K_lower (ψ i) p).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  refine ⟨_, o ((ψ i).lower δ), (excess_le_dist₂ ..).trans (near _).le, ?_⟩
  filter_upwards [S.thin_fits (v.subset m), (ψ i).thin_inGraphs d] with E f k
  refine (v.jets_K m f n ((j.2 i).mono_left u) (l i).2.2 ((l i).2.1.move g)).trans_le ?_
  rw [Frame.mark, pow_unit, pow_unit]
  exact sup_le ((T.D_le_box _ v.pt k).trans (sup_le_sup inf_le_left (inf_comm ..).le)) le_sup_left

theorem bounds_slide (n : M ∈ v.frames) (d : Disjoint T.sites M.sites) (u : T.sites ∪ M.sites ⊆ U) (c : U.Countable) (a : v.field A) (o : On Uᶜ A)
    (p : 0 < ε) : ∃ᶠ E : Cell G in G.thin, ∀ᶠ β : Cell G in G.thin, ∀ᶠ γ : Cell G in G.thin, ∀ C, v.const C → On (U \ M.sites) C → C ≤ T.space →
      C ⊓ T.K v.pt β.star = ⊥ → Bounds v.const (M.space ⊓ C) (A ⊔ (M.K v.pt β ⊔ T.K v.pt γ).pow κ) (A ⊔ (M.K v.pt E).pow κ) (2 * E.area / γ.area)
        (4 * ε * (M.unit * β.area * (T.unit * γ.area))) := by
  obtain ⟨B, ⟨⟨b, ob⟩, h⟩, near⟩ := exists_tame v m (Set.subset_union_left.trans u) c a o p
  obtain ⟨B', ob', near', h⟩ := h ε p
  refine frequently_iff.2 fun {t} k => ?_
  obtain ⟨F, le, ft, fm, z, k⟩ := (h.and ((S.thin_fits (v.subset m)).and ((S.thin_fits (v.subset n)).and (thin_ne_zero.and (thin_le k))))).exists
  have f0 := area_pos.2 z
  obtain ⟨δ, q, big⟩ := F.exists_lower_area (half_pos f0)
  have e0 : 0 < (F.lower δ).area := by linarith
  refine ⟨F.lower δ, k _ (F.lower_le_self δ) (area_pos.1 e0), ?_⟩
  have fit := (S.thin_fits (v.subset m)).and (S.thin_fits (v.subset n))
  filter_upwards [fit, tendsto_star_thin.eventually (fit.and (F.inside_lower q).margin_left), thin_ne_zero] with β f ⟨f', mar⟩ b0
  have := T.unit_pos; have := M.unit_pos; replace b0 := area_pos.2 b0
  have ok := M.on_K v.pt β; have om := M.on_space; have ot := T.on_space
  have db : v.dom T B := ⟨b, by sites⟩
  have dk : v.dom T (M.K v.pt β) := ⟨v.field_K n β, by sites⟩
  filter_upwards [bounds_jets v m ft z (Class.sup _ db (Class.pow _ dk)) (ε := ε * (M.unit * β.area * T.unit)) (by positivity), thin_ne_zero]
    with γ h g0 C cc oc lc zc Y y l
  replace g0 := area_pos.2 g0
  have fe := fm.lower δ
  have key : (T.D M β ⊔ T.K v.pt F) ⊓ (M.space ⊓ C) ≤ M.K v.pt (F.lower δ) := by
    have x := S.le_D_sup (A := 0) f'.2 f'.1 d.symm fe v.pt (by simpa using mar)
    have j := v.jets_inf n fe (A := C) (B := T.K v.pt β.star) ⟨v.const_le cc, by sites⟩ ⟨v.field_K m _, On.compl (T.on_K ..) d.symm⟩
    rw [zc, v.jets_bot n fe, v.jets_K n fe m d.symm f'.2 f'.1, v.jets_const n fe cc (by sites), Frame.mark, pow_unit, pow_unit] at j
    rw [M.K_zero, inf_comm] at x
    refine le_trans (le_inf (le_sup_of_le_right (inf_le_right.trans (inf_comm ..).le)) ?_) j.ge
    grw [inf_le_left (b := C), sup_inf_assoc_of_le _ (T.D_le_right ..), x, inf_le_left]; simp
  have rc : rk C ≤ T.unit * β.area := by
    grw [← β.area_star, ← T.excess_space_le₂ v.pt, ← lc, excess_eq_rank_sub_rank_inf₂, zc, rk_bot, sub_zero]
  have h₁ := excess_sup_pow_le_add_mul ob' o (N := M.space ⊓ C) (Z := M.K v.pt (F.lower δ)) (by sites) (by sites [M.on_K v.pt (F.lower δ)]) l
  have h₂ : exc Y (B' ⊔ (M.K v.pt (F.lower δ)).pow κ) ≤ exc Y (v.jets T F (B ⊔ (M.K v.pt β).pow κ)) := by
    grw [← key, ← sup_pow_inf_le ob' (by sites) (by sites [T.on_D M β, T.on_K v.pt F]), excess_inf_eq_of_le₂ l, v.jets_sup m ft db (Class.pow _ dk),
      v.jets_pow m ft dk, v.jets_K m ft n d f.1 f.2]
    exact excess_mono₃ le_rfl (sup_le (by grw [le, Frame.mark_eq, inf_le_left, ← le_sup_right (a := T.D M β)]) le_sup_right)
  have h₃ := excess_sup_pow_le_add_mul o ob (N := M.space ⊓ T.space) (Z := M.K v.pt β ⊔ T.K v.pt γ) (Y := Y) (by sites) (by sites [T.on_K v.pt γ]) (by grw [l, lc])
  have h₄ := h Y y (by grw [l, inf_le_right, lc])
  rw [sup_assoc, ← pow_sup] at h₄
  have e₁ : exc (M.space ⊓ C) (M.K v.pt (F.lower δ)) ≤ M.unit * (F.lower δ).area * (T.unit * β.area) := by
    grw [← sup_bot_eq (M.K ..), excess_inf_sup_of_on_compl₂ om (M.on_K ..) (by sites) (by simp), excess_bot₂, S.exc_K fe, rc]
  have e₂ : exc (M.space ⊓ T.space) (M.K v.pt β ⊔ T.K v.pt γ) ≤ M.unit * β.area * (T.unit * γ.area) := by
    grw [excess_inf_sup_of_on_compl₂ om ok (by sites) (by sites [T.on_K v.pt γ]), S.exc_K f.2, T.excess_space_le₂]
  have e₃ : exc B' A ≤ 2 * ε := by linarith [excess_triangle₄ B' B A, excess_le_dist₂ B A, dist_comm A B]
  have := exc_nonneg B' A; have := exc_nonneg A B
  have := exc_nonneg Y (A ⊔ (M.K v.pt β ⊔ T.K v.pt γ).pow κ)
  grw [h₁, h₂, h₄, h₃, e₁, e₂, e₃, excess_le_dist₂ A B, near, show F.area ≤ 2 * (F.lower δ).area by linarith]
  field_simp
  have : 0 ≤ ε * M.unit * β.area * T.unit * γ.area := by positivity
  linarith

end SteinbergForms.Twigs
