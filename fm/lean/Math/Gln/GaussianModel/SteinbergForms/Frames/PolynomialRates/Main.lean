import Gln.GaussianModel.SteinbergForms.Frames.PolynomialRates.HolderFunctions
import Gln.GaussianModel.SteinbergForms.Frames.RationalTowers.PolynomialWidth
import Gln.GaussianModel.SteinbergForms.Frames.Width.SortedHullMonotonicity
import Gln.GaussianModel.SteinbergForms.Frames.JetSystems.Entropy
import Gln.GaussianModel.SteinbergRankThree.Frames.PolynomialGrowth.Smoothing.SmoothMeasure

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Cell SteinbergRankThree.Smooth

theorem exists_mean_emb {K L : Lin} [Tensor K] [Complete K] [Tensor L] [Complete L] {T : Type*} [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
    {u : Label K ℝ} {R X} (h : Averages (T := T) u R X) (j : SitedFieldEmbedding K L) {C : Class L} (c : ∀ V, C (j (u V))) :
    ∃ w : Label L ℝ, w.In C ∧ Averages w R (fun t => j (X t)) ∧ j (mean μ u X) = mean μ w fun t => j (X t) := by
  have a : Averages (u.image j.toEmb) R fun t => j (X t) :=
    ⟨h.uniform, fun V => show On R (j _) by simpa using h.label V, j.continuous.comp_stronglyMeasurable h.measurable, by simpa using h.off⟩
  refine ⟨u.image j.toEmb, c, a, ((h.hasIntegral μ).image j).unique (a.hasIntegral μ) fun s => ?_⟩
  simpa [centre] using DFunLike.congr_fun ((random h.measurable).map_bary (μ := μ) (GaussianFoundations.Flag.Map.isEmb_ofEmb j.toEmb)) s

namespace Variety.Var
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {v : S.Var}
  (μ : Measure G) [IsProbabilityMeasure μ] {X : G → Ω.Sub Unit} {A B : Ω.Sub Unit} {u : Label Ω ℝ} {Z : Set Site} {c δ Λ : ℝ} {α : Cell G} {T : Frame Ω G P}

omit [IsRich Ω] in
theorem dist_act_mean (h : Averages u Z (v.act · B)) (k : u.In v.const.toClass) (b : v.field B) {g : G}
    (l : ∀ f : G → ℝ, Continuous f → (∀ x, f x ∈ Set.Icc 0 1) → ∫ x, f (x * g) ∂μ ≤ ∫ x, f x ∂μ + c) :
    dist (v.act g (mean μ u (v.act · B))) (mean μ u (v.act · B)) ^ 2 ≤ 2 * c := by
  obtain ⟨a, e⟩ := h.map μ (v.act g).toPartialRankEmbedding v.field.closed (fun V => v.const_le (k V)) (fun x => v.act.mem x b) (fun V => v.act_const g (k V))
    h.label fun x => (v.act g).toPPoint.on (v.act.mem x b) (h.off x)
  rw [e, a.dist_eq μ h]
  refine dist_centre_sq_le μ a.measurable h.measurable fun f c m => ?_
  simpa only [v.act.mul_apply _ _ b] using l (fun x => f (v.act x B)) (c.comp (v.act.continuous b)) fun _ => m _

theorem acts_mean_le (h : Averages u Z X) (z : Z.Countable) (k : u.In v.const.toClass) (x : ∀ g, v.field (X g)) (e : S.IsCell α)
    (l : ∀ᵐ g ∂μ, v.acts α (X g) (X g) ≤ c) : v.acts α (mean μ u X) (mean μ u X) ≤ c := by
  obtain ⟨W, w, o⟩ := exists_on_of_stronglyMeasurable h.measurable
  obtain ⟨U, D, d⟩ := v.exists_jetEmb e (z.union w)
  rw [Set.disjoint_union_right] at d
  let C : Class Ω := v.field.toClass ⊓ On Uᶜ
  have cl : C.Closed := fun ι _ => (v.field.closed ι).inter (On.closed _ ι)
  have y (g) : C (X g) := ⟨x g, On.mono (o g) d.2.subset_compl_left⟩
  have i : u.In C := fun V => ⟨v.const_le (k V), On.mono (h.label V) d.1.subset_compl_left⟩
  obtain ⟨a, m⟩ := h.map μ D.emb cl i y (fun V => D.const (k V) (i V).2) h.label fun g =>
    On.mono (D.on (x g) (y g).2 (h.off g)) (Set.union_subset d.1.subset_compl_right le_rfl)
  have t {A : Ω.Sub Unit} (a : C A) : dist A (D.emb A) = 2 * v.acts α A A := by
    have := D.emb.rk_eq a
    rw [D.acts_eq a.1 a.2 a.2, dist_eq_excess_add_excess]; simp only [exc, sup_comm]; linarith
  have r := h.dist_le μ a (ε := 2 * c) (l.mono fun g l => by rw [t (y g)]; linarith)
  rw [← m, t (h.mem μ cl i y)] at r; linarith

omit [IsRich Ω] in
theorem absorbs_mean (h : Averages u Z X) (k : u.In v.const.toClass) (m : T ∈ v.frames) (d : Disjoint T.sites Z) (p : 0 < δ)
    (x : ∀ g, v.Fills T δ (X g)) (pos : 0 < exc ⊤ (mean μ u X)) (l : 6 * δ ≤ c * exc ⊤ (mean μ u X)) : v.Absorbs c T (sys ⊤ (mean μ u X)) := by
  obtain ⟨n, _, f, _, Y, r, y, near⟩ := h.exists_sorted μ (p := (v.Fills T δ ·)) (.of_forall x) p
  have off : u.In (On T.sitesᶜ) := fun V => On.compl (h.label V) d
  have o := h.mem μ (On.closed _) off fun g => (x g).dom.2
  have oY j : On T.sitesᶜ (Y j) := (y j).1.dom.2
  filter_upwards [(Set.finite_Iio n).eventually_all.2 fun j _ => (y j).1.thin, S.thin_fits (v.subset m), Cell.thin_ne_zero] with α thin fits z
  have := area_pos.2 z; have := T.unit_pos; have := G.vol_pos T.width_pos
  have q : 0 ≤ 2 * (G.vol T.width / α.area) := by positivity
  have sum := rawHull_sorted_le (t := rk T.space) (c := (1 + 3 * δ) * rk T.space) (Z := Y) v.rich q (v.const_space m) k.partition r h.label.partition
    (On.compl T.on_space d.symm) (On.compl (T.on_K v.pt α) d.symm) (T.on_K ..) (fun j => Set.compl_union .. ▸ On.inter (y j).2 (oY j)) fun j i => by
      obtain ⟨W, le, w, big, small⟩ := thin j i
      rw [T.excess_mark_right _ _ le, pow_unit, sup_comm] at small
      grw [rawHull_le q w, small, excess_of_ge₂ (by simpa using le), ← big, T.rk_space]; exact le_of_eq (by field)
  have o' := (off.partition (f := f) (m := ‹_›)).mix fun i : Fin n =>
    sorted_induction (j := n) (On T.sitesᶜ ·) (Class.top _) (Class.bot _) (Class.sup _) (Class.inf _) (fun j _ => oY j) (i + 1)
  generalize Partition.mix _ (fun i : Fin n => sorted Y n (i + 1)) = A, mean μ u X = B at *
  have e := S.excess_mark_eq_mul fits v.pt o' o
  rw [T.excess_mark_right _ _ (T.mark_le ..), T.mark_eq, pow_unit, pow_unit, inf_comm, sup_comm A, sup_comm B] at e
  have rank : 1 - exc ⊤ B ≤ rk A + δ := by grw [← near, dist_comm, ← excess_le_dist₂, ← rk_le_rk_add_excess]; simp [excess_of_ge₂]
  rw [Sys.hull_eq_div, Sys.rank_mul, v.rank_pad fits, pad, sys_mul T.on_space (T.on_K ..) (Class.top _) o, Sys.raw_sys_eq_unnormalisedHull, Sys.rank_sys, inf_top_eq,
    div_le_iff₀ (by positivity)]
  grw [unnormalisedHull_le_add_inf (v.const_space m) q _ (T.K v.pt α ⊔ A), e, excess_le_dist₂ A, near]
  rw [T.rk_space] at sum
  linear_combination (norm := (apply le_of_eq; field)) sum + T.unit * G.vol T.width * (l + rank)

theorem Absorbs.hull_le {X : Sys Ω} (h : v.Absorbs δ T X) (x : X ∈ SteinbergRankThree.Pads.fullSystems v.field) (m : T ∈ v.frames) (f : S.Fits T α) (z : α ≠ 0) (p : 0 < δ)
    (l : 0 ≤ Λ) : X.hull v.const Λ ≤ (1 + δ) * (G.vol T.width / α.area) + (3 * δ + 2 * v.jetVar α X) * Λ := by
  obtain ⟨A, V, -, d, a, o, pos, rfl⟩ := SteinbergRankThree.Pads.exists_off x T.countable
  replace a : v.dom T A := ⟨a, On.compl o d⟩
  have := area_pos.2 z; have := T.unit_pos
  obtain ⟨β, ⟨Y, le, c, big, small⟩, thick, β0⟩ := ((h.relations m p a.2 pos).and <|
    (v.excess_jets_le_area_mul_excess_mark m f a (ε := δ * (T.unit * α.area * exc ⊤ A)) (by positivity)).and Cell.thin_ne_zero).exists
  have := area_pos.2 β0
  have k : exc (v.jets T α A) (T.K v.pt α ⊔ A) ≤ 2 * (T.unit * α.area * v.acts α A A) := v.dist_jets_mark m f a ▸
    (excess_mono₃ le_rfl (sup_le_sup (by simp) inf_le_left)).trans (excess_le_dist₂ _ (T.mark v.pt α A))
  refine (Sys.hull_le_mul v.rich (by simp) (v.over_pad m f z) l).trans ?_
  rw [mul_comm (sys ⊤ A), Sys.hull_eq_div, Sys.rank_mul, v.rank_pad f, pad, sys_mul T.on_space (T.on_K ..) (Class.top _) a.2, Sys.raw_sys_eq_unnormalisedHull, Sys.rank_sys,
    inf_top_eq, jetVar_sys (f.isCell z) a.1, top_inf_eq]
  grw [rawHull_le l c, big, excess_triangle₄ Y (v.jets T α A), k, thick v (.refl _) rfl Y c (by simpa), small, T.rk_space]
  exact le_of_eq (by field)

theorem HasPolynomialWidth.hull_pow_le {Z : ℝ → Sys Ω} (h : v.HasPolynomialWidth Z) (one : Z 1 = sys ⊤ B) (b : v.holder B) {C : ℕ}
    (l : ∀ U ∈ thin G, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ α ∈ U, ε ^ C ≤ α.area ∧ ∀ g, 0 < α g → dist (v.act g B) B ≤ ε) :
    ∃ K ≥ 0, ∃ D : ℕ, ∀ m : ℕ, 0 < m → (sys ⊤ B ^ m).hull v.const ((m + 1) ^ D) ≤ K / (m + 1) * (m + 1) ^ D := by
  obtain ⟨W, h⟩ := h
  obtain ⟨b, H, -, still⟩ := b
  obtain ⟨D, l, two⟩ := ((eventually_inv_pow (l _ ((Maass.thin_support S.nhd_mem).and (thin_le one_pos)))).and (eventually_ge_atTop 2)).exists
  have ov := one ▸ (h 2 le_rfl 1 one_pos).over
  have pos := (Sys.over_sys.1 ov).2.2
  have := S.bound_pos
  obtain ⟨K, k⟩ : ∃ K : ℝ, K = 2 ^ (2 * G.m) + 3 := ⟨_, rfl⟩
  have : 0 < K := by rw [k]; positivity
  refine ⟨(1 + K) * S.bound ^ (2 * G.m) * 2 ^ (2 * G.m + 3) + 3 * K + 6 / exc ⊤ B, by positivity,
    (2 * W + 2) * (2 * G.m) + D * H * (2 * G.m) + D * C + 1, fun m m0 => ?_⟩
  have le : (m : ℝ) ≤ m + 1 := by simp
  have x2 : (2 : ℝ) ≤ m + 1 := by norm_cast; omega
  generalize (m + 1 : ℝ) = x at *
  have sq := pow_le_pow_right₀ (a := x) (by linarith) two
  obtain ⟨α, ⟨s, low⟩, area, near⟩ := l x x2
  obtain ⟨E, s, peak, big, acts⟩ := exists_tiled_cell (fun _ => by positivity) (by positivity) b (still (x ^ D) (by nlinarith)) s
    (area.trans_lt' (by positivity)) (Divisor.peak_le.2 low) near
  grw [G.vol_const, ← area] at big
  have p : 0 < E.area := big.trans_lt' (by positivity)
  have e : S.IsCell E := ⟨s, area_pos.1 p⟩
  obtain ⟨T, t, w⟩ := v.exists_frame (w := fun _ => S.bound * x ^ (2 * W + 2)) fun _ => by positivity
  have absorbs := ((one ▸ h (x ^ 2) (by nlinarith) 1 one_pos).pow m).absorbs (b := x⁻¹) (δ := K / x) t
    ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩ (fun i => by simp only [w]; grw [le, ← S.one_le_bound]; exact le_of_eq (by field_simp; ring))
    (by grw [le, k]; field_simp; linarith)
  have x1 n := one_le_pow₀ (a := x) (n := n) (by linarith)
  grw [absorbs.hull_le (Submonoid.pow_mem _ (by exact ⟨B, b, pos, rfl⟩) m) t ⟨v.subset t, s, fun i => w ▸
    mul_le_mul_of_nonneg_left ((peak i).trans ((inv_le_one_of_one_le₀ (one_le_pow₀ (x1 _))).trans (x1 _))) S.bound_pos.le⟩ e.2 (by positivity) (by positivity),
    v.jetVar_pow_le e ov, jetVar_sys e b, top_inf_eq, le_of_mul_le_mul_left acts p, le, ← sq, w, G.vol_const, ← big,
    show 1 + K / x ≤ 1 + K by grw [div_le_self (by positivity) (by linarith)]]
  simp only [inv_pow, mul_pow, ← pow_mul]
  exact le_of_eq (by field_simp; ring)

end Variety.Var

namespace Functions.Realisation
open Variety.Var
variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn]
  {𝓕 : Functions G Φ E Fn} {𝒯 : Set (Fn.Sub Unit)} {A B : Fn.Sub Unit} {ε : ℝ} {ρ : 𝓕.Realisation}

variable (ρ) in
noncomputable abbrev embAt (s : ℝ) : SitedFieldEmbedding Fn ρ.Ω := ρ.emb.comp (𝓕.act (𝓕.flow fun _ => s))

theorem const_embAt {ι : Type} [Finite ι] {A : Fn.Sub ι} (c : 𝓕.const.range A) (s) : ρ.v.const (ρ.embAt s A) := by
  obtain ⟨A, -, rfl⟩ := c
  simpa using ρ.const_mem _

theorem HasRates.dense (r : ρ.HasRates 𝒯) (A : Fn.Sub Unit) (e : 0 < ε) :
    ∃ B, (ρ.v.holder (ρ.emb B) ∧ ∀ σ : 𝓕.Realisation, σ.HasRates 𝒯 → σ.v.filled σ.embAt B) ∧ dist A B < ε := by
  let C : Class Fn := ⟨fun B => ρ.v.holder (ρ.emb B) ∧ ∀ σ : 𝓕.Realisation, σ.HasRates 𝒯 → σ.v.filled σ.embAt B, by simp,
    fun a b => ⟨by simpa using Class.inf _ a.1 b.1, fun σ r => Class.inf _ (a.2 σ r) (b.2 σ r)⟩,
    fun a => ⟨by simpa using Class.map _ a.1, fun σ r => Class.map _ (a.2 σ r)⟩,
    fun a => ⟨by simpa using Class.comap _ a.1, fun σ r => Class.comap _ (a.2 σ r)⟩⟩
  have const {ι : Type} [Finite ι] {X : Fn.Sub ι} (c : 𝓕.const.range X) : C.closure X :=
    C.le_closure ⟨holder_const (ρ.const_emb c), fun _ _ => filled_const _ (const_embAt c)⟩
  refine Class.closure_iff.1 (SubField.adjoin_le_class C.closed_closure (fun _ _ _ => const) (fun g ⟨φ, X, x⟩ => ?_) (r.generates.ge (X := A) trivial)) ε e
  obtain z | p := (exc_nonneg ⊤ (𝓕.act φ X)).eq_or_lt'
  · simp [top_unique (excess_eq_zero₂.1 z)]
  refine C.le_closure ⟨by simpa using (r.rates x φ).mem_holder (ρ.mem _) g, fun σ r => HasPolynomialWidth.filled _ ?_⟩
  convert Variety.Var.HasRates.hasPolynomialWidth_sys σ.embAt (r.rates x φ) (fun _ => σ.mem _) p using 2 with s
  simpa using sys_perm g ⊤ (σ.embAt s (𝓕.act φ X))

theorem HasRates.exists_tame [IsRich E] (r : ρ.HasRates 𝒯) (b : HasBalls G) (p : 0 < exc ⊤ A) (e : 0 < ε) :
    ∃ B, 0 < exc ⊤ B ∧ dist A B ≤ ε * exc ⊤ A ∧ ∃ X ∈ 𝓕.tame 𝒯, sys ⊤ B = X := by
  have δ := half_pos (lt_min p (mul_pos e p))
  obtain ⟨B, ⟨⟨f, H, H0, still⟩, filled⟩, d⟩ := r.dense A δ
  have c : Continuous fun g => 𝓕.translate (ρ.aut.symm g) B := (𝓕.translate.continuous B).comp ρ.aut.symm.continuous
  obtain ⟨𝒦, n, near, k⟩ := local_compact_nhds (c.tendsto' 1 B (by simp) (Metric.closedBall_mem_nhds B δ))
  obtain ⟨μ, C, _, m, l⟩ := SteinbergRankThree.HasBalls.exists_measure b n
  obtain ⟨W, w, o⟩ := Site.exists_large (eventually_on B)
  obtain ⟨u, Z, uniform, q, z, dZ, i⟩ := SteinbergRankThree.IsEnergyMinimisingPair.exists_label 𝓕.const.rich_range w
  replace o : On Zᶜ B := On.mono o dZ.subset_compl_right
  have a : Averages u Z fun g => 𝓕.translate (ρ.aut.symm g) B := ⟨uniform, i, c.stronglyMeasurable, by simpa⟩
  replace d := (dist_triangle_right ..).trans_lt (add_lt_add_of_lt_of_le d (a.dist_const_le μ o (m.mono fun _ m => near m)))
  have image (σ : 𝓕.Realisation) s : ∃ u' : Label σ.Ω ℝ, u'.In σ.v.const.toClass ∧ Averages u' Z (fun g => σ.v.act (σ.aut (ρ.aut.symm g)) (σ.embAt s B)) ∧
      σ.embAt s (mean μ u fun g => 𝓕.translate (ρ.aut.symm g) B) = mean μ u' fun g => σ.v.act (σ.aut (ρ.aut.symm g)) (σ.embAt s B) := by
    simpa [𝓕.act_translate, σ.emb_translate] using exists_mean_emb μ a (σ.embAt s) (C := σ.v.const.toClass) fun V => const_embAt (q V) s
  generalize (mean μ u fun g => 𝓕.translate (ρ.aut.symm g) B) = M at d image
  rw [add_halves, lt_min_iff] at d
  have pos : 0 < exc ⊤ M := by linarith [excess_triangle₄ ⊤ M A, excess_le_dist₂ M A, dist_comm A M, d.1]
  refine ⟨M, pos, d.2.le, ⟨_, M, trivial, pos, rfl⟩, ?_, rfl⟩
  have slim (σ : 𝓕.Realisation) (r : σ.HasRates 𝒯) : σ.v.HasPolynomialWidth fun s => sys ⊤ (σ.embAt s M) := by
    obtain ⟨C, h⟩ := filled σ r
    obtain ⟨R, c, h⟩ := Site.exists_large h
    obtain ⟨D, small⟩ := (eventually_inv_pow (Ioc_mem_nhdsGT (show 0 < exc ⊤ M / 216 by positivity))).exists
    refine ⟨(D + 2) * C + 2, fun x l s p => ?_⟩
    obtain ⟨T, m, w, off⟩ := σ.v.exists_frame_off (c.union z) (w := fun _ => s * (x ^ (D + 2)) ^ C) fun _ => by positivity
    rw [Set.disjoint_union_right] at off
    obtain ⟨u, q, a, eq⟩ := image σ s
    have rank : exc ⊤ (σ.embAt s M) = exc ⊤ M := by simp [exc]
    refine (Absorbs.within (ε := x⁻¹ / 6) ?_ m (Sys.over_sys.2 ⟨Class.top _, σ.mem _, rank ▸ pos⟩) (by positivity) (by field_simp; linarith) w).mono
      (by linarith) (by grw [show 3 ≤ x ^ 2 by nlinarith]; exact le_of_eq (by ring))
    change σ.v.Absorbs _ T (sys ⊤ (σ.embAt s M))
    rw [eq] at rank ⊢
    exact absorbs_mean μ a q m off.2 (by positivity) (fun _ => (h (x ^ (D + 2)) (le_trans l (le_self_pow₀ (by linarith) (by simp))) s p _
      (σ.v.translate_mem m _) off.1 fun i => (congrFun w i).ge).act m) (rank ▸ pos) (by grw [rank, _root_.pow_add, mul_inv, (small x l).2]; exact le_of_eq (by field))
  refine ⟨?_, by simpa using slim⟩
  obtain ⟨u, q, a, eq⟩ : ∃ u : Label ρ.Ω ℝ, u.In ρ.v.const.toClass ∧ Averages u Z (ρ.v.act · (ρ.emb B)) ∧ ρ.emb M = mean μ u (ρ.v.act · (ρ.emb B)) := by
    simpa using image ρ 1
  obtain ⟨K, K0, D, h⟩ := (slim ρ r).hull_pow_le (B := ρ.emb M) (C := C) (by simp) ⟨ρ.mem _, H, H0, fun x l => by
    filter_upwards [tendsto_conj_plateau k ((still x l).and (plateau_support ρ.S.nhd_mem)), ρ.S.plateau_isCell fun _ => by positivity] with α h e
    exact eq ▸ acts_mean_le μ a z q (fun g => ρ.v.act.mem g f) e (m.mono fun g m => (acts_act_self e.1 (h g m).2 f).trans_le (h g m).1)⟩ fun U t => by
      filter_upwards [l U t, self_mem_nhdsWithin] with δ ⟨α, t, area, h⟩ (p : 0 < δ)
      exact ⟨α, t, area, fun g x => eq ▸ le_of_sq_le_sq (by linarith [dist_act_mean μ a q f (h g x)]) p.le⟩
  obtain ⟨c, big⟩ := exists_nat_ge (4 * D + 1 + K * |Real.log (exc ⊤ M)⁻¹|)
  refine ⟨c, fun ent entropy φ n Y => ?_⟩
  obtain rfl | n0 := n.eq_zero_or_pos
  · simp
  have n1 : (1 : ℝ) ≤ n := mod_cast n0
  have ov : (sys ⊤ M ^ n).Over 𝓕.const.range ⊤ := .pow (Sys.over_sys.2 ⟨Class.top _, trivial, pos⟩) n
  refine (entropy _ Y (Λ := (n + 1) ^ D) (ε := K / (n + 1)) (one_le_pow₀ (by linarith)) ?_).trans (add_le_add_right ?_ _)
  · rw [← map_pow, coe_conj, SubmonoidClass.coe_pow, 𝓕.hull_conj ov, ← ρ.hull_push ov (by positivity)]
    simpa using h n n0
  have s1 := Real.one_le_sqrt.2 n1
  have log : Real.log (n + 1) ≤ 4 * √n := by
    grw [show (n + 1 : ℝ) ≤ (2 * √n) ^ 2 by rw [mul_pow, Real.sq_sqrt] <;> linarith, Real.log_pow, Real.log_le_self (by positivity)]; push_cast; linarith
  rw [SubmonoidClass.coe_pow, Sys.rank_pow, coe_conj, rank_push, Sys.rank_sys, ← inv_pow, Real.log_pow, Real.log_pow]
  grw [log, le_abs_self (Real.log _), ← big, ← mul_assoc (K / _), show K / (n + 1) * n ≤ K by rw [div_mul_eq_mul_div, div_le_iff₀] <;> linarith]
  linear_combination (1 + K * |Real.log (exc ⊤ M)⁻¹|) * s1

end Functions.Realisation
end SteinbergForms
