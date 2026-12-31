import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.PoincareSeries
import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.InclusionCriterion
import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.PlateauBoxes
import Gln.GaussianModel.SteinbergForms.Lamination.Labels
import Gln.GaussianModel.SteinbergForms.Frames.ScalarSections.ScalarOperators

noncomputable section
namespace SteinbergForms.Lam.Wronskian
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Function Filter Topology MeasureTheory SteinbergForms.Lam.Lists
open SteinbergRankThree (AdicField Bop Jet monomialAt)
open SteinbergRankThree.Lam.Wronskian (Fills decays_only)
open MvPowerSeries (coeff)
open scoped NNReal
open Lin.Sub SteinbergForms.Wronskian SteinbergForms.Stars
variable [Datum]

variable {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] in
structure Sized (ρ : ℝ) (w : Width) (R : Set Site) (T : Frame K 𝔾 Point) : Prop where
  mem : T ∈ frames K
  width : T.width = w
  sites : T.sites ⊆ R
  rank : ρ ≤ rk T.space

theorem exists_sized {ι : Type} [Finite ι] {w : ι → Width} (p : ∀ i, (w i).Pos) {Z : Set LeafGroup} (o : IsOpen Z) (b : IsCompact (closure Z)) (n : Z.Nonempty) :
    ∃ ρ > 0, ∀ {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K] [HasLabels K] {s : Width} {R : Set Site}, 1 ≤ s → R.Countable ∧ R.Infinite →
      ∃ L : Label K Hs₂ Γ LeafGroup, L.window = Z ∧ ∀ i, ∃ q T, Sized ρ (s * w i) R (Framing.frame ⟨L, rate⁻¹ • (s * w i), q, T⟩) := by
  have top := measure_ne_top_of_subset (μ := volume) subset_closure b.measure_ne_top
  have vol : 0 < volume.real Z := ENNReal.toReal_pos (o.measure_ne_zero _ n) top
  obtain ⟨r, r0, unit, fit⟩ := ((eventually_le_nhds (a := 0) (b := (Fintype.card (Var Hs₂)).factorial / volume.real Z * haarRatio / m.factorial ^ 2)
    (by have := haarRatio_pos; positivity)).and (eventually_all.2 fun i =>
      ((continuous_mul_const (𝔾.vol (w i))).tendsto' 0 0 (zero_mul _)).eventually_le_const one_pos)).exists_gt
  refine (eventually_all.2 fun i => eventually_le_nhds (mul_pos r0 (𝔾.vol_pos (p i)))).exists_gt.imp fun ρ => .imp_right fun small σ K _ _ _ _ s R large inf => ?_
  obtain ⟨L, window, big⟩ : ∃ L : Label K Hs₂ Γ LeafGroup, L.window = Z ∧ r ≤ cellUnit L.toCuts := by
    let : MulAction Γ G := .compHom _ Γ.toG
    have : SMulInvariantMeasure Γ G volume := ⟨fun γ _ _ => measure_preimage_mul _ (Γ.toG γ) _⟩
    have e := G.measurePreserving_toGc.measure_preimage o.nullMeasurableSet
    obtain ⟨L⟩ := HasLabels.out (K := K) Γ (G.measurePreserving_toGc.1 o.measurableSet) (e ▸ o.measure_ne_zero _ n) (e ▸ top)
    obtain ⟨L⟩ := (L.push G.measurePreserving_toGc (fun _ _ => map_mul ..) o.measurableSet).nonempty_labelling Hs₂
    exact ⟨.of L o b n, rfl, unit⟩
  have sp := Width.pos_one.mono large; have sv := 𝔾.vol_pos sp; have u := cellUnit_pos L.toCuts
  have pos (i) := (sp.mul (p i)).smul (inv_pos.2 rate_pos)
  obtain ⟨e, q, -⟩ := L.exists_part (div_pos (div_pos r0 sv) u)
    ((div_le_one u).2 ((div_le_self r0.le (𝔾.vol_one ▸ 𝔾.vol_mono zero_le_one large)).trans big)) Set.countable_empty
  have size (i) : cellUnit (L.shrink e).toCuts * 𝔾.vol (rate • rate⁻¹ • (s * w i)) = r * 𝔾.vol (w i) := by
    rw [← (eq_div_iff sv.ne').1 ((eq_div_iff u.ne').1 q), cellUnit, cellUnit, show (L.shrink e).unit = L.unit * e.op.rank from rfl, smul_inv_smul₀ rate_pos.ne',
      𝔾.vol_mul]; ring
  choose T _ using fun i => (L.shrink e).exists_source (canonical (rate⁻¹ • (s * w i))) ((ENNReal.toReal_le_toReal (Label.dim_sections_ne_top _ _) ENNReal.one_ne_top).1
    ((Carry.relativeDim_sections _ (pos i)).trans_le ((size i).trans_le (fit i)))) Set.countable_empty
  have k := Set.countable_iUnion fun i => (T i).countable
  obtain ⟨φ, inj⟩ := Set.countable_iff_exists_injOn.1 k
  obtain ⟨g, eq⟩ := Site.exists_extend k ((Subtype.val_injective.comp (inf.2.natEmbedding _).injective).comp_injOn inj)
  exact ⟨(L.shrink e).copy g, window, fun i => ⟨pos i, (T i).copy g, Framing.frame_mem _, smul_inv_smul₀ rate_pos.ne' _,
    Set.image_subset_iff.2 fun s y => by simp [eq s (Set.mem_iUnion.2 ⟨i, y⟩)], by rw [Frame.rk_space]; exact (small i).trans (size i).ge⟩⟩

theorem exists_spread (J : Type) [Fintype J] [DecidableEq J] {r : ℝ} (z : 0 < r) {Z : Set LeafGroup} (n : Z ∈ 𝓝 1) : ∃ V ∈ 𝓝 (1 : 𝔾),
    ∀ {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {X : Variety K 𝔾 Point} {t t' q h ε} {E : Set Gd} {α ψ : Cell 𝔾} (_ : Slow σ J t q h)
    (U : DisjointFramings K (Option J)) {W} (p : Width.Pos W) (T : ∀ a, (U a).label.Source (canonical W)), (Pairwise fun a b => Disjoint (T a).sites (T b).sites) →
    frames K ⊆ X.frames → (∀ a, (U a).label.window = Z) → 0 ≤ h → h ≤ 1 → t ≤ t' → q.Pos → r • t' ≤ W → (∀ a, r • t' ≤ (U a).w) →
    (∀ j, W j + (peakDeg m * 2 : ℕ) * q j = ∑ a, (U a).w j + ∑ _ : J, t j / (m + 1)) → IsCompact E → α ≠ 0 → α.peak ≤ t → ψ.peak ≤ t' →
    α.supp ⊆ V ∩ X.nhd → ψ.supp ⊆ V ∩ X.nhd → (∀ u ∈ E, (u, t) ∈ ψ) → (∀ v ∈ α.supp, ∀ u ∈ E, (u, t) ∈ ψ.about v⁻¹) →
    (1 - ε) * ψ.area ^ Fintype.card J < (1 - h) * (volume.real E * 𝔾.vol t) ^ Fintype.card J → ∃ N B f, (∀ R, (∀ a : J, (T a).sites ⊆ R) → On R N ∧ On R B) ∧
      Spread (Framing.frame ⟨_, W, p, T none⟩) (fun a => (U a).frame) α (Option.elim' α fun _ => ψ) .univ ε N B f := by
  obtain ⟨⟨V, v, H⟩, O, o, onto⟩ := And.intro (exists_map J z) (exists_onto (mul_pos rate_pos z))
  refine ⟨_, inter_mem (inter_mem v o) (show onLeaf 1 '' Z ∈ 𝓝 1 by simpa [onLeaf] using (isOpenEmbedding_onLeaf 1).image_mem_nhds.2 n), ?_⟩
  intro σ K _ _ _ X t t' q h ε E α ψ S U W p T d lam window h0 h1 le Q big wide sum c ne thin thick sα sψ top near gain
  let F : DisjointFramings K (Option J) := ⟨fun a => ⟨_, W, p, T a⟩, d⟩
  let L (a : J) := (F a).frame
  obtain ⟨f, space, V', v', H⟩ := H S U (W := fun _ => W) F.source h0 le Q (fun _ => big) wide sum c (fun u k => (sψ (Cell.mem_supp (top u k))).1.1.1)
    ((window none).ge (mem_of_mem_nhds n)) fun a u k => (window a).symm ▸ (sψ (Cell.mem_supp (top u k))).1.2
  have e : F.source.space = (F none).frame.space ⊓ spaces L := by rw [F.space_eq, iInf_option, spaces, Finset.inf_univ_eq_iInf]; rfl
  have sites (R) (l : ∀ a : J, (T a).sites ⊆ R) : On R (spaces L) ∧ On R (kernels L (fun _ => ψ) (place 1 S.y)) :=
    ⟨Class.finsetInf _ fun a _ => On.mono (L a).on_space (l a), Class.finsetSup _ fun a _ => On.mono ((L a).on_K ..) (l a)⟩
  have off := sites (T none).sitesᶜ fun a => (d (Option.some_ne_none a)).subset_compl_right
  have fit {φ} (l : φ ≤ α) : ∀ a : Option J, (Option.elim' φ (fun _ => ψ) a).supp ⊆ V ∩ O ∩ onLeaf 1 '' Z ∩ X.nhd ∧ (Option.elim' φ (fun _ => ψ) a).peak ≤ t' :=
    Option.rec ⟨(Cell.supp_subset l).trans sα, (Cell.peak_mono l).trans (thin.trans le)⟩ fun _ => ⟨sψ, thick⟩
  have full (A : Framing K) (w : r • t' ≤ A.w) {φ} (l : φ ≤ α) (a) := onto _ A.frame_mem _ (fun _ k => ((fit l a).1 k).1.1.2)
    ((mul_smul ..).trans_le (smul_le_smul_of_nonneg_left ((smul_le_smul_of_nonneg_left (fit l a).2 z.le).trans w) rate_pos.le))
  have kernel {φ} (l : φ ≤ α) (x) : f.image ((F none).frame.space ⊓ spaces L ⊓ ((F none).frame.K x φ ⊔ kernels L (fun _ => ψ) (place 1 S.y))) ≤
      kernels (fun a => (U a).frame) (Option.elim' φ fun _ => ψ) x := by
    obtain ⟨g, y, rfl⟩ := exists_place x
    simp only [kernels, Finset.sup_univ_eq_iSup, ← e]
    exact le_trans (f.image_mono ((sub_cellsKer F ..).trans (by rw [iSup_option]; rfl)).ge)
      ((H (Option.elim' φ fun _ => ψ) fun _ => top).1 (fun a => ⟨fun _ k => ((fit l a).1 k).1.1.1, (fit l a).2⟩) (g, y))
  have u := (U none).frame.unit_pos; have w := Finset.prod_pos (s := .univ) fun (a : J) _ => (U a).frame.unit_pos
  have := X.nonempty
  refine ⟨_, _, f, sites, off.1, off.2, ?_, ?_, fun _ => kernel le_rfl _, ?_⟩
  · rw [excess_kernels_eq_prod (L := L) (d.comp_of_injective (Option.some_injective _)), Stars.jets, Fintype.prod_option]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => exc_nonneg ..) fun a _ => (L a).excess_space_le₂ ..) (mul_nonneg u.le α.area_nonneg)
  · rw [← e, spaces, Finset.inf_univ_eq_iInf]; exact space.trans U.space_eq.le
  suffices (1 - h) * (U none).frame.unit * (∏ a : J, (U a).frame.unit * (volume.real E * 𝔾.vol t)) * α.area ≤
      ⨆ x, exc (f.image ((F none).frame.space ⊓ spaces L)) (kernels (fun a => (U a).frame) (Option.elim' α fun _ => ψ) x) by
    refine (exists_lt_of_lt_ciSup (this.trans_lt' ?_)).imp fun _ h => ⟨trivial, h.le⟩
    simp only [Stars.jets, Fintype.prod_option, Option.elim', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← mul_pow]
    linarith [mul_lt_mul_of_pos_left gain (mul_pos (mul_pos u w) (Cell.area_pos.2 ne))]
  refine le_iSup_of_local (S := X) (F := fun φ => kernels (fun a => (U a).frame) (Option.elim' φ fun _ => ψ)) (fun φ l => ?_) off.1
    (fun φ χ l x => Finset.sup_mono_fun fun a _ => Frame.K_anti _ _ (a.rec l fun _ => le_rfl)) 
    (mul_nonneg (mul_nonneg (sub_nonneg.2 h1) u.le) (Finset.prod_nonneg fun a _ => mul_nonneg (Frame.unit_pos _).le (mul_nonneg measureReal_nonneg (𝔾.vol_pos S.pos).le)))
    (fun φ l x => ?_) (fun φ l Y y δ p => ?_) fun g k => ⟨V', v', fun φ l s => ⟨g⁻¹ • place 1 S.y, ?_⟩⟩
  · exact full (F none) big l none
  · exact (kernel l x).trans' (f.image_mono (le_inf (inf_le_inf_right _ (Frame.K_le ..)) (inf_le_of_left_le le_sup_left)))
  · filter_upwards [eventually_excess_kernels_le (fun a => lam (U a).frame_mem) U.disjoint (fun a => (fit l a).1.trans Set.inter_subset_right) Y y p] with x h
    exact h fun a => (full (U a) (wide a) l a x).trans (full (U a) (wide a) l a y).symm
  rw [← φ.area_about g⁻¹]
  refine ((H (Option.elim' (φ.about g⁻¹) fun _ => ψ.about g⁻¹) fun _ => near g k).2 s ((Cell.peak_about ..).trans_le ((Cell.peak_mono l).trans thin))).trans_eq ?_
  rw [← e, kernels, Finset.sup_univ_eq_iSup]
  exact congrArg _ (iSup_congr fun a => by rw [Frame.K_smul]; cases a <;> rfl)

theorem eventually_spread {h ε : ℝ} (z : 0 < h) (l : h < rate / (m + 1)) (e : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ {t : Width} {w : Option (Fin n) → Width} {O},
    t.Pos → (∀ a, (w a).Pos) → O ∈ 𝓝 (1 : 𝔾) → ∃ ρ > 0, ∀ᶠ ψ in 𝔾.plateau t, ∀ᶠ α in 𝔾.thin,
    ∀ {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [HasLabels K] {X : Variety K 𝔾 Point} {s : Width} {R : Option (Fin n) → Set Site},
    frames K ⊆ X.frames → O ⊆ X.nhd → 1 ≤ s → (∀ a, (R a).Countable ∧ (R a).Infinite) → Pairwise (Disjoint on R) →
      ∃ (W : Frame K 𝔾 Point) (U : _ → _) (N B f : _), Sized ρ (s * (n * (rate / (m + 1) - h)) • t) (R none) W ∧ (∀ a, Sized ρ (s * w a) (R a) (U a)) ∧
        (On (⋃ a : Fin n, R a) N ∧ On (⋃ a : Fin n, R a) B) ∧ Spread W U (s • α) (fun a => s • Option.elim' α (fun _ => ψ) a) .univ ε N B f := by
  have rp := rate_pos
  have pd : (0 : ℝ) < (peakDeg m * 2 : ℕ) := by simp [peakDeg]; positivity
  obtain ⟨k, k0, k1, k2⟩ := ((eventually_lt_nhds (a := 0) (b := (ε ⊓ 1) / 2) (by positivity)).and
    (eventually_le_nhds (b := h / rate / 2 / (peakDeg m * 2 : ℕ)) (by positivity))).exists_gt
  rw [lt_div_iff₀' two_pos, lt_inf_iff] at k1
  filter_upwards [eventually_slow k0, eventually_gt_atTop 0] with n slow n0 t w O p pos o
  obtain ⟨c, c1, c0, close, gain⟩ := ((eventually_gt_nhds one_pos).and ((eventually_ge_nhds (sub_lt_self 1 (show 0 < (m + 1) * (h / rate / 2) by positivity))).and
    ((show Continuous fun c : ℝ => (1 - 2 * k) * (c ^ (2 * 𝔾.m) * c) ^ n by fun_prop).tendsto 1 |>.eventually_const_lt (u := 1 - ε) (by simpa using k1.1)))).exists_lt
  obtain ⟨Z, open', one, bounded⟩ := exists_isOpen_mem_isCompact_closure (1 : LeafGroup)
  let x := Option.elim' ((n * (rate / (m + 1) - h)) • t) w
  have P : ∀ a, (x a).Pos := Option.rec (p.smul (mul_pos (by positivity) (sub_pos.2 l))) pos
  obtain ⟨r, r0, wide⟩ := (eventually_all.2 fun a => eventually_all.2 fun j =>
    ((continuous_mul_const (t j)).tendsto' 0 0 (zero_mul _)).eventually_le_const (mul_pos (inv_pos.2 rp) (P a j))).exists_gt
  obtain ⟨V, v, H⟩ := exists_spread (Fin n) r0 (open'.mem_nhds one)
  refine (exists_sized P open' bounded ⟨1, one⟩).imp fun ρ => .imp_right fun sized => ?_
  filter_upwards [plateau_inner p c0 c1, plateau_peak p, plateau_support (t := t) (inter_mem v o)] with ψ ⟨E, compact, top, area⟩ peak sψ
  obtain ⟨N, nhd, near⟩ := compact_open_separated_mul_right compact (ψ.isOpen.preimage (Continuous.prodMk_left (c • t))) top
  filter_upwards [Cell.thin_ne_zero, Cell.thin_peak_le (p.smul c0), Cell.thin_support (inter_mem v o), Cell.thin_support nhd]
    with α ne thin sα tiny σ K _ _ _ _ X s R lam small large inf d
  have sp := Width.pos_one.mono large
  choose L window q T S using fun a => sized K large (inf a)
  have W (a) : r • (s * t) ≤ rate⁻¹ • (s * x a) := fun j => by dsimp; linarith [mul_le_mul_of_nonneg_left (wide a j) (sp j).le]
  let Q (j) := (∑ a, rate⁻¹ * (s j * w a j) + n * (s j * (c * t j) / (m + 1)) - rate⁻¹ * (s j * x none j)) / (peakDeg m * 2 : ℕ)
  have big : (k * n) • (s * c • t) ≤ Q := fun j => by
    have := sp j; have := p j
    refine (le_div_iff₀ pd).2 (le_sub_iff_add_le.2 (le_add_of_nonneg_of_le (Finset.sum_nonneg fun a _ => (q a (some a) j).le) ?_))
    dsimp [x, -Nat.cast_mul]
    nth_grw 1 [c1]; grw [k2, ← close]; apply le_of_eq; field_simp; ring
  obtain ⟨Y⟩ := slow σ _ Q (sp.mul (p.smul c0)) big
  obtain ⟨N, B, f, sites, h⟩ := H (ε := ε) (α := s • α) (ψ := s • ψ) Y ⟨fun a => ⟨_, _, q a (some a), T a (some a)⟩, fun a b n => (d n).mono (S a _).sites (S b _).sites⟩
    (q none none) (T · none) (fun a b n => (d n).mono (S a _).sites (S b _).sites) lam window (by positivity) k1.2.le
    (mul_le_mul_of_nonneg_left (smul_le_of_le_one_left p.le c1.le) sp.le) (((sp.mul (p.smul c0)).smul (by positivity)).mono big) (W _) (fun _ => W _)
    (fun j => by rw [mul_div_cancel₀ _ pd.ne']; simp [x]; ring) compact (Cell.peak_pos.1 (Cell.peak_scale sp α ▸ sp.mul (Cell.peak_pos.2 ne)))
    (Cell.peak_scale sp α ▸ mul_le_mul_of_nonneg_left thin sp.le) (by rw [Cell.peak_scale sp, peak]) (by grw [Cell.supp_scale sp, sα, small])
    (by grw [Cell.supp_scale sp, sψ, small]) (fun u k => (Cell.mul_mem_scale sp).2 (top u k))
    (fun g a u k => Cell.mem_about.2 ((Cell.mul_mem_scale sp).2 (near (Set.mul_mem_mul k (by simpa using tiny (Cell.supp_scale_subset _ _ a)))))) (by
      have := 𝔾.vol_pos sp; have := Cell.area_pos.2 (Cell.peak_pos.1 (peak ▸ p)); have := sub_pos.2 k1.2
      rw [Cell.area_scale sp]
      refine (mul_lt_mul_of_pos_right gain (by positivity)).trans_le ?_
      rw [Fintype.card_fin, mul_assoc, ← mul_pow, 𝔾.vol_mul, 𝔾.vol_smul]; gcongr _ * ?_ ^ _
      grw [mul_mul_mul_comm, area]; exact le_of_eq (by ring!))
  exact ⟨_, _, N, B, f, S none none, fun a => S a (some a), sites _ fun a => (S a _).sites.trans (Set.subset_iUnion (fun a : Fin n => R a) a),
    by convert h using 2 with a; cases a <;> rfl⟩

end SteinbergForms.Lam.Wronskian
