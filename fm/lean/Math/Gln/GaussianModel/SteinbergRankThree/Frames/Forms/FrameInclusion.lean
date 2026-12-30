import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.FrameInclusion.TransferSeries
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.FrameInclusion.GenericPoint
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Frame
import Gln.GaussianModel.SteinbergRankThree.Frames.ReaderField.GenericTranslates

noncomputable section

namespace SteinbergRankThree.Lam
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms Half Filter Topology MeasureTheory Cuts Exchange

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

theorem DisjointFramings.onto_of_dim_le (T : DisjointFramings K Bool) {Z : Bool → Set G} {m y t} {A : T.label.Sub} (o : ∀ a, MeasurableSet (Z a)) (p : 0 < t)
    (q : ∀ a, 0 < volume.real (Z a ∩ (T a).label.window)) (l : A ≤ T.label.sections T.cocycle)
    (h : let E := T.label.only (.pi .univ Z) * T.label.app (jets y t m); dim (LinearMap.range E) ≤ dim (A.map E)) :
    let B (a) := (T a).source.sub (LinearMap.ker ((T a).label.jetsOn (Z a) (m a • y) t))
    T.source.space ≤ T.source.sub A ⊔ (B false ⊔ B true) ∧
      ∀ a, exc (T a).source.space (B a) = (T a).label.unit * volume.real (Z a ∩ (T a).label.window) * (t ^ 2 / 2) := by
  intro B
  let E := T.label.only (.pi .univ Z) * T.label.app (jets y t m)
  let r (a) := (T a).label.unit * volume.real (Z a ∩ (T a).label.window) * (t ^ 2 / 2)
  have pos (a) : 0 < r a := by have := (T a).label.unit_pos; have := q a; positivity
  have le (a) : exc (T a).source.space (B a) ≤ r a := by
    rw [← (T a).source.sub_top, (T a).source.excess_sub_ker_eq_rdim_map]
    exact (realModuleDim_mono₂ (dim_range_jetsOn_ne_top _ (o a) p.le _) LinearMap.map_le_range).trans_eq (realModuleDim_range_jetsOn _ (o a) p.le _)
  have ker : T.source.sub (LinearMap.ker E) = T.source.space ⊓ (B false ⊔ B true) :=
    (Label.Source.sub_ker_pi (fun a => (T a).source) T.disjoint o fun a => isOper_taylorPoly (.expo t) (m a • y)).trans
      (congrArg _ (iSup_bool_eq.trans (sup_comm ..)))
  have h₁ : r false * r true ≤ exc (T.source.sub A) (T.source.sub (LinearMap.ker E)) := by
    rw [T.source.excess_sub_ker_eq_rdim_map, inf_eq_right.2 l]
    refine le_trans (Eq.ge ((T.label.rdim_range_of_isProjection (.univ_pi o) (.onFactors fun a => isProjection_hs p.le (m a • y))).trans ?_))
      (ENNReal.toReal_mono (dim_map_ne_top (dim_ne_top_of_le T.source.dim_ne_top l) _) h)
    rw [DisjointFramings.label, T.apart.window_pi, ← Set.pi_inter_distrib, Measure.real, volume_pi_pi]
    simp [r, Measure.real]; ring
  have space : T.source.space = (T false).source.space ⊓ (T true).source.space := by rw [T.space_eq, iInf_bool_eq, inf_comm]
  have h₂ : exc T.source.space (T.source.sub (LinearMap.ker E)) ≤ exc (T false).source.space (B false) * exc (T true).source.space (B true) := by
    have b (a) : B a ≤ (T a).source.space := (T a).source.sub_le _
    have c (a) : On (T a).source.sites (B a) := (T a).source.on_sub_ker_app (o a) (isOper_taylorPoly (.expo t) _)
    have d := T.disjoint Bool.false_ne_true
    have k := sup_le (inf_le_inf_left (T false).source.space (b true)) (inf_le_inf_right (T true).source.space (b false))
    refine (excess_mono₃ space.le (ker ▸ space ▸ le_inf k (sup_comm .. |>.trans_le (sup_le_sup inf_le_left inf_le_right)))).trans_eq ?_
    rw [excess_of_ge₂ k, excess_of_ge₂ (b _), excess_of_ge₂ (b _), (On.indep (T _).source.on_space (T _).source.on_space d).rk_inf,
      isProduct_inf.rk_sup ?_ ?_ ?_ (b false) (b true)]
    · ring
    all_goals refine On.indep ?_ ?_ d <;> first | exact c _ | exact Label.Source.on_space _
  have h₃ := excess_mono₃ (T.source.sub_le A) (le_refl (T.source.sub (LinearMap.ker E)))
  have eq (a) : exc (T a).source.space (B a) = r a := (le a).antisymm <| by
    cases a <;> nlinarith [le true, le false, pos true, pos false, exc_nonneg (T true).source.space (B true), exc_nonneg (T false).source.space (B false)]
  refine ⟨le_trans (b := T.source.sub A ⊔ T.source.sub (LinearMap.ker E)) (excess_eq_zero₂.1 (le_antisymm ?_ (exc_nonneg ..)))
    (sup_le_sup_left (ker.trans_le inf_le_right) _), eq⟩
  rw [eq, eq, excess_of_ge₂ (T.source.sub_le _)] at h₂
  rw [excess_eq_rank_sub_rank_inf₂] at h₁
  rw [excess_of_ge₂ (sup_le (T.source.sub_le _) (T.source.sub_le _))]
  linarith [rk_sup_add_inf (T.source.sub A) (T.source.sub (LinearMap.ker E))]

theorem DisjointFramings.feeds (T : DisjointFramings K Bool) (h : Bool → 𝔾) (lt : (T false).w < (T true).w) :
    ((T false).frame.translate (h false)).Feeds ((T true).frame.translate (h true)) := by
  obtain ⟨y, -⟩ := exists_vertex
  obtain ⟨δ, Z, r, t, p, box, H⟩ := exists_map T h lt y
  choose o sub mem vol using box
  have pos : 0 < r := vol true ▸ ENNReal.toReal_pos ((o _).measure_ne_zero _ (.of_image ⟨_, mem _⟩))
    (measure_ne_top_of_subset ((sub _).trans subset_closure) (T true).label.bounded.measure_ne_top)
  replace vol (a) : volume.real (Z a ∩ (T a).label.window) = r := by rw [Set.inter_eq_left.2 (sub a), vol]
  use point y
  have near : {u : 𝔾 | h true * u ∈ onLeaf (toGt (δ true)) '' Z true} ∈ 𝓝 1 :=
    (((isOpenEmbedding_onLeaf _).isOpenMap _ (o _)).preimage (continuous_const_mul _)).mem_nhds (by simpa using mem true)
  filter_upwards [thin_support near, thin_le p] with β small low U n
  obtain ⟨Φ, sec, large, H⟩ := H U n
  obtain ⟨onto, ranks⟩ := T.onto_of_dim_le (o · |>.measurableSet) p (by simpa [vol]) (Submodule.map_le_iff_le_comap.2 fun s _ => sec s) large
  have d (a : Bool) := T.disjoint (Bool.not_ne_self a)
  choose e off _ idem range using fun a => Bop.exists_proj_off (T !a).source.countable
    (On.compl ((T a).source.on_sub_ker_app (o a).measurableSet (isOper_taylorPoly (.expo t) (unitMat (δ a) • y))) (d a))
  replace idem (a x) : (e a).val ((e a).val x) = (e a).val x := DFunLike.congr_fun ((map_mul Bop.val ..).symm.trans (congrArg Bop.val (idem a))) x
  have ker (a) : (1 - e a).val.ker = (T a).source.sub (LinearMap.ker ((T a).label.jetsOn (Z a) (unitMat (δ a) • y) t)) :=
    Eq.trans (by ext x; simpa [sub_eq_zero] using ⟨fun h => ⟨x, h.symm⟩, fun ⟨_, h⟩ => h ▸ (idem ..).symm⟩) (range a)
  have rank (a) : exc (T a).source.space (1 - e a).val.ker = (T a).label.cellUnit * (r * t ^ 2 / haarRatio) := by
    have := haarRatio_pos
    rw [ker]; refine (ranks a).trans ?_
    rw [vol, cellUnit]; field_simp
  replace off (a) : (1 - e a).On (T !a).source.sitesᶜ := .sub .one (off a)
  have space : T.source.space = (T false).frame.space ⊓ (T true).frame.space := by rw [T.space_eq, iInf_bool_eq, inf_comm]; rfl
  have sends {A B : T.label.Sub} (h : ∀ s ∈ T.label.sections T.cocycle, s ∈ A → Φ s ∈ B) :
      T.source.sub A ≤ (T.source.code (Φ T.source.sec)).val.preimage (T.source.sub B) :=
    (T.source.sub_sections_inf A).ge.trans ((T.source.sub_mono (A := T.label.sections T.cocycle ⊓ A) (B := B.comap Φ) fun s m => h s m.1 m.2).trans
      ((T.source.sub_comap T.source (sec _) B).trans_le inf_le_right))
  refine Frame.feedsAt_of_product (f := (T.source.code (Φ T.source.sec)).val) (d true) (by have := haarRatio_pos; positivity) (off false) (off true)
    (rank false) (rank true) (by simp [idem]) (by simp [idem]) ((ker _).trans_le (Label.Source.sub_le ..)) ((ker _).trans_le (Label.Source.sub_le ..))
    ?_ (fun x ψ φ l => ?_) ?_
  · have := (Label.Source.sub_ker_factor (fun a => (T a).source) T.disjoint true (o true).measurableSet
      (isOper_taylorPoly (.expo t) (unitMat (δ true) • y))).ge.trans (sends (B := ⊥) fun s m => (H s m).1)
    rw [T.source.sub_bot] at this
    rw [ker]
    exact le_trans (le_inf ((inf_le_inf_left _ (Label.Source.sub_le ..)).trans space.ge) inf_le_right) this
  · have := sends fun s m => (H s m).2 x ψ φ l
    rw [T.sub_boxKer_single, T.sub_boxKer_single, ← Lin.Map.image_le_iff, space] at this
    exact le_trans (Lin.Map.image_mono _ (le_inf (inf_le_inf_right _ (Frame.K_le ..)) inf_le_left)) (this.trans (inf_le_inf_right _ inf_le_left))
  rw [T.source.sub_map T.source (sec _) le_rfl, T.source.sub_sections, space] at onto
  refine onto.trans (sup_le_sup_left (sup_le_sup (ker false).ge ((Label.Source.sub_sections_inf ..).ge.trans ((T true).source.sub_mono fun s m =>
    cellKer_anti (fun u => ?_) (((T true).label.mem_cellKer_indicator m.1 (point_smul (δ true) y).symm (o _).measurableSet (sub _)).2 m.2)))) _)
  refine Set.le_indicator_apply (fun _ => low _) fun n => (image_eq_zero_of_notMem_tsupport (f := β) fun m => n ?_).le
  simpa only [Set.mem_ofPred_eq, smul_eq_mul, mul_inv_cancel_left] using small m

theorem feeds {T T' : Frame K 𝔾 Point} (m : T ∈ frames K) (m' : T' ∈ frames K) (d : Disjoint T.sites T'.sites) (l : T.width < T'.width) : T.Feeds T' := by
  obtain ⟨⟨F, g, rfl⟩, F', g', rfl⟩ := And.intro m m'
  exact DisjointFramings.feeds ⟨(cond · F' F), fun | false, true, _ => d | true, false, _ => d.symm⟩ (cond · g' g) (lt_of_mul_lt_mul_left l rate_pos.le)

theorem _root_.SteinbergRankThree.Surface.AtGeneric.hasCopies {S₀ : Surface K 𝔾 Point} (X : S₀.AtGeneric) (h : S₀.frames = frames K) : X.v.HasCopies :=
  Surface.Ext.Under.hasCopies ⟨X.const_eq.ge, fun m => X.frames_eq.ge (X.e.mem m)⟩ (X.frames_eq.trans X.image_eq).le fun _ m _ m' => feeds (h ▸ m) (h ▸ m')

end SteinbergRankThree.Lam
