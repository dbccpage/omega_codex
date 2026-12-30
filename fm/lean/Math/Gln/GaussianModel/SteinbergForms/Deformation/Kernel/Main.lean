import Gln.GaussianModel.SteinbergForms.Deformation.Kernel.TypicalPoints
import Gln.GaussianModel.SteinbergForms.Lamination.Cells.Connectedness
import Gln.GaussianModel.SteinbergForms.Variety.Limit
import Gln.GaussianModel.SteinbergForms.Variety.Generic

noncomputable section
namespace SteinbergForms.Deform
open Filter Topology GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half MeasureTheory Set
open SteinbergRankThree (AdicField)

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {O : Set Gd} {η ε : ℝ} {z : Hs₂}

theorem exists_cell (o : IsOpen O) (f : volume O ≠ ⊤) (p : 0 < η) {c : ℝ} (l : c < volume.real O) :
    ∃ β : Cell 𝔾, (∀ u a, (u, a) ∈ β → u ∈ O ∧ a ≤ fun _ => η) ∧ c * η ^ (2 * m) ≤ β.area := by
  obtain ⟨C, sub, cpt, big⟩ := o.measurableSet.exists_isCompact_lt_add f (ENNReal.ofReal_pos.2 (sub_pos.2 l)).ne'
  replace big := ENNReal.toReal_le_add big.le cpt.measure_ne_top (by simp)
  rw [ENNReal.toReal_ofReal (sub_pos.2 l).le] at big
  obtain ⟨g, one, zero, supp, mem⟩ := exists_continuous_one_zero_of_isCompact cpt o.isClosed_compl (disjoint_compl_right_iff_subset.2 sub)
  refine ⟨Cell.cube (G := 𝔾) (.ofFun (fun u => η * g u) (fun u => mul_nonneg p.le (mem u).1) (continuous_const.mul g.continuous)
    (HasCompactSupport.mul_left (f := fun _ => η) supp)), fun u a h => ?_, ?_⟩
  · exact ⟨by_contra fun n => (h.1 0).not_gt ((h.2 0).trans_eq (mul_eq_zero_of_right _ (zero n))), fun j => (h.2 j).le.trans (mul_le_of_le_one_right p.le (mem u).2)⟩
  rw [Cell.area_cube]
  refine le_trans ?_ (setIntegral_le_integral (s := C) (f := fun u : Gd => (η * g u) ^ (2 * m)) (Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (supp.comp_left (g := fun x => (η * x) ^ (2 * m)) (by simp [NeZero.ne m]))) (.of_forall fun u => pow_nonneg (mul_nonneg p.le (mem u).1) _))
  rw [setIntegral_congr_fun (g := fun _ => η ^ (2 * m)) cpt.measurableSet fun u h => by simp [one h], setIntegral_const, smul_eq_mul]
  gcongr; unfold Measure.real at big ⊢; linarith

theorem exists_box {V V' : Set Gd} (a : V ∈ 𝓝 1) (b : V' ∈ 𝓝 1) (p : 0 < η) : ∃ (α : Cell 𝔾) (O : Set Gd), α ≠ 0 ∧ α.supp ⊆ V ∧ (∀ j, α.peak j ≤ η) ∧
    IsOpen O ∧ 1 ∈ O ∧ O ⊆ V' ∧ IsCompact (closure O) ∧ ∀ u ∈ O, ∀ a : Width, a.Pos → (a ≤ fun _ => η / 2) → (u, a) ∈ α := by
  obtain ⟨g, one, supp, sub, mem⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton isOpen_interior
    (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 (inter_mem a b)))
  replace sub := subset_inter_iff.1 (sub.trans interior_subset)
  let f : Profile 𝔾 := (.ofFun (fun u => η * g u) (fun u => mul_nonneg p.le (mem u).1) (continuous_const.mul g.continuous)
    (HasCompactSupport.mul_left (f := fun _ => η) supp))
  have l : {u | 1 / 2 < g u} ⊆ tsupport g := fun u h => subset_tsupport _ (one_half_pos.trans h).ne'
  have o : 1 / 2 < g 1 := by rw [one rfl]; norm_num
  have k (u) (h : 1 / 2 < g u) (a : Width) (q : a.Pos) (l : a ≤ fun _ => η / 2) : (u, a) ∈ Cell.cube f := ⟨q, fun j => (l j).trans_lt (show η / 2 < η * g u by nlinarith)⟩
  exact ⟨_, {u | 1 / 2 < g u}, fun (e : Cell.cube f = 0) => Cell.notMem_zero (e.le (k 1 o _ (fun _ => half_pos p) le_rfl)),
    (Cell.supp_box_subset _ 0).trans ((tsupport_mul_subset_right (f := fun _ => η)).trans sub.1),
    fun j => (Cell.peak_box_le _ j).trans (f.peak_le.2 fun u => mul_le_of_le_one_right p.le (mem u).2), isOpen_lt continuous_const g.continuous, o, l.trans sub.2,
    supp.closure_of_subset l, k⟩

theorem on_cellKer (A : Lam.Framing K) (x ψ) : On A.source.sites (A.source.sub (Lam.cellKer A.label.toCuts x ψ)) := by
  let Q (M : A.label.Sub) := SteinbergRankThree.Lam.Full M ∧ On A.source.sites (A.source.sub M)
  have k {S} (h : ∀ M ∈ S, Q M) : Q (sInf S) := sInf_eq_iInf' S ▸ ⟨.iInf fun M => (h _ M.2).1, A.source.on_sub_iInf (fun M => (h _ M.2).1) fun M => (h _ M.2).2⟩
  suffices Q _ from this.2
  iterate 7 refine k (forall_mem_range.2 fun _ => ?_)
  rw [Lam.comap_pointIdeal ‹_›]; exact ⟨.ker _, A.source.on_sub_ker_app ‹_› (Lam.Cells.isOper_stair ..)⟩

omit [Datum] in
theorem excess_inf_pow_of_sites {ι : Type} [Finite ι] {S : Set Site} {Y : K.Sub ι} {M N : K.Sub Unit} (y : On Sᶜ Y) (a : On S M) (b : On S N) :
    exc (Y ⊓ M.pow ι) (N.pow ι) = rk Y * exc M N := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_assoc, ← ShareLe.pow_inf, rk_inf_pow (On.indep_compl a y).symm, rk_inf_pow (On.indep_compl (Class.inf _ a b) y).symm, mul_sub]

omit [Datum] in
theorem exists_pack {ι : Type} [Finite ι] {S : Set Site} (c : S.Countable) {Z : K.Sub ι} {M : K.Sub Unit} (o : On S M) (l : Z ≤ M.pow ι) :
    ∃ Y ≤ M, ∀ N, On S N → exc Z (N.pow ι) = Nat.card ι * exc Y N := by
  cases isEmpty_or_nonempty ι
  · exact ⟨_, le_rfl, fun N _ => by simpa using excess_eq_zero₂.2 fun _ _ => Lin.Sub.mem_pow.2 isEmptyElim⟩
  obtain ⟨T, t, z⟩ := exists_on Z
  obtain ⟨Φ, p, f⟩ : ∃ Φ : K.Sub (ι ⊕ Unit), IsPacking Φ ∧ On (S ∪ T)ᶜ Φ :=
    let ⟨Φ, p, _⟩ := (IsRich.out (k := K)).packings ι; let ⟨g, o⟩ := exists_on_compl (c.union t) Φ; ⟨_, p.perm g, o⟩
  have e {N : K.Sub Unit} (n : On S N) : pack Φ (N.pow ι) = N := by simpa using p.packs.pack_pow (On.indep_compl (On.inl n) f).symm
  refine ⟨_, (pack_mono l).trans_eq (e o), fun N n => ?_⟩
  conv_rhs => rw [← e n, p.excess_pack_eq_div_card (On.indep_compl (On.inr z) f) (On.indep_compl (Class.pow _ (On.inl n)) f), mul_div_cancel₀ _ (mod_cast Nat.card_pos.ne')]

theorem exists_block {X : Variety K 𝔾 Lam.Point} {W : Frame K 𝔾 Lam.Point} {k} {T : Fin k → _} {ψ φ χ : Fin k → Cell 𝔾} {α} (a : X.Fits W α)
    (f : ∀ j, X.Fits W (φ j) ∧ X.Fits (T j) (φ j) ∧ Disjoint W.sites (T j).sites ∧ (φ j).Margin α (ψ j) ∧ InGraphs (φ j) α (χ j)) {Y} (o : On W.sitesᶜ Y) :
    ∃ Z ≤ W.space, ∀ x N, On W.sites N → W.K x α ≤ N → N ≤ W.space →
      k * exc Z N ∈ Icc (rk (Frame.block T ψ x ⊔ Y) * exc W.space N) (rk (Frame.block T χ x ⊔ Y) * exc W.space N) := by
  choose f g d margin graphs using f
  have le := sup_le (W.diagonals_le_space T φ) (inf_le_right (a := Y))
  obtain ⟨Z, l, e⟩ := exists_pack W.countable W.on_space le
  simp only [Nat.card_prod, Nat.card_fin, Nat.card_unique, mul_one] at e
  refine ⟨Z, l, fun x N n p q => ?_⟩
  have off (ψ) := Frame.on_compl_block d ψ x
  rw [← e N n, ← excess_inf_pow_of_sites (Class.sup _ (off _) o) W.on_space n, ← excess_inf_pow_of_sites (Class.sup _ (off _) o) W.on_space n]
  have mono {A B C : K.Sub (Fin k × Unit)} (h : A ≤ B ⊔ C) : exc A C ≤ exc B C := sub_le_sub_right (rk_mono (sup_le h le_sup_right)) _
  refine ⟨mono ?_, mono ?_⟩
  · rw [sup_inf_pow (On.indep_compl W.on_space (off _)).symm (On.indep_compl W.on_space o).symm, sup_right_comm]
    refine sup_le_sup_right (Generic.pi_le_sup fun j => ?_) _
    have := X.le_D_sup_of_cover (A := 0) (C := α) (f j) (g j) (d j) {1} (by simpa using a.small) (by simpa using a.wide) x (by simpa using margin j)
    grw [inf_comm, ← W.K_zero x, this, inf_le_left, p]
  · rw [sup_comm _ (N.pow _), ← sup_inf_assoc_of_le (x := N.pow _) _ (by gcongr)]
    refine le_inf ?_ le
    grw [W.diagonals_le_block graphs x, p]; order

set_option maxHeartbeats 800000 in
theorem tendsto_typical {I : Type} {𝒰 : Ultrafilter I} {X : Variety K 𝔾 Lam.Point} {t : I → Width} {S : Variety (FieldUltrapower 𝒰 K) 𝔾 (I → Lam.Point)}
    {pt all} (frames : X.frames = Lam.frames K) (lim : S.LimitOf X pt all) (pos : ∀ i, (t i).Pos) (eq : S.frames = Variety.limits 𝒰 t fun _ => X.full)
    (hz : z ∈ region Hs₂ 0) : Tendsto (fun g _ => Lam.place (G.toGc g) z) Length.typical S.generic := by
  simp only [Variety.generic, tendsto_iInf, tendsto_principal]
  intro k U ψ fits Y ε ε0
  choose T mem is using fun j => eq ▸ (fits j).mem
  obtain ⟨δ, δ0, near⟩ := (Frame.eventually_dist_block_lower U ψ (half_pos ε0)).exists_gt
  obtain ⟨δ', δ1, inside⟩ := (eventually_lt_nhds δ0).exists_gt
  obtain ⟨V, hV, η, η0, thin⟩ := Cell.eventually_thin.1 ((Cell.thin_support X.nhd_mem).and ((eventually_all.2 fun j => ((ψ j).inside_lower δ1).margin_right).and
    (eventually_all.2 fun j => Cell.thin_inGraphs ((ψ j).lower δ') (sub_pos.2 inside))))
  obtain ⟨_, ⟨A₀, -⟩, -⟩ := frames ▸ X.exists_frame (w := 1) fun _ => one_pos
  obtain ⟨V', hV', box⟩ := typical_box A₀.label hz
  obtain ⟨α, O, ne, supp, peak, o, one, sub, cpt, inα⟩ := exists_box hV hV' η0
  obtain ⟨small, margin, graphs⟩ := thin α ne supp peak
  simp only [Cell.lower_lower _ δ1.le (sub_pos.2 inside).le, sub_add_cancel] at graphs
  obtain ⟨w, w0, wide, wide'⟩ := ((eventually_gt_atTop 0).and ((eventually_all.2 fun e => eventually_ge_atTop (X.bound * α.peak e)).and
    (eventually_all.2 fun j => eventually_all.2 fun e => eventually_ge_atTop (X.bound * ((ψ j).lower δ').peak e)))).exists
  obtain ⟨Y, ⟨R, cnt, onY⟩, rfl⟩ := exists_ultralimit_eq Y
  have rate := Lam.rate_pos
  choose A width win dis using fun i => Lam.exists_framing_disjoint A₀.label (((pos i).smul (half_pos η0)).smul (by positivity : 0 < w / Lam.rate / (η / 2)))
    (cnt.union (countable_iUnion fun j => (T j i).countable))
  simp only [disjoint_union_left, disjoint_iUnion_left] at dis
  have fit (i) {β : Cell 𝔾} (s : β.supp ⊆ X.nhd) (l : ∀ e, X.bound * β.peak e ≤ w) : X.full.Fits (A i).frame (t i • β) :=
    ⟨X.subset_full (frames ▸ (A i).frame_mem), (Cell.supp_scale_subset ..).trans s, fun e => by
      have := pos i e
      change X.bound * _ ≤ Lam.rate * (A i).w e
      grw [Cell.peak_scale (pos i), width, Pi.mul_apply, mul_left_comm, l]; simp only [Pi.smul_apply, smul_eq_mul]; exact le_of_eq (by field_simp)⟩
  have nhd (j) : ((ψ j).lower δ').supp ⊆ X.nhd := lim.nhd_eq ▸ (Cell.supp_subset (Cell.lower_le_self ..)).trans (fits j).small
  choose Z le block using fun i => exists_block (T := (T · i)) (fit i small wide) (fun j => ⟨fit i (nhd j) (wide' j), (is j).fits (mem j i) (nhd j)
    ((smul_le_smul_of_nonneg_left (Cell.peak_mono (Cell.lower_le_self ..)) (zero_le_one.trans X.one_le_bound)).trans (lim.bound_eq ▸ (fits j).wide)),
    ((dis i).2 j).symm, (margin j).scale _, (graphs j).scale _⟩) (On.compl (onY i) (dis i).1.symm)
  have fin := measure_ne_top_of_subset subset_closure (cpt.measure_ne_top (μ := volume))
  have vol : 0 < volume.real O := ENNReal.toReal_pos (o.measure_ne_zero _ ⟨1, one⟩) fin
  obtain ⟨ν, ν0, tiny⟩ := exists_pos_mul_lt (half_pos ε0) (2 * k)
  obtain ⟨β, inβ, area⟩ := exists_cell o fin (half_pos η0) (sub_lt_self _ (mul_pos ν0 vol))
  filter_upwards [box O sub o ⟨1, one⟩ 𝒰 A _ Z _ (by positivity) (fun i => ⟨(pos i).smul (half_pos η0), width i, win i, le i⟩) ν ν0] with g H y
  have tend (ψ x) : Tendsto (fun i => rk (Frame.block (T · i) (fun j => t i • ψ j) (x i) ⊔ Y i)) 𝒰 (𝓝 (rk (Frame.block U ψ x ⊔ ulim 𝒰 Y))) := by
    have a := fun j => (is j).hasLim_K x (t · • ψ j)
    have b : HasLim Y := ⟨R, cnt, onY⟩
    simp only [Frame.block, (is _).K]; rw [← ultralimit_pi fun i j => (T j i).K (x i) (t i • ψ j), ← ultralimit_sup]; exact tendsto_rk_ultralimit (K := fun _ => K) ..
  suffices rk (Frame.block U ψ y ⊔ ulim 𝒰 Y) ≤ rk (Frame.block U (fun j => (ψ j).lower δ) (fun _ => Lam.place (G.toGc g) z) ⊔ ulim 𝒰 Y) + ε / 2 by
    grw [rk_le_rk_add_excess (Frame.block U (fun j => (ψ j).lower δ) _ ⊔ _) _, excess_sup_right_le, excess_le_dist₂, near] at this
    simp only [exc]; linarith
  refine le_of_tendsto_of_tendsto (tend ..) ((tend ..).add_const _) (H.mono fun i H => ?_)
  let N (x) := (A i).source.sub (Lam.cellKer (A i).label.toCuts x (O ×ˢ Iic ((η / 2) • t i)))
  set c := Lam.cellUnit (A i).label.toCuts * (volume.real O * 𝔾.vol ((η / 2) • t i))
  have unit := Lam.cellUnit_pos (A i).label.toCuts
  have size (x) : exc (A i).frame.space (N x) ∈ Icc ((1 - ν) * c) c := by
    have l : β ≤ α := fun p h => inα _ (inβ _ _ h).1 _ (β.pos' h) (inβ _ _ h).2
    refine ⟨le_trans ?_ ((X.full.exc_K (fit i ((Cell.supp_subset l).trans small) fun e => (wide e).trans'
      (mul_le_mul_of_nonneg_left (Cell.peak_mono l e) (zero_le_one.trans X.one_le_bound))) x).ge.trans
      (excess_mono₃ le_rfl ((A i).source.sub_mono (Lam.cellKer_anti fun p h => ?_)))), ?_⟩
    · have := 𝔾.vol_pos (pos i)
      grw [Cell.area_scale (pos i), Lam.Framing.frame_unit, ← area]
      simp only [c, DimGroup.vol, Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul, mul_pow]; exact le_of_eq (by ring)
    · exact (inβ _ _ (Cell.mem_scale.1 h).2).imp_right fun l e => (div_le_iff₀ (pos i e)).1 (l e)
    · have := (A i).kerDim_le_prod (ψ := 0) (t := (η / 2) • t i) o.measurableSet cpt (by simp) (fun e => by simpa using ((pos i).smul (half_pos η0) e).le) x
      rw [← (A i).frame.K_zero x]
      exact ((A i).excess_sub_eq (Lam.cellKer_anti fun _ h => (Cell.notMem_zero (G := 𝔾) h).elim)).trans_le (this.trans_eq (by
        simp [c, Lam.Lists.mass_singleton (G := 𝔾) fun e => ((pos i).smul (half_pos η0) e).le]))
  have b (x) := block i x (N x) (on_cellKer ..) ((A i).source.sub_mono (Lam.cellKer_le fun u a p h =>
    Cell.mem_scale.2 ⟨pos i, inα u h.1 _ (p.div (pos i)) fun e => (div_le_iff₀ (pos i e)).2 (h.2 e)⟩)) ((A i).source.sub_le _)
  have c0 : 0 < c := mul_pos unit (mul_pos vol (𝔾.vol_pos ((pos i).smul (half_pos η0))))
  have top : rk (Frame.block (T · i) (t i • ψ ·) (y i) ⊔ Y i) ≤ k := (rk_mono le_top).trans (by simp)
  refine le_of_mul_le_mul_right ?_ c0
  linear_combination (mul_le_mul_of_nonneg_left (size _).1 (rk_nonneg _)).trans (b (y i)).1 + (k : ℝ) * H (y i) +
    (b (Lam.place (G.toGc g) z)).2.trans (mul_le_mul_of_nonneg_left (size _).2 (rk_nonneg _)) + ν * c * top + c * tiny

end SteinbergForms.Deform
