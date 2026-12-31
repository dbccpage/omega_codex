import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.ProductJets
import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.Superadditive
import Gln.GaussianModel.SteinbergForms.Lamination.Cells.NeumannInterpolation
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Wronskians.Rank

noncomputable section
namespace SteinbergForms.Lam.Wronskian
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Function Filter Topology MeasureTheory SteinbergForms.Lam.Lists
open SteinbergRankThree (AdicField Bop Jet monomialAt)
open SteinbergRankThree.Lam.Wronskian (Fills decays_only)
open MvPowerSeries (coeff)
open scoped NNReal
open Lin.Sub
variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V : Type} [Fintype V] [DecidableEq V]

open Classical in
theorem sum_steps {φ : Gd → Finset Width} (s : IsStepFunctionCorners (G := 𝔾) φ) {u} (l : ∀ v, (φ v).Nonempty → v ∈ Set.range (onLeaf u)) :
    haarRatio * staircaseArea (G := 𝔾) φ = ∑ T ∈ s.finite.toFinset with T.Nonempty, volume.real (onLeaf u ⁻¹' (φ ⁻¹' {T})) * mass 𝔾 T := by
  obtain ⟨C, c, b⟩ := s.bounded
  have e (v) : mass 𝔾 (φ v) = ∑ T ∈ s.finite.toFinset with T.Nonempty, (φ ⁻¹' {T}).indicator (fun _ => mass 𝔾 T) v := by
    simp +contextual [Set.indicator]
  rw [staircaseArea, funext e, integral_finsetSum _ fun T k => (integrable_indicator_iff (s.fibre T)).2 (integrableOn_const <| measure_ne_top_of_subset
    (fun v (e : _ = _) => b v (e ▸ (Finset.mem_filter.1 k).2)) c.measure_ne_top), Finset.mul_sum]
  refine Finset.sum_congr rfl fun T k => ?_
  rw [integral_indicator_const _ (s.fibre T), volume_onLeaf u, Set.image_preimage_eq_of_subset (s := φ ⁻¹' {T}) fun v (e : _ = _) => l v (e ▸ (Finset.mem_filter.1 k).2)]
  exact (mul_assoc ..).symm

theorem sub_cellsKer (T : DisjointFramings K V) (x A) :
    T.source.sub (cellsKer T.label.toCuts x A) = T.source.space ⊓ ⨆ a, (T a).frame.K (place (x a).1 (x a).2) (A a) := T.sub_jointKer_cells injective_id x A

theorem le_excess_of_isStair (T : DisjointFramings K V) {x : V → LeafGroup × Hs₂} {t : V → Width} {A : V → Cell 𝔾} {φ : V → Gd → Finset Width} {Z s e D h} (p : 0 ≤ h) (o : IsOper D)
    (k : s ∈ T.label.sections T.cocycle) (f : Fills T.label.toCuts (.pi .univ Z) (T.label.app (boxOp (x · |>.2) ({t ·}))) (s + T.label.app D e))
    (z : ∀ a, MeasurableSet (Z a)) (w : ∀ a, Z a ⊆ (T a).label.window) (S : ∀ a, IsStepFunctionCorners (G := 𝔾) (φ a))
    (c : ∀ a u, ∀ τ ∈ φ a u, (u, τ) ∈ A a ∧ τ ≤ t a ∧ u ∈ onLeaf (LeafGroup.toTranslationGroup (x a).1) '' Z a)
    (r : ∀ u : V → Gd, (∀ a, (φ a (u a)).Nonempty) →
      RankLe (fun i f => boxOp (x · |>.2) (fun a => φ a (u a)) i (D i f)) (h * ∏ a, mass 𝔾 (φ a (u a)) / m.factorial ^ 2)) :
    (1 - h) * ∏ a, (T a).frame.unit * staircaseArea (G := 𝔾) (φ a) ≤ exc (T.source.sub (.span _ {s})) (⨆ a, (T a).frame.K (place (x a).1 (x a).2) (A a)) := by
  classical
  let κ := Fintype.piFinset fun a => {T ∈ (S a).finite.toFinset | T.Nonempty}
  let Y (k : V → Finset Width) (a) := onLeaf (LeafGroup.toTranslationGroup (x a).1) ⁻¹' (φ a ⁻¹' {k a})
  have M (k) : MeasurableSet (.pi .univ (Y k)) := .univ_pi fun a => measurable_onLeaf _ ((S a).fibre _)
  have N (k : κ) (a) := Finset.mem_filter.1 (Fintype.mem_piFinset.1 k.2 a)
  choose u U using fun (k : κ) a => (S a).finite.mem_toFinset.1 (N k a).1
  have le (k : κ) : Set.univ.pi (Y k) ⊆ .pi .univ Z := Set.pi_mono fun a _ g (e : _ = _) =>
    let ⟨τ, n⟩ := (N k a).2; (isOpenEmbedding_onLeaf _).injective.mem_set_image.1 (c a _ τ (e ▸ n)).2.2
  have E := T.source.excess_sub_eq_realModuleDim (.span _ {s}) (cellsKer T.label.toCuts x A)
  rw [inf_eq_right.2 ((Submodule.span_singleton_le_iff_mem ..).2 k), sub_cellsKer, excess_eq_rank_sub_rank_inf₂, ← inf_assoc, inf_eq_left.2 (T.source.sub_le _), ← excess_eq_rank_sub_rank_inf₂] at E
  rw [E]
  refine le_of_eq_of_le (congrArg _ ?_) (SteinbergRankThree.Lam.Wronskian.le_realDim_of_generates_jets (L := T.label.toCuts) (s := s) (e := e) p (fun k : κ => M k)
    (fun k j n => Set.disjoint_left.2 fun g x y => n (Subtype.ext (funext fun a => (x a trivial).symm.trans (y a trivial))))
    (fun k => isProjection_boxOp (x · |>.2) k) o (fun k => by simpa only [U] using r (u k) fun a => (U k a).symm ▸ (N k a).2)
    (fun v => (f v).imp fun b f k => ?_) fun k v n => ?_)
  · have v (a) : (T a).frame.unit * staircaseArea (G := 𝔾) (φ a) = (T a).label.unit / m.factorial ^ 2 * (haarRatio * staircaseArea (G := 𝔾) (φ a)) := by
      rw [Framing.frame_unit, Lam.cellUnit]; ring
    simp only [v, fun a => sum_steps (S a) fun v ⟨τ, n⟩ => Set.image_subset_range _ _ (c a v τ n).2.2, Finset.mul_sum]
    rw [Finset.prod_univ_sum, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Set.inter_eq_left.2 (show _ ⊆ T.label.window from (le k).trans (Set.pi_mono fun a _ => w a))]
    simp only [Measure.real, volume_pi_pi, ENNReal.toReal_prod, show T.label.unit = ∏ a, (T a).label.unit from rfl, ← Finset.prod_mul_distrib, Y]
    exact Finset.prod_congr rfl fun _ _ => by ring
  · have B : T.label.app (boxOp (x · |>.2) k) * T.label.app (boxOp (x · |>.2) ({t ·})) = T.label.app (boxOp (x · |>.2) k) := by
      rw [← Jets.app_comp (isOper_boxOp ..) (isOper_boxOp ..)]
      refine Jets.app_congr ((isOper_boxOp ..).comp (isOper_boxOp ..)) (isOper_boxOp ..) ?_
      filter_upwards [eventually_all.2 fun a => Below.jets (T := k.1 a) (T' := {t a}) (fun τ n => ⟨_, by simp, (c a _ τ ((U k a).symm ▸ n)).2.1⟩) m] with i l f _
      exact expand_eq_iff.2 fun d n => coeff_expand (mem_piJets.2 fun a => l a (mem_piJets.1 n a))
    have E (s) : T.label.only (.pi .univ (Y k)) (T.label.app (boxOp (x · |>.2) k) s) = (T.label.only (.pi .univ (Y k)) * T.label.app (boxOp (x · |>.2) k))
        (T.label.only (.pi .univ Z) (T.label.app (boxOp (x · |>.2) ({t ·})) s)) := by
      rw [Module.End.mul_apply, ← only_app (.pi .univ Z) (isOper_boxOp ..), only_only (M k) (.univ_pi z), Set.inter_eq_left.2 (le k),
        ← Module.End.mul_apply (T.label.app _), B]
    rw [E, E v, ← f, map_smul]
  rw [only_app _ (isOper_boxOp ..)]
  refine box_eq_zero fun τ l => ?_
  simpa using mem_cellsKer.1 n 1 τ _ (M k) fun g y a => by simpa [shift, onLeaf] using (c a _ _ (Eq.ge (y a trivial) (l a))).1

theorem exists_local {s : ℝ} (p : 0 < s) : ∃ B, ∀ {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]
    (T : Framing K) {ψ : Cell 𝔾} {U} x, IsOpen U → Sparse B U → ψ.supp ⊆ U → 1 ∈ ψ.supp → s • ψ.peak ≤ T.w →
    ∃ N ∈ 𝓝 (1 : Gd), ∀ φ ≤ ψ, φ.supp ⊆ N → ∀ χ ≤ ψ, Disjoint φ χ → T.frame.unit * φ.area ≤ exc (T.frame.K x χ) (T.frame.K x φ) := by
  refine (exists_generator Unit p).imp fun B H σ K _ _ _ T ψ U x o sparse sub one wide => ?_
  obtain ⟨g, y, w, rfl⟩ : ∃ g y, g ∈ T.label.window ∧ place g y = x :=
    let ⟨_, _, a, b, _⟩ := Cells.exists_places T.label.isOpen_window T.label.nonempty; ⟨_, _, a x, b x⟩
  obtain ⟨N, n, l⟩ := compact_open_separated_mul_left ψ.isCompact_supp o sub
  refine ⟨_, inter_mem (inv_mem_nhds_one _ n) (show onLeaf (LeafGroup.toTranslationGroup g) '' T.label.window ∈ 𝓝 1 by
    simpa [onLeaf] using (isOpenEmbedding_onLeaf (LeafGroup.toTranslationGroup g)).image_mem_nhds.2 (T.label.isOpen_window.mem_nhds w)), fun φ a small χ b d => ?_⟩
  let F : DisjointFramings K Unit := ⟨fun _ => T, Subsingleton.pairwise⟩
  let Z := {h | ∃ τ, (onLeaf (LeafGroup.toTranslationGroup g) h, τ) ∈ φ}
  have z : MeasurableSet Z := by
    simp only [Z, Set.ofPred_exists]; exact (isOpen_iUnion fun τ => φ.isOpen.preimage ((continuous_onLeaf _).prodMk continuous_const)).measurableSet
  have z' := MeasurableSet.univ_pi fun _ : Unit => z
  have near {h δ} (k : h ∈ Z) (e : shift g h δ ∈ ψ.supp) : shift g g δ ∈ U := by
    simpa [shift, onLeaf, mul_assoc] using l (Set.mul_mem_mul (Set.mem_inv.1 (small (Cell.mem_supp k.choose_spec)).1) e)
  obtain ⟨-, f, D, G, far⟩ := H (fun _ => y) (Δ := {δ | shift g g δ ∈ U}) F.source (sparse _ _) (by simpa [shift] using sub one)
    (Cell.peak_pos.2 (by rintro rfl; simp at one)) (fun _ => wide) z' fun γ h u v c => near (u c trivial) (by
      simpa [shift, onLeaf, smul_G] using Cell.mem_supp (a (v c trivial).choose_spec))
  have k := series_mem_cellsKer (x := fun _ => (g, y)) (A := fun _ => χ) (decays_only D z') <| mem_cellsKer.2 fun δ τ Y m c => by
    rw [only_only m z']
    obtain e | ⟨h, u, v⟩ := (Y ∩ .pi .univ fun _ => Z).eq_empty_or_nonempty
    · simp [e]
    have c := c h u ()
    refine only_mem (m.inter z') (iSup_mono (fun _ => boxIdeal_anti (by simp) (Cell.le_peak (b c))) (far δ ?_ fun _ => near (v () trivial) (Cell.mem_supp (b c))))
    rintro rfl
    obtain ⟨t, v⟩ := v () trivial
    have p : (t ⊓ τ ()).Pos := fun j => lt_min (Cell.pos v j) (Cell.pos c j)
    exact Cell.disjoint_def.1 d _ _ (Cell.mem_of_le v p inf_le_left) (by simpa [shift, onLeaf] using Cell.mem_of_le c p inf_le_right)
  replace k := (F.source.sub_mono ((Submodule.span_singleton_le_iff_mem ..).2 k)).trans ((sub_cellsKer ..).trans_le inf_le_right)
  rw [iSup_unique] at k
  refine le_of_tendsto ((φ.tendsto_area_lower.mono_left (nhdsWithin_le_nhds (s := .Ioi 0))).const_mul _) (eventually_mem_nhdsWithin.mono fun ε e => ?_)
  obtain ⟨S, i, c, -, l, -⟩ := exists_stair (ψ := φ) ⟨ε, e, le_rfl⟩
  have := le_excess_of_isStair F (x := fun _ => (g, y)) (A := fun _ => φ) (e := 0) le_rfl .zero (Label.series_mem _) (by rw [map_zero, add_zero]; exact G.fills) (fun _ => z)
    (fun _ h ⟨_, k⟩ => (isOpenEmbedding_onLeaf _).injective.mem_set_image.1 (small (Cell.mem_supp k)).2) (fun _ => i)
    (fun _ u τ k => ⟨c u τ k, Cell.le_peak (a (c u τ k)), by obtain ⟨h, -, rfl⟩ := (small (Cell.mem_supp (c u τ k))).2; exact ⟨h, ⟨τ, c _ τ k⟩, rfl⟩⟩)
    fun _ _ r p => .of_forall fun _ => .of_forall fun i => ⟨∅, by rw [zero_mul] at p; simp only [Finset.card_empty, Nat.cast_zero]; positivity, by simp [boxOp, ← Pi.zero_def]⟩
  grw [l, ← show _ ≤ T.frame.K (place g y) χ from k]
  exacts [by rwa [sub_zero, one_mul, Fintype.prod_unique, iSup_unique] at this, T.frame.unit_pos.le]

theorem exists_onto {s : ℝ} (p : 0 < s) : ∃ V ∈ 𝓝 (1 : 𝔾), ∀ {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K],
    ∀ T ∈ frames K, ∀ ψ : Cell 𝔾, ψ.supp ⊆ V → s • ψ.peak ≤ T.width →
    ∀ x, exc T.space (T.K x ψ) = T.unit * ψ.area := by
  obtain ⟨B, H⟩ := exists_local (div_pos p rate_pos)
  have key {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (T : Framing K)
      {ψ : Cell 𝔾} {U} (o : IsOpen U) (S : Sparse B U) (l : ψ.supp ⊆ U) (w : (s / rate) • ψ.peak ≤ T.w) (x) :
      T.frame.unit * ψ.area ≤ exc T.frame.space (T.frame.K x ψ) := by
    refine Cell.le_of_local (f := fun ψ => exc T.frame.space (T.frame.K x ψ)) (fun _ _ _ => by dsimp only; gcongr) (by simp) T.frame.unit_pos.le fun u k => ?_
    refine (H T (ψ := ψ.about u⁻¹) (u • x) (o.preimage (by fun_prop)) (S.translate 1 u) (fun v a => l (by simpa [Cell.supp_about_eq] using a))
      (by simpa [Cell.supp_about_eq]) (by simpa)).imp fun N => .imp_right fun h φ a n χ b d => ?_
    have := h _ (Cell.about_mono a _) n _ (Cell.about_mono b _) (Cell.disjoint_def.2 fun _ _ x y => Cell.disjoint_def.1 d _ _ (Cell.mem_about.1 x) (Cell.mem_about.1 y))
    have e (φ : Cell 𝔾) : T.frame.K (u • x) (φ.about u⁻¹) = T.frame.K x φ := by rw [Frame.K_smul, Cell.about_about, inv_mul_cancel, Cell.about_one]
    rw [e, e, Cell.area_about] at this
    simp only [excess_eq_rank_sub_rank_inf₂, inf_eq_right.2 (T.frame.K_le ..)] at this ⊢
    rw [Frame.K_sup, inf_comm]; linarith
  obtain ⟨U, ⟨n, o⟩, S⟩ := (nhds_basis_opens (1 : Gd)).smallSets.eventually_iff.1 (eventually_sparse B)
  refine ⟨U, o.mem_nhds n, ?_⟩
  rintro σ K _ _ _ _ ⟨T, g, rfl⟩ ψ l w x
  refine (Frame.excess_space_le₂ ..).antisymm (ψ.area_translate g ▸ key T (o.preimage (by fun_prop)) ((S fun _ => id).translate g⁻¹ 1)
    (fun v a => Set.mem_of_eq_of_mem (s := U) (mul_one _) (l ((Cell.supp_translate_eq g ψ).le a))) (fun j => ?_) x)
  rw [Cell.peak_translate, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_le_iff₀' rate_pos]; exact w j

end SteinbergForms.Lam.Wronskian
