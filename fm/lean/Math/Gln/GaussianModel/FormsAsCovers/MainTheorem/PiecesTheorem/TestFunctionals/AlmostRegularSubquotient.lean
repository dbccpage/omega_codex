import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.AlmostRegularComplex

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Generic
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks
open Language.Thick (coh len_coh)
open Transport.Frame (irreg)
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)

theorem exists_span {r a b N C} {l : Stage r} {σ : Stability l.Cx} {F V} (w : IsWindow l.A l.h a b N C σ) (f : σ.above (-(1 / 5)) F) (v : V ⟶ (coh 0 F).obj (a • l.h)) :
    ∃ T : Robustness.Ranks.Sub σ (At _ _ (a • l.h)) (Q := F) v, Spans σ (At _ _ (a • l.h)) T.w := by
  have c := σ.cuts (1 / 5) F; have row := w.isRow (nef_sub l.ample.nef w.order.2.1); have := Real.pi_gt_three
  obtain ⟨v, e⟩ := row.lift (v := v) (σ.isTri (1 / 5) F) c.above.mono ((len_eq_zero_iff.1 (row.zero c.above)).eq_of_tgt ..)
  obtain ⟨T, s⟩ := row.exists_span w.complete ⟨c.isExt.above₁ (f.mono (θ := -(7 / 4))) c.above, c.below⟩ v
  exact ⟨⟨tri_cone (T.i ≫ σ.loι (1 / 5) F), T.below, (ext_comp rfl).above₂ (T.above.of_iso T.tri.coneIso.symm) (c.above.of_iso (σ.isTri (1 / 5) F).coneIso.symm).mono, T.w,
    by rw [Functor.map_comp, reassoc_of% T.fac, e]⟩, s⟩

theorem len_kernel_obj {r} {l : Stage r} {M V : l.Mod} (g : M ⟶ V) (a) : len (M.obj a) = len ((kernel g).obj a) + rank (g.app a) :=
  (len_short (shortExact_kernel (factorThruImage g)) a).trans (congrArg₂ _ (len_congr ((GrMod.eval _ _ a).mapIso (kernelFactorThruImage g))) (len_image_obj g a))

set_option maxHeartbeats 600000 in
theorem eventually_sub (r K : ℕ) [NeZero r] : ∀ᶠ N : ℕ in atTop, ∀ (l : Stage r) (𝔸) [Same l.𝔸 𝔸], 𝔸.h = l.h → l.κ.Small l.A ((N : ℝ)⁻¹ • l.h) →
    ∀ {F : l.Cx} {M : l.Mod} {η} (φ : M ⟶ coh 0 F) [Mono φ], l.κ.Has l.h F →
      (∀ n ∈ Icc 1 N, (∀ j < 0, F.obj.hl (n • l.h) j = 0) ∧ l.κ.Inverts M (n • l.h) ∧ koszulHomologyLength₃ 𝔸 M (n • l.h) ≤ η) →
      ∃ Q : l.Cx, IsNear l.κ l.h K M Q (N * η) ∧ Frame.Below l.A l.h N 1 Q F := by
  obtain ⟨a, big⟩ := exists_gt (r + 4 + K)
  obtain ⟨b, N₀, C, one, window⟩ := exists_windows r (a := a) (by omega)
  obtain ⟨_, -, q₁, C₁, one₁, near⟩ := exists_near r N₀.succ_pos
  obtain ⟨q₂, clean⟩ := exists_clean r q₁
  have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  have := Real.pi_gt_three; have := cost_twist_constant_pos r N₀
  filter_upwards [eventually_ge_atTop (a + q₁ + q₂ + N₀), large (2 * C), large (8002 * (cost r N₀ * C * (C * C₁)) + C₁)] with N l₀ l₁ l₂ l 𝔸 _ e small F M η φ _ has k
  obtain ⟨σ, w⟩ := window l
  have nef := l.ample.nef; have order := w.order
  replace k {n} (x : 1 ≤ n ∧ n ≤ N) := k n (mem_Icc.2 x)
  have pos := koszulHomologyLength_nonneg₂.trans (k (n := 1) (by omega)).2.2
  obtain ⟨T, s⟩ := exists_span w (w.above_of fun n m => (k (by rw [mem_Icc] at m; omega)).1) (φ.app (a • l.h))
  have zero {c} (m : a • l.h - c ∈ l.A.nef) : φ.app c ≫ (cohMap T.q).app c = 0 :=
    (w.clean T.above.mono).zero_earlier l.ample (by omega) (φ ≫ cohMap T.q) (nef_sub nef order.2.1) T.kill m
  have hasA := (w.has_of_gap (small.mono nef (inv_anti₀ (by positivity) l₁)) T.tri.isExt has (w.loose_span (κ := l.κ) small.2 T
    (fun y m => zero (by simpa using small.2 y m)) has.loose s fun y m => have := (k (n := a) (by omega)).2.1 y m; inferInstance) T.below T.above).1
  replace near := @near l.toCase 𝔸 _
  rw [e] at near
  obtain ⟨O, j, o, q, inside, -, near⟩ := near l.ample φ (clean l.toCase l.ample fun n m => (k (by rw [mem_Icc] at m; omega)).1)
  replace near n (m : 1 ≤ n ∧ n ≤ N₀) := near η (fun n m => ⟨(k (by rw [mem_Icc] at m; omega)).2.2, by simpa [rank_of_mono]⟩) n (mem_Icc.2 (by omega))
  have above {X : l.Cx} (x : Clean l.A (N₀.succ • l.h) 0 X.obj) := w.above_of fun n m => x (nef_sub nef ((mem_Icc.1 m).2.trans N₀.le_succ))
  obtain ⟨P, x, y, first, second⟩ := w.span_near T s j (inside _ (nef_sub nef)) (above o).mono (above q) (fun n m => (near n (mem_Icc.1 m)).1) (near a (by omega)).2
  have main {n} (m : n ∈ Icc 1 K) : irreg T.A (n • l.h) ≤ N * η ∧ len ((coh 0 T.A).obj (n • l.h)) ≤ len (M.obj (n • l.h)) + N * η := by
    rw [mem_Icc] at m
    have h₁ := w.row_le (n := n) (by omega) (cone x); have h₂ := w.row_le (n := n) (by omega) (cone y)
    grw [first] at h₁; grw [(le_add_of_nonneg_right (σ.mass_nonneg _)).trans second] at h₂
    obtain ⟨k₁, k₂⟩ := near n (by omega)
    rw [rank_of_mono] at k₂; grw [← l₂]
    exact ⟨by linarith only [h₁, h₂, k₁, (irreg_near (ext_cone x) (n • l.h)).2, (irreg_near (ext_cone y) (n • l.h)).1, show 0 ≤ cost r N₀ * C * (C * (C₁ * η)) by positivity],
      by linarith only [h₁, h₂, k₂, (abs_le.1 (len_near (ext_cone x) (n • l.h))).2, (abs_le.1 (len_near (ext_cone y) (n • l.h))).1]⟩
  obtain ⟨Z, j, u, eq, -, -, iso⟩ := w.restrict T
  refine ⟨T.A, ⟨hasA, ⟨Z, j, u, fun n m => ?_⟩, fun n m => (main m).1⟩, (w.cut T.tri.isExt T.below.mono T.above).mono (by linarith)⟩
  have le : a • l.h - n • l.h ∈ l.A.nef := nef_sub nef (by rw [mem_Icc] at m; omega)
  have inv := (k (n := n) (by rw [mem_Icc] at m; omega)).2.1
  have := iso _ le (zero le)
  have : Mono (u.app (n • l.h)) := mono_of_mono_fac (h := j.app (n • l.h) ≫ φ.app _) congr(($eq).app (n • l.h)).symm
  refine ⟨⟨fun y o => ?_, inv, hasA.inverts _⟩, (isoError_eq_zero_iff.2 ‹_›).trans_le (by positivity), ?_⟩
  · have l : a • l.h - (n • l.h - y.g) ∈ l.A.nef := sub_add (a • l.h) .. ▸ add_mem le (small.2 y o)
    have := iso _ l (zero l); have := inv y o
    exact IsIso.of_isIso_fac_right (j.comm (_ - y.g) _ y.x)
  · grw [isoError_eq, rank_of_mono, len_congr (asIso (j.app (n • l.h))), (main m).2]; linarith

set_option maxHeartbeats 800000 in
theorem eventually_isNear (r K : ℕ) [NeZero r] : ∀ᶠ N : ℕ in atTop, ∀ (l : Stage r) (𝔸) [Same l.𝔸 𝔸], 𝔸.h = l.h → l.κ.Small l.A ((N : ℝ)⁻¹ • l.h) →
    ∀ {F : l.Cx} {Y M : l.Mod} {η} (φ : Y ⟶ coh 0 F) [Mono φ] (p : Y ⟶ M) [Epi p], l.κ.Has l.h F →
      (∀ n ∈ Icc 1 N, (∀ j < 0, F.obj.hl (n • l.h) j = 0) ∧ (l.κ.Inverts Y (n • l.h) ∧ l.κ.Inverts M (n • l.h)) ∧ koszulHomologyLength₃ 𝔸 M (n • l.h) ≤ η) →
      ∃ Q : l.Cx, IsNear l.κ l.h K M Q (N * η) ∧ ∀ θ ∈ Set.Icc 0 1, l.κ.gauge l.h θ Q ≤ N * l.κ.gauge l.h θ F := by
  obtain ⟨N₁, sub, le⟩ := ((eventually_sub r K).and (eventually_gt_atTop K)).exists
  obtain ⟨a, big⟩ := exists_gt (r + 4 + N₁)
  obtain ⟨b, N₀, C, one, window⟩ := exists_windows r (a := a) (by omega)
  obtain ⟨t, late, q₁, _, -, near⟩ := exists_near r N₀.succ_pos
  obtain ⟨q₂, clean⟩ := exists_clean r q₁
  obtain ⟨D, hD⟩ : ∃ D : ℝ, (r + 2 : ℝ) ^ (t + 1) = D := ⟨_, rfl⟩
  have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  have := Real.pi_gt_three; have := weight_pos r; have D0 : 0 ≤ D := hD ▸ by positivity
  filter_upwards [eventually_ge_atTop (a + t + q₂ + N₀), large (2 * C), large (N₁ * (1 + 2 * weight r * D) + 2 * D), large (2 * N₁ * (4 * C))]
    with N l₀ l₁ l₂ l₃ l 𝔸 _ e small F Y M η φ _ p _ has k
  obtain ⟨σ, w⟩ := window l
  have nef := l.ample.nef; have order := w.order; have short := shortExact_kernel p
  replace k {n} (x : 1 ≤ n ∧ n ≤ N) := k n (mem_Icc.2 x)
  have pos := koszulHomologyLength_nonneg₂.trans (k (n := 1) (by omega)).2.2
  obtain ⟨T, s⟩ := exists_span w (w.above_of fun n m => (k (by rw [mem_Icc] at m; omega)).1) ((kernel.ι p ≫ φ).app (a • l.h))
  have zero {c} (m : a • l.h - c ∈ l.A.nef) : (kernel.ι p ≫ φ).app c ≫ (cohMap T.q).app c = 0 :=
    (w.clean T.above.mono).zero_earlier l.ample (by omega) ((kernel.ι p ≫ φ) ≫ cohMap T.q) (nef_sub nef order.2.1) T.kill m
  have hasZ := (w.has_of_gap (small.mono nef (inv_anti₀ (by positivity) l₁)) T.tri.isExt has (w.loose_span (κ := l.κ) small.2 T
    (fun y m => zero (by simpa using small.2 y m)) has.loose s fun y m => have i := (k (n := a) (by omega)).2.1; have := i.1 y m; have := i.2 y m
      epi_act_left short (by dsimp only; infer_instance) (by dsimp only; infer_instance)) T.below T.above).2
  obtain ⟨O, j, -, q, inside, last, -⟩ := near l.toCase 𝔸 (e ▸ l.ample) (kernel.ι p ≫ φ)
    (e ▸ clean l.toCase l.ample fun n m => (k (by rw [mem_Icc] at m; omega)).1)
  rw [e] at q inside last
  obtain ⟨y, fac⟩ := (tri_cone j).lift T.i (s (w.above_of fun n m => q (nef_sub nef ((mem_Icc.1 m).2.trans N₀.le_succ))).mono _ (by
    rw [Functor.map_comp, reassoc_of% T.fac]; exact inside _ (nef_sub nef)))
  obtain ⟨g, eg⟩ : ∃ g, g = φ ≫ cohMap T.q := ⟨_, rfl⟩
  have dies : (kernel.ι g ≫ p).app (t • l.h) = 0 := by
    obtain ⟨V, ε, _, x, h⟩ : ∃ (V : _) (ε : V ⟶ _) (_ : Epi ε) (x : V ⟶ (coh 0 T.A).obj (t • l.h)), ε ≫ (kernel.ι g ≫ φ).app _ = x ≫ (cohMap T.i).app _ :=
      (exact_tri T.tri (t • l.h)).exact_up_to_refinements ((kernel.ι g ≫ φ).app _)
        (GrMod.congr_app (show (kernel.ι g ≫ φ) ≫ cohMap T.q = 0 by rw [Category.assoc, ← eg, kernel.condition]) _)
    have ei : (cohMap T.i).app (t • l.h) = (cohMap y).app _ ≫ (cohMap j).app _ := GrMod.congr_app ((congrArg cohMap fac).symm.trans (cohMap_comp ..)) _
    obtain ⟨z, k⟩ : ∃ z, z ≫ (kernel.ι p ≫ φ).app (t • l.h) = ε ≫ (kernel.ι g ≫ φ).app _ := ⟨_, Abelian.monoLift_comp _ _ (by
      rw [h, ei, Category.assoc, Category.assoc, last, comp_zero, comp_zero])⟩
    replace k := (cancel_mono (φ.app (t • l.h))).1 ((Category.assoc ..).trans (k.trans (Category.assoc ..).symm))
    exact zero_of_epi_comp ε (((reassoc_of% k) (p.app _)).symm.trans ((z ≫= GrMod.congr_app (kernel.condition p) _).trans comp_zero))
  have lost {n} (m : 1 ≤ n ∧ n ≤ a) : len (M.obj (n • l.h)) ≤ rank (g.app (n • l.h)) + D * η := by
    have x := descend (x := fun n => rank ((kernel.ι g ≫ p).app (n • l.h))) (b := t) (c := r + 2) (by linarith only [r.cast_nonneg (α := ℝ)]) pos (fun n u v y le ih => by
      obtain rfl | v := v.eq_or_lt
      · rw [dies, RamanujanBound.rank_zero]; exact mul_nonneg (by positivity) (pos.trans le)
      grw [rank_earlier (𝔸 := 𝔸), e, ← succ_nsmul, ih _ n.lt_succ_self v, (k (by omega)).2.2]; linarith only [le]) m.1 (by omega)
    replace x : rank ((kernel.ι g).app (n • l.h) ≫ p.app _) ≤ D * η := hD ▸ x
    linarith only [x, rank_sylvester ((kernel.ι g).app (n • l.h)) (p.app _), rank_of_mono ((kernel.ι g).app (n • l.h)), rank_of_epi (p.app (n • l.h)), len_kernel_obj g (n • l.h)]
  have inv {n} (m : 1 ≤ n ∧ n ≤ a) : l.κ.Inverts (image g) (n • l.h) := fun y o =>
    have := (k (n := n) (by omega)).2.1.1 y o; have := hasZ.inverts (n • l.h) y o
    @isIso_of_mono_of_epi _ _ _ _ _ _ (mono_act (image.ι g) inferInstance) (epi_act (factorThruImage g) inferInstance)
  have err {n} (m : 1 ≤ n ∧ n ≤ a) : isoError ((image.ι (biprod.lift p (factorThruImage g)) ≫ biprod.fst).app (n • l.h)) ≤ D * η ∧
      isoError ((image.ι (biprod.lift p (factorThruImage g)) ≫ biprod.snd).app (n • l.h)) ≤ D * η := by
    have := (shortExact_app short (n • l.h)).epi_g
    obtain ⟨d, (h : p.app _ ≫ d = _)⟩ := (shortExact_app short (n • l.h)).exact.desc' ((factorThruImage g).app (n • l.h)) (zero_of_comp_mono ((image.ι g).app _)
      ((GrMod.congr_app (show (kernel.ι p ≫ factorThruImage g) ≫ image.ι g = (kernel.ι p ≫ φ) ≫ cohMap T.q by simp [eg]) _).trans (zero (nef_sub nef m.2))))
    have x := isoError_image (c := n • l.h) p (factorThruImage g) (d := (image.ι p).app _ ≫ d) (by rw [← Category.assoc, ← GrMod.comp_app, image.fac, h])
    grw [rank_of_epi, len_image_obj, lost m] at x
    exact ⟨((le_add_of_nonneg_right (isoError_nonneg _)).trans x).trans_eq (by ring), ((le_add_of_nonneg_left (isoError_nonneg _)).trans x).trans_eq (by ring)⟩
  obtain ⟨Q, n, below⟩ := sub l 𝔸 e (small.mono nef (inv_anti₀ (mod_cast by omega) (mod_cast by omega))) (η := η + weight r * (D * η) + weight r * (D * η)) (image.ι g) hasZ
    fun n m => by
      rw [mem_Icc] at m
      refine ⟨w.clean T.above.mono (by rw [smul_smul]; exact nef_sub nef (le_trans (by omega) (Nat.le_mul_of_pos_left b (by omega)))), inv (by omega), ?_⟩
      grw [(defect_le_add_of_isoError_le (η := D * η) (image.ι (biprod.lift p (factorThruImage g)) ≫ biprod.snd) fun j _ => by rw [e, ← add_smul]; exact (err (by omega)).2).2,
        (defect_le_add_of_isoError_le (η := D * η) (image.ι (biprod.lift p (factorThruImage g)) ≫ biprod.fst) fun j _ => by rw [e, ← add_smul]; exact (err (by omega)).1).1, (k (by omega)).2.2]
  refine ⟨Q, ⟨n.has, NearCommonModule.symm (((n.roof.symm.pull _ fun n m => have x := (k (n := n) (by rw [mem_Icc] at m; omega)).2.1
    ⟨inverts_image p _ x.1 x.2 (inv (by rw [mem_Icc] at m; omega)), (err (by rw [mem_Icc] at m; omega)).2⟩).push _ fun n m =>
      ⟨(k (by rw [mem_Icc] at m; omega)).2.1.2, (err (by rw [mem_Icc] at m; omega)).1⟩).mono (by grw [← l₂]; linarith only)), fun j m => ?_⟩, fun θ m => ?_⟩
  · grw [n.irreg j m, ← l₂]; linarith only [mul_nonneg D0 pos]
  have := Kind.gauge_nonneg (κ := l.κ) (h := l.h) (X := F) m.1
  grw [Kind.gauge_below m nef below, (w.under_cut (κ := l.κ) (η := (l.κ.gauge l.h · F)) T.tri.isExt T.below.mono T.above fun _ _ => le_rfl).2 θ m, ← l₃]
  exact (mul_assoc ..).ge

end FormsAsCovers.Summit.Generic
