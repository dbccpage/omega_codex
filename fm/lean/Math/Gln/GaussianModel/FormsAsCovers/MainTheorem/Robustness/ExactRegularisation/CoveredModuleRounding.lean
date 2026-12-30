import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.NearlyRegularQuotient

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open Ranks
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw sec)
open Language.Thick (coh len_coh)
open Transport.Frame (irreg IsSharp)

def IsQuotient {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (σ : Stability D) (F Q : D) : Prop :=
  (∃ A, IsExt A F Q ∧ σ.Between (-(2 * Real.pi / 3)) (Real.pi / 6) A) ∧ σ.Between (-(2 * Real.pi / 3)) (Real.pi / 6) Q

set_option maxHeartbeats 1600000 in
theorem exists_quotient (r : ℕ) [NeZero r] (C : ℝ) (K : ℕ) : ∃ o : ℕ, 2 ≤ o ∧ ∀ᶠ N : ℕ in atTop, ∀ (l : Stage r) {z σ}, IsSharp l.A l.h C z σ →
    l.κ.Small l.A ((N : ℝ)⁻¹ • l.h) → ∀ (𝔸) [Same l.𝔸 𝔸], 𝔸.h = l.h → ∀ {F : l.Cx} {M : l.Mod} (p : coh 0 F ⟶ M), Kind.Has { l.κ with kill := ∅ } l.h F →
    (∀ c ∈ l.window N, irreg F c = 0) → (∀ n ∈ Icc 1 N, l.κ.Inverts M (n • l.h) ∧ ∀ y ∈ l.κ.kill, p.app (n • l.h) ≫ M.act _ (n • l.h + y.g) y.x = 0) →
    ∃ (Q : _) (f : F ⟶ Q), (IsRound l 𝔸 K N p Q ∧ IsQuotient σ ((tw _ _ (o • l.h)).obj F) ((tw _ _ (o • l.h)).obj Q)) ∧ letI i := image.ι (biprod.lift p (cohMap f))
      ∀ c ∈ l.A.nef, K • l.h - c ∈ l.A.nef → irreg F c = 0 → ∀ η : ℝ, (∀ n < N, ∀ a ∈ [(n + 1) • l.h, c + n • l.h], koszulHomologyLength₃ 𝔸 M a ≤ η ∧ len (M.obj a) ≤ rank (p.app a) + η) →
        isoError ((i ≫ biprod.fst).app c) + isoError ((i ≫ biprod.snd).app c) + irreg Q c ≤ N * η := by
  have last {A B : Prop} (a : B → A) (b : B) : A ∧ B := ⟨a b, b⟩
  obtain ⟨n, spanned, big⟩ := (((tendsto_add_atTop_nat 2).eventually (exists_spanned r K)).and (eventually_ge_atTop (3 * r + 2 + K))).exists
  obtain ⟨b, o, N₀, two, -, window⟩ := exists_window r (a := n + 2) (by omega)
  obtain ⟨C, window, one⟩ := ((window C).and (eventually_ge_atTop 1)).exists
  obtain ⟨q, D, D0, spanned⟩ := spanned N₀ C one
  have := cost_twist_constant_pos r 1; have := cost_twist_constant_pos r K; have := Frame.slope_pos r; have := weight_pos r; have := Real.pi_gt_three
  obtain ⟨E, e₁, e₂⟩ := exists_ge_ge (145 * C ^ 2) (100 * C ^ 2 * Frame.slope r * (145 * C ^ 2) + 2 * (5100 * C ^ 4 * cost r 1 * (r + 1)))
  have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  refine ⟨o, two, ?_⟩
  filter_upwards [eventually_ge_atTop (N₀ + K + q + r + 2), large (2 * C), large (145 * C ^ 2), large (E * (1 + 10 * C * (1 + cost r 1))),
    large (1 + (3 + 7 * cost r K * C) * (D * (1 + weight r)))] with N l₀ l₁ l₂ l₃ l₄ l z σ₀ sharp small 𝔸 _ e F M p has reg inv
  have w := window l.toCase l.moves sharp; have st := steady l.moves sharp (o • l.h)
  set σ := σ₀.comap (tw l.𝔸 l.c.R (o • l.h))
  have nef := l.ample.nef; have order := w.order
  have sub : between l.A l.h N₀ ⊆ l.window N := between_mono nef (by omega)
  have ray k m := reg _ (sub (nsmul_between (n := k) nef m))
  have f : σ.Between (-(1 / 5)) (1 / 5) F := ⟨w.above_of fun k m _ l => homologyLength_eq_zero_of_irreg_eq_zero (ray k m) l.ne,
    σ.mass_hi_eq_zero.1 ((σ.mass_nonneg _).antisymm' ((w.hi_le fun k m => pos_le_irreg.trans_eq (ray k m)).trans_eq (mul_zero _)))⟩
  have short := shortExact_kernel (factorThruImage p)
  obtain ⟨T, s⟩ := (w.isRow (nef_sub nef order.2.1)).exists_span w.complete f.mono ((kernel.ι (factorThruImage p)).app ((n + 2) • l.h))
  have zero {c} (m : (n + 2) • l.h - c ∈ l.A.nef) : (kernel.ι (factorThruImage p)).app c ≫ (cohMap T.q).app c = 0 :=
    (w.clean T.above.mono).zero_earlier l.ample (by omega) (kernel.ι (factorThruImage p) ≫ cohMap T.q) (nef_sub nef order.2.1) T.kill m
  have cut := σ.isCut (-(1 / 2)) T.Z
  obtain ⟨A, i, t⟩ := IsTri.cocone (T.q ≫ σ.hiπ (-(1 / 2)) T.Z)
  have low : σ.below (1 / 5) A := (T.tri.octahedral_cocone cut.1 t).choose_spec.choose_spec.1.isExt.below₂ T.below cut.2.mono
  have band := (T.inPhaseInterval_sub_and_quotient f.mono).2.2.between_hi (-(1 / 2))
  have fac c (m : (n + 2) • l.h - c ∈ l.A.nef) : ∃ d, (factorThruImage p).app c ≫ d = (cohMap (T.q ≫ σ.hiπ (-(1 / 2)) T.Z)).app c :=
    have := (shortExact_app short c).epi_g; (shortExact_app short c).exact.desc' _ (by simp [reassoc_of% zero m])
  have loose := (w.loose_cut (κ := l.κ) small.2 cut.cuts ((w.loose_span (κ := l.κ) small.2 T (fun y m => zero (by simpa using small.2 y m)) has s fun y m =>
    have := has.inverts ((n + 2) • l.h) y m; have := (inv (n + 2) (mem_Icc.2 (by omega))).1 y m
    epi_act_left short (by dsimp only; infer_instance) (mono_act (image.ι p) inferInstance)).of_le has fun _ m => m.le₃ T.tri.isExt)).2
  have light {m} (bound : ∀ c ∈ l.window N, len (M.obj c) ≤ m) : 0 ≤ m ∧ size l.h (σ.hi (-(1 / 2)) T.Z) ≤ 145 * C ^ 2 * m := by
    replace bound := bound _ (nsmul_between (n := n + 2) nef (mem_Icc.2 (by omega)))
    have pos := (len_nonneg _).trans bound
    obtain ⟨d, e⟩ := fac _ (nef_sub nef le_rfl)
    refine ⟨pos, ?_⟩
    grw [w.le_mass, w.quot_le t low f.1.mono band.1.mono (fun k m => (ray k m).trans_le pos) (by grw [← e, rank_comp_le_mid, len_image_obj, rank_le_tgt, bound])]
    linarith only
  refine ⟨σ.hi (-(1 / 2)) T.Z, T.q ≫ σ.hiπ (-(1 / 2)) T.Z, last (fun near =>
    ⟨⟨?_, ((w.cut t.isExt low.mono band.1).third t.isExt).mono (by linarith only [l₁, one]), fun k => ?_, fun {δ η m g} s u v d bound thick => ?_,
    _, image.ι (biprod.lift p (cohMap (T.q ≫ σ.hiπ (-(1 / 2)) T.Z))) ≫ biprod.fst, image.ι _ ≫ biprod.snd, ?_, near⟩,
    ⟨_, t.isExt.map (tw _ _ (o • l.h)), (t.isExt.above₁ f.1.mono band.1.mono : σ.above (-(2 * Real.pi / 3)) A), low.mono (θ := Real.pi / 6)⟩, band.1.mono (θ := -(2 * Real.pi / 3)), band.2.mono (θ := Real.pi / 6)⟩)
    fun c u v fc η k => ?_⟩
  · exact ⟨loose.1, fun y m => w.kill_quot (by omega) (fun c m => reg c (sub m)) t low band fac ((small.1 y m).of_le nef (inv_anti₀ (by positivity) l₁))
      ((inv n (mem_Icc.2 (by omega))).2 y m), loose.3⟩
  · exact (light k).2.trans (mul_le_mul_of_nonneg_right l₂ (light k).1)
  · obtain ⟨m0, k⟩ := light bound
    have η0 : 0 ≤ η := by
      linarith only [thick _ (nsmul_between (n := n) nef (mem_Icc.2 (by omega))) (mem_between (one_smul ℝ l.h ▸ d.of_le nef v)), rank_le_tgt (M.act (n • l.h) (n • l.h + g) s)]
    grw [← l₃]
    refine w.loss_of_narrow (le_trans (by positivity) e₁) η0 m0 (by grw [k, e₁]) (fun δ u _ v d => ?_) u v d
    grw [w.loss_quot (by omega) (fun c m => reg c (sub m)) t low band fac st u v d (fun c m => bound c (sub m)) fun c x y => thick c (sub x) (sub y), k, ← e₂]
    linarith only [show 0 ≤ C ^ 4 * Frame.slope r * η by positivity, show 0 ≤ C ^ 4 * cost r 1 * (r + 1) * η by positivity]
  · exact fun k m => inverts_image _ _ (has.inverts _) (inv k m).1 (loose.inverts _)
  have pos := koszulHomologyLength_nonneg₂.trans (k 0 (by omega) _ (.head _)).1
  have flaws {a} (k : ∀ j < r + 2, irreg F (a + j • l.h) = 0 ∧ koszulHomologyLength₃ 𝔸 M (a + j • l.h) ≤ η ∧ len (M.obj (a + j • l.h)) ≤ rank (p.app (a + j • l.h)) + η) :
      koszulHomologyLength₃ 𝔸 (kernel (factorThruImage p)) a ≤ (1 + weight r) * η := by
    rw [← e] at k
    refine (koszulHomologyLength_shortExact_le short).2.2.trans ?_
    grw [defect_coh_le_of_irreg_le fun j l => (k j l).1.le, (defect_le_add_of_isoError_le (η := η) (image.ι p) fun j l => by rw [isoError_eq, rank_of_mono, len_image_obj]; linarith only [(k j l).2.2]).1,
      show koszulHomologyLength₃ 𝔸 M a ≤ η by simpa using (k 0 (by omega)).2.1]
    linarith only
  have main := @spanned l.toCase 𝔸 _ b σ
  rw [e] at main
  obtain ⟨mass, main⟩ := main w (kernel.ι (factorThruImage p)) (fun k m => reg _ (nsmul_between nef (Icc_subset_Icc_right (by omega) m))) T s _ fun n m => flaws fun j _ => by
    rw [mem_Icc] at m; rw [← add_smul]
    exact ⟨reg _ (nsmul_between nef (mem_Icc.2 (by omega))), k (n + j - 1) (by omega) _ (by rw [Nat.sub_add_cancel (by omega)]; exact .head _)⟩
  obtain ⟨h₁, h₂⟩ := main c u v fun n m => flaws fun j _ => by
    rw [add_assoc, ← add_smul]
    refine ⟨?_, k (n + j) (by omega) _ (.tail _ (.head _))⟩
    obtain z | z := (n + j).eq_zero_or_pos
    · simpa [z]
    exact reg _ ⟨by convert add_mem u (nef_sub (m := 1) nef z) using 1; module, by convert add_mem v (nef_sub (m := K + (n + j)) (n := N) nef) using 1; module⟩
  have le : (n + 2) • l.h - c ∈ l.A.nef := nef_trans (nef_sub nef) v
  have h₃ := row_le nef (K := K) ((Dom.of_nef u v).congr (e' := rfl)) (σ.lo (-(1 / 2)) T.Z)
  grw [w.le_mass, mass, ← Tests.Mods.row_shift (n := 1)] at h₃
  have h₄ := (isoError_eq _).ge.trans (isoError_le_row cut.1.rot.choose_spec c)
  have h₅ := irreg_quot T.tri.isExt fc (w.clean T.above.mono (nef_trans (by
    rw [smul_smul]; exact nef_sub nef (order.2.1.trans (Nat.le_mul_of_pos_left _ (by omega)))) le) _ (by simp))
  grw [isoError_image p _ (fac c le).choose_spec, ← l₄, cohMap_comp, GrMod.comp_app]
  linarith only [h₁, h₂, h₃, h₄, h₅, (k 0 (by omega) c (by simp)).2, len_short short c, len_image_obj p c, len_tri T.tri c, coker_le T.tri c, rank_le_src ((cohMap T.i).app c),
    Frame.len_le_irreg (X := T.A) (a := c) one_ne_zero, (irreg_near cut.cuts.1.rot c).1, rank_sylvester ((cohMap T.q).app c) ((cohMap (σ.hiπ (-(1 / 2)) T.Z)).app c),
    (len_nonneg _).trans (len_le_row 0 c ((σ.lo (-(1 / 2)) T.Z)⟦(1 : ℤ)⟧))]

end FormsAsCovers.Summit.Robustness.Exact
