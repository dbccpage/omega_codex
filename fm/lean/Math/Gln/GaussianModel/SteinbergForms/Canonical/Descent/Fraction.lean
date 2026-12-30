import Gln.GaussianModel.SteinbergForms.Canonical.Descent.Frames
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.GeneralColumns

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Filling Cover.Lengths
open SteinbergRankThree (Bop)
open Filling.Divisor (std)

variable {K : Lin} [Tensor K] [ValuedField K] {θ ε e ρ : ℝ} [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {ι κ : Type} [Fintype ι] [Fintype κ]
  {u v w E : Fin 2 → ℝ} {I : Y.Pt → K.Mod κ} {J : K.Mod κ} {P : Y.Pt → K.Map κ Unit}

variable (Y) in
def size (θ : ℝ) (f : Y.Pt → K.Map ι κ) : ℝ := Y.gauss.mean fun y => clip θ ((f y).act (ball 0)) (ball θ)

theorem Sees.exists_column (h : Sees Y θ I J) (z : ∀ k, 0 < v k) (p : 0 < θ) (e : 0 < ε) {S} (l : S ≤ (lat (Y.frame (std n v))).right κ)
    (k : ∀ E, ((Y.gauss.jet _ E).right κ).act S ≤ J.left _) : ∃ f : Matrix κ Unit (Y.Pt → Bop K), IsMat Y v f ∧
      (∀ k, len (S.map (.pull (k, ·))) (ball θ) ≤ rk (Y.frame (std n v)) * (size Y θ (Bop.val <| f k () ·) + ε)) ∧
      (Y.gauss.mean fun y => clip θ ((valueAt f y).act (ball 0)) (I y)) ≤ ε := by
  obtain ⟨μ, _, f, φ, A, X, ⟨i, g, e₁, rfl⟩, a, rfl, rfl⟩ := h
  obtain rfl := funext e₁
  obtain ⟨s, int, small, big⟩ := a.exists_column (f := g) (D := std n v) (a.len_eq i p).1 (by simpa [Divisor.Ample, -Fin.forall_fin_two]) (by simp) p e l fun E =>
    act_le_iff.2 ((k E).trans (by rw [← preact_left, left_sup, ball_left, ← Lax.map_left]))
  have m : IsMat Y v (s.map (↑)) := fun j _ => ⟨Fibre.integral_iff.1 (int j), (s j ()).2.2⟩
  refine ⟨_, m, fun j => (big j).trans_eq ?_, le_of_eq_of_le ?_ small⟩
  · have i := (IsMat.valued (f := .of fun _ _ : Unit => (s j ()).1) fun _ _ => m j ()).1
    have r := (Reads.bot.len_eq (f := .of fun _ _ : Unit => s j ()) i p).2
    simp only [matrixLattice, Bop.toMap_unit, Lax.map_bot, sup_bot_eq] at r i
    congr 2; refine r.trans (Y.gauss.mean.congr_ae (i.mono fun y i => ?_) (bdd_len θ))
    exact (congrArg (len · _) (inf_eq_left.2 i)).trans (clip_eq_len (le_pole i) le_rfl).symm
  have mul y : matrixLattice ((g * s).map (pointHom y)) = (Bop.toMap (g.map (FilledFibreForms.Rep.point y).φ)).act ((valueAt (s.map (↑)) y).act (ball 0)) := by
    rw [matrixLattice, Matrix.map_mul, Bop.toMap_mul, act_comp]; rfl
  rw [(a.len_eq ((i.and m.valued.1).mono fun y h => (mul y).trans_le ((act_mono _ h.2).trans h.1)) p).2]
  refine Y.gauss.mean.congr_ae ((i.and m.valued.1).mono fun y ⟨i, j⟩ => ?_) (by fun_prop) (bdd_len θ)
  have b := (act_mono _ j).trans i
  rw [mul, inf_eq_left.2 b, clip_eq_len (le_pole j) (act_le_iff.1 (le_sup_of_le_left (act_ball_le i θ))), len_image _ _ _ (torsion b le_sup_left)]

theorem toMap_fromCols (g : Matrix κ Unit (Bop K)) (σ : Matrix κ ι (Bop K)) (f : Matrix (Unit ⊕ ι) Unit (Bop K)) :
    (Bop.toMap (g.fromCols σ)).comp (Bop.toMap f) = (Bop.toMap g).comp (Bop.val (f (.inl ()) ())) + (Bop.toMap σ).comp (Bop.toMap f.toRows₂) := by
  ext; simp [Bop.toMap_apply]

variable (h : Sees Y θ I J) (p : 0 < θ) (int : ∀ᶠ y in Y.gauss.mean.ae, (P y).act (ball 0) ≤ ball (-1))
include h p int

theorem exists_fraction {g : Matrix κ Unit _} {σ : Matrix κ ι _} {a : Matrix Unit ι _} {Γ} (hg : IsMat Y v g) (hσ : IsMat Y v σ) (ha : IsMat Y w a) (pu : ∀ k, 0 < u k)
    (pw : 0 ≤ w) (pe : 0 < e) (few : exc ((Y.frame (std n (u + v))).right κ) Γ ≤ ρ) (jets : ∀ E, ((Y.gauss.jet _ E).right κ).act (sub Γ) ≤ J.left _)
    (kill : (Y.gauss.mean fun y => clip θ ((P y).act (ball 0 ⊓ I y)) (ball θ)) ≤ e) (near : size Y θ (fun y => valueAt a y - (P y).comp (valueAt σ y)) ≤ e) :
    ∃ c s : Y.Pt → Bop K, (Y.Integral (std n u) c ∧ Off Y.sites c) ∧ (Y.Integral (std n (w + u)) s ∧ Off Y.sites s) ∧
      size Y θ (fun y => Bop.val (s y) - (P y).comp ((valueAt g y).comp (Bop.val (c y)))) ≤ 3 * e ∧
      rk (Y.frame (std n u)) * (θ - size Y θ (Bop.val <| c ·) - e) ≤ θ * ρ - len ((onFrames Y u (u + w) a).act (ball 0)) (ball θ) + 2 * e * rk (Y.frame (std n (u + w))) := by
  have hf : IsMat Y v (g.fromCols σ) := fun k => Sum.rec (hg k) (hσ k)
  set L := (lat (Y.frame (std n (u + v)))).right κ with eL
  set H := twist θ L ⊔ sub Γ with eH
  have iL {ι : Type} [Finite ι] u : (lat (Y.frame (std n u))).right ι ≤ ball 0 := by grw [lat_le_ball, ball_right]
  have jH E : H ≤ ((Y.gauss.jet _ E).right κ).submodulePreimage (J.left _) := sup_le (act_le_iff.1 (by
    grw [act_twist, act_right, ← Y.gauss_lattice, Y.gauss.jet_le, lat_le_ball, ← (h.len_eq p 0).1]; simp)) (act_le_iff.1 (jets E))
  have wH : L ≲ H := (within_twist θ L).trans_le le_sup_left
  obtain ⟨f, mf, big, small⟩ := (h.sees_preact hf.valued).exists_column pu p pe (S := (lat (Y.frame _)).right _ ⊓ (onFrames Y u (u + v) (g.fromCols σ)).submodulePreimage H) inf_le_left fun E => by
    rw [← preact_left, ← act_le_iff, ← act_comp, ← hf.jet, act_comp, act_le_iff]; exact (act_le_iff.2 inf_le_right).trans (jH E)
  have mx : IsMat Y u (-f.toRows₂) := fun k j => ⟨(mf _ j).1.neg, (mf _ j).2.neg⟩
  refine ⟨f (.inl ()) (), (a * -f.toRows₂) () (), mf .., ha.mul mx .., ?_, ?_⟩
  · refine (Y.gauss.mean.mono_ae (g := fun y => clip θ ((valueAt a y - (P y).comp (valueAt σ y)).act (ball 0)) (ball θ) +
      (clip θ ((valueAt f y).act (ball 0)) ((valueAt (g.fromCols σ) y).submodulePreimage (I y)) + clip θ ((P y).act (ball 0 ⊓ I y)) (ball θ))) ?_).trans (by
        rw [Weight.map_add, Weight.map_add]; unfold size at near; linarith)
    filter_upwards [int, h.ae, mf.valued.1, mx.valued.1, hf.valued.1, hσ.valued.1, ha.valued.1] with y iP iI i₁ i₂ i₃ i₄ i₅
    have e : Bop.val ((a * -f.toRows₂) () () y) - (P y).comp ((valueAt g y).comp (Bop.val (f (.inl ()) () y))) =
        (valueAt a y - (P y).comp (valueAt σ y)).comp (valueAt (-f.toRows₂) y) + -(P y).comp ((valueAt (g.fromCols σ) y).comp (valueAt f y)) := by
      rw [show Bop.val ((a * -f.toRows₂) () () y) = (valueAt a y).comp (valueAt (-f.toRows₂) y) by rw [← Bop.toMap_mul, Bop.toMap_unit]; simp [Matrix.mul_apply],
        show valueAt (-f.toRows₂) y = -Bop.toMap (f.map (· y)).toRows₂ by ext; simp [Bop.toMap_apply], valueAt, valueAt, valueAt, valueAt, Matrix.fromCols_map, toMap_fromCols]
      ext; simp; abel
    have d : (valueAt a y - (P y).comp (valueAt σ y)).act (ball 0) ≤ ball (-1) := (act_sub_le ..).trans (sup_le (le_pole i₅) (by grw [act_comp, i₄, iP]))
    have m := (act_mono _ i₁).trans i₃
    have b₁ : ((valueAt a y - (P y).comp (valueAt σ y)).comp (valueAt (-f.toRows₂) y)).act (ball 0) ≤ ball (-1) := by grw [act_comp, i₂, d]
    have b₂ : (-(P y).comp ((valueAt (g.fromCols σ) y).comp (valueAt f y))).act (ball 0) ≤ ball (-1) := by grw [act_neg, act_comp, act_comp, m, iP]
    rw [e, clip_eq_len ((act_add_le ..).trans (sup_le b₁ b₂)) le_rfl, clip_eq_len d le_rfl, clip_eq_len (le_pole i₁) (act_le_iff.1 ((act_ball_le i₃ θ).trans iI)),
      clip_eq_len ((act_mono _ inf_le_left).trans iP) le_rfl, ← len_image _ _ _ (torsion m iI)]
    refine (len_add_maps _ _ b₁ b₂).trans (add_le_add (len_mono_left (by grw [act_comp, i₂]) _ (torsion d le_rfl)) ?_)
    rw [act_neg, act_comp, act_comp]; exact len_kill _ iP m iI
  set M := (onFrames Y u (u + v) σ).act (ball 0)
  set G := onFrames Y u (u + v) g
  have wG : G.act ((lat (Y.frame _)).right Unit) ≲ M ⊔ H := wH.mono ((hg.act_frame u).trans_le (hg.act_le u)) le_sup_right
  have a₁ := len_eq_of_le_right ((lat (Y.frame (std n u))).right Unit) (show ball θ ≤ G.submodulePreimage (M ⊔ H) by
    rw [← act_le_iff, act_ball]; exact ((twist θ).mono (hg.act_le u)).trans (le_sup_of_le_right le_sup_left)) (torsion (iL u) le_rfl)
  rw [← len_image _ _ _ wG, hg.act_frame] at a₁
  have a₂ := len_mono_left (hg.act_le u) (M ⊔ H) (wH.trans_le le_sup_right)
  have a₃ := len_eq_of_le_left (hσ.act_le u) H wH
  have a₄ := len_sub_le L (twist θ L) Γ ((Y.frame (std n (u + v))).right κ) p.le le_rfl
  grw [len_of_le (Y := L) (Z := _ ⊔ sub ((Y.frame _).right κ)) (le_sup_of_le_right (by grw [eL, lat_le_sub, Lax.map_right])), few] at a₄
  have a₅ := (hσ.len_jets (le_add_of_nonneg_right pw : u ≤ _) p h).trans_le (len_mono_right M (jH _) ((hσ.act_le u).trans_within wH))
  have a₆ := (Sees.ball.sees_preact ha.valued).len_le (h.sees_preact hσ.valued) p (right_mono (lat_mono (germs_le Y (u := u) (E := u + w))))
  rw [ha.len_eq pw le_rfl p] at a₆
  have a₇ : (Y.gauss.mean fun y => len (ball 0 ⊓ (valueAt σ y).submodulePreimage (I y)) ((valueAt a y).submodulePreimage (ball θ) ⊔ ball θ)) ≤ 2 * e := by
    refine (Y.gauss.mean.mono_ae (g := fun y => clip θ ((valueAt a y - (P y).comp (valueAt σ y)).act (ball 0)) (ball θ) + clip θ ((P y).act (ball 0 ⊓ I y)) (ball θ))
      ?_ (bdd_len θ)).trans (by rw [Weight.map_add]; unfold size at near; linarith)
    filter_upwards [int, hσ.valued.1, ha.valued.1] with y iP i₄ i₅
    have d : (valueAt a y - (P y).comp (valueAt σ y)).act (ball 0) ≤ ball (-1) := (act_sub_le ..).trans (sup_le (le_pole i₅) (by grw [act_comp, i₄, iP]))
    have m : ((P y).comp (valueAt σ y)).act (ball 0 ⊓ (valueAt σ y).submodulePreimage (I y)) ≤ (P y).act (ball 0 ⊓ I y) := by grw [act_comp, act_inf_preact, i₄]
    have b := (act_mono (P y) (inf_le_left (b := I y))).trans iP
    rw [clip_eq_len d le_rfl, clip_eq_len b le_rfl, sup_eq_left.2 (act_le_iff.1 (act_ball_le i₅ θ)), ← len_image _ _ _ (torsion ((act_mono _ inf_le_left).trans i₅) le_rfl)]
    have := len_add_maps (θ := θ) _ _ ((act_mono _ inf_le_left).trans d) (m.trans b)
    rw [sub_add_cancel] at this
    exact this.trans (add_le_add (len_mono_left (act_mono _ inf_le_left) _ (torsion d le_rfl)) (len_mono_left m _ (torsion b le_rfl)))
  replace big := big (.inl ())
  set S := ((lat (Y.frame (std n u))).right (Unit ⊕ ι) ⊓ (onFrames Y u (u + v) (g.fromCols σ)).submodulePreimage H).map (.pull (Sum.inl (), ·))
  have r {N : K.Mod (Fin (Y.dim (std n u)))} (i : N ≤ ball 0) : len (N.right Unit) (ball θ) = len N (ball θ) := by rw [← ball_right, len_right _ _ (torsion i le_rfl)]; simp
  have iS : S ≤ ball 0 := map_le_iff.2 (inf_le_of_left_le ((iL u).trans (ball_le_comap ..)))
  have a₈ := len_mono_left (show (lat (Y.frame _)).right Unit ⊓ G.submodulePreimage (M ⊔ H) ≤ S.right Unit from fun z m => by
    obtain ⟨_, i, b, j, e⟩ := mem_sup.1 ((mem_preact _).1 m.2)
    obtain ⟨x, l, rfl⟩ := (mem_act _).1 ((hσ.act_frame u).ge i)
    refine mem_right.2 fun _ => ⟨fun | (.inl k, i) => z (k, i) | (.inr k, i) => -x (k, i),
      ⟨mem_right.2 (Sum.rec (mem_right.1 m.1) fun k => neg_mem (mem_right.1 l k)), (mem_preact _).2 ?_⟩, by simp⟩
    convert j; rw [eq_sub_of_add_eq' e]; ext; simp [onFrames, G, ← Pi.neg_def, sub_eq_add_neg]) (ball θ) (torsion ((right_mono iS).trans (ball_right 0).le) le_rfl)
  rw [r iS] at a₈; rw [r (lat_le_ball _), len_lat_ball _ p.le] at a₁
  have := rk_nonneg (Y.frame (std n (u + w)))
  linear_combination a₁ + a₂ - a₃ + a₄ + a₅ + a₆ + rk (Y.frame (std n (u + w))) * a₇ + a₈ + big

theorem len_le_numerators [DecidableEq ι] {g : K.Map ι κ} {c : Matrix ι ι _} {s : Matrix Unit ι _} {d} (ig : g.act (ball 0) ≤ ball 0) (og : On Y.sitesᶜ g.graph)
    (hc : IsMat Y v c) (hs : IsMat Y w s) (pv : 0 ≤ v) (l : v ≤ w)
    (ker : (Y.gauss.mean fun y => clip θ (ball 0 ⊓ (P y).submodulePreimage (ball θ)) (I y)) ≤ e)
    (near : size Y θ (fun y => valueAt s y - (P y).comp (g.comp (valueAt c y))) ≤ ε) (unit : θ * Fintype.card ι - d ≤ size Y θ (valueAt c)) :
    len (g.act (ball 0) ⊡ lat (germs Y (u + v) (u + w))) (J.left _) ≤ len ((onFrames Y u (u + w) s).act (ball 0)) (ball θ) +
      θ * Fintype.card ι * (rk (Y.frame (std n (u + v))) - rk (Y.frame (std n u))) + rk (Y.frame (std n (u + w))) * (e + ε + d) := by
  have vg := Valued.const ig og
  have sg := h.sees_preact vg
  set X := (lat (germs Y u (u + w))).right ι with eX
  set X' := (lat (germs Y (u + v) (u + w))).right ι with eX'
  have lX : X ≤ _ := right_mono (lat_mono (germs_le Y))
  have iX u' : (lat (germs Y u' (u + w))).right ι ≤ ball 0 := by grw [lat_le_ball, ball_right]
  have le : (valueOf Y c |>.left _).act X ≤ X' := by
    rw [eX, eX', ← jet_lat Y (le_add_of_nonneg_right (pv.trans l)), ← jet_lat Y (add_le_add le_rfl l), ← act_right, ← act_right, ← act_comp, ← hc.jet, act_comp, hc.act_frame]
    exact act_mono _ (hc.act_le u)
  have b := (sg.len_eq p 0).1
  have a₁ := len_eq_of_le_left le ((g.submodulePreimage J).left _) (within_left (iX _) b)
  have a₂ := len_eq_of_le_left le ((ball θ).left _) (within_left (iX _) le_rfl)
  have a₃ := len_mono_right X' (sup_le_sup_left (left_mono b) ((valueOf Y c |>.left _).act X)) ((within_left (iX _) le_rfl).trans_le le_sup_right)
  rw [len_image _ X _ (within_left (le.trans (iX _)) b), preact_left] at a₁
  rw [len_image _ X _ (within_left (le.trans (iX _)) le_rfl), preact_left] at a₂
  have a₄ := (sg.sees_preact hc.valued).len_le (Sees.ball.sees_preact hs.valued) p lX
  have a₅ := Sees.ball.len_le (Sees.ball.sees_preact hc.valued) p lX
  have r {u'} (l : u' ≤ u + w) : len ((lat (germs Y u' (u + w))).right ι) ((ball θ).left _) = θ * Fintype.card ι * rk (Y.frame (std n u')) := by
    rw [ball_left, ← ball_right, len_right _ _ (by within), ← jet_lat Y l, len_image _ _ _ (by rw [jet_lat Y l]; within), ← len_inf_of_le (lat_le_sub _), inf_comm,
      jet_into Y l, inf_comm, len_inf_of_le (lat_le_sub _), len_lat_ball _ p.le]; simp; ring
  rw [r (add_le_add le_rfl l)] at a₂; rw [r (le_add_of_nonneg_right (pv.trans l))] at a₅; rw [hs.len_eq (pv.trans l) le_rfl p] at a₄
  have a₆ : (Y.gauss.mean fun y => len (ball 0 ⊓ (valueAt c y).submodulePreimage (ball θ)) (ball θ ⊔ ball θ)) ≤ d := by
    refine (Y.gauss.mean.mono_ae (g := fun y => θ * Fintype.card ι - clip θ ((valueAt c y).act (ball 0)) (ball θ)) (hc.valued.1.mono fun y i => ?_) (bdd_len θ)).trans
      (by unfold size at unit; simp; linarith)
    have := len_eq_of_le_right (ball 0) (act_le_iff.1 (act_ball_le i θ))
    rw [len_ball_ball p.le, ← len_image _ _ _ (torsion i le_rfl)] at this
    simp [clip_eq_len (le_pole i)] at this ⊢; linarith
  have a₇ : (Y.gauss.mean fun y => len (ball 0 ⊓ (valueAt s y).submodulePreimage (ball θ)) ((valueAt c y).submodulePreimage (g.submodulePreimage (I y)) ⊔ ball θ)) ≤ ε + e := by
    refine (Y.gauss.mean.mono_ae (g := fun y => clip θ ((valueAt s y - (P y).comp (g.comp (valueAt c y))).act (ball 0)) (ball θ) + clip θ (ball 0 ⊓ (P y).submodulePreimage (ball θ)) (I y))
      ?_ (bdd_len θ)).trans (by rw [Weight.map_add]; exact add_le_add near ker)
    filter_upwards [int, h.ae, (vg.comp hc.valued).1, hs.valued.1] with y iP iI i j
    rw [← preact_comp, sup_eq_left.2 (act_le_iff.1 ((act_ball_le i θ).trans iI))]
    generalize g.comp (valueAt c y) = f at *
    set M := ball 0 ⊓ (valueAt s y).submodulePreimage (ball θ)
    have m : f.act M ≤ ball 0 := (act_mono _ inf_le_left).trans i
    have d : (valueAt s y - (P y).comp f).act (ball 0) ≤ ball (-1) := (act_sub_le ..).trans (sup_le (le_pole j) (by grw [act_comp, i, iP]))
    have t := torsion (θ := θ) ((act_mono _ m).trans iP) le_rfl
    rw [← len_image f M _ (torsion m iI), clip_eq_len d le_rfl, clip_eq_len (le_pole inf_le_left) iI]
    refine (len_triangle _ (ball 0 ⊓ (P y).submodulePreimage (ball θ)) _ (within_inf_iff.2 ⟨m.within, t.imp fun _ k => act_le_iff.1 (by simpa using k)⟩) (torsion inf_le_left iI)).trans
      (add_le_add ?_ le_rfl)
    rw [inf_comm, len_inf_of_le m, ← len_image _ _ _ t, ← len_sup ((valueAt s y - _).act _), ← act_comp]
    refine len_mono_left ?_ _ (sup_within_iff.2 ⟨torsion d le_rfl, .rfl⟩)
    conv_lhs => rw [← sub_sub_cancel (valueAt s y) ((P y).comp f)]
    exact (act_sub_le ..).trans (sup_le (le_sup_of_le_right (act_le_iff.2 inf_le_right)) (le_sup_of_le_left (act_mono _ inf_le_left)))
  have o := on_germs Y (u + v) (u + w)
  have w' := within_left (product_le_ball ig (lat_le_ball (germs Y (u + v) (u + w)))) (h.len_eq p 0).1
  rw [← act_product (U := Y.sites) g _ _ (by sites)] at w' ⊢
  rw [len_image _ _ _ w', preact_left, ball_product, twist_zero]
  have := rk_nonneg (Y.frame (std n (u + w)))
  linear_combination a₁ - a₂ + a₃ + a₄ + a₅ + rk (Y.frame (std n (u + w))) * (a₆ + a₇)

end SteinbergForms.Canonical
