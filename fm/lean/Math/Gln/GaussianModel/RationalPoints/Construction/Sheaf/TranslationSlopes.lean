import Gln.GaussianModel.RationalPoints.Construction.Sheaf.Sections
import Gln.GaussianModel.RationalPoints.Construction.Sheaf.TranslationInvertible

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub Rules Filter Topology Grid
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι κ : Type} [Finite ι] [Finite κ] {c : Curve L Z}
  [c.Spectral] [c.spectrum.Growth] {V : Vars c} {F : Axis c} {x D : Axis c → Z → ℝ} {y : c.Point} {A B : L.Sub ι} {φ ψ : Z → ℝ} {w : ℝ}

namespace Vars

theorem exists_axis (V : Vars c) (A B : L.Sub ι) (w : ℝ) : ∃ F : Axis c, w ≤ F.width ∧ Disjoint V.sites F.sites ∧ On F.sitesᶜ A ∧ On F.sitesᶜ B := by
  obtain ⟨S, n, l, a, b⟩ := Site.exists_large ((Site.eventually_subset V.countable).and <| (eventually_on A).and (eventually_on B))
  exact (Axis.exists_wide c n w).imp fun F h => ⟨h.1, h.2.mono_left l, On.compl a h.2.symm, On.compl b h.2.symm⟩

theorem rk_tr_inf_T (d : Disjoint V.sites F.sites) (h : V.SubsheafClass A) : rk (V.tr y x A ⊓ (F.T w).pow ι) = rk (A ⊓ (F.T w).pow ι) := by
  have r : V.Rat ((F.T w).pow ι) := Class.pow _ (rat_of_coef (coef_T d w))
  rw [← (V.tr y x).rk_eq (Class.inf _ (moving_of_subsheaf h) (moving_of_rational r)), PHom.map_inf _ (moving_of_subsheaf h) (moving_of_rational r), tr_rat r]

theorem Fits.h0_bot_tr (f : V.Fits x) (g : y.General) (h : V.Mov A) (b : Bdl A) (w : ℝ) : GaussianFoundations.h0 ⊥ (V.tr y x A) w = GaussianFoundations.h0 ⊥ A w := by
  obtain ⟨F, l, d, o, -⟩ := V.exists_axis A A w
  rw [← F.rk_Γ_T (f.off_tr d h o g) l, ← f.translate_sections_of_bundle d h o g b, rk_tr_inf_T d (subsheaf_sections_of_bundle d h o b), F.rk_Γ_T ⟨alg_of_moving h, o⟩ l]

theorem Fits.ht_tr (f : V.Fits x) (g : y.General) (h : V.Mov A) (b : Bdl A) : Bdl (V.tr y x A) ∧ ht (V.tr y x A) = ht A := by
  simpa using ht_of_h0 (B := V.tr y x A) (c := 1) b (by simpa using PartialRankEmbedding.rk_eq _ h) (by simpa using f.h0_bot_tr g h b)

theorem Fits.bdl_tr_iff₂ (f : V.Fits x) (g : y.General) (h : V.Mov A) (l : A ≤ V.amb.pow ι) : Bdl (V.tr y x A) ↔ Bdl A := by
  refine ⟨fun b => (subbundle_of_h0_bound (c := ht (V.tr y x A)) (.of_forall fun w => ?_)).1, fun b => (f.ht_tr g h b).1⟩
  obtain ⟨F, wide, d, o, -⟩ := V.exists_axis A A w
  have off := f.off_tr d h o g
  obtain ⟨N, n, -, e⟩ := f.exists_tr_eq g (subsheaf_sections_of_bundle (V := f.wide) d (f.moving_translate g h) off.2 b) (by
    grw [PHom.mono _ h (Class.pow _ V.moving_ambient) l, PHom.map_pow _ V.moving_ambient, Lax.map_pow, F.Γ_const (const_of_sh (f.sh_tr g V.subsheaf_ambient))
      (On.compl (f.on_tr g V.moving_ambient subset_rfl V.on_sites_ambient) d.symm)])
  have := F.width_pos
  grw [← F.rk_Γ_T ⟨alg_of_moving h, o⟩ wide, ← (f.tr_le_Γ d h o g n).1 e.le, ← rk_tr_inf_T (y := y) (x := x) d n, e, F.rk_Γ_T off wide, ← le_h0_bot b le_rfl, PartialRankEmbedding.rk_eq _ h]
  linarith

theorem h0_poles {Q : L.Sub Unit} {t : ℝ} (q : GaussianFoundations.IsSubbundlePair A B) (b : Bdl Q) (i : Indep A Q) (j : Indep B Q) (s : SlopesLe 0 ⊥ Q (-t)) (s' : SlopesGe 0 ⊥ Q (-t)) (a : ℝ) :
    |GaussianFoundations.h0 ⊥ (A ⊔ B ⊓ Q.pow ι) (a + t) - GaussianFoundations.h0 ⊥ A (a + t) - rk Q * GaussianFoundations.h0 A B a| ≤ GaussianFoundations.h1 ⊥ A (a + t) := by
  have p := Axis.adds_sup_inf_pow q b i j
  have e : GaussianFoundations.h0 A (A ⊔ B ⊓ Q.pow ι) (a + t) = rk Q * GaussianFoundations.h0 A B a := by
    rw [p.symm.h0_eq, MeasureTheory.integral_congr_ae (g := fun _ => GaussianFoundations.h0 A B a)]
    · simp [slopes_univ (isSubbundlePair_bot b)]
    · filter_upwards [(slopesLe_iff_ae (isSubbundlePair_bot b)).1 s, (slopesGe_iff_ae (isSubbundlePair_bot b)).1 s'] with x l l' using by simp [l.antisymm l']
  have h := h0_step p.isSubbundlePair_tensor (-(a + t))
  have k := GaussianFoundations.h0_sub_h1 ⊥ A (a + t)
  rw [neg_neg] at h; rw [ht_bot, rk_bot] at k
  rw [abs_le]
  constructor
  · linarith [le_h0_bot (bundle_step p.isSubbundlePair_tensor (-(a + t))) (step_le p.isSubbundlePair_tensor _) (a + t)]
  · linarith [h0_subadd (isSubbundlePair_bot q.1) p.isSubbundlePair_tensor (a + t), h1_nonneg (isSubbundlePair_bot q.1) (a + t)]

theorem Fits.h0_tr (f : V.Fits x) (g : y.General) (h : V.Mov A) (k : V.Mov B) (s : GaussianFoundations.IsSubbundlePair A B) : GaussianFoundations.h0 (V.tr y x A) (V.tr y x B) = GaussianFoundations.h0 A B := by
  have s' : GaussianFoundations.IsSubbundlePair (V.tr y x A) (V.tr y x B) := ⟨(f.ht_tr g h s.1).1, (f.ht_tr g k s.2).1, PHom.mono _ h k s.3⟩
  obtain ⟨F, -, d, o, o'⟩ := V.exists_axis A B 0
  have pos := F.width_pos
  refine funext fun a => eq_of_forall_dist_le fun η p => ?_
  have small {X : L.Sub ι} (b : Bdl X) := ((tendsto_h1 (isSubbundlePair_bot b)).comp (tendsto_atTop_add_const_left _ a tendsto_id)).eventually_lt_const (show 0 < η / 4 by positivity)
  obtain ⟨t, t0, e₁, e₂⟩ := ((eventually_gt_atTop 0).and <| (small s.1).and (small s'.1)).exists
  obtain ⟨R, r, principal, m, rfl⟩ := c.spectrum.exists_principal (half_pos pos) t0
  have half : rk (F.K R) = 1 / 2 := mul_left_cancel₀ pos.ne' (by rw [F.rk_K r.profile]; grind)
  have ge : SlopesGe 0 ⊥ (F.K R) (-comass R) := by simpa using F.slopesGe_K r principal.margin (by linarith) le_rfl
  have i {X : L.Sub ι} (o : On F.sitesᶜ X) : Indep X (F.K R) := (On.indep_compl (F.on_K subset_rfl) o).symm
  have u := h0_poles s (F.bundle_kernel r) (i o) (i o') (slopesLe_K F r) ge a
  have v := h0_poles s' (F.bundle_kernel r) (i (f.off_tr d h o g).2) (i (f.off_tr d k o' g).2) (slopesLe_K F r) ge a
  have K : V.Rat ((F.K R).pow ι) := Class.pow _ (rat_K d R)
  have e := f.h0_bot_tr g (Class.sup _ h (Class.inf _ k (moving_of_rational K))) (Bdl.sup s.1 (Bdl.inf s.2 (Bdl.pow (F.bundle_kernel r)))) (a + comass R)
  rw [PHom.map_sup _ h (Class.inf _ k (moving_of_rational K)), PHom.map_inf _ k (moving_of_rational K), tr_rat K] at e
  rw [e, f.h0_bot_tr g h s.1] at v
  simp only [half, abs_le, Real.dist_eq, Function.comp, id] at u v e₁ e₂ ⊢
  constructor <;> linarith

theorem Fits.agree (f : V.Fits D) (g : y.General) (x) : V.Agree f.wide x x (fun Y => V.SubsheafClass Y ∧ Y ≤ V.amb.pow ι) (V.tr y D ·) := by
  have d' := f.wide.lifts x
  have d : V.Lifts x (f.wide.lift x) := ⟨d'.1, d'.2, fun m => by linarith [d'.lt m, f.wide_w m, (f.profile m).mass_nonneg]⟩
  have k := d.fits.of_add (fun _ => f.smooth) (add_comm D _ ▸ f.add d'.fits)
  have e {Y : L.Sub ι} (h : V.SubsheafClass Y) := f.ev_tr g d.fits (f.add d'.fits) (moving_of_subsheaf h)
  have m {Y : L.Sub ι} (h : V.SubsheafClass Y) := d.fits.moving_eval (moving_of_subsheaf h)
  refine agree_of d d' rfl (fun Y h l => ⟨f.sh_tr g h, f.tr_le g (moving_of_subsheaf h) l, PartialRankEmbedding.rk_eq _ (moving_of_subsheaf h), ?_⟩) fun _ _ a b q => ?_
  · rw [e h]; exact (k.bdl_tr_iff₂ g (m h) (d.fits.ev_le (moving_of_subsheaf h) l)).1
  · rw [e a, e b]; exact ⟨⟨(k.ht_tr g (m a) q.1).1, (k.ht_tr g (m b) q.2).1, PHom.mono _ (m a) (m b) q.3⟩, k.h0_tr g (m a) (m b) q⟩

end Vars

theorem h0_value (F : Axis c) (g : y.General) (s : Smooth ψ) (t : Smooth φ) (r : mass ψ + mass φ < w) (l : w < F.width) :
    IsSubbundlePair (F.value y ψ ⊓ (F.K φ ⊓ F.T w)) (F.K φ ⊓ F.T w) ∧
      ∀ a, F.width * h0 (F.value y ψ ⊓ (F.K φ ⊓ F.T w)) (F.K φ ⊓ F.T w) (a + comass φ) = mass ψ * max a 0 := by
  have m := s.profile.mass_nonneg; have pos := F.width_pos
  have q (F : Axis c) (w) : IsSubbundlePair (F.value y ψ ⊓ (F.K φ ⊓ F.T w)) (F.K φ ⊓ F.T w) := ⟨Bdl.inf (by in_class) (F.bundle_kernel_inf_truncation t w), F.bundle_kernel_inf_truncation t w, inf_le_right⟩
  have χ (F : Axis c) {w} (r : mass ψ + mass φ < w) (l : w < F.width) (a) : F.width * (h0 (F.value y ψ ⊓ (F.K φ ⊓ F.T w)) (F.K φ ⊓ F.T w) (a + comass φ) -
      h1 (F.value y ψ ⊓ (F.K φ ⊓ F.T w)) (F.K φ ⊓ F.T w) (a + comass φ)) = mass ψ * a := by
    let V := Vars.one F (w - mass ψ) (by linarith [t.profile.mass_nonneg]) (by linarith)
    have f : V.Fits fun _ => ψ := ⟨fun _ => s, by simpa [V]⟩
    have n : F ∈ V.axes := by simp [V]
    have h := (f.ht_tr g (Vars.moving_K_inf_T n t.profile) (F.bundle_kernel_inf_truncation t _)).2
    have k := (V.tr y fun _ => ψ).rk_eq (Vars.moving_K_inf_T n t.profile)
    rw [f.tr_K g n t.profile, Vars.one_w, sub_add_cancel, inf_assoc] at h k
    have r₁ := F.rk_K_T t.profile l.le
    have r₂ := F.rk_K_T (w := w - mass ψ) t.profile (by linarith)
    rw [max_eq_left (by linarith)] at r₁ r₂
    rw [h0_sub_h1, h, k]
    linear_combination F.ht_K (w := w - mass ψ) t (by linarith) (by linarith) - F.ht_K t (by linarith) l.le + (a + comass φ) * (r₁ - r₂)
  have zero : F.width * h0 (F.value y ψ ⊓ (F.K φ ⊓ F.T w)) (F.K φ ⊓ F.T w) (0 + comass φ) ≤ 0 := by
    refine le_of_forall_gt_imp_ge_of_dense fun η p => ?_
    obtain ⟨δ, p, small⟩ := exists_pos_mul_lt p (mass ψ)
    obtain ⟨a, margin⟩ := Zeros.Spectrum.exists_margin' (S := c.spectrum) t.test p
    have := margin.nonneg.1
    obtain ⟨G, wide, -⟩ := Axis.exists_wide c Set.countable_empty (w + a + 1)
    have K : Matched F G 0 w (F.K φ ⊓ F.T w) (G.K φ ⊓ G.T w) := by simpa using Matched.K (F := F) (G := G) (w := w) .zero t.profile
    have J : Matched F G 0 w (F.value y ψ ⊓ (F.K φ ⊓ F.T w)) (G.value y ψ ⊓ (G.K φ ⊓ G.T w)) := by
      convert (Matched.value g s.profile).inf K using 1
      · simp only [F.K_zero, mass_zero, add_zero]; order
      · order
    have e := χ G (w := w + a) (by linarith) (by linarith) δ
    have z := (h1_quot_le (isSubbundlePair_bot (q G (w + a)).1) (q G _) (δ + comass φ)).trans
      ((G.slopesGe_K t margin (by linarith) (by linarith)).h1_eq (isSubbundlePair_bot (q G _).2) (by linarith)).le
    have := G.width_pos
    have k := J.h0_eq .zero .zero (by simpa using l.le) (by linarith) K (q G w) (0 + comass φ)
    rw [comass_zero, add_zero] at k
    have T := G.T_mono (le_add_of_nonneg_right margin.nonneg.1 : w ≤ w + a)
    grw [k, h0_le_of_inf (q G w) (q G (w + a)) (by order) (by order), h0_mono (q G _) (add_le_add p.le le_rfl)]
    nlinarith
  refine ⟨q F w, fun a => ?_⟩
  obtain n | n := le_total a 0
  · rw [max_eq_right n]; nlinarith [h0_nonneg (q F w) (a + comass φ), h0_mono (q F w) (add_le_add n (le_refl (comass φ)))]
  · rw [max_eq_left n]; nlinarith [h1_nonneg (q F w) (a + comass φ), h1_anti (q F w) (add_le_add n (le_refl (comass φ))), χ F r l 0, χ F r l a]

end GaussianFoundations.Points.Construction
