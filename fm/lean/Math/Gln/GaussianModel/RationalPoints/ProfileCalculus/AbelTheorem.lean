import Gln.GaussianModel.RationalPoints.ProfileCalculus.AbelDisjointAxes

noncomputable section
namespace GaussianFoundations.Points.Matched
open Lin.Sub Rules Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} {F G : Axis c} {R φ : Z → ℝ} {w : ℝ}
  {X X' Y Y' : L.Sub ι}

omit [Sheaves L] [Places L] in
private theorem ht_of_h0_shift {a b ν : ℝ} (p : 0 < a) (x : Bdl X') (r : a * rk X = b * rk X') (h : ∀ t, a * h0 ⊥ X (t + ν) = b * h0 ⊥ X' t) :
    Bdl X ∧ a * ht X = b * (ht X' + ν * rk X') := by
  have lim : Tendsto (fun t => t * rk X - h0 ⊥ X t) atTop (𝓝 (b * (ht X' + ν * rk X') / a)) := by
    refine (((((tendsto_sub_h0 x).comp (tendsto_atTop_add_const_right _ (-ν) tendsto_id)).add_const _).const_mul b).div_const a).congr fun t => ?_
    have e := h (t + -ν)
    rw [neg_add_cancel_right] at e; rw [div_eq_iff p.ne']; dsimp; linear_combination e - t * r
  have k := (subbundle_of_h0_bound ((lim.eventually_le_const (lt_add_one _)).mono fun _ => sub_le_comm.1)).1
  exact ⟨k, by rw [tendsto_nhds_unique (tendsto_sub_h0 k) lim, mul_div_cancel₀ _ p.ne']⟩

variable [c.Spectral] [c.spectrum.Growth]

private theorem of_disjoint (h : Matched F G R w X X') (d : Disjoint F.sites G.sites) (r : Smooth R) (l : w + mass R ≤ F.width) (l' : w ≤ G.width) :
    F.width * rk X = G.width * rk X' ∧ (c.spectrum.Principal R → ∀ t, F.width * h0 ⊥ X (t + comass R) = G.width * h0 ⊥ X' t) := by
  obtain z | p := le_or_gt w 0
  · have e := F.rk_K_T r.profile l
    simp [z, F.width_pos.ne'] at e
    obtain ⟨rfl, rfl⟩ : X = ⊥ ∧ X' = ⊥ := by simpa [e, G.T_of_nonpos z] using h.le
    simp [h0_self]
  · obtain ⟨ϑ, t, -, -, -, -, m⟩ := exists_smooth_diagonal (Zeros.Spectrum.Growth.lie c.spectrum) univ_mem
    have s : Axis.Setting F G R ϑ w := ⟨d, r, t, m, p, l, l'⟩
    exact ⟨s.rk_eq h, fun p => s.h0_eq p h⟩

private theorem third (h : Matched F G R w X X') (l : w ≤ G.width) :
    ∀ᶠ S in Site.large, ∀ H : Axis c, Disjoint H.sites S → w ≤ H.width → ∃ Y, Matched F H R w X Y ∧ Matched G H 0 w X' Y := by
  induction h with
  | @off _ _ N o o' =>
    filter_upwards [eventually_on N] with S k H d _
    exact ⟨_, off o (On.compl k d), by simpa using off (R := 0) (w := w) o' (On.compl k d)⟩
  | @Γ _ _ Y o o' =>
    filter_upwards [eventually_on Y] with S k H d _
    exact ⟨_, Γ o ⟨o.1, On.compl k d⟩, by simpa using Γ (G := H) (R := 0) (w := w) o' ⟨o.1, On.compl k d⟩⟩
  | K r p => exact .of_forall fun _ H _ _ => ⟨_, K r p, by simpa using K (F := G) (G := H) (w := w) .zero p⟩
  | value g p => exact .of_forall fun _ H _ _ => ⟨_, value g p, by simpa using value (F := G) (G := H) (R := 0) (w := w) g p⟩
  | inf_comap f _ _ h k =>
    filter_upwards [h, k] with S h k H d l
    obtain ⟨_, a, b⟩ := h H d l; obtain ⟨_, a', b'⟩ := k H d l
    exact ⟨_, a.inf_comap f a', b.inf_comap f b'⟩
  | map f _ h => exact h.mono fun _ h H d l => let ⟨_, a, b⟩ := h H d l; ⟨_, a.map f, b.map f⟩
  | @lim _ _ _ Y' _ _ _ t t' h =>
    filter_upwards [eventually_countable_forall.2 h, Site.eventually_subset G.countable] with S h s H d wide
    choose Y a b using fun n => h n H d wide
    have e m n : dist (Y m) (Y n) = G.width * dist (Y' m) (Y' n) / H.width := by
      have k {ι : Type} [Finite ι] {X X' : L.Sub ι} (h : Matched G H 0 w X X') := (of_disjoint h (d.symm.mono_left s) .zero (by simpa) wide).1
      rw [eq_div_iff H.width_pos.ne', dist_eq_rk, dist_eq_rk]; linarith [k ((b m).sup (b n)), k ((b m).inf (b n))]
    obtain ⟨_, k⟩ := cauchySeq_tendsto_of_complete (u := Y) (cauchySeq_iff_tendsto_dist_atTop_0.2
      (by simpa [e] using ((cauchySeq_iff_tendsto_dist_atTop_0.1 t'.cauchySeq).const_mul G.width).div_const H.width))
    exact ⟨_, lim a t k, lim b t' k⟩

private theorem abel (h : Matched F G R w X X') (r : Smooth R) (l : w + mass R ≤ F.width) (l' : w ≤ G.width) :
    F.width * rk X = G.width * rk X' ∧ (c.spectrum.Principal R → ∀ t, F.width * h0 ⊥ X (t + comass R) = G.width * h0 ⊥ X' t) := by
  obtain ⟨S, n, k, s, s'⟩ := Site.exists_large ((third h l').and ((Site.eventually_subset F.countable).and (Site.eventually_subset G.countable)))
  obtain ⟨H, wide, d⟩ := Axis.exists_wide c n w
  obtain ⟨Y, a, b⟩ := k H d.symm wide
  replace a := of_disjoint a (d.mono_left s) r l wide; replace b := of_disjoint b (d.mono_left s') .zero (by simpa) wide
  exact ⟨a.1.trans b.1.symm, fun p t => by rw [a.2 p, ← b.2 .zero, comass_zero, add_zero]⟩

variable (c) in
include c in
private theorem exists_poles {S : Set Site} (n : S.Countable) : ∃ ρ > 0, ∃ P : ℝ → L.Sub Unit, (∀ a, On Sᶜ (P a)) ∧
    ∀ {ι : Type} [Finite ι] {X Y : L.Sub ι}, IsSubbundlePair X Y → On S X → On S Y → ∀ t,
      Tendsto (fun a => h0 ⊥ (X ⊔ Y ⊓ (P a).pow ι) (a + t) - h0 ⊥ X (a + t)) atTop (𝓝 (ρ * h0 X Y t)) := by
  obtain ⟨H, wide, d⟩ := Axis.exists_wide c n 2
  choose! R s p m ν using fun a (h : 0 < a) => c.spectrum.exists_principal one_pos h
  refine ⟨(H.width - 1) / H.width, div_pos (by linarith) H.width_pos, fun a => H.K (R a), fun _ => by in_class, fun {ι _ X Y} q x y t => ?_⟩
  have k a (h : 0 < a) : IsSubbundlePair X (X ⊔ Y ⊓ (H.K (R a)).pow ι) ∧ h0 X (X ⊔ Y ⊓ (H.K (R a)).pow ι) (a + t) = (H.width - 1) / H.width * h0 X Y t := by
    have b := isSubbundlePair_bot (H.bundle_kernel (s a h))
    have prod := (Axis.adds_sup_inf_pow q b.2 (On.indep x (H.on_K le_rfl) d) (On.indep y (H.on_K le_rfl) d)).symm
    have z := H.h0_K_comass (ι := Unit) (s a h).isOpen; have e := H.ht_principal (s a h) (p a h) le_rfl; have r := H.rk_K (s a h).profile
    simp only [pow_unit, ν a h, m a h, H.T_width, inf_top_eq] at z e r
    have le := (slopesLe_iff_ae b (a := -a)).1 ((slopesLe_iff b).2 (by simp [z]))
    have ge := (slopesGe_iff_ae b (a := -a)).1 ((slopesGe_iff b).2 (by have := h0_sub_h1 ⊥ (H.K (R a)) a; simp at this ⊢; linarith))
    refine ⟨prod.isSubbundlePair_tensor, ?_⟩
    rw [prod.h0_eq, integral_congr_ae (g := fun _ => h0 X Y t) ((le.and ge).mono fun _ h => by simp [h.1.antisymm h.2]), integral_const, slopes_univ b,
      ← max_eq_left (by linarith : 0 ≤ H.width - 1), ← r]
    simp [H.width_pos.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by
    simpa only [sub_zero] using ((tendsto_h1 (isSubbundlePair_bot q.1)).comp (tendsto_atTop_add_const_right _ t tendsto_id)).const_sub ((H.width - 1) / H.width * h0 X Y t))
    tendsto_const_nhds ?_ ?_ <;> filter_upwards [eventually_gt_atTop 0] with a h <;> obtain ⟨u, e⟩ := k a h <;>
    generalize X ⊔ Y ⊓ (H.K (R a)).pow ι = W at *
  · dsimp; linarith [h0_sub_h1 ⊥ W (a + t), h0_sub_h1 ⊥ X (a + t), h0_sub_h1 X W (a + t), h1_quot_le (isSubbundlePair_bot q.1) u (a + t)]
  · linarith [h0_subadd (isSubbundlePair_bot q.1) u (a + t)]

theorem rk_eq (h : Matched F G R w X X') (r : Smooth R) (l : w + mass R ≤ F.width) (l' : w ≤ G.width) : F.width * rk X = G.width * rk X' :=
  (abel h r l l').1

theorem width_mul_exc_eq_of_matched (h : Matched F G R w X X') (k : Matched F G R w Y Y') (r : Smooth R) (l : w + mass R ≤ F.width) (l' : w ≤ G.width) :
    F.width * exc X Y = G.width * exc X' Y' := by
  simp only [exc, mul_sub, (h.sup k).rk_eq r l l', k.rk_eq r l l']

variable (s : Smooth R) (p : c.spectrum.Principal R) (l : w + mass R ≤ F.width) (l' : w ≤ G.width)
include s p l l'

theorem bundle_iff_of_matched (h : Matched F G R w X X') : Bdl X ↔ Bdl X' :=
  have ⟨r, e⟩ := abel h s l l'
  ⟨fun b => (ht_of_h0_shift (ν := -comass R) G.width_pos b r.symm fun t => by rw [← e p, neg_add_cancel_right]).1,
    fun b => (ht_of_h0_shift F.width_pos b r (e p)).1⟩

theorem ht_eq (h : Matched F G R w X X') (b : Bdl X') : F.width * ht X = G.width * (ht X' + comass R * rk X') :=
  have ⟨r, e⟩ := abel h s l l'; (ht_of_h0_shift F.width_pos b r (e p)).2

theorem h0_bot_eq (h : Matched F G R w X X') (t : ℝ) : F.width * h0 ⊥ X (t + comass R) = G.width * h0 ⊥ X' t := (abel h s l l').2 p t

theorem h0_eq (h : Matched F G R w X X') (k : Matched F G R w Y Y') (q : IsSubbundlePair X' Y') (t : ℝ) :
    F.width * h0 X Y (t + comass R) = G.width * h0 X' Y' t := by
  have q₀ : IsSubbundlePair X Y := ⟨(bundle_iff_of_matched s p l l' h).2 q.1, (bundle_iff_of_matched s p l l' k).2 q.2, by
    simpa [excess_eq_zero₂.2 q.3, F.width_pos.ne'] using h.width_mul_exc_eq_of_matched k s l l'⟩
  obtain ⟨S, n, s₁, s₂, x, y, x', y'⟩ := Site.exists_large ((Site.eventually_subset F.countable).and <| (Site.eventually_subset G.countable).and <|
    (eventually_on X).and <| (eventually_on Y).and <| (eventually_on X').and (eventually_on Y'))
  obtain ⟨ρ, pos, P, oP, lim⟩ := exists_poles c n
  refine mul_left_cancel₀ pos.ne' ?_
  rw [mul_left_comm, mul_left_comm ρ]
  refine tendsto_nhds_unique ((lim q₀ x y _).const_mul _) (((lim q x' y' t).const_mul _).congr fun a => ?_)
  have m := h.sup (k.inf_off (Class.pow _ (On.mono (oP a) (Set.compl_subset_compl.2 s₁))) (Class.pow _ (On.mono (oP a) (Set.compl_subset_compl.2 s₂))))
  simp only [mul_sub, ← add_assoc, h0_bot_eq s p l l' h, h0_bot_eq s p l l' m]

end GaussianFoundations.Points.Matched
