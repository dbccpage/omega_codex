import Gln.GaussianModel.RankTwo.Square.ModerateSize.JetDecomposition
import Gln.GaussianModel.RankTwo.Square.ModerateSize.Drift

noncomputable section
namespace RankTwoForms.Square.Moderate
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {Θ : Integers.Theta L} {Q : Square Θ}
  {P : SubField L} {A : Posn → L.Sub ι} {F : Q.Factor} {U N : L.Sub ι} {θ ε η δ h ℓ : ℝ}

theorem follows_strips (u : F.Follows ε U A) : ∀ᶠ ℓ in 𝓝[>] 0 ×ˢ 𝓝[>] 0, ∀ᶠ t in Posn.atTop, F.jets (strip t ℓ.1 ℓ.2) U (A t) ≤ ε :=
  (tendsto_strip_thin.eventually u).mono fun _ h => by simpa only [shift_strip, zero_add] using h.filter_mono Posn.atTop_le_cocompact

theorem eventually_strips (l : ℓ ∈ Ioc 0 δ) (t : 0 < θ) (m : ℓ * θ < F.width) : ∀ᶠ h in 𝓝[>] 0, F.Strips δ ℓ θ h := by
  filter_upwards [Ioc_mem_nhdsGT (mul_pos (l.1.trans_le l.2) t), Ioc_mem_nhdsGT (div_pos (sub_pos.2 m) l.1)] with h a b
  exact ⟨l.1, t, a.1, l.2, a.2, by linarith [(le_div_iff₀ l.1).1 b.2]⟩

variable [Q.Crossings] [Q.Taylor] [Q.Kernels] [Q.FarImages]

variable (Q) in
theorem jets_mean : ∃ C : ℕ, ∀ {ι : Type} [Finite ι] {F : Q.Factor} {A : Posn → L.Sub ι} {U N} {ε ℓ θ H : ℝ} (ξ : Posn), Q.IsFn ⊤ A → (∀ t, On F.sitesᶜ (A t)) →
    On F.sitesᶜ N → F.Follows ε U A → Nat.card ι + 2 ≤ H → ℓ ∈ Ioc 0 (H ^ C)⁻¹ → 0 < θ → ℓ * θ < F.width →
    mean ξ ℓ (Q.taylor (θ * exp ξ.1) · A fun _ => N) - F.jets (strip ξ ℓ θ) U N ∈
      Icc (-(ε + 6 / H)) (ε + 6 / H + (grk A - F.jets (strip ξ ℓ θ) U ⊥)) := by
  obtain ⟨C, k⟩ := Q.frequently_sharp
  refine ⟨C + boxDim, fun {ι _ F A U N ε ℓ θ H} ξ a o n u card l t m => ?_⟩
  have two : 2 ≤ H := le_trans (by simp) card
  have d : 0 < θ * exp ξ.1 := by positivity
  have e : 0 < H⁻¹ := by positivity
  have short : sideOf ℓ ≤ 2⁻¹ := (sideOf_le_inv (by linarith) l.2 (by simp)).trans (by gcongr)
  refine isClosed_Icc.mem_of_tendsto ((tendsto_avg ⟨l.1, short⟩ (continuous_taylor a (isFn_const N) d) ξ).sub_const _) ?_
  filter_upwards [(tendsto_piece l.1).eventually (follows_strips u).curry, eventually_gt_atTop 0] with M f z
  obtain ⟨h, f, s⟩ := (f.and (eventually_strips l t m)).exists
  obtain ⟨T, hT⟩ := Posn.eventually_atTop.1 (f.and ((a.tendsto_rk.mono_left Posn.atTop_le_cocompact).eventually_le_const (lt_add_of_pos_right _ e)))
  have c := Metric.tendstoUniformlyOn_iff.1 ((tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_Ioi.prod isOpen_univ)).1
    (Taylor.tendsto le_top a (isFn_const N)) ({θ * exp ξ.1} ×ˢ Metric.closedBall ξ (sideOf ℓ)) (prod_mono (singleton_subset_iff.2 d) (subset_univ _))
    (isCompact_singleton.prod (isCompact_closedBall ..))) _ e
  obtain ⟨x, sharp, c, far⟩ := ((k ι F U N ξ ℓ θ h H n card (s.mono (by gcongr <;> linarith))).and_eventually
    (c.and ((Q.tendsto_log_large.mono_left Q.hugeFor_le_large).eventually_ge_atTop (T - ξ.1)))).exists
  obtain ⟨i, j⟩ := sharp.le_avg d ⟨l.1, short⟩ s.thin_pos
    (by nlinarith [s.fits, l.1]) z n o
  have key (σ) (m : σ ∈ nearBox ξ ℓ) := And.intro (hT (σ + x.1.frob) (show _ ≤ σ.1 + log x.1 by linarith [m.1])) (abs_lt.1 (c (θ * exp ξ.1, σ) ⟨rfl, nearBox_subset m⟩))
  rw [avg_shift] at i j
  replace i := i.trans (avg_mono (g := fun σ => ε + H⁻¹ + Q.taylor (θ * exp ξ.1) σ A fun _ => N) fun σ m => by
    obtain ⟨⟨_, _⟩, _, _⟩ := key σ m; linarith)
  replace j := j.trans (avg_mono (g := fun σ => ε + 2 * H⁻¹ + grk A - Q.taylor (θ * exp ξ.1) σ A fun _ => N) fun σ m => by
    obtain ⟨⟨_, _⟩, _, _⟩ := key σ m; linarith)
  rw [avg_add, avg_const z] at i; rw [avg_sub, avg_const z] at j
  constructor <;> linarith [div_eq_mul_inv 4 H, div_eq_mul_inv 6 H]

theorem jets_le_taylor (a : Q.IsFn P A) (o : ∀ t, On F.sitesᶜ (A t)) (u : F.Follows ε U A) (t : 0 < θ) (e : 0 < η) :
    ∀ᶠ ℓ in 𝓝[>] 0, ∀ (ξ : Posn) N, On F.sitesᶜ N → F.jets (strip ξ ℓ θ) U N ≤ ε + η + Q.taylor (θ * exp ξ.1) ξ A fun _ => N := by
  obtain ⟨C, k⟩ := Q.frequently_sharp
  obtain ⟨H, card, small⟩ := ((eventually_ge_atTop (Nat.card ι + 2 : ℝ)).and ((tendsto_id.const_div_atTop 4).eventually_le_const (half_pos e))).exists
  have : 0 < H := lt_of_lt_of_le (by positivity) card
  filter_upwards [(follows_strips u).curry, Ioc_mem_nhdsGT (show 0 < (H ^ C)⁻¹ by positivity), Ioo_mem_nhdsGT (div_pos F.width_pos t)] with ℓ f l m ξ N n
  have d : 0 < θ * exp ξ.1 := by positivity
  obtain ⟨h, f, s⟩ := (f.and (eventually_strips l t ((lt_div_iff₀ t).1 m.2))).exists
  obtain ⟨x, sharp, b⟩ := ((k ι F U N ξ ℓ θ h H n card s).and_eventually (eventually_inf_principal.1 (((lim_leg Q ξ).eventually f).and
    ((lim_reductionRankModulo a (isFn_const N) d ξ).eventually_le_const (lt_add_of_pos_right _ (half_pos e)))))).exists
  have ⟨l, _, p, _, _, fits⟩ := s; have ⟨i, j⟩ := b sharp.regular
  have := sharp.image.trans (sharp.regular.far_le F d (by profile) (by rw [mass_strip l.le]; positivity) (by rw [mass_strip l.le]; nlinarith) (o (ξ + x.1.frob)) n)
  dsimp at small i; linarith

theorem jets_le_drift (a : Q.IsFn P A) (o : ∀ t, On F.sitesᶜ (A t)) (u : F.Follows ε U A) (p : 0 < h) (e : 0 < η) :
    ∀ᶠ ℓ in 𝓝[>] 0, ∀ t, F.jets (strip t ℓ h) U (A t) ≤ ε + η + Q.drift h A t :=
  (jets_le_taylor a o u p e).mono fun _ k t => (k t _ (o t)).trans <| add_le_add le_rfl <| le_add_of_nonneg_right <|
    ge_of_tendsto' (lim_taylor (isFn_const _) a (by positivity) t) fun _ => exc_nonneg ..

theorem jets_le_mean (a : Q.IsFn P A) (c : Continuous A) (o : ∀ t, On F.sitesᶜ (A t)) (n : On F.sitesᶜ N) (u : F.Follows ε U A) (l : 0 < ℓ ∧ sideOf ℓ ≤ 2⁻¹) (p : 0 < h) (s) :
    F.jets (strip s ℓ h) U N ≤ ε + mean s ℓ fun σ => Q.drift h A σ + exc (A σ) N := by
  refine le_of_forall_pos_le_add fun η e => ge_of_tendsto (((tendsto_avg l ((continuous_drift a p c).fun_add (by fun_prop)) s).const_add ε).add_const η) ?_
  filter_upwards [(tendsto_piece l.1).eventually (jets_le_drift a o u p e), eventually_gt_atTop 0] with M k z
  grw [F.jets_le_avg l p z n, avg_mono (g := fun σ => ε + η + (Q.drift h A σ + exc (A σ) N)) fun σ _ => ?_, avg_add, avg_const z]
  · linarith
  · grw [F.jets_le_add_excess (by profile) U (o σ) n, k, add_assoc]

end RankTwoForms.Square.Moderate
