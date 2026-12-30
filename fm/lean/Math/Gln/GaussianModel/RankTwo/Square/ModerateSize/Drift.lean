import Gln.GaussianModel.RankTwo.Square.ModerateSize.RegularPlaces
import Gln.GaussianModel.RankTwo.Square.FarImages.ExcessLaws
import Gln.GaussianModel.RankTwo.Square.FunctionField.Basic

noncomputable section
namespace RankTwoForms.Square.Moderate
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings]
  {P P' : SubField L} {A B A' B' : Posn → L.Sub ι} {θ ε η h k : ℝ}

variable (Q) in
theorem lim_leg (ξ : Posn) : Tendsto (fun x : PrimePlace L => ξ + x.1.frob) Q.regular Posn.atTop :=
  Posn.tendsto_atTop.2 (tendsto_atTop_add_const_left _ _ (Q.tendsto_log_large.mono_left (inf_le_left.trans Q.hugeFor_le_large)))

variable (Q) in
theorem lim_const (t : 0 < θ) (X Y : L.Sub ι) : Tendsto (fun x => exc (Q.red x θ X) (Q.red x θ Y)) Q.regular (𝓝 (exc X Y)) :=
  ((Q.tendsto_reductionRankModulo (P := ⊤) (by simp) (by simp) t).mono_left inf_le_left).congr' (Q.eventually_regular.mono fun _ r => r.reductionRankModulo_eq t ..)

theorem lim_genericExcess (a : Q.IsFn P A) (b : Q.IsFn P' B) (ξ) : Tendsto (fun x => exc (A (ξ + x.1.frob)) (B (ξ + x.1.frob))) Q.regular (𝓝 (genericExcess A B)) :=
  (a.tendsto_excess₂ b).comp ((lim_leg Q ξ).mono_right Posn.atTop_le_cocompact)

theorem tendsto_rk_grk (a : Q.IsFn P A) (ξ) : Tendsto (fun x => rk (A (ξ + x.1.frob))) Q.regular (𝓝 (grk A)) :=
  a.tendsto_rk.comp ((lim_leg Q ξ).mono_right Posn.atTop_le_cocompact)

theorem drift_perm (g t) : Q.drift h (fun t => perm g (A t)) t = Q.drift h A t := by simp [drift, taylor]

variable [Q.Taylor]

theorem lim_reductionRankModulo (a : Q.IsFn P A) (b : Q.IsFn P' B) (t : 0 < θ) (ξ) :
    Tendsto (fun x => Q.reductionRankModulo x θ (A (ξ + x.1.frob)) (B (ξ + x.1.frob))) Q.regular (𝓝 (Q.taylor θ ξ A B)) :=
  ((Taylor.tendsto le_top a.toTop b.toTop).tendsto_at (a := (θ, ξ)) ⟨t, trivial⟩).mono_left inf_le_left

theorem lim_taylor (a : Q.IsFn P A) (b : Q.IsFn P' B) (t : 0 < θ) (ξ) :
    Tendsto (fun x => exc (Q.red x θ (A (ξ + x.1.frob))) (Q.red x θ (B (ξ + x.1.frob)))) Q.regular (𝓝 (Q.taylor θ ξ A B)) :=
  (lim_reductionRankModulo a b t ξ).congr' (Q.eventually_regular.mono fun _ r => r.reductionRankModulo_eq t ..)

omit [Q.Crossings] [Q.Taylor] in
theorem isFn_const (X : L.Sub ι) : Q.IsFn ⊤ fun _ => X := .const (by simp)

theorem lim_drift (a : Q.IsFn P A) (p : 0 < h) (t : Posn) :
    Tendsto (fun x => dist (Q.red x (h * exp t.1) (A (t + x.1.frob))) (Q.red x (h * exp t.1) (A t))) Q.regular (𝓝 (Q.drift h A t)) :=
  (lim_taylor a (isFn_const _) (by positivity) t).add (lim_taylor (isFn_const _) a (by positivity) t)

theorem abs_taylor_sub (a : Q.IsFn ⊤ A) (b : Q.IsFn ⊤ B) (a' : Q.IsFn ⊤ A') (b' : Q.IsFn ⊤ B') (t : 0 < θ) {ξ ξ'}
    (d : ∀ᶠ s in Posn.atTop, dist (A (ξ + s)) (A' (ξ' + s)) + dist (B (ξ + s)) (B' (ξ' + s)) ≤ ε) : |Q.taylor θ ξ A B - Q.taylor θ ξ' A' B'| ≤ ε :=
  le_of_tendsto ((lim_reductionRankModulo a b t ξ).sub (lim_reductionRankModulo a' b' t ξ')).abs <| ((lim_leg Q 0).eventually d).mono fun x d =>
    (Q.abs_reductionRankModulo_sub_le ..).trans (by simpa using d)

theorem continuous_taylor (a : Q.IsFn P A) (b : Q.IsFn P' B) (t : 0 < θ) : Continuous (Q.taylor θ · A B) :=
  (Taylor.continuous a.toTop b.toTop).comp_continuous (f := fun ξ => (θ, ξ)) (by fun_prop) fun _ => ⟨t, trivial⟩

variable (a : Q.IsFn P A) (p : 0 < h)
include a p

theorem continuous_drift (c : Continuous A) : Continuous (Q.drift h A) := by
  have k {A B : Posn → L.Sub ι} (a : Q.IsFn ⊤ A) (b : Q.IsFn ⊤ B) : Continuous fun t : Posn => Q.taylor (h * exp t.1) t A B := by
    simpa only [Function.comp_def] using (Taylor.continuous a b).comp_continuous (f := fun t : Posn => (h * exp t.1, t)) (by fun_prop) fun _ => ⟨mem_Ioi.2 (by positivity), trivial⟩
  have a := a.toTop
  have key (g : L.Sub ι → Posn → ℝ) (k : ∀ X, Continuous (g X)) (l : ∀ t X Y, |g X t - g Y t| ≤ dist X Y) : Continuous fun t => g (A t) t :=
    (continuous_prod_of_continuous_lipschitzWith (fun y : _ × _ => g y.1 y.2) 1 k fun t => .mk_one (l t)).comp (c.prodMk continuous_id)
  exact (key _ (fun X => k a (isFn_const X)) fun t X Y => abs_taylor_sub a (isFn_const X) a (isFn_const Y) (by positivity) (by simp)).fun_add
    (key _ (fun X => k (isFn_const X) a) fun t X Y => abs_taylor_sub (isFn_const X) a (isFn_const Y) a (by positivity) (by simp))

theorem drift_nonneg (t) : 0 ≤ Q.drift h A t := ge_of_tendsto' (lim_drift a p t) fun _ => dist_nonneg

theorem drift_mono (l : h ≤ k) (t) : Q.drift h A t ≤ Q.drift k A t := by
  have := p.trans_le l
  have m {A B : Posn → L.Sub ι} (a : Q.IsFn ⊤ A) (b : Q.IsFn ⊤ B) : Q.taylor (h * exp t.1) t A B ≤ Q.taylor (k * exp t.1) t A B :=
    le_of_tendsto_of_tendsto' (lim_reductionRankModulo a b (by positivity) t) (lim_reductionRankModulo a b (by positivity) t) fun _ => Q.reductionRankModulo_mono_depth _ _ (by gcongr)
  exact add_le_add (m a.toTop (isFn_const _)) (m (isFn_const _) a.toTop)

theorem abs_grk_sub_rk_le_drift (t) : |grk A - rk (A t)| ≤ Q.drift h A t :=
  le_of_tendsto_of_tendsto' ((tendsto_rk_grk a t).sub_const _).abs (lim_drift a p t) fun _ => le_trans (by simp [Spec.rk_eq]) (abs_rk_sub_le ..)

theorem excess_le_drift_add_genericExcess (t N) : exc (A t) N ≤ Q.drift h A t + genericExcess A fun _ => N :=
  le_of_tendsto_of_tendsto' (lim_const Q (θ := h * exp t.1) (by positivity) ..) ((lim_drift a p t).add (lim_genericExcess a (isFn_const N) t)) fun _ =>
    (excess_triangle₄ ..).trans (add_le_add ((excess_le_dist₂ ..).trans (dist_comm ..).le) (Spec.excess_spec_le ..))

theorem drift_prod {B : Posn → L.Sub κ} (b : Q.IsFn P' B) (t) : Q.drift h (fun t => (A t).prod (B t)) t = Q.drift h A t + Q.drift h B t :=
  tendsto_nhds_unique (lim_drift (a.toTop.prod b.toTop) p t) (by simpa using (lim_drift a p t).add (lim_drift b p t))

end RankTwoForms.Square.Moderate
