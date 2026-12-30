import Gln.GaussianModel.RankTwo.TameSystems.Norm.SecondMoment
import Gln.GaussianModel.Foundations.Sites.Words

noncomputable section
namespace RankTwoForms.Hybrid.Smoothing
open GaussianFoundations Maass Maass.Norms Lin.Sub MeasureTheory Filter Topology

variable {L : Lin} [World L] {B N X X' Y Y' Z Z' P P' Q Q' : L.Sub Unit} {u v w q : ℝ}

def wings (B N : L.Sub Unit) (w u : ℝ) : ℝ := ∫ x, max (|x + w| - u) 0 ∂slopes B N

theorem integrable_wings (h : IsSubbundlePair B N) (w u : ℝ) : Integrable (fun x => max (|x + w| - u) 0) (slopes B N) :=
  (((integrable_slopes h).add (integrable_const w)).abs.sub (integrable_const u)).pos_part

theorem wings_eq (h : IsSubbundlePair B N) (p : 0 ≤ u) : wings B N w u = h0 B N (w - u) + h1 B N (w + u) := by
  rw [h0_eq_integral h, h1_eq_integral h, ← integral_add, wings]
  · congr 1 with x; grind
  exacts [((integrable_slopes h).add (integrable_const _)).pos_part, ((integrable_slopes h).neg.sub (integrable_const _)).pos_part]

theorem above_adds (a : Adds Y' Y X' X Z' Z) (y : Sq Y' Y) (h : ∀ w, Above (wings X' X w) 0 (v + w ^ 2)) (w) :
    Above (wings Z' Z w) 0 (sqs Y' Y + 2 * w * (ht Y' - ht Y) + (v + w ^ 2) * (rk Y - rk Y')) := fun δ d n => by
  have i (u) := a.slopes_eq ▸ integrable_wings a.isSubbundlePair_tensor w u
  have e (x u) : ∫ s, max (|x + s + w| - u) 0 ∂slopes X' X = wings X' X (x + w) u := by unfold wings; congr 1 with s; rw [add_comm x s, add_assoc]
  obtain ⟨j, r⟩ := integral_riemannSum_comm (μ := slopes Y' Y) (y := 0) (δ := δ) (n := n) (F := fun x => wings X' X (x + w)) fun u => by
    simpa [← e, abs_of_nonneg (le_max_right _ (0 : ℝ))] using ((integrable_conv_iff (i u).1).1 (i u)).2
  rw [show wings Z' Z w = fun u => ∫ x, wings X' X (x + w) u ∂slopes Y' Y by ext u; rw [wings, a.slopes_eq, integral_conv (i u)]; simp only [e], ← r]
  refine (integral_mono j (y.integrable_quadratic 1 (2 * w) (v + w ^ 2)) fun x => (h _ δ d n).trans_eq (by ring)).trans_eq ?_
  rw [y.integral_quadratic, one_mul]

theorem sq_of_above (s : IsSubbundlePair B N) (h : Above (wings B N 0) 0 q) : Sq B N ∧ sqs B N ≤ q := by
  have i (R : ℕ) : Integrable (fun x : ℝ => min |x| R ^ 2) (slopes B N) :=
    .of_bound (by fun_prop) (R ^ 2) (.of_forall fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; gcongr; simp)
  have le (R : ℕ) : ∫ x, min |x| R ^ 2 ∂slopes B N ≤ q := by
    have t := (((tendsto_const_div_atTop_nhds_zero_nat (R + 1 : ℝ)).const_mul 2).mul_const (∫ x, |x| ∂slopes B N)).add_const q
    refine ge_of_tendsto (by simpa using t) ((eventually_gt_atTop 0).mono fun n p => ?_)
    have d : (0 : ℝ) < (R + 1) / n := by positivity
    obtain ⟨j, r⟩ := integral_riemannSum_comm (y := 0) (δ := (R + 1) / n) (n := n) (integrable_wings s 0)
    have k := (integrable_slopes s).abs.const_mul (2 * ((R + 1) / n))
    refine (integral_mono (i R) (k.add j) fun x => (sq_le_add_riemannSum_posPart (n := n) d.le (by positivity) ?_).trans ?_).trans ?_
    · rw [mul_div_cancel₀ _ (by positivity)]; simp
    · exact add_le_add (by dsimp; gcongr; simp) (riemannSum_mono le_rfl d.le fun _ _ => by gcongr; simp)
    · rw [integral_add' k j, r, integral_const_mul]; exact add_le_add le_rfl (h _ d n)
  have t (x : ℝ) : Tendsto (fun R : ℕ => min |x| R ^ 2) atTop (𝓝 (x ^ 2)) :=
    tendsto_const_nhds.congr' ((tendsto_natCast_atTop_atTop.eventually_ge_atTop |x|).mono fun R l => by simp [l])
  have key : ∫⁻ x, .ofReal (x ^ 2) ∂slopes B N ≤ .ofReal q := by
    refine le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone (by fun_prop) (.of_forall fun x a b l => ?_)
      (.of_forall fun x => ENNReal.tendsto_ofReal (t x))) fun R => ?_
    · dsimp; gcongr
    · rw [← ofReal_integral_eq_lintegral_ofReal (i R) (.of_forall fun _ => sq_nonneg _)]; exact ENNReal.ofReal_le_ofReal (le R)
  have pos : 0 ≤ᵐ[slopes B N] fun x : ℝ => x ^ 2 := .of_forall fun _ => sq_nonneg _
  exact ⟨⟨s, by fun_prop, (hasFiniteIntegral_iff_ofReal pos).2 (key.trans_lt (by simp))⟩,
    (integral_eq_lintegral_of_nonneg_ae pos (by fun_prop)).trans_le (ENNReal.toReal_le_of_le_ofReal h.nonneg key)⟩

def Splits (X Y : L.Sub Unit) : Prop := ht X + ht Y ≤ ht (X ⊔ Y) + ht (X ⊓ Y)

theorem wings_le (s : IsSubbundlePair B N) (y : Bdl Y) (b : Splits B Y) (n : Splits N Y) (p : 0 ≤ u) :
    wings B N w u ≤ wings (B ⊓ Y) (N ⊓ Y) w u + wings (B ⊔ Y) (N ⊔ Y) w u := by
  have i : IsSubbundlePair (B ⊓ Y) (N ⊓ Y) := ⟨Class.inf _ s.1 y, Class.inf _ s.2 y, inf_le_inf_right _ s.3⟩
  have j : IsSubbundlePair (B ⊔ Y) (N ⊔ Y) := ⟨Class.sup _ s.1 y, Class.sup _ s.2 y, sup_le_sup_right s.3 _⟩
  rw [wings_eq s p, wings_eq i p, wings_eq j p, add_add_add_comm]
  refine add_le_add (h0_le s fun X x l l' => ?_) (h1_le s fun X x l l' => ?_) <;> unfold Splits at b n
  · linear_combination le_h0 i (Class.inf _ x y) (by gcongr) (by gcongr) (w - u) + le_h0 j (Class.sup _ x y) (by gcongr) (by gcongr) (w - u) +
      ht_sup_add_inf x y + b + (w - u) * (rk_sup_add_inf B Y - rk_sup_add_inf X Y)
  · linear_combination le_h1 i (Class.inf _ x y) (by gcongr) (by gcongr) (w + u) + le_h1 j (Class.sup _ x y) (by gcongr) (by gcongr) (w + u) +
      ht_sup_add_inf x y + n + (w + u) * (rk_sup_add_inf N Y - rk_sup_add_inf X Y)

theorem step_eq {α : Type*} [Lattice α] {P P' : α} (l : P' ≤ P) (Y : α) : (P' ⊔ P ⊓ Y) ⊓ Y = P ⊓ Y ∧ P' ⊔ P ⊓ Y ⊔ Y = P' ⊔ Y := by constructor <;> order

theorem splits_step (s : IsSubbundlePair P' P) (y : Bdl Y) (i : Indep P' Y) : Splits (P' ⊔ P ⊓ Y) Y := by
  have := ht_sup_add_inf s.1 (Class.inf _ s.2 y)
  rw [← inf_assoc, inf_of_le_left s.3] at this
  simp only [Splits, step_eq s.3]
  linarith [i.ht_inf s.1 y, i.ht_sup s.1 y]

theorem above_sorted {Y : ℕ → L.Sub Unit} (ind : Pairwise fun a b => Indep (Y a) (Y b)) (h : ∀ a, Sq ⊥ (Y a) ∧ Sq (Y a) ⊤ ∧ sqs ⊥ (Y a) + sqs (Y a) ⊤ ≤ v)
    (d : ℕ) {i j : ℕ} (l : i ≤ j) (w) : Above (wings (sorted Y d j) (sorted Y d i) w) 0 (d * v + w ^ 2) := by
  have y (a) : Bdl (Y a) := (h a).1.1.2
  have s (d) {i j} (l : i ≤ j) : IsSubbundlePair (sorted Y d j) (sorted Y d i) := ⟨Class.sorted _ fun a _ => y a, Class.sorted _ fun a _ => y a, sorted_antitone _ _ l⟩
  induction d generalizing i j w with
  | zero =>
    have n (j) : Neutral (sorted Y 0 j) := Class.sorted _ (by simp)
    refine .of_le (g := fun u => max (|w| - u) 0) (fun δ d n => (le_of_add_le_of_nonneg_left (riemannSum_posPart_add_sq_le d.le) (sq_nonneg _)).trans (by simp)) le_rfl fun u _ => ?_
    rw [wings, integral_congr_ae (g := fun _ => max (|w| - u) 0), integral_const, slopes_univ (s 0 l)]
    · exact mul_le_of_le_one_left (by positivity) ((sub_le_self _ (rk_nonneg _)).trans (rk_le_one _))
    filter_upwards [(slopesGe_iff_ae (s 0 l)).1 (slopesGe_neutral (n i) _), (slopesLe_iff_ae (s 0 l)).1 (slopesLe_neutral (n j) _)] with x a b
    simp [b.antisymm a]
  | succ d ih =>
    have e (j) : sorted Y (d + 1) j = sorted Y d j ⊔ sorted Y d (j - 1) ⊓ Y d := by cases j <;> simp [sorted_succ]
    have k (j) : Indep (sorted Y d j) (Y d) := .sorted fun a l => ind l.ne
    have k' (i j) : Indep ((sorted Y d i).prod (sorted Y d j)) (Y d) := ((Apart _).prod (k i).apart (k j).apart :)
    have l' : i - 1 ≤ j - 1 := by omega
    have a := above_adds (adds_pow_sub (s d l') (y d) (k' ..)).symm (h d).1 (ih l') w
    have b := above_adds (adds_sup_pow (s d l) (y d) (k' ..)).symm (h d).2.1 (ih l) w
    have split (j) := e j ▸ splits_step (s d (j.sub_le 1)) (y d) (k j)
    refine ((a.add b).mono ?_).of_le le_rfl fun u p => (wings_le (s _ l) (y d) (split j) (split i) p).trans ?_
    · simp; linarith [(h d).2.2]
    · simp [e, step_eq (s d (Nat.sub_le _ 1)).3]

def saving (Y : L.Sub Unit) (u : ℝ) : ℝ := ht Y - tiltHt u Y

theorem saving_le (y : Bdl Y) (p : 0 ≤ u) : saving Y u ≤ wings ⊥ Y 0 u + wings Y ⊤ 0 u := sub_le_comm.1 <| le_tiltHt fun X x => by
  rw [wings_eq (isSubbundlePair_bot y) p, wings_eq (isSubbundlePair_top y) p, dist_eq_rk]
  linarith [le_h0 (isSubbundlePair_top y) (Class.sup _ x y) le_sup_right le_top (0 - u), le_h1 (isSubbundlePair_bot y) (Class.inf _ x y) bot_le inf_le_right (0 + u),
    ht_sup_add_inf x y, h0_nonneg (isSubbundlePair_bot y) (0 - u), h1_nonneg (isSubbundlePair_top y) (0 + u)]

theorem le_saving (y : Bdl Y) (p : 0 ≤ u) : wings ⊥ Y 0 u ≤ saving Y u ∧ wings Y ⊤ 0 u ≤ saving Y u := by
  rw [wings_eq (isSubbundlePair_bot y) p, wings_eq (isSubbundlePair_top y) p, saving]
  refine ⟨add_le_of_nonpos_of_le (h0_le (isSubbundlePair_bot y) fun X x _ _ => ?_) (h1_le (isSubbundlePair_bot y) fun X x _ l => ?_),
    add_le_of_le_of_nonpos (h0_le (isSubbundlePair_top y) fun X x l _ => ?_) (h1_le (isSubbundlePair_top y) fun X x _ _ => ?_)⟩
  · simp; nlinarith [ht_nonneg x, rk_nonneg X]
  · linarith [dist_of_le l ▸ tiltHt_le p x Y]
  · linarith [dist_of_le l ▸ dist_comm X Y ▸ tiltHt_le p x Y]
  · simp; nlinarith [ht_nonneg x, rk_le_one X]

theorem above_saving {Y : ℕ → L.Sub Unit} (ind : Pairwise fun a b => Indep (Y a) (Y b)) (y : ∀ a, Bdl (Y a)) (h : ∀ a, Above (saving (Y a)) 0 v) {d j : ℕ} (l : j ≤ d + 1) :
    Above (saving (sorted Y d j)) 0 (4 * d * v) := by
  have s (a) := sq_of_above (isSubbundlePair_bot (y a)) ((h a).of_le le_rfl fun u p => (le_saving (y a) p).1)
  have t (a) := sq_of_above (isSubbundlePair_top (y a)) ((h a).of_le le_rfl fun u p => (le_saving (y a) p).2)
  have key {i j} (l : i ≤ j) := above_sorted ind (fun a => ⟨(s a).1, (t a).1, add_le_add (s a).2 (t a).2⟩) d l 0
  refine (((key l).add (key j.zero_le)).mono (by linarith)).of_le le_rfl fun u p => ?_
  simpa [sorted_eq_bot] using saving_le (Class.sorted _ fun a _ => y a) p

end RankTwoForms.Hybrid.Smoothing
