import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.OrdinaryConstructions.AbstractRankLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.MatrixExtensionChain

namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing Filter Topology FormsAsCovers.Hall.Angles.Regular FormsAsCovers.Hall.Angles.Ordinary
open FormsAsCovers.Hall.Angles.Ordinary renaming Action → Acts
variable {r : ℕ}

theorem exists_steps (R : Roots) (l : ℕ) {κ : ℝ} (κ0 : 0 < κ) : ∀ ε > 0, ∃ δ > 0, ∀ z : Bool → CentralCharge r, (∀ i, dist (z i) (charge r 1) < δ) → (∀ i, Admissible (z i)) → ∀ K > 0, ∀ ξ > 0,
    ∃ (w : Bool × unitInterval → CentralCharge r) (steps : List Datum), (steps.length = l ∧ ∀ d ∈ steps, d.η < κ ∧ ∃ k < l, |(R.γ k 1).re - d.q| < κ) ∧
      Continuous w ∧ (∀ t, Admissible (w t) ∧ dist (w t) (charge r (R.poly l t.2)) < ε) ∧
      dist (fold steps (charge r 1)) (charge r (R.poly l 1)) < ε ∧ ∃ K' > 0, ∃ C ≥ 0, ∀ (s : Setting r) (σ : Stability s.D) i, Good σ (z i) K →
        ∃ τ, IsPath τ ∧ (∀ t, Good (τ t) (w (i, t)) K') ∧ Chain steps σ (τ 1) ∧ ImChain ξ σ (z i) l (τ 0) (w (i, 0)) ∧
          (∀ t X, (τ t).mass X ≤ C * σ.mass X ∧ σ.mass X ≤ C * (τ t).mass X) ∧
            ∀ k ≤ l, ∀ X, ‖charge r (R.poly k 0) (s.χ X)‖ ≤ 16 ^ l * (τ 0).mass X + ε * ‖s.χ X‖ := by
  have near {s : Setting r} {σ : Stability s.D} {z w K ε} (g : Good σ z K) (l : dist z w < ε) (X) : ‖w (s.χ X)‖ ≤ σ.mass X + ε * ‖s.χ X‖ :=
    (norm_le_insert' _ (z (s.χ X))).trans (add_le_add (g.Z X ▸ σ.norm_Z_le X) ((w - z).le_of_opNorm_le (dist_eq_norm' z w ▸ l.le) _))
  induction l with
  | zero =>
    exact fun ε pos => ⟨ε, pos, fun z d a K K0 _ _ => ⟨(z ·.1), [], by simp, by fun_prop, fun _ => ⟨a _, d _⟩, by simpa [fold, Roots.poly], K, K0, 1, zero_le_one, fun s σ i g =>
      ⟨fun _ => σ, fun _ _ p => .of_forall fun _ => (Turns.refl _).mono p.le, fun _ => g, rfl, ⟨rfl, rfl⟩, by simp, by simpa [Roots.poly] using near g (d i)⟩⟩⟩
  | succ l ih =>
  intro ε pos
  have cγ := R.continuous l
  obtain ⟨ε', pos', tube⟩ := Metric.eventually_nhds_iff.1 <| (isCompact_univ (X := unitInterval)).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ × ℝ × CentralCharge r))
    (P := fun x t => dist (step x.1 (R.γ l t + (t * x.2.1 : ℝ)) (charge r (R.poly l t) + x.2.2)) (charge r (R.poly (l + 1) t)) < ε ∧
      R.γ l t + (t * x.2.1 : ℝ) ≠ 0 ∧ x.1 * ((R.γ l 1).re + x.2.1) < 1) fun t _ =>
    (((continuous_step (by fun_prop) (by fun_prop) ((R.continuous_centralCharge l).snd'.add continuous_fst.snd.snd)).dist
      (R.continuous_centralCharge _).snd').continuousAt.eventually_lt_const (by simpa [R.succ])).and <|
        (ContinuousAt.eventually_ne (by fun_prop) (by simpa using R.ne l t)).and (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp))
  obtain ⟨δ, δ0, ih⟩ := ih (min ε ε') (lt_min pos pos')
  refine ⟨δ, δ0, fun z d a K K0 ξ ξ0 => ?_⟩
  obtain ⟨w, steps, ok, cw, hw, hs, K₁, K0, C₁, C0, ih⟩ := ih z d a K K0 ξ ξ0
  obtain ⟨η, n, small⟩ := exists_narrow r K₁ (lt_min (lt_min pos' ξ0) κ0)
  obtain ⟨small, tiny⟩ := lt_min_iff.1 small
  obtain ⟨small, small'⟩ := lt_min_iff.1 small
  obtain ⟨q, close⟩ := exists_rat_near (R.γ l 1).re (lt_min pos' κ0)
  obtain ⟨close, close'⟩ := lt_min_iff.1 close
  obtain ⟨γ, cγ, γ0, γ1, im, hγ⟩ : ∃ γ : unitInterval → ℂ, Continuous γ ∧ γ 0 = -.I ∧ γ 1 = (q : ℝ) ∧ (∀ t, (γ t).im ≤ 0) ∧
      ∀ t u, dist u (charge r (R.poly l t)) < min ε ε' → dist (step η (γ t) u) (charge r (R.poly (l + 1) t)) < ε ∧ γ t ≠ 0 ∧ (η * q : ℝ) < 1 :=
    ⟨fun t => R.γ l t + (t * (q - (R.γ l 1).re) : ℝ), by fun_prop, by simp [R.zero], Complex.ext (by simp) (by simp [R.one]), by simp [R.im], fun t u hu => by
      simpa only [add_sub_cancel] using tube (y := (η, q - (R.γ l 1).re, u - charge r (R.poly l t))) (by
        rw [dist_zero_right]
        exact max_lt ((abs_of_pos (Rat.cast_pos.2 n.1)).trans_lt small) (max_lt ((abs_sub_comm ..).trans_lt close)
          ((dist_eq_norm ..).symm.trans_lt (lt_min_iff.1 hu).2))) t trivial⟩
  have hs := (hγ 1 _ hs).1
  replace hγ (i t) := hγ t _ (hw (i, t)).2
  obtain ⟨g, g0, lo⟩ := isCompact_univ.exists_forall_le' (f := fun t => ‖γ t‖ ^ 2) (a := 0) (by fun_prop) fun t _ => by have := (hγ true t).2.1; positivity
  obtain ⟨G, G0, hi⟩ := (isCompact_range cγ).isBounded.exists_pos_norm_le
  obtain ⟨K₂, K2, C₃, C3, μ, φ, lt, next⟩ := exists_step (isCompact_range cw) (forall_mem_range.2 fun t => (hw t).1) n K0 g0 G0
  obtain ⟨D, eη, eq, is⟩ := exists_datum n (q := q) (mod_cast (hγ true 1).2.2) C₃
  refine ⟨_, D :: steps, ⟨congrArg (· + 1) ok.1, List.forall_mem_cons.2 ⟨⟨eη ▸ tiny, l, l.lt_succ_self, eq ▸ close'⟩,
    fun d m => (ok.2 d m).imp_right (.imp fun _ => .imp_left Nat.lt_succ_of_lt)⟩⟩, continuous_step continuous_const cγ.snd' cw, fun t => ⟨(hw t).1.step η (hγ true _).2.1 (im _), (hγ t.1 t.2).1⟩, by subst eη eq; rw [γ1] at hs; exact hs,
    K₂, K2, C₁ * C₃, by positivity, fun s σ i good => ?_⟩
  obtain ⟨τ, path, good, chain, flat, mass, sep⟩ := ih s σ i good
  choose ρ good' st off mass' using fun t => next s (τ t) _ ⟨(i, t), rfl⟩ (good t) (γ t) (lo t trivial) (hi _ ⟨t, rfl⟩) (im t)
  refine ⟨ρ, fun t ζ ζ0 => ?_, good', ⟨_, chain, is s _ _ _ (good 1) (γ1 ▸ st 1) fun X => (mass' 1 X).2.1⟩,
    ⟨_, _, η, flat, γ0 ▸ st 0, (abs_of_pos (Rat.cast_pos.2 n.1)).trans_lt small', by rw [← γ0], (good' 0).Z⟩,
    fun t X => ⟨by grw [(mass' t X).1, (mass t X).1]; linarith, by grw [(mass t X).2, (mass' t X).2.1]; linarith⟩, fun k le X => ?_⟩
  · have b : max (φ + π / 2) 0 < π := max_lt (by angles) pi_pos
    have c₁ : Tendsto (fun u => |centre μ (γ t) - centre μ (γ u)|) (𝓝 t) (𝓝 0) := Continuous.tendsto' (by unfold centre; fun_prop) _ _ (by simp)
    have c₂ : Tendsto (fun u => ‖step η (γ t) (w (i, t)) - step η (γ u) (w (i, u))‖ * K₂) (𝓝 t) (𝓝 0) :=
      ((continuous_const.sub (continuous_step continuous_const cγ (cw.comp (.prodMk_right i)))).norm.mul continuous_const).tendsto' _ _ (by simp)
    filter_upwards [path t ((π / 2 - φ) / 2) (by angles), c₁.eventually_le_const (u := (π / 2 - φ) / 2) (by angles), c₂.eventually_le_const (half_pos ζ0),
      c₂.eventually_lt_const (Stability.rigidBound_pos (le_max_right ..) b)] with u turns _ _ k
    exact (Stability.rigid (((off t).turns (off u) turns).mono (le_max_of_le_left (by angles))) (fun X => by
      rw [(good' t).Z, (good' u).Z, mul_assoc]
      exact (step η (γ t) (w (i, t)) - step η (γ u) (w (i, u))).le_opNorm_of_le ((good' t).bound X)) b (by positivity) k).mono
  obtain le | rfl := Nat.of_le_succ le
  · have : (τ 0).mass X ≤ 16 * (ρ 0).mass X := by simpa [γ0] using (mass' 0 X).2.2
    grw [sep k le, this, min_le_left, pow_succ, mul_assoc]
  · exact (near (good' 0) (hγ i 0).1 X).trans (add_le_add (le_mul_of_one_le_left (by simp) (one_le_pow₀ (by simp))) le_rfl)

variable (r) in
def Seeds.Covers {𝒮 : Stock} (S : Seeds 𝒮) {θ : ℝ} (m : |θ| < π / 2) (κ : ℝ) : Prop :=
  ∀ d : Datum, (d.η < κ ∧ ∃ k < 4 * (r + 1), |((exists_turned_roots r m).choose.γ k 1).re - d.q| < κ) → S.Fits d

variable (r) in
noncomputable def weight {θ : ℝ} (m : |θ| < π / 2) : ℝ := (exists_turned_roots r m).choose_spec.choose_spec.choose 1

theorem weight_pos {θ : ℝ} (m : |θ| < π / 2) : 0 < weight r m := ((exists_turned_roots r m).choose_spec.choose_spec.choose_spec.2.2.2.2.1 1).1

theorem Seeds.exists_inner {𝒮 : Stock} (S : Seeds 𝒮) {θ β ε κ : ℝ} (m : |θ| < π / 2) (κ0 : 0 < κ) (fits : S.Covers r m κ)
    (mβ : β ∈ Ioc 0 1) (pos : 0 < ε) : ∀ᶠ δ in 𝓝 0, ∀ e : ℚ, |(e : ℝ)| ≤ δ →
    ∀ z : Bool → CentralCharge r, (∀ i, dist (z i) (charge r 1) < δ) → (∀ i, Admissible (z i)) → ∀ K > 0, ∀ ξ > 0, ∀ W ≥ 0, ∃ V : Construction 𝒮, ∃ N > (0 : ℝ),
    S.Made (4 * (r + 1)) V.1 (weight r m * N) ∧
    ∀ (s : Setting r) (α : Acts 𝒮 s) H σ i, IsLength H → Good σ (z i) K → Sees σ e W H → ∃ τ w, ImChain ξ σ (z i) (4 * (r + 1)) τ w ∧
      ∀ X, (τ.rotate θ).Between (-(π / 2) + β) (π / 2 - β) X →
        Total (fun j => |H (α.apply V (X⟦j⟧)) / N - if j = 0 then ((Complex.exp (θ * .I) • ideal r) (s.χ X)).re else 0|) (ε * ‖s.χ X‖) := by
  have := two_le_pi; have := pi_lt_four; obtain ⟨β0, _⟩ := mβ
  obtain ⟨ca, a0, a1, k0, hk, const⟩ := (exists_turned_roots r m).choose_spec.choose_spec.choose_spec
  unfold weight
  generalize (exists_turned_roots r m).choose_spec.choose_spec.choose = k at *
  generalize (exists_turned_roots r m).choose_spec.choose = a at *
  unfold Covers at fits
  generalize (exists_turned_roots r m).choose = R at *
  have big : r ≤ 4 * (r + 1) := by omega
  generalize 4 * (r + 1) = J at *
  obtain ⟨c, c0, sep⟩ := exists_separate r
  obtain ⟨K₀, k₁, k₂⟩ : ∃ K, ‖charge r (R.poly J 0)‖ + 1 ≤ K ∧ 2 * 16 ^ J / c ≤ K := ⟨_, le_max_left .., le_max_right ..⟩
  have K0 : 0 < K₀ := lt_of_lt_of_le (by positivity) k₂
  have S0 := speed_nonneg r K₀
  obtain ⟨d, d0, detect⟩ := exists_detect (Complex.reCLM.comp (Complex.exp (θ * .I) • ideal r)) (ideal_nondeg m) one_pos
  obtain ⟨ζ, ζ0, l₀, l₁, l₂, l₃, l₄⟩ := ((small_mul (2 * K₀) (sin_pos_of_pos_of_lt_pi (half_pos β0) (by angles))).and ((eventually_le_nhds one_pos).and
    ((eventually_le_nhds (half_pos c0)).and ((eventually_lt_nhds d0).and (eventually_le_nhds (half_pos pos)))))).exists_gt
  obtain ⟨δ₀, δ0, path⟩ := exists_steps (r := r) R J κ0 ζ ζ0
  filter_upwards [eventually_lt_nhds δ0, small_mul (speed r K₀) (half_pos β0)] with δ δ1 δ2 e le z near adm K Kp ξ ξ0 W W0
  have e₁ : speed r K₀ * |(e : ℝ)| ≤ β / 2 := by grw [le, δ2]
  have e₂ : speed r K₀ * |((-e : ℚ) : ℝ)| ≤ β / 2 := by simpa
  obtain ⟨w, steps, ok, -, hw, hs, K', -, C, C0, path⟩ := path z (fun i => (near i).trans δ1) adm K Kp ξ ξ0
  obtain ⟨_, -, build⟩ := S.exists_construction r steps (fun d m => fits d (ok.2 d m)) 2 (π / 2) (π / 2) (by angles)
  have s0 := sin_pos_of_pos_of_lt_pi β0 (by angles)
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt (half_pos pos) (4 * W * C * C * (K₀ / sin β))
  obtain ⟨V, N, N0, made, build⟩ := build η η0
  refine ⟨V, N / k 1, div_pos N0 (hk 1).1, by rw [mul_div_cancel₀ _ (hk 1).1.ne']; exact ok.1 ▸ made, fun s α H σ i len good sees => ?_⟩
  obtain ⟨τ, path, good, chain, flat, mass, jets⟩ := path s σ i good
  refine ⟨_, _, flat, fun X b => ?_⟩
  have near (t u) (l : dist u (charge r (R.poly J t)) < ζ) (v) :
      |k t * ((Complex.exp (a t * .I) • u) v).re - (Complex.exp (θ * .I) * ideal r v).re| ≤ ζ * ‖v‖ := by
    rw [← const t, ← mul_sub, abs_mul, abs_of_pos (hk t).1, _root_.smul_apply, smul_eq_mul, ← Complex.sub_re, ← mul_sub]
    grw [(hk t).2, Complex.abs_re_le_norm]; simpa using (u - _).le_of_opNorm_le ((dist_eq_norm ..).symm.trans_le l.le) v
  have g : Good (τ 0) (w (i, 0)) K₀ := { good 0 with
    norm := by linarith [norm_le_insert' (w (i, 0)) (charge r (R.poly J 0)), dist_eq_norm (w (i, 0)) _ ▸ (hw (i, 0)).2]
    bound X := by
      obtain ⟨k, l, h⟩ := sep (s.χ X)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right k₂ (by simp))
      rw [div_mul_eq_mul_div, le_div_iff₀ c0]
      linarith only [h, R.poly_zero k ▸ jets k (l.trans big) X, mul_le_mul_of_nonneg_right l₂ (norm_nonneg (s.χ X))] }
  have close := close_of_path (τ := fun t => (τ t).rotate (a t)) (w := fun t => Complex.exp (a t * .I) • w (i, t)) (fun t x p => by
      filter_upwards [path t _ (half_pos p), ((by fun_prop : Continuous fun u => |a t - a u|).tendsto' t 0 (by simp)).eventually_le_const (half_pos p)] with u h l
      exact (Offset.turns (.refl _) (.refl _) h).mono) (good_rotate g _) (fun t => good_rotate (good t) _) k0 (hk · |>.1) ⟨by angles, by angles⟩ ζ0.le l₀
    (fun t => near t _ (hw (i, t)).2) fun v x y => by
      obtain ⟨b, -, l⟩ := detect v
      rw [move, quot_eq _ (by simp [x]), x, smul_zero, add_zero] at l
      exact norm_le_zero_iff.1 (by nlinarith only [l.trans y, l₃])
  simp only [a0, a1] at close
  have x : ((τ 1).comap (s.T e)).above (-(π / 2)) X := show (τ 1).above _ _ from
    above.of_shift (a := π / 2 - 0) (close.2 _ ((((good_rotate g θ).turns e e₁).above b.1).shift (-1)))
  have y : ((τ 1).comap (s.T (-e))).below (π / 2) X := show (τ 1).below _ _ from
    below.mono (a := π / 2 - 0) (close.1 _ (((good_rotate g θ).turns _ e₂).below b.2).mono)
  have m₀ : (τ 0).mass X ≤ K₀ / sin β * ‖s.χ X‖ := by
    have := (Stability.mass_mul_cos_le _ (θ := 0) (w := π / 2 - β) b.mono (by angles)).trans (Stability.proj_le ..)
    rw [Stability.mass_rotate, cos_pi_div_two_sub, (good_rotate g θ).Z] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ s0]; exact this.trans (ContinuousLinearMap.le_of_opNorm_le _ (good_rotate g θ).norm _)
  have m₁ {e : ℚ} (l : speed r K₀ * |(e : ℝ)| ≤ β / 2) : ((τ 1).comap (s.T e)).mass X ≤ C * (C * (2 * (K₀ / sin β * ‖s.χ X‖))) := by
    grw [Stability.mass_comap, (mass 1 _).1, (mass 0 _).2, g.mass_twist (l.trans (by angles)), m₀]
  obtain ⟨cl, build⟩ := build s α X
  have lo := (build _ _ (chain.comap e)).1 x; have hi := (build _ _ (chain.comap (-e))).2 y
  grw [(Stability.mass_lo_eq_zero _).2 x, m₁ e₁] at lo; grw [(Stability.mass_hi_eq_zero _).2 y, m₁ e₂] at hi
  have main : Total (fun j => |H ((α.apply V X)⟦j⟧) - if j = 0 then s.χ (α.apply V X) 0 else 0| / N) (ε / 2 * ‖s.χ X‖) := fun J => by
    rw [← Finset.sum_div, div_le_iff₀ N0]; grw [sees _ J, lo, hi, ← small.le]; exact le_of_eq (by ring)
  replace cl : s.χ (α.apply V X) 0 = N * (fold steps (charge r 1) (s.χ X)).re := by
    simpa [centralCharge_apply, Fin.sum_univ_succ, Polynomial.coeff_one] using congrArg Complex.re (cl (charge r 1))
  replace near := near 1 _ hs (s.χ X)
  rw [a1] at near; grw [l₄] at near
  refine (main.add (.single (e := ε / 2 * ‖s.χ X‖) (by positivity))).mono (fun j => ?_) (by linarith only)
  refine (abs_sub_le _ ((if j = 0 then s.χ (α.apply V X) 0 else 0) / (N / k 1)) _).trans (add_le_add ?_ ?_)
  · rw [len.iso (α.shift V X j).some, ← sub_div, abs_div]; gcongr; exact (le_div_self N0.le (hk 1).1 (hk 1).2).trans (le_abs_self _)
  · split; swap; simp
    rw [cl, div_div_eq_mul_div, mul_assoc, mul_div_cancel_left₀ _ N0.ne', mul_comm _ (k 1)]; simpa using near

theorem Seeds.exists_computes {𝒮 : Stock} (S : Seeds 𝒮) {θ ε K₀ κ : ℝ} (m : |-θ| < π / 2) (κ0 : 0 < κ) (fits : S.Covers r m κ)
    (pos : 0 < ε) (K0 : 0 < K₀) : ∀ᶠ δ in 𝓝 0, ∀ e : ℚ, |(e : ℝ)| ≤ δ →
    ∀ z : Bool → CentralCharge r, (∀ i, dist (z i) (charge r 1) < δ) → (∀ i, Admissible (z i)) → ∀ K > 0, ∀ ξ > 0, ∀ W ≥ 0, ∃ V : Construction 𝒮, ∃ N > (0 : ℝ),
    S.Made (4 * (r + 1)) V.1 (weight r m * N) ∧
    ∀ (s : Setting r) (α : Acts 𝒮 s) H σ ρ i, HasKoszul s → IsLength H → Good σ (z i) K → Sees σ e W H → Good ρ (ideal r) K₀ →
      (∀ τ w, ImChain ξ σ (z i) (4 * (r + 1)) τ w → ρ.Turns τ.toSlicing id δ) → Computes ρ θ ε fun X => H (α.apply V X) / N := by
  obtain ⟨β, β0, η, η0, sandwich⟩ := exists_sandwich _ (ideal_nondeg (r := r) m) K0 pos
  obtain ⟨γ, γ0, _, γ1⟩ : ∃ γ > 0, γ ≤ β / 2 ∧ γ ≤ 1 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  filter_upwards [S.exists_inner m κ0 fits ⟨γ0, γ1⟩ η0, eventually_le_nhds γ0] with δ inner _ e l z near adm K Kp ξ ξ0 W W0
  obtain ⟨V, N, N0, made, inner⟩ := inner e l z near adm K Kp ξ ξ0 W W0
  refine ⟨V, N, N0, made, fun s α H σ ρ i koszul len good sees g turns X J => ?_⟩
  obtain ⟨τ, w, chain, inner⟩ := inner s α H σ i len good sees
  have t : (ρ.rotate (-θ)).Turns (τ.rotate (-θ)).toSlicing id δ := (Offset.turns (.refl _) (.refl _) (turns τ w chain)).mono (by simp)
  simpa only [rk_rotate, ρ.rk_shift, Stability.mass_rotate] using sandwich s _ _ koszul (good_rotate g _) (len.apply α V N0) (fun X b => inner X (t.between b).mono) X J

end FormsAsCovers.Summit.Products.Spans
