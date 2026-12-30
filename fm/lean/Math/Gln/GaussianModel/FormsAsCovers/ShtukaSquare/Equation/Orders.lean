import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.Compression
namespace FormsAsCovers.Blur.Equation
open Grand GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Filter Topology MeasureTheory Diagonal Skoda
open QuaternionForms hiding red ulim
open Grand.Variety (late Consts)
open scoped Pointwise

theorem within_of_fixed {E : Type} [VField E] {a b : E} (f : ∀ g : 𝔖, g • a = a) (e : a * b = 1) : QuaternionForms.Within (QuaternionForms.mean a) (QuaternionForms.mean a) a := by
  have step {s r} (p : 0 < rks s a) (l : s < r) : rks r a = 1 := (rks_le_one ..).antisymm <| by
    have k := mul_le_rks_mul (b := b) (Apart.of_fixed f) s (-r)
    rw [e, rks_one, ite_eq_right (by linarith)] at k
    linarith [le_rks_add_rks_inverse e (add_neg_cancel r).ge, nonpos_of_mul_nonpos_right k p]
  obtain ⟨r, low⟩ := ((tendsto_rks_atBot a).eventually_lt_const one_pos).exists
  obtain ⟨t, inf⟩ := Real.exists_isGLB (s := {s | 0 < rks s a}) ((tendsto_rks_atTop a).eventually_const_lt (norm_pos_iff.2 (left_ne_zero_of_mul_eq_one e))).exists
    ⟨r, fun s p => not_lt.1 fun l => low.ne (step p l)⟩
  have w : QuaternionForms.Within t t a := within_iff_rks.2 ⟨le_v_iff_rks.2 fun s l => (not_lt.1 fun p => l.not_ge (inf.1 p)).antisymm (rks_nonneg ..),
    (rks_le_one ..).antisymm (ge_of_tendsto ((tendsto_rks_right t a).mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)) <|
      eventually_nhdsWithin_of_forall fun u l => have ⟨_, p, _, l⟩ := inf.exists_between l; (step p l).ge)⟩
  rwa [le_antisymm w.mean_mem.2 w.mean_mem.1]

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {S : Square L n} {𝓖 : Setting L n} {K : Type} [OpField K] [Consts K S.F] {s s' : S.R} {t : ℝ}

variable (S s) in
structure Scalar : Prop where
  fixed (g : 𝔖) : g • s = s
  unit : IsUnit s
  function : IsFunction S s

noncomputable def ord (P : Places S 𝓖) (s : S.R) (x : P.Index) : ℝ := QuaternionForms.mean (P.val x s)

theorem exists_bound (P : Places S 𝓖) : ∃ C > (0 : ℝ), ∀ t ≥ 0, ∀ s, Deg S (t, t) s →
    (∀ᵐ x ∂P.μ, (-(C * t) : ℝ) ≤ v (P.val x s)) ∧ (IsUnit s → ∫⁻ x, QuaternionForms.len (P.val x s) ∂P.μ ≤ .ofReal (C * t)) :=
  P.moderate.imp fun C => .imp_right fun mod t p s d => by
    have k := mod t p _ d
    rw [theta_mul (-_), neg_add_cancel, theta_zero, one_mul] at k
    exact ⟨k.1, fun u => k.2 ((isUnit_theta _).mul u)⟩

variable (h : Facts S 𝓖 K) (P : Places S 𝓖)
include h

theorem isFunction_mul (a : IsFunction S s) (b : IsFunction S s') : IsFunction S (s * s') :=
  have ⟨_, R⟩ := h.exists_functions; (R _).1 (mul_mem ((R _).2 a) ((R _).2 b))

theorem isFunction_inverse (a : IsFunction S s) : IsFunction S (Ring.inverse s) := by
  let _ := h.field
  obtain ⟨F, R⟩ := h.exists_functions
  exact (R _).1 (F.inverse_mem' ((R _).2 a))

namespace Scalar

protected theorem mul (a : Scalar S s) (b : Scalar S s') : Scalar S (s * s') := ⟨by simp [a.1, b.1], a.2.mul b.2, isFunction_mul h a.3 b.3⟩

theorem ae_within (a : Scalar S s) : ∀ᵐ x ∂P.μ, QuaternionForms.Within (ord P s x) (ord P s x) (P.val x s) := (P.mul a.3 (isFunction_inverse h a.3)).mono fun x e =>
  within_of_fixed (fun g => by rw [← P.copy, a.1]) (e.symm.trans (by rw [Ring.mul_inverse_cancel _ a.2, P.one]))

theorem ae_mul (a : Scalar S s) (b : Scalar S s') : ∀ᵐ x ∂P.μ, ord P (s * s') x = ord P s x + ord P s' x := by
  filter_upwards [a.ae_within h P, b.ae_within h P, P.mul a.3 b.3] with x a b e
  rw [ord, e]; exact mean_mul a.hasMean b.hasMean

protected theorem pow (a : Scalar S s) (k : ℕ) : Scalar S (s ^ k) ∧ ∀ᵐ x ∂P.μ, ord P (s ^ k) x = k * ord P s x := by
  induction k with
  | zero => simpa [ord, P.one] using ⟨by simp, isUnit_one, (Deg.of_sec S.one_mem).isFunction⟩
  | succ k ih => rw [pow_succ]; exact ⟨ih.1.mul h a, by filter_upwards [ih.2, ih.1.ae_mul h P a] with x e f; simp [e, f, add_mul]⟩

theorem ae_limit (a : Scalar S s) {ξ : ℕ → S.R} (b : ∀ N, Scalar S (ξ N)) (near : ∀ k, ∀ᶠ N in atTop, ∃ r, Scalar S r ∧ Deg S (1, 1) r ∧ ξ N ^ k * r = s ^ (k + 1)) :
    ∀ᵐ x ∂P.μ, ∀ l, Tendsto (fun N => ord P (ξ N) x) atTop (𝓝 l) → ord P s x = l := by
  obtain ⟨N, mono, near⟩ := extraction_forall_of_eventually near
  choose r c deg e using near
  obtain ⟨C, -, mod⟩ := exists_bound P
  replace mod (k) := mod 1 zero_le_one _ (deg k)
  have m (k) := (P.measurable (r k)).len
  filter_upwards [ae_lt_top (.liminf m) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((lintegral_liminf_le m).trans (liminf_le_of_frequently_le' (.of_forall fun k => (mod k).2 (c k).2)))),
    ae_all_iff.2 fun k => (mod k).1.and <| ((c k).ae_within h P).and <| (((b (N k)).pow h P k).1.ae_mul h P (c k)).and <| ((b (N k)).pow h P k).2.and (a.pow h P (k + 1)).2]
    with x fin all l lim
  have eq (k : ℕ) : k * (ord P s x - ord P (ξ (N k)) x) + ord P s x = ord P (r k) x := by
    obtain ⟨-, -, a, b, c⟩ := all k
    rw [e, b, c, Nat.cast_succ] at a; linarith
  replace lim := (lim.comp mono.tendsto_atTop).const_sub (ord P s x)
  refine le_antisymm (not_lt.1 fun lt => fin.ne (Tendsto.liminf_eq ?_)) (not_lt.1 fun lt => ?_)
  · refine tendsto_nhds_top_mono (ENNReal.tendsto_ofReal_atTop.comp (((tendsto_natCast_atTop_atTop.atTop_mul_pos (sub_pos.2 lt) lim).atTop_add tendsto_const_nhds).congr eq))
      (.of_forall fun k => ENNReal.ofReal_le_of_le_toReal (sub_le_self _ ENNReal.toReal_nonneg))
  obtain ⟨k, low⟩ := ((((tendsto_natCast_atTop_atTop.atTop_mul_neg (sub_neg.2 lt) lim).atBot_add tendsto_const_nhds).congr eq).eventually_lt_atBot (-(C * 1))).exists
  exact low.not_ge (within_iff_rks.2 ⟨(all k).1, (all k).2.1.rks_eq_one le_rfl⟩).mean_mem.1

theorem ae_linear {m : AddChar ℝ S.R} (a : ∀ t ≥ 0, Scalar S (m t)) (deg : ∀ t ≥ 0, Deg S (t, t) (m t)) (p : 0 ≤ t) : ∀ᵐ x ∂P.μ, ord P (m t) x = t * ord P (m 1) x := by
  obtain ⟨C, -, mod⟩ := exists_bound P
  have low {r} (p : 0 ≤ r) (l : r ≤ 1) : ∀ᵐ x ∂P.μ, -(C * 1) ≤ ord P (m r) x := by
    filter_upwards [(mod 1 zero_le_one _ ((deg r p).mono ⟨l, l⟩)).1, (a r p).ae_within h P] with x a b using (within_iff_rks.2 ⟨a, b.rks_eq_one le_rfl⟩).mean_mem.1
  have key (k : ℕ) : ∀ᵐ x ∂P.μ, |k * (ord P (m t) x - t * ord P (m 1) x)| ≤ C + |ord P (m 1) x| := by
    obtain ⟨j, r, p₀, p₁, e⟩ : ∃ (j : ℕ) (r : ℝ), 0 ≤ r ∧ r ≤ 1 ∧ j + r = k * t :=
      ⟨⌊k * t⌋₊, _, sub_nonneg.2 (Nat.floor_le (by positivity)), by linarith [Nat.lt_floor_add_one (k * t)], add_sub_cancel ..⟩
    have one := (a 1 zero_le_one).pow h P j
    filter_upwards [low p₀ p₁, low (sub_nonneg.2 p₁) (by linarith), (a r p₀).ae_mul h P (a _ (sub_nonneg.2 p₁)), one.2, one.1.ae_mul h P (a r p₀), ((a t p).pow h P k).2]
      with x l l' e₁ e₂ e₃ e₄
    rw [← m.map_add_eq_mul, add_sub_cancel] at e₁
    rw [e₂, ← m.map_nsmul_eq_pow, ← m.map_add_eq_mul, nsmul_one, e, ← nsmul_eq_mul, m.map_nsmul_eq_pow, e₄] at e₃
    rw [mul_sub, e₃, ← mul_assoc, ← e, abs_le]
    constructor <;> nlinarith [le_abs_self (ord P (m 1) x), neg_abs_le (ord P (m 1) x)]
  filter_upwards [ae_all_iff.2 key] with x key
  by_contra ne
  obtain ⟨k, l⟩ := exists_lt_nsmul (abs_sub_pos.2 ne) (C + |ord P (m 1) x|)
  exact l.not_ge (by simpa using key k)

end Scalar

theorem ae_le_v_of {A : Set S.R} {w : P.Index → ℝ} (f : IsFunction S s) (low : ∀ a ∈ A, IsFunction S a ∧ ∀ᵐ x ∂P.μ, w x ≤ v (P.val x a)) {D}
    (gen : ∀ k : ℕ, letI t : ℝ := 1 / (k + 1)
      ∃ σ ∈ S.sec (t, t), IsUnit σ ∧ ∃ β ∈ AddSubmonoid.closure ((S.theta D * ·) '' A * (S.sec (t, t) : Set S.R)), ‖S.theta D * s * σ - β‖ ≤ t) : ∀ᵐ x ∂P.μ, w x ≤ v (P.val x s) := by
  obtain ⟨C, pC, mod⟩ := exists_bound P
  obtain ⟨R, hR⟩ := h.exists_functions
  let _ := h.field
  have step {t : ℝ} (p : 0 < t)
      (gen : ∃ σ ∈ S.sec (t, t), IsUnit σ ∧ ∃ β ∈ AddSubmonoid.closure ((S.theta D * ·) '' A * (S.sec (t, t) : Set S.R)), ‖S.theta D * s * σ - β‖ ≤ t) :
      ∃ σ, ∫⁻ x, QuaternionForms.len (P.val x σ) ∂P.μ ≤ .ofReal (C * t) ∧ ∀ᵐ x ∂P.μ, ∀ r < w x - C * t, rks r (P.val x s * P.val x σ) ≤ t := by
    obtain ⟨σ, m, u, β, span, l⟩ := gen
    have deg {σ} (m : σ ∈ S.sec (t, t)) : Deg S (t, t) (S.theta (-(t, t)) * σ) := by rwa [Deg, theta_mul, add_neg_cancel, theta_zero, one_mul]
    have scale (a b : S.R) : S.theta (-(t, t) + -D) * (S.theta D * a * b) = a * (S.theta (-(t, t)) * b) := by
      rw [mul_assoc, theta_mul, neg_add_cancel_right, (commute_theta _ a).left_comm]
    obtain ⟨mem, big⟩ : S.theta (-(t, t) + -D) * β ∈ R ∧ ∀ᵐ x ∂P.μ, (w x - C * t : ℝ) ≤ v (P.val x (S.theta (-(t, t) + -D) * β)) := by
      clear l
      induction span using AddSubmonoid.closure_induction with
      | zero => rw [mul_zero]; exact ⟨zero_mem R, (P.rank_le ((hR _).1 (zero_mem R))).mono fun x l => by simp [show P.val x 0 = 0 by simpa using l]⟩
      | add _ _ _ _ a b => rw [mul_add]; exact ⟨add_mem a.1 b.1, by filter_upwards [a.2, b.2, P.add ((hR _).1 a.1) ((hR _).1 b.1)] with _ l l' e using e ▸ le_v_add l l'⟩
      | mem _ k =>
        obtain ⟨_, ⟨a, i, rfl⟩, b, j, rfl⟩ := k
        rw [scale]
        refine ⟨mul_mem ((hR _).2 (low a i).1) ((hR _).2 (deg j).isFunction), ?_⟩
        filter_upwards [(low a i).2, (mod t p.le _ (deg j)).1, P.mul (low a i).1 (deg j).isFunction] with _ l l' e using e ▸ le_v_mul_of_le l l' (by linarith)
    rw [← rank_unit_mul (isUnit_theta (-(t, t) + -D)), mul_sub, scale] at l
    generalize S.theta _ * β = β at l mem big
    have c := (hR _).1 (sub_mem (mul_mem ((hR _).2 f) ((hR _).2 (deg m).isFunction)) mem)
    refine ⟨_, (mod t p.le _ (deg m)).2 ((isUnit_theta _).mul u), ?_⟩
    filter_upwards [big, P.mul f (deg m).isFunction, P.add c ((hR _).1 mem), P.rank_le c] with x big e e' small r lt
    rw [sub_add_cancel] at e'
    grw [← e, e', rks_add_le, rks_eq_zero_of_le big lt, rks_le_rank, small, l, add_zero]
  choose σ small near using fun k : ℕ => step (Nat.one_div_pos_of_nat (n := k)) (gen k)
  have lim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have m (k) := (P.measurable (σ k)).len
  filter_upwards [ae_all_iff.2 near, (lintegral_eq_zero_iff (.liminf m)).1 (bot_unique ((lintegral_liminf_le m).trans ((liminf_le_liminf (.of_forall small)).trans
    (by simpa using (ENNReal.tendsto_ofReal (lim.const_mul C)).liminf_eq))))] with x near zero
  refine le_v_iff_rks.2 fun r lt => le_antisymm (le_of_forall_pos_le_add fun ε p => ?_) (rks_nonneg ..)
  obtain ⟨d, pd, room⟩ := exists_between (sub_pos.2 lt)
  obtain ⟨k, short, l₁, l₂⟩ := ((frequently_lt_of_liminf_lt (h := zero.trans_lt (ENNReal.ofReal_pos.2 (mul_pos pd (half_pos p))))).and_eventually
    ((lim.eventually_le_const (half_pos p)).and ((lim.const_mul C).eventually_lt_const (u := w x - r - d) (by simpa)))).exists
  have markov : d * (1 - rks d (P.val x (σ k))) < d * (ε / 2) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 (lt_of_le_of_lt ((ENNReal.ofReal_le_ofReal (mul_le_lenTo ..)).trans (lenTo_le_len ..)) short)
  linarith [rks_sylvester r d (P.val x s) (P.val x (σ k)), near k (r + d) (by linarith), lt_of_mul_lt_mul_left markov pd.le]

theorem ae_le_v {A : Set S.R} {w : P.Index → ℝ} (f : IsFunction S s) (low : ∀ a ∈ A, IsFunction S a ∧ ∀ᵐ x ∂P.μ, w x ≤ v (P.val x a)) {D}
    (gen : ∀ t > 0, S.G (S.im (S.theta D * s) (t, t)) (⨆ a ∈ (S.theta D * ·) '' A, S.im a (t, t)) = 0) : ∀ᵐ x ∂P.μ, w x ≤ v (P.val x s) :=
  ae_le_v_of h P f low fun k =>
    have p : (0 : ℝ) < 1 / (k + 1) := Nat.one_div_pos_of_nat
    h.exists_fraction p ((gen _ p).trans_lt (by have := S.vol_pos; rw [S.len_eq p p]; positivity))

end FormsAsCovers.Blur.Equation
