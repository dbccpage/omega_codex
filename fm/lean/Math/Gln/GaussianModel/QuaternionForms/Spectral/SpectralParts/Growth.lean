import Gln.GaussianModel.QuaternionForms.Spectral.SpectralParts.EscapingPart

noncomputable section
namespace QuaternionForms.Parts
open GaussianFoundations.Laurent Set Function Filter Topology
open scoped ENNReal

variable {E : Type} [VField E] {ε T : ℝ} {a c d e r x : E} {g h : 𝔖} {m : ℕ → E} {n k : ℕ}

theorem pole_mul_int (i : 0 ≤ v x) (a : E) : pole (a * x) ≤ pole a := by simpa [pole_eq_zero.2 i] using pole_mul_le a x
theorem pole_int_mul (i : 0 ≤ v x) (a : E) : pole (x * a) ≤ pole a := by simpa [pole_eq_zero.2 i] using pole_mul_le x a
theorem pole_int_add (i : 0 ≤ v x) (a : E) : pole (x + a) ≤ pole a := by simpa [pole_eq_zero.2 i] using pole_add_le x a
theorem pole_divides : a ∣ᵥ c → pole c ≤ pole a := fun ⟨_, i, e⟩ => e ▸ pole_mul_int i a
theorem pole_mul_ne_top (p : pole a ≠ ∞) (q : pole c ≠ ∞) : pole (a * c) ≠ ∞ := ne_top_of_le_ne_top (by finiteness) (pole_mul_le a c)

theorem pole_row (r : IsRow 1 a d) : pole d = pole a := let ⟨u, _, _, e⟩ := r.of_one; by rwa [len_eq_pole (Ring.inverse_mul_cancel _ u)] at e

theorem mean_row (r : IsRow 1 a d) (p : pole a ≠ ∞) : HasMean d ∧ mean d = -(pole a).toReal :=
  have : len d = 0 := by simpa using r.left.len_le
  ⟨⟨by simp [this], pole_row r ▸ p⟩, by simp [mean, this, pole_row r]⟩

theorem mean_nilpotent (z : a * a = 0) (p : pole a ≠ ∞) : HasMean (1 - a) ∧ mean (1 - a) = 0 := by
  have h (a : E) : pole (1 + a) = pole a := (pole_int_add v_one.ge a).antisymm (by simpa using pole_int_add (x := -1) (by simp) (1 + a))
  have l : len (1 - a) = pole a := by rw [← h, len_eq_pole]; linear_combination (norm := noncomm_ring) -z
  have k : pole (1 - a) = pole a := by rw [sub_eq_add_neg, h, pole_neg]
  exact ⟨⟨l ▸ p, k ▸ p⟩, by simp [mean, l, k]⟩

theorem eventually_le_mul {u : ℕ → ℝ} (l : ∀ᶠ n in atTop, u (n + 1) ≤ u n + T) (p : 0 < ε) : ∀ᶠ n in atTop, u n ≤ n * (T + ε) := by
  obtain ⟨k, l⟩ := eventually_atTop.1 l
  filter_upwards [eventually_ge_atTop k, (tendsto_natCast_atTop_atTop.atTop_mul_const p).eventually_ge_atTop (u k - k * T)] with n g f
  suffices u n ≤ u k + (n - k) * T by linarith
  clear f
  induction n, g using Nat.le_induction with
  | base => simp
  | succ n g i => push_cast; linarith [l n g]

structure IsSums (c : E) (g : 𝔖) (m : ℕ → E) : Prop where
  zero : m 0 = 1
  succ (n : ℕ) : IsRow 1 (g • (c * m n)) (m (n + 1))

theorem exists_sums (c : E) (g : 𝔖) : ∃ m, IsSums c g m := by
  choose F r using fun x => exists_isRow 1 (g • (c * x))
  exact ⟨fun n => n.rec 1 fun _ => F, rfl, fun _ => r _⟩

abbrev filled (m : ℕ → E) : RIdeal E := escape fun n => Ring.inverse (m n)

namespace IsSums
variable (H : IsSums c g m)
include H

theorem anti (l : n ≤ k) : m k ∣ᵥ m n := by
  have s (j) : m (j + 1) ∣ᵥ m j := by
    induction j with
    | zero => exact H.zero ▸ (H.succ 0).left
    | succ n i => exact (H.succ n).divides (H.succ _).left ((H.succ _).right.trans ((i.mul_left c).smul g))
  induction k, l using Nat.le_induction with
  | base => rfl
  | succ k _ i => exact (s k).trans i

theorem divides_one (n) : m n ∣ᵥ 1 := H.zero ▸ H.anti n.zero_le
theorem unit (n) : IsUnit (m n) := let ⟨_, _, e⟩ := H.divides_one n; .of_mul_eq_one _ e.symm

theorem shrinks : Shrinks fun n => Ring.inverse (m n) where
  int n := by simpa using (divides_iff_inverse (H.unit n)).1 (H.divides_one n)
  step l := ⟨_, (divides_iff_inverse (H.unit _)).1 (H.anti l), (Ring.mul_inverse_cancel_right _ _ (H.unit _)).symm⟩

theorem poleAt_le (p : 0 ≤ T) (n : ℕ) : poleAt (-(n * T)) (m n) ≤ n * poleAt (-T) c := by
  induction n with
  | zero => simp [H.zero, poleAt_eq_zero]
  | succ n i =>
    grw [(H.succ n).poleAt_le, poleAt_eq_zero.2 (le_v_of_le (s := 0) v_one.ge (neg_nonpos.2 (by positivity))),
      show -((n + 1 : ℕ) * T) = -T + -(n * T) by push_cast; ring, poleAt_smul, poleAt_mul_le, i]
    simp [add_mul, add_comm]

theorem len_eq (n) : len (m n) = 0 := by simpa using (H.divides_one n).len_le
theorem pole_succ (n) : pole (m (n + 1)) = pole (c * m n) := by rw [pole_row (H.succ n), pole_smul]

theorem hasMean (p : pole c ≠ ∞) (n) : HasMean (m n) :=
  ⟨by simp [H.len_eq], ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) p) (by simpa [pole_eq_poleAt] using H.poleAt_le le_rfl n)⟩

theorem stable (o : 0 ≤ v r) (q : ∀ k : ℕ, r * h • g ^ (k + 1) • c = g ^ (k + 1) • c * r) (i : x ∈ filled m) : r * h • x ∈ filled m := by
  refine tendstoM_of_le i fun n s => ?_
  suffices d : m n ∣ᵥ r * h • m n by
    have := rks_int_mul_le ((divides_iff_inverse (H.unit _)).1 d) s (h • (Ring.inverse (m n) * x))
    rwa [rks_smul, mul_assoc, mul_assoc, ← smul_mul', Ring.mul_inverse_cancel_left _ _ (H.unit n)] at this
  induction n generalizing r h with
  | zero => exact ⟨r, o, by simp [H.zero]⟩
  | succ n i =>
    have := ((i (r := g⁻¹ • r) (h := g⁻¹ * h * g) (by simpa) fun k => by
      simpa [pow_succ', mul_smul] using congrArg (g⁻¹ • ·) (q (k + 1))).mul_left c).smul g
    have z : r * h • g • c = g • c * r := by simpa using q 0
    obtain ⟨x, y, a, b, e⟩ := (H.succ n).span
    convert ((H.succ n).left.mul_right (v_mul_nonneg o (a.trans (v_smul h x).ge))).add
      (((H.succ n).right.trans this).mul_right (b.trans (v_smul h y).ge)) using 1
    simp [e, mul_smul, mul_add, ← mul_assoc, z]

theorem mem_stab (o : 0 ≤ v r) (q : ∀ k : ℕ, Commute r (g ^ (k + 1) • c)) : r ∈ (filled m).stab := fun x i => by
  simpa using H.stable (h := 1) o (fun k => by simpa using (q k).eq) i

theorem filled_apart {γ : Type*} [MulAction 𝔖 γ] {z : γ} (p : (fun k : ℕ => g ^ (k + 1) • c) ⫫ z) : filled m ⫫ z := by
  have (h : 𝔖) (e : (h • fun k : ℕ => g ^ (k + 1) • c) = fun k => g ^ (k + 1) • c) : h • filled m ≤ filled m := RIdeal.copy_le.2 fun x i => by
    simpa using H.stable (r := 1) (h := h) (by simp) (fun k => by simpa using congrFun e k) i
  exact p.of fun h e => (this h e).antisymm (by simpa using (RIdeal.copy_le_copy (g := h)).2 (this h⁻¹ (inv_smul_eq_iff.2 e.symm)))

theorem mul_eq_zero (t : ∀ ε > 0, ∃ s, ∀ n, rks s (r * m (n + 1)) ≤ ε) (i : x ∈ filled m) : r * x = 0 :=
  tendstoM_const.unique <| (tendstoM_mul_zero (fun ε p => (t ε p).imp fun _ => .of_forall) (TendstoM.comp i (tendsto_add_atTop_nat 1))).1.congr <|
    .of_forall fun n => by rw [mul_assoc, Ring.mul_inverse_cancel_left _ _ (H.unit _)]

theorem mul_eq_zero_of_fixed (o : 0 ≤ v r) (f : g • r = r) (q : r * c = r) : x ∈ filled m → r * x = 0 := by
  suffices ∀ n, 0 ≤ v (r * m n) from H.mul_eq_zero fun ε p => ⟨-1, fun n => (rks_eq_zero_of_le (r := 0) (this _) (by simp)).trans_le p.le⟩
  intro n
  induction n with
  | zero => simpa [H.zero]
  | succ n i =>
    rw [((H.succ n).mul_left r).v_eq, mul_one]
    exact le_min o (by rwa [← f, ← smul_mul', v_smul, ← mul_assoc, q])

theorem eventually_succ_le (p : pole c ≠ ∞) (B : HasMean a) (o : 0 ≤ v r) (z : a - m n * r ∈ filled m) (q : 0 < ε) :
    ∀ᶠ k in atTop, (pole (m (k + 1))).toReal ≤ (pole (m k)).toReal + ((pole (c * a)).toReal + mean a + ε) := by
  have q' := ENNReal.ofReal_pos.2 (half_pos q)
  obtain ⟨T, t, P⟩ := ((((tendsto_poleAt_atBot B.pole).comp tendsto_neg_atTop_atBot).eventually_le_const q').and (eventually_ge_atTop 0)).exists
  obtain ⟨τ, w⟩ := exists_within E (lt_add_one T)
  obtain ⟨γ, -, -, x, y, X, Y, f, f'⟩ := exists_column_apart (a := c) (b := τ) (z := (0 : E)) zero_apart.symm zero_apart.symm
  have u := w.le.trans (v_le_mul_left (v_const_nonneg γ.mem) τ)
  have D : HasMean (c + γ * τ) := ⟨ne_top_of_le_ne_top w.hasMean.len (len_le_of_rks fun s _ => (congrArg _ f').trans_le (rks_int_mul_le Y ..)),
    ne_top_of_le_ne_top p (add_comm c _ ▸ pole_int_add (le_v_of_le u P) c)⟩
  have l : pole ((c + γ * τ) * a) ≤ pole (c * a) + .ofReal (ε / 2) := by
    grw [add_mul, pole_add_le, pole_eq_poleAt (γ * τ * a), poleAt_mul_le_of_left u, ← t]; simp
  generalize c + γ * τ = d at f D l
  have t := tendsto_pole H.shrinks.int z <|
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨B.pole, (H.hasMean p n).pole⟩) (by grw [pole_sub_le, pole_mul_int o])
  filter_upwards [t.eventually_le_const q', eventually_ge_atTop n] with k t N
  have M := H.hasMean p k
  have : len (d * m k) ≤ .ofReal (ε / 2) + len (d * a) := by
    have V := Ring.mul_inverse_cancel _ (isUnit_of_len (D.mul B).len)
    rw [len_eq_pole (b := Ring.inverse (m k) * a * Ring.inverse (d * a)) (by simpa [← mul_assoc, Ring.mul_inverse_cancel_right _ _ (H.unit k)]),
      len_eq_pole V]
    grw [pole_mul_le, ← t, ← pole_int_add (v_mul_nonneg ((divides_iff_inverse (H.unit k)).1 (H.anti N)) o) (_ * (a - _))]
    simp [mul_sub, mul_assoc]
  have l₁ := ENNReal.toReal_le_add this ENNReal.ofReal_ne_top (D.mul B).len
  have l₂ := ENNReal.toReal_le_add l (pole_mul_ne_top p B.pole) ENNReal.ofReal_ne_top
  have l₃ := ENNReal.toReal_mono (D.mul M).pole (pole_int_mul X _)
  rw [ENNReal.toReal_ofReal (half_pos q).le] at l₁ l₂
  rw [← mul_assoc, ← f, ← H.pole_succ] at l₃
  have e₁ := mean_mul D M
  have e₂ := mean_mul D B
  simp only [mean, H.len_eq, ENNReal.toReal_zero] at e₁ e₂ ⊢
  linarith

theorem pole_le (p : pole c ≠ ∞) (i : x ∈ filled m) (o : 0 ≤ v (c * x)) : pole x ≤ pole c := by
  choose b S using (exists_splits · x)
  have t : TendstoM (fun s => x - x * b s * x) atBot x :=
    tendstoM_of_rank (tendsto_iff_norm_sub_tendsto_zero.2 (by simpa [(S _).rank_first] using tendsto_rks_atBot x))
  refine (t.poleAt_le 0).trans (liminf_le_of_frequently_le' (.of_forall fun s => ?_))
  have F : pole (x - x * b s * x) ≠ ∞ := poleAt_ne_top.1 (ne_of_eq_of_ne (poleAt_eq_zero.2 (S s).rest) ENNReal.zero_ne_top)
  have I : 0 ≤ v (c * (x - x * b s * x)) := by simpa [mul_sub, mul_assoc] using le_v_sub o (v_mul_nonneg o (S s).right)
  have J : x - x * b s * x ∈ filled m := sub_mem i (RIdeal.mul_mem (RIdeal.mul_mem i _) _)
  generalize x - x * b s * x = y at F I J
  obtain ⟨d, R⟩ := exists_isRow 1 y
  obtain ⟨u, w, U, W, f⟩ := R.span
  obtain ⟨r, O, k⟩ := (H.divides_one 0).mul_right U
  refine (ENNReal.toReal_le_toReal F p).1 (le_of_forall_pos_le_add fun ε q => ?_)
  obtain ⟨k, l⟩ := (H.eventually_succ_le (n := 0) p (mean_row R F).1 O (by simpa [f, ← k] using RIdeal.mul_mem J w) q).exists
  have : pole (c * d) ≤ pole c := by simpa [← pole_eq_poleAt, pole_eq_zero.2 I] using (R.mul_left c).poleAt_le 0
  linarith [ENNReal.toReal_mono p this, (mean_row R F).2, ENNReal.toReal_mono (H.hasMean p _).pole (pole_divides (H.anti k.le_succ))]

variable [VComplete E] (X : img e = filled m) (i : e * e = e) (o : 0 ≤ v e)
include X i o

theorem copy_dvd : g • (c * e) ∣ e := by
  obtain ⟨t, q⟩ := OpField.regular (g • (c * e))
  suffices (1 - g • (c * e) * t) * e = 0 from ⟨t * e, by rwa [sub_mul, one_mul, sub_eq_zero, mul_assoc] at this⟩
  replace q : (1 - g • (c * e) * t) * g • (c * e) = 0 := by rw [sub_mul, q, one_mul, sub_self]
  generalize 1 - g • (c * e) * t = r at q
  refine H.mul_eq_zero (fun ε p => ?_) (X ▸ self_mem_img e)
  have p' : 0 < ε / 3 := by positivity
  obtain ⟨s, l⟩ := H.shrinks.exists_tight X i o p'
  obtain ⟨u, a, b⟩ := ((((tendsto_rks_atBot r).comp (tendsto_atBot_add_const_right _ s tendsto_id)).eventually_le_const p').and
    ((tendsto_rks_atBot (r * g • c)).eventually_le_const p')).exists
  refine ⟨u + s, fun n => ?_⟩
  have : r * g • (c * m n) = r * g • c * g • ((1 - e) * m n) := by
    simp only [smul_mul', smul_sub, smul_one] at q ⊢; linear_combination (norm := noncomm_ring) q * g • m n
  grw [((H.succ n).mul_left r).rks_le_add, mul_one, this, rks_mul_le, b, rks_smul, l n _ (by simp [Ring.inverse_mul_cancel _ (H.unit n)])]
  simp only [comp_apply, id] at a
  linarith

variable (p : pole c ≠ ∞)
include p

theorem exists_slow (q : 0 < ε) : ∃ n, (pole ((1 - e) * m (n + 1))).toReal < (pole ((1 - e) * m n)).toReal + ε := by
  by_contra! f
  obtain ⟨T, t, z⟩ := ((((tendsto_poleAt_atBot p).comp tendsto_neg_atTop_atBot).eventually_le_const
    (ENNReal.ofReal_pos.2 (show 0 < ε / 4 by positivity))).and (eventually_gt_atTop 0)).exists
  obtain ⟨s, l⟩ := H.shrinks.exists_tight X i o (show 0 < ε / 4 / T by positivity)
  obtain ⟨n, a, b⟩ := ((eventually_le_mul (u := fun n => -(pole ((1 - e) * m n)).toReal) (T := -ε) (.of_forall fun n => by linarith [f n])
    (show 0 < ε / 4 by positivity)).and ((tendsto_natCast_atTop_atTop.atTop_mul_const q).eventually_gt_atTop (4 * |s|))).exists
  have w := (rks_mono _ (neg_abs_le s)).trans (l n (m n) (by simp [Ring.inverse_mul_cancel _ (H.unit n)]))
  have : pole ((1 - e) * m n) ≤ .ofReal (n * (ε / 4) + n * T * (ε / 4 / T) + |s| * 1) := by
    grw [pole_eq_poleAt, poleAt_le_add (-|s|), poleAt_le_add (-(n * T)), poleAt_le_of_rks fun r _ => rks_int_mul_le (le_v_sub v_one.ge o) r _,
      H.poleAt_le z.le, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul n.cast_nonneg, ENNReal.ofReal_natCast]
    gcongr <;> first | exact t | simp
  have := ENNReal.toReal_le_of_le_ofReal (by positivity) this
  rw [mul_assoc, mul_div_cancel₀ _ z.ne'] at this
  linarith

theorem eventually_pole_le (s : c ∈ (filled m).stab) :
    HasMean (c * e + (1 - e)) ∧ ∀ ε > 0, ∀ᶠ n in atTop, (pole (m n)).toReal ≤ n * (-mean (c * e + (1 - e)) + ε) := by
  have o' : 0 ≤ v (1 - e) := le_v_sub v_one.ge o
  rw [← X, RIdeal.mem_stab_img] at s
  have C := H.copy_dvd X i o
  have ce : e * (c * e) = c * e := (mem_img_idem i).1 (mem_img.2 s)
  have ge : g • e * e = e := (mem_img_idem (by rw [← smul_mul', i])).1 (mem_img.2 (Dvd.dvd.trans ⟨g • (c * e), by rw [← smul_mul', ce]⟩ C))
  obtain ⟨y, cy, ey, ye⟩ : ∃ y, c * y = e ∧ e * y = y ∧ y * e = y :=
    let ⟨t, f⟩ := dvd_of_rank s ((rank_le_of_dvd C).trans (rank_smul ..).le)
    ⟨e * t * e, by simp [← mul_assoc, ← f, i], by simp [← mul_assoc, i], by simp [mul_assoc, i]⟩
  have V : (c * e + (1 - e)) * (y + (1 - e)) = 1 := by
    linear_combination (norm := noncomm_ring) (c - 1) * ey + cy + (1 - c) * i
  have V' := mul_eq_one_comm.1 V
  have K : HasMean (c * e + (1 - e)) := by
    constructor <;> apply ne_top_of_le_ne_top p
    · grw [len_eq_pole V, add_comm, pole_int_add o', H.pole_le p (X ▸ ey ▸ mul_mem_img e y) (cy ▸ o)]
    · grw [add_comm, pole_int_add o', pole_mul_int o]
  have Y : HasMean (y + (1 - e)) := ⟨len_eq_pole V' ▸ K.pole, len_eq_pole V ▸ K.len⟩
  obtain ⟨N, l₀⟩ := mean_nilpotent (a := e * c * (1 - e)) (by linear_combination (norm := noncomm_ring) -(e * c * i * c * (1 - e)))
    (ne_top_of_le_ne_top p (by grw [pole_mul_int o', pole_int_mul o]))
  refine ⟨K, fun ε q => ?_⟩
  obtain ⟨n, l⟩ := H.exists_slow X i o p (show 0 < ε / 4 by positivity)
  have F (n) : pole ((1 - e) * m n) ≠ ∞ := ne_top_of_le_ne_top (H.hasMean p n).pole (pole_int_mul o' _)
  obtain ⟨d, R⟩ := exists_isRow 1 ((1 - e) * m n)
  obtain ⟨D, l₁⟩ := mean_row R (F n)
  obtain ⟨x, u, a, U, f⟩ := R.span
  obtain ⟨w, W, k⟩ := (H.divides_one n).mul_right a
  have A : (y + (1 - e)) * (1 - e * c * (1 - e)) = y * (1 - c * (1 - e)) + (1 - e) := by
    linear_combination (norm := noncomm_ring) (i - ye) * c * (1 - e)
  have l₂ : pole (c * ((y + (1 - e)) * (1 - e * c * (1 - e)) * d)) ≤ pole ((1 - e) * m (n + 1)) := by
    have : c * (y * (1 - c * (1 - e)) + (1 - e)) = e + (1 - e) * c := by linear_combination (norm := noncomm_ring) cy * (1 - c * (1 - e)) + ce
    rw [A, ← mul_assoc, this, show (e + (1 - e) * c) * d = e * x + (1 - e) * (c * m n) * (w + u) by
      rw [f]; linear_combination (norm := noncomm_ring) (1 - e) * c * k + (ce - i) * m n * u]
    grw [pole_int_add (v_mul_nonneg o a), pole_mul_int (le_v_add W U), ← pole_divides ((H.succ n).right.mul_left (1 - e)),
      ← pole_int_mul (o'.trans (v_smul g _).ge) (_ * g • _), ← pole_smul g, ← mul_assoc (g • _), smul_mul']
    simp [smul_sub, mul_sub, sub_mul _ _ e, ge]
  rw [← add_halves ε, ← add_assoc]
  refine eventually_le_mul ((H.eventually_succ_le (n := n) p ((Y.mul N).mul D) (le_v_add W U) ?_ (show 0 < ε / 4 by positivity)).mono fun k t => ?_)
    (half_pos q)
  · refine X ▸ mem_img.2 ⟨y * (1 - c * (1 - e)) * d - d - m n * u, ?_⟩
    linear_combination (norm := noncomm_ring) A * d - ey * (1 - c * (1 - e)) * d + f + k
  · linarith [mean_mul (Y.mul N) D, mean_mul Y N, V ▸ mean_mul K Y, mean_one (E := E), ENNReal.toReal_mono (F _) l₂]

end IsSums
end QuaternionForms.Parts
