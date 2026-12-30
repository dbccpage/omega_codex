import Gln.GaussianModel.RankTwo.TameSystems.RiemannRoch.Comparison
import Gln.GaussianModel.RankTwo.TameSystems.RiemannRoch.HighPowerIntersections

namespace Maass.Varieties.Rate
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {N N' X Y V : ∀ n, Sys (Ω n)} {P Z Q B : ℕ → ∀ n, Sys (Ω n)} {b c f g m q t α β γ η ε : ℝ} {k l L : ℕ}

theorem exists_fracs (x : 𝓕.NormLe N b) (thin : Tendsto (fun n => (N n).rank) 𝓕.𝒰 (𝓝 0)) : ∃ P B, Fracs 𝓕 N b P B := by
  obtain ⟨P, B, zero, h⟩ := x.lowerLe.exists_fractions
  choose unit deg lower next using h
  exact ⟨P, B, x, thin, zero, fun l => (unit l).gens, fun l => (unit l).neutral, next, deg, lower⟩

theorem Fracs.exists_pow (h : Fracs 𝓕 N b P Z) (p : 0 < k) : ∃ Q B, Fracs 𝓕 (N ^ k) (k * b) Q B :=
  exists_fracs ((h.norm.upperLe.pow k).normLe ((h.norm.lowerLe.pow k).mono (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_iff.2 ⟨k.cast_nonneg, mod_cast Nat.le_self_pow two_ne_zero k⟩) h.norm.nonneg))) (by simpa [p.ne'] using h.thin.pow k)

theorem raise_degree (z : DegreeDimensionBound 𝓕 X m (m * b)) (y : DegreeDimensionBound 𝓕 Y m (m * b)) (v : 𝓕.Box V fun _ => t) (t0 : 0 < t) (m0 : 0 < m) (α0 : 0 < α) (bt : b ≤ α ^ 2 * t)
    (h : 𝓕.dim (V ^ 2 * X * Y) < f * m * m) (J : ℕ) (β0 : 0 < β) (tm : 2 ^ J * t ≤ β ^ 2 * m) (f1 : f + 480 * α + 360 * β ≤ 8) :
    𝓕.dim ((V ^ 2 ^ J) ^ 2 * X * Y) < (f + 480 * α * (1 - (3 / 4) ^ J) + 360 * β) * m * m := by
  have f0 : 0 < f := pos_of_mul_pos_left (pos_of_mul_pos_left ((((v.mild.pow 2).mul z.mild).mul y.mild).dim_nonneg.trans_lt h) m0.le) m0.le
  induction J generalizing β with
  | zero => simpa using h.trans_le (by gcongr; linarith)
  | succ J ih =>
    rw [pow_succ 2] at tm
    have βm : 0 < β ^ 2 * m := by positivity
    specialize ih (β := 3 / 4 * β) (by positivity) (by linarith) (by linarith)
    have r0 : 0 < α * (3 / 4) ^ J := by positivity
    have r1 : α * (3 / 4) ^ J ≤ α := mul_le_of_le_one_right α0.le (pow_le_one₀ (by norm_num) (by norm_num))
    have w := box_pow v (2 ^ J)
    push_cast at w
    have c := cuttable_self ((w.mild.pow 2).mul z.mild) y.mild ih
    rw [← mul_one (_ * X)] at c
    have a₁ : 2 ^ J * t ≤ (α * (3 / 4) ^ J + 3 / 4 * β) ^ 2 * m := by grw [← r0]; linarith
    have a₂ : m * b ≤ (α * (3 / 4) ^ J + 3 / 4 * β) ^ 2 * (2 ^ J * t) * m := calc
      _ ≤ m * (α ^ 2 * t * ((3 / 4) ^ 2 * 2) ^ J) := by grw [← one_le_pow₀ (a := ((3 / 4) ^ 2 * 2 : ℝ)) (by norm_num), bt, mul_one]
      _ = (α * (3 / 4) ^ J + 0) ^ 2 * (2 ^ J * t) * m := by rw [mul_pow, pow_right_comm]; ring
      _ ≤ _ := by gcongr; positivity
    convert c.dim_le (η := α * (3 / 4) ^ J + 3 / 4 * β) z y w Box.one.mild (by simp) (by positivity) (by positivity) (by linarith) (by linarith) a₁ a₁ a₂ a₂
      (by positivity) using 1
    · simp only [← pow_mul, pow_succ 2, mul_assoc, Nat.reduceMul]
    · ring

theorem Fracs.cuttable (h : Fracs 𝓕 N b P Z) (h' : Fracs 𝓕 (N ^ k) c Q B) (x : Mild 𝓕 X) (e : 0 < ε) (lt : 𝓕.dim (X * Z L) < γ * L) (l : ℕ) :
    ∃ i, Cuttable 𝓕 (X * P i) (B l) (γ / ε) (γ * L + l * (k * ((1 + ε) ^ k * γ))) := by
  have m (i) := x.mul (h.mild i)
  have γ0 : 0 < γ := pos_of_mul_pos_left ((m L).dim_nonneg.trans_lt lt) L.cast_nonneg
  obtain ⟨i, lt⟩ : ∃ i, 𝓕.dim (X * Z (i + 1)) < min (γ * L) (𝓕.dim (X * Z i) + γ) := by
    induction L with
    | zero => exact absurd (m 0).dim_nonneg (by simpa using lt)
    | succ L ih =>
      obtain a | a := lt_or_ge (𝓕.dim (X * Z L)) (γ * L)
      exacts [(ih a).imp fun _ h => h.trans_le (by gcongr; simp), ⟨L, lt_min lt (by push_cast at lt; linarith)⟩]
  obtain ⟨U, lo, hi⟩ := exists_between lt
  rw [lt_min_iff] at hi
  obtain ⟨δ, d, small⟩ := Degree.exists_small (fun δ => U - 𝓕.dim (X * Z i) + 2 * k * δ) (b := γ) (by linarith)
  obtain ⟨θ, θ0, lo⟩ := Degree.exists_small (fun θ => 𝓕.dim (X * Z (i + 1)) + 0 + 0 + θ) (b := U) (by linarith)
  have next : ∀ᶠ p in counting 𝓕, Fractions.IsNext (𝓕.const p.2.2) (θ / p.2.1) (N p.2.2) (P i p.2.2) (Z i p.2.2) (Z (i + 1) p.2.2) ∧
      (p.1.sys p.2.2 * X p.2.2).Over (𝓕.const p.2.2) (𝓕.field p.2.2) :=
    eventually_counting.2 (.of_forall fun T => (eventually_gt_atTop 0).mono fun Λ p => (h.next i _ (div_pos θ0 p)).and (T.over.mul x.over))
  have all := next.and <| counting_pos.and <| (counting_term (h.norm.rational.over.and ((h.mild i).over.and ((h'.mild l).over.and (h'.linear l))))).and <|
    (((((m (i + 1)).count.add ((m i).mul h.norm.mild).count_tail).add (m i).count_tail).add_const θ).eventually_le_const lo).and <|
    ((((m i).count.const_sub U).add_const _).eventually_le_const small).and <|
    (eventually_all_finset (.range k)).2 fun j _ => ((m i).mul (h.norm.mild.pow (j + 1))).count_tail.eventually_le_const d
  refine ⟨i, (eventually_counting.1 all).mono fun T H => H.mono fun Λ H => H.mono fun n ⟨⟨next, o⟩, p, ⟨oN, oZ, oB, lin⟩, u, g, t⟩ => ?_⟩
  have κ := T.κ_pos n
  simp only [Pi.mul_apply, Pi.pow_apply, ← mul_assoc (T.sys n), mul_comm (T.sys n * X n), Finset.mem_range, div_le_iff₀ κ] at p u g t ⊢
  obtain ⟨K, s, a, w⟩ := exists_filled (U := U * T.κ n) (γ := γ * T.κ n) (𝓕.term n).rich (𝓕.term n).swaps next oN oZ o oB lin (mul_pos p κ).le e.le (mul_pos d κ).le t
    (by grw [← u]; apply le_of_eq; field_simp) (by grw [← g]; apply le_of_eq; field_simp)
  refine ⟨K, s, le_of_mul_le_mul_left (a.trans_eq (by field_simp)) e, w.trans (mul_le_mul_of_nonneg_left ?_ (Sys.rank_nonneg _))⟩
  linarith [mul_le_mul_of_nonneg_right hi.1.le κ.le]

theorem raise_power (y : DegreeDimensionBound 𝓕 Y m q) (h : Fracs 𝓕 N b P Z) (h' : Fracs 𝓕 (N ^ k) (k * b) Q B) (v : 𝓕.Box V fun _ => t) (b0 : 0 < b) (k0 : 0 < k) (l0 : 0 < l)
    (η0 : 0 < η) (η1 : η ≤ 1 / 10) (f1 : f ≤ 6) (tm : t ≤ η ^ 2 * m) (tl : t ≤ η ^ 2 * (l * (k * b))) (qm : q ≤ k * b * m) (kt : k * b ≤ η ^ 3 * t)
    (Ll : L ≤ η * l * k) (lt : 𝓕.dim (V ^ 2 * Y * Z L) < f * m * (L * b)) : 𝓕.dim (V ^ 4 * Y * B l) < (f + 140 * η) * m * (l * (k * b)) := by
  have t0 : 0 < t := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) kt) (by positivity)
  have m0 : 0 < m := pos_of_mul_pos_right (t0.trans_le tm) (sq_nonneg η)
  have x := (v.mild.pow 2).mul y.mild
  have f0 : 0 < f := pos_of_mul_pos_left (pos_of_mul_pos_left ((x.mul (h.mild L)).dim_nonneg.trans_lt lt) (by positivity)) m0.le
  obtain ⟨i, c⟩ := h.cuttable (ε := η / k) (γ := f * m * b) h' x (by positivity) (lt.trans_eq (by ring)) l
  have pow : (1 + η / k) ^ k ≤ 1 + 2 * η := by
    have := (le_abs_self _).trans (Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos η0]; linarith))
    grw [add_comm 1 (η / k), Real.add_one_le_exp, ← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity)]
    linarith [abs_of_pos η0]
  obtain ⟨g, e⟩ : ∃ g, f * m * b * L + l * (k * ((1 + η / k) ^ k * (f * m * b))) = g * m * (l * (k * b)) :=
    ⟨_ / (m * (l * (k * b))), by rw [mul_assoc (_ / _), div_mul_cancel₀ _ (by positivity)]⟩
  have le : g ≤ f + 20 * η := calc
    g ≤ f + 3 * f * η := le_of_mul_le_mul_right (a := m * (l * (k * b))) (by grw [← mul_assoc, ← e, pow, Ll]; linarith) (by positivity)
    _ ≤ _ := by nlinarith
  have kb : k * b ≤ η ^ 2 * t := kt.trans (by grw [pow_le_pow_of_le_one η0.le (by linarith) (show 2 ≤ 3 by norm_num)])
  rw [e] at c
  refine (c.dim_le y (h'.degreeDimensionBound_multiple l0) v (h.mild_unit i) (fun _ => h.dim_unit i) t0 η0 (by linarith) (by linarith) tm tl (by grw [qm, kb]) ?_ ?_).trans_le ?_
  · grw [← kb]; linarith
  · calc _ = f * m * (k * b) / η := by field_simp
      _ ≤ 8 * m * (η ^ 3 * t) / η := by gcongr ?_ * _ * ?_ / _; linarith
      _ = _ := by field_simp
  · gcongr ?_ * _ * _; linarith

theorem dot_le_sq (x : 𝓕.NormLe N b) (y : 𝓕.NormLe N' b) : 𝓕.dot (𝓕.cls N) (𝓕.cls N') ≤ 4 * b ^ 2 := by
  have le {N} (x : 𝓕.NormLe N b) : ‖𝓕.cls N‖ ≤ 2 * b := by
    grw [(Nef.cls N).length_le, dot_rulings_cls x.rational, x.upperLe.deg_le, x.upperLe.deg_le, two_mul]
  have := x.nonneg
  grw [le_abs_self (𝓕.dot _ _), abs_dot_le, le x, le y]
  linarith

theorem dot_le_of_points (h : Fracs 𝓕 N b P Z) (h' : Fracs 𝓕 N' b Q B) (v : 𝓕.Box V fun _ => t) (b0 : 0 < b) (η0 : 0 < η) (bt : b ≤ η ^ 2 * t)
    (lt : ∀ᶠ L : ℕ in atTop, 𝓕.dim (V ^ 2 * Z L * B L) < f * (L * b) * (L * b)) : 𝓕.dot (𝓕.cls N) (𝓕.cls N') ≤ (f + 1120 * η) * b ^ 2 := by
  obtain f1 | f1 := le_total 4 (f + 1120 * η)
  · grw [dot_le_sq h.norm h'.norm, f1]
  have t0 : 0 < t := pos_of_mul_pos_right (b0.trans_le bt) (sq_nonneg η)
  have big {a : ℝ} (p : 0 < a) (c) : ∀ᶠ n : ℕ in atTop, c ≤ n * a := (tendsto_natCast_atTop_atTop.atTop_mul_const p).eventually_ge_atTop c
  obtain ⟨J, bT⟩ := ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually (big (mul_pos (pow_pos η0 3) t0) b)).exists
  obtain ⟨M, M0, TM, lt⟩ := ((eventually_gt_atTop 0).and ((big (mul_pos (pow_pos η0 2) b0) (2 ^ J * t)).and (eventually_forall_ge_atTop.2 lt))).exists
  obtain ⟨l, l0, Tl, Ml⟩ := ((eventually_gt_atTop 0).and ((big (mul_pos (pow_pos η0 2) b0) (2 * 2 ^ J * t)).and (big η0 M))).exists
  have f0 : 0 < f := pos_of_mul_pos_left (pos_of_mul_pos_left ((((v.mild.pow 2).mul (h.mild M)).mul (h'.mild M)).dim_nonneg.trans_lt (lt M le_rfl))
    (by positivity)) (by positivity)
  choose P' Z' z using fun j => h.exists_pow (Nat.two_pow_pos j)
  choose Q' B' y using fun j => h'.exists_pow (Nat.two_pow_pos j)
  refine dot_le_of_powers (a := 8 * 2 ^ J * t) z y l0 (by positivity) fun j => ?_
  have k0 := Nat.two_pow_pos j
  have k : (0 : ℝ) < 2 ^ j := by positivity
  have k1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  replace bT := mul_le_mul_of_nonneg_left bT k.le
  replace TM := mul_le_mul_of_nonneg_left TM k.le
  replace Tl := mul_le_mul_of_nonneg_left Tl k.le
  replace Ml := mul_le_mul_of_nonneg_left Ml k.le
  push_cast at bT
  have T0 : 0 < 2 ^ j * 2 ^ J * t := by positivity
  have s := h.degreeDimensionBound_multiple (Nat.mul_pos k0 M0)
  have s' := h'.degreeDimensionBound_multiple (Nat.mul_pos k0 M0)
  rw [sq, ← mul_assoc] at s s'
  have w := box_pow v (2 ^ (j + J))
  have r₁ := raise_degree s s' v t0 (by positivity) η0 bt (lt _ (Nat.le_mul_of_pos_left _ k0)) (j + J) η0 (by push_cast [pow_add]; linarith) (by linarith)
  have r₂ := raise_power (f := f + 840 * η) (L := 2 ^ j * M) s h' (y j) w b0 k0 l0 η0 (by linarith) (by linarith) (by push_cast [pow_add]; linarith)
    (by push_cast [pow_add]; linarith) (by push_cast; nth_grw 2 [← k1]; linarith) (by push_cast [pow_add]; linarith) (by push_cast; linarith)
    (r₁.trans_le (by gcongr ?_ * _ * _; linarith [show 0 < η * (3 / 4) ^ (j + J) by positivity]))
  have r₃ := raise_power (f := f + 980 * η) (L := 2 ^ j * M) ((y j).degreeDimensionBound_multiple l0) h (z j) (box_pow w 2) b0 k0 l0 η0 (by linarith) (by linarith)
    (by push_cast [pow_add]; linarith) (by push_cast [pow_add]; linarith) (by linarith)
    (by push_cast [pow_add]; linarith [mul_pos (pow_pos η0 3) T0]) (by push_cast; linarith) (by rw [← pow_mul _ 2 2, mul_right_comm]; linarith)
  refine ⟨_, ?_, (mul_assoc (_ ^ 4) (B' j l) _ ▸ r₃).le.trans (by push_cast; linarith)⟩
  convert box_pow (box_pow w 2) 4 using 2
  push_cast; ring

end
end Maass.Varieties.Rate
