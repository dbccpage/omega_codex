import Gln.GaussianModel.RankTwo.TameSystems.Norm.Main
import Gln.GaussianModel.MaassForms.Variety.StableHull.Main
import Gln.GaussianModel.MaassForms.Variety.Cut.Family

namespace RankTwoForms.Tails.Block
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Maass.Cut Lin.Sub Filter Topology

section Term
variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {V C X Y Z Q : Sys Ω} {N A : Ω.Sub Unit} {j : ℕ} {η η' : ℝ}

theorem isQuot_sys : IsQuot Q (sys N A) ↔ ∃ B, N ⊓ A ≤ B ∧ sys N B = Q := by
  refine ⟨fun ⟨_, _, B, l, q, e⟩ => ?_, fun ⟨_, l, e⟩ => ⟨_, _, _, l, e, rfl⟩⟩
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e
  exact ⟨perm g B, by rw [← Hom.map_inf]; simpa only [Emb.le_iff], by simpa⟩

theorem quot_trans (h : IsQuot X Y) (h' : IsQuot Y Z) : IsQuot X Z := by
  obtain ⟨N, A, B, l, rfl, rfl⟩ := h'
  obtain ⟨D, m, rfl⟩ := isQuot_sys.1 h
  exact isQuot_sys.2 ⟨D, by order, rfl⟩

theorem quot_refl (X : Sys Ω) : IsQuot X X := ⟨_, _, _, inf_le_right, X.sys_source, X.sys_source⟩

theorem quot_mul (h : IsQuot Q X) (Y) : IsQuot (Y * Q) (Y * X) := by simpa only [mul_comm] using h.mul_right Y

theorem quot_pow (h : IsQuot Q X) (m : ℕ) : IsQuot (Q ^ m) (X ^ m) := by
  induction m with
  | zero => exact quot_refl _
  | succ m ih => rw [pow_succ, pow_succ]; exact quot_trans (quot_mul h _) (ih.mul_right _)

theorem quot_size (h : IsQuot Q X) : Q.size = X.size := by obtain ⟨_, _, _, -, rfl, rfl⟩ := h; simp

theorem exc_le_exc_of_inf_le_of_le {B D : Ω.Sub Unit} (l : N ⊓ A ≤ B) (d : D ≤ N) : exc D B ≤ exc D A := by rw [← Hulls.excess_inf_right_of_le₂ (b := A) d]; gcongr

theorem quot_rank (h : IsQuot Q X) : Q.rank ≤ X.rank := by obtain ⟨_, _, _, l, rfl, rfl⟩ := h; simpa using exc_le_exc_of_inf_le_of_le l le_rfl

theorem cut_quot (c : Sys.IsCut k V j η C X) (x : k X.source) (q : IsQuot Q X) (e : η * X.rank ≤ η' * Q.rank) :
    ∃ D, Sys.IsCut k V j η' D Q ∧ D.size = C.size ∧ D.rank ≤ C.rank := by
  obtain ⟨N, A, B, l, rfl, rfl⟩ := q
  have ⟨_, _, _, _, b, _⟩ := c
  obtain ⟨S, J, ⟨n, a, p⟩, b, o⟩ := b.exists_apart fun S => On S N ∧ On S A ∧ On S B
  have i {Z : Ω.Sub Unit} (z : On S Z) (l) := On.indep_compl z (o l)
  obtain ⟨C, h, rfl⟩ := c.exists_on b (i n) (i a)
  rw [Sys.source_mem_sys] at x
  exact ⟨_, ⟨J, C, N, B, b, (h.quot x l (i p)).mono (by simpa using e), rfl, rfl⟩, by simpa using exc_le_exc_of_inf_le_of_le l h.le⟩

end Term

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {Z G H F V : ∀ n, Sys (Ω n)} {j : I → ℕ}
  {y z : Fin 2 → ℝ} {a : Fin 2} {r θ δ γ t w D b P : ℝ}

variable (𝓕) in
def Presents (r θ : ℝ) (Z G : ∀ n, Sys (Ω n)) : Prop := ∀ (M) (κ : I → ℝ) Λ, 𝓕.Over M → (∀ n, 0 < κ n) → 0 ≤ Λ →
  𝓕.hullIn (M * G) κ Λ ≤ (1 + θ) * 𝓕.hullIn M κ Λ + r * (𝓕.hullIn (M * Z) κ Λ - 𝓕.hullIn M κ Λ)

theorem Presents.late (h : Presents 𝓕 r θ Z G) (r2 : 2 ≤ r) (e : θ ∈ Set.Icc 0 1) (g : 𝓕.Over G) (even : 𝓕.Even Z z) (f : 𝓕.Box F y) {m : ℕ}
    (small : ∀ i, m * z i < θ * y i) : ∀ᶠ T : 𝓕.Pad in 𝓕.late .univ, ∀ Λ, 0 ≤ Λ → 𝓕.hullIn (T.sys * F * G ^ m) T.κ Λ ≤ (1 + 4 * θ * r ^ m) * (y 0 * y 1) := by
  have y0 := f.even.nonneg
  have p0 := mul_nonneg (y0 0) (y0 1)
  filter_upwards [eventually_absorbed_sys_mul _ (f.even.over.mul (even.over.pow m)), eventually_absorbed_sys_mul _ f.even.over,
    Stable.eventually_width_le_and_le_width (s := .univ) (fun i _ => sub_pos.2 (small i)) 0] with T far near ⟨thin, _⟩ Λ l
  have o := T.over.mul f.even.over
  wlog big : y 0 * y 1 ≤ Λ generalizing Λ
  · exact (hullIn_mono (o.mul (g.pow m)) T.κ_pos l (not_le.1 big).le).trans (this _ p0 le_rfl)
  have lo {X} (x : 𝓕.Over X) : y 0 * y 1 ≤ 𝓕.hullIn (T.sys * F * X) T.κ Λ := by
    refine le_trans ?_ (hullIn_le_mul o x T.κ_pos l)
    rw [(T.isPad_mul f near).hullIn_eq l, Fin.prod_univ_two]
    exact le_min (by simp only [Pi.add_apply]; nlinarith [T.width_pos 0, T.width_pos 1, y0 0, y0 1]) big
  have hi : 𝓕.hullIn (T.sys * F * Z ^ m) T.κ Λ ≤ (1 + θ) * y 0 * ((1 + θ) * y 1) := by
    have v := T.even.mul (f.even.mul (even.pow m))
    rw [mul_assoc T.sys]
    grw [hullIn_mono v.over T.κ_pos l (le_max_left Λ (∏ i, (T.width + (y + m • z)) i)), far.even T.κ_pos v (le_max_right ..),
      hullIn_le v.over T.κ_pos (Finset.prod_nonneg fun i _ => v.nonneg i), ← Fin.prod_univ_two fun i => (1 + θ) * y i]
    gcongr with i
    exacts [fun i _ => v.nonneg i, by simp; linarith [thin i (by simp)]]
  have key (s l' : ℕ) (le : s + l' ≤ m) : 𝓕.hullIn (T.sys * F * (Z ^ l' * G ^ s)) T.κ Λ ≤ (1 - θ + 4 * θ * r ^ s) * (y 0 * y 1) := by
    induction s generalizing l' with
    | zero =>
      have := hullIn_le_mul (o.mul (even.over.pow l')) (even.over.pow (m - l')) T.κ_pos l
      rw [mul_assoc (_ * F), ← pow_add, show l' + (m - l') = m by omega] at this
      simp only [pow_zero, mul_one]
      nlinarith [mul_nonneg (mul_nonneg e.1 (sub_nonneg.2 e.2)) p0]
    | succ s ih =>
      have x := (even.over.pow l').mul (g.pow s)
      have step := h _ _ _ (o.mul x) T.κ_pos l
      have next := mul_le_mul_of_nonneg_left (ih (l' + 1) (by omega)) (zero_le_two.trans r2)
      have low := mul_le_mul_of_nonneg_left (lo x) (show 0 ≤ r - 1 - θ by linarith [e.2])
      rw [pow_succ Z, mul_right_comm _ Z] at next
      simp only [pow_succ, ← mul_assoc] at step next low ⊢
      nlinarith [mul_nonneg (mul_nonneg e.1 (sub_nonneg.2 r2)) p0]
  have := key m 0 le_rfl
  rw [pow_zero, one_mul] at this
  nlinarith [mul_nonneg e.1 p0]

theorem hasCut (g : 𝓕.Over G) (quot : ∀ᶠ n in 𝓕.𝒰, IsQuot (H n) (G n) ∧ (G n).rank ≤ γ * (H n).rank) (g0 : 0 < γ) (d : δ ∈ Set.Ioc 0 1) (t0 : 0 < t)
    (spread : 𝓕.Spread H (δ * t ^ 2)) (lower : 𝓕.LowerLe H b) (margin : b ^ 2 ≤ δ * t ^ 2) (f : 𝓕.Box F fun _ => t) (v : 𝓕.Box V y) {τ}
    (time : 𝓕.Timed V j τ) (deg : ∀ i, |𝓕.deg H i - τ * y i| ≤ δ * t) (cost : τ * P * γ < τ * (y 0 + y 1) * t + δ * t ^ 2)
    (count : ∀ᶠ T : 𝓕.Pad in 𝓕.late .univ, ∀ Λ, 0 ≤ Λ → 𝓕.hullIn (T.sys * (F * V) * G) T.κ Λ ≤ P) :
    ∀ᶠ T : 𝓕.Pad in 𝓕.late .univ, 𝓕.HasCut V j ((1 - 40 * δ) / γ) (T.sys * F * G) := by
  have d0 := d.1
  have h := spread.rational.over
  filter_upwards [count, eventually_width_le_of_mem _ (mul_pos d0 t0)] with T count thin
  have o := T.over.mul f.even.over
  obtain ⟨σ, C, cut, few⟩ := time.exists_cut_of_le (o.mul g) T.κ_pos (D := P) (by rwa [mul_right_comm _ G, mul_assoc T.sys])
  have q : ∀ᶠ n in 𝓕.𝒰, IsQuot ((T.sys * F * H) n) ((T.sys * F * G) n) ∧ ((T.sys * F * G) n).rank ≤ γ * ((T.sys * F * H) n).rank := quot.mono fun n q =>
    ⟨quot_mul q.1 _, by rw [Pi.mul_apply _ G, Pi.mul_apply _ H, Sys.rank_mul, Sys.rank_mul]; nlinarith [((T.sys * F) n).rank_nonneg, q.2]⟩
  obtain ⟨η, p, e, c⟩ := exists_slow_pos fun η e => (cut.cut η e).and (cut.over.and q)
  obtain ⟨σ', C', cut', same⟩ := (o.mul h).exists_isCut (η := (η · * γ))
    (c.mono fun n ⟨c, x, q, l⟩ => cut_quot c x.source q (by nlinarith [p n])) (by simpa using e.mul_const γ)
  refine ⟨σ, C, (div_le_iff₀ g0).2 (le_trans ?_ (le_of_tendsto_of_tendsto cut'.share (cut.share.mul_const γ) ?_)), cut⟩
  swap
  · filter_upwards [same, q, o.mul h, o.mul g] with n s q h g
    rw [div_mul_eq_mul_div, div_le_div_iff₀ h.pos g.pos, mul_assoc (C n).rank]
    exact mul_le_mul s.2 q.2 g.pos.le (Sys.rank_nonneg _)
  have up : 𝓕.dim (F * H) ≤ t ^ 2 * (1 / 2 + 13 * δ + σ' / 2) + (τ * (y 0 + y 1) * t + δ * t ^ 2) := ciSup_le fun Λ => by
    refine (T.isPad.hull_le_sub (K := C') (f.even.over.mul h) Λ.cast_nonneg ?_ (by simpa only [Pi.mul_apply, mul_assoc] using cut'.share)).trans (add_le_add ?_ le_rfl)
    · filter_upwards [cut'.isSub, same, q, few _ ((lt_div_iff₀ g0).2 cost)] with n sub s q few
      rw [show T.sys n * (F * H) n = (T.sys * F * H) n from (mul_assoc ..).symm, s.1, quot_size q.1]
      have c0 : 0 ≤ τ * (y 0 + y 1) * t + δ * t ^ 2 := by have := time.nonneg; have := v.even.nonneg 0; have := v.even.nonneg 1; positivity
      have := T.κ_pos n
      exact ⟨sub, by grw [few, q.2]; field_simp; rfl⟩
    have x := (T.even.mul f.even).spread.mul spread
    refine (cut'.hull_le_spread time x v.even.lowerLe t Λ.cast_nonneg).trans ?_
    have small (i) : |𝓕.deg (T.sys * F * H) i - τ * 𝓕.deg V i - t| ≤ 2 * (δ * t) := by
      rw [deg_mul (T.even.mul f.even).rational spread.rational, (T.even.mul f.even).deg_eq, v.even.deg_eq, Pi.add_apply, abs_le]
      constructor <;> linarith [abs_le.1 (deg i), thin i (by simp), T.width_pos i]
    beta_reduce
    have s₀ := small 0
    have s₁ := small 1
    generalize 𝓕.deg (T.sys * F * H) 0 - τ * 𝓕.deg V 0 - t = e₀, 𝓕.deg (T.sys * F * H) 1 - τ * 𝓕.deg V 1 - t = e₁ at s₀ s₁ ⊢
    have sum : t ^ 2 / 2 + t * (e₀ + e₁) + e₀ ^ 2 + e₁ ^ 2 + δ * t ^ 2 ≤ t ^ 2 * (1 / 2 + 13 * δ) := by
      rw [abs_le] at s₀ s₁
      linear_combination t * (s₀.2 + s₁.2) + sq_le_sq' s₀.1 s₀.2 + sq_le_sq' s₁.1 s₁.2 + 8 * δ * t ^ 2 * d.2
    linear_combination Real.exp (-τ) * sum + t ^ 2 * (1 / 2 + 13 * δ) * Real.exp_le_one_iff.2 (neg_nonpos.2 time.nonneg)
  refine le_of_mul_le_mul_left ?_ (pow_pos t0 2)
  have := lower.le_dim_box spread.upperLe f
  linear_combination 2 * (this + up + t * ((abs_le.1 (deg 0)).1 + (abs_le.1 (deg 1)).1)) + margin + 7 * t ^ 2 * d0.le

theorem upper_le (h : 𝓕.Spread H w) (i) (t0 : 0 ≤ t) : 2 * t * 𝓕.upper H i (𝓕.deg H i + t) ≤ w := by
  have x := h.rational
  have d0 := 𝓕.deg_nonneg H
  have int (k) {u v : ℝ} (p : 0 ≤ u) (q : 0 ≤ v) : IntervalIntegrable (𝓕.upper H k) MeasureTheory.volume u v :=
    AntitoneOn.intervalIntegrable fun _ m _ _ l => x.upper_anti k ((le_min p q).trans m.1) l
  have r0 : 0 ≤ 𝓕.deg H 0 + 𝓕.deg H 1 + t := by linarith [d0 0, d0 1]
  have one (k) : 𝓕.deg H k ^ 2 / 2 + t * 𝓕.upper H k (𝓕.deg H k + t) ≤ ∫ u in (0)..𝓕.deg H 0 + 𝓕.deg H 1 + t, 𝓕.upper H k u := by
    have p := add_nonneg (d0 k) t0
    refine le_trans ?_ (intervalIntegral.integral_mono_interval le_rfl p (by fin_cases k <;> simp [d0])
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun _ m => x.upper_nonneg k m.1.le) (int k le_rfl r0))
    rw [← intervalIntegral.integral_add_adjacent_intervals (int k le_rfl (d0 k)) (int k (d0 k) p)]
    refine add_le_add (le_trans ?_ (intervalIntegral.integral_mono_on (f := fun u => 𝓕.deg H k - u) (d0 k) (Continuous.intervalIntegrable (by fun_prop) ..) (int k le_rfl (d0 k))
      fun u m => by linarith [x.deg_le_upper k m.1])) (le_trans (by simp) (intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (int k (d0 k) p)
      fun u m => x.upper_anti k ((d0 k).trans m.1) m.2))
    simp [intervalIntegral.integral_comp_sub_left fun u : ℝ => u]
  have := h.le _ r0
  simp only [Fin.sum_univ_two] at this
  rw [intervalIntegral.integral_add (int 0 le_rfl r0) (int 1 le_rfl r0)] at this
  have pos (k) := mul_nonneg t0 (x.upper_nonneg k (add_nonneg (d0 k) t0))
  revert i
  exact Fin.forall_fin_two.2 (by constructor <;> linarith [one 0, one 1, pos 0, pos 1])

end RankTwoForms.Tails.Block
