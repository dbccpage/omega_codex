import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.SectionsInSteps
import Gln.GaussianModel.RankTwo.TameSystems.Norm.OptimalPerturbation
import Gln.GaussianModel.RankTwo.TameSystems.Norm.Main

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {X V : ∀ n, Sys (Ω n)} {d : Fin 2 → ℝ} {j : I → ℕ} {κ : I → ℝ} {i : Fin 2} {a b c t u η σ θ γ ε Λ D : ℝ}

namespace Sheaf

theorem eventually_rank_cut (x : 𝓕.Rational X) (v : 𝓕.Even V d) (eq : d i = D) (time : 𝓕.Timed V j t) (D0 : 0 ≤ D) (a0 : 0 ≤ a) (ab : a < b) (lt : b < t * D)
    (h : (t * D + D) * η < (t * D - b) * (c - (𝓕.upper X i a - 𝓕.upper X i b) / (b - a))) :
    ∀ᶠ n in 𝓕.𝒰, ∀ C, Sys.IsCut (𝓕.const n) (V n) (j n) η C (X n) → C.rank ≤ c * (X n).rank := by
  obtain ⟨N, A, rfl⟩ : ∃ N A : ∀ n, (Ω n).Sub Unit, X = fun n => sys (N n) (A n) := ⟨_, _, funext fun n => (X n).sys_source.symm⟩
  obtain ⟨B, best⟩ := x.exists_isBest i
  let w (δ : ℝ) := t * ((1 - δ) * (D * (1 - δ) - δ ^ 2)) - δ
  obtain ⟨δ, d0, d1, big, small⟩ := (show ∀ᶠ δ in 𝓝 0, δ < 1 ∧ b < w δ ∧ (w δ + D) * (η + (t + 1) * δ) + (1 + δ) * (δ + t * δ ^ 2) <
      (w δ - b) * (c - (𝓕.upper (fun n => sys (N n) (A n)) i a - 𝓕.upper (fun n => sys (N n) (A n)) i b) / (b - a) - 0) by
    repeat' apply Eventually.and
    all_goals exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [w, lt, h])).exists_gt
  filter_upwards [x.over, v.over, best.subq, best.near.eventually_le_const d0, v.even i (δ ^ 2) (by positivity),
    (time.time.mul_const _).eventually_const_le (sub_lt_self _ d0 : w δ < _),
    (((((time.time.add_const 1).mul_const δ).const_add η).const_mul (w δ + D)).add (((time.time.mul_const (δ ^ 2)).const_add δ).const_mul (1 + δ))).eventually_lt
      ((((((best.tails true a0).sub (best.tails true (a0.trans ab.le))).div_const (b - a)).const_sub c).sub best.near).const_mul (w δ - b)) small]
    with n x v q near even wide small C cut
  have u := 𝓕.unit_pos n
  have p := (Sys.over_sys.1 x).2.2
  have main := rank_cut_le (w := w δ) (γ := w δ - b) (𝓕.term n).rich cut x v (subquotient_step_right q (b * 𝓕.unit n))
    (by grw [excess_mono₃ le_rfl (le_step q _), excess_le_dist₂, dist_comm]; exact (div_le_iff₀ p).1 near) (by rw [sub_sub_cancel]; exact slopesLe_step q _)
    (eq ▸ even.mono le_rfl (by nlinarith)) u d0 d1.le D0 (by linarith) (by linarith) wide
  grw [small.le, mul_assoc, mul_le_mul_iff_right₀ (sub_pos.2 big), sub_mul, div_mul_cancel₀ _ p.ne', sub_mul] at main
  have s := h0_add_le q (-(b * 𝓕.unit n)) (-(a * 𝓕.unit n))
  rw [neg_neg, ← excess_of_ge₂ (le_step q _)] at s
  have key {e f g : ℝ} (s : g + (-(a * 𝓕.unit n) - -(b * 𝓕.unit n)) * e ≤ f) :
      e ≤ (f / exc (N n) (A n) / 𝓕.unit n - g / exc (N n) (A n) / 𝓕.unit n) / (b - a) * exc (N n) (A n) := by
    have := sub_pos.2 ab
    field_simp; linarith
  refine (sub_le_sub_iff_right _).1 (main.trans ?_)
  rw [Sys.rank_sys, sub_sub]
  exact sub_le_sub_left ((excess_triangle₄ _ (B n) _).trans (add_le_add (key s) ((excess_mono₃ le_rfl inf_le_right).trans (excess_le_dist₂ ..)))) _

variable (𝓕) in
def Rare (X : ∀ n, Sys (Ω n)) (κ : I → ℝ) (Λ σ : ℝ) : Prop :=
  ∀ᶠ n in 𝓕.𝒰, ∃ L, 0 ≤ L ∧ L < Λ * κ n ∧ (X n).hull (𝓕.const n) (Λ * κ n) - (X n).hull (𝓕.const n) L ≤ σ * (Λ * κ n - L)

theorem hullIn_le_upper {M : ℕ} (x : 𝓕.Rational X) (v : 𝓕.Even V d) (eq : d i = D) (κ0 : ∀ n, 0 < κ n) (rare : Rare 𝓕 (X * V) κ (θ * D) σ) (θ1 : 1 < θ)
    (γ0 : 0 < γ) (σ0 : 0 < σ) (u0 : 0 ≤ u) (lt : u < M * γ) (wide : (M + 2) * γ ≤ D) (small : 2 * (M + 3) * σ < ε) (l : 0 ≤ Λ) :
    𝓕.hullIn X κ Λ ≤ θ ^ 2 * (2 * γ + 𝓕.upper X i 0 - 𝓕.upper X i (M * γ) + M * γ * ε) + Λ * (𝓕.upper X i u / (M * γ - u) + ε) := by
  have D0 : 0 < D := lt_of_lt_of_le (by positivity) wide
  obtain ⟨j, time⟩ := exists_timed v.over (v.thin fun h => by simp [h, D0.ne] at eq) (div_pos γ0 D0).le
  obtain ⟨C, c⟩ := skolem.1 ((rare.and (x.over.and v.over)).mono fun n ⟨⟨_, a, b, c⟩, x, v⟩ => exists_cuts (𝓕.term n).rich x v a b c)
  have rank {m : ℕ} (le : m ≤ M) {a b} (a0 : 0 ≤ a) (ab : a < b) (hi : b ≤ (m + 1) * γ) :
      ∀ᶠ n in 𝓕.𝒰, (C n ((m + 2) * j n)).rank ≤ ((𝓕.upper X i a - 𝓕.upper X i b) / (b - a) + ε) * (X n).rank := by
    have e : (m + 2 : ℕ) * (γ / D) * D = (m + 2) * γ := by push_cast; field_simp
    replace le : (m : ℝ) ≤ M := mod_cast le
    filter_upwards [c, ((time.mul (m + 2)).time.mul_const σ).eventually_le_const (u := (M + 3) * (γ / D) * σ) (by gcongr; push_cast; linarith),
      eventually_rank_cut (η := (M + 3) * (γ / D) * σ) (c := (𝓕.upper X i a - 𝓕.upper X i b) / (b - a) + ε) x v eq (time.mul (m + 2)) D0.le a0 ab (by linarith) (by
        rw [e, add_sub_cancel_left]
        calc _ ≤ (D + D) * ((M + 3) * (γ / D) * σ) := by gcongr; nlinarith
          _ = γ * (2 * (M + 3) * σ) := by field_simp; norm_num
          _ < _ := mul_lt_mul' (by linarith) small (by positivity) (by linarith))] with n c a b using b _ ((c.2.1 _).mono a)
  have step {m : ℕ} {s} (h : ∀ᶠ n in 𝓕.𝒰, (C n (m * j n)).rank ≤ s * (X n).rank) :
      ∀ᶠ n in 𝓕.𝒰, (C n (m * j n)).size - (C n ((m + 1) * j n)).size ≤ θ ^ 2 * (γ * s) * (κ n * (X n).rank) := by
    filter_upwards [c, h, time.time.eventually_le_const (lt_mul_of_one_lt_left (div_pos γ0 D0) θ1)] with n c h t
    have := κ0 n
    have := (C n (m * j n)).rank_nonneg
    grw [Nat.succ_mul, c.2.2, t, h]
    exact le_of_eq (by field_simp)
  have size (m : ℕ) (le : m ≤ M) : ∀ᶠ n in 𝓕.𝒰,
      (X n).size - (C n ((m + 2) * j n)).size ≤ θ ^ 2 * (2 * γ + 𝓕.upper X i 0 - 𝓕.upper X i (m * γ) + m * γ * ε) * (κ n * (X n).rank) := by
    induction m with
    | zero =>
      have first (m) := step (m := m) (s := 1) (c.mono fun n c => by simpa using (c.2.1 _).isSub.rank_le)
      filter_upwards [c, first 0, first 1] with n c a b
      simp only [zero_mul, c.1, Nat.cast_zero] at a ⊢
      linarith
    | succ m ih =>
      filter_upwards [ih (by omega), step (rank (m := m) (by omega) (a := m * γ) (by positivity) (by linarith) le_rfl)] with n a b
      rw [show (m + 1) * γ - m * γ = γ by ring, mul_add γ, mul_div_cancel₀ _ γ0.ne'] at b
      push_cast; linarith
  refine le_of_tendsto (tendsto_hullIn x.over κ0 l) ?_
  filter_upwards [c, x.over, size M le_rfl, rank le_rfl u0 lt (by linarith)] with n c o a b
  have k := κ0 n
  have p := o.pos
  have := sub_pos.2 lt
  grw [← x.upper_nonneg i (u := M * γ) (by positivity), sub_zero] at b
  rw [Sys.hull_eq_div, div_le_iff₀ k, div_le_iff₀ p]
  grw [(c.2.1 ((M + 2) * j n)).isSub.cost_raw_le_size_sub_add_mul_rank (by positivity), a, b]
  exact le_of_eq (by ring)

theorem eventually_rare (x : 𝓕.Rational X) (i) (σ0 : 0 < σ) (θ1 : 1 < θ) :
    ∀ᶠ D in atTop, ∀ V, 𝓕.Even V (Pi.single i D) → ∀ᶠ T : 𝓕.Pad in 𝓕.late {i}, Rare 𝓕 (T.sys * X * V) (T.unit {i}) (θ ^ 3 * D) (2 * σ) := by
  have g := sub_pos.2 θ1
  have θ0 : 0 < θ := by linarith
  have other : ({i}ᶜ : Finset (Fin 2)) = {i + 1} ∧ i + 1 ≠ i := by revert i; decide
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ((1 + 𝓕.deg X i / σ) / (θ - 1))] with D D0 big V v
  filter_upwards [eventually_absorbed_sys_mul {i} (v.over.mul x.over), eventually_width_le_of_mem {i} one_pos, eventually_le_width_of_notMem {i} (𝓕.deg X (i + 1) / σ / (θ - 1))] with T ab free frozen
  have w := T.width_pos (i + 1)
  have lt : θ ^ 2 * D * T.width (i + 1) < θ ^ 3 * D * T.width (i + 1) := by gcongr <;> simp [θ1]
  rw [← mul_assoc] at ab
  have := ab.even_mul T.κ_pos (T.even.mul v) x σ0 (by
    rw [Fintype.prod_eq_mul_prod_compl i, other.1, Finset.prod_singleton]
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne other.2]
    have := deg_nonneg (𝓕 := 𝓕) X (i + 1)
    calc _ ≤ θ * D * (θ * T.width (i + 1)) := by
          gcongr ?_ * ?_
          exacts [by linarith [(div_le_iff₀ g).1 big, free i (by simp)], by linarith [(div_le_iff₀ g).1 (frozen (i + 1) (by simpa only [Finset.mem_singleton] using other.2))]]
      _ = _ := by ring) lt.le
  rw [mul_right_comm T.sys] at this
  have t (Λ) (l : 0 ≤ Λ) := tendsto_hullIn ((T.over.mul x.over).mul v.over) T.κ_pos l
  filter_upwards [((t (θ ^ 3 * D * T.width (i + 1)) (by positivity)).sub (t (θ ^ 2 * D * T.width (i + 1)) (by positivity))).eventually_le_const
    (u := 2 * σ * (θ ^ 3 * D * T.width (i + 1) - θ ^ 2 * D * T.width (i + 1))) (by linarith [mul_pos σ0 (sub_pos.2 lt)])] with n h
  have k := T.κ_pos n
  rw [← sub_div, div_le_iff₀ k] at h
  rw [Pad.unit, other.1, Finset.prod_singleton, mul_comm (T.κ n), ← mul_assoc]
  exact ⟨_, by positivity, mul_lt_mul_of_pos_right lt k, by linarith⟩

end Sheaf

theorem Rational.hullOver_le_upper (x : 𝓕.Rational X) (i) (u0 : 0 < u) (l : 0 ≤ Λ) :
    𝓕.hullOver {i} X Λ ≤ 𝓕.deg X i - 𝓕.upper X i (2 * u) + Λ * (𝓕.upper X i u / u) := by
  have t := (ContinuousAt.tendsto (x := 0) (f := fun ε => ((1 + ε) ^ 3) ^ 2 * (2 * ε + (ε + 𝓕.deg X i) - 𝓕.upper X i (2 * u) + 2 * u * ε) +
    Λ * (𝓕.upper X i u / (2 * u - (ε + u)) + ε)) (by fun_prop (disch := linarith))).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine (ge_of_tendsto t ?_).trans_eq (by ring_nf)
  filter_upwards [Ioo_mem_nhdsGT u0] with ε ⟨e, lt⟩
  obtain ⟨M, M0, fine⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (2 * u)).eventually_le_const e)).exists
  obtain ⟨σ, σ0, small⟩ := exists_pos_mul_lt e (4 * (M + 3))
  have θ1 := lt_add_of_pos_right 1 e
  obtain ⟨D, rare, wide⟩ := ((Sheaf.eventually_rare x i σ0 θ1).and (eventually_ge_atTop ((M + 2) * (2 * u / M)))).exists
  obtain ⟨V, v⟩ := exists_axis 𝓕 i (le_trans (by positivity) wide)
  obtain ⟨T, rare, free⟩ := ((rare V v.even).and (eventually_width_le_of_mem {i} e)).exists
  replace free := free i (by simp)
  have eq : M * (2 * u / M) = 2 * u := by field_simp
  have r := T.rational.mul x
  have := Sheaf.hullIn_le_upper (i := i) (u := ε + u) (ε := ε) r v.even (by simp) (T.unit_pos _) rare (one_lt_pow₀ θ1 (by simp)) (by positivity) (by positivity)
    (by positivity) (by linarith) wide (by linarith) l
  grw [T.hullOver_le _ x.over l, this, eq]
  gcongr _ * (2 * ?_ + ?_ - ?_ + _) + _ * (?_ / _ + _)
  · grw [r.upper_le_sub i le_rfl, deg_mul T.rational x, T.even.deg_eq, free]; simp
  · exact (mul_comm X T.sys ▸ incl_mul x.over T.over : 𝓕.Incl X (T.sys * X)).upper_le x.over r i (by positivity)
  · linarith
  · grw [T.rational.upper_mul x i e.le u0.le, T.even.upper_eq i e.le, max_eq_right (by linarith), zero_add]

end
end Maass.Varieties
