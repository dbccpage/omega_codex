import Gln.GaussianModel.RankTwo.Congruence.Counting.ChainOfCuts
import Gln.GaussianModel.RankTwo.Congruence.Counting.LatticeBlockProduct
import Gln.GaussianModel.RankTwo.Congruence.Counting.Sums

noncomputable section
namespace RankTwoForms.Congruence.Count
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} (w : Weight P) (V : Block K P) (Λ r κ : ℝ) (M : K.Mod Unit) (A : P → K.Sub Unit)

structure Cuttable : Prop extends V.Fine w Λ where
  off : V.Off M A
  bounded : M ≲ ball 0
  r_pos : 0 < r
  κ_pos : 0 < κ
  rankLE : (sampledSystem₂ (span M) A).RankLE w r

variable {w V Λ r κ M A} {θ θ' t t' : ℝ}

theorem unitHull_nonneg (p : 0 ≤ θ := by positivity) (l : 0 ≤ t := by positivity) (k : 0 ≤ κ := by positivity) (q : 0 ≤ r := by positivity) :
    0 ≤ unitHull w r κ M A θ t := div_nonneg (w.hullAt_nonneg _ _ _ _) (by positivity)

theorem unitHull_mono (b : M ≲ ball 0) (h : θ ≤ θ') (h' : t ≤ t') (p : 0 < θ := by positivity) (l : 0 ≤ t := by positivity)
    (k : 0 ≤ κ := by positivity) (q : 0 ≤ r := by positivity) : unitHull w r κ M A θ t ≤ unitHull w r κ M A θ' t' :=
  div_le_div_of_nonneg_right (w.hullAt_mono h (by gcongr) _ _) (by positivity)

namespace Cuttable
variable (h : Cuttable w V Λ r κ M A)
include h

theorem rankLE_mul : (sampledSystem₂ (span M) fun z => A z ⊔ V.kernel z).RankLE w (r * V.rank) := h.off.sample_eq ▸ h.rankLE.mul h.hasRank.le

theorem unitHull_le (p : 0 < θ) (l : 0 ≤ t) : unitHull w r κ M A θ t ≤ t * w.mass := by
  obtain ⟨-, o, _, _, _, k⟩ := h
  have := o.hasLim
  grw [unitHull, w.hullAt_le_hull θ _ M A, w.hull_le_mul, ← Samp.mean_rank_sampled, k.mean_le]
  apply le_of_eq; field_simp

theorem le_unitHull (p : V.e ≤ θ) (t) (l : 0 ≤ t) : min t 1 * unitHull w r κ M A V.e 1 ≤ unitHull w r κ M A θ t := by
  obtain ⟨⟨-, -, -, _, -⟩, -, b, _, _, -⟩ := h
  refine le_trans ?_ (unitHull_mono b p (min_le_left t 1))
  simp only [unitHull, Weight.hullAt, one_mul, ← mul_div_assoc]
  grw [w.mul_lenHull_le κ M _ (min_le_right t 1)]

theorem step {T : Set Site} (ct : T.Countable) (ot : ∀ z, On T (V.kernel z)) (om : Lies Tᶜ M) (oa : ∀ z, On Tᶜ (A z)) {l m : ℕ} {τ g D x x' : ℝ} {Y}
    (c : Corank M Y (D * (κ * r))) (b : Begun w M A V.kernel T V.θ V.e l (m * τ) Y (g * r / V.degree)) (m0 : 0 < m) (lo : V.e ≤ τ)
    (hi : m * τ ≤ V.θ) (x0 : 0 ≤ x') (xx : x' ≤ x) : ∃ σ g' D' Y', Corank M Y' ((D + D') * (κ * r)) ∧
      Begun w M A V.kernel T V.θ V.e (l + 1) τ Y' ((g + g') * r / V.degree) ∧ (∀ t, 0 ≤ t → unitHull w r κ M A (m * τ) t ≤ D + t * σ) ∧
      let H := unitHull w (r * V.rank) (κ * V.degree) M (fun z => A z ⊔ V.kernel z) (m * τ)
      (x - x') * σ ≤ H x - H x' + 2 * x * w.mass / m + (x * g' - D') / (V.degree * V.rank) := by
  have rank := h.rankLE_mul.mean_le
  obtain ⟨⟨_, _, v, e0, -⟩, o, bd, _, _, -⟩ := h
  have := o.hasLim
  have τ0 := e0.trans_le lo
  have y := c.1
  obtain ⟨S, i, s, om⟩ := Lies.exists_countable om
  obtain ⟨S', i', s', -, oa⟩ := exists_countable_sites (Class.top _) oa
  obtain ⟨U, cu, oy⟩ := exists_lies Y
  obtain ⟨u, f, d⟩ := exists_copy (s.union s') ct ((s.union s').union cu) (by sites)
  have eM : move u M = M := Lies.fixed (Lies.inl om) f
  have eA (z) : perm u (A z ⊔ V.kernel z) = A z ⊔ perm u (V.kernel z) := by rw [Hom.map_sup, On.fixed (On.inr (oa z)) f]
  obtain ⟨Y', D', c', k⟩ := exists_cut w (fun z => A z ⊔ perm u (V.kernel z)) (x := x * (κ * V.degree)) (x' := x' * (κ * V.degree)) y bd e0 lo m0
    (by positivity) (by gcongr)
  have b' := b.cut y c'.1 τ0.le (le_mul_of_one_le_left τ0.le (mod_cast m0)) hi (u := u) (by sites) (by sites) fun z => by sites [oa z]
  generalize cutGain _ _ _ _ _ M Y Y' = G at k b'
  have share : w.shareAt (m * τ) M (fun z => A z ⊔ perm u (V.kernel z)) Y = V.rank * w.shareAt (m * τ) M A Y := by
    simp only [Weight.shareAt, Weight.lenShare, ← mul_div_assoc]
    rw [← mean_rank_mul v (bdd_len _ _)]
    congr 2 with z
    have := oa z; have := ot z
    rw [vanish, Hom.map_sup, ← sup_assoc, len_sup_sub _ _ _, Block.rank_sys, Emb.rk_eq, vanish]
  have hull (t) := w.hullAt_move u (m * τ) t M fun z => A z ⊔ V.kernel z
  rw [Samp.mean_rank_sampled, ← w.share_emb (perm u), ← span_move] at rank
  simp only [eM, eA] at hull rank
  have := x0.trans xx
  grw [share, hull, hull, rank] at k
  refine ⟨w.shareAt (m * τ) M A Y / r, G * V.degree / r, D' / (κ * r), Y', by convert c.trans c' using 1; field_simp, by convert b' using 1; field_simp,
    fun t l => ?_, ?_⟩
  · grw [unitHull, c.hullAt_le w A (by positivity) (by positivity)]; apply le_of_eq; field_simp
  · simp only [unitHull]
    linear_combination (norm := (apply le_of_eq; field_simp; ring)) k / (κ * V.degree * (r * V.rank))

end Cuttable

theorem yomdin (N : ℕ) {x t : ℕ → ℝ} (mono : StrictMono x) (x0 : 0 ≤ x 0) (t0 : ∀ j < N, 0 ≤ t j) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ Λ in atTop,
    ∀ {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {V : Block K P} {r κ M A}, Cuttable w V Λ r κ M A → 0 < w.mass →
      ∃ θ ∈ Set.Icc V.e V.θ, ∃ a, V.Gains w Λ r M A a ∧
        yield N x t (unitHull w r κ M A θ) (unitHull w (r * V.rank) (κ * V.degree) M (fun z => A z ⊔ V.kernel z) θ) ≤ a + ε * w.mass := by
  have nn (j : ℕ) : 0 ≤ x j := x0.trans (mono.monotone j.zero_le)
  have lt (j : ℕ) : x j < x (j + 1) := mono j.lt_succ_self
  have pos (j) := (nn j).trans_lt (lt j)
  let s (j : ℕ) := (x (j + 1))⁻¹
  have ds (j) : 0 ≤ s j - s (j + 1) := sub_nonneg.2 (inv_anti₀ (pos j) (lt _).le)
  let B := ∑ j ∈ range N, (s j - s (j + 1)) * t j
  let E := ∑ j ∈ range N, (s j - s (j + 1)) * (t j * (4 * x (j + 1) / (x (j + 1) - x j)))
  obtain ⟨m, m0, large⟩ := ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop ((E + N + 1) / ε))).exists
  have m1 : (1 : ℝ) ≤ m := mod_cast m0
  filter_upwards [eventually_ge_atTop (m : ℝ), eventually_ge_atTop (N * B * m)] with Λ Λ₁ Λ₂ K _ _ P w V r κ M A h π0
  obtain ⟨⟨_, _, -, e0, deep⟩, ⟨S, T, -, ct, d, om, oa, ot⟩, bd, _, _, -⟩ := id h
  have Λ0 : 0 < Λ := by linarith
  let L := ⌊V.steps Λ⌋₊
  have hL : L ≤ V.steps Λ := Nat.floor_le (by unfold Block.steps; positivity)
  replace deep : V.e * m ^ L ≤ V.θ := by grw [← deep, Λ₁, ← Real.rpow_natCast, Real.rpow_le_rpow_of_exponent_le (m1.trans Λ₁) hL]
  have θ0 : 0 < V.θ := lt_of_lt_of_le (by positivity) deep
  have mem {l} (k : l ≤ L) : V.θ / m ^ l ∈ Set.Icc V.e V.θ :=
    ⟨(le_div_iff₀ (by positivity)).2 (by grw [pow_le_pow_right₀ m1 k, deep]), div_le_self θ0.le (one_le_pow₀ m1)⟩
  let Q (l : ℕ) (g D : ℝ) := ∃ Y, Corank M Y (D * (κ * r)) ∧ Begun w M A V.kernel T V.θ V.e l (V.θ / m ^ l) Y (g * r / V.degree)
  have up : Monotone Q := fun l l' k g D ⟨Y, c, b⟩ => ⟨Y, c, b.mono k (by gcongr)⟩
  have gains {g D} : Q L g D → V.Gains w Λ r M A g := fun ⟨_, _, b⟩ => b.witnessed (by positivity) e0 ct ot hL
  by_cases! big : ∃ g D, Q L g D ∧ B * w.mass < g
  · obtain ⟨g, D, q, k⟩ := big
    refine ⟨_, mem le_rfl, g, gains q, le_add_of_le_of_nonneg (le_trans ?_ k.le) (by positivity)⟩
    simp only [B, sum_mul, mul_assoc]
    refine sum_le_sum fun j n => mul_le_mul_of_nonneg_left ?_ (ds j)
    have t0 := t0 j (mem_range.1 n); have := nn j
    exact (sub_le_self _ (mul_nonneg t0 (div_nonneg (sub_nonneg.2 (unitHull_mono bd le_rfl (lt j).le)) (sub_pos.2 (lt j)).le))).trans
      (h.unitHull_le (by positivity) t0)
  obtain ⟨l, n, g, D, q, stop, sum⟩ := ladder Q s (L := L) (N := N) (B := B * w.mass) (δ := V.degree * V.rank * (w.mass / m))
    (ε := min 1 (V.degree * V.rank) * (w.mass / m)) ⟨M, by simpa using Corank.refl M, by rw [zero_mul, zero_div]; exact .zero⟩ up (fun j => (inv_pos.2 (pos j)).le)
    (fun g D q => ⟨big g D q, q.elim fun _ c => nonneg_of_mul_nonneg_left c.1.nonneg (by positivity)⟩) (by
      have : Λ < L * (V.degree * V.rank) := (div_lt_iff₀ (by positivity)).1 (lt_of_add_lt_add_right (Nat.lt_floor_add_one (V.steps Λ)))
      field_simp; linarith) (by positivity)
  refine ⟨_, mem n.le, g N, gains (up n.le _ _ (q N)), (sum_le_sum (g := fun j =>
    (s j - s (j + 1)) * (D j + t j * (4 * x (j + 1) / (x (j + 1) - x j)) * (w.mass / m))) fun j k => mul_le_mul_of_nonneg_left ?_ (ds j)).trans ?_⟩
  · obtain ⟨Y, c, b⟩ := q j
    have hi := (mem n.le).2
    rw [show V.θ / m ^ l = m * (V.θ / m ^ (l + 1)) by field_simp; ring] at b hi ⊢
    obtain ⟨σ, g', D', Y', c', b', h₁, h₂⟩ := h.step ct ot (Lies.compl om d.symm) (fun z => On.compl (oa z) d.symm) c b m0 (mem n).1 hi (nn j) (lt j).le
    rw [mem_range] at k
    have t0 := t0 j k; have dx := sub_pos.2 (lt j); have := pos j
    have h₃ := stop j k g' D' ⟨Y', c', b'⟩
    grw [min_le_right] at h₃
    dsimp only [s] at h₂ h₃
    specialize h₁ _ t0
    generalize unitHull w r κ M A _ = H, unitHull w (r * V.rank) _ M _ _ = H' at h₁ h₂ ⊢
    linear_combination (norm := (apply le_of_eq; field_simp; ring)) h₁ + t j / (x (j + 1) - x j) * (h₂ + x (j + 1) / (V.degree * V.rank) * h₃)
  · simp only [mul_add, ← mul_assoc _ _ (w.mass / m), sum_add_distrib, ← sum_mul]
    grw [sum, min_le_left, ← (div_le_comm₀ ε0 (by positivity)).1 large]
    apply le_of_eq; simp only [E]; ring

end RankTwoForms.Congruence.Count
