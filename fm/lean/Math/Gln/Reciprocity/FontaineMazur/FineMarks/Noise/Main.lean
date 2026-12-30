import Gln.Reciprocity.FontaineMazur.FineMarks.Noise.BoxAgreement
import Gln.Reciprocity.FontaineMazur.FineMarks.Noise.TightBoxForm
import Gln.Reciprocity.FontaineMazur.FineMarks.Noise.PoleLowerFrequency

noncomputable section

open Real Filter CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Boxes
open scoped BigOperators

namespace FontaineMazurTheory.Fine.Member

open FibrePointBoxesNoise

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} (T : Member B W)

theorem exists_norm_graph_le : ∃ a C : ℝ, a < 1 ∧ ∀ᶠ X : ℝ in atTop, ∀ S, T.Sees S X → ∀ k : ℕ, 1 ≤ k →
    k ≤ log X ^ 3 → ∀ h : ℕ → Γ → B.Digits k → B.Digits k,
      ‖T.graph S k X h‖ ^ 2 ≤ log (Nat.card (T.Reg k)) + C * (k : ℝ) ^ a := by
  obtain ⟨C, h⟩ := eventually_norm_sq_le T
  exact ⟨_, C, one_half_lt_one, h.mono fun X h S sees k one le f => h S sees one le (isOver_graphInfoSubWhole T S f) 1 one_pos⟩

theorem exists_noise_dist_infoSubWholeBox_sq_le : ∃ a C : ℝ, a < 1 ∧ ∀ᶠ X : ℝ in atTop, ∀ S, T.Sees S X → ∀ k : ℕ, 1 ≤ k →
    k ≤ log X ^ 3 → ∀ γ, dist (T.fibrePointNoiseBox S k X)
      (S.relabel (T.act (2 * k) γ) (T.reader.box S k (2 * k) 1 X γ) ∔ S.neg _) ^ 2 ≤ C * (k : ℝ) ^ a := by
  obtain ⟨a, C, -, lt, -, h⟩ := exists_of_small (short_dist_lineInfoSubWhole_box T)
  refine ⟨a, C, lt, ?_⟩
  filter_upwards [h, eventually_isLarge W] with X h large S sees k one le γ
  exact h ⟨S, k, 1, X, γ, one, le, one_pos, large, sees⟩ rfl

theorem exists_pole_dualForm_le : ∃ a C : ℝ, a < 1 ∧ ∀ q : ℕ, q.Prime → q ∉ W.bad → ∀ θ : ℝ, 0 < θ →
    ∀ᶠ X : ℝ in atTop, ∀ S, T.Sees S X → ∀ k : ℕ, 1 ≤ k → k ≤ log X ^ 3 →
      𝔼 v : S.Place q, pole (S.atDepth v (θ * X)) (T.dualForm S k X) ≤ C * (k : ℝ) ^ a := by
  obtain ⟨E, small, key⟩ := exists_expect_pole_form_le T
  obtain ⟨a, C, -, lt, -, h⟩ := exists_of_small small
  refine ⟨a, C, lt, fun q prime good θ pos => ?_⟩
  filter_upwards [h, eventually_comap.1 (key q prime good θ pos), eventually_isLarge W] with X h key large S sees k one le
  let c : Case T := ⟨S, k, 1, X, 1, one, le, one_pos, large, sees⟩
  exact (key c rfl rfl).trans (h c rfl)

theorem exists_pole_twist_le : ∃ a C : ℝ, a < 1 ∧ ∀ q : ℕ, q.Prime → q ∉ W.bad → ∀ θ : ℝ, 0 < θ →
    ∀ᶠ X : ℝ in atTop, ∀ S, T.Sees S X → ∀ k : ℕ, 1 ≤ k → k ≤ log X ^ 3 →
      𝔼 v : S.Place q, pole (S.atDepth v (θ * X)) (T.twist S k X) ≤ C * (k : ℝ) ^ a := by
  obtain ⟨A, D, descend⟩ := exists_descend T
  obtain ⟨e, small, shallow⟩ := exists_shallow T (A + 1)
  obtain ⟨K, weight⟩ := exists_weight_near T
  obtain ⟨a, C, -, lt, -, h⟩ := exists_of_small ((small.add
    ((bounded_mul (T.rank * B.unit)).small_sqrt.const_mul |D|)).add ((scale T).small_const (K * B.unit)))
  refine ⟨a, C, lt, fun q prime good θ pos => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_ge θ⁻¹
  rw [inv_le_iff_one_le_mul₀ pos] at hm
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, q ^ (m * T.coarse.index) = Q := ⟨_, rfl⟩
  have Q_one : 1 ≤ Q := hQ ▸ one_le_pow₀ (mod_cast prime.pos)
  have Q_large : m ≤ Q := hQ ▸ mod_cast (Nat.le_mul_of_pos_right m
    (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)).trans (Nat.lt_pow_self prime.one_lt).le
  have lower := (tendsto_id.atTop_div_const (one_pos.trans_le Q_one)).eventually (shallow.and
    ((((tendsto_pow_atTop three_ne_zero).comp tendsto_log_atTop).eventually_ge_atTop (m : ℝ)).and
      ((Finset.Icc 1 m).eventually_all.2 fun k hk => descend k (Finset.mem_Icc.1 hk).1)))
  filter_upwards [h, shallow, lower, eventually_isLarge W] with X h shallow ⟨shallow', cube, descend⟩ large S sees k one le
  have X_pos := large.pos
  have two : (1 : ℝ) ≤ 2 * k := by norm_cast; omega
  have key : 𝔼 v : S.Place q, (S.atDepth v (θ * X)).pair (S.info Prod.fst) (twistAt T S k 1 X) + T.rank * B.unit * k ≤
      e k + |D| * √(T.rank * B.unit * k) := by
    obtain big | few := le_total m k
    · refine le_add_of_le_of_nonneg (shallow S sees k one le q prime _ ?_) (by positivity)
      have : (m : ℝ) ≤ (2 * k) ^ (A + 1) := le_trans (by norm_cast; omega) (le_self_pow₀ two A.succ_ne_zero)
      grw [← this, ← mul_assoc, ← hm, one_mul]
    have below := div_le_self X_pos.le Q_one
    have sees' : T.Sees S (X / Q) := ⟨sees.1, fun n h => sees.2 n (h.trans below), fun n h => sees.3 n (h.trans below)⟩
    have first := descend k (Finset.mem_Icc.2 ⟨one, few⟩) S sees' q prime good m
    have second := shallow' S sees' k one ((Nat.cast_le.2 few).trans cube) q prime (X / Q / (2 * k) ^ A) (by
      rw [pow_succ', mul_assoc, mul_div_cancel₀ _ (by positivity)]
      exact le_mul_of_one_le_left (by positivity : 0 ≤ X / Q) two)
    rw [id] at first second
    rw [hQ, mul_div_cancel₀ _ (by positivity)] at first
    have deep : X / Q / (2 * k) ^ A ≤ θ * X := (div_le_self (by positivity) (one_le_pow₀ two)).trans (by
      rw [div_le_iff₀' (by positivity)]
      grw [← Q_large, ← mul_assoc, ← hm, one_mul])
    grw [← le_abs_self D]
    linarith [Finset.expect_le_expect (s := .univ) fun (v : S.Place q) _ =>
      S.pair_anti v (by positivity) deep (S.info Prod.fst) (twistAt T S k 1 X)]
  let c : Case T := ⟨S, k, 1, X, 1, one, le, one_pos, large, sees⟩
  have mass : S.mass (twistAt T S k 1 X) = _ :=
    c.mass_lower fun p g => (isMark_norm_mass_twistInfoSubWhole T S.toPoints k (⌈X ^ T.w⌉₊ / p ^ T.w) g).2.2
  have near := mul_le_mul_of_nonneg_right ((mul_le_mul (le_abs_self _) (lt_add_one (c.k : ℝ)).le (by positivity)
    (by positivity)).trans (weight c)) B.unit_pos.le
  refine le_trans ?_ (h c rfl)
  rw [show T.twist S k X = twistAt T S k 1 X from rfl]
  simp only [pole, Points.Pairing.noise_pair_fibrePoint_eq, Finset.expect_sub_distrib, Fintype.expect_const, mass, c] at near ⊢
  linarith

end FontaineMazurTheory.Fine.Member
