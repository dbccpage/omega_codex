import Gln.Reciprocity.FontaineMazur.FineMarks.Noise.TightPoint

noncomputable section

open Function Real Filter CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Boxes
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Fine.FibrePointBoxesNoise

theorem expect_pair_le_add {M : Model} {Ω : Type} [Finite Ω] [Nonempty Ω] {x x' : M.Point Ω} {ε : ℝ}
    (h : dist x x' ≤ ε) (y : M.Point Ω) (q : ℕ) (δ : ℝ) :
    𝔼 v : M.Place q, (M.atDepth v δ).pair y x ≤ 𝔼 v : M.Place q, (M.atDepth v δ).pair y x' + ‖y‖ * ε := by
  rw [← sub_le_iff_le_add', ← Finset.expect_sub_distrib]
  exact Finset.expect_le Finset.univ_nonempty fun v _ => (le_abs_self _).trans
    (((M.atDepth v δ).abs_pair_sub_le_right ..).trans (mul_le_mul_of_nonneg_left h (EuclideanCone.norm_nonneg _)))

theorem AreGraphs.expect_pair_le {M : Model} {Ω V R : Type} [AddCommGroup Ω] [Finite Ω] [AddCommGroup V] [Finite V]
    [AddCommGroup R] [Finite R] {s a x} {f : Ω →+ V} (h : AreGraphs R M s a f x) {d δ : ℝ} (nonneg : 0 ≤ d)
    (tight : ∀ {B η}, M.IsBarycentre s B (fun p v => a p v • x p v) η → log (Nat.card V) - ‖η‖ ^ 2 ≤ d ^ 2)
    {q : ℕ} (prime : q.Prime) (m : ℕ) {B η} (hη : M.IsBarycentre s B (fun p v => a p v • x p v) η) (le : B ≤ 2 ^ m * δ) :
    𝔼 v : M.Place q, (M.atDepth v δ).pair (M.info f) η + log (Nat.card V) ≤ d ^ 2 + 2 * (m + 1) * d * ‖M.info f‖ := by
  induction m generalizing B η with
  | zero =>
    rw [pow_zero, one_mul] at le
    have pos := hη.pos.trans_le le
    have half : 1 / 2 ≤ log q :=
      le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos (mod_cast prime.two_le))
    have key := M.liouville (s := {q}) (by simpa) pos (M.height_info f) (M.height_mono (h.heightLE hη)
      (show _ ≤ 2 * (δ * log q) * d ^ 2 from
        mul_le_mul_of_nonneg (by nlinarith) (tight hη) hη.pos.le (sq_nonneg _)))
    rw [Finset.sum_singleton, Finset.sum_singleton,
      show 2 * (δ * log q) * (2 * (δ * log q) * d ^ 2) = (2 * (δ * log q) * d) ^ 2 by ring, sqrt_sq (by positivity)] at key
    have : 𝔼 v : M.Place q, (M.atDepth v δ).pair (M.info f) η - ⟪M.info f, η⟫ ≤ 2 * d * ‖M.info f‖ :=
      le_of_mul_le_mul_left (a := δ * log q) (by linarith) (mul_pos pos (by linarith))
    push_cast
    linarith [h.norm_sq_add_inner_nonpos hη, tight hη]
  | succ m ih =>
    have pos := hη.pos
    obtain ⟨η', hη'⟩ := M.exists_isBarycentre hη.prime (half_pos pos) fun p v => a p v • x p v
    have sq := h.dist_sq_le hη hη' (half_le_self pos.le)
    rw [show B / (B / 2) = 2 by field_simp] at sq
    have near : dist η η' ≤ 2 * d := le_of_sq_le_sq (by linarith [tight hη]) (by positivity)
    push_cast
    linarith [expect_pair_le_add near (M.info f) q δ, ih hη' (by rw [pow_succ] at le; linarith)]

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} (T : Member B W)

theorem norm_info_fst (P : Points) (k : ℕ) :
    ‖P.info (Prod.fst : T.Reg k × T.Reg k → _)‖ = √(T.rank * B.unit * k) := by
  rw [P.norm_info isUniform_fst, logRange_of_surjective Prod.fst_surjective, T.log_card_reg]

theorem small_mul_log {f : Case T → ℝ} (h : (scale T).Small f) : (scale T).Small fun c => f c * log c.k := by
  obtain ⟨a, C, -, lt, nonneg, h⟩ := h
  refine small_of_le (small_rpow (C / ((1 - a) / 2)) (a := a + (1 - a) / 2) (by linarith)) (h.mono fun c h => ?_)
  rw [rpow_add (one_pos.trans_le c.one_le)]
  exact (mul_le_mul h (log_natCast_le_rpow_div c.k (ε := (1 - a) / 2) (by linarith)) (by positivity)
    (by positivity)).trans_eq (by ring)

theorem exists_shallow (A : ℕ) : ∃ e : ℕ → ℝ, ((scale T).Small fun c => e c.k) ∧ ∀ᶠ X in atTop, ∀ S, T.Sees S X →
    ∀ k : ℕ, 1 ≤ k → k ≤ log X ^ 3 → ∀ q : ℕ, q.Prime → ∀ δ : ℝ, X ≤ (2 * k) ^ A * δ →
    𝔼 v : S.Place q, (S.atDepth v δ).pair (S.info Prod.fst) (twistAt T S k 1 X) + T.rank * B.unit * k ≤ e k := by
  obtain ⟨a, C, -, lt, nonneg, tight⟩ := exists_of_small (tight_twistAt T)
  let d (k : ℕ) := √(C * (k : ℝ) ^ a + (2 * √(T.rank * B.unit * k) + 1))
  have root := (bounded_mul (T := T) (T.rank * B.unit)).small_sqrt
  have short : (scale T).Short fun c => d c.k :=
    ((small_rpow C lt).add ((root.const_mul 2).add (scale T).small_one)).short_sqrt
  have mul := short.mul_sqrt (bounded_mul (T.rank * B.unit))
  refine ⟨fun k => d k ^ 2 + 2 * ((2 * log k + 2) * A + 1) * d k * √(T.rank * B.unit * k) + √(T.rank * B.unit * k),
    (((short.small.add root).add ((small_mul_log T mul).const_mul (4 * A))).add (mul.const_mul (4 * A + 2))).mono
      fun c => by linarith, ?_⟩
  filter_upwards [tight, eventually_areGraphs T, eventually_isLarge W] with X tight h large S sees k one le q prime δ deep
  obtain ⟨w, graphs, near⟩ := h S sees le (f := .fst _ _)
    (z := fun p => twistedFibrePoint T S.toPoints k (⌈X ^ T.w⌉₊ / p ^ T.w)) (isOver_graphInfoSubWhole T S _)
  obtain ⟨η, hη, close⟩ := near 1 one_pos
  have pos := large.pos
  have key := graphs.expect_pair_le (d := d k) (δ := δ) (sqrt_nonneg _) (fun {b ξ} hξ => by
    obtain ⟨ξ', hξ', close⟩ := near _ (div_pos hξ.pos pos)
    rw [div_mul_cancel₀ _ pos.ne'] at hξ'
    obtain rfl := hξ.unique hξ'
    have root := le_sqrt_of_sq_le (graphs.norm_sq_le hξ)
    have : ‖twistAt T S k (b / X) X‖ ≤ 1 + ‖ξ‖ := (dist_triangle _ ξ 0).trans (add_le_add close le_rfl)
    rw [T.log_card_reg] at root ⊢
    rw [sq_sqrt (by positivity)]
    have tight := tight ⟨S, k, _, X, 1, one, le, div_pos hξ.pos pos, large, sees⟩ rfl
    dsimp only at tight
    linarith [pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) this 2]) prime ((⌈2 * log k⌉₊ + 1) * A) hη (by
    have : 0 < δ := pos_of_mul_pos_right (pos.trans_le deep) (by positivity)
    rw [one_mul, pow_mul, pow_succ']
    refine deep.trans ?_
    gcongr
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow]
    nlinarith [Nat.le_ceil (2 * log k), log_natCast_nonneg k, log_two_gt_d9])
  have move := expect_pair_le_add (x := twistAt T S k 1 X) close (S.info Prod.fst) q δ
  rw [AddMonoidHom.coe_fst, T.log_card_reg] at key
  rw [norm_info_fst] at key move
  push_cast at key
  grw [(Nat.ceil_lt_add_one (a := 2 * log k) (by positivity)).le] at key
  linarith

end FontaineMazurTheory.Fine.FibrePointBoxesNoise
