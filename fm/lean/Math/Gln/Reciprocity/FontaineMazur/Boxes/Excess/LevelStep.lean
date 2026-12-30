import Gln.Reciprocity.FontaineMazur.Boxes.Excess.OneLevel

noncomputable section

open Finset Real FontaineMazurTheory.Traces CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Boxes

open Excess

theorem Excess.inner_le_of_dist_coneAdd {X : Type} [CatZeroCone X] {x y m : X} {a : ℝ≥0} {ε : ℝ}
    (pos : (0 : ℝ) < a) (h : dist (x ∔ a • m) (y ∔ a • m) ≤ ε) : ⟪m, y⟫ ≤ ⟪m, x⟫ + ‖m‖ * ε := by
  have := inner_le_inner_add_of_dist_le h (a • m)
  rw [coneAdd_comm y, coneAdd_comm x, EuclideanCone.inner_comm, EuclideanCone.inner_comm _ (a • m),
    inner_self_coneAdd, inner_self_coneAdd, CatZeroCone.inner_smul_left, CatZeroCone.inner_smul_left,
    EuclideanCone.norm_smul] at this
  exact le_of_mul_le_mul_left (by linarith) pos

theorem Excess.exp_le_inv_pow {y C t k : ℝ} {a : ℕ} (hy : 0 < y) (hC : 0 < C) (h : t + a * C * log y ≤ k) :
    exp ((t - k) / C) ≤ (y ^ a)⁻¹ := by
  rw [← le_log_iff_exp_le (by positivity), log_inv, log_pow, div_le_iff₀ hC]
  linarith

theorem Excess.half_le_log (k : ℕ) : 1 / 2 ≤ log ((k : ℝ) + 2) := by
  linarith [log_le_log two_pos (le_add_of_nonneg_left k.cast_nonneg), log_two_gt_d9]

theorem Excess.le_pow (n a : ℕ) : a ≤ ((n : ℝ) + 2) ^ a :=
  mod_cast (Nat.lt_pow_self (by omega : 1 < n + 2)).le

theorem Excess.pow_mono (n : ℕ) {a b : ℕ} (h : a ≤ b) : ((n : ℝ) + 2) ^ a ≤ ((n : ℝ) + 2) ^ b :=
  pow_le_pow_right₀ (by linarith [n.cast_nonneg (α := ℝ)]) h

namespace IsTower

variable {Γ : Type} [Group Γ] {W : FrobeniusSetting Γ} {coarse : Subgroup Γ}

section

variable {S : W.Stage} {C t k n N : ℕ} {Ω : ℕ → Type} [∀ n, Finite (Ω n)] [∀ n, Nonempty (Ω n)]
  {x : ∀ n, Γ → S.Point (Ω n)} {m : ℕ → ∀ n, S.Point (Ω n)} (h : IsTower S coarse C t N x m) {b X : ℝ}

include h

theorem top_eq (n : ℕ) : m n n = S.whole _ ∨ m n n = S.neg _ := h.top.imp (· n) (· n)

theorem log_card_le (n : ℕ) : log (Nat.card (Ω n)) ≤ C * n := by
  obtain ⟨κ, le, eq⟩ := h.log_card
  rw [eq]; gcongr

theorem height_flag (le : t ≤ k) (le' : k ≤ n) : S.HeightLE (m k n) 0 :=
  let ⟨_, mem, l⟩ := h.ladder k n le le'
  l.height _ mem

theorem norm_flag_sq (le : t ≤ k) (le' : k ≤ N) : ‖m k N‖ ^ 2 = log (Nat.card (Ω k)) := by
  obtain ⟨D, _, _, e, flag, -⟩ := h.split k le le'
  rw [← S.norm_relabel e, flag k le_rfl]
  rcases h.top_eq k with e | e <;> simp [e, S.norm_whole_sq, S.norm_neg_sq]

theorem dist_flag_sq_le (le : t ≤ k) (le' : k ≤ N) : dist (m t N) (m k N) ^ 2 ≤ C * ((k : ℝ) - t) := by
  obtain ⟨D, _, _, e, flag, -⟩ := h.split k le le'
  obtain ⟨D', _, _, e', flag', -⟩ := h.split t le_rfl (le.trans le')
  have m1 := congrArg S.mass (flag t le)
  have m2 := congrArg S.mass (flag' t le_rfl)
  simp only [Points.mass_relabel, Points.mass_sum, Points.mass_zero, add_zero] at m1 m2
  have : ⟪m t N, m k N⟫ = log (Nat.card (Ω t)) := by
    rw [← S.inner_relabel e, flag t le, flag k le_rfl]
    rcases h.top with e | e <;> simp [e, ← m1, m2]
  obtain ⟨κ, hκ, eq⟩ := h.log_card
  rw [dist_sq_eq, this, h.norm_flag_sq le le', h.norm_flag_sq le_rfl (le.trans le'), eq, eq]
  nlinarith [(Nat.cast_le (α := ℝ)).2 le]

theorem top_inner_le (le : t ≤ k) (le' : k ≤ n) (hb : 0 < b) (hX : 0 < X) (γ : Γ) :
    ⟪m n n, S.centre (fun _ => x n) b X γ⟫ ≤ ⟪m k n, S.centre (fun _ => x n) b X γ⟫ :=
  have bary := S.isBarycentre_centre (fun _ => x n) hb hX γ
  (top_inner (h.top_eq n) bary).trans_le
    ((S.integral_mono fun _ _ _ => h.inner_le k n le le' _).trans (bary.test (h.height_flag le le')))

theorem step (le : t ≤ n) (le' : k ≤ n) (le'' : n ≤ N) (hb : 0 < b) (hX : 0 < X) (γ : Γ) {q : ℕ}
    (v : S.Place q) (δ : ℝ) {ε : ℝ} (hε : C * exp (((t : ℝ) - n) / C) ≤ ε) {E : ℕ → ℕ → ℝ}
    (hE : ∀ k n, E k n = (S.atDepth v δ).pair (m k n) (S.centre (fun _ => x n) b X γ) -
      ⟪m n n, S.centre (fun _ => x n) b X γ⟫) :
    E k N ≤ E k n + E n N + ‖m k N‖ * (4 * ε + 4 * √(4 * C * E n N)) + 4 * (‖m n N‖ * ε) := by
  obtain ⟨D, _, _, e, flag, near⟩ := h.split n le le''
  have ε0 : 0 ≤ ε := le_trans (by positivity) hε
  have flag' (k) (hk : k ≤ n) : m k N = S.relabel e.symm (S.sum (m k n) 0) := by simp [← flag k hk]
  obtain ⟨J, hJ, opp, splits⟩ : ∃ J, S.HeightLE J 0 ∧ IsOpposite (m n n) J ∧ ∀ y, Splits (m n n) J y := by
    rcases h.top_eq n with e | e <;> rw [e]
    exacts [⟨_, S.height_neg _, S.isOpposite _, S.splits⟩,
      ⟨_, S.height_whole _, (S.isOpposite _).symm, fun y => (S.splits y).symm⟩]
  have hm := h.height_flag le le''
  have hm' := S.height_relabel (S.constant_sum hJ S.height_zero) e.symm
  have opp' : IsOpposite (m n N) (S.relabel e.symm (S.sum J 0)) := by
    rw [flag' n le_rfl]
    exact (S.isConeEmbedding_relabel _).isOpposite (Points.isOpposite_sum opp (coneAdd_zero 0))
  have splits' (y) : Splits (m n N) (S.relabel e.symm (S.sum J 0)) (S.relabel e.symm (S.sum y 0)) := by
    simpa [Splits, flag' n le_rfl] using splits y
  have near' (g) : dist (x N g ∔ (C : ℝ≥0) • m n N)
      (S.relabel e.symm (S.sum (x n g) 0) ∔ (C : ℝ≥0) • m n N) ≤ ε := by
    rw [← S.dist_relabel e]
    simpa [S.relabel_coneAdd, S.relabel_smul, flag n le_rfl, S.smul_sum, S.sum_coneAdd_sum] using
      (near g).trans hε
  have bary (n) := S.isBarycentre_centre (fun _ => x n) hb hX γ
  have slip := (bary N).degenerationError_le ((bary n).sum_zero.relabel e.symm) hm hm' opp' (fun _ _ _ => splits' _)
    (a := fun _ _ => C) (A := 4 * C)
    (integral_le_four_mul _ hX ε0 fun _ _ => expect_le univ_nonempty fun _ _ => near' _)
    (integral_le_four_mul _ hX (NNReal.coe_nonneg C) (by simp)) (S.atDepth v δ)
  have lower := (top_inner (h.top_eq N) (bary N)).trans_le
    (S.integral_mono fun _ _ _ => h.inner_le n N le le'' _)
  have main := ((S.opposed v δ hm hm' opp').smul (4 * C)).pair_le_pair_add_norm_mul_slip ((splits' (m k n)).smul_pair _)
    ((splits' (S.centre (fun _ => x n) b X γ)).smul_pair _) (S.centre (fun _ => x N) b X γ)
  rw [Points.Pairing.pair_relabel, Points.Pairing.pair_sum, Points.Pairing.pair_zero, ← flag' k le'] at main
  have n0 := EuclideanCone.norm_nonneg (m k N)
  grw [slip, ← lower, ← hE] at main
  have masses := integral_le_four_mul S.toModel hX (mul_nonneg (EuclideanCone.norm_nonneg (m n N)) ε0)
    (f := fun _ w => ⟪m n n, x n (γ⁻¹ * S.frob w)⟫ - ⟪m n N, x N (γ⁻¹ * S.frob w)⟫) fun _ _ =>
    expect_le univ_nonempty fun w _ => sub_le_iff_le_add'.2 (le_trans (by simp [flag' n le_rfl])
      (inner_le_of_dist_coneAdd (by simpa using h.pos) (near' _)))
  rw [S.integral_sub, ← top_inner (h.top_eq n) (bary n)] at masses
  push_cast at main
  linarith [hE k N, hE k n, hE n N, ((bary N).test hm).trans ((S.atDepth v δ).inner_le_pair _ _)]

end

variable (W coarse) in
theorem level [coarse.Normal] (C₀ A : ℕ) : ∃ C : ℕ, ∀ {S : W.Stage} {t N : ℕ} {Ω : ℕ → Type}
    [∀ n, Finite (Ω n)] [∀ n, Nonempty (Ω n)] {x : ∀ n, Γ → S.Point (Ω n)} {m : ℕ → ∀ n, S.Point (Ω n)},
    IsTower S coarse C₀ t N x m → ∀ {k n : ℕ}, t + C * log (n + 2) ≤ k → k ≤ n → n ≤ N →
    ∀ {q : ℕ}, q.Prime → q ∉ W.bad → ∀ {b X δ : ℝ}, 0 < b → q * ((N : ℝ) + 2) ^ C ≤ X →
    b * q ^ 2 * ((N : ℝ) + 2) ^ C ≤ δ → ∀ γ : S.Place q → Γ,
    𝔼 v, ((S.atDepth v δ).pair (m k n) (S.centre (fun _ => x n) b X (γ v)) -
      ⟪m n n, S.centre (fun _ => x n) b X (γ v)⟫) ≤ (((n : ℝ) + 2) ^ A)⁻¹ := by
  obtain ⟨C₁, hC₁⟩ := exists_level W coarse
  obtain ⟨a, ha⟩ : ∃ a, a = 22 + W.bad.sup id + coarse.index + C₁ + C₀ + A := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (a * C₁ + 1) * C₀ + a * C₁ := ⟨_, rfl⟩
  refine ⟨c * C₀ + a * C₁, fun {S t N Ω _ _ x m} h k n gap kn nN q hq good b X δ hb hX hδ γ => ?_⟩
  have log0 : 0 ≤ log ((n : ℝ) + 2) := by linarith [half_le_log n]
  have tk : t ≤ k := Nat.cast_le.1 ((le_add_of_nonneg_right (by positivity)).trans gap)
  have tn := tk.trans kn
  have big {i : ℕ} (le : i ≤ a) := (Nat.cast_le.2 le).trans (le_pow n a)
  have lin : C₀ * ((n : ℝ) + 1) ≤ ((n : ℝ) + 2) ^ a := by
    grw [← pow_mono n (by omega : C₀ + 1 ≤ a), pow_succ, ← le_pow]
    gcongr; norm_num
  have large : 22 ≤ ((n : ℝ) + 2) ^ a := big (i := 22) (by omega)
  obtain ⟨𝒞, mem, l⟩ := h.ladder k n tk kn
  have bounded : IsBounded S coarse (((n : ℝ) + 2) ^ a) (x n) (m k n) (m n n) :=
    { large
      bad_lt p hp := lt_of_lt_of_le (Nat.cast_lt.2 ((le_sup (f := id) hp).trans_lt (by omega))) (big le_rfl)
      index_le := big (by omega)
      level_le := h.level_le
      log_card_le := by linarith [h.log_card_le n, C₀.cast_nonneg (α := ℝ)]
      top_eq := h.top_eq n
      invariant := (h.invariant n tn nN).imp fun _ e => ⟨e.1, e.2.1, e.2.2.1.trans lin, e.2.2.2⟩
      symmetric g hg := (h.symmetric n tn g hg).imp fun _ e => ⟨e.1 k kn, e.2⟩
      tame g := isTame_mono (h.tame n tn g) (pow_mono n (by omega))
      norm_le g := by
        have := h.norm_sq_le n tn g
        grw [tn, lin] at this
        nlinarith
      inner_le := h.inner_le k n tk kn
      height := l.height _ mem
      norm_sq_le := l.norm_sq_le _ mem }
  have le : (((n : ℝ) + 2) ^ a) ^ C₁ ≤ ((N : ℝ) + 2) ^ (c * C₀ + a * C₁) := by
    grw [← pow_mul, nN]; exact pow_mono N (by omega)
  refine (hC₁ bounded (big (by omega)) l mem (fun p hp => ?_) hq good hb (by grw [le, hX]) (by grw [le, hδ])
    γ).trans (inv_anti₀ (by positivity) (pow_mono n (by omega)))
  grw [hp, exp_le_inv_pow (y := n + 2) (a := c) (by positivity) (mod_cast h.pos)
    (le_trans (by gcongr; norm_cast; omega) gap)]
  rw [← pow_mul, ← pow_succ, ← pow_mul, hc, pow_add, mul_inv, mul_inv_cancel_left₀ (by positivity)]

end IsTower

end FontaineMazurTheory.Boxes
