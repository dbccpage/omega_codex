import Gln.Reciprocity.FontaineMazur.Boxes.Excess.LevelStep

noncomputable section

open Finset Real FontaineMazurTheory.Traces CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Boxes

open Excess

variable {Γ : Type} [Group Γ] (W : FrobeniusSetting Γ) (coarse : Subgroup Γ) [coarse.Normal] (C₀ : ℕ)

theorem IsTower.excess_le (A : ℕ) : ∃ C : ℕ, ∀ {S : W.Stage} {t N : ℕ} {Ω : ℕ → Type} [∀ n, Finite (Ω n)]
    [∀ n, Nonempty (Ω n)] {x : ∀ n, Γ → S.Point (Ω n)} {m : ℕ → ∀ n, S.Point (Ω n)},
    IsTower S coarse C₀ t N x m → ∀ {k : ℕ}, t + C * log (k + 2) ≤ k → k ≤ N →
    ∀ {q : ℕ}, q.Prime → q ∉ W.bad → ∀ {b X δ : ℝ}, 0 < b → q * ((N : ℝ) + 2) ^ C ≤ X →
    b * q ^ 2 * ((N : ℝ) + 2) ^ C ≤ δ → ∀ γ : S.Place q → Γ,
    𝔼 v, ((S.atDepth v δ).pair (m k N) (S.centre (fun _ => x N) b X (γ v)) -
      ⟪m N N, S.centre (fun _ => x N) b X (γ v)⟫) ≤ ((k : ℝ) ^ A)⁻¹ := by
  obtain ⟨a, ha⟩ : ∃ a, a = A + 5 := ⟨_, rfl⟩
  obtain ⟨C₁, hC₁⟩ := IsTower.level W coarse C₀ (2 * a)
  obtain ⟨C, hC⟩ : ∃ C, C = 4 * C₁ + 2 * a * C₀ + 2 * C₀ + 28 := ⟨_, rfl⟩
  refine ⟨C, fun {S t N Ω _ _ x m} h k gap kN q hq good b X δ hb hX hδ γ => ?_⟩
  have Xpos : 0 < X := lt_of_lt_of_le (by positivity [hq.pos]) hX
  have large {k : ℕ} (gap : t + C * log (k + 2) ≤ k) : t + C₀ + 14 ≤ k := by
    grw [← half_le_log] at gap
    have : 2 * t + C ≤ 2 * k := by rify; linarith
    omega
  let E (k n : ℕ) (v : S.Place q) := (S.atDepth v δ).pair (m k n) (S.centre (fun _ => x n) b X (γ v)) -
    ⟪m n n, S.centre (fun _ => x n) b X (γ v)⟫
  have := large gap
  suffices 𝔼 v, E k N v ≤ ((k : ℝ) ^ a)⁻¹ from this.trans (inv_pow_le_inv_pow_of_le (by norm_cast; omega) (by omega))
  clear this
  induction hd : N - k using Nat.strong_induction_on generalizing k with | _ d ih
  have big := large gap
  have k14 : (14 : ℝ) ≤ k := by norm_cast; omega
  have kC : (C₀ : ℝ) ≤ k := by norm_cast; omega
  have k1 : (1 : ℝ) ≤ k := by linarith
  have log0 : 0 ≤ log ((k : ℝ) + 2) := by linarith [half_le_log k]
  have logs {n : ℕ} (le : n ≤ k ^ 4) : log ((n : ℝ) + 2) ≤ 4 * log ((k : ℝ) + 2) :=
    (log_le_log (by positivity) (by norm_cast; ring_nf; omega)).trans (log_pow _ 4).le
  have low {n : ℕ} (kn : k ≤ n) (le : n ≤ k ^ 4) (nN : n ≤ N) : 𝔼 v, E k n v ≤ ((k : ℝ) ^ (2 * a))⁻¹ := by
    have mono := pow_mono N (by omega : C₁ ≤ C)
    refine (hC₁ h ?_ kn nN hq good hb (by grw [mono, hX]) (by grw [mono, hδ]) γ).trans (by
      gcongr; norm_cast; omega)
    grw [logs le, ← mul_assoc]
    exact le_trans (by gcongr; norm_cast; omega) gap
  rcases le_total N (k ^ 4) with le | le
  · exact (low kN le le_rfl).trans (inv_pow_le_inv_pow_of_le k1 (by omega))
  have four : 4 * k ≤ k ^ 4 := Nat.mul_le_mul_right k (le_trans (by omega) (Nat.le_self_pow three_ne_zero k))
  have four' : (4 * k : ℝ) ≤ (k ^ 4 : ℕ) := mod_cast four
  have e1 := low (by omega) le_rfl le
  set u := ((k : ℝ) ^ (2 * a))⁻¹ with hu
  have u0 : 0 < u := by positivity
  have u1 : u ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ k1)
  have e2 : 𝔼 v, E (k ^ 4) N v ≤ u ^ 2 := (ih (N - k ^ 4) (by omega) (k ^ 4)
    (by grw [logs le_rfl]; linarith [t.cast_nonneg (α := ℝ)]) le rfl).trans_eq (by rw [hu]; push_cast; ring)
  have e3 : 𝔼 v, √(4 * C₀ * E (k ^ 4) N v) ≤ k * u := by
    refine (expect_sqrt_le fun v => mul_nonneg (by positivity) (sub_nonneg.2
      ((h.top_inner_le (by omega) le hb Xpos _).trans (Points.Pairing.inner_le_pair ..)))).trans ?_
    rw [sqrt_le_left (by positivity), ← mul_expect, mul_pow]
    exact (mul_le_mul_of_nonneg_left e2 (by positivity)).trans (by gcongr; nlinarith)
  have hε : C₀ * exp (((t : ℝ) - (k ^ 4 : ℕ)) / C₀) ≤ k * u := by
    gcongr
    refine exp_le_inv_pow (by positivity) (mod_cast h.pos) (le_trans ?_ (gap.trans (by linarith)))
    have := log_nonneg k1
    gcongr
    · norm_cast; omega
    · linarith
  have n1 : ‖m k N‖ ≤ k := le_of_sq_le_sq (by
    grw [h.norm_flag_sq (by omega) kN, h.log_card_le, kC, sq]) k.cast_nonneg
  have n2 : ‖m (k ^ 4) N‖ ≤ (k : ℝ) ^ 3 := le_of_sq_le_sq (by
    grw [h.norm_flag_sq (by omega) le, h.log_card_le, kC.trans (le_self_pow₀ k1 two_ne_zero)]
    push_cast; linarith) (by positivity)
  refine (expect_le_expect fun v _ => h.step (k := k) (by omega) (by omega) le hb Xpos (γ v) v δ hε
    (E := fun k n => E k n v) fun _ _ => rfl).trans ?_
  simp only [expect_add_distrib, ← mul_expect, Fintype.expect_const]
  have := EuclideanCone.norm_nonneg (m k N)
  grw [e1, e2, e3, n1, n2]
  have poly : 1 + u + 8 * (k : ℝ) ^ 2 + 4 * (k : ℝ) ^ 4 ≤ (k : ℝ) ^ a := by
    linarith [pow_le_pow_right₀ k1 (by omega : 5 ≤ a), pow_le_pow_right₀ k1 (by omega : 2 ≤ 4),
      one_le_pow₀ (n := 4) k1, mul_le_mul_of_nonneg_right k14 (by positivity : 0 ≤ (k : ℝ) ^ 4)]
  rw [show ((k : ℝ) ^ a)⁻¹ = (k : ℝ) ^ a * u by rw [hu]; field_simp; ring]
  linarith [mul_le_mul_of_nonneg_right poly u0.le]

theorem IsTower.excess_size_le : ∃ C : ℕ, ∀ {S : W.Stage} {t N : ℕ} {Ω : ℕ → Type} [∀ n, Finite (Ω n)]
    [∀ n, Nonempty (Ω n)] {x : ∀ n, Γ → S.Point (Ω n)} {m : ℕ → ∀ n, S.Point (Ω n)},
    IsTower S coarse C₀ t N x m → 1 ≤ t → t ≤ N →
    ∀ {q : ℕ}, q.Prime → q ∉ W.bad → ∀ {b X δ : ℝ}, 0 < b → q * ((N : ℝ) + 2) ^ C ≤ X →
    b * q ^ 2 * ((N : ℝ) + 2) ^ C ≤ δ → ∀ γ : S.Place q → Γ,
    𝔼 v, ((S.atDepth v δ).pair (m t N) (S.centre (fun _ => x N) b X (γ v)) -
      ⟪m N N, S.centre (fun _ => x N) b X (γ v)⟫) ≤ C * (t : ℝ) ^ (3 / 4 : ℝ) := by
  obtain ⟨C, hC⟩ := IsTower.excess_le W coarse C₀ 0
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * C + 3 := ⟨_, rfl⟩
  refine ⟨C + 1 + 8 * C₀ * D, fun {S t N Ω _ _ x m} h one tN q hq good b X δ hb hX hδ γ => ?_⟩
  have Xpos : 0 < X := lt_of_lt_of_le (by positivity [hq.pos]) hX
  have t1 : (1 : ℝ) ≤ t := mod_cast one
  obtain ⟨s, s1, s4, s3⟩ : ∃ s : ℝ, 1 ≤ s ∧ t = s ^ 4 ∧ (t : ℝ) ^ (3 / 4 : ℝ) = s ^ 3 := by
    refine ⟨(t : ℝ) ^ (1 / 4 : ℝ), one_le_rpow t1 (by norm_num), ?_, ?_⟩ <;>
      rw [← rpow_mul_natCast t.cast_nonneg] <;> norm_num
  have s2 : 1 ≤ s ^ 2 := one_le_pow₀ s1
  obtain ⟨r, r1, r2⟩ : ∃ r : ℕ, s ^ 2 ≤ r ∧ r ≤ 2 * s ^ 2 :=
    ⟨⌈s ^ 2⌉₊, Nat.le_ceil _, Nat.ceil_le_two_mul (by linarith)⟩
  obtain ⟨k, tk, kN, near, small⟩ : ∃ k, t ≤ k ∧ k ≤ N ∧ k ≤ t + D ^ 2 * r ∧
      𝔼 v, ((S.atDepth v δ).pair (m k N) (S.centre (fun _ => x N) b X (γ v)) -
        ⟪m N N, S.centre (fun _ => x N) b X (γ v)⟫) ≤ 1 := by
    rcases le_total N (t + D ^ 2 * r) with le | le
    · exact ⟨N, tN, le_rfl, le, by rcases h.top_eq N with e | e <;> simp [e]⟩
    have mono := pow_mono N (by omega : C ≤ C + 1 + 8 * C₀ * D)
    refine ⟨_, by omega, le, le_rfl,
      (hC h ?_ le hq good hb (by grw [mono, hX]) (by grw [mono, hδ]) γ).trans (by simp)⟩
    have : √(((t + D ^ 2 * r : ℕ) : ℝ) + 2) ≤ (D + 2) * r := by
      rw [sqrt_le_left (by positivity)]
      have a1 : s ^ 4 ≤ (r : ℝ) ^ 2 := by nlinarith
      have a2 : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
      push_cast
      linarith [mul_le_mul_of_nonneg_left a2 (sq_nonneg (D : ℝ)), (by positivity : 0 ≤ D * (r : ℝ) ^ 2)]
    grw [Primes.log_le_two_mul_sqrt (by positivity), this]
    norm_cast
    rw [hD]; ring_nf; omega
  have move (γ : Γ) : ‖S.centre (fun _ => x N) b X γ‖ * dist (m t N) (m k N) ≤ 8 * C₀ * D * s ^ 3 := by
    have n := (S.isBarycentre_centre (fun _ => x N) hb Xpos γ).norm_le fun _ _ _ =>
      le_sqrt_of_sq_le (h.norm_sq_le N tN _)
    grw [n, Window.weight_le_four le_rfl Xpos]
    refine le_of_sq_le_sq ?_ (by positivity)
    have : (k : ℝ) - t ≤ D ^ 2 * r := sub_le_iff_le_add'.2 (mod_cast near)
    grw [mul_pow, mul_pow, sq_sqrt (by positivity), h.dist_flag_sq_le tk kN, this, r2,
      show (t : ℝ) + 1 ≤ 2 * s ^ 4 by linarith]
    linarith
  refine (expect_le_expect (g := fun v => ((S.atDepth v δ).pair (m k N) (S.centre (fun _ => x N) b X (γ v)) -
    ⟪m N N, S.centre (fun _ => x N) b X (γ v)⟫) + 8 * C₀ * D * s ^ 3) fun v _ => ?_).trans ?_
  · linarith [(abs_le.1 (((S.atDepth v δ).abs_pair_sub_le_left _ _ _).trans (move (γ v)))).2]
  · rw [expect_add_distrib, Fintype.expect_const, s3]
    push_cast
    linarith [one_le_pow₀ (n := 3) s1, (by positivity : 0 ≤ C * s ^ 3)]

theorem IsTower.inner_size_le : ∃ C : ℕ, ∀ {S : W.Stage} {t N : ℕ} {Ω : ℕ → Type} [∀ n, Finite (Ω n)]
    [∀ n, Nonempty (Ω n)] {x : ∀ n, Γ → S.Point (Ω n)} {m : ℕ → ∀ n, S.Point (Ω n)},
    IsTower S coarse C₀ t N x m → 1 ≤ t → t ≤ N → ∀ {b X : ℝ}, 0 < b → ((N : ℝ) + 2) ^ C ≤ X → ∀ γ : Γ,
    ⟪m t N, S.centre (fun _ => x N) b X γ⟫ - ⟪m N N, S.centre (fun _ => x N) b X γ⟫ ≤
      C * (t : ℝ) ^ (3 / 4 : ℝ) := by
  obtain ⟨C, hC⟩ := IsTower.excess_size_le W coarse C₀
  obtain ⟨q, prime, good⟩ := Nat.infinite_setOf_prime.exists_notMem_finset W.bad
  refine ⟨q + C, fun {S t N Ω _ _ x m} h one tN b X hb hX γ => ?_⟩
  exact le_trans (le_expect univ_nonempty fun v _ => sub_le_sub_right (Points.Pairing.inner_le_pair ..) _)
    ((hC h one tN prime good hb (by grw [le_pow N q, ← pow_add, hX]) le_rfl fun _ => γ).trans (by gcongr; omega))

end FontaineMazurTheory.Boxes
