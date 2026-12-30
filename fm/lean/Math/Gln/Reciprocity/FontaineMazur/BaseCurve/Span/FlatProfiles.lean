import Gln.Reciprocity.FontaineMazur.BaseCurve.TailFamily.Defs
import Gln.Reciprocity.FontaineMazur.BaseCurve.Tail.Basic

noncomputable section

open Filter Topology Real MeasureTheory MetricLattice CatZeroCone EuclideanCone FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.FirstCurve

theorem exists_isFlat_of_chain {X : Type*} [CatZeroCone X] {T : ℕ → ℕ → X} {N : ℕ} {y : X} (hN : 0 < N)
    (add : ∀ j k, j < k → k < N → T j k ∔ T k (k + 1) = T j (k + 1))
    (orth : ∀ j k l, j < k → k ≤ l → l < N → ⟪T j k, T l (l + 1)⟫ = 0)
    (hy : ∀ j k, j < k → k ≤ N → ⟪T j k, y⟫ = 0) :
    ∃ K, IsFlat K ∧ y ∈ K ∧ ∀ j k, j < k → k ≤ N → T j k ∈ K := by
  have sums : ∀ k, 1 ≤ k → k ≤ N → (∀ z, ∑ i ∈ .range k, ⟪T i (i + 1), z⟫ ≤ ⟪T 0 k, z⟫) ∧
      ‖T 0 k‖ ^ 2 = ∑ i ∈ .range k, ‖T i (i + 1)‖ ^ 2 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      intro le
      obtain ⟨h₁, h₂⟩ := ih (by omega)
      simp only [Finset.sum_range_succ, ← add 0 k hk le]
      refine ⟨fun z => ?_, by rw [norm_coneAdd_sq, h₂, orth 0 k k hk le_rfl le]; ring⟩
      have := inner_add_inner_le z (T 0 k) (T k (k + 1))
      simp only [EuclideanCone.inner_comm z] at this
      linarith [h₁ z]
  obtain ⟨h₁, h₂⟩ := sums N hN le_rfl
  let u : Option (Fin N) → X := fun o => o.elim y fun i => T i (i + 1)
  have pairwise : ∀ i j, i ≠ j → ⟪u i, u j⟫ = 0 := by
    rintro (_ | i) (_ | j) ne
    · exact (ne rfl).elim
    · exact (EuclideanCone.inner_comm _ _).trans (hy j (j + 1) (by omega) j.2)
    · exact hy i (i + 1) (by omega) i.2
    · rcases lt_or_gt_of_ne (show i ≠ j by simpa using ne) with h | h
      · exact orth i (i + 1) j (by omega) h j.2
      · exact (EuclideanCone.inner_comm _ _).trans (orth j (j + 1) i (by omega) h i.2)
  have diag : ∀ j, ∑ i, ⟪u i, u j⟫ = ‖u j‖ ^ 2 := fun j => by
    rw [Fintype.sum_eq_single j fun i => pairwise i j, EuclideanCone.inner_self]
  obtain ⟨K, flat, mem⟩ := exists_isFlat_of_norm_sq_le (u := u) (s := T 0 N ∔ y) (fun z => by
    have := inner_add_inner_le z (T 0 N) y
    simp only [EuclideanCone.inner_comm z] at this
    have h := h₁ z
    rw [Finset.sum_range] at h
    simp only [Fintype.sum_option, u, Option.elim]
    linarith) (by
    simp only [diag]
    rw [norm_coneAdd_sq, h₂, hy 0 N hN le_rfl, Finset.sum_range]
    simp only [Fintype.sum_option, u, Option.elim]
    linarith)
  refine ⟨K, flat, mem none, fun j k lt => ?_⟩
  induction k, lt using Nat.le_induction with
  | base => exact fun le => mem (some ⟨j, le⟩)
  | succ k hk ih => exact fun le => add j k hk le ▸ flat.coneAdd_mem (ih (by omega)) (mem (some ⟨k, le⟩))

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ}

theorem exists_isFlat_copySum (F : Finset ℕ) {K : ℕ → Set (RealFiltration G.Sub)} (flat : ∀ i, IsFlat (K i)) :
    ∃ K', IsFlat K' ∧ ∀ F' ⊆ F, ∀ x, (∀ i ∈ F', x i ∈ K i) → G.copySum F' x ∈ K' := by
  refine ⟨{w | ∃ x, (∀ i, x i ∈ K i) ∧ w = G.copySum F x},
    ⟨⟨fun _ => 0, fun i => (flat i).zero_mem, (G.copySum_zero F).symm⟩, ?_, ?_⟩,
    fun F' le x hx => ⟨_, fun i => ?_, G.copySum_eq_ite le x⟩⟩
  · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨_, fun i => (flat i).coneAdd_mem (hx i) (hy i), G.copySum_coneAdd F x y⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have : ∀ i, ⟪z i, x i ∔ y i⟫ = ⟪z i, x i⟫ + ⟪z i, y i⟫ := fun i =>
      (flat i).subset_commutant (hz i) (hx i) (hy i)
    simp only [G.copySum_coneAdd, G.inner_copySum', RealFiltration.mean_coneAdd, Finset.sum_sub_distrib, this,
      mul_add, Finset.sum_add_distrib]
    ring
  · dsimp only
    split_ifs with h
    exacts [hx i h, (flat i).zero_mem]

namespace Stairs

variable (S : Stairs G.toBundle P) {n ω : ℝ} {N : ℕ}

def grid (c : ℝ≥0) (n a ω : ℝ) (j k : ℕ) : RealFiltration G.Sub := c • S.stairs n (a + j * ω) (a + k * ω)

section

variable (fits : Fits (n + n) (N * ω)) (hn : 0 < n) (hω : 0 < ω) (c : ℝ≥0) (a : ℝ)
include fits hn hω

theorem inner_grid {j k j' k' : ℕ} (lt : j < k) (lt' : j' < k') (le : k ≤ j + N) (le' : k' ≤ j' + N)
    (apart : k ≤ j' ∨ k' ≤ j) : ⟪S.grid c n a ω j k, S.grid c n a ω j' k'⟫ = 0 := by
  rify at lt lt' le le' apart
  rw [grid, grid, inner_smul_smul, S.inner_of_fits fits hn le_rfl (by gcongr) (by gcongr) (by nlinarith) (by nlinarith),
    max_eq_right, zero_mul, mul_zero]
  rw [sub_nonpos]
  rcases apart with h | h
  · exact min_le_of_left_le (le_max_of_le_right (by gcongr))
  · exact min_le_of_right_le (le_max_of_le_left (by gcongr))

theorem exists_isFlat_grid (i : ℕ) {j' k' : ℕ} (lt' : j' < k') (le' : k' ≤ j' + N) (apart : i + N ≤ j' ∨ k' ≤ i) :
    ∃ K, IsFlat K ∧ S.grid c n a ω j' k' ∈ K ∧ ∀ j k, j < k → k ≤ N → S.grid c n a ω (i + j) (i + k) ∈ K := by
  refine exists_isFlat_of_chain (by omega) (fun j k lt le => ?_) (fun j k l _ _ _ => ?_) fun j k _ _ => ?_
  · have le : (k : ℝ) + 1 ≤ N := by exact_mod_cast le
    simp only [grid, ← smul_coneAdd]
    rw [S.stairs_add (fits.mono (by linarith) ?_) hn (by gcongr) (by gcongr; omega)]
    push_cast
    nlinarith [j.cast_nonneg (α := ℝ)]
  all_goals apply S.inner_grid fits hn hω <;> omega

end

theorem exists_groups {L : ℕ} (hL : 2 ≤ L) : ∃ (n : ℕ) (pt : ℕ → ℕ → ℝ), (n : ℝ) = 4 ^ L * L ^ 48 / 4 ∧
    (∀ i, ∃ K, IsFlat K ∧ ∀ j < n, S.short L (pt i j) ∈ K) ∧
    (∀ i j j', j' ≠ j → ⟪S.short L (pt i j'), S.short L (pt i j)⟫ = 0) ∧
    ∀ i i', i' ≠ i → ∀ j < n, ∃ K, IsFlat K ∧ S.long L (pt i j) ∈ K ∧
      ∀ j' < n, S.long L (pt i' j') ∈ K ∧ ⟪S.long L (pt i' j'), S.long L (pt i j)⟫ = 0 := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℝ) = 4 ^ L * L ^ 48 / 4 := ⟨4 ^ (L - 1) * L ^ 48, by
    push_cast; rw [pow_sub₀ _ (by norm_num) (by omega)]; ring⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 4 ^ L := ⟨_, rfl⟩
  have q_pos : 0 < q := by rw [hq]; positivity
  have pos : 0 < width L := by unfold width; positivity
  have small : width L ≤ 1 / 10 := calc
    width L ≤ ((2 : ℝ) ^ 24)⁻¹ := by unfold width; gcongr
    _ ≤ _ := by norm_num
  obtain ⟨ω, hω⟩ : ∃ ω, ω = width L / 4 ^ L := ⟨_, rfl⟩
  have ω_pos : 0 < ω := by rw [hω]; positivity
  have qω : q * ω = width L := by rw [hq, hω]; push_cast; field_simp
  have nω : width L * (n * ω) = 1 / 4 := by rw [hn, hω, width]; field_simp
  have fits : Fits (width L + width L) ((n + q : ℕ) * ω) :=
    fits_of_mul_le (by positivity) (by push_cast; rw [add_mul _ _ ω, qω]; nlinarith)
  have hs : ∀ j : ℕ, S.short L (j * ω) = S.grid (weight L * 2 ^ L) (width L) (L * log 2) ω j (j + 1) := fun j => by
    rw [short, grid, ← hω]; congr 2 <;> push_cast <;> ring
  have hl : ∀ j : ℕ, S.long L (j * ω) = S.grid (weight L) (width L) 0 ω j (j + q) := fun j => by
    rw [long, grid, thin]; congr 2 <;> push_cast <;> linarith
  refine ⟨n, fun i j => (i * (n + q) + j : ℕ) * ω, hn, ?_⟩
  simp only [hs, hl]
  refine ⟨fun i => ?_, fun i j j' ne => ?_, fun i i' ne j hj => ?_⟩
  · obtain ⟨K, flat, -, mem⟩ := S.exists_isFlat_grid fits pos ω_pos (weight L * 2 ^ L) (L * log 2) (i * (n + q))
      (Nat.lt_succ_self (i * (n + q) + (n + q))) (by omega) (.inl le_rfl)
    exact ⟨K, flat, fun j hj => mem j (j + 1) (by omega) (by omega)⟩
  · apply S.inner_grid fits pos ω_pos <;> omega
  · have apart : i' * (n + q) + (n + q) ≤ i * (n + q) ∨ i * (n + q) + (n + q) ≤ i' * (n + q) := by
      simp only [← Nat.succ_mul]
      exact (lt_or_gt_of_ne ne).imp (Nat.mul_le_mul_right _) (Nat.mul_le_mul_right _)
    obtain ⟨K, flat, own, mem⟩ := S.exists_isFlat_grid fits pos ω_pos (weight L) 0 (i' * (n + q))
      (j' := i * (n + q) + j) (k' := i * (n + q) + j + q) (by omega) (by omega) (by omega)
    refine ⟨K, flat, own, fun j' hj' => ⟨?_, by apply S.inner_grid fits pos ω_pos <;> omega⟩⟩
    rw [add_assoc]
    exact mem j' (j' + q) (by omega) (by omega)

end Stairs

theorem sum_val_tail_le {α : Type*} (s : Finset α) {w : α → RealFiltration G.Sub}
    {x : α → α → RealFiltration G.Sub} {V : ℝ} (R : ℝ) (hV : 0 < V) (gaussian : ∀ a, (w a).IsGaussian)
    (joint : ∀ a b c, (x a b).JointlyGaussian (w c)) (norm : ∀ a b, ‖x a b‖ ^ 2 ≤ V)
    (h : ∀ a ∈ s, ∃ K, IsFlat K ∧ w a ∈ K ∧ ∀ b ∈ s, b ≠ a → x a b ∈ K ∧ ⟪x a b, w a⟫ = 0 ∧ ⟪x a b, w b⟫ = V) :
    ∑ a ∈ s, val (tail G R (w a)) ≤
      val (s.sup fun a => tail G R (w a)) + s.card ^ 2 * (exp (-R) * exp (-V / 8)) := by
  classical
  have e : -(V / 2) ^ 2 / (2 * V) = -V / 8 := by field_simp; norm_num
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih := ih fun b hb => (h b (by simp [hb])).imp fun K hK =>
      ⟨hK.1, hK.2.1, fun c hc => hK.2.2 c (by simp [hc])⟩
    obtain ⟨K, flat, own, hK⟩ := h a (by simp)
    have hK := fun b (hb : b ∈ s) => hK b (by simp [hb]) (by rintro rfl; exact ha hb)
    rw [Finset.sum_insert ha, Finset.sup_insert, Finset.card_insert_of_notMem ha]
    set B := s.sup fun a => tail G R (w a)
    set N := s.sup fun b => (x a b).step (V / 2)
    have misses : tailShare (w a) N ≤ s.card • exp (-V / 8) :=
      (tailShare_sup_le flat (gaussian a) own (fun b hb => (hK b hb).1) _).trans <|
        Finset.sum_le_card_nsmul _ _ _ fun b hb =>
          e ▸ tailShare_step_le (joint a b a) (norm a b) (by positivity) (by simp [(hK b hb).2.1])
    have holds : relVal B (G.tensor.left N) ≤ s.card • (exp (-R) * exp (-V / 8)) :=
      (relVal_finset_sup_le_sum ..).trans <| Finset.sum_le_card_nsmul _ _ _ fun b hb =>
        (relVal_mono le_rfl (OrderHomClass.mono G.tensor.left
          (Finset.le_sup (f := fun b => (x a b).step (V / 2)) hb))).trans <|
          e ▸ relVal_tail_step_le (joint a b b) (norm a b) (by positivity) (by simp [(hK b hb).2.2]) R
    have h₁ := (val_tail_inf_le (gaussian a) R N).trans (mul_le_mul_of_nonneg_left misses (exp_nonneg _))
    have h₂ := relVal_triangle (tail G R (w a)) B (G.tensor.left N)
    rw [relVal, relVal_eq_val_sup_sub _ B] at h₂
    rw [nsmul_eq_mul] at h₁ holds
    push_cast
    nlinarith [mul_pos (exp_pos (-R)) (exp_pos (-V / 8))]

end FontaineMazurTheory.FirstCurve
