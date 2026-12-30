import Gln.GaussianModel.FormsAsCovers.Sheaf.ZeroEstimate.EntropyIncrement

noncomputable section

namespace FormsAsCovers.Sheaf.Zero
open GaussianFoundations.Laurent QuaternionForms Grand.Variety Finset MulOpposite
open scoped Pointwise ENNReal

variable {K F Ω ι : Type} [OpField K] [OpField F] [OpField Ω] [Consts K F] [Infinite ι] {j : K →ₒ Ω} {p : ι → F →ₒ Ω} {T Φ : Set F} {ε μ : ℝ} {m n : ℕ}

def count (p : ι → F →ₒ Ω) (Φ : Set F) (n : ℕ) : ℝ := rankAt p (Infinite.exists_subset_card_eq ι n).choose Φ

theorem count_nonneg : 0 ≤ count p Φ n := ENNReal.toReal_nonneg

theorem count_mono (h : T ⊆ Φ) : count p T n ≤ count p Φ n := by
  simp only [count, rankAt_eq]; exact ENNReal.toReal_mono (by simp) (Rk.mono_left (values_mono h))

variable (h : Grand.Variety.IsGeneric j p)
include h

theorem rankAt_count (f : Φ.Finite) (B) : rankAt p B Φ = count p Φ B.card := h.even f (Infinite.exists_subset_card_eq ι _).choose_spec.symm

theorem count_le : count p Φ n / n ≤ excess K n Φ ∅ := by
  refine div_le_of_le_mul₀ (by simp) (by simp) (h.rankAt_le.trans ?_)
  rw [(Infinite.exists_subset_card_eq ι n).choose_spec, mul_comm]

theorem exists_half (f : T.Finite) (one : 1 ∈ T) (pos : 0 < μ) (r : 3 / 4 ≤ excess K μ T ∅) :
    ∃ m : ℕ, 0 < m ∧ μ ≤ 8 * m ∧ m ≤ μ + 1 ∧ 1 / 2 ≤ count p T m / m := by
  obtain l | l := le_total μ 4
  · refine ⟨1, one_pos, by norm_num; linarith, by simpa using pos.le, ?_⟩
    obtain ⟨v⟩ : Nonempty ι := inferInstance
    have : Rk (values p T) (killed 1 {v}) = 1 := by
      rw [show killed (1 : ι → Ω) {v} = (LinearMap.proj v).ker by ext; simp, ← Rk.map_bot, show (values p T).map (.proj v) = ⊤ from
        top_unique fun c _ => ⟨_, Submodule.smul_mem _ (op c) (mem_values one), by simp⟩]
      simp
    have e := rankAt_count h f {v}
    rw [rankAt_eq, this, card_singleton] at e
    norm_num [← e]
  have z : 0 < ⌊μ / 4⌋₊ := Nat.floor_pos.2 (by linarith)
  have a : (1 : ℝ) ≤ ⌊μ / 4⌋₊ := mod_cast z
  have b := Nat.floor_le (a := μ / 4) (by positivity)
  refine ⟨_, z, by linarith [Nat.lt_floor_add_one (μ / 4)], by linarith, ?_⟩
  obtain ⟨B, e⟩ := Infinite.exists_subset_card_eq ι ⌊μ / 4⌋₊
  have := h.le_rankAt (B := B) f pos
  rw [rankAt_count h f, e, ← le_div_iff₀' (by linarith)] at this
  linarith [(div_le_iff₀ pos).2 (show (⌊μ / 4⌋₊ : ℝ) ≤ 1 / 4 * μ by linarith)]

variable [Countable ι]

theorem count_step (f : Φ.Finite) (t : T.Finite) (one : 1 ∈ T) (ap : ∀ a ∈ Φ, ∀ b ∈ T, a ⫫ b) {g} (mem : g ∈ values p T) (pos : 0 ≤ ε)
    (bad : ¬Steady n ε (‖g ·‖)) (z : 0 < m) (l : 2 * m ≤ n) :
    ε * (2 * count p Φ m - count p Φ (2 * m)) ≤ count p (Φ * T) (4 * m) - count p Φ (4 * m) := by
  classical
  simp only [Steady, not_forall (p := fun _ : ℝ => _), not_forall (p := fun _ : Finset ι => _), Classical.not_imp, not_not] at bad
  obtain ⟨r, A, B, a, b, hA, hB⟩ := bad
  obtain ⟨u, hu⟩ := card_pos.1 (show 0 < #A by omega)
  obtain ⟨v, hv⟩ := card_pos.1 (show 0 < #B by omega)
  have k i (hi : i ∈ range m) : ε * count p Φ m + count p Φ (4 * m) ≤
      ε * m * (count p Φ (m + (i + 1)) - count p Φ (m + i)) + count p (Φ * T) (4 * m) := by
    rw [mem_range] at hi
    obtain rfl | pos := pos.eq_or_lt
    · simpa using count_mono (Set.subset_mul_left Φ one)
    obtain ⟨A', sa, ca⟩ := exists_subset_card_eq (show m + i ≤ #A by omega)
    obtain ⟨B', sb, cb⟩ := exists_subset_card_eq (show m ≤ #B by omega)
    obtain ⟨C, sc, cc⟩ := Infinite.exists_superset_card_eq (A' ∪ B') (4 * m) ((card_union_le ..).trans (by omega))
    have := step f t one ap mem pos.le ((norm_nonneg _).trans (hB v hv)) ((hA u hu).trans (GaussianFoundations.Laurent.rank_le_one _))
      (fun u m => hA u (sa m)) (fun u m => hB u (sb m)) (union_subset_left sc) (union_subset_right sc)
    rw [sum_congr rfl fun v m => by rw [rankAt_count h f (insert v A'), card_insert_of_notMem fun k => by linarith [hA v (sa k), hB v (sb m)]]] at this
    simpa only [rankAt_count h f, rankAt_count h (f.mul t), ca, cb, cc, sum_const, nsmul_eq_mul, mul_assoc, add_assoc] using this
  have := sum_le_sum k
  rw [sum_add_distrib (g := fun _ => count p (Φ * T) _), ← mul_sum, sum_range_sub fun i => count p Φ (m + i)] at this
  simp only [sum_const, card_range, nsmul_eq_mul, add_zero, ← two_mul] at this
  exact le_of_mul_le_mul_left (a := (m : ℝ)) (by linarith) (by simpa)

theorem exists_steady (T : ℕ → Set F) {L k : ℕ} (pos : 0 < ε) (z : 0 < μ) (long : 8 * (L + 3) < ε * k) (fin : ∀ j ≤ k, (T j).Finite ∧ 1 ∈ T j)
    (ap : ∀ j ≤ k, ∀ i < j, ∀ a ∈ T i, ∀ b ∈ T j, a ⫫ b) (rich : 3 / 4 ≤ excess K μ (T 0) ∅)
    (few : excess K (2 ^ L * μ) ((List.range (k + 1)).map T).prod ∅ ≤ 1 / 4) :
    ∃ j ≤ k, ∃ n : ℕ, n ≤ 8 * 2 ^ L * (μ + 1) ∧ ∀ g ∈ values p (T j), Steady n ε (‖g ·‖) := by
  obtain ⟨m, mp, lo, hi, half⟩ := exists_half h (fin 0 k.zero_le).1 (fin 0 k.zero_le).2 z rich
  let Φ j := ((List.range (j + 1)).map T).prod
  have zero : Φ 0 = T 0 := by simp [Φ]
  have succ j : Φ (j + 1) = Φ j * T (j + 1) := List.prod_range_succ ..
  have mono {i j} (l : i ≤ j) (b : j ≤ k) : Φ i ⊆ Φ j := by
    induction j, l using Nat.le_induction with
    | base => rfl
    | succ j _ a => exact (a (by omega)).trans (succ j ▸ Set.subset_mul_left _ (fin _ b).2)
  have good j (l : j ≤ k) : (Φ j).Finite ∧ ∀ i ≤ k, j < i → ∀ a ∈ Φ j, ∀ b ∈ T i, a ⫫ b := by
    induction j with
    | zero => exact zero ▸ ⟨(fin 0 l).1, fun i a => ap i a 0⟩
    | succ j a =>
      obtain ⟨f, a⟩ := a (by omega)
      rw [succ]
      exact ⟨f.mul (fin _ l).1, fun i u v _ ⟨x, hx, y, hy, e⟩ b hb => e ▸ (a i u (by omega) x hx b hb).mul (ap i u _ v y hy b hb)⟩
  by_contra! bad
  let x j (n : ℕ) := count p (Φ j) n / n
  let S j := ∑ i ∈ range (L + 3), x j (4 * (2 ^ i * m))
  have gain j (l : j ∈ range k) : ε / 8 ≤ S (j + 1) - S j := by
    rw [mem_range] at l
    obtain ⟨g, mem, bad⟩ := bad (j + 1) l (2 ^ (L + 3) * m) (by push_cast; grw [hi]; exact le_of_eq (by ring))
    have a i (u : i ∈ range (L + 3)) : ε / 2 * (x j (2 ^ i * m) - x j (2 ^ (i + 1) * m)) ≤ x (j + 1) (4 * (2 ^ i * m)) - x j (4 * (2 ^ i * m)) := by
      have e : 2 ^ (i + 1) * m = 2 * (2 ^ i * m) := by ring
      have q : 0 < 2 ^ i * m := by positivity
      have := count_step h (good j l.le).1 (fin _ l).1 (fin _ l).2 ((good j l.le).2 _ l j.lt_succ_self) mem pos.le bad q
        (e ▸ Nat.mul_le_mul_right m (Nat.pow_le_pow_right two_pos (mem_range.1 u)))
      rw [e]; generalize 2 ^ i * m = n at this q
      simp only [x, succ, ← sub_div]
      refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right this (by positivity))
      push_cast; field_simp; ring
    replace a := sum_le_sum a
    rw [← mul_sum, sum_range_sub' fun i => x j (2 ^ i * m), sum_sub_distrib, pow_zero, one_mul] at a
    have u : 1 / 2 ≤ x j m := half.trans (div_le_div_of_nonneg_right (count_mono (zero ▸ mono j.zero_le l.le)) (by simp))
    have v : x j (2 ^ (L + 3) * m) ≤ 1 / 4 := (count_le h).trans <| le_trans
      (excess_mono (by push_cast; grw [lo]; exact le_of_eq (by ring)) (mono l.le le_rfl) le_rfl) few
    exact le_trans (by nlinarith) a
  have := sum_le_sum gain
  rw [sum_range_sub, sum_const, card_range, nsmul_eq_mul] at this
  have a : 0 ≤ S 0 := sum_nonneg fun _ _ => div_nonneg count_nonneg (by positivity)
  have b : S k ≤ L + 3 := le_trans (sum_le_sum (g := fun _ => (1 : ℝ)) fun _ _ => (count_le h).trans excess_le_one) (by simp)
  linarith

end FormsAsCovers.Sheaf.Zero
