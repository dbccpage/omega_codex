import Gln.GaussianModel.MaassForms.Variety.StableHull.CorankInOneField

namespace SteinbergRankThree.Hodge.Ruzsa
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Sys Maass.Petridis Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {Y M S : Sys Ω} {κ κ' m ε L a δ : ℝ}

theorem exists_chain (rich : k.Rich) (y : Y.Over k ⊤) (o : M.Over k ⊤) (l : 0 ≤ L) : ∃ (X : ℝ → Sys Ω) (r : ℝ → ℝ) (z : ℝ),
    (∀ t ≥ 0, (L - t) * z ≤ (Y * M).raw k L - (Y * M).raw k t) ∧ X 0 = Y ∧ ∀ t ≥ 0, (X t).IsSub k Y ∧ r t ∈ Set.Icc 0 ((X t * M).raw k L) ∧
      (0 < t → Tame k M z t⁻¹ (X t)) ∧ ∀ t' ≥ 0, t * r t - (X t).size ≤ t * r t' - (X t').size := by
  obtain ⟨P, B, N, A, U, u, p, b, n, a, rfl, rfl⟩ := Sys.exists_pair M Y
  have kn := (over_sys.1 y).1
  have kp := (over_sys.1 o).1
  obtain ⟨J, i⟩ : ∃ J, IsMinimiser k L (N ⊓ P) (A ⊔ B) J := ⟨_, isMinimiser (k.inf kn kp) l _⟩
  obtain ⟨W, w, n₁, a₁, j₁⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and (eventually_on J)))
  have s : (W ∩ Uᶜ).Countable := w.mono Set.inter_subset_left
  have j : On (W ∩ Uᶜ ∪ U) J := On.mono j₁ (by grind)
  choose X x best using exists_best k s u (On.inter n₁ n) p j
  let Z (t : ℝ) := if t = 0 then N else X t⁻¹
  have z (t) : IsAdmissibleSubspace k U N (Z t) := by unfold Z; split; exacts [⟨kn, n, le_rfl⟩, (best _).mem]
  refine ⟨fun t => sys (Z t) A, fun t => exc (Z t ⊓ P) J, exc J (A ⊔ B), fun t t0 => ?_, by simp [Z], fun t t0 =>
    ⟨isSub_sys (z t).1 (z t).2.2 A, ⟨exc_nonneg .., ?_⟩, fun t0 => ?_, fun t' _ => ?_⟩⟩
  · simp only [sys_mul_of_disjoint disjoint_compl_left n a p b, raw_sys_eq_unnormalisedHull]
    linarith [i.tangent t0]
  · simp only [sys_mul_of_disjoint disjoint_compl_left (z t).2.1 a p b, raw_sys_eq_unnormalisedHull]
    exact i.excess_le_rawHull (k.inf (z t).1 kp) (inf_le_inf_right P (z t).2.2)
  · simpa [Z, t0.ne'] using tame_of_best rich s u (disjoint_compl_left.mono_left Set.inter_subset_right) (On.inter a₁ a) p b j kp i.mem (x t⁻¹) (best _)
  obtain rfl | t0 := t0.le.eq_or_lt
  · simpa [Z] using rk_mono (z t').2.2
  have h := (best t⁻¹).le (z t')
  simp only [scaledRankSubExcess, size_sys, show Z t = X t⁻¹ by simp [Z, t0.ne']] at h ⊢
  linear_combination (norm := (apply le_of_eq; field)) t * h

theorem exists_numbers (rich : k.Rich) (y : Y.Over k ⊤) (o : M.Over k ⊤) (s : S.Over k ⊤) (k0 : 0 < κ) (k1 : 0 < κ') (m0 : 0 < m) (e : 0 ≤ ε)
    (hi : (Y * M).hull k (2 * (κ * m)) ≤ (Y * M).hull k (κ * m) + ε * (κ * m)) (lo : κ' * m * (1 - ε) ≤ (S * M).hull k (κ' * m)) :
    ∃ D r σ : ℝ → ℝ, D 0 = 0 ∧ σ 0 = 1 ∧ ∀ t ≥ 0, 0 ≤ D t ∧ r t ∈ Set.Icc 0 (σ t + ε) ∧ (∀ t' ≥ 0, D t + t * r t ≤ D t' + t * r t') ∧
      (∀ Λ ≥ 0, Y.hull k (κ * Λ) / κ ≤ D t + Λ * σ t) ∧
        ∀ t' ∈ Set.Ico 0 t, (t - t') * σ t ≤ (S * Y).hull k (κ' * t) / κ' - (S * Y).hull k (κ' * t') / κ' + 2 * ε * t := by
  have y0 := y.pos
  have := o.pos
  have := s.pos
  have u : 0 ≤ κ * m := by positivity
  obtain ⟨X, r, z, hz, x0, h⟩ := exists_chain rich y o (L := 2 * (κ * m)) (by positivity)
  replace hi : (Y * M).raw k (2 * (κ * m)) - (Y * M).raw k (κ * m) ≤ Y.rank * M.rank * ε * (κ * m) := by
    simp only [(y.mul o).raw_eq_rank_mul_hull, rank_mul]; linear_combination Y.rank * M.rank * hi
  refine ⟨fun t => (Y.size - (X (t / (m * M.rank))).size) / (κ * Y.rank), fun t => r (t / (m * M.rank)) / (κ * m * Y.rank * M.rank),
    fun t => (X (t / (m * M.rank))).rank / Y.rank, by simp [x0], by simp [x0, y0.ne'], fun t (t0 : 0 ≤ t) => ?_⟩
  obtain ⟨x, ⟨r0, r1⟩, tame, best⟩ := h (t / (m * M.rank)) (by positivity)
  dsimp only
  generalize X (t / (m * M.rank)) = Z at *
  refine ⟨div_nonneg (sub_nonneg.2 x.size_le) (by positivity), ⟨by positivity, ?_⟩, fun t' (_ : 0 ≤ t') => ?_, fun Λ l => ?_, fun t' ⟨a, b⟩ => ?_⟩
  · have a := (x.mul_right o.source).unnormalisedHull_sub_le (y.mul o).source u (Λ' := 2 * (κ * m)) (by linarith)
    have b := raw_le_mul_rank (x.mul_right o.source).source u
    rw [rank_mul] at b
    linear_combination (norm := (apply le_of_eq; field)) (r1 + a + b + hi) / (κ * m * Y.rank * M.rank)
  · linear_combination (norm := (apply le_of_eq; field)) best (t' / (m * M.rank)) (by positivity) / (κ * Y.rank)
  · linear_combination (norm := (apply le_of_eq; field)) (x.cost_raw_le_size_sub_add_mul_rank (mul_nonneg k0.le l) - y.raw_eq_rank_mul_hull (κ * Λ)) / (κ * Y.rank)
  have t0 := a.trans_lt b
  have v : 0 ≤ κ' * m := by positivity
  have xs := x.mul_right s.source
  obtain ⟨K, sub, eq, -⟩ := exists_minimiser xs.source (Λ := κ' * t) (by positivity)
  have tame : Tame k M (z / M.rank * M.rank) (m / t * M.rank) Z := by convert tame (by positivity) using 1 <;> field
  have h₁ := tame.le rich x.source o s sub v
  have h₂ := xs.unnormalisedHull_sub_le (y.mul s).source (mul_nonneg k1.le a) (Λ' := κ' * t) (by gcongr)
  have h₃ := raw_le_mul_rank xs.source (mul_nonneg k1.le a)
  have := Z.rank_nonneg
  have := K.rank_nonneg
  grw [← lo, hull_le (source_mem_mul sub.source o.source) v] at h₁
  simp only [mul_comm Y S, (s.mul y).raw_eq_rank_mul_hull, rank_mul] at h₂ h₃
  linear_combination (norm := (apply le_of_eq; field)) (t / m * h₁ + h₂ + h₃ - eq) / (κ' * S.rank * Y.rank) + ε * t / Y.rank * x.rank_le +
    t * (hz _ u + hi) / (κ * m * Y.rank * M.rank)

noncomputable def radius (h : ℝ → ℝ) (δ ε : ℝ) (n : ℕ) : ℝ :=
  δ * (1 + ε) + ∑ i ∈ range n, ((h (((i + 1) * δ) ^ 2) - h ((i * δ) ^ 2) + 2 * ε * ((i + 1) * δ) ^ 2) / ((2 * i + 1) * δ) + δ * ε)

theorem hull_le_radius (rich : k.Rich) (y : Y.Over k ⊤) (o : M.Over k ⊤) (s : S.Over k ⊤) (k0 : 0 < κ) (k1 : 0 < κ') (m0 : 0 < m) (e : 0 ≤ ε)
    (hi : (Y * M).hull k (2 * (κ * m)) ≤ (Y * M).hull k (κ * m) + ε * (κ * m)) (lo : κ' * m * (1 - ε) ≤ (S * M).hull k (κ' * m))
    (a0 : 0 < a) (d : 0 < δ) (n : ℕ) :
    Y.hull k (κ * a ^ 2) / κ ≤ a * (1 + a / ((n + 1) * δ)) * radius (fun t => (S * Y).hull k (κ' * t) / κ') δ ε n := by
  obtain ⟨D, r, σ, d0, s0, h⟩ := exists_numbers rich y o s k0 k1 m0 e hi lo
  choose pos mem best cost slope using fun x : ℝ => h _ (sq_nonneg x)
  replace cost x := cost x _ (sq_nonneg a)
  generalize Y.hull k (κ * a ^ 2) / κ = H at cost
  have main (n : ℕ) : a * (D ((n * δ) ^ 2) + (n * δ) ^ 2 * r ((n * δ) ^ 2)) + H * (n * δ) ≤
      a * (a + n * δ) * ∑ i ∈ range n, δ * (σ ((i * δ) ^ 2) + ε) := by
    induction n with
    | zero => simp [d0]
    | succ n i =>
      have x0 : 0 ≤ n * δ := by positivity
      rw [sum_range_succ, Nat.cast_succ, add_one_mul]
      generalize n * δ = x, ∑ i ∈ range n, δ * (σ ((i * δ) ^ 2) + ε) = T at i x0
      linear_combination (norm := (apply le_of_eq; field)) (1 + δ / (a + x)) * i + a * best (x + δ) _ (sq_nonneg x) +
        δ * a / (a + x) * (cost x + a ^ 2 * e) + a * δ * (δ + x * (2 * a + x) / (a + x)) * (mem x).2
  have sum : ∑ i ∈ range (n + 1), δ * (σ ((i * δ) ^ 2) + ε) ≤ radius (fun t => (S * Y).hull k (κ' * t) / κ') δ ε n := by
    rw [sum_range_succ', add_comm]
    refine add_le_add (by simp [s0]) (sum_le_sum fun i _ => ?_)
    rw [Nat.cast_succ, mul_add, add_le_add_iff_right, le_div_iff₀ (by positivity)]
    linear_combination slope ((i + 1) * δ) ((i * δ) ^ 2) ⟨sq_nonneg _, by gcongr; simp⟩
  have m := main (n + 1)
  grw [sum, ← pos, ← (mem _).1, Nat.cast_succ] at m
  generalize radius _ _ _ _ = R at m
  linear_combination (norm := (apply le_of_eq; field)) m / ((n + 1) * δ)

end SteinbergRankThree.Hodge.Ruzsa
