import Gln.PadicHodgeTheory.DeRham.TateSen.IntegralOverconvergence
import Gln.PadicHodgeTheory.DeRham.LocallyAnalytic.Taylor
import Gln.PadicHodgeTheory.DeRham.LocallyAnalytic.BasisExpansion

noncomputable section

namespace DeRhamLocal

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable {d : Type} [Fintype d] [DecidableEq d]

structure Transport (ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]) where
  n : ℕ
  b : ℕ
  c : ℕ → ℕ → Matrix d d (ExtendedRobbaInterval p)
  Q : ℕ → Matrix d d (ExtendedRobbaInterval p)
  inv : ∀ m, Q m * c m 0 = 1
  frob_c : ∀ m k, (c (m + 1) k).map (frob p) = (c m k).map (res p)
  frob_Q : ∀ m, (Q (m + 1)).map (frob p) = (Q m).map (res p)
  norm_Q : ∀ m, ‖Q m‖ ≤ (p : ℝ) ^ b
  norm_c : ∀ m k, ‖c m k‖ ≤ (p : ℝ) ^ (b + (b + m) * k)
  hasSum : ∀ m g, ‖cyclotomicCharSubOne g‖ ≤ (p : ℝ)⁻¹ ^ (b + m + 1) → HasSum (fun k => cyclotomicCharSubOne g ^ k • c m k) (star ρ g (c m 0))
  mem : ∀ g i j, (star ρ g (c 0 0) * Q 0) i j ∈ Lam p (n + 1)
  change : ∀ m, ∃ e : ℕ → Matrix d d (ExtendedRobbaInterval p), ∀ k,
    c 0 k = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, tI p ^ x.1 • (e x.1 * c m x.2)

namespace TransportAux

open Filter Topology ExpansionAux

variable {ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]}

omit [DecidableEq d] [Fintype d] in
theorem map_series (φ : ExtendedRobbaInterval p →ₐ[ℚ_[p]] ExtendedRobbaField p) (cont : Continuous φ) {y : ℕ → Matrix d d (ExtendedRobbaInterval p)} {x : ℚ_[p]}
    {s : Matrix d d (ExtendedRobbaInterval p)} (h : HasSum (fun i => x ^ i • y i) s) :
    HasSum (fun i => x ^ i • (y i).map φ) (s.map φ) :=
  Pi.hasSum.2 fun i => Pi.hasSum.2 fun j =>
    hasSum_of_eq ((Pi.hasSum.1 (Pi.hasSum.1 h i) j).map φ cont) fun k =>
      (φ.toLinearMap.map_smul (x ^ k) (y k i j)).symm

theorem norm_map_res (M : Matrix d d (ExtendedRobbaInterval p)) : ‖M.map (res p)‖ ≤ ‖M‖ :=
  (mat_norm_le_iff (norm_nonneg _)).2 fun i j => (le_max_left ..).trans ((norm_robbaInterval_eq_max _).ge.trans (mat_norm_entry_le M i j))

theorem norm_map_frob (M : Matrix d d (ExtendedRobbaInterval p)) : ‖M.map (frob p)‖ ≤ ‖M‖ :=
  (mat_norm_le_iff (norm_nonneg _)).2 fun i j => (le_max_right ..).trans ((norm_robbaInterval_eq_max _).ge.trans (mat_norm_entry_le M i j))

omit [DecidableEq d] [Fintype d] in
theorem map_psi_frob {M : Matrix d d (ExtendedRobbaInterval p)} (h : ∀ i j, M i j ∈ IntegralIntervalSubring p) :
    (M.map psi).map (frob p) = M.map (res p) := Matrix.ext fun i j => frob_psi (h i j)

omit [DecidableEq d] in
theorem matrix_mul_mem_integralIntervalSubring₂ {M N : Matrix d d (ExtendedRobbaInterval p)} (hM : ∀ i j, M i j ∈ IntegralIntervalSubring p) (hN : ∀ i j, N i j ∈ IntegralIntervalSubring p) (i j : d) :
    (M * N) i j ∈ IntegralIntervalSubring p := by
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (hM i k) (hN k j)

omit [Fintype d] in
theorem matrix_one_mem_integralIntervalSubring (i j : d) : (1 : Matrix d d (ExtendedRobbaInterval p)) i j ∈ IntegralIntervalSubring p := by
  rw [Matrix.one_apply]
  split_ifs
  exacts [one_mem _, zero_mem _]

omit [Fintype d] in
theorem map_psi_one : (1 : Matrix d d (ExtendedRobbaInterval p)).map psi = 1 := Matrix.ext fun i j => by
  refine eq_of_frob_eq (psi_mem (matrix_one_mem_integralIntervalSubring i j)) (matrix_one_mem_integralIntervalSubring i j) ((frob_psi (matrix_one_mem_integralIntervalSubring i j)).trans ?_)
  rw [Matrix.one_apply]
  split_ifs <;> simp

theorem norm_map_psi {M : Matrix d d (ExtendedRobbaInterval p)} (h : ∀ i j, M i j ∈ IntegralIntervalSubring p) {B B' : ℝ} (le : ‖M‖ ≤ B) (h₁ : B ≤ B')
    (h₂ : B ^ 𝐪 ≤ B') : ‖M.map psi‖ ≤ B' :=
  (mat_norm_le_iff (((norm_nonneg _).trans le).trans h₁)).2 fun i j => (norm_psi_le (h i j)).trans <|
    have e := (mat_norm_entry_le M i j).trans le
    max_le (e.trans h₁) ((Real.rpow_le_rpow (norm_nonneg _) e q_pos.le).trans h₂)

structure Good (ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]) (γ : PadicAbsoluteGaloisGroup₃ p) (B : ℝ) (n : ℕ) (Y Q : Matrix d d (ExtendedRobbaInterval p)) : Prop where
  inv : Q * Y = 1
  fix : ∀ h ∈ (chi p).ker, star ρ h Y = Y
  mem : ∀ g i j, (star ρ g Y * Q) i j ∈ Lam p (n + 1)
  memY : ∀ i j, Y i j ∈ IntegralIntervalSubring p
  memQ : ∀ i j, Q i j ∈ IntegralIntervalSubring p
  step : ∀ i j, (Y * Q.map psi) i j ∈ Lam p (n + 2)
  normY : ‖Y‖ ≤ B
  normQ : ‖Q‖ ≤ B
  near : ‖star ρ γ Y * Q - 1‖ ≤ 𝐪 ^ (𝐪 ^ (n + 3) : ℝ)

theorem Good.succ {γ : PadicAbsoluteGaloisGroup₃ p} {B : ℝ} {n : ℕ} {Y Q : Matrix d d (ExtendedRobbaInterval p)} (h : Good ρ γ B n Y Q) (hB : 1 ≤ B) :
    Good ρ γ B (n + 1) (Y.map psi) (Q.map psi) := by
  have e : ∀ g, star ρ g (Y.map psi) * Q.map psi = (star ρ g Y * Q).map psi := fun g => by
    rw [psi_mul (star_mem_integralIntervalSubring g h.memY) h.memQ, psi_star g h.memY]
  have mQ : ∀ i j, Q.map psi i j ∈ IntegralIntervalSubring p := fun i j => psi_mem (h.memQ i j)
  have mU := fun g => matrix_mul_mem_integralIntervalSubring₂ (star_mem_integralIntervalSubring (ρ := ρ) g h.memY) h.memQ
  have hB' : B ^ 𝐪 ≤ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le hB (q_lt_one (p := p)).le
  refine ⟨?_, fun g hg => ?_, fun g i j => ?_, fun i j => psi_mem (h.memY i j), mQ, fun i j => ?_,
    norm_map_psi h.memY h.normY le_rfl hB', norm_map_psi h.memQ h.normQ le_rfl hB', ?_⟩
  · rw [← psi_mul h.memQ h.memY, h.inv, map_psi_one]
  · rw [← psi_star g h.memY, h.fix g hg]
  · rw [e]
    exact psi_mem_Lam (mU g i j) (h.mem g i j)
  · rw [← psi_mul h.memY mQ]
    exact psi_mem_Lam (matrix_mul_mem_integralIntervalSubring₂ h.memY mQ i j) (h.step i j)
  · rw [e, ← psi_sub_one (mU γ)]
    refine norm_map_psi (fun i j => sub_mem (mU γ i j) (matrix_one_mem_integralIntervalSubring i j)) h.near (gain_mono (by omega)) ?_
    rw [← Real.rpow_mul q_pos.le, ← pow_succ]

def iter (M : Matrix d d (ExtendedRobbaInterval p)) : ℕ → Matrix d d (ExtendedRobbaInterval p)
  | 0 => M
  | m + 1 => (iter M m).map psi

theorem Good.iter {γ : PadicAbsoluteGaloisGroup₃ p} {B : ℝ} {n : ℕ} {Y Q : Matrix d d (ExtendedRobbaInterval p)} (h : Good ρ γ B n Y Q) (hB : 1 ≤ B) :
    ∀ m, Good ρ γ B (n + m) (iter Y m) (iter Q m)
  | 0 => h
  | m + 1 => (Good.iter h hB m).succ hB

theorem Good.mul_iter {γ : PadicAbsoluteGaloisGroup₃ p} {B : ℝ} {n : ℕ} {Y Q : Matrix d d (ExtendedRobbaInterval p)} (h : Good ρ γ B n Y Q) (hB : 1 ≤ B)
    (m : ℕ) : ∀ i j, (Y * TransportAux.iter Q m) i j ∈ Lam p (n + m + 1) := by
  induction m with
  | zero =>
    intro i j
    have := h.mem 1 i j
    rwa [star_one'] at this
  | succ m ih =>
    intro i j
    have e : Y * TransportAux.iter Q (m + 1) =
        Y * TransportAux.iter Q m * (TransportAux.iter Y m * (TransportAux.iter Q m).map psi) := by
      rw [mul_assoc, ← mul_assoc (TransportAux.iter Q m), (h.iter hB m).inv, one_mul]
      rfl
    rw [e, Matrix.mul_apply]
    exact sum_mem fun k _ => mul_mem (Lam_le_succ _ (ih i k)) ((h.iter hB m).step k j)

theorem exists_good (cont : Continuous ρ) : ∃ (γ : PadicAbsoluteGaloisGroup₃ p) (k b n : ℕ) (Y Q : Matrix d d (ExtendedRobbaInterval p)), 2 ≤ k ∧
    ‖cyclotomicCharSubOne γ‖ = 𝐪 ^ k ∧ Good ρ γ ((p : ℝ) ^ b) n Y Q := by
  obtain ⟨n, Y, Q, inv, fix, mem, int, step⟩ := exists_overconvergent_integral cont
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (max ‖Y‖ ‖Q‖) (one_lt_p (p := p))
  have h := ((continuous_star cont Y).matrix_mul (continuous_const (y := Q))).tendsto 1
  rw [star_one', mul_eq_one_comm.1 inv] at h
  obtain ⟨γ, hγ, k, two, hk⟩ := exists_norm_cyclotomicCharSubOne_eq_pow (Metric.tendsto_nhds.1 h _ (gain_pos (p := p) (n + 3))) 2
  refine ⟨γ, k, b, n, Y, Q, two, hk, inv, fix, mem, fun i j => (int i j).1, fun i j => (int i j).2, step,
    (le_max_left ..).trans hb.le, (le_max_right ..).trans hb.le, ?_⟩
  rw [← dist_eq_norm]
  exact le_of_lt hγ

end TransportAux

open TransportAux ExpansionAux in
theorem nonempty_transport {ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]} (cont : Continuous ρ) : Nonempty (Transport ρ) := by
  obtain ⟨γ, k, b, n, Y, Q, two, hγ, G⟩ := exists_good cont
  have p1 : (1 : ℝ) ≤ p := one_lt_p.le
  have hB : (1 : ℝ) ≤ (p : ℝ) ^ b := one_le_pow₀ p1
  have H := G.iter hB
  choose c c0 bd hs using fun m => exists_series cont (H m).inv (H m).fix
    (fun g i j => Lam_le_succ _ ((H m).mem g i j)) two hγ (H m).near
  obtain ⟨a, ha⟩ : ∃ a, a = b + k + n + 5 := ⟨_, rfl⟩
  have bd' : ∀ m i, ‖c m i‖ ≤ (p : ℝ) ^ (a + (a + m) * i) := fun m i => (bd m i).trans <| by
    rw [pow_add, mul_comm]
    exact mul_le_mul ((H m).normY.trans (pow_le_pow_right₀ p1 (by omega)))
      (pow_le_pow_right₀ p1 (Nat.mul_le_mul_right i (by omega))) (by positivity) (by positivity)
  have bd'' : ∀ m m', m ≤ m' → ∀ i, ‖c m i‖ ≤ (p : ℝ) ^ a * ((p : ℝ) ^ (a + m')) ^ i := fun m m' le i => by
    rw [← pow_mul, ← pow_add]
    exact (bd' m i).trans (pow_le_pow_right₀ p1 (Nat.add_le_add_left (Nat.mul_le_mul_right i (by omega)) _))
  have hs' : ∀ m m', m ≤ m' → ∀ g, ‖cyclotomicCharSubOne g‖ ≤ 𝐪 ^ (a + m' + 1) →
      HasSum (fun i => cyclotomicCharSubOne g ^ i • c m i) (star ρ g (iter Y m)) := fun m m' le g hg =>
    hs m g (hg.trans (pow_le_pow_of_le_one q_pos.le q_lt_one.le (by omega)))
  have ex : ∀ m, Expands ρ (iter Y m) (c m) := fun m =>
    ⟨_, _, _, pow_pos q_pos _, bd'' m m le_rfl, hs' m m le_rfl⟩
  refine ⟨⟨n, a, c, iter Q, fun m => ?_, fun m i => ?_, fun m => map_psi_frob (H m).memQ,
    fun m => (H m).normQ.trans (pow_le_pow_right₀ p1 (by omega)), bd', fun m g hg => ?_, fun g => ?_, fun m => ?_⟩⟩
  · rw [c0]; exact (H m).inv
  · have : @CompleteSpace (Matrix d d (ExtendedRobbaField p)) PseudoMetricSpace.toUniformSpace := matComplete
    refine sub_eq_zero.1 (eq_zero_of_hasSum (p := p) (A := (p : ℝ) ^ a + (p : ℝ) ^ a) (C := (p : ℝ) ^ (a + (m + 1)))
      (c := fun i => (c (m + 1) i).map (frob p) - (c m i).map (res p)) (fun i => ?_)
      (pow_pos (q_pos (p := p)) (a + (m + 1) + 1)) (fun g hg => ?_) i)
    · rw [add_mul]
      exact (norm_sub_le _ _).trans (add_le_add ((norm_map_frob _).trans (bd'' _ _ le_rfl i))
        ((norm_map_res _).trans (bd'' _ _ m.le_succ i)))
    · have h := (map_series _ continuous_frob (hs' _ _ le_rfl g hg)).sub
        (map_series _ continuous_res (hs' _ _ m.le_succ g hg))
      rw [iter, ← psi_star g (H m).memY, map_psi_frob (star_mem_integralIntervalSubring g (H m).memY), sub_self] at h
      exact hasSum_of_eq h fun i => smul_sub ..
  · rw [c0]; exact hs' m m le_rfl g hg
  · rw [c0]; exact G.mem g
  · refine Expands.leibniz (G.mul_iter hB m) (ex m) ?_
    rw [mul_assoc, (H m).inv, mul_one]
    exact ex 0

end DeRhamLocal
