import Gln.GaussianModel.SteinbergRankThree.Automorphic.PhaseRigidity.ShortPolynomials

noncomputable section

namespace SteinbergRankThree.Analysis.Phase

open NumberField Finset Filter Topology Classical
open Automorphic (mem_primes mem_ideals two_le_pnorm)

variable {F : Type} [Field F] [NumberField F] {Z : ℝ} {c : Place F → ℕ → ℂ}

variable (F) in
def powers (Z : ℝ) : Finset (Σ _ : Place F, ℕ) := (primes F Z).sigma fun v => {k ∈ Icc 1 ⌊Z⌋₊ | (pnorm v : ℝ) ^ k ≤ Z}

theorem mem_powers {x} : x ∈ powers F Z ↔ 1 ≤ x.2 ∧ (pnorm x.1 : ℝ) ^ x.2 ≤ Z := by
  simp only [powers, mem_sigma, mem_filter, mem_Icc, mem_primes]
  refine ⟨by tauto, fun ⟨a, b⟩ => ⟨(le_self_pow₀ (one_le_two.trans (two_le_pnorm _)) (by omega)).trans b, ⟨a, Nat.le_floor ?_⟩, b⟩⟩
  exact le_trans (mod_cast (Nat.lt_pow_self (Automorphic.one_lt_pnorm _)).le) b

def full (c : Place F → ℕ → ℂ) (Z : ℝ) (ψ : Hecke F) : ℂ := ∑ x ∈ powers F Z, c x.1 x.2 * ψ.χ x.1.asIdeal ^ x.2

theorem full_sub {n : ℕ} (h : Real.exp (2 ^ (n + 1)) ≤ Z) (c : Place F → ℕ → ℂ) (ψ) :
    (full c Z ψ).im - head c n ψ = (∑ x ∈ powers F Z with n < level x.1 + x.2, c x.1 x.2 * ψ.χ (x.1.asIdeal ^ x.2)).im := by
  rw [full, ← sum_filter_add_sum_filter_not _ (fun x => n < level x.1 + x.2), Complex.add_im, sub_eq_iff_eq_add]
  simp only [map_pow, add_right_inj, head, term, ← Complex.im_sum, sum_sigma']
  congr 1
  refine sum_nbij' (fun x => ⟨level x.1, x⟩) (·.2) (by simp [mem_powers]; omega) (fun ⟨i, v, k⟩ m => ?_) (by simp) (by simp +contextual) (by simp)
  simp only [mem_sigma, mem_range, mem_block, mem_Icc] at m
  refine mem_filter.2 ⟨mem_powers.2 ⟨m.2.2.1, ?_⟩, by dsimp; omega⟩
  grw [← h, le_exp_level, ← Real.exp_nat_mul, ← show k + (level v + 1) ≤ n + 1 by omega, pow_add _ k]
  · gcongr; exact_mod_cast k.lt_two_pow_self.le
  · simp

theorem pow_injOn : Set.InjOn (fun x : Σ _ : Place F, ℕ => x.1.asIdeal ^ x.2) (powers F Z) := by
  rintro ⟨v, k⟩ m ⟨w, j⟩ - (e : v.asIdeal ^ k = w.asIdeal ^ j)
  obtain rfl := Automorphic.eq_of_dvd_pow (e ▸ dvd_pow_self _ (Nat.one_le_iff_ne_zero.1 (mem_powers.1 m).1))
  simpa using congr(multiplicity v.asIdeal $e)

theorem tendsto_smear {V : ℕ → ℝ} (h : Tendsto V atTop (𝓝 0)) (p : ∀ i, 0 ≤ V i) {ρ : ℝ} (m : ρ ∈ Set.Ioo 0 1) (D : ℕ) :
    Tendsto (fun n => ∑ i ∈ range (n + D + 1), V i * ρ ^ (n - i)) atTop (𝓝 0) := by
  obtain ⟨C, b⟩ := h.norm.bddAbove_range
  have q := m.1
  have s : Summable fun j : ℕ => C * ρ ^ (j - D) := (summable_nat_add_iff D).1 (by simpa using (summable_geometric_of_lt_one q.le m.2).mul_left C)
  have l (n j : ℕ) : ‖V (n + D - j) * ρ ^ (j - D)‖ ≤ C * ρ ^ (j - D) := by
    rw [norm_mul, norm_pow, Real.norm_of_nonneg q.le]; gcongr; exact b ⟨_, rfl⟩
  have := tendsto_tsum_of_dominated_convergence s (fun j => (h.comp ((tendsto_sub_atTop_nat j).comp (tendsto_add_atTop_nat D))).mul_const (ρ ^ (j - D))) (.of_forall l)
  refine squeeze_zero (fun n => sum_nonneg fun i _ => by positivity [p i]) (fun n => ?_) (by simpa using this)
  refine le_trans ?_ ((s.of_norm_bounded (l n)).sum_le_tsum (range (n + D + 1)) fun j _ => by positivity [p (n + D - j)])
  rw [← sum_range_reflect]
  exact (sum_congr rfl fun j _ => by congr 2; grind).le

variable [HasSieve F] (S : Finset (Place F)) (B : ℝ)

theorem sieve_injOn (ι : Type) : ∃ C > 0, ∀ Q ≥ (1 : ℝ), ∀ (s : Finset ι) (f : ι → Ideal (𝓞 F)) (a : ι → ℂ), Set.InjOn f s → (∀ i ∈ s, f i ∈ ideals F (Q ^ 2)) →
    ∑ ψ ∈ chars S B Q, ‖∑ i ∈ s, a i * ψ.χ (f i)‖ ^ 2 ≤ C * Q ^ 2 * ∑ i ∈ s, ‖a i‖ ^ 2 := by
  obtain ⟨C, h⟩ := HasSieve.sieve (F := F) B
  refine ⟨max C 1, by positivity, fun Q l s f a inj m => ?_⟩
  let c (𝔫 : Ideal (𝓞 F)) := (∑ i ∈ s with f i = 𝔫, a i) * (𝔫.absNorm : ℂ) ^ (1 / 2 + (0 : ℝ) * Complex.I)
  have p (i) (u : i ∈ s) : 0 < (f i).absNorm := Nat.pos_of_ne_zero (mem_filter.1 (m i u)).2
  have e (i) (u : i ∈ s) : ∑ j ∈ s with f j = f i, a j = a i := sum_eq_single_of_mem i (by simpa) fun j w n => (n (inj (mem_filter.1 w).1 u (mem_filter.1 w).2)).elim
  have z (𝔫) (n : 𝔫 ∉ f '' s) : c 𝔫 = 0 := mul_eq_zero_of_left (sum_eq_zero fun i u => (n ⟨i, mem_filter.1 u⟩).elim) _
  have x (ψ : Hecke F) : ∑ i ∈ s, a i * ψ.χ (f i) = poly (Q ^ 2) c ψ 0 := sum_of_injOn f inj m (fun _ _ n => by simp [z _ n]) fun i u => by
    simp only [c, e i u]
    rw [mul_right_comm, mul_div_cancel_right₀ _ (by simpa using (p i u).ne')]
  have y : ∑ i ∈ s, ‖a i‖ ^ 2 = mass (Q ^ 2) c := sum_of_injOn f inj m (fun _ _ n => by simp [z _ n]) fun i u => by
    simp only [c, e i u, norm_mul, Complex.norm_natCast_cpow_of_pos (p i u), mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    simp [(p i u).ne']
  grw [← le_max_left]
  simpa only [x, y] using h S Q l c 0

theorem card_le : ∃ C > 0, ∀ Q ≥ (1 : ℝ), #(chars S B Q) ≤ C * Q ^ 2 := (sieve_injOn S B Unit).imp fun C h => ⟨h.1, fun Q l => by
  simpa [-Ideal.one_eq_top] using h.2 Q l univ (fun _ => 1) 1 (by simp) fun _ _ => mem_ideals.2 ⟨one_ne_zero, by simpa only [map_one, Nat.cast_one] using one_le_pow₀ l⟩⟩

theorem Small.tail (h : Small c) (A : ℝ) {τ : ℝ} (p : 0 < τ) : ∀ᶠ n : ℕ in atTop, ∀ Q, Real.exp (2 ^ n) ≤ Q → Q ≤ Real.exp (A * 2 ^ n) →
    ∀ d : Place F → ℕ → ℂ, (∀ w k, ‖d w k‖ ≤ ‖c w k‖) → ∑ ψ ∈ chars S B Q, ((full d (Q ^ 2) ψ).im - head d n ψ) ^ 2 ≤ τ * Q ^ 2 := by
  obtain ⟨r, ρ, m, le, t⟩ := h
  have q := m.1
  obtain ⟨C, pos, sieve⟩ := sieve_injOn S B (Σ _ : Place F, ℕ)
  obtain ⟨D, hD⟩ := pow_unbounded_of_one_lt (Real.exp A ^ 2) one_lt_two
  filter_upwards [(((tendsto_smear t (fun _ => by positivity) m D).mul_const (∑' k : ℕ, ρ ^ k)).const_mul C).eventually_le_const (u := τ) (by simpa)] with n h Q l u d hd
  have one : 1 ≤ Q := (Real.one_le_exp (by positivity)).trans l
  simp only [full_sub (n := n) (Z := Q ^ 2) (by grw [← l, ← Real.exp_nat_mul]; simp [pow_succ']), ← sq_abs (Complex.im _)]
  grw [Complex.abs_im_le_norm, sieve Q one _ _ _ (pow_injOn.mono (filter_subset _ _)) fun x m =>
    mem_ideals.2 ⟨pow_ne_zero _ x.1.ne_bot, by simpa [pnorm] using (mem_powers.1 (mem_filter.1 m).1).2⟩, ← h, mul_right_comm C]
  gcongr _ * ?_ * _
  have sub : {x ∈ powers F (Q ^ 2) | n < level x.1 + x.2} ⊆ ((range (n + D + 1)).biUnion (block F)).sigma fun v => Icc (n - level v) ⌊Q ^ 2⌋₊ := by
    intro x m
    simp only [powers, mem_filter, mem_sigma, mem_Icc, mem_primes] at m
    have : (2 : ℝ) ^ 2 ^ level x.1 ≤ 2 ^ 2 ^ (n + D) := by
      grw [level_le, m.1.1, u, show (2 : ℝ) ^ n = (2 ^ n : ℕ) by simp, mul_comm, Real.exp_nat_mul, pow_right_comm, hD, pow_add, pow_mul']
      gcongr
      exacts [one_le_two, D.lt_two_pow_self.le]
    rw [pow_le_pow_iff_right₀ one_lt_two, Nat.pow_le_pow_iff_right one_lt_two] at this
    simp; omega
  refine (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity).trans ?_
  rw [sum_sigma, sum_biUnion fun _ _ _ _ _ => by simp +contextual [Function.onFun, disjoint_left, *]]
  simp only [sum_mul]
  refine sum_le_sum fun i _ => sum_le_sum fun v e => ?_
  grw [mem_block.1 e, ← (summable_geometric_of_lt_one q.le m.2).sum_le_tsum (Icc (n - i) ⌊Q ^ 2⌋₊) fun _ _ => by positivity, mul_sum]
  refine sum_le_sum fun k b => ?_
  grw [hd, le, ← pow_le_pow_of_le_one q.le m.2.le (mem_Icc.1 b).1]
  linarith

end SteinbergRankThree.Analysis.Phase
