import Gln.GaussianModel.SteinbergRankThree.Automorphic.PhaseRigidity.Independence
import Gln.GaussianModel.SteinbergRankThree.Automorphic.PhaseRigidity.RandomCharacterSample
import Gln.GaussianModel.SteinbergRankThree.Automorphic.PhaseRigidity.LargePrimePowers
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Counting
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.DegreeOnePrimes

noncomputable section

namespace SteinbergRankThree.Analysis.Phase

open NumberField Finset MeasureTheory Filter Topology Classical
open Automorphic (mem_ideals card_ideals_le tendsto_pnorm pnorm_pos sum_ideals_mul)

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} {B : ℝ} {c : Place F → ℕ → ℂ}

variable (F) in
theorem card_by_moduli : ∃ K > (0 : ℝ), ∀ (𝔡 : Ideal (𝓞 F)) (E : Finset (Hecke F)) (Q M : ℝ), 𝔡 ≠ 0 → 0 ≤ Q → 0 ≤ M → (∀ ψ ∈ E, 𝔡 ∣ ψ.𝔪 ∧ ψ.𝔪.absNorm ≤ Q) →
    (∀ ψ ∈ E, #{φ ∈ E | φ.𝔪 = ψ.𝔪} ≤ M) → #E ≤ K * (Q / 𝔡.absNorm) * M := by
  obtain ⟨K, h⟩ := card_ideals_le F
  refine ⟨K, h.1, fun 𝔡 E Q M d q p m l => ?_⟩
  have a : #E = ∑ 𝔫 ∈ ideals F Q, #{ψ ∈ E | ψ.𝔪 = 𝔫} := card_eq_sum_card_fiberwise fun ψ e => mem_coe.2 (mem_ideals.2 ⟨ψ.ne_bot, (m ψ e).2⟩)
  rw [a, sum_ideals_mul d (g := fun 𝔫 => #{ψ ∈ E | ψ.𝔪 = 𝔫}) fun 𝔫 n => card_filter_eq_zero_iff.2 fun ψ e k => n ((m ψ e).1.trans (dvd_of_eq k)), Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ M fun 𝔫 _ => ?_).trans (by grw [nsmul_eq_mul, h.2 _ (by positivity)])
  by_cases! e : ∃ ψ ∈ E, ψ.𝔪 = 𝔡 * 𝔫
  · obtain ⟨ψ, m, e⟩ := e
    simpa only [e] using l ψ m
  · rwa [card_filter_eq_zero_iff.2 e, Nat.cast_zero]

theorem Small.count [HasSieve F] [Sieve.HasExpansion F] (h : Small c) (zero : ∀ v, c v 0 = 0) (ne : ∃ᶠ v in cofinite, c v ≠ 0) (S : Finset (Place F))
    {η : ℝ} (p : 0 < η) (pB : 0 < B) : ∃ ε > 0, ∀ δ > 0, ∀ᶠ Q in atTop, ∀ z, ∀ E ⊆ chars S B Q,
      (∀ ψ ∈ E, ∀ φ ∈ E, (∀ w, |ψ.t w - φ.t w| ≤ δ) → (∀ w ∈ S, ‖ψ.χ w.asIdeal - φ.χ w.asIdeal‖ ≤ δ) →
        dist (Circle.exp (full (twist c z) (Q ^ 2) ψ).im) (Circle.exp (full (twist c z) (Q ^ 2) φ).im) ≤ ε) → #E ≤ η * Q ^ 2 := by
  obtain ⟨C, pC, D, sample⟩ := exists_sample F B
  obtain ⟨K, pK, card⟩ := card_by_moduli F
  obtain ⟨v, ne, out, large⟩ := (ne.and_eventually (S.eventually_cofinite_notMem.and (tendsto_pnorm.eventually_ge_atTop (3 * K * C / η)))).exists
  obtain ⟨ε, e, H⟩ := h.rarely out (zero v) ne (η := η / (3 * K * C)) (by positivity) pB
  refine ⟨ε / 3, by positivity, fun δ q => ?_⟩
  obtain ⟨J, H, one⟩ := ((H δ q).and (eventually_ge_atTop 1)).exists
  let A := |D * J| + 1
  obtain ⟨N, tail⟩ := eventually_atTop.1 ((h.tail S B (2 * A) (τ := η / 3 * (ε / 3) ^ 2) (by positivity)).and ((eventually_ge_atTop J).and
    ((Real.tendsto_exp_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).eventually_gt_atTop B)))
  have pA : 0 < A := by positivity
  filter_upwards [eventually_gt_atTop 0, (Real.tendsto_log_atTop.atTop_div_const pA).eventually_ge_atTop (2 ^ N)] with Q pQ big z E sub close
  obtain ⟨n, l, u⟩ := exists_nat_pow_near ((one_le_pow₀ one_le_two).trans big) one_lt_two
  obtain ⟨tail, le, hB⟩ := tail n (Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ one_lt_two).1 (big.trans_lt u)))
  rw [le_div_iff₀' pA, Real.le_log_iff_exp_le pQ] at l
  rw [div_lt_iff₀ pA, Real.log_lt_iff_lt_exp pQ] at u
  replace tail := tail Q (le_trans (by simp [A]; positivity) l) (u.le.trans (by ring_nf; rfl)) (twist c z) (by simp)
  have fam {ψ} (m : ψ ∈ E) := inFamily_of_mem (sub m)
  replace sample {ψ} (m : ψ ∈ E) : ∃ μ, IsProbabilityMeasure μ ∧ Orthogonal ψ.𝔪 μ (J * 2 ^ n) ∧
      ∀ s ⊆ E, #{φ ∈ s | φ.𝔪 = ψ.𝔪} ≤ C * Q * μ.real ({φ ∈ s | φ.𝔪 = ψ.𝔪} : Finset _) := by
    refine (sample _ (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 one) (one_le_pow₀ (n := n) one_le_two)) ψ.𝔪 ?_).imp fun μ ⟨a, b, k⟩ => ⟨a, b, fun s t => ?_⟩
    · refine lt_of_mul_lt_mul_left ((mul_lt_mul_of_pos_right hB (Real.exp_pos _)).trans_le (le_trans ?_ (l.trans (fam m).ge))) pB.le
      rw [Function.comp, ← Real.exp_add, ← mul_assoc, add_comm, ← add_one_mul]
      grw [le_abs_self (D * J)]
    grw [← (fam m).le, ← sum_measureReal_singleton, mul_sum, cast_card]
    refine sum_le_sum fun φ m => ?_
    have f := fam (t (mem_filter.1 m).1)
    exact k φ ⟨(mem_filter.1 m).2, f.even, f.first⟩ f.frequency
  let good := fun ψ => |(full (twist c z) (Q ^ 2) ψ).im - head (twist c z) n ψ| ≤ ε / 3
  have a : #{ψ ∈ E | ¬good ψ} ≤ η / 3 * Q ^ 2 := by
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (ε / 3) ^ 2)
    grw [mul_right_comm, ← tail, ← nsmul_eq_mul]
    exact (card_nsmul_le_sum _ _ _ fun ψ m => by grw [not_le.1 (mem_filter.1 m).2, sq_abs]).trans
      (sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans sub) fun _ _ _ => sq_nonneg _)
  have b : #{ψ ∈ E | v.asIdeal ∣ ψ.𝔪} ≤ η / 3 * Q ^ 2 := by
    refine (card v.asIdeal _ Q (C * Q) v.ne_bot pQ.le (by positivity) (fun ψ m => ⟨(mem_filter.1 m).2, (fam (mem_filter.1 m).1).le⟩) fun ψ m => ?_).trans ?_
    · obtain ⟨μ, _, -, k⟩ := sample (mem_filter.1 m).1
      grw [k _ (filter_subset _ _), measureReal_le_one, mul_one]
    · change K * (Q / pnorm v) * _ ≤ _
      grw [← large]
      exact le_of_eq (by field_simp)
  have d : #{ψ ∈ E | good ψ ∧ ¬v.asIdeal ∣ ψ.𝔪} ≤ η / 3 * Q ^ 2 := by
    refine (card 1 _ Q (C * Q * (η / (3 * K * C))) one_ne_zero pQ.le (by positivity) (fun ψ m => ⟨one_dvd _, (fam (mem_filter.1 m).1).le⟩)
      fun ψ m => ?_).trans_eq (by simp; field_simp)
    obtain ⟨m, -, prime⟩ := mem_filter.1 m
    obtain ⟨μ, one, o, k⟩ := sample m
    grw [k _ (filter_subset _ _)]
    gcongr
    refine H ⟨J, n, z, ψ.𝔪, μ, one, le, o, prime, (fam m).coprime⟩ rfl _ ?_ ?_ <;> simp only [mem_coe, mem_filter]
    · exact fun φ m => ⟨m.2, (fam m.1.1).frequency⟩
    intro φ a θ b s t
    refine (dist_triangle4_left (Circle.exp (full (twist c z) (Q ^ 2) φ).im) (Circle.exp (full (twist c z) (Q ^ 2) θ).im) _ _).trans ?_
    exact (add_le_add (close φ a.1.1 θ b.1.1 s t) (add_le_add ((dist_exp_le _ _).trans a.1.2.1) ((dist_exp_le _ _).trans b.1.2.1))).trans_eq (by ring)
  have : (#E : ℝ) ≤ #{ψ ∈ E | ¬good ψ} + #{ψ ∈ E | v.asIdeal ∣ ψ.𝔪} + #{ψ ∈ E | good ψ ∧ ¬v.asIdeal ∣ ψ.𝔪} := by
    norm_cast
    grw [← card_union_le, ← card_union_le]
    exact card_le_card fun ψ m => by by_cases a : good ψ <;> by_cases b : v.asIdeal ∣ ψ.𝔪 <;> simp [m, a, b]
  linarith only [this, a, b, d]

end SteinbergRankThree.Analysis.Phase
