import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ErrorEulerProduct.LFunctionTypes
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ErrorEulerProduct.Convergence
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ErrorEulerProduct.NoEulerFactors
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Wick

noncomputable section
namespace AutomorphicGLn.Converse
open AutomorphicGLn.Statement Filter Topology Real Finset MvPolynomial

variable {k : Type} [Field k] [NumberField k] {F : Forms k}

namespace Error
variable {K N : ℕ} {ex : Finset ℕ} {θ c D ε : ℝ} {w : F.Form →₀ ℝ} {m n : Power k}

theorem norm_drift_le (n : Power k) : ‖drift n‖ ≤ 1 := by unfold drift; split_ifs <;> simp

theorem of_mem_level (h : m ∈ level n) : below m.1 = below n.1 ∧ deg m = deg n := by
  simp only [below_eq_minFac, deg, mem_level.1 h, and_self]

theorem not_dvd_cond (P : F.ImaginaryQuadraticCuspFormHypotheses) {σ : F.Form} (h : (Ideal.absNorm (F.cond σ)).primeFactors ⊆ ex) {v : Place k}
    (hv : below v ∉ ex) : ¬v.asIdeal ∣ F.cond σ := fun d =>
  hv (h (Nat.mem_primeFactors.2 ⟨prime_below v, (Nat.minFac_dvd _).trans (map_dvd Ideal.absNorm d),
    Nat.one_le_iff_ne_zero.1 (P.one_le_cond σ)⟩))

variable [IsImaginaryQuadratic k]

theorem coeff_small (P : F.ImaginaryQuadraticCuspFormHypotheses) (n : Power k) (hN : ∀ m ∈ level n, 2 * m.2 ≤ N) (e : Power k → ℂ) :
    ∃ A, ∀ {K ex θ c D w ε}, IsFamily F K N ex θ c D w → below n.1 ∉ ex → deg n ≤ D / 4 → exp (-c * D) ≤ ε → ε < 1 →
      ∀ G ⊆ w.support, 1 - ε ≤ ∑ σ ∈ G, w σ →
      (∀ σ ∈ G, ∀ τ ∈ G, ‖∑ m ∈ level n, e m * (F.seq σ m - F.seq τ m)‖ ≤ ε) → ‖e n * (n.2 : ℕ)‖ ≤ A * ε := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, ∑ m ∈ level n, ‖e m‖ = S := ⟨_, rfl⟩
  refine ⟨(1 + S * (N + N)) * (N + 1) + S * (2 + N), fun {K ex θ c D w ε} h hn hD small lt G sub most close => ?_⟩
  have hε := (exp_pos _).le.trans small
  have S₀ : 0 ≤ S := hS ▸ by positivity
  obtain ⟨τ, hτ⟩ := nonempty_of_sum_ne_zero (s := G) (f := w) (by linarith)
  have bd {σ} (hσ : σ ∈ w.support) (m) : ‖F.seq σ m‖ ≤ N := h.rank σ hσ ▸ P.norm_seq_le_of_regular (h.regular σ hσ) m
  have self : n ∈ level n := mem_level.2 rfl
  let Y (σ) := F.seq σ (conjPower n) - drift (conjPower n)
  have cov (m) (hm : m ∈ level n) : ‖∑ σ ∈ w.support, w σ * ((F.seq σ m - F.seq τ m) * Y σ) -
      if m = n then ((n.2 : ℕ) : ℂ) else 0‖ ≤ ε + 1 * ε + N * ε := by
    obtain ⟨x, y⟩ := of_mem_level hm
    have a := (h.second m (conjPower n) (x ▸ hn) (y ▸ hD) (hN m hm) (by simpa) (by simpa) (hN n self)).trans small
    have b := (h.first m (x ▸ hn) (y ▸ hD) (hN m hm)).trans small
    have c := (h.first (conjPower n) (by simpa) (by simpa) (hN n self)).trans small
    have g : gauss (X m * X (conjPower n)) = drift m * drift (conjPower n) + if m = n then ((n.2 : ℕ) : ℂ) else 0 := by
      rw [gauss_X_mul]
      split_ifs with e
      · simp [e]
      · rw [pderiv_X_of_ne (conjPower_involutive.injective.ne (Ne.symm e))]; simp
    have s : ∑ σ ∈ w.support, w σ * ((F.seq σ m - F.seq τ m) * Y σ) = mean F w (X m * X (conjPower n)) -
        drift (conjPower n) * mean F w (X m) - F.seq τ m * (mean F w (X (conjPower n)) - drift (conjPower n) * (∑ σ ∈ w.support, w σ : ℝ)) := by
      simp only [mean, Complex.ofReal_sum, mul_sum, ← sum_sub_distrib, map_mul, eval_X, Y]
      exact sum_congr rfl fun _ _ => by ring
    refine le_trans (le_of_eq ?_) (norm_sub_le_of_le (norm_sub_le_of_le a (norm_mul_le_of_le (norm_drift_le (conjPower n)) b))
      (norm_mul_le_of_le (bd (sub hτ) m) c))
    rw [s, g, h.total, gauss_X, gauss_X]; congr 1; push_cast; ring
  have near : ‖∑ σ ∈ w.support, w σ * ((∑ m ∈ level n, e m * (F.seq σ m - F.seq τ m)) * Y σ)‖ ≤
      ε * (S * (N + N) * (N + 1)) + 1 * (ε * (N + 1)) := by
    have part {T} (hT : T ⊆ w.support) {B} (hB : ∀ σ ∈ T, ‖∑ m ∈ level n, e m * (F.seq σ m - F.seq τ m)‖ ≤ B) :=
      (norm_sum_le_of_le T fun σ hσ => norm_mul_le_of_le (Complex.norm_of_nonneg (h.nonneg σ)).le (norm_mul_le_of_le (hB σ hσ)
        (norm_sub_le_of_le (bd (hT hσ) (conjPower n)) (norm_drift_le (conjPower n))))).trans_eq (sum_mul _ _ _).symm
    have total := (sum_sdiff sub).trans h.total
    have := sum_nonneg (s := w.support \ G) fun σ _ => h.nonneg σ
    rw [← sum_sdiff sub]
    refine norm_add_le_of_le ((part sdiff_subset fun σ hσ => ?_).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
      ((part sub fun σ hσ => close σ hσ τ hτ).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    rw [← hS, sum_mul]
    exact norm_sum_le_of_le _ fun m _ => norm_mul_le_of_le le_rfl (norm_sub_le_of_le (bd (sdiff_subset hσ) m) (bd (sub hτ) m))
  have := norm_sub_le_of_le near (norm_sum_le_of_le (level n) fun m hm => norm_mul_le_of_le (le_refl ‖e m‖) (cov m hm))
  rw [← sum_mul, hS] at this
  refine le_trans (le_of_eq (congrArg _ ?_)) (this.trans_eq (by ring))
  simp only [mul_sub (e _) (Finset.sum _ _), sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', self, ↓reduceIte, sum_mul, mul_sum]
  rw [sum_comm, ← sub_add, sub_eq_zero.2 (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring), zero_add]

end Error

open Error in
theorem converseTheorem [IsImaginaryQuadratic k] (P : F.ImaginaryQuadraticCuspFormHypotheses) (average : F.AverageTheorem) (sieves : HasSieves F) :
    F.ConverseTheorem := by
  rintro M S ⟨c₀, hM⟩ ⟨δ, hδ, A, hA, nice⟩
  obtain ⟨l, δ', hδ', hE⟩ : ∃ l : Multiset F.Form, ∃ δ' > (0 : ℝ),
      Summable fun n => ‖M n - (l.map (F.seq · n)).sum‖ ^ 2 * (size n : ℝ) ^ (δ' - 1) := by
    obtain ⟨N, ⟨odd, h⟩, av⟩ := (nice.and_eventually (average δ hδ A hA)).exists
    exact av odd M ⟨c₀, hM⟩ fun bad => (h (S ∪ bad) subset_union_left).imp fun c h σ m =>
      (h σ ⟨m.1, m.2.1, m.2.2.trans subset_union_right⟩).imp fun _ => And.left
  refine ⟨l, fun n hS unr => sub_eq_zero.1 (norm_le_zero_iff.1 ?_)⟩
  obtain ⟨E, defE⟩ : ∃ E : Power k → ℂ, ∀ n, M n - (l.map (F.seq · n)).sum = E n := ⟨_, fun _ => rfl⟩
  simp only [defE] at hE ⊢
  obtain ⟨r, hr⟩ : ∃ r, (l.map F.rank).sum = r := ⟨_, rfl⟩
  have rank (σ) (m : σ ∈ l) : F.rank σ ≤ r := hr ▸ Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ m)
  obtain ⟨η, hη, ηδ, η₆, ηδ', ηr⟩ : ∃ η > 0, η ≤ δ ∧ η ≤ 1 / 6 ∧ η ≤ δ' / 8 ∧ η ≤ 1 / (r ^ 2 + 1) / 3 := by
    have := hδ.1
    simp only [← le_min_iff]
    exact ⟨_, by positivity, le_rfl⟩
  have half : η ≤ 1 / 2 := by linarith
  replace hE : Summable fun n => ‖E n‖ ^ 2 * exp ((8 * η - 1) * deg n) :=
    hE.of_nonneg_of_le (fun _ => by positivity) fun n => by have := deg_pos n; rw [size_rpow]; gcongr; linarith
  have bE (n) : ‖E n‖ ≤ (|c₀| + l.card * r) * exp ((1 / 2 - 3 * η) * deg n) := by
    have := deg_pos n
    rw [← defE, add_mul, mul_assoc]
    refine norm_sub_le_of_le (((hM n).trans (le_abs_self _)).trans
      (le_mul_of_one_le_right (abs_nonneg _) (one_le_exp (mul_nonneg (by linarith) this.le))))
      ((norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ (r * exp ((1 / 2 - 3 * η) * deg n)) ?_).trans (by simp)))
    simp only [Multiset.forall_mem_map_iff]
    exact fun σ m => (P.norm_seq_le_of_rank (rank σ m) n).trans (by gcongr; linarith)
  obtain ⟨C, one⟩ := one_size k hη half
  obtain ⟨K, K₂, Kη, KC⟩ := ((eventually_ge_atTop 2).and (tendsto_natCast_atTop_atTop.eventually
    ((eventually_ge_atTop (4 / η)).and (eventually_ge_atTop (4 * C * (2 * A + 1 + 3 * r)))))).exists
  have K₁ : (1 : ℝ) ≤ K := mod_cast one_le_two.trans K₂
  have hj : 4 ≤ η * j₀ K := (div_le_iff₀' hη).1 (Kη.trans (by rw [j₀]; push_cast; nlinarith))
  obtain ⟨N, ⟨odd, hol⟩, sieve, rN, jN⟩ := (nice.and_eventually ((sieves K K₂ η hη).and ((eventually_gt_atTop r).and
    ((eventually_all_finset (level n)).2 fun m _ => eventually_ge_atTop (2 * (m.2 : ℕ)))))).exists
  obtain ⟨ex, hex, θ, C', sieve⟩ := sieve odd _ (prime_below n.1) unr
  obtain ⟨c₁, hol⟩ := hol (S ∪ ex) subset_union_left
  obtain ⟨c, hc, hc₁, hc₀⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop c₁).and (eventually_ge_atTop (c₀ * N)))).exists
  obtain ⟨c', well⟩ := twistsWell_sum P hη l rank rN (by linarith) half
  obtain ⟨A', last⟩ := coeff_small P n jN fun m => E m / (m.2 : ℕ)
  refine ge_of_tendsto (x := 𝓝[>] 0) ((Continuous.tendsto' (f := (A' * ·)) (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε ⟨hε, ε₁⟩
  obtain ⟨B, hB, most⟩ := mostly_bounded F.Form ex (c + c' + (|c₀| + l.card * r)) C' hη (by omega) hj hE half (half_pos hε)
  obtain ⟨D, ⟨w, fam, G, sub, mass, sieve⟩, one, hD, err⟩ := ((sieve c hc _ (half_pos hε)).and
    (((tendsto_id.const_mul_atTop (show 0 < 2 * A + 1 + 3 * r by positivity)).eventually
      (one (c + c') (B + B) (by positivity) n _ (clear_mem_nhds (bad := S ∪ ex) (by simp [hS, hex])) ε hε)).and
    ((eventually_ge_atTop (4 * deg n)).and (tendsto_exp_neg_atTop_nhds_zero.eventually_le_const hε)))).exists
  have D₀ : 0 ≤ D := by linarith [deg_pos n]
  have first (σ) (m : σ ∈ w.support) : ∃ L, IsGood η ((2 * A + 1) * D) c (clear (S ∪ ex)) (M * F.seq σ) L :=
    (hol σ ⟨fam.regular σ m, fam.rank σ m, (fam.ramified σ m).trans subset_union_right⟩).imp fun _ h =>
      isGood_of_hol h.1 h.2 ηδ η₆ hA D₀ hc₁ (by linarith)
        (fun n => (norm_mul_le_of_le (hM n) (fam.rank σ m ▸ P.norm_seq_le_of_regular (fam.regular σ m) n)).trans hc₀)
        (Nat.cast_nonneg _) (fam.cond σ m) (F.one_le_archConductor σ) (fam.arch σ m)
  have second (σ) (m : σ ∈ w.support) := well σ (fam.regular σ m) (fam.rank σ m) (3 * D)
    ((mul_le_mul (fam.cond σ m) (fam.arch σ m) (zero_le_one.trans (F.one_le_archConductor σ)) (exp_pos _).le).trans
      (by rw [← exp_add, exp_le_exp]; linarith [div_le_self D₀ hc]))
  choose! a L' good eq using second
  replace eq (σ) (m : σ ∈ w.support) (n : Power k) (hn : below n.1 ∉ ex) := eq σ m n (not_dvd_cond P (fam.ramified σ m) hn)
  have both (σ) (x : σ ∈ w.support) (τ) (y : τ ∈ w.support) :
      ∃ L, IsGood η ((2 * A + 1 + 3 * r) * D) (c + c') (clear (S ∪ ex)) (M * F.seq σ + a τ) L :=
    ⟨_, ((first σ x).choose_spec.mul hη ((good τ y).mono le_rfl fun _ h => h.1)).mono (by rw [hr]; linarith) subset_rfl⟩
  obtain ⟨G', sub', mass', bound⟩ := most (K * D / 4) G w (fun σ n => F.seq σ n - drift n) (fun σ => M * F.seq σ - a σ - E * drift)
    ⟨fam.nonneg, fam.total ▸ sum_le_sum_of_subset_of_nonneg sub fun σ _ _ => fam.nonneg σ,
      fun σ m n => (norm_sub_le_of_le (norm_sub_le_of_le ((first σ (sub m)).choose_spec.coeff n) ((good σ (sub m)).coeff n))
        (norm_mul_le_of_le (bE n) (Error.norm_drift_le n))).trans_eq (by ring),
      fun σ m n hn => by simp only [Pi.sub_apply, Pi.mul_apply, eq σ (sub m) n hn, ← defE]; ring, sieve⟩
  replace sub := sub'.trans sub
  rw [← div_mul_cancel₀ (E n) (Nat.cast_ne_zero.2 n.2.ne_zero)]
  refine last fam hex (by linarith) (le_trans (exp_le_exp.2 (by linarith [le_mul_of_one_le_left D₀ hc])) err) ε₁ G' sub (by linarith)
    fun σ x τ y => ?_
  obtain ⟨L₁, g₁⟩ := both σ (sub x) τ (sub y)
  obtain ⟨L₂, g₂⟩ := both τ (sub y) σ (sub x)
  refine le_trans (le_of_eq (congrArg _ (sum_congr rfl fun m hm => ?_))) (one (K * D / 4)
    (by rw [id]; linarith [mul_le_mul_of_nonneg_right KC D₀]) (by linarith [le_mul_of_one_le_left D₀ K₁]) _ _ _ _ ⟨g₁, g₂, fun s hs => ?_⟩)
  · have hm : below m.1 ∉ ex := (of_mem_level hm).1 ▸ hex
    simp only [Pi.add_apply, Pi.mul_apply, eq σ (sub x) m hm, eq τ (sub y) m hm, ← defE]; ring
  · have := norm_sub_le_of_le (bound σ x s hs) (bound τ y s hs)
    rw [← partialSum_sub, ← add_mul] at this
    convert this using 3; ring

end AutomorphicGLn.Converse
