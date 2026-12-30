import Gln.GaussianModel.SteinbergRankThree.Automorphic.RankinBound.DivisorSwitching
import Gln.GaussianModel.SteinbergRankThree.Automorphic.RankinBound.ReflectedSize

noncomputable section

namespace SteinbergRankThree.Analysis.Rankin

open NumberField Filter Finset Real
open ENNReal (ofReal)
open Automorphic (mem_ideals absNorm_pos one_le_absNorm mem_primeFactors)
open Sieve (totient totient_pos archSize_pos one_le_archSize condAt HasHeckeFamilyEstimates)

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} (A : Series S) {W : ℝ → ℂ} {θ τ δ η u L : ℝ}

variable (F) in
theorem le_totient (p : 0 < δ) : ∃ C > 0, ∀ 𝔨 : Ideal (𝓞 F), 𝔨 ≠ ⊥ → 𝔨.absNorm / (C * (𝔨.absNorm : ℝ) ^ δ) ≤ totient 𝔨 := by
  obtain ⟨C, z, le⟩ := Automorphic.prod_mult_le F p
  refine ⟨C, z, fun 𝔨 n => ?_⟩
  grw [← le 𝔨 n, Automorphic.Fourth.Resolve.totient_eq n fun _ => (mem_primeFactors n).2, div_eq_mul_inv, ← prod_inv_distrib]
  gcongr with v m
  have : 1 ≤ multiplicity v.asIdeal 𝔨 := (Automorphic.finite_mult v n).le_multiplicity_of_pow_dvd (by rwa [pow_one, ← mem_primeFactors n])
  simp only [(mem_primeFactors n).1 m, ↓reduceIte]
  grw [← this, ← Automorphic.two_le_pnorm v]; norm_num

theorem mass_cut_ge {a b : ℝ} (p : 0 < L) (l : b ≤ 1.6) (h : ∀ x ∈ Set.Icc a b, W x = 1) :
    upTo A.coeff (b * L) - upTo A.coeff (a * L) ≤ upTo (cut A fun x => W (x / L)) (1.6 * L) := by
  refine hasSum_le (fun 𝔫 => ?_) ((hasSum_upTo ..).sub (hasSum_upTo ..)) (hasSum_upTo ..)
  simp only [← div_le_iff₀ p, cut]
  generalize log 𝔫.absNorm / L = x
  by_cases i : x ≤ b <;> by_cases j : x ≤ a <;> simp only [i, j, ↓reduceIte, sub_self, sub_le_iff_le_add] <;> try positivity
  simp [i.trans l, h x ⟨le_of_not_ge j, i⟩]

theorem mass_cut_le {a b : ℝ} (p : 0 < L) (l : a ≤ b) (o : ∀ x, ‖W x‖ ≤ 1) (h : ∀ x, x ≤ a ∨ b ≤ x → W x = 0) :
    upTo (cut A fun x => W (x / L)) (1.6 * L) ≤ upTo A.coeff (b * L) - upTo A.coeff (a * L) := by
  refine hasSum_le (fun 𝔫 => ?_) (hasSum_upTo ..) ((hasSum_upTo ..).sub (hasSum_upTo ..))
  simp only [← div_le_iff₀ p, cut]
  generalize log 𝔫.absNorm / L = x
  by_cases j : x ≤ a
  · simp [j, j.trans l, h x (.inl j)]
  by_cases i : x ≤ b
  swap; simp [i, j, h x (.inr (le_of_not_ge i))]
  simp only [i, j, ↓reduceIte, sub_zero]
  split_ifs
  exacts [by grw [norm_mul, o, mul_one], by positivity]

theorem IsWindow.abs_norm_sq_slab_sub_mirror_le [IsTotallyReal F] (w : IsWindow W) (e : 0 < η) : ∀ᶠ L in atTop, ∀ 𝔡 ≠ ⊥, ∀ 𝔨 ≠ ⊥, ∀ ψ, Normal ψ → Large S (exp L) 𝔡 𝔨 ψ → ∀ t,
    |‖dilatedBlockSum A W L 𝔡 𝔨 ψ t‖ ^ 2 - ‖dilatedBlockSum A (mirror W) L 𝔡 𝔨 ψ t‖ ^ 2| ≤
      η * ((𝔡.absNorm * 𝔨.absNorm : ℝ) ^ (4⁻¹ : ℝ) * archSize ψ t) * (cost A 𝔡 * cost A 𝔨 * major A W L ψ t) ^ 2 := by
  filter_upwards [eventually_ge_atTop 1, w.abs_norm_slab_sub_mirror_le A (max (exp 3 * η⁻¹ ^ (4 : ℝ)) (2 * η⁻¹)) (half_pos e)] with L l h 𝔡 d 𝔨 k ψ n m t
  have a := w.norm_dilatedBlockSum_le A n.1 l d k t
  have b := major_mirror A ▸ w.mirror.norm_dilatedBlockSum_le A n.1 l d k t
  have z := (norm_nonneg _).trans a
  have y := one_le_rpow (one_le_mul_of_one_le_of_one_le (one_le_absNorm d) (one_le_absNorm k)) (z := 4⁻¹) (by simp)
  have s := one_le_archSize ψ t
  obtain big | small := le_total η⁻¹ ((𝔡.absNorm * 𝔨.absNorm : ℝ) ^ (4⁻¹ : ℝ) * archSize ψ t)
  · grw [← big, mul_inv_cancel₀ e.ne', one_mul]
    exact abs_sub_le_of_nonneg_of_le (by simp) (by gcongr) (by simp) (by gcongr)
  have Y := (rpow_inv_le_iff_of_pos (by positivity) (by positivity) four_pos).1 ((le_mul_of_one_le_right (by positivity) s).trans small)
  have f (v) : |t - ψ.t v| ≤ η⁻¹ := by
    grw [← small, ← y, one_mul, Sieve.archSize_eq, ← prod_le_prod_of_subset_of_one_le₀ (subset_univ {v}) (fun _ _ => by positivity)
      fun v _ _ => by linarith [abs_nonneg (t - ψ.t v)]]
    simp
  have T : |t| ≤ η⁻¹ := by simpa [n.first] using f Units.dirichletUnitTheorem.w₀
  specialize h ψ ⟨n.1, ?_, ?_, m.coprime, m.even, n.first, fun v => le_max_of_le_right ?_⟩ t (le_max_of_le_right (by linarith [abs_nonneg t])) 𝔡
    (mem_ideals.2 ⟨d, le_max_of_le_left ?_⟩) 𝔨 k
  · grw [← m.le, ← one_le_absNorm d, ← one_le_absNorm k]; simp
  · grw [m.ge, Y, ← le_max_left, mul_assoc]
  · linarith [f v, abs_sub_abs_le_abs_sub (ψ.t v) t, abs_sub_comm (ψ.t v) t]
  · grw [← Y, ← one_le_exp (by simp), ← one_le_absNorm k]; simp
  grw [sq_sub_sq, abs_mul, h, abs_of_nonneg (by positivity), ← y, ← s, mul_left_comm _ (η / 2), a, b]
  exact le_of_eq (by ring)

variable [HasHeckeFamilyEstimates F] {A}

theorem IsWindow.small (w : IsWindow W) (g : Growth A.coeff θ) (p : 0 ≤ θ) (l : 3 / 2 * (1 + θ) < τ) :
    ∃ K ≥ 0, ∀ L ≥ 1, ∀ V, IsWindow V → major A V = major A W → Small τ K (cost A · ^ 2) (exp (1.6 * L)) (cut A fun x => V (x / L)) := by
  obtain ⟨C, -, g⟩ := g
  have fin := HasMoments.small A p (C := C) (fun Z z => by
    simpa [upTo, exp_log (one_pos.trans_le z), rpow_def_of_pos (one_pos.trans_le z), mul_comm] using g (log Z)) l
  obtain ⟨E, z, le⟩ : ∃ E ≥ 0, _ ≤ ofReal E := ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal fin.ne).ge⟩
  obtain ⟨D, o, h⟩ := w.total_major A (s := 1 + τ) (by linarith)
  refine ⟨D * E, by positivity, fun L l V v e 𝔡 d 𝔨 k => ?_⟩
  specialize h L l ⊤ (fun ψ => ((ψ.𝔪.absNorm : ℝ) ^ (1 + τ))⁻¹) fun _ => by positivity
  simp only [inv_mul_eq_div, div_div, ← mul_rpow (Nat.cast_nonneg _) (archSize_pos ..).le] at h
  refine (total_le (sq_nonneg (cost A 𝔡 * cost A 𝔨)) fun ψ n i => ⟨i, fun t => ?_⟩).trans ((mul_le_mul_right h _).trans ?_)
  · have := archSize_pos ψ t
    rw [← mul_div_assoc, ← mul_pow, condAt, ← e]
    gcongr; exact v.norm_dilatedBlockSum_le A n.1 l d k t
  · grw [le, ← ENNReal.ofReal_mul o, ← ENNReal.ofReal_mul (sq_nonneg _)]; exact le_of_eq (by congr 1; ring)

variable [IsTotallyReal F]

variable (A) in
set_option maxHeartbeats 600000 in
theorem IsWindow.defect_le (w : IsWindow W) (p : 0 < δ) : ∃ N, ∃ C ≥ 0, ∀ η > 0, ∀ᶠ L in atTop, ∀ M ≥ 0,
    (∀ y ≥ 0, upTo A.coeff ((3 / 2 + δ) * (L - y)) ≤ M * exp (y * (4⁻¹ - θ))) → ∀ x,
      defect S N (exp L) (exp (1.6 * L)) (cut A fun x => W (x / L)) (cut A fun x => mirror W (x / L)) x ≤ ofReal (η * C * exp L * M *
        (cost A x.1 ^ 2 / (x.1.absNorm : ℝ) ^ (1 + (θ + 4⁻¹)) * (cost A x.2 ^ 2 / (x.2.absNorm : ℝ) ^ (1 + (θ + 4⁻¹))))) := by
  obtain ⟨C, N, large⟩ := HasMoments.large A δ p
  obtain ⟨D, o, maj⟩ := w.total_major A N.cast_nonneg
  obtain ⟨T, _, tot⟩ := le_totient F (δ := 4⁻¹) (by simp)
  refine ⟨N + 1, T * exp 3 * D * |C|, by positivity, fun η e => ?_⟩
  filter_upwards [eventually_ge_atTop 1, w.abs_norm_sq_slab_sub_mirror_le A e] with L l sq M z bound ⟨𝔡, 𝔨⟩
  by_cases! some : ∀ ψ, ¬Large S (exp L) 𝔡 𝔨 ψ
  · simp [defect, total, some]
  obtain ⟨φ, m⟩ := some
  have d : 𝔡 ≠ ⊥ := fun e => (exp_pos L).not_ge (by simpa [e] using m.ge)
  have k : 𝔨 ≠ ⊥ := fun e => (exp_pos L).not_ge (by simpa [e] using m.ge)
  have nd := one_le_absNorm d
  have nk := one_le_absNorm k
  have y := one_le_mul_of_one_le_of_one_le nd nk
  specialize large (exp L / (𝔡.absNorm * 𝔨.absNorm)) ((one_le_div (by positivity)).2 (by grw [← m.le, ← one_le_absNorm φ.ne_bot, mul_one]))
  specialize maj L l (·.𝔪.absNorm ≤ exp L / (𝔡.absNorm * 𝔨.absNorm)) (fun ψ => ψ.𝔪.absNorm / totient ψ.𝔪) fun _ => by positivity
  specialize bound _ (log_nonneg y)
  rw [upTo, mul_comm (3 / 2 + δ), exp_mul, exp_mul, exp_sub, exp_log (by positivity)] at bound
  simp only [rpow_natCast] at maj
  refine (total_le (C := η * T * exp 3 * ((𝔡.absNorm * 𝔨.absNorm : ℝ) ^ (4⁻¹ : ℝ) * cost A 𝔡 * cost A 𝔨) ^ 2 / exp L) (by positivity)
    fun ψ n m => ⟨?_, fun t => ?_⟩).trans ((mul_le_mul_right maj _).trans ?_)
  · exact (le_div_iff₀' (by positivity)).2 m.le
  · have := archSize_pos ψ t
    have := totient_pos ψ.ne_bot
    have := totient_pos k
    have := absNorm_pos ψ.ne_bot
    have le : 𝔨.absNorm / (T * (𝔡.absNorm * 𝔨.absNorm : ℝ) ^ (4⁻¹ : ℝ)) ≤ totient 𝔨 := by grw [← nd, one_mul, tot 𝔨 k]
    dsimp only at m ⊢
    grw [← dilatedBlockSum, ← dilatedBlockSum, sq 𝔡 d 𝔨 k ψ n m t, ← Automorphic.Fourth.Resolve.totient_mul_le k ψ.ne_bot, ← le, m.ge]
    exact le_of_eq (by field_simp; ring)
  have : 0 ≤ mass ((exp L / (𝔡.absNorm * 𝔨.absNorm)) ^ (3 / 2 + δ)) A.coeff := sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  grw [le_abs_self C, bound] at large
  grw [large, ← ENNReal.ofReal_mul o, ← ENNReal.ofReal_mul (by positivity)]
  refine le_of_eq (congrArg _ ?_)
  dsimp only
  rw [div_mul_div_comm, ← mul_rpow (by positivity) (by positivity)]
  generalize (𝔡.absNorm * 𝔨.absNorm : ℝ) = Y at y
  simp (disch := positivity) only [rpow_add, rpow_sub, rpow_one]
  field_simp
  rw [← rpow_mul_natCast (by positivity), show 1 / 4 * (4 : ℕ) = (1 : ℝ) by norm_num, rpow_one]; ring

theorem compare (g : Growth A.coeff θ) (p : 0 ≤ θ) (d : 0 < δ) (lt : δ < u) (le : u + δ ≤ 0.1) (e : 0 < η) : ∀ᶠ L in atTop, ∀ M ≥ 0,
    (∀ y ≥ 0, upTo A.coeff ((3 / 2 + δ) * (L - y)) ≤ M * exp (y * (4⁻¹ - θ))) → upTo A.coeff ((3 / 2 + u) * L) + upTo A.coeff ((3 / 2 - u - δ) * L) ≤
      2 * upTo A.coeff ((3 / 2 + δ) * L) + η * (M + exp ((θ - 0.01) * L)) := by
  let b : ContDiffBump (3 / 2 + (u + δ) / 2) := ⟨(u - δ) / 2, (u + δ) / 2, by linarith, by linarith⟩
  have zero (x) (h : x ≤ 3 / 2 ∨ 3 / 2 + u + δ ≤ x) : (b x : ℂ) = 0 :=
    Complex.ofReal_eq_zero.2 (b.zero_of_le_dist (show _ / 2 ≤ |_| from le_abs'.2 (h.imp (by intro; linarith) (by intro; linarith))))
  have w : IsWindow (b ·) := ⟨Complex.ofRealCLM.contDiff.comp b.contDiff, fun x h => zero x (by contrapose! h; constructor <;> linarith)⟩
  obtain ⟨K, k, small⟩ := w.small g p (τ := 1.6 * (1 + θ)) (by linarith)
  obtain ⟨N, D, _, large⟩ := w.defect_le A (θ := θ) d
  obtain ⟨C, _, sw⟩ := switch S N (τ := 1.6 * (1 + θ)) (ε := 0.01) (by positivity) (by norm_num) k (fun _ => sq_nonneg _) (cost_summable_auxWeight_sq_div_absNorm_rpow A g p (by linarith))
  have sum := cost_summable_auxWeight_sq_div_absNorm_rpow A g p (s := θ + 4⁻¹) (by simp)
  obtain ⟨V, sum⟩ := sum.mul_of_nonneg sum (fun _ => by positivity) fun _ => by positivity
  have := sum.nonneg fun _ => by positivity
  obtain ⟨ε, z, tiny⟩ := exists_pos_mul_lt e (C * D * V)
  filter_upwards [eventually_ge_atTop 1, large ε z, tendsto_exp_atTop.eventually sw,
    ((tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (r := 0.01) (by norm_num))).const_mul_atTop e).eventually_ge_atTop C]
    with L l large sw (big : C ≤ η * exp (0.01 * L)) M m bound
  have pos := one_pos.trans_le l
  replace sum := sum.mul_left (ε * D * exp L * M)
  specialize sw _ (one_le_exp (by positivity)) _ _ (small L l _ w rfl) (small L l _ w.mirror (major_mirror A)) (ε * D * exp L * M * V) (by positivity)
    (by rw [← sum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) sum.summable]; exact ENNReal.tsum_le_tsum (large M m bound))
  have lower := mass_cut_ge A (W := (b ·)) (a := 3 / 2 + δ) (b := 3 / 2 + u) pos (by linarith) fun x ⟨_, _⟩ =>
    Complex.ofReal_eq_one.2 (b.one_of_mem_closedBall (show |_| ≤ (u - δ) / 2 from abs_le.2 ⟨by linarith, by linarith⟩))
  have upper := mass_cut_le A (W := mirror (b ·)) (a := 3 / 2 - u - δ) (b := 3 / 2 + δ) pos (by linarith)
    (fun _ => by simpa [mirror, abs_of_nonneg b.nonneg] using b.le_one) fun x h => by
      rw [mirror, zero _ (h.symm.imp (by intro; linarith) (by intro; linarith)), map_zero]
  have err : C * (exp (1.6 * L) ^ (0.01 : ℝ) * (exp (1.6 * L) / exp L) ^ (1.6 * (1 + θ))) / exp L ≤ η * exp ((θ - 0.01) * L) := by
    grw [big]
    simp only [mul_assoc η, mul_div_assoc η, ← exp_sub, ← exp_mul, ← exp_add]
    gcongr _ * exp ?_; nlinarith [mul_nonneg p pos.le]
  have main : C * (ε * D * exp L * M * V) / exp L ≤ η * M := by grw [← tiny.le]; exact le_of_eq (by field_simp)
  rw [mul_add C, add_div (C * _), ← upTo, ← upTo] at sw
  linarith

end SteinbergRankThree.Analysis.Rankin
