import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.NarrowPolynomials.Products
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.NarrowPolynomials.MeanSquare
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.NarrowPolynomials.PrimeSums
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Markov

noncomputable section
namespace AutomorphicGLn.Converse.Sieve
open AutomorphicGLn.Statement MvPolynomial Finset Real Narrow ComplexConjugate

section
variable {α ι : Type} {w : α →₀ ℝ} {ε ε' : ℝ} {p q : α → Prop}

def Likely (w : α →₀ ℝ) (ε : ℝ) (p : α → Prop) : Prop :=
  ∃ f : α → ℝ, (∀ σ, 0 ≤ f σ) ∧ ∑ σ ∈ w.support, w σ * f σ ≤ ε ∧ ∀ σ, f σ ≤ 1 → p σ

theorem Likely.mono : Likely w ε p → ε ≤ ε' → (∀ σ, p σ → q σ) → Likely w ε' q
  | ⟨f, a, b, c⟩, le, h => ⟨f, a, b.trans le, fun σ hσ => h σ (c σ hσ)⟩

theorem likely_le {f : α → ℂ} {T : ℝ} (hT : 0 < T) (h : ∑ σ ∈ w.support, w σ * ‖f σ‖ ≤ ε * T) : Likely w ε (‖f ·‖ ≤ T) :=
  ⟨(‖f ·‖ / T), fun _ => by positivity, by simpa only [← mul_div_assoc, ← sum_div, div_le_iff₀ hT], fun _ => (div_le_one hT).1⟩

theorem likely_all {s : Finset ι} {p : ι → α → Prop} (h : ∀ i ∈ s, Likely w ε (p i)) :
    Likely w (#s * ε) fun σ => ∀ i ∈ s, p i σ := by
  choose! f a b c using h
  refine ⟨fun σ => ∑ i ∈ s, f i σ, fun σ => sum_nonneg fun i hi => a i hi σ, ?_,
    fun σ h i hi => c i hi σ ((single_le_sum (fun i hi => a i hi σ) hi).trans h)⟩
  simp only [mul_sum]
  rw [sum_comm, ← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ b

theorem Likely.exists_finset (h : Likely w ε p) (pos : ∀ σ, 0 ≤ w σ) (total : ∑ σ ∈ w.support, w σ = 1) :
    ∃ G ⊆ w.support, 1 - ε ≤ ∑ σ ∈ G, w σ ∧ ∀ σ ∈ G, p σ := by
  obtain ⟨f, a, b, c⟩ := h
  refine ⟨{σ ∈ w.support | f σ ≤ 1}, filter_subset _ _, ?_, fun σ h => c σ (mem_filter.1 h).2⟩
  have : ∑ σ ∈ w.support, (w σ - w σ * f σ) ≤ ∑ σ ∈ w.support with f σ ≤ 1, w σ := by
    rw [sum_filter]; gcongr with σ; split_ifs <;> nlinarith [pos σ, a σ]
  rw [sum_sub_distrib] at this
  linarith

end

variable {k : Type} [Field k] [NumberField k] {F : Forms k} {K N : ℕ} {ex : Finset ℕ} {θ c c' D x : ℝ} {w : F.Form →₀ ℝ}

theorem isFamily_mono (hw : IsFamily F K N ex θ c' D w) (pos : 0 < c) (le : c ≤ c') (hD : 0 ≤ D) :
    IsFamily F K N ex θ c D w :=
  have h : exp (-c' * D) ≤ exp (-c * D) := by gcongr
  { hw with
    arch σ hσ := (hw.arch σ hσ).trans (by gcongr)
    first n a b c := (hw.first n a b c).trans h
    second n n' a b c d e f := (hw.second n n' a b c d e f).trans h
    narrow y b B p q r := (hw.narrow y b B p q r).trans h }

theorem norm_eval_le_of_grid {φ : Polynomial ℂ} {Y T d : ℝ} {M : ℕ} (hd : 0 < d) (hY : φ.natDegree ≤ Y) (pos : 0 < M)
    (hM : 8 * Y ^ 2 ≤ M) (h : ∀ j ∈ range M, ‖φ.eval ((x + j * (d / M) : ℝ) : ℂ)‖ ≤ T) :
    ∀ ξ ∈ Set.Icc x (x + d), ‖φ.eval (ξ : ℂ)‖ ≤ 2 * T := by
  have e : M * (d / M) = d := by field_simp
  have δ0 : 0 < d / M := by positivity
  generalize d / M = δ at *
  refine markov_net (δ := δ) (by linarith) hY (by grw [hM]; linarith) fun ξ hξ => ?_
  obtain ⟨t, rfl⟩ : ∃ t, ξ = x + t * δ := ⟨(ξ - x) / δ, by field_simp; ring⟩
  have t0 : 0 ≤ t := by nlinarith [hξ.1]
  have tM : t ≤ M := by nlinarith [hξ.2]
  obtain ⟨j, hj, a, b⟩ : ∃ j < M, j ≤ t ∧ t ≤ j + 1 := by
    rcases tM.lt_or_eq with lt | rfl
    · exact ⟨⌊t⌋₊, (Nat.floor_lt t0).2 lt, Nat.floor_le t0, (Nat.lt_floor_add_one t).le⟩
    · exact ⟨M - 1, by norm_cast; omega⟩
  exact ⟨_, ⟨le_add_of_nonneg_right (by positivity), by nlinarith⟩, abs_le.2 ⟨by nlinarith, by nlinarith⟩, h j (mem_range.2 hj)⟩

variable [IsImaginaryQuadratic k]

theorem eval_normal_lin (a : Power k → ℂ) (I u) : eval a (normal (lin I u)) = eval (a - drift) (lin I u) := by
  simp [normal_lin]

open Classical in
theorem covariance (hw : IsFamily F K N ex θ c D w) {n n' : Power k} (h : below n.1 ∉ ex ∧ deg n ≤ D / 4 ∧ 2 * n.2 ≤ N)
    (h' : below n'.1 ∉ ex ∧ deg n' ≤ D / 4 ∧ 2 * n'.2 ≤ N) :
    ‖mean F w (normal (X n) * conjPoly (normal (X n')))‖ ≤ (if n = n' then (n.2 : ℝ) else 0) + 3 * exp (-c * D) := by
  have h'' : below (conjPower n').1 ∉ ex ∧ deg (conjPower n') ≤ D / 4 ∧ 2 * (conjPower n').2 ≤ N := by simpa using h'
  have d (n : Power k) : ‖drift n‖ ≤ 1 := by unfold drift; split_ifs <;> simp
  have e : mean F w (normal (X n) * conjPoly (normal (X n'))) = mean F w (X n * X (conjPower n')) - drift n * mean F w (X (conjPower n')) -
      drift (conjPower n') * mean F w (X n) + drift n * drift (conjPower n') * (∑ σ ∈ w.support, w σ : ℝ) := by
    rw [conjPoly_normal]
    simp only [mean, Complex.ofReal_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun σ _ => by simp; ring
  have g : gauss (X n * X (conjPower n')) = drift n * drift (conjPower n') + if n = n' then (n.2 : ℂ) else 0 := by
    rw [gauss_X_mul]
    split_ifs with e
    · simp [e]
    · simp [pderiv_X_of_ne (conjPower_involutive.injective.ne (Ne.symm e))]
  have le := norm_sub_le_of_le (norm_sub_le_of_le (hw.second _ _ h.1 h.2.1 h.2.2 h''.1 h''.2.1 h''.2.2)
    (norm_mul_le_of_le (d n) (hw.first _ h''.1 h''.2.1 h''.2.2))) (norm_mul_le_of_le (d (conjPower n')) (hw.first _ h.1 h.2.1 h.2.2))
  have j : ‖if n = n' then (n.2 : ℂ) else 0‖ ≤ if n = n' then (n.2 : ℝ) else 0 := by split_ifs <;> simp
  refine le_trans (le_of_eq (congrArg _ ?_)) ((norm_add_le_of_le j le).trans_eq (by ring))
  rw [e, g, hw.total, gauss_X, gauss_X]; push_cast; ring

theorem short_le (hw : IsFamily F K N ex θ c D w) (hc : 1 ≤ c) (hD : 2 ≤ D) (hN : 2 * j₀ K ≤ N) (hx : x ≤ D / 10) (u) :
    ∑ σ ∈ w.support, w σ * ‖eval (F.seq σ) (normal (lin (bin k K ex x) u))‖ ≤ √(j₀ K + 6) * len (bin k K ex x) u := by
  classical
  have l0 := len_nonneg (bin k K ex x) u
  have mem (n : Power k) (hn : n ∈ bin k K ex x) : below n.1 ∉ ex ∧ deg n ≤ D / 4 ∧ 2 * n.2 ≤ N :=
    have ⟨a, b, c⟩ := mem_bin.1 hn; ⟨b, by linarith [a.2, bin_width_le K], by omega⟩
  have card : exp (-c * D) * #(bin k K ex x) ≤ 2 := by
    grw [show bin k K ex x ⊆ upTo k (c * D) from fun n hn => mem_upTo.2 (by nlinarith [(mem n hn).2.1]), card_upTo,
      mul_left_comm, ← exp_add]
    simp
  have J (n : Power k) (hn : n ∈ bin k K ex x) : (n.2 : ℝ) ≤ j₀ K := mod_cast (mem_bin.1 hn).2.2
  refine hw.mean_le_of_sq (by positivity) ((le_abs_self _).trans ?_)
  generalize bin k K ex x = I at *
  have e : mean F w (normal (lin I u) * conjPoly (normal (lin I u))) =
      ∑ n ∈ I, ∑ n' ∈ I, u n * conj (u n') * mean F w (normal (X n) * conjPoly (normal (X n'))) := by
    simp only [lin, map_sum, sum_mul_sum, normal_C_mul]
    simp only [mean, map_sum, mul_sum]
    rw [sum_comm]; refine sum_congr rfl fun n _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun n' _ => sum_congr rfl fun σ _ => ?_
    simp only [map_mul, conjPoly_C, eval_C]; ring
  rw [← norm_eq_abs, ← Complex.norm_real, ← hw.mean_mul_conjPoly, e, mul_pow, sq_sqrt (by positivity), len_sq]
  calc _ ≤ ∑ n ∈ I, ∑ n' ∈ I, ‖u n‖ * ‖u n'‖ * ((if n = n' then (j₀ K : ℝ) else 0) + 3 * exp (-c * D)) :=
        norm_sum_le_of_le _ fun n hn => norm_sum_le_of_le _ fun n' hn' => norm_mul_le_of_le (by simp)
          ((covariance hw (mem n hn) (mem n' hn')).trans (by split_ifs <;> linarith [J n hn]))
    _ = (∑ n ∈ I, ‖u n‖ ^ 2) * j₀ K + (∑ n ∈ I, ‖u n‖) ^ 2 * (3 * exp (-c * D)) := by
        rw [sq, sum_mul_sum]; simp +contextual [mul_add, sum_add_distrib, sum_mul, sq]
    _ ≤ _ := by
        grw [sq_sum_le_card_mul_sum_sq]
        nlinarith [show 0 ≤ ∑ n ∈ I, ‖u n‖ ^ 2 by positivity]

end AutomorphicGLn.Converse.Sieve
