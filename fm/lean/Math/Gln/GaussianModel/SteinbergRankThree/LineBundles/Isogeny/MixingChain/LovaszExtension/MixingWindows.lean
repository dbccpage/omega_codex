import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.LovaszExtension.LevelSetCount
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
noncomputable section
namespace SteinbergRankThree.Isogeny.GaussianMixingBounds.Questions
open MeasureTheory ProbabilityTheory Finset
open Maass.HardSubspace₂.Permutations (gauss)
open scoped BigOperators
variable {A : Type} [Fintype A] {b : ℕ} {ω : A → Matrix (Fin b) (Fin b) ℤ} {N ε : ℝ} {w d m : Set A → ℝ}

theorem window {W D M q L T t : ℝ} (e : 0 < ε) (d : 0 ≤ D) (m : 0 ≤ M) (p : 0 ≤ q) (o : 1 ≤ T) (l : 1 + T ^ 2 ≤ ε * L) (mix : W / L - D / L ^ 2 ≤ M)
    (tail : W ^ 2 * t ^ 4 ≤ D * q) : W ≤ L * M + (ε * D / (1 + t ^ 2) + q / ε / (T ^ 2 + t ^ 2)) := by
  have : 0 < L := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) l) e.le
  obtain h | h := le_total (t ^ 2) (T ^ 2)
  · grw [← mix, ← p, h, l]; exact le_of_eq (by field)
  have u : 1 ≤ t ^ 2 := by nlinarith
  refine le_add_of_nonneg_of_le (by positivity) (le_of_sq_le_sq (le_trans ?_ (four_mul_le_sq_add ..)) (by positivity))
  calc _ ≤ 4 * (ε * D / (t ^ 2 + t ^ 2)) * (q / ε / (t ^ 2 + t ^ 2)) := by
        have : t ≠ 0 := by rintro rfl; norm_num at u
        refine ((le_div_iff₀ (by positivity)).2 tail).trans_eq ?_; field
    _ ≤ _ := by gcongr 4 * (_ / (?_ + _)) * (_ / (?_ + _))

structure Mixes (b : ℕ) (L : ℝ) (w d m : Set A → ℝ) : Prop where
  width : IsWidth w
  le (S) : w S ≤ share S
  even (S) : 0 ≤ d S ∧ d Sᶜ = d S
  cauchy (S) : w S ^ 2 ≤ d S * share S
  empty : m ∅ = 0
  whole : m .univ = 0
  nonneg (S) : 0 ≤ m S
  mix (S) : w S * √b / L - d S * b / L ^ 2 ≤ m S

theorem Mixes.tail {L} (h : Mixes b L w d m) (c : A → ℝ) (t) : w {a | t ≤ c a} ^ 2 * t ^ 4 ≤ d {a | t ≤ c a} * 𝔼 a, c a ^ 4 := by
  classical
  have (S : Set A) (l : ∀ a ∈ S, t ^ 2 ≤ c a ^ 2) : w S ^ 2 * t ^ 4 ≤ d S * 𝔼 a, c a ^ 4 := by
    have := (h.even S).1
    grw [h.cauchy, mul_assoc, share_eq_expect, expect_mul]; gcongr with a; split_ifs with k
    · simpa [← pow_mul] using pow_le_pow_left₀ (sq_nonneg t) (l a k) 2
    · rw [zero_mul]; positivity
  obtain p | p := le_total 0 t
  · exact this _ fun a k => pow_le_pow_left₀ p k 2
  · rw [← h.width.compl, ← (h.even _).2]; exact this _ fun a (k : ¬t ≤ c a) => by nlinarith

theorem Mixes.good (h : Mixes b (17 / ε ^ 5) w d m) (e : 0 < ε) (l : ε ≤ 1) (c : A → ℝ) :
    √b * lovasz w c ≤ 17 / ε ^ 5 * lovasz m c + ε * b * (∫ t, d {a | t ≤ c a} * (1 + t ^ 2)⁻¹) + ε * 𝔼 a, c a ^ 4 := by
  have tail := h.tail c
  have p : 0 ≤ 𝔼 a, c a ^ 4 := expect_nonneg fun _ _ => by positivity
  generalize 𝔼 a, c a ^ 4 = q at *
  have i := (integrable_level h.empty h.whole c).const_mul (17 / ε ^ 5)
  have j : Integrable fun t => ε * b * (d {a | t ≤ c a} * (1 + t ^ 2)⁻¹) := (integrable_inv_one_add_sq.bdd_mul
    ((measurable_of_finite d).comp (measurable_set_iff.2 fun a => by dsimp; fun_prop)).aestronglyMeasurable (.of_forall fun _ => norm_le_pi_norm d _)).const_mul _
  have k := (integrable_inv_one_add_sq.comp_div (R := 4 / ε ^ 2) (by positivity)).const_mul (q * ε ^ 3 / 16)
  rw [lovasz, ← integral_const_mul]
  refine (integral_mono ((integrable_level h.width.empty h.width.whole c).const_mul _) ((i.add j).add k) fun t => ?_).trans ?_
  · refine (window (T := 4 / ε ^ 2) (t := t) e (mul_nonneg (h.even {a | t ≤ c a}).1 b.cast_nonneg) (h.nonneg _) p ?_ ?_
      (mul_comm _ √b ▸ h.mix _) ?_).trans_eq (by simp only [Pi.add_apply]; field)
    · grw [l]; simp
    · field_simp; linarith [pow_le_one₀ (n := 4) e.le l]
    · rw [mul_pow, Real.sq_sqrt b.cast_nonneg, mul_assoc]; grw [tail]; linarith
  rw [integral_add' (i.add j) k, integral_add' i j]; simp only [integral_const_mul]; refine add_le_add le_rfl ?_
  rw [Measure.integral_comp_div fun t : ℝ => (1 + t ^ 2)⁻¹, integral_univ_inv_one_add_sq, abs_of_pos (by positivity), smul_eq_mul]
  grw [Real.pi_le_four]; exact le_of_eq (by field)

variable [Nonempty A]

theorem Mixes.bad {L} (h : Mixes b L w d m) (e : 0 < ε) (c : A → ℝ) : √b * lovasz w c ≤ b / ε + ε + ε * 𝔼 a, c a ^ 4 := by
  calc _ ≤ 𝔼 a, √b * |c a| := by
        rw [← mul_expect, lovasz_eq h.width.empty h.width.whole, Fintype.expect_eq_sum_div_card, sum_div]; gcongr with a
        have := (h.width.abs_sum_gain_le c {a}).trans (h.le _); simp [share] at this
        refine (le_abs_self _).trans ?_; grw [abs_mul, this]; rfl
    _ ≤ 𝔼 a, (b / ε + ε + ε * c a ^ 4) := expect_le_expect fun a _ => by
        have : ε ^ 2 * |c a| ^ 2 ≤ ε ^ 2 * (1 + c a ^ 4) := by gcongr; rw [sq_abs]; linarith [sq_nonneg (c a ^ 2 - 1), sq_nonneg (c a)]
        field_simp; linarith [sq_nonneg (√b - ε * |c a|), sq_nonneg √b, sq_nonneg (ε * |c a|), Real.sq_sqrt b.cast_nonneg]
    _ = _ := by simp [expect_add_distrib, ← mul_expect]

theorem exists_estimate (code : IsCode ω) (o : 0 < b) (n : 1 ≤ N) (e : 0 < ε) (l : ε ≤ 1) {F : Finset (Set A)}
    (levels : ∀ s : _ → ℝ, ∏ k, (1 + s k ^ 2) / 4 ≤ 1 → ∀ t, {a | t ≤ rounded ω N s a} ∈ F) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (Q : I → Set A), Fintype.card I ≤ 5 * #F ∧ ∀ w d m, Mixes b (17 / ε ^ 5) w d m →
      √b * ∫ s, lovasz w (rounded ω N s) ∂gauss _ ≤
        17 / ε ^ 5 * ∫ s, lovasz m (rounded ω N s) ∂gauss _ + b / ε * (1 / 4) ^ b + ε + ε * kurtosisBound + ε * b * (5 * 𝔼 i, d (Q i)) := by
  have r := modest_rounded ω n
  obtain ⟨I, _, _, Q, size, sample⟩ := exists_sample (S := fun z : _ × ℝ => {a | z.2 ≤ rounded ω N z.1 a})
    (measurable_set_iff.2 fun a => by have := (r a).1; dsimp; fun_prop) (integrable_inv_one_add_sq.comp_snd (gauss (Fin b ⊕ Fin b))) (fun _ => by positivity)
    (by rw [integral_fun_snd fun t : ℝ => (1 + t ^ 2)⁻¹]; simp [Real.pi_le_four]) ⟨_, levels 0 (by simp [inv_le_one₀, one_le_pow₀]) 0⟩
  refine ⟨I, ‹_›, ‹_›, Q, size, fun w d m h => ?_⟩
  obtain ⟨i, sample⟩ := sample d fun S => (h.even S).1
  rw [integral_prod _ i] at sample
  have i := i.integral_prod_left.const_mul (ε * b)
  have := modest_lovasz h.empty h.whole; have := modest_lovasz h.width.empty h.width.whole
  have j : Integrable (fun s => 17 / ε ^ 5 * lovasz m (rounded ω N s) + b / ε * ∏ k, (1 + s k ^ 2) / 4 + ε + ε * 𝔼 a, rounded ω N s a ^ 4) (gauss _) := by modest
  rw [← integral_const_mul]; refine (integral_mono (by modest) (j.add i) fun s => ?_).trans ?_
  · simp only [Pi.add_apply]
    obtain g | g := le_total (∏ k, (1 + s k ^ 2) / 4) 1
    · have : 0 ≤ b / ε * ∏ k, (1 + s k ^ 2) / 4 := by positivity
      simp only [Set.indicator_of_mem (mem_coe.2 (levels s g _))]; linarith [h.good e l (rounded ω N s)]
    have p : 0 ≤ lovasz m (rounded ω N s) := integral_nonneg fun _ => h.nonneg _
    have q : 0 ≤ ∫ t, Set.indicator F d {a | t ≤ rounded ω N s a} * (1 + t ^ 2)⁻¹ :=
      integral_nonneg fun _ => mul_nonneg (Set.indicator_nonneg (fun S _ => (h.even S).1) _) (by positivity)
    grw [← g, ← p, ← q, h.bad e]; simp
  rw [integral_add' j i]; iterate 3 rw [integral_add (by modest) (by modest)]
  have v : ∫ t, (1 + t ^ 2) / 4 ∂gaussianReal 0 1 = 1 / 2 := by
    rw [integral_div, integral_add (integrable_const _) (by exact (memLp_id_gaussianReal 2).integrable_sq),
      ← variance_of_integral_eq_zero aemeasurable_id' (by simp)]; norm_num
  simp only [integral_const_mul]; rw [integral_fintype_prod_eq_pow fun t : ℝ => (1 + t ^ 2) / 4, v]
  gcongr _ + _ * ?_ + ?_ + _ * ?_ + _ * ?_
  · rw [Fintype.card_sum, Fintype.card_fin, ← two_mul, pow_mul]; norm_num
  · simp
  exact integral_expect_le (fun _ => by fun_prop) fun a => by simp only [rounded_eq]; exact integral_bent_pow_four_le_of_isCode code o (mild_round n) (mild_round n) a
