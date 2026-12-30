import Gln.GaussianModel.LanglandsGroup.HardSubspaces.RandomSigns
import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.GaussianMeanWidth

noncomputable section
namespace LanglandsGroupTheory.Hard
open GaussianFoundations Maass Maass.HardSubspace₂.Permutations Finset MeasureTheory ProbabilityTheory Filter
open Maass.HardSubspace₂ (width)
open scoped BigOperators

variable {K : Lin} [Tensor K] {α κ ν : Type*} [Fintype α] [Fintype κ] [Fintype ν] {M : ℝ}

def pm (b : Bool) : ℝ := if b then 1 else -1

theorem dot_eq (x y : κ → Bool) : dot x y = ∑ l, pm (y l) * pm (x l) := sum_congr rfl fun l _ => by cases x l <;> cases y l <;> simp [pm]

theorem exists_gaussian [Nonempty κ] (Q : Maass.Partition K α) (w : α → κ → Bool) (h : Pairwise fun a b => Fintype.card κ ≤ 16 * hammingDist (w a) (w b))
    (f : α → Bool) (X : K.Sub Unit) : ∃ y : κ ⊕ Option α → α → ℝ, (∀ k a, y (.inl k) a = pm (w a k)) ∧
      √(Fintype.card κ) * width (Q.map f) X * meanPos ≤ 19 * ∑ k, tilt Q y X (.inl k) := by
  classical
  let y : κ ⊕ Option α → α → ℝ
    | .inl k, a => pm (w a k)
    | .inr none, a => if f a then √(Fintype.card κ) else 0
    | .inr (some b), a => if a = b then 1 else 0
  refine ⟨y, fun _ _ => rfl, ?_⟩
  obtain ⟨μ, m, e⟩ := exists_weights Q y X (z := fun b => .inr (some b)) fun _ _ => rfl
  have c : ∑ k, 2 * tilt Q y X k ≤ 19 * ∑ k, 2 * tilt Q y X (.inl k) := by
    simp only [e]; rw [sum_comm, sum_comm (γ := κ), mul_sum]; refine sum_le_sum fun a _ => ?_
    rw [sum_comm, sum_comm (γ := κ), mul_sum]; refine sum_le_sum fun b _ => ?_
    obtain rfl | n := eq_or_ne a b; · simp
    rw [← mul_sum, ← mul_sum, mul_left_comm]; refine mul_le_mul_of_nonneg_left ?_ (m a b n)
    have H : ∑ k, (y (.inl k) a - y (.inl k) b) ^ 2 = 4 * hammingDist (w a) (w b) := by
      rw [hammingDist, ← sum_boole, mul_sum]; refine sum_congr rfl fun k _ => ?_
      show (pm _ - pm _) ^ 2 = _; cases w a k <;> cases w b k <;> norm_num [pm]
    have u : (y (.inr none) a - y (.inr none) b) ^ 2 ≤ Fintype.card κ := by simp only [y]; split_ifs <;> simp
    have z : ∑ d, (y (.inr (some d)) a - y (.inr (some d)) b) ^ 2 = 1 + 1 := by simp [y, sub_sq, sum_add_distrib, n]
    have l : (Fintype.card κ : ℝ) + 2 ≤ 72 * hammingDist (w a) (w b) := by
      have := h n; have := Fintype.card_pos (α := κ); norm_cast; grind
    rw [Fintype.sum_sum_type, Fintype.sum_option, z, H]; linarith
  simp only [← mul_sum] at c
  linarith [le_sum_tilt Q y X (k := .inr none) fun _ => rfl]

@[fun_prop] theorem measurable_trunc : Measurable (trunc M) := .ite (by measurability) measurable_id measurable_const

theorem memLp_trunc (p : 0 < M) : MemLp (trunc M) 2 (gaussianReal 0 1) :=
  .of_bound measurable_trunc.aestronglyMeasurable M (.of_forall fun _ => abs_trunc_le p.le)

theorem integral_trunc : ∫ z, trunc M z ∂gaussianReal 0 1 = 0 := by
  have := integral_map (μ := gaussianReal 0 1) measurable_neg.aemeasurable (measurable_trunc (M := M)).aestronglyMeasurable
  erw [gaussianReal_map_neg] at this; simp only [neg_zero, trunc_neg, integral_neg] at this; linarith

theorem integral_sq_le (p : 0 < M) (w : κ → Bool) : MemLp (fun x => ∑ k, pm (w k) * (x k - trunc M (x k))) 2 (gauss κ) ∧
    ∫ x, (∑ k, pm (w k) * (x k - trunc M (x k))) ^ 2 ∂gauss κ ≤ Fintype.card κ * ((∫ z, z ^ 4 ∂gaussianReal 0 1) / M ^ 2) := by
  have i : MemLp (fun z => z) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have m k : MemLp (fun z => pm (w k) * (z - trunc M z)) 2 (gaussianReal 0 1) := (i.sub (memLp_trunc p)).const_mul _
  have m' k : MemLp (fun x => pm (w k) * (x k - trunc M (x k))) 2 (gauss κ) := (m k).comp_measurePreserving (measurePreserving_eval _ k)
  refine ⟨memLp_finsetSum _ fun k _ => m' k, ?_⟩
  rw [← variance_of_integral_eq_zero (by fun_prop), ← sum_fn, variance_sum_pi m, ← nsmul_eq_mul, ← integral_div]
  · refine sum_le_card_nsmul _ _ _ fun k _ => (variance_le_expectation_sq (by fun_prop)).trans (integral_mono (m k).integrable_sq (.div_const ?_ _) fun z => ?_)
    · simpa [Even.pow_abs (by decide : Even 4)] using (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow' (p := 4)
    · exact le_trans (by simp [pm, -ite_mul, mul_pow]) (sq_sub_trunc_le p)
  · rw [integral_finsetSum _ fun k _ => (m' k).integrable one_le_two]; refine sum_eq_zero fun k _ => ?_
    rw [integral_const_mul, integral_comp_eval (μ := fun _ : κ => gaussianReal 0 1) (f := fun z => z - trunc M z) (by fun_prop),
      integral_sub (i.integrable one_le_two) ((memLp_trunc p).integrable one_le_two), integral_trunc]; simp

variable [DecidableEq κ]

def chance (u : κ → ℝ) (σ : κ → Bool) : ℝ := ∏ k, (1 + pm (σ k) * u k) / 2

theorem sum_chance_mul (u : κ → ℝ) (l) : ∑ σ, chance u σ * pm (σ l) = u l := by
  have := Fintype.prod_sum fun k b => (1 + pm b * u k) / 2 * if k = l then pm b else 1
  simp only [prod_mul_distrib, prod_ite_eq', mem_univ, ite_true] at this
  refine this.symm.trans ((prod_eq_single_of_mem l (mem_univ l) fun k _ n => ?_).trans ?_) <;> simp [pm, *] <;> ring

theorem integral_chance (p : 0 < M) (σ : κ → Bool) : Integrable (fun x => chance (fun k => trunc M (x k) / M) σ) (gauss κ) ∧
    ∫ x, chance (fun k => trunc M (x k) / M) σ ∂gauss κ = (2 ^ Fintype.card κ)⁻¹ := by
  have i b := (((memLp_trunc p).integrable one_le_two).div_const M).const_mul (pm b)
  unfold chance
  refine ⟨Integrable.fintype_prod (f := fun k z => (1 + pm (σ k) * (trunc M z / M)) / 2) fun k => ((integrable_const 1).fun_add (i (σ k))).div_const 2, ?_⟩
  rw [integral_fintype_prod_eq_prod fun k z => (1 + pm (σ k) * (trunc M z / M)) / 2]
  simp [integral_div, integral_add (integrable_const 1) (i _), integral_const_mul, integral_trunc]

theorem measurePreserving_inl : MeasurePreserving (fun (x : κ ⊕ ν → ℝ) k => x (.inl k)) (gauss _) (gauss κ) :=
  (measurePreserving_fst (μ := gauss κ) (ν := gauss ν)).comp (measurePreserving_sumPiEquivProdPi fun _ : κ ⊕ ν => gaussianReal 0 1)

variable (Q : Maass.Partition K α) (X : K.Sub Unit)

def best (c : α → ℝ) : ℝ := ∑ a, c a * grade Q c X a

theorem sum_grade_le (p : 0 < M) {t : ℝ} (t0 : 0 < t) (w : α → κ → Bool) (c : α → ℝ) (z : κ → ℝ) : ∑ k, z k * ∑ a, pm (w a k) * grade Q c X a ≤
    M * (∑ σ, chance (fun k => trunc M (z k) / M) σ * best Q X fun a => dot σ (w a)) + ∑ a, rk (Q a) * (t + (∑ k, pm (w a k) * (z k - trunc M (z k))) ^ 2 / t) := by
  have mean := sum_chance_mul fun k => trunc M (z k) / M
  have pos σ : 0 ≤ chance (fun k => trunc M (z k) / M) σ := prod_nonneg fun k _ => by
    have : |trunc M (z k) / M| ≤ 1 := by rw [abs_div, abs_of_pos p, div_le_one p]; exact abs_trunc_le p.le
    cases σ k <;> simp [pm] <;> linarith [abs_le.1 this]
  generalize chance (fun k => trunc M (z k) / M) = f at *
  have split a : ∑ k, z k * pm (w a k) = M * ∑ σ, f σ * dot σ (w a) + ∑ k, pm (w a k) * (z k - trunc M (z k)) := by
    have e σ : f σ * dot σ (w a) = ∑ k, pm (w a k) * (f σ * pm (σ k)) := by simp only [dot_eq, mul_sum, mul_left_comm]
    simp only [e]; rw [sum_comm]; simp only [← mul_sum, mean]
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by field_simp; ring
  calc _ = M * ∑ σ, f σ * ∑ a, dot σ (w a) * grade Q c X a + ∑ a, grade Q c X a * ∑ k, pm (w a k) * (z k - trunc M (z k)) := by
        simp only [fun k g => mul_sum (univ : Finset α) g (z k), fun σ g => mul_sum (univ : Finset α) g (f σ)]
        rw [sum_comm, sum_comm (γ := κ → Bool), mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun a _ => ?_; simp only [← mul_assoc, ← sum_mul, split]; ring
    _ ≤ _ := by
      refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (sum_mul_grade_le Q (fun a => dot σ (w a)) c X) (pos σ)) p.le)
        (sum_le_sum fun a _ => mul_le_mul_of_nonneg (grade_le Q) ?_ (grade_nonneg Q) (by positivity))
      generalize ∑ k, pm (w a k) * (z k - trunc M (z k)) = r
      rw [← sub_le_iff_le_add', le_div_iff₀ t0]; nlinarith only [sq_nonneg (r - t)]

theorem sum_tilt_le (p : 0 < M) {t : ℝ} (t0 : 0 < t) {w : α → κ → Bool} {y : κ ⊕ ν → α → ℝ} (hy : ∀ k a, y (.inl k) a = pm (w a k)) :
    ∑ k, tilt Q y X (.inl k) ≤ M * (𝔼 σ, best Q X fun a => dot σ (w a)) + (t + Fintype.card κ * ((∫ z, z ^ 4 ∂gaussianReal 0 1) / M ^ 2) / t) := by
  have le {g : (κ → ℝ) → ℝ} (l : ∀ c z, ∑ k, z k * ∑ a, pm (w a k) * grade Q c X a ≤ g z) (i : Integrable g (gauss κ)) :
      ∑ k, tilt Q y X (.inl k) ≤ ∫ x, g x ∂gauss κ := by
    have mp := measurePreserving_inl (κ := κ) (ν := ν)
    have C k (_ : k ∈ univ) : Integrable (fun x => x (.inl k) * ∑ a, y (.inl k) a * grade Q (HardSubspace₂.Permutations.charge y x) X a) (gauss _) := by
      simp only [mul_sum, mul_left_comm _ (y _ _)]; exact integrable_finsetSum _ fun a _ => (integrable_graded ..).const_mul _
    simp only [tilt_eq]; rw [← integral_finsetSum _ C, ← mp.map_eq, integral_map mp.aemeasurable (i.1.mono_measure mp.map_eq.le)]
    refine integral_mono (integrable_finsetSum _ C) (mp.integrable_comp_of_integrable i) fun x => ?_
    simp only [hy]; exact l _ fun k => x (.inl k)
  choose fi fe using integral_chance (κ := κ) p
  have ri a := (integral_sq_le p (w a)).1.integrable_sq.div_const t
  have A σ (_ : σ ∈ univ) := (fi σ).mul_const (best Q X fun a => dot σ (w a))
  have B a (_ : a ∈ univ) := ((integrable_const t).fun_add (ri a)).const_mul (rk (Q a))
  refine (le (sum_grade_le Q X p t0 w) (((integrable_finsetSum _ A).const_mul M).fun_add (integrable_finsetSum _ B))).trans ?_
  rw [integral_add ((integrable_finsetSum _ A).const_mul M) (integrable_finsetSum _ B), integral_const_mul, integral_finsetSum _ A, integral_finsetSum _ B]
  refine add_le_add (by simp [integral_mul_const, fe, Fintype.expect_eq_sum_div_card, sum_div, inv_mul_eq_div]) ?_
  simp only [integral_const_mul]; refine Q.mean_le fun a _ => ?_
  rw [integral_add (integrable_const t) (ri a), integral_div]; exact add_le_add (by simp) (div_le_div_of_nonneg_right (integral_sq_le p (w a)).2 t0.le)

variable (K) in
theorem exists_best {c : ℝ} (c0 : 0 < c) : ∃ c' > 0, ∀ {α κ : Type} [Fintype α] [Fintype κ] [DecidableEq κ] [Nonempty κ] {Q : Maass.Partition K α} {X f}
    {w : α → κ → Bool}, (Pairwise fun a b => Fintype.card κ ≤ 16 * hammingDist (w a) (w b)) → c ≤ width (Q.map (β := Bool) f) X →
      c' * √(Fintype.card κ) ≤ 𝔼 σ, best Q X fun a => dot σ (w a) := by
  have := meanPos_pos
  obtain ⟨d, e, d0⟩ : ∃ d, d = c * meanPos / 57 ∧ 0 < d := ⟨_, rfl, by positivity⟩
  obtain ⟨M, p, m⟩ := ((eventually_gt_atTop (0 : ℝ)).and <|
    ((tendsto_pow_atTop two_ne_zero).const_div_atTop (∫ z, z ^ 4 ∂gaussianReal 0 1)).eventually_le_const (pow_pos d0 2)).exists
  refine ⟨d / M, by positivity, fun {α κ _ _ _ _ Q X f w} code wide => ?_⟩
  obtain ⟨y, hy, a⟩ := exists_gaussian Q w code f X
  obtain ⟨r, r0, s⟩ : ∃ r > (0 : ℝ), Fintype.card κ = r ^ 2 := ⟨_, by positivity, (Real.sq_sqrt (Nat.cast_nonneg _)).symm⟩
  have b := sum_tilt_le Q X p (mul_pos d0 r0) hy
  grw [m, s, show r ^ 2 * d ^ 2 / (d * r) = d * r by field_simp] at b
  rw [s, Real.sqrt_sq r0.le] at a ⊢; grw [← wide] at a
  rw [div_mul_eq_mul_div, div_le_iff₀' p]; subst e; linarith

end LanglandsGroupTheory.Hard
