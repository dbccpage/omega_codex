import Gln.GaussianModel.MaassForms.Variety.Cut.Family
import Gln.GaussianModel.MaassForms.Variety.Cut.PoissonTaylor
import Gln.GaussianModel.MaassForms.Variety.Order.Main
import Gln.GaussianModel.MaassForms.Variety.StableHull.Basic

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology Finset Real
open scoped Nat
noncomputable section
set_option linter.unusedSectionVars false

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X V C : ∀ n, Sys (Ω n)} {j : I → ℕ} {τ σ θ ε Λ : ℝ}

theorem IsCut.poisson (h : 𝓕.IsCut V j σ C X) (t : 𝓕.Timed V j τ) (m : ℕ) (e : 0 < ε) : ∀ᶠ n in 𝓕.𝒰, ∀ M : Sys (Ω n), M.Over (𝓕.const n) ⊤ →
    ∀ (p : ℕ → ℝ) (Λ P : ℝ), 0 ≤ P → (∀ r < m, p r ∈ Set.Icc 0 P) → exp (-τ) * ∑ r ∈ range m, τ ^ r / r ! * p r ≤ Λ →
      σ * ∑ r ∈ range m, τ ^ r / r ! * (C n * V n ^ r * M).hull (𝓕.const n) (p r) ≤ (X n * M).hull (𝓕.const n) Λ + ε * P := by
  obtain ⟨η, -, o, c⟩ := exists_slow_pos h.cut
  have A := Cut.tendsto_choose t.thin t.time
  have B (r) := (A r).mul (Cut.tendsto_pow_neg t.thin (Cut.tendsto_sub t.thin t.time r))
  have near {f : ℕ → I → ℝ} {g : ℕ → ℝ} (h : ∀ r, Tendsto (f r) 𝓕.𝒰 (𝓝 (g r))) : ∀ᶠ n in 𝓕.𝒰, ∀ (p : ℕ → ℝ) P, 0 ≤ P → (∀ r < m, p r ∈ Set.Icc 0 P) →
      |∑ r ∈ range m, f r n * p r - ∑ r ∈ range m, g r * p r| ≤ ε / 3 * P := by
    filter_upwards [(tendsto_finsetSum (range m) fun r _ => ((h r).sub_const (g r)).abs).eventually_le_const (u := ε / 3) (by simpa)] with n l p P z b
    grw [← sum_sub_distrib, abs_sum_le_sum_abs, ← l, sum_mul]
    exact sum_le_sum fun r i => by have b := b r (mem_range.1 i); grw [← sub_mul, abs_mul, abs_of_nonneg b.1, b.2]
  filter_upwards [c, h.over, t.over, near B, near fun r => h.share.mul (A r),
    ((Cut.tendsto_pow t.thin t.time).mul o).eventually_le_const (u := ε / 6) (by simpa)] with n c x v b a small M y p Λ P z mem l
  have q := Cut.poisson (P := P) (c.mul_right x.source y.source) (𝓕.term n).rich v.source (x.top.mul y).source (fun r => if r < m then p r else 0)
    fun r => by split; exacts [mem r ‹_›, by simpa]
  have trunc (f : ℕ → ℝ → ℝ) (z : ∀ r, f r 0 = 0) (w : ∀ r > j n, ∀ x, f r x = 0) :
      ∑ r ∈ range (j n + 1), f r (if r < m then p r else 0) = ∑ r ∈ range m, f r (p r) := by
    simp only [apply_ite, z, ← sum_filter]
    exact sum_subset (by grind) fun r _ _ => w _ (by grind) _
  rw [trunc (fun r x => (j n).choose r * (V n).rank ^ r * (C n * M * V n ^ r).hull (𝓕.const n) x) (by simp) (by simp +contextual [Nat.choose_eq_zero_of_lt]),
    trunc (fun r x => (j n).choose r * (V n).rank ^ r * (1 - (V n).rank) ^ (j n - r) * x) (by simp) (by simp +contextual [Nat.choose_eq_zero_of_lt]),
    ← div_le_iff₀' (x.top.mul y).pos, mul_div_right_comm, Sys.rank_mul, Sys.rank_mul, mul_div_mul_right _ _ y.pos.ne'] at q
  replace a := (abs_le.1 (a (fun r => (C n * V n ^ r * M).hull (𝓕.const n) (p r)) P z fun r i => ⟨Sys.hull_nonneg (mem r i).1,
    (Sys.hull_le (Sys.source_mem_mul (Sys.source_mem_mul c.isSub.source (v.pow r).source) y.source) (mem r i).1).trans (mem r i).2⟩)).1
  replace b := (abs_le.1 (b p P z mem)).2
  simp only [mul_assoc σ, mul_assoc ((C n).rank / _), ← mul_sum] at a
  simp only [mul_right_comm _ (exp (-τ)), ← sum_mul] at b
  simp only [mul_right_comm (C n) M] at q
  have := t.nonneg
  have := v.pos
  have := sub_nonneg.2 ((V n).rank_le_size.trans (V n).size_le_one)
  have l0 : 0 ≤ Λ := (mul_nonneg (exp_nonneg _) (sum_nonneg fun r i => mul_nonneg (by positivity) (mem r (mem_range.1 i)).1)).trans l
  have u := (Sys.hull_mono (Λ := ∑ r ∈ range m, (j n).choose r * (V n).rank ^ r * (1 - (V n).rank) ^ (j n - r) * p r)
    (sum_nonneg fun r i => mul_nonneg (by positivity) (mem r (mem_range.1 i)).1) (by linarith)).trans
      ((x.top.mul y).hull_le_add l0 (le_add_of_nonneg_right (b := ε / 3 * P) (by positivity)))
  linear_combination a + q + u + 2 * P * small

theorem IsCut.hullOver_le [DecidableEq ι] {p : ℕ → ℝ} (h : 𝓕.IsCut V j σ C X) (t : 𝓕.Timed V j τ) (s : Finset ι) (m : ℕ) (p0 : ∀ r < m, 0 ≤ p r)
    (l : exp (-τ) * ∑ r ∈ range m, τ ^ r / r ! * p r ≤ Λ) : σ * ∑ r ∈ range m, τ ^ r / r ! * 𝓕.hullOver s (C * V ^ r) (p r) ≤ 𝓕.hullOver s X Λ := by
  have := t.nonneg
  have p1 (r) (i : r ∈ range m) := p0 r (mem_range.1 i)
  have l0 : 0 ≤ Λ := (mul_nonneg (exp_nonneg _) (sum_nonneg fun r i => mul_nonneg (by positivity) (p1 r i))).trans l
  obtain rfl | s0 := h.nonneg.eq_or_lt
  · simpa using hullOver_nonneg h.over l0
  refine Degree.le_of_small (𝓕.hullOver s X Λ + · * ∑ r ∈ range m, p r) fun ε e => ?_
  have T {X Λ} (x : 𝓕.Over X) (l : 0 ≤ Λ) := tendsto_curry_hullOver s x (.of_forall fun _ => l) tendsto_const_nhds
  refine le_of_tendsto_of_tendsto ((tendsto_finsetSum _ fun r i => (T ((h.over_left s0).mul (t.over.pow r)) (p1 r i)).const_mul _).const_mul σ)
    ((T h.over l0).add_const _) (eventually_curry_iff.2 (.of_forall fun T => ?_))
  filter_upwards [h.poisson t m e, T.over] with n h o
  have u := T.unit_pos s n
  have := h _ o.top (p · * T.unit s n) (Λ * T.unit s n) ((∑ r ∈ range m, p r) * T.unit s n) (mul_nonneg (sum_nonneg p1) u.le)
    (fun r i => ⟨mul_nonneg (p0 r i) u.le, by grw [single_le_sum p1 (mem_range.2 i)]⟩) (by simp only [← mul_assoc, ← sum_mul]; gcongr)
  simp only [Pi.mul_apply, Pi.pow_apply, mul_comm (T.sys n), ← mul_div_assoc, ← sum_div]
  grw [this]
  field_simp; rfl

theorem IsCut.poisson_const (h : 𝓕.IsCut V j σ C X) (t : 𝓕.Timed V j τ) (m : ℕ) (ε) (e : 0 < ε) :
    ∀ᶠ n in 𝓕.𝒰, ∀ M : Sys (Ω n), M.Over (𝓕.const n) ⊤ → ∀ Λ, 0 ≤ Λ →
      σ * ∑ r ∈ range m, τ ^ r / r ! * (C n * V n ^ r * M).hull (𝓕.const n) Λ ≤ (X n * M).hull (𝓕.const n) Λ + ε * Λ :=
  (h.poisson t m e).mono fun _ h M y Λ l =>
    h M y (fun _ => Λ) Λ Λ l (by simp [l]) (by grw [← sum_mul, sum_le_exp_of_nonneg t.nonneg, ← mul_assoc, ← exp_add]; simp)

theorem IsCut.covers {m : ℕ} (h : 𝓕.IsCut V j σ C X) (t : 𝓕.Timed V j τ) (s : 0 < σ) (l : m < τ) (e : 1 - σ * exp τ + τ / (τ - m) ^ 2 < ε) :
    ∀ᶠ n in 𝓕.𝒰, Sys.Covers (𝓕.const n) ε (X n) (C n * V n ^ m) := by
  have := t.nonneg
  have d := sub_pos.2 l
  have o : σ * exp τ ≤ 1 := by grw [h.share_le t, ← exp_add]; simp
  obtain ⟨N, lt⟩ := (((Cut.hasSum_poly τ 1 0 (-1 / (τ - m) ^ 2) 0).tendsto_sum_nat.const_mul σ).eventually_const_lt (u := 1 - ε)
    (by linear_combination e + τ / (τ - m) ^ 2 * o)).exists
  filter_upwards [h.poisson_const t N _ (sub_pos.2 lt), h.over_left s, t.over] with n h c v M y Λ l0
  have w := (c.mul (v.pow m)).top.mul y
  have h0 := Sys.hull_nonneg (X := C n * V n ^ m * M) (k := 𝓕.const n) l0
  have q (r : ℕ) : (1 + 0 * (r - τ) + -1 / (τ - m) ^ 2 * (r - τ) ^ 2 + 0 * (r - τ) ^ 4) * (C n * V n ^ m * M).hull (𝓕.const n) Λ ≤
      (C n * V n ^ r * M).hull (𝓕.const n) Λ := by
    obtain i | i := le_total r m
    · have : 1 ≤ (τ - r) ^ 2 / (τ - m) ^ 2 := (one_le_div (by positivity)).2 (by gcongr)
      exact (mul_nonpos_of_nonpos_of_nonneg (by linear_combination this) h0).trans (Sys.hull_nonneg l0)
    · refine (mul_le_of_le_one_left h0 (by linear_combination div_nonneg (sq_nonneg (r - τ)) (sq_nonneg (τ - m)))).trans ?_
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le i
      rw [pow_add, ← mul_assoc, mul_right_comm _ (V n ^ r)]
      exact Sys.hull_le_mul (𝓕.term n).rich w.source (v.pow r) l0
  have a := h M y Λ l0
  have b := sum_le_sum (s := range N) fun r _ => mul_le_mul_of_nonneg_left (q r) (by positivity : 0 ≤ τ ^ r / r !)
  simp only [← mul_assoc (τ ^ _ / _), ← sum_mul] at b
  have f : σ * ∑ r ∈ range N, τ ^ r / r ! * (1 + 0 * (r - τ) + -1 / (τ - m) ^ 2 * (r - τ) ^ 2 + 0 * (r - τ) ^ 4) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left ((sum_le_sum fun r _ => ?_).trans (sum_le_exp_of_nonneg this N)) s.le).trans o
    exact mul_le_of_le_one_right (by positivity) (by linear_combination div_nonneg (sq_nonneg (r - τ)) (sq_nonneg (τ - m)))
  linear_combination a + σ * b + mul_nonneg (sub_nonneg.2 f) (sub_nonneg.2 (w.hull_le l0))

theorem HasCut.covers {m : ℕ} (h : 𝓕.HasCut V j ((1 - θ) * exp (-τ)) X) (t : 𝓕.Timed V j τ) (o : θ < 1) (l : m < τ) (e : θ + τ / (τ - m) ^ 2 < ε) :
    ∀ᶠ n in 𝓕.𝒰, Sys.Covers (𝓕.const n) ε (X n) (V n ^ m) := by
  obtain ⟨σ, C, le, h⟩ := h
  have s := (mul_pos (sub_pos.2 o) (exp_pos _)).trans_le le
  rw [exp_neg, mul_inv_le_iff₀ (exp_pos _)] at le
  filter_upwards [h.covers t s l (ε := ε) (by linarith), h.over_left s, t.over] with n h c v
  exact (h.trans (mul_comm (C n) _ ▸ Sys.covers_mul (𝓕.term n).rich (v.pow m) c)).mono (add_zero ε).le

theorem cls_le_of_poisson (t0 : 0 ≤ τ) (c : 𝓕.Rational C) (x : 𝓕.Rational X) (v : 𝓕.Rational V)
    (h : ∀ m, ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ∀ M : Sys (Ω n), M.Over (𝓕.const n) ⊤ → ∀ Λ, 0 ≤ Λ →
      exp (-τ) * ∑ r ∈ range m, τ ^ r / r ! * (C n * V n ^ r * M).hull (𝓕.const n) Λ ≤ (X n * M).hull (𝓕.const n) Λ + ε * Λ) :
    𝓕.cls C + τ • 𝓕.cls V ≤ 𝓕.cls X := by
  let p (r : ℕ) := exp (-τ) * (τ ^ r / r !)
  have p0 (r) : 0 ≤ p r := by positivity
  have a : HasSum p 1 := by simpa [← exp_add] using (Cut.hasSum_exp τ).mul_left (exp (-τ))
  have b : HasSum (fun r => p r * r) τ := by simpa [p, mul_assoc, mul_left_comm _ τ, ← exp_add] using (Cut.hasSum_falling τ 1).mul_left (exp (-τ))
  refine le_of_forall_le_add (𝓕.cls C + 𝓕.cls V) fun δ d => ?_
  obtain ⟨m, ma, mb⟩ := ((a.tendsto_sum_nat.eventually_const_le (sub_lt_self _ d)).and (b.tendsto_sum_nat.eventually_const_le (sub_lt_self _ d))).exists
  have : 𝓕.PositivePartCoversNegativePart (univ.disjSum (range m)) (Sum.elim ![1, ∑ r ∈ range m, p r - 1] (-p ·)) (Sum.elim ![X, 1] fun r : ℕ => C * V ^ r) := by
    refine ⟨by simp [sum_disjSum], fun ε e => ?_⟩
    obtain ⟨N, big, le⟩ := ((a.tendsto_sum_nat.eventually_const_le (sub_lt_self _ (half_pos e))).and (eventually_ge_atTop m)).exists
    filter_upwards [h N _ (half_pos e), c.over, v.over] with n h c v M y Λ l
    have one := sum_le_hasSum (range N) (fun r _ => p0 r) a
    have q := h M y Λ l
    have w := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 le) fun r _ _ =>
      mul_nonneg (p0 r) (sub_nonneg.2 (Sys.hull_le_mul (𝓕.term n).rich y.source (c.mul (v.pow r)) l))
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, mul_comm M] at w
    simp only [mul_sum, ← mul_assoc (exp _)] at q
    simp only [sum_disjSum, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.one_apply, one_mul, neg_mul,
      sum_neg_distrib, Pi.mul_apply, Pi.pow_apply]
    change ∑ r ∈ range N, p r * _ ≤ _ at q
    linear_combination q + w + mul_nonneg (sub_nonneg.2 one) (sub_nonneg.2 (y.hull_le l)) + Λ * big
  replace := this.nonneg (by simp [x, c.mul (v.pow _)])
  simp only [sum_disjSum, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, cls_one, neg_smul, sum_neg_distrib,
    cls_mul c (v.pow _), cls_pow v, smul_add, smul_smul, sum_add_distrib, ← sum_smul, neg_mul] at this
  rw [← sub_nonneg] at ma mb ⊢
  convert add_nonneg this (add_nonneg (smul_nonneg ma (Nef.cls (𝓕 := 𝓕) C).nonneg) (smul_nonneg mb (Nef.cls (𝓕 := 𝓕) V).nonneg)) using 1
  module

theorem IsCut.cls_le (h : 𝓕.IsCut V j (exp (-τ)) C X) (t : 𝓕.Timed V j τ) (x : 𝓕.Rational X) (v : 𝓕.Rational V) :
    𝓕.cls C + τ • 𝓕.cls V ≤ 𝓕.cls X := cls_le_of_poisson t.nonneg (h.rational (exp_pos _) x) x v (h.poisson_const t)

theorem HasCut.cls_le (h : 𝓕.HasCut V j (exp (-τ)) X) (t : 𝓕.Timed V j τ) (x : 𝓕.Rational X) (v : 𝓕.Rational V) : τ • 𝓕.cls V ≤ 𝓕.cls X :=
  let ⟨C, h⟩ := h.exact t; (le_add_of_nonneg_left (Nef.cls C).nonneg).trans (h.cls_le t x v)

end
end Maass.Varieties
