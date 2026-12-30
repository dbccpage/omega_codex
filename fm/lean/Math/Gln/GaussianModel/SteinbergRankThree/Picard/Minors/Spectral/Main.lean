import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Spectral.StepFunctions
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.InvariantMean

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Vertex Function Filter Topology MeasureTheory

variable [Datum] {ψ : G → ℝ} {t : ℝ}

structure IsEigenfunction (ψ : G → ℝ) (t : ℝ) (k : G → ℝ) : Prop where
  continuous : Continuous k
  bounded : ∃ C, ∀ u, |k u| ≤ C
  eq (u) : ∫ v, ψ v * k (u * v) = t * k u

structure Imitates (ψ : G → ℝ) (t : ℝ) (lim : (Γ → ℝ) → (Fin 2 → G) → ℝ) (c : ℕ → Set G →₀ ℝ) : Prop where
  small (n) : ∀ U ∈ (c n).support, IsOpen U ∧ IsCompact (closure U)
  kernel {φ} : IsLocal φ → TendstoUniformly (fun n g => (c n).sum fun U a => a * series (U.indicator 1) φ g) (lim φ) atTop
  value {k} : IsEigenfunction ψ t k → Tendsto (fun n => (c n).sum fun U a => a * ∫ u in U, k u) atTop (𝓝 (k 1))

open Spectral

theorem Spectral.exists_steps {f : ℕ → G → ℝ} (b : ∀ n, IsBump (f n)) {𝒮} (h : HasSmall 𝒮) {lim}
    (kernel : ∀ φ, IsLocal φ → TendstoUniformly (fun n => series (f n) φ) (lim φ) atTop) (value : ∀ k, IsEigenfunction ψ t k → ∀ n, ∫ u, f n u * k u = k 1) :
    ∃ c, Imitates ψ t lim c ∧ ∀ n, ↑(c n).support ⊆ 𝒮 := by
  have K := CompactExhaustion.choice (Matrix.SpecialLinearGroup (Fin 3) ℚ_[ℓ])
  choose C compact sub using fun n => exists_compact_superset (b n).2.isCompact
  choose N le using fun n => exists_abs_le (compact n) (K.isCompact n)
  choose δ pos tiny using fun n : ℕ => exists_pos_mul_lt (by positivity : (0 : ℝ) < 1 / (n + 1)) (max (N n : ℝ) (volume.real (C n)))
  choose c mem near using fun n => (b n).exists_step h (sub n) (pos n)
  have small (n U m) := And.intro (mem n U m).2.1 ((compact n).closure_of_subset (mem n U m).2.2)
  have inside (n) := support_step fun U m => (mem n U m).2.2
  have s (n) : support (f n - step (c n)) ⊆ C n :=
    (support_sub ..).trans (Set.union_subset ((subset_tsupport _).trans ((sub n).trans interior_subset)) (inside n))
  have slow (B : ℝ) {ε} (p : 0 < ε) : ∀ᶠ n : ℕ in atTop, 1 / (n + 1) * B < ε :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const B).eventually_lt_const ((zero_mul B).trans_lt p)
  refine ⟨c, ⟨small, fun {φ} l => Metric.tendstoUniformly_iff.2 fun ε p => ?_, fun {k} e => Metric.tendsto_nhds.2 fun ε p => ?_⟩, fun n U m => (mem n U m).1⟩
  · obtain ⟨B, q⟩ := l.bounded
    obtain ⟨S, d, i⟩ := l.exists_compact
    obtain ⟨m, j⟩ := K.exists_superset_of_isCompact d
    have := (abs_nonneg _).trans (q 1)
    filter_upwards [slow B (half_pos p), eventually_ge_atTop m, Metric.tendstoUniformly_iff.1 (kernel φ l) _ (half_pos p)] with n u v w g
    refine (dist_triangle ..).trans_lt ((add_lt_add (w g) (lt_of_le_of_lt ?_ u)).trans_eq (add_halves ε))
    have e := l.series_sub (b n).2 (.of_support_subset_isCompact (compact n) (inside n)) 1 g
    rw [one_smul, one_mul] at e
    have := pos n
    grw [series_step (small n) l, Real.dist_eq, ← e, le n (s n) (fun _ m => K.subset v (j (i m))) (near n) q, ← tiny n, ← le_max_left]
  obtain ⟨B, q⟩ := e.bounded
  have := (abs_nonneg _).trans (q 1)
  refine (slow B p).mono fun n => lt_of_le_of_lt ?_
  have := pos n
  obtain ⟨i, eq⟩ := integral_step (small n) e.continuous
  rw [eq, ← value k e n, dist_eq_norm', ← integral_sub ((b n).integrable e.continuous) i]
  simp only [← sub_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := C n) fun u o => by exact mul_eq_zero_of_left (support_subset_iff'.1 (s n) u o) _]
  refine (norm_setIntegral_le_of_norm_le_const (compact n).measure_lt_top fun u _ => norm_mul_le_of_le (near n u) (q u)).trans ?_
  grw [← tiny n, ← le_max_right, mul_comm, mul_assoc]

theorem exists_imitates (c : Continuous ψ) (s : HasCompactSupport ψ) (symm : ∀ u, ψ u⁻¹ = ψ u) (n : t ≠ 0) : ∃ lim : (Γ → ℝ) → (Fin 2 → G) → ℝ,
    (∀ φ, IsLocal φ → ∃ (N : ℕ) (a b : Fin N → G → ℝ), ∀ g, lim φ g = ∑ j, a j (g 0) * b j (g 1)) ∧
      ∀ 𝒮, HasSmall 𝒮 → ∃ c, Imitates ψ t lim c ∧ ∀ n, ↑(c n).support ⊆ 𝒮 := by
  have b : IsBump ψ := ⟨c, s⟩
  have h : Wild.IsEven ψ := ⟨c.measurable, b.bounded, s, symm⟩
  replace b := b.smul t⁻¹
  have (φ) (l : IsLocal φ) : ∃ F, TendstoUniformly (fun n => series (approx ψ t n (t⁻¹ • ψ)) φ) F atTop ∧
      ∃ (N : ℕ) (a b : Fin N → G → ℝ), ∀ g, F g = ∑ j, a j (g 0) * b j (g 1) :=
    have ⟨N, x, y, k⟩ := b.exists_limit h n l
    ⟨_, k, N, x, y, fun _ => rfl⟩
  choose! lim kernel rank using this
  refine ⟨lim, rank, fun 𝒮 small => exists_steps (b.approx h t) small kernel fun k e m => (b.integral_approx h e.1 e.2.choose_spec e.3 m).2.trans ?_⟩
  simpa [mul_assoc, integral_const_mul, inv_mul_eq_iff_eq_mul₀ n] using e.eq 1

end SteinbergRankThree.Picard.Minors
