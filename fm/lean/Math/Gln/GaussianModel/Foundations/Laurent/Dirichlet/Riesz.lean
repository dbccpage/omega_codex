import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.LabelProducts

noncomputable section
namespace GaussianFoundations.Laurent.Dirichlet
open Set Function Filter Topology MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] {u x y : ℝ}

theorem le_of_multiples (u : ℝ) (h : ∀ n : ℕ, n * x ≤ n * y + u) : x ≤ y := not_lt.1 fun l => by
  obtain ⟨n, k⟩ := exists_lt_nsmul (sub_pos.2 l) u
  rw [nsmul_eq_mul] at k; linarith [h n]

theorem exists_near_hom {A : Type*} [AddCommGroup A] (h : A → ℝ) (k : ∀ x y, |h (x + y) - h x - h y| ≤ u) : ∃ L : A →+ ℝ, ∀ x, |h x - L x| ≤ u := by
  let s (x) (n : ℕ) := h (2 ^ n • x) / 2 ^ n
  have add (x y n) : |s (x + y) n - s x n - s y n| ≤ u / 2 ^ n := by
    simp only [s, smul_add, ← sub_div, abs_div, abs_pow, abs_two]; gcongr; apply k
  have step (x n) : dist (s x n) (s x (n + 1)) ≤ u / 2 / 2 ^ n := by
    have : s x (n + 1) = s (x + x) n / 2 := by simp only [s, pow_succ, mul_smul, two_smul, div_div]
    have := add x x n
    rw [Real.dist_eq, div_right_comm]; generalize u / 2 ^ n = v at *; grind
  choose L l using fun x => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (step x))
  refine ⟨.mk' L fun x y => ?_, fun x => by simpa [s, Real.dist_eq] using dist_le_of_le_geometric_two_of_tendsto₀ (step x) (l x)⟩
  have := le_of_tendsto_of_tendsto' (((l _).sub (l x)).sub (l y)).abs ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop u) (add x y)
  grind

structure Central (ν : Measure G) : Prop extends IsProbabilityMeasure ν where
  conj (g : G) : ν.map (g * · * g⁻¹) = ν

theorem exists_central (h : C(G, ℝ) → G → ℝ)
    (add : ∀ (k f f' : C(G, ℝ)) x g y, (∀ g, k (x * g * y) = f (x * g * y) + f' g) → |h k (x * g * y) - h f (x * g * y) - h f' g| ≤ u)
    (low : ∀ (f : C(G, ℝ)) r, (∀ g, r ≤ f g) → r - u ≤ h f 1) : ∃ ν, Central ν ∧ ∀ f g, |h f g - ∫ x, f (x * g) ∂ν| ≤ 3 * u := by
  obtain ⟨L, near⟩ := exists_near_hom (u := u) (h · 1) fun f f' => by simpa using add (f + f') f f' 1 1 1
  have pos (f : C(G, ℝ)) (r) (l : ∀ g, r ≤ f g) : r ≤ L f := le_of_multiples (2 * u) fun n => by
    have := abs_le.1 (near (n • f)); rw [map_nsmul, nsmul_eq_mul n (L f)] at this
    linarith [low (n • f) (n * r) fun g => by simp; gcongr; apply l]
  have bound (f) : ‖L f‖ ≤ 1 * ‖f‖ := by
    have k (f : C(G, ℝ)) := pos f _ f.neg_norm_le_apply
    simpa [abs_le, k f] using k (-f)
  let Λ : CompactlySupportedContinuousMap G ℝ →ₚ[ℝ] ℝ := .mk₀
    ⟨⟨(L ·.1), fun f g => L.map_add f.1 g.1⟩, fun r f => map_real_smul L (AddMonoidHomClass.continuous_of_bound L 1 bound) r f.1⟩ fun f => pos f.1 0
  obtain ⟨ν, _, e⟩ : ∃ ν : Measure G, IsFiniteMeasure ν ∧ ∀ f : C(G, ℝ), L f = ∫ x, f x ∂ν :=
    ⟨RealRMK.rieszMeasure Λ, inferInstance, fun f => (RealRMK.integral_rieszMeasure Λ ⟨f, .of_compactSpace _⟩).symm⟩
  have move (f : C(G, ℝ)) (x y) : |h f (x * y) - ∫ g, f (x * g * y) ∂ν| ≤ 3 * u := by
    let f' : C(G, ℝ) := ⟨fun g => f (x * g * y), by fun_prop⟩
    have a := add f 0 f' x 1 y (by simp [f'])
    have b := add 0 0 0 1 (x * y) 1 (by simp)
    have := near f'
    simp only [mul_one, one_mul] at a b
    rw [show ∫ g, f (x * g * y) ∂ν = _ from (e f').symm]; clear * - a b this; grind
  refine ⟨ν, ⟨isProbabilityMeasure_iff_real.2 (le_antisymm ?_ ?_), fun g => ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩,
    fun f g => by simpa using move f 1 g⟩
  · simpa [e] using pos (-1) (-1)
  · simpa [e] using pos 1 1
  rw [integral_map (by fun_prop) f.continuous.aestronglyMeasurable]
  apply le_antisymm <;> refine le_of_multiples (6 * u) fun n => ?_
  all_goals
    have a := abs_le.1 (move ((n : ℝ) • f.1) g g⁻¹)
    have b := abs_le.1 (move ((n : ℝ) • f.1) 1 1)
    simp [integral_const_mul] at a b; linarith

end GaussianFoundations.Laurent.Dirichlet
