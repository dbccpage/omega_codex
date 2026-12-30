import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HoweMoore.SmallCoefficient
import Mathlib.Probability.Moments.Variance

noncomputable section

namespace SteinbergForms.Howe

open Filter Topology MeasureTheory ProbabilityTheory IsLattice Finset
open Matrix.SpecialLinearGroup (transvection)
open SteinbergRankThree.Howe (Bdd)
open scoped MatrixGroups

theorem bdd_indicator {X : Type*} [MeasurableSpace X] {Z : Set X} (h : MeasurableSet Z) : Bdd 1 (Z.indicator 1) :=
  ⟨measurable_one.indicator h, fun x => (norm_indicator_le_norm_self (1 : X → ℝ) x).trans_eq norm_one⟩

theorem periodic_indicator {Λ X : Type*} [Group Λ] [Group X] {d : Λ →* X} {Z : Set X} (p : Periodic d (· ∈ Z)) : Periodic d (Z.indicator (1 : X → ℝ)) :=
  fun γ x => Set.indicator_const_eq_indicator_const (p γ x).to_iff

theorem exists_lt_sum {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {c : ℝ} (pos : 0 < c) (R : ℝ) :
    ∃ N : ℕ, ∃ ε > 0, ∀ (f : ℕ → X → ℝ) (a : ℝ) Z, (∀ t, Bdd 1 (f t)) → (∀ t, ∫ x, f t x ∂μ = a) → c ≤ a → c ≤ μ.real Z →
    (∀ t < N, ∀ s < N, t ≠ s → ∫ x, f t x * f s x ∂μ - a * a ≤ ε) → ∃ x ∈ Z, R < ∑ t ∈ range N, f t x := by
  have big {a : ℝ} (h : 0 < a) b := (tendsto_natCast_atTop_atTop.atTop_mul_const h).eventually_gt_atTop b
  obtain ⟨N, p, q, r⟩ := ((big one_pos 0).and ((big pos (2 * R)).and (big (pow_pos pos 3) 8))).exists
  rw [mul_one] at p
  refine ⟨N, _, inv_pos.2 p, fun f a Z b e ha hZ h => ?_⟩
  by_contra! no
  have v : variance (fun x => ∑ t ∈ range N, f t x) μ ≤ N * 2 := by
    rw [variance_fun_sum' fun t _ => (b t).memLp 2]
    refine (sum_le_card_nsmul _ _ 2 fun t k => ?_).trans (by simp)
    refine (sum_le_sum (g := fun s => (N : ℝ)⁻¹ + if t = s then 1 else 0) fun s l => ?_).trans (by simp [sum_add_distrib, k, p.ne', one_add_one_eq_two])
    rw [covariance_eq_sub ((b t).memLp 2) ((b s).memLp 2), e, e]
    split_ifs with ne
    · have := norm_integral_le_of_norm_le_const (f := f t * f s) (ae_of_all μ fun x => norm_mul_le_of_le ((b t).le x) ((b s).le x))
      rw [probReal_univ] at this
      linarith [(le_abs_self _).trans this, inv_pos.2 p, mul_self_nonneg a]
    · simpa only [add_zero, Pi.mul_apply] using h t (mem_range.1 k) s (mem_range.1 l) ne
  have := meas_ge_le_variance_div_sq (memLp_finsetSum (range N) fun t _ => (b t).memLp (μ := μ) 2) (c := N * c / 2) (by positivity)
  rw [integral_finsetSum _ fun t _ => (b t).integrable] at this
  replace := hZ.trans <| ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg ..) (sq_nonneg _)) <| this.trans' <| measure_mono fun x m => by
    simp only [e, sum_const, card_range, nsmul_eq_mul, Set.mem_ofPred, le_abs]
    exact .inr (by nlinarith [no x m])
  rw [le_div_iff₀ (by positivity)] at this
  nlinarith

variable [Base] {p : ℕ} [Fact p.Prime]

abbrev ofInt : SL(n, ℤ_[p]) →* SL(n, ℚ_[p]) := Matrix.SpecialLinearGroup.map PadicInt.Coe.ringHom

theorem ofInt_shear (i) (r : Fin n → ℤ_[p]) : ofInt (shear i r) = shear i fun j => (r j : ℚ_[p]) := by
  ext a b
  simp [shear_apply, apply_ite PadicInt.Coe.ringHom]; rfl

variable (p) in
def moment (t : ℕ) : SL(n, ℚ_[p]) := shear 0 fun j => -(t ^ j.1 / p)

theorem exists_moment_eq (t s : ℕ) : ∃ k, (moment p s)⁻¹ * moment p t = (ofInt k)⁻¹ * transvection zero_ne_one ((s - t) / p : ℚ_[p]) * ofInt k := by
  refine ⟨shear 1 fun j => ∑ i ∈ range j, s ^ i * t ^ (j.1 - 1 - i), ?_⟩
  refine Subtype.ext (.trans ?_ (by simpa only [inv_inv] using (conj_transvection (ofInt (p := p) (shear 1 fun j => ∑ i ∈ range j, s ^ i * t ^ (j.1 - 1 - i)))⁻¹ zero_ne_one ((s - t) / p)).symm))
  simp only [moment, ofInt_shear, ← shear_neg, ← shear_add]
  ext a b
  have := geom_sum₂_mul (s : ℚ_[p]) t b
  have one : (1 : Fin n).1 = 1 := Nat.mod_eq_of_lt (lt_of_lt_of_le (by decide) three_le_n)
  rw [shear_row (i := 1) (by simp only [one]; simp)]
  simp [shear_apply, Matrix.vecMulVec_apply, Matrix.one_apply, PadicInt.coe_sum]
  obtain rfl | h := eq_or_ne a 0
  · obtain rfl | h := eq_or_ne 0 b
    · simp
    · simp only [h, ite_true, ite_false]; linear_combination -this / p
  · simp [h]

variable {B X : Type} [DivisionRing B] [Algebra F B] [Cyclic B] [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [MeasureSpace X] [BorelSpace X]
  [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [(volume : Measure X).IsHaarMeasure] [(volume : Measure X).IsMulRightInvariant]

theorem exists_moments (d : Gamma B →* X) [IsArith d] {c : ℝ} (pos : 0 < c) : ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (P : DirectFactor X SL(n, ℚ_[p])) Z Z',
    (∀ a < N, ∀ b < N, a ≠ b → ‖(a - b : ℚ_[p])‖ = 1) → MeasurableSet Z → Periodic d (· ∈ Z) → (∀ k, ∀ x ∈ Z, x * P.incl (ofInt k) ∈ Z) →
    c ≤ (prob d).real Z → c ≤ (prob d).real Z' → ∃ x ∈ Z', ∃ t : Fin n ↪ ℕ, ∀ i, t i < N ∧ x * P.incl (moment p (t i)) ∈ Z := by
  classical
  obtain ⟨N, ε, e, h⟩ := exists_lt_sum (prob d) pos n
  obtain ⟨N', big⟩ := exists_lt_nsmul (pow_pos e 2) 64
  refine ⟨max N N', fun p _ P Z Z' unit meas per inv hZ hZ' => ?_⟩
  have b := bdd_indicator meas
  have q := periodic_indicator per
  let φ g : ℝ := ∫ x, Z.indicator 1 (x * P.incl g) * Z.indicator 1 x ∂prob d
  have pair g g' : ∫ x, Z.indicator 1 (x * P.incl g) * Z.indicator 1 (x * P.incl g') ∂prob d = φ (g'⁻¹ * g) := by
    refine .trans ?_ (Periodic.integral_mul_right (fun γ x => by simp only [mul_assoc, q γ]) (P.incl g'))
    simp [mul_assoc]
  have conj k g : φ ((ofInt k)⁻¹ * g * ofInt k) = φ g := by
    have (x : X) : Z.indicator 1 (x * P.incl (ofInt k)) = Z.indicator (1 : X → ℝ) x :=
      Set.indicator_const_eq_indicator_const ⟨fun h => by simpa using inv k⁻¹ _ h, inv k x⟩
    rw [mul_assoc, ← pair]; simp only [map_mul, ← mul_assoc, this, φ]
  obtain ⟨x, mem, lt⟩ := h (fun t x => Z.indicator 1 (x * P.incl (moment p t))) _ Z' (fun _ => b.comp (measurable_mul_const _))
    (fun _ => q.integral_mul_right _) (by rwa [integral_indicator_one meas]) hZ' fun t ht s hs ne => by
      obtain ⟨k, eq⟩ := exists_moment_eq (p := p) t s
      obtain ⟨u, -, le⟩ := P.exists_independent d zero_ne_one (r := (s - t) / p)
        (by simpa [unit s (by omega) t (by omega) ne.symm] using (Fact.out : p.Prime).one_lt) e.le (N := N') (by simpa using big)
        (fun a _ b _ => unit a (by omega) b (by omega)) q b b
      have : transvection (zero_ne_one (α := Fin n)).symm (u : ℚ_[p]) = ofInt (transvection one_ne_zero u) := by
        ext a b; simp [Matrix.SpecialLinearGroup.transvection_coe, Matrix.one_apply, Matrix.single_apply, apply_ite PadicInt.Coe.ringHom]
      rw [pair, eq, conj, ← conj (transvection one_ne_zero u), ← this]
      exact (le_abs_self _).trans le
  simp only [Set.indicator_apply, Pi.one_apply, sum_boole, Nat.cast_lt] at lt
  exact ⟨x, mem, (orderEmbOfCardLe _ lt.le).toEmbedding, fun i => (mem_filter.1 (orderEmbOfCardLe_mem _ lt.le i)).imp_left fun h => lt_max_of_lt_left (mem_range.1 h)⟩

end SteinbergForms.Howe
