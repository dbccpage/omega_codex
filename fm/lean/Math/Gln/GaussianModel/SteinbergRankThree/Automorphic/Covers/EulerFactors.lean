import Gln.GaussianModel.SteinbergRankThree.Automorphic.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Covers.LocalFactors.Main
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Curve.SymmetricPowers
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.BoundaryResidues

noncomputable section

namespace SteinbergRankThree.Analysis.Covers

open NumberField Filter Topology Finset MeasureTheory Automorphic Automorphic.Local GaussianFoundations.HeckeCharacters₂
open ArithmeticFunction (vonMangoldt)

variable {F G : Type} [Field F] [NumberField F] [Group G] [TopologicalSpace G] {f : G → ℂ} {s : ℂ}

open Matrix in
theorem exists_roots (h : IsChar 3 f) (g : G) : ∃ α : Fin 3 → ℂ, (∀ i, ‖α i‖ = 1) ∧ ∀ k : ℕ, f (g ^ k) = ∑ i, α i ^ k := by
  obtain ⟨ρ, -, u, t⟩ := h
  simp only [← t, map_pow]
  replace u := u g
  generalize ρ g = A at u
  let m := (A.trace ^ 2 - (A ^ 2).trace) / 2
  have spec (z) : z ∈ spectrum ℂ A ↔ z ^ 3 - A.trace * z ^ 2 + m * z - A.det = 0 := by
    rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, eval_charpoly]
    refine Eq.congr_left ?_
    simp [m, sq, det_fin_three, trace_fin_three, mul_apply, Fin.sum_univ_three]; ring
  have cube : A ^ 3 = A.trace • A ^ 2 - m • A + A.det • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [m, pow_succ, det_fin_three, trace_fin_three, mul_apply, Fin.sum_univ_three] <;> ring
  obtain ⟨α, β, γ, e₁, e₂, e₃⟩ : ∃ α β γ, A.trace = α + β + γ ∧ m = α * β + α * γ + β * γ ∧ A.det = α * β * γ := by
    obtain ⟨z, k⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ A
    obtain ⟨r, e⟩ := IsAlgClosed.exists_eq_mul_self ((A.trace - z) ^ 2 - 4 * (m - z * (A.trace - z)))
    exact ⟨z, (A.trace - z + r) / 2, (A.trace - z - r) / 2, by ring, by linear_combination (-1 / 4) * e, by linear_combination -z / 4 * e - (spec z).1 k⟩
  refine ⟨![α, β, γ], fun i => ?_, fun k => ?_⟩
  · open scoped Matrix.Norms.L2Operator in
    refine spectrum.norm_eq_one_of_unitary u ((spec _).2 ?_)
    rw [e₁, e₂, e₃]; fin_cases i <;> simp <;> ring
  induction k using Nat.strong_induction_on with | _ k ih =>
  obtain _ | _ | _ | k := k
  · simp
  · simp [Fin.sum_univ_three, e₁]
  · simp only [m, e₁] at e₂; simp [Fin.sum_univ_three]; linear_combination -2 * e₂
  rw [pow_add A k 3, cube]
  simp only [mul_add, mul_sub, Matrix.mul_smul, ← pow_add, ← pow_succ]
  simp (disch := omega) [ih, e₁, e₂, e₃, Fin.sum_univ_three]; ring

theorem exists_traces [MeasurableSpace G] [OpensMeasurableSpace G] (W : Weil F G) {d : ℕ} (h : IsChar d f) : ∃ b : (G → ℂ) → Power F → ℂ,
    (∀ {χ}, IsChar 1 χ → ∀ x, ‖b χ x‖ ≤ d) ∧ (∀ {χ}, IsChar 1 χ → ∀ n : ℕ, vonMangoldt n * W.terms (f * χ) (Real.log n) = powerSum (b χ) n) ∧
      (∀ {χ ψ}, W.Matches χ ψ → ψ.Primitive → ∀ x : Power F, ¬x.1.asIdeal ∣ ψ.𝔪 → b χ x = b 1 x * values ψ x) ∧
        ∀ᶠ v in cofinite, ∀ {χ ψ}, W.Matches χ ψ → ψ.Primitive → ∀ k, b χ (v, k) = f (W.Fr v ^ (k : ℕ)) * values ψ (v, k) := by
  obtain ⟨m, sum, hecke, large⟩ := exists_measures W
  have prob x : IsProbabilityMeasure (m x) := by
    obtain ⟨φ, top, k, e⟩ := (unramified W).one_mem
    exact isProbabilityMeasure_iff_real.2 (by simpa [← e] using hecke _ _ k (φ.primitive_of_top top) x)
  obtain ⟨f, rfl⟩ := exists_bounded h
  refine ⟨fun χ x => ∫ g, f g * χ g ∂m x, fun k x => by simpa using norm_integral_le_of_norm_le_const (μ := m x) (.of_forall (h.mul k).norm_le),
    fun k n => ?_, fun {χ ψ} k p x n => ?_, ?_⟩
  · obtain ⟨χ, rfl⟩ := exists_bounded k
    exact (integral_slice W _).symm.trans (sum n (f * χ))
  · obtain ⟨χ, rfl⟩ := exists_bounded k.1
    have one := ψ.norm_eq _ x.1.ne_bot (isCoprime_place.2 n)
    simpa [mul_comm] using integral_mul_eq χ (hecke _ _ k p x) (by simp only [Complex.mul_conj']; simp [k.1.norm_eq, values, one]) f
  filter_upwards [large _ _ h, large _ _ (h.mul h.star)] with v e₁ e₂ χ ψ k p j
  rw [integral_mul_eq f (e₁ j) (e₂ j) χ, hecke _ _ k p]

theorem tsum_sym₃ {α : Fin 3 → ℂ} {z : ℂ} (h : ∀ i, ‖α i * z‖ < 1) :
    ∑' k, sym₃ α k * z ^ k = Complex.exp (∑' k : ℕ+, (∑ i, α i ^ (k : ℕ)) * z ^ (k : ℕ) / (k : ℕ)) := by
  have a := hasSum_sym (h 0) (h 1)
  have b := hasSum_geometric_of_norm_lt_one (h 2)
  have c := hasSum_sum (s := univ) fun i _ => Complex.hasSum_taylorSeries_neg_log (h i)
  simp only [← sum_div, mul_pow, ← sum_mul] at c
  have n (i) : 1 - α i * z ≠ 0 := sub_ne_zero.2 fun e => by simpa [← e] using h i
  have e := ((PNat.coe_injective.hasSum_iff fun k n => by
    obtain rfl : k = 0 := by_contra fun z => n ⟨⟨k, Nat.pos_of_ne_zero z⟩, rfl⟩
    simp).2 c).tsum_eq
  refine .trans ?_ (congrArg _ e.symm)
  simp only [Fin.sum_univ_three, Complex.exp_add, Complex.exp_neg, Complex.exp_log (n _)]
  rw [← a.tsum_eq, ← b.tsum_eq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm a.summable.norm b.summable.norm]
  refine tsum_congr fun k => (sum_mul ..).trans (sum_congr rfl fun j m => ?_)
  rw [← pow_mul_pow_sub z (mem_range_succ_iff.1 m)]; ring

theorem hasSum_roots {α : Place F → Fin 3 → ℂ} (le : ∀ v i, ‖α v i‖ ≤ 1) {ψ : Hecke F} (l : 1 < s.re) {y}
    (h : HasSum (fun x : Power F => (∑ i, α x.1 i ^ (x.2 : ℕ)) * values ψ x / (x.2 : ℕ) / (size x : ℂ) ^ s) y) :
    HasSum (fun 𝔫 => euler (fun v => sym₃ (α v)) 𝔫 * ψ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ s) (Complex.exp y) := by
  have one (v) : sym₃ (α v) 0 = 1 := by simp [sym₃]
  have two := moment_euler (F := F) (c := fun _ k => (k + 1 : ℕ)) (by simp) (fun _ k => by rw [Complex.norm_natCast, Nat.cast_succ]) (2 * 1)
  have m : Moment (euler fun v => sym₃ (α v)) 1 := (two.mul two).mono fun 𝔫 n => by
    rw [euler_eq one n, euler_eq (by simp) n, ← prod_mul_distrib, norm_prod, norm_prod]
    gcongr with v
    generalize multiplicity v.asIdeal 𝔫 = k
    rw [norm_mul, Complex.norm_natCast]
    refine (norm_sum_le_of_le (n := fun _ => (k + 1 : ℝ)) _ fun j m => ?_).trans (by simp [mul_add])
    grw [norm_mul, norm_sym_le_succ (le v 0) (le v 1), norm_pow, le, one_pow, mul_one, mem_range_succ_iff.1 m]
  convert ((m.twist ψ).summable le_rfl l).hasSum
  refine ((h.prod_fiberwise fun v => (h.summable.prod_factor v).hasSum).cexp.congr_fun fun v => ?_).unique (hasProd_twist one m ψ l)
  rw [Complex.cpow_neg]
  refine (tsum_sym₃ (z := ψ.term s v.asIdeal) fun i => by grw [norm_mul, le, one_mul]; exact ψ.norm_term_lt (one_pos.trans l) v).trans
    (congrArg Complex.exp (tsum_congr fun k => ?_))
  have := ψ.logTerm_eq (s := s) (v, k)
  rw [map_pow] at this
  rw [mul_div_assoc, ← this, GaussianFoundations.Statement.Hecke.logTerm, values]; ring

open scoped Classical

variable (S : Finset (Place F)) {b c : Power F → ℂ} {σ η : ℝ}

def part (b : Power F → ℂ) (s : ℂ) : ℂ := ∑' x : Power F, (if x.1 ∈ S then b x else 0) / (x.2 : ℕ) / (size x : ℂ) ^ s

def major (σ : ℝ) (x : Power F) : ℝ := (if x.1 ∈ S then 1 else 0) / (size x : ℝ) ^ σ

theorem summable_major (p : 0 < σ) : Summable (major S σ) := by
  refine (summable_prod_of_nonneg fun x => by unfold major; positivity).2 ⟨fun v => .mul_left (if v ∈ S then 1 else 0) ?_,
    summable_of_ne_finset_zero (s := S) (by simp +contextual [major])⟩
  refine ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (Nat.one_lt_cast.2 (one_lt_pnorm v)) p))).comp_injective
    PNat.coe_injective).congr fun k => ?_
  simp [size, Real.rpow_pow_comm]

variable {S}

theorem le_major (h : ∀ x : Power F, x.1 ∈ S → ‖b x‖ ≤ η * (x.2 : ℕ)) (x : Power F) :
    ‖(if x.1 ∈ S then b x else 0) / (x.2 : ℕ)‖ / (size x : ℝ) ^ σ ≤ η * major S σ x := by
  rw [major, ← mul_div_assoc]; gcongr
  split_ifs with m <;> simp
  exact (div_le_iff₀ (by simp)).2 (h x m)

theorem norm_part_le (h : ∀ x : Power F, x.1 ∈ S → ‖b x‖ ≤ η * (x.2 : ℕ)) (l : 1 / 4 ≤ s.re) :
    (Summable fun x : Power F => (if x.1 ∈ S then b x else 0) / (x.2 : ℕ) / (size x : ℂ) ^ s) ∧ ‖part S b s‖ ≤ η * ∑' x, major S (1 / 4) x :=
  have sum := (summable_major S (σ := 1 / 4) (by simp)).hasSum.mul_left η
  have le (x) := (norm_div_cpow (s := s) (by linarith) _ _).trans_le ((div_rpow_le (norm_nonneg _) (by simp) l _).trans (le_major h x))
  ⟨sum.summable.of_norm_bounded le, tsum_of_norm_bounded sum le⟩

theorem le_exponent (h : ∀ x, ‖b x‖ ≤ 3) (x : Power F) (_ : x.1 ∈ S) : ‖b x‖ ≤ 3 * (x.2 : ℕ) :=
  (h x).trans (le_mul_of_one_le_right (by simp) (Nat.one_le_cast.2 x.2.pos))

variable (S)

theorem differentiable_part (h : ∀ x, ‖b x‖ ≤ 3) (p : 0 < s.re) : DifferentiableAt ℂ (part S b) s :=
  (dirichlet_deriv (((summable_major S (half_pos p)).mul_left 3).of_nonneg_of_le (fun _ => by positivity) (le_major (le_exponent h)))
    (half_pos p) (half_lt_self p)).1.differentiableAt

theorem exists_part_le : ∃ C ≥ 0, ∀ {b}, (∀ x, ‖b x‖ ≤ 3) → ∀ s : ℂ, 1 / 2 ≤ s.re → ‖part S b s‖ ≤ C ∧ ‖deriv (part S b) s‖ ≤ 4 * C := by
  refine ⟨3 * ∑' x, major S (1 / 4) x, by unfold major; positivity, fun h s l => ⟨(norm_part_le (le_exponent h) (by linarith)).2, ?_⟩⟩
  have re {z} (m : z ∈ Metric.closedBall s (1 / 4)) : 1 / 4 ≤ z.re := by
    linarith [abs_le.1 ((Complex.abs_re_le_norm _).trans (mem_closedBall_iff_norm.1 m)), Complex.sub_re z s]
  exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (R := 1 / 4) (by simp)
    (DifferentiableOn.diffContOnCl_ball (fun z m => (differentiable_part S h (by linarith [re m])).differentiableWithinAt) le_rfl)
    fun z m => (norm_part_le (le_exponent h) (re (Metric.sphere_subset_closedBall m))).2).trans_eq (by ring)

theorem norm_pow_sub_pow {z w : ℂ} (a : ‖z‖ ≤ 1) (b : ‖w‖ ≤ 1) : ∀ k : ℕ, ‖z ^ k - w ^ k‖ ≤ ‖z - w‖ * k
  | 0 => by simp
  | k + 1 => by
    grw [show z ^ (k + 1) - w ^ (k + 1) = (z ^ k - w ^ k) * z + w ^ k * (z - w) by ring, norm_add_le, norm_mul, norm_mul, norm_pow_sub_pow a b k, norm_pow, a, b]
    simp [mul_add]

theorem part_near (p : 0 < η) : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ {b c : Power F → ℂ}, (∀ x, ‖b x‖ ≤ 3) → (∀ x, ‖c x‖ ≤ 3) →
    (∀ x : Power F, x.1 ∈ S → ‖b x - c x‖ ≤ 3 * δ * (x.2 : ℕ)) → ∀ s : ℂ, 1 / 4 ≤ s.re → ‖part S b s - part S c s‖ ≤ η := by
  filter_upwards [(Continuous.tendsto' (f := (3 * · * ∑' x, major S (1 / 4) x)) (by fun_prop) 0 0 (by simp)).eventually_le_const p] with δ small b c h k near s l
  refine le_trans (le_of_eq (congrArg _ ?_)) ((norm_part_le near l).2.trans small)
  rw [part, part, ← (norm_part_le (le_exponent h) l).1.tsum_sub (norm_part_le (le_exponent k) l).1]
  exact tsum_congr fun x => by split_ifs <;> ring

end SteinbergRankThree.Analysis.Covers
