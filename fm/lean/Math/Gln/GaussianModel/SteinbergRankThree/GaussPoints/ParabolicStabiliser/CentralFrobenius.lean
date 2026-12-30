import Gln.GaussianModel.SteinbergRankThree.GaussPoints.ParabolicStabiliser.RegularTests
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.ParabolicStabiliser.OrdinaryReductions
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.ParabolicStabiliser.Cells
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Cells.Embeddings

noncomputable section
namespace SteinbergRankThree.Gauss.Parabolic
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge Fibre
open scoped ENNReal NNReal

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {x : Place W σ} {𝓢 : Setting 𝓜 x}
  {y : CMPoint}

variable (x) in
def contraction : x.pairs := shift x (slopeAt x.s) * (x.frobPair ^ 3)⁻¹

variable (x) in
def thickness (n : ℕ) : ℝ≥0 := ((x.p : ℝ≥0) ^ (3 * n))⁻¹

theorem thickness_pos (n) : 0 < thickness x n := inv_pos.2 (pow_pos (Nat.cast_pos.2 x.prime.out.pos) _)

theorem thickness_le {i n} (l : i ≤ n) : (thickness x n : ℝ) ≤ (2 ^ i * 2 ^ i)⁻¹ := by
  rw [thickness, ← pow_add]; push_cast
  exact inv_anti₀ (by positivity) (mod_cast (Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.pow_le_pow_left x.prime.out.two_le _))

variable (x) in
theorem tendsto_thickness : Tendsto (fun n => (thickness x n : ℝ)) atTop (𝓝 0) :=
  have t := tendsto_pow_atTop_atTop_of_one_lt (α := ℝ) one_lt_two
  squeeze_zero (fun _ => NNReal.coe_nonneg _) (fun _ => thickness_le le_rfl) (t.atTop_mul_atTop₀ t).inv_tendsto_atTop

theorem sq_thickness (n) : (x.p : ℝ) ^ (6 * n) * thickness x n ^ 2 = 1 := by
  simp [thickness, ← pow_mul, mul_right_comm 3 n, x.prime.out.ne_zero]

theorem contraction_central (n : ℕ) (h) : Commute (contraction x ^ n).1.2 h := by
  have e : (Separation.slope x.p).toGL = Units.map (algebraMap ℚ_[x.p] (M3 _)).toMonoidHom x.ϖ⁻¹ * firstGL (x.ϖ ^ 3) := Units.ext <| by
    have := prime_ne (p := x.p)
    change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> simp [x.ϖ_eq]; field_simp
  have : (contraction x).1.2 = x.s.gl ((Separation.slope x.p).toGL * (firstGL (x.ϖ ^ 3))⁻¹) := by
    rw [map_mul, map_inv, map_pow, map_pow, contraction, ← pow_one (slopeAt x.s), slopeAt_pow, pow_one]; rfl
  refine Commute.pow_left (a := (contraction x).1.2) ?_ n
  rw [this, e, mul_inv_cancel_right]; exact (x.s.commute_gl (Units.ext (Algebra.commutes ..).symm)).symm

theorem commute_contraction (g : G) : Commute (contraction x) (shift x g) :=
  Subtype.ext (Prod.ext (Commute.one_right _) (pow_one (contraction x) ▸ contraction_central 1 g.1 :))

theorem contraction_mul (n : ℕ) : contraction x ^ n * x.frobPair ^ (3 * n) = shift x (slopeAt x.s ^ n) := by
  have e : x.frobPair ^ 3 = (contraction x)⁻¹ * shift x (slopeAt x.s) := by simp [contraction]
  rw [pow_mul, e, (commute_contraction _).inv_left.mul_pow, inv_pow, mul_inv_cancel_left, map_pow]

theorem exp_frobPair (n : ℕ) : Z.exp (x.frobPair ^ n).1.1 = x.p ^ n := by induction n <;> simp_all [pow_succ, x.exp_θ]

theorem exp_contraction (n : ℕ) : Z.exp (contraction x ^ n).1.1 = thickness x n := by
  have := (Z.exp_mul ..).symm.trans ((congrArg (Z.exp ·.1.1) (contraction_mul (x := x) n)).trans Z.exp_one)
  rw [eq_inv_of_mul_eq_one_left this, exp_frobPair]; simp [thickness]

theorem Follows.act {Γ : Cell 𝓢.F} {A ε} (h : Follows 𝓢.V.const Γ A ε) (φ) : Follows 𝓢.V.const (Γ.map (𝓢.act φ)) (𝓢.act φ A) ε :=
  h.map (𝓢.carries φ).const fun m => ⟨(𝓢.carries φ⁻¹).const m, by rw [← 𝓢.act.mul_apply, inv_mul_cancel, 𝓢.act.one_apply]⟩

theorem moves_pow (o : y.Ordinary x.𝒟.emb x.s) (n : ℕ) : W.Moves (x.frobPair ^ n).1 y y := zpow_natCast x.frobPair n ▸ Place.moves o n

theorem share_slope (o : y.Ordinary x.𝒟.emb x.s) (n : ℕ) : share 𝓢 (G.toGt (slopeAt x.s ^ n) • y) = contraction x ^ n • share 𝓢 y := by
  rw [share_smul, ← shift_smul, ← contraction_mul, mul_smul, share_moves (moves_pow o _)]

variable (𝓢) in
def Zeros (O : Set G) (A : 𝓢.F.Sub Unit) (δ : ℝ) : Prop := ∃ (a₀ : Letters 𝓢.F) (C : ℝ), a₀.Finite 𝓢.V ∧ ∀ V ∈ 𝓝 (1 : G), ∃ c > 0, ∀ᶠ n in atTop,
  ∀ Y ⊆ periodic x.s x.𝒟.emb O n, ∀ r, Many V r Y → ∃ t : Finset CMPoint, ↑t ⊆ Y ∧ c * r ≤ t.card ∧
    (∃ a b : Letters 𝓢.F, Degree 𝓢.v a C ∧ b.Finite 𝓢.V ∧ 𝓢.B.Isolated a b t fun y => thickness x n • (·.ord δ A ((𝓢.cm y).x A))) ∧
      ∃ a b : Letters 𝓢.F, Degree 𝓢.v a (thickness x n * C) ∧ b.Finite 𝓢.V ∧
        𝓢.B.Isolated (a₀ + a) b t fun y w => w.ord δ (𝓢.act (contraction x ^ n) A) ((𝓢.cm y).x (𝓢.act (contraction x ^ n) A))

end SteinbergRankThree.Gauss.Parabolic
