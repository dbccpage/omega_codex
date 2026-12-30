import Gln.GaussianModel.RankTwo.Foundations.Cuts.HighPowers
import Gln.GaussianModel.RankTwo.Foundations.Cuts.NewtonInequality

namespace RankTwoForms.Heights.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Samp Filter Topology Real

variable {K : Lin} [Tensor K] {P : Type} {w : Weight P} {X Y Z V : Samp K P} {x b c ε η : ℝ}

variable (K P) in
structure Pad where
  sys : Samp K P
  (rank unit : ℝ)
  rank_pos : 0 < rank
  unit_pos : 0 < unit

def Pad.Fills (N : Pad K P) (w : Weight P) (X : Samp K P) (x d ε : ℝ) : Prop :=
  (1 - ε) * (d * N.unit) * (N.rank * x) ≤ (N.sys * X).hull w (d * N.unit)

variable (K w) in
structure Curve where
  Has (X : Samp K P) (x b : ℝ) : Prop
  one : Has 1 1 0
  mul {X Y : Samp K P} {x y b c : ℝ} : Has X x b → Has Y y c → Has (X * Y) (x * y) (b + c)
  pos {X : Samp K P} {x b : ℝ} : Has X x b → 0 < x
  rank {X : Samp K P} {x b : ℝ} : Has X x b → X.HasRank w x
  irreducible {X Y : Samp K P} {x b : ℝ} : Has X x b → Y.IsSub X → ∃ y, Y.HasRank w y
  frames : ℝ → Filter (Pad K P)
  neBot {b : ℝ} : 0 < b → (frames b).NeBot
  has_frame {b c : ℝ} : 0 < b → b < c → ∀ᶠ N in frames b, Has N.sys N.rank c
  upper {X : Samp K P} {x b c : ℝ} : Has X x c → 0 < b → ∀ d > b + c, ∀ Λ ≥ 0, ∀ᶠ N in frames b, (N.sys * X).hull w (Λ * N.unit) ≤ d * N.unit * (N.rank * x)
  blocks : Filter (Pad K P)
  [blocks_neBot : blocks.NeBot]
  block {ε : ℝ} : 0 < ε → ∀ᶠ V in blocks, Has V.sys V.rank V.unit ∧ V.sys.size = 1 ∧ V.unit * V.rank ≤ ε
  tendsto : Tendsto Pad.unit blocks atTop
  fills {b ε : ℝ} : 0 < b → 0 < ε → ∀ᶠ V in blocks, ∀ᶠ N in frames b, N.Fills w V.sys V.rank V.unit ε
  knife {b c ε : ℝ} : 0 < b → b < c → 0 < ε → ∀ᶠ V in blocks, ∃ R r, Has R r c ∧ R.HasCut w V.sys (b / (V.unit * V.rank)) r ε

namespace Curve
variable (𝒞 : Curve K w)

attribute [instance] blocks_neBot

theorem pow (h : 𝒞.Has X x b) (m : ℕ) : 𝒞.Has (X ^ m) (x ^ m) (m * b) := by
  induction m with
  | zero => simpa using 𝒞.one
  | succ m ih => simpa [pow_succ, add_mul] using 𝒞.mul ih h

variable [Complete K] [IsRich K] [w.IsMean]

theorem tendsto_width (h : 𝒞.Has X x b) {n G τ s} (m : MeanWidth w V τ n η G Y) (p : Y.IsPart X s) : ∃ c, Tendsto G w.ae (𝓝 c) := by
  induction m generalizing s with
  | zero => exact ⟨_, tendsto_const_nhds⟩
  | succ c _ ih =>
    obtain ⟨⟨g, t⟩, L, i, -, e⟩ := And.intro (ih (c.isPart.trans p)) p.exists_isSub
    obtain ⟨y, r⟩ := 𝒞.irreducible h i
    rw [e]; exact ⟨_, (((hasRank_iff_tendsto.1 r).const_mul s).const_mul τ).add (t.div_const _)⟩

theorem multLE (h : 𝒞.Has Z x c) (b0 : 0 < b) (e : 0 < ε) (n : 0 < η) : ∀ᶠ V in 𝒞.blocks, ∀ᶠ N in 𝒞.frames b,
    (N.sys * Z * V.sys).MultLE w ((1 + ε) * V.unit * N.unit) (η * (N.rank * x) * V.rank) := by
  filter_upwards [𝒞.block e, 𝒞.fills b0 (ε := ε * η / 2) (by positivity), (𝒞.tendsto.const_mul_atTop (r := ε * η / 2) (by positivity)).eventually_gt_atTop (b + c)]
    with V ⟨v, _⟩ fills big
  have := V.unit_pos
  filter_upwards [fills, 𝒞.upper (𝒞.mul h v) b0 ((1 + ε * η / 2) * V.unit) (by linarith) ((1 + ε) * V.unit) (by positivity)] with N (lo : _ ≤ _) hi
  have := N.unit_pos; have := 𝒞.pos h
  have a := (𝒞.rank h).ge.mul_hull_le (N.sys * V.sys) (Λ := V.unit * N.unit)
  rw [mul_left_comm] at a; rw [mul_assoc N.sys]
  exact multLE_of_hull (Λ := V.unit * N.unit) (by linear_combination hi + a + x * lo) (by linear_combination V.unit * N.unit * e)

theorem eventually_hasCut (e : 0 < ε) (e1 : ε < 1 / 4) : ∀ᶠ k : ℕ in atTop, ∀ (𝒞 : Curve K w) {Z q b c}, 𝒞.Has Z q c → 0 < b →
    (∀ᶠ N in 𝒞.frames b, N.Fills w Z q 1 ε) → ∀ᶠ V in 𝒞.blocks, ∃ S y, 𝒞.Has S y (k * (b + ε + 2 * ε)) ∧
      (S * Z ^ k).HasCut w V.sys ((1 - 5 * ε) * k / (V.unit * V.rank)) (y * q ^ k) ε := by
  obtain ⟨n, many⟩ := exists_nat_ge (1 / ε ^ 2)
  have n0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) many
  have e4 : 0 < 1 - 4 * ε := by linarith
  rw [div_le_iff₀ (by positivity)] at many
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (exp_nonneg (-(ε ^ 2 * (1 - 4 * ε) / (4 * (n * ε)))))
    (exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity)))).eventually_le_const (half_pos e)] with k small 𝒞 Z q b c z b0 fills
  obtain ⟨η, η0, eη⟩ : ∃ η > 0, (3 * n + 5) ^ k * η = ε / 2 := ⟨ε / 2 / (3 * n + 5) ^ k, by positivity, by field_simp⟩
  filter_upwards [𝒞.multLE z b0 e η0, 𝒞.block (mul_pos e e), 𝒞.knife e (lt_two_mul_self e) η0] with V mult ⟨v, size, thin⟩ ⟨R, r, has, cut⟩
  have := 𝒞.neBot b0
  obtain ⟨N, mult, (lo : _ ≤ _), frame⟩ := (mult.and (fills.and (𝒞.has_frame b0 (lt_add_of_pos_right b e)))).exists
  obtain ⟨⟨N, x, u, x0, u0⟩, V, v', B, v0, B0⟩ := N, V
  dsimp only at *
  have nz := 𝒞.mul frame z; have q0 := 𝒞.pos z
  have mean : w V.rank = v' := by simp [(𝒞.rank v).mean_eq]
  obtain ⟨G, width, le⟩ := mult.exists_meanWidth (𝒞.rank v).le (ε / (B * v')) (1 * u) n (p := by simp [size])
  obtain ⟨g, lim⟩ := 𝒞.tendsto_width nz width (.refl _)
  have bdd := width.bdd
  rw [w.eq_of_tendsto lim, size] at le
  have wide : x * q * ((1 - 4 * ε) / (B * v')) ≤ g := by
    grw [← lo] at le
    rw [Weight.IsMean.mass_eq, one_mul g, ← div_le_iff₀' (by positivity)] at le
    refine le_trans ?_ le
    field_simp
    linear_combination (1 - 4 * ε) * (many + n * (1 + ε) * thin) + (by positivity : 0 ≤ n * (11 * ε ^ 3 + 4 * ε ^ 4))
  have := (mean ▸ width : MeanWidth w V (ε / (B * v')) n (η * (x * q) * w V.rank) G _).hasCut_pow (t := (1 - 4 * ε) / (B * v')) (γ := ε)
    ((𝒞.rank nz).generates.mono η0.le) cut (by
      rw [w.eq_of_tendsto (f := fun z => (_ - G z)⁺) ((continuous_posPart.tendsto _).comp (lim.const_sub _)), posPart_eq_zero.2 (sub_nonpos.2 wide)]; simp; positivity)
    (by rw [← mul_div_assoc]; gcongr; nlinarith) (by linarith) k
  refine ⟨_, _, 𝒞.pow (𝒞.mul frame has) k, ?_⟩
  rw [← mul_pow, ← mul_pow, mul_right_comm N, mul_right_comm x]
  refine this.mono (by linear_combination (by positivity : 0 ≤ 4 * ε ^ 2 * k / (B * v'))) ?_
  rw [eη, ← le_sub_iff_add_le', sub_half]
  convert small using 4; field_simp

end Curve
end RankTwoForms.Heights.Gauss
