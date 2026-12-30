import Gln.PadicHodgeTheory.DeRham.TateSen.IntervalConditions
import Gln.PadicHodgeTheory.DeRham.LocallyAnalytic.Actions
import Gln.PadicHodgeTheory.DeRham.LocallyAnalytic.AnalyticVectors

noncomputable section

namespace DeRhamLocal

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

theorem exists_taylor (n : ℕ) : ∃ (c : ℕ → ExtendedRobbaField p → ExtendedRobbaField p) (C δ : ℝ) (S : Finset (PadicAlgClIntegers₃ p)), 1 ≤ C ∧ 0 < δ ∧ C * δ < 1 ∧
    (∀ i, ∀ a ∈ CyclotomicLayerField₂ p (n + 1), ‖c i a‖ ≤ C ^ i * ‖a‖) ∧
    (∀ g : PadicAbsoluteGaloisGroup₃ p, ‖cyclotomicCharSubOne g‖ ≤ δ → ∀ a ∈ CyclotomicLayerField₂ p (n + 1), HasSum (fun i => cyclotomicCharSubOne g ^ i • c i a) (g • a)) ∧
    ∀ e : Isom p, e.Fixes S → ∀ X : ExtendedRobbaField p, ‖X‖ ≤ δ → robbaMap e (res p (tI p)) = (1 + X) * res p (tI p) →
      ∀ a ∈ CyclotomicLayerField₂ p (n + 1), HasSum (fun i => X ^ i * c i a) (robbaMap e a) := ExpansionAux.taylor n

variable {d : Type} [Fintype d] [DecidableEq d]

structure Expansion (ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]) where
  D : Submodule ℚ_[p] (Matrix d d (ExtendedRobbaInterval p))
  N : Module.End ℚ_[p] D
  y : D
  Q : Matrix d d (ExtendedRobbaInterval p)
  C : ℝ
  δ : ℝ
  S : Finset (PadicAlgClIntegers₃ p)
  inv : Q * y.1 = 1
  one_le : 1 ≤ C
  pos : 0 < δ
  lt : C * δ < 1
  bound : ∀ v : D, ∃ A : ℝ, ∀ i, ‖(bin p N i v).1‖ ≤ A * C ^ i
  hasSum : ∀ g, ‖cyclotomicCharSubOne g‖ ≤ δ → ∀ v : D, HasSum (fun i => cyclotomicCharSubOne g ^ i • (bin p N i v).1) (star ρ g v.1)
  frob_eq : ∀ e : Isom p, e.Fixes S → ∀ X : ExtendedRobbaField p, ‖X‖ ≤ δ → robbaMap e (res p (tI p)) = (1 + X) * res p (tI p) →
    ∃ Φ : Matrix d d (ExtendedRobbaField p), HasSum (fun i => X ^ i • (Q.map (robbaIntervalMap e) * (bin p N i y).1).map (res p)) Φ ∧
      HasSum (fun i => X ^ i • (Q.map (robbaIntervalMap e) * (bin p N i y).1).map (frob p)) Φ

def Expansion.Y {ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]} (E : Expansion ρ) (i : ℕ) : Matrix d d (ExtendedRobbaInterval p) := (bin p E.N i E.y).1

namespace ExpansionAux

omit [DecidableEq d] [Fintype d] in
theorem hasSum_matrix {f : ℕ → Matrix d d (ExtendedRobbaField p)} {s : Matrix d d (ExtendedRobbaField p)}
    (h : ∀ i j, HasSum (fun k => f k i j) (s i j)) : HasSum f s :=
  Pi.hasSum.2 fun i => Pi.hasSum.2 fun j => h i j

omit [DecidableEq d] [Fintype d] in
theorem map_series (φ : ExtendedRobbaInterval p →ₐ[ℚ_[p]] ExtendedRobbaField p) (cont : Continuous φ) {y : ℕ → Matrix d d (ExtendedRobbaInterval p)} {x : ℚ_[p]}
    {s : Matrix d d (ExtendedRobbaInterval p)} (h : HasSum (fun i => x ^ i • y i) s) :
    HasSum (fun i => x ^ i • (y i).map φ) (s.map φ) :=
  hasSum_matrix fun i j => hasSum_of_eq ((Pi.hasSum.1 (Pi.hasSum.1 h i) j).map φ cont) fun k =>
    (φ.toLinearMap.map_smul (x ^ k) (y k i j)).symm

theorem norm_map_res (M : Matrix d d (ExtendedRobbaInterval p)) : ‖M.map (res p)‖ ≤ ‖M‖ :=
  (mat_norm_le_iff (norm_nonneg _)).2 fun i j => (le_max_left ..).trans ((norm_robbaInterval_eq_max _).ge.trans (mat_norm_entry_le M i j))

theorem norm_map_frob (M : Matrix d d (ExtendedRobbaInterval p)) : ‖M.map (frob p)‖ ≤ ‖M‖ :=
  (mat_norm_le_iff (norm_nonneg _)).2 fun i j => (le_max_right ..).trans ((norm_robbaInterval_eq_max _).ge.trans (mat_norm_entry_le M i j))

theorem map_star_eq {ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]} (φ : ExtendedRobbaInterval p →ₐ[ℚ_[p]] ExtendedRobbaField p) {g : PadicAbsoluteGaloisGroup₃ p}
    (h : ∀ b, φ (g • b) = robbaMap (.gal g) (φ b)) (Y : Matrix d d (ExtendedRobbaInterval p)) :
    (star ρ g Y).map φ = (Y.map φ).map (robbaMap (.gal g)) * repIn (ExtendedRobbaField p) ρ g⁻¹ := by
  rw [DeRhamLocal.star, Matrix.map_mul]
  congr 1
  · ext i j; exact h _
  · ext i j; exact φ.commutes _

end ExpansionAux

open ExpansionAux in
theorem nonempty_expansion {ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]} (cont : Continuous ρ) : Nonempty (Expansion ρ) := by
  obtain ⟨n, Y, Q, inv, fix, hY, hA⟩ := exists_overconvergent cont
  obtain ⟨N, C₁, δ₁, h1, h2, h3, bd, hs⟩ := exists_nabla_span cont inv fix hY
  obtain ⟨c, C₂, δ₂, S, k1, k2, k3, cbd, cs, ce⟩ := exists_taylor (p := p) (n + 1)
  have mem : Y ∈ span n Q := fun i j => by simpa only [star_one'] using hY 1 i j
  have : @CompleteSpace (Matrix d d (ExtendedRobbaField p)) PseudoMetricSpace.toUniformSpace := matComplete
  have hC : 0 ≤ max C₁ C₂ := zero_le_one.trans (le_max_of_le_left h1)
  have lt : max C₁ C₂ * min δ₁ δ₂ < 1 := by
    rw [max_mul_of_nonneg _ _ (lt_min h2 k2).le]
    exact max_lt ((mul_le_mul_of_nonneg_left (min_le_left ..) (zero_le_one.trans h1)).trans_lt h3)
      ((mul_le_mul_of_nonneg_left (min_le_right ..) (zero_le_one.trans k1)).trans_lt k3)
  have bd' : ∀ (v : span n Q) i, ‖(bin p N i v).1‖ ≤ ‖v.1‖ * max C₁ C₂ ^ i := fun v i => (bd i v).trans <| by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans h1) (le_max_left ..) i) (norm_nonneg _)
  refine ⟨⟨span n Q, N, ⟨Y, mem⟩, Q, max C₁ C₂, min δ₁ δ₂, S, inv, le_max_of_le_left h1, lt_min h2 k2, lt,
    fun v => ⟨_, bd' v⟩, fun g hg => hs g (hg.trans (min_le_left ..)), fun e he X hX ht => ?_⟩⟩
  generalize hA' : Y.map (frob p) * Q.map (res p) = A at hA
  have eA : A * Y.map (res p) = Y.map (frob p) := by
    rw [← hA', mul_assoc, ← Matrix.map_mul, inv, Matrix.map_one _ (map_zero _) (map_one _), mul_one]
  have eQ : Q.map (frob p) * A = Q.map (res p) := by
    rw [← hA', ← mul_assoc, ← Matrix.map_mul, inv, Matrix.map_one _ (map_zero _) (map_one _), one_mul]
  have ba : ∀ i, ‖A.map (c i)‖ ≤ ‖A‖ * max C₁ C₂ ^ i := fun i =>
    (mat_norm_le_iff (by positivity)).2 fun j k => (cbd i _ (hA j k)).trans <| by
      rw [mul_comm]
      exact mul_le_mul (mat_norm_entry_le A j k) (pow_le_pow_left₀ (zero_le_one.trans k1) (le_max_right ..) i)
        (pow_nonneg (zero_le_one.trans k1) i) (norm_nonneg _)
  have bb := fun i => (norm_map_res _).trans (bd' ⟨Y, mem⟩ i)
  have bc := fun i => (norm_map_frob _).trans (bd' ⟨Y, mem⟩ i)
  have co := coeff_eq_of_mul (p := p) ba bb bc hC (lt_min h2 k2) lt fun g hg => by
    have h := hs g (hg.trans (min_le_left ..)) ⟨Y, mem⟩
    refine ⟨A.map (robbaMap (.gal g)), _, hasSum_matrix fun i j => cs g (hg.trans (min_le_right ..)) _ (hA i j),
      map_series _ continuous_res h, ?_⟩
    have h' := map_series _ continuous_frob h
    rw [map_star_eq _ (frob_smul g), ← eA, Matrix.map_mul, mul_assoc, ← map_star_eq _ (res_smul g)] at h'
    exact h'
  have hx : max C₁ C₂ * ‖X‖ < 1 := (mul_le_mul_of_nonneg_left hX hC).trans_lt lt
  obtain ⟨Ψ, hΨ⟩ := (summable_norm_term bb hC hx).of_norm
  have sA : HasSum (fun i => X ^ i • A.map (c i)) (A.map (robbaMap e)) :=
    hasSum_matrix fun i j => ce e he X (hX.trans (min_le_right ..)) ht _ (hA i j)
  have sF := (hasSum_cauchy ba bb hC hx sA hΨ).mul_left ((Q.map (frob p)).map (robbaMap e))
  rw [← mul_assoc, ← Matrix.map_mul, eQ] at sF
  refine ⟨_, hasSum_of_eq (hΨ.mul_left ((Q.map (res p)).map (robbaMap e))) fun i => ?_, hasSum_of_eq sF fun i => ?_⟩
  · rw [Matrix.mul_smul, Matrix.map_mul]
    congr 2
    ext j k
    exact res_robbaIntervalMap e _
  · rw [Matrix.mul_smul, Matrix.map_mul, ← co i]
    congr 2
    ext j k
    exact frob_robbaIntervalMap e _

end DeRhamLocal
