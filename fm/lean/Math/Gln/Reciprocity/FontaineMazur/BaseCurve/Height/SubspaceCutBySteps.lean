import Gln.Reciprocity.FontaineMazur.BaseCurve.Tail.Basic
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Tensor

noncomputable section

open Filter Topology Real MeasureTheory MetricLattice CatZeroCone EuclideanCone FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.FirstCurve

open ProbabilityTheory

variable {Λ : DepthSpace} {E : Bundle Λ} {G : Ground Λ} {η H r : ℝ} {f o : RealFiltration G.Sub}

theorem deg_add_sum_relVal_le [E.IsNeutral] {N M : E.Sub} (hN : N.FinDeg) (hη : 0 ≤ η) (m : ℕ) (hM : M.FinDeg)
    (le : N ≤ M) : M.deg + η * ∑ j ∈ Finset.range m, relVal (harderNarasimhanStep Bundle.Sub.deg N ⊤ ((j + 1) * η)) M ≤ 0 := by
  induction m generalizing M with
  | zero => simpa using Bundle.IsNeutral.deg_nonpos hM
  | succ m ih =>
    have slope := slopesGE_harderNarasimhanStep Bundle.Sub.deg (.top hN) ((m + 1) * η)
    rw [Finset.sum_range_succ]
    generalize harderNarasimhanStep Bundle.Sub.deg N ⊤ ((m + 1) * η) = U at slope
    have sum := Finset.sum_le_sum (s := .range m) fun j _ =>
      relVal_triangle (harderNarasimhanStep Bundle.Sub.deg N ⊤ ((j + 1) * η)) (U ⊔ M) M
    rw [Finset.sum_add_distrib, relVal_sup_eq_of_le le_rfl, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
    linear_combination ih (slope.finDeg_right.sup hM) (le.trans le_sup_right) + slope.deg_sup hM le + η * sum

theorem deg_inf_chain {M : ℕ → E.Sub} {X : E.Sub} (anti : Antitone M)
    (h : ∀ j : ℕ, SlopesLE Bundle.Sub.deg (M j) ⊤ (j * η)) (hX : X.FinDeg) (m : ℕ) :
    X.deg + m * η * val (X ⊓ M m) ≤ (X ⊓ M m).deg + η * ∑ j ∈ Finset.range m, val (X ⊓ M j) := by
  induction m with
  | zero => simpa using (h 0).deg_inf hX le_top
  | succ m ih =>
    have := (h (m + 1)).deg_inf (hX.inf (h m).finDeg_left) le_top
    rw [relVal, inf_assoc, inf_of_le_right (anti (Nat.le_add_right m 1))] at this
    rw [Finset.sum_range_succ]
    push_cast at this ⊢
    linarith

theorem exp_mul_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) (T : ℝ) :
    exp T * gaussianPDFReal 0 v (-(T + v / 2)) = gaussianPDFReal (v / 2) v T := by
  rw [gaussianPDFReal, gaussianPDFReal, mul_left_comm, ← exp_add]
  congr 2
  field_simp
  ring

variable (gf : f.IsGaussian) (go : o.IsGaussian) (pos : 0 < ‖f‖ ^ 2) (opp : IsOpposite f o) (hH : StepHtLE o H)
  (hη : 0 < η) (h₀ : 0 ≤ r) (h₁ : r ≤ 1)
include gf go pos opp hH hη h₀ h₁

theorem sum_tailShare_le (τ : ℝ) (m : ℕ) :
    η * ∑ j ∈ Finset.range m, tailShare f (harderNarasimhanStep Bundle.Sub.deg (o.step (τ - ‖f‖ ^ 2)) ⊤ ((j + 1) * η)) ≤
      H + m * η * exp (r ^ 2 * ‖f‖ ^ 2 / 2 - r * τ) := by
  have hv : (‖f‖ ^ 2).toNNReal ≠ 0 := (toNNReal_pos.2 pos).ne'
  have ht := (stepHtLE_iff_of_isGaussian go hH.nonneg).1 hH
  rw [opp.norm_eq] at ht
  have int := integrable_exp_mul_val_inf (integrable_level gf) (antitone_level f)
  have int₁ := (integrable_gaussianPDFReal (‖f‖ ^ 2 / 2) (‖f‖ ^ 2).toNNReal).const_mul H
  have int₂ := ((integrable_level gf).indicator (measurableSet_Iic (a := ‖f‖ ^ 2 / 2 - τ))).const_mul (m * η)
  simp only [tailShare_eq]
  rw [← integral_finsetSum _ fun _ _ => int _, ← integral_const_mul]
  refine (integral_mono ((integrable_finsetSum _ fun _ _ => int _).const_mul η) (int₁.add int₂) fun T => ?_).trans ?_
  · simp only [Pi.add_apply, ← Finset.mul_sum, Set.indicator_apply, Set.mem_Iic]
    split_ifs with hT
    · have sum := Finset.sum_le_card_nsmul (.range m)
        (fun j => val (level f T ⊓ harderNarasimhanStep Bundle.Sub.deg (o.step (τ - ‖f‖ ^ 2)) ⊤ ((j + 1) * η))) _
        fun j _ => val_mono inf_le_left
      rw [Finset.card_range, nsmul_eq_mul] at sum
      linear_combination η * exp T * sum +
        mul_nonneg hH.nonneg (gaussianPDFReal_nonneg (‖f‖ ^ 2 / 2) (‖f‖ ^ 2).toNNReal T)
    · have compl := f.isCompl_step_of_isOpposite o opp (a := T + ‖f‖ ^ 2 / 2)
        (by rw [gf]; exact gaussianReal_absolutelyContinuous 0 hv volume_singleton)
      have each : ∀ M, val (level f T ⊓ M) ≤ relVal M (o.step (-(T + ‖f‖ ^ 2 / 2))) := fun M => by
        refine le_trans ?_ (relVal_mono (inf_le_right (a := level f T)) le_rfl)
        rw [relVal, level, (compl.disjoint.mono_left inf_le_left).eq_bot, Bundle.val_bot, sub_zero]
      have sum := Finset.sum_le_sum (s := .range m) fun j _ =>
        each (harderNarasimhanStep Bundle.Sub.deg (o.step (τ - ‖f‖ ^ 2)) ⊤ ((j + 1) * η))
      have quot := deg_add_sum_relVal_le (ht (τ - ‖f‖ ^ 2)).finDeg hη.le m (ht (-(T + ‖f‖ ^ 2 / 2))).finDeg
        (o.antitone_step (by linarith))
      have e := exp_mul_gaussianPDFReal hv T
      rw [coe_toNNReal _ pos.le] at e
      linear_combination η * exp T * sum + exp T * quot + exp T * (ht (-(T + ‖f‖ ^ 2 / 2))).le + H * e
  · rw [integral_add' int₁ int₂, integral_const_mul, integral_const_mul, integral_gaussianPDFReal_eq_one _ hv,
      mul_one, integral_indicator measurableSet_Iic]
    gcongr
    exact integral_Iic_level_le gf h₀ h₁ τ

theorem exists_cut_of_opposite {s : Set ℕ} (on : G.FiltOn s o) {X₀ : G.Sub} (fin : X₀.FinDeg) {α β l : ℝ}
    (hβ : 0 ≤ β) (hl : 0 < l) (bound : ∀ N, G.IsSupportedOnFactors s N → val (X₀ ⊓ G.tensor.left N) ≤ α + β * tailShare f N) (τ : ℝ) :
    ∃ N ≥ o.step (τ - ‖f‖ ^ 2), (X₀ ⊓ G.tensor.left N).DegGE (X₀.deg + l * (val (X₀ ⊓ G.tensor.left N) - α) -
      β * (η + H + l * exp (r ^ 2 * ‖f‖ ^ 2 / 2 - r * τ))) := by
  obtain ⟨m, θ, hθ, le, rfl⟩ : ∃ (m : ℕ) (θ : ℝ), 0 < θ ∧ θ ≤ η ∧ l = (m + 1) * θ := by
    obtain ⟨m, hm⟩ := exists_nat_ge (l / η)
    refine ⟨m, l / (m + 1), by positivity, ?_, by field_simp⟩
    rw [div_le_iff₀ (by positivity)] at hm ⊢
    linarith
  have finLE : FinLE (o.step (τ - ‖f‖ ^ 2)) ⊤ := .top ((stepHtLE_iff_of_isGaussian go hH.nonneg).1 hH _).finDeg
  have shares := sum_tailShare_le gf go pos opp hH hθ h₀ h₁ τ m
  set M := harderNarasimhanStep Bundle.Sub.deg (o.step (τ - ‖f‖ ^ 2)) ⊤
  have onM : ∀ t, G.IsSupportedOnFactors s (M t) := fun t g hg => by
    rw [← (G.rename g).harderNarasimhanStep_sub Bundle.Sub.deg finLE, on _ g hg, TopHomClass.map_top]
  have slope : ∀ t, SlopesLE Bundle.Sub.deg (G.tensor.left (M t)) ⊤ t := fun t => by
    simpa only [G.left_eq, TopHomClass.map_top] using
      (G.rename IndexRelabelling.even).slopesLE (slopesLE_harderNarasimhanStep Bundle.Sub.deg finLE t)
  have chain := deg_inf_chain (M := fun j => G.tensor.left (M (j * θ)))
    (fun i j h => G.tensor.left_mono (antitone_harderNarasimhanStep (by gcongr))) (fun _ => slope _) fin (m + 1)
  have sum := Finset.sum_le_sum (s := .range (m + 1)) fun j _ => bound _ (onM (j * θ))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_range_succ' fun j => tailShare f (M (j * θ))] at sum
  push_cast at chain sum
  refine ⟨M ((m + 1) * θ), le_harderNarasimhanStep finLE, fin.inf (slope _).finDeg_left, ?_⟩
  linear_combination chain + θ * sum + β * shares + β * le + β * θ * tailShare_le_one gf (M (0 * θ)) +
    β * θ * (exp_pos (r ^ 2 * ‖f‖ ^ 2 / 2 - r * τ)).le

end FontaineMazurTheory.FirstCurve
