import Gln.Reciprocity.FontaineMazur.LinearSystem.MinimalHeight.Semicontinuous
import Gln.Reciprocity.FontaineMazur.LinearSystem.MinimalHeight.Polarisation

open MetricLattice

namespace FontaineMazurTheory.System

variable {Λ : DepthSpace} {M : System Λ}

namespace Minimal.IsMinimal

variable {ι κ : Type} [Fintype ι] [Fintype κ] {T' T : M.Sub ι} {Z : M.Sub κ} (min : IsMinimal M)
  (dims : M.DimsMultiply) (vols : M.VolumesMultiplicative) (neutral : M.IsNeutral)

include min dims

theorem degOn_nonpos (hT' : M.FinDeg T') (hT : M.FinDeg T) (le : T' ≤ T) (hZ : M.FinDeg Z) :
    M.degOn 0 0 T' T Z ≤ 0 := by
  refine nonpos_of_copies dims (fun _ _ Z => M.degOn 0 0 T' T Z) (fun _ _ _ => degOn_copies dims hT' hT le)
    (fun ε pos => ?_) (fun ε pos => ?_) hZ
  · obtain ⟨K, -, h⟩ := min.isLow hT' (sub_lt_self _ pos)
    refine ⟨K * (val T - val T') - (M.deg 0 T - M.deg 0 T'), fun μ _ S hS => ?_⟩
    have := h μ _ (hT'.between hT hS)
    rw [dist_comm, dist_of_le (b := M.between T' T S) le_sup_left, (dims S).val_between hT' hT le, val_left] at this
    rw [degOn_zero_zero hT']
    linear_combination this
  · obtain ⟨K, -, h⟩ := min.isLow hT (sub_lt_self _ pos)
    refine ⟨K * (val T - val T') + (M.deg 0 T - M.deg 0 T'), fun μ _ S hS => ?_⟩
    have := h μ _ (hT'.between hT hS)
    rw [dist_of_le (a := M.between T' T S) (sup_le (left_mono le) inf_le_left), (dims S).val_between hT' hT le,
      val_left] at this
    rw [degOn_zero_zero hT']
    linear_combination this

include vols

theorem isHeight_degOn (hT' : M.FinDeg T') (hT : M.FinDeg T) (le : T' ≤ T) :
    IsHeight M (val T - val T') fun _ _ Z => -M.degOn 0 0 T' T Z where
  nonneg hS := neg_nonneg.2 (min.degOn_nonpos dims hT' hT le hS)
  act m _ hS := by simp only [degOn_act m _ _ hT' hT hS]
  add_le {_ _ _ _ t δ γ} r _ _ hA hB := by
    unfold gap
    linear_combination degOn_add_le dims r 0 hT' hT le hA hB - vols 0 δ hT' hT le hA - vols 0 γ hT' hT le hB +
      vols 0 δ hT' hT le (hA.infComap t hB) + vols 0 γ hT' hT le (hA.mapSup t hB)

include neutral

theorem degOn_add_degOn (hT : M.FinDeg T) (hZ : M.FinDeg Z) :
    M.degOn 0 0 ⊥ T Z + M.degOn 0 0 T ⊤ Z = Fintype.card ι * M.deg 0 Z := by
  have H := (min.isHeight_degOn dims vols .bot hT bot_le).add (min.isHeight_degOn dims vols hT .top le_top)
  rw [val_bot_sub, val_top_sub, sub_zero, add_sub_cancel] at H
  have := min.eq H (fun μ _ S hS => by
    have : M.degOn 0 0 (⊥ : M.Sub ι) ⊤ S = Fintype.card ι * M.deg 0 S := by
      simp [degOn_zero_bot, deg_zero_right hS, neutral.deg_top]
    linarith [degOn_bot_le hT .top le_top hS]) (by positivity) hZ
  linarith

theorem deg_copies (hT : M.FinDeg T) :
    M.deg 0 (M.left ι T ⊓ M.right ι T) + M.deg 0 (M.left ι T ⊔ M.right ι T) = 2 * Fintype.card ι * M.deg 0 T := by
  have := min.degOn_add_degOn dims vols neutral hT hT
  rw [degOn_zero_bot, degOn_zero_zero hT] at this
  simp [between, neutral.deg_top] at this
  linarith

theorem degOn_bot_le_mul (hT : M.FinDeg T) (hZ : M.FinDeg Z) : M.degOn 0 0 ⊥ T Z ≤ val T * M.deg 0 Z := by
  have symm {μ : Type} [Fintype μ] {S : M.Sub μ} (hS : M.FinDeg S) :
      M.degOn 0 0 ⊥ S Z - val S * M.deg 0 Z = M.degOn 0 0 ⊥ Z S - val Z * M.deg 0 S := by
    have := deg_swap 0 0 (hS.left.inf hZ.right)
    rw [swap_inf, swap_left, swap_right, prodTwist_zero_zero, prodTwist_zero_zero, inf_comm] at this
    rw [degOn_zero_bot, degOn_zero_bot, this]
    ring
  refine sub_nonpos.1 (nonpos_of_copies dims (fun _ _ S => M.degOn 0 0 ⊥ S Z - val S * M.deg 0 Z)
    (fun μ _ S hS => ?_) (fun ε pos => ⟨-M.deg 0 Z, fun μ _ S hS => ?_⟩) (fun ε pos => ?_) hT)
  · rw [symm hS, symm (hS.left.inf hS.right), symm (hS.left.sup hS.right)]
    linear_combination degOn_copies dims .bot hZ bot_le hS + val Z * min.deg_copies dims vols neutral hS
  · linarith [min.degOn_nonpos dims .bot hS bot_le hZ, mul_nonneg pos.le (Fintype.card μ).cast_nonneg]
  · obtain ⟨K, h⟩ := min.stable hZ pos
    refine ⟨K + M.deg 0 Z, fun μ _ S hS => ?_⟩
    have H := min.isHeight_degOn dims vols .bot hS bot_le
    rw [val_bot_sub, sub_zero] at H
    have := h (CompleteMetricLattice.val_nonneg S) (val_le_card S) H fun _ _ A hA => by
      linarith [min.degOn_add_degOn dims vols neutral hS hA, min.degOn_nonpos dims hS .top le_top hA]
    linear_combination this

theorem degOn_bot_eq (hT : M.FinDeg T) (hZ : M.FinDeg Z) : M.degOn 0 0 ⊥ T Z = val T * M.deg 0 Z := by
  have H := min.isHeight_degOn dims vols hT .top le_top
  rw [val_top_sub] at H
  have := min.eq H (fun _ _ A hA => by
    linarith [min.degOn_add_degOn dims vols neutral hT hA, min.degOn_bot_le_mul dims vols neutral hT hA])
    (sub_nonneg.2 (val_le_card T)) hZ
  linarith [min.degOn_add_degOn dims vols neutral hT hZ]

theorem isMultiplicative : M.IsMultiplicative := by
  refine ⟨neutral, fun _ => dims _, fun γ Z hZ ι _ δ T' T hT' hT le => ?_⟩
  have := min.eq (min.isHeight_degOn dims vols hT' hT le) (fun _ _ A hA => by
    linarith [min.degOn_bot_eq dims vols neutral hT hA, min.degOn_bot_eq dims vols neutral hT' hA,
      degOn_bot_le hT' hT le hA]) (sub_nonneg.2 (val_mono le)) hZ
  linear_combination vols δ γ hT' hT le hZ - this

end Minimal.IsMinimal

theorem exists_isMultiplicative (neutral : M.IsNeutral) (dims : M.DimsMultiply) (vols : M.VolumesMultiplicative) :
    ∃ N : System Λ, N.DimsMultiply ∧ N.IsMultiplicative ∧ Nonempty (M.Map N) := by
  obtain ⟨N, min, neutral, dims, vols, map⟩ := Minimal.exists_isMinimal neutral dims vols
  exact ⟨N, dims, min.isMultiplicative dims vols neutral, map⟩

end FontaineMazurTheory.System
