import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Product.LatticesInProducts
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Tensor

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Sheet

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {E W T : Bundle Λ}

variable {w : ℝ} {δ : Λ} {A U U' : E.Sub}

def slack (w : ℝ) (δ : Λ) (A U : E.Sub) : ℝ := -w * val (U ⊓ A) - (U ⊓ A).deg + contact δ U A

theorem deg_le_of_slopesLE_bot (hA : SlopesLE Bundle.Sub.deg ⊥ A (-w)) (hU : U.FinDeg) (le : U ≤ A) :
    U.deg ≤ -w * val U := by simpa using hA.bound hU bot_le le

theorem contact_le_slack (hA : SlopesLE Bundle.Sub.deg ⊥ A (-w)) (hU : U.FinDeg) : contact δ U A ≤ slack w δ A U := by
  have := deg_le_of_slopesLE_bot hA (hU.inf hA.finDeg_right) inf_le_right
  unfold slack; linarith

theorem slack_inf_le (hA : SlopesLE Bundle.Sub.deg ⊥ A (-w)) (hδ : 0 ≤ δ) (hU : U.FinDeg) (hU' : U'.FinDeg) :
    slack w δ A (U ⊓ U') ≤ slack w δ A U + slack w δ A U' := by
  have f := hU.inf hA.finDeg_right
  have f' := hU'.inf hA.finDeg_right
  have h₁ := liouville f f' hδ
  have h₂ := deg_le_of_slopesLE_bot hA (f.sup f') (sup_le inf_le_right inf_le_right)
  have h₃ := val_sup_add_val_inf (U ⊓ A) (U' ⊓ A)
  have h₄ := relVal_red_inf_le hδ ((U ⊓ U').red δ ⊓ A.red δ) (U ⊓ A) (U' ⊓ A)
  have key : ∀ R, U ⊓ U' ≤ R → relVal ((U ⊓ U').red δ ⊓ A.red δ) ((R ⊓ A).red δ) ≤ contact δ R A := fun R le =>
    (relVal_mono (inf_le_inf_right _ (Bundle.Sub.red_mono le δ)) le_rfl).trans (relVal_red_inf hδ R A).le
  rw [← inf_inf_distrib_right] at h₁ h₃ h₄
  rw [relVal_red_inf hδ] at h₄
  unfold slack
  linear_combination h₁ + h₂ - w * h₃ + h₄ + key U inf_le_left + key U' inf_le_right

theorem slack_le_of_red_le [E.IsNeutral] {δ' : Λ} {ε : ℝ} (hA : A.FinDeg) (hU : U.FinDeg) (hU' : U'.FinDeg) (le : U' ≤ U)
    (apart : δ' ⊓ δ = 0) (red : (U ⊓ A).red δ' ≤ U'.red δ') (hε : 0 ≤ ε) (hw : w - ε ≤ size δ') :
    slack w δ A U' ≤ slack w δ A U + ε * relVal U U' - U'.deg := by
  have hδ : 0 ≤ δ := apart ▸ inf_le_right
  have h₁ := liouville (hU.inf hA) hU' (add_nonneg (apart ▸ inf_le_left : 0 ≤ δ') hδ)
  have h₂ := Bundle.IsNeutral.deg_nonpos ((hU.inf hA).sup hU')
  have e : U ⊓ A ⊓ U' = U' ⊓ A := by rw [inf_right_comm, inf_eq_right.2 le]
  rw [contact_add apart, contact_of_red_le red, contact_comm hδ, e] at h₁
  have h₃ : relVal (U ⊓ A) U' = val (U ⊓ A) - val (U' ⊓ A) := by rw [relVal, e]
  have h₄ := mul_le_mul_of_nonneg_right hw (relVal_nonneg (U ⊓ A) U')
  have h₅ := mul_le_mul_of_nonneg_left (relVal_mono (inf_le_left : U ⊓ A ≤ U) (le_refl U')) hε
  unfold slack
  linear_combination h₁ + h₂ - w * h₃ + h₄ + h₅ + contact_le_add_inf hδ le A

theorem slack_condition_le [IsSpace E] [IsSpace W] (t : Tensor E W T) {Z : W.Sub}
    (hA : SlopesLE Bundle.Sub.deg ⊥ (t.left A) (-w)) (fin : A.FinDeg) (deg : A.deg = -w * val A) (hδ : 0 ≤ δ)
    (hU : U.FinDeg) (hZ : Z.FinDeg) : slack w δ (t.left A) (t.left U ⊔ t.right Z) ≤ slack w δ A U - Z.deg := by
  have f := t.finDeg_left (hU.inf fin)
  have f' := (t.finDeg_left fin).inf (t.finDeg_right hZ)
  have h₁ := liouville f f' (le_refl (0 : Λ))
  have h₂ := deg_le_of_slopesLE_bot hA (f.inf f') (inf_le_right.trans inf_le_left)
  have h₃ := val_sup_add_val_inf (t.left (U ⊓ A)) (t.left A ⊓ t.right Z)
  rw [contact_zero, t.deg_inf fin hZ, t.deg_left (hU.inf fin), deg, IsSpace.dim_eq] at h₁
  rw [t.val_inf, t.val_left, IsSpace.dim_eq] at h₃
  have h₄ : contact δ (t.left U ⊔ t.right Z) (t.left A) = (1 - val Z) * contact δ U A := by
    rw [contact_comm hδ, contact_comm hδ U, contact, contact, t.relVal_left_sup, t.lengthMod_left_sup hδ, IsSpace.dim_eq]
    ring
  have h₅ := mul_nonneg (CompleteMetricLattice.val_nonneg Z) (contact_nonneg hδ U A)
  have h₆ := mul_le_mul_of_nonpos_right ((val_mono (le_top : A ≤ ⊤)).trans (IsSpace.dim_eq (W := E)).le)
    (Bundle.IsNeutral.deg_nonpos hZ)
  unfold slack
  rw [inf_comm _ (t.left A), t.left_inf_sup, inf_comm A U]
  linear_combination h₁ + h₂ - w * h₃ + h₄ + h₅ + h₆

end FontaineMazurTheory.Cover.Sheet
