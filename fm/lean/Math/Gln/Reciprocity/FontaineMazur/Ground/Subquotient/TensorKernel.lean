import Gln.Reciprocity.FontaineMazur.Ground.Product.LatticesInProducts
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Tensor

open MetricLattice

namespace FontaineMazurTheory

variable {Λ : DepthSpace} {E F P : Bundle Λ}

theorem SlopesLE.sup_left_of_modular {f : E.Sub → ℝ} [IsDegree f] {K C W : E.Sub} {a : ℝ} (h : SlopesLE f K C a)
    (hW : W.FinDeg) (le : W ⊓ C ≤ K) (modular : f (W ⊔ C) + f (W ⊓ C) ≤ f W + f C) :
    SlopesLE f (W ⊔ K) (W ⊔ C) a := by
  refine ⟨sup_le_sup_left h.le _, hW.sup h.finDeg_left, hW.sup h.finDeg_right, fun {X} hX h₁ h₂ => ?_⟩
  have e₁ : X ⊔ C = W ⊔ C := (sup_le h₂ le_sup_right).antisymm (sup_le_sup_right (le_sup_left.trans h₁) _)
  have e₂ : W ⊓ K = W ⊓ C := (inf_le_inf_left _ h.le).antisymm (le_inf inf_le_left le)
  have s₁ := IsDegree.supermodular f hX h.finDeg_right
  have s₂ := IsDegree.supermodular f hW h.finDeg_left
  have v₁ := val_sup_add_val_inf X C
  have v₂ := val_sup_add_val_inf W K
  rw [e₁] at s₁ v₁
  rw [e₂] at s₂ v₂
  rw [show val X - val (W ⊔ K) = val (X ⊓ C) - val K by linarith [val_sup_add_val_inf W C]]
  linarith [h.bound (hX.inf h.finDeg_right) (le_inf (le_sup_right.trans h₁) h.le) inf_le_right]

namespace Tensor

variable (t : Tensor E F P) {S' S S₁ : E.Sub} {T' T T₁ : F.Sub}

theorem kernel_eq_inf (hS : S' ≤ S) (hT : T' ≤ T) :
    t.left S' ⊓ t.right T ⊔ t.left S ⊓ t.right T' = t.left S ⊓ t.right T ⊓ (t.left S' ⊔ t.right T') := by
  rw [t.inf_inf_sup, inf_of_le_right hS, inf_of_le_right hT]

theorem kernel_inf_product (hS : S' ≤ S) (hS₁ : S ≤ S₁) (hT : T' ≤ T) (hT₁ : T ≤ T₁) :
    (t.left S' ⊓ t.right T₁ ⊔ t.left S₁ ⊓ t.right T') ⊓ (t.left S ⊓ t.right T) =
      t.left S' ⊓ t.right T ⊔ t.left S ⊓ t.right T' := by
  rw [t.kernel_eq_inf hS hT, t.kernel_eq_inf (hS.trans hS₁) (hT.trans hT₁), inf_right_comm,
    inf_of_le_right (inf_le_inf (t.left_mono hS₁) (t.right_mono hT₁))]

theorem lat_deg_kernel_sup (Y : E.Lat) (Z : F.Lat) (hS : FinLE S' S) (hS₁ : FinLE S S₁) (hT : FinLE T' T)
    (hT₁ : FinLE T T₁) :
    (t.lat Y Z).deg (t.left S' ⊓ t.right T₁ ⊔ t.left S₁ ⊓ t.right T' ⊔ t.left S ⊓ t.right T) =
      (t.lat Y Z).deg (t.left S' ⊓ t.right T₁ ⊔ t.left S₁ ⊓ t.right T') +
        ((val T - val T') * (Y.deg S - Y.deg S') + (val S - val S') * (Z.deg T - Z.deg T')) := by
  have h₁ := t.degree_sub Y.deg Z.deg hS hT₁
  have h₂ := t.degree_sub Y.deg Z.deg (hS.trans hS₁) (hT.trans hT₁)
  rw [t.lat_deg_inf _ _ hS.3 hT₁.3] at h₁
  rw [t.lat_deg_inf _ _ hS₁.3 hT₁.3] at h₂
  rw [sup_right_comm, t.degree_sup_inf Y.deg Z.deg (t.finLE hS hT₁).2 hS₁ hT.2
    (le_sup_of_le_right (inf_le_inf_left _ (t.right_mono hT.le))) ((t.finLE hS hT₁).le.trans inf_le_left)]
  linarith

end Tensor

end FontaineMazurTheory
