import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.Contact

noncomputable section

open MetricLattice

namespace FontaineMazurTheory.Local.NewPlaces

variable {Λ : DepthSpace} {E F P : Bundle Λ} {S S' T : E.Sub} {B : F.Sub} {δ : Λ}

def missing (S T : E.Sub) : ℝ :=
  (S ⊔ T).deg + (S ⊓ T).deg - S.deg - T.deg - ⨆ δ : {δ : Λ // 0 ≤ δ}, contact δ.1 S T

theorem missing_eq_total (S T : E.Sub) : missing S T = -submodularGap Bundle.Sub.deg S T - Contact.total S T := by
  unfold missing submodularGap Contact.total; ring

theorem missing_comm (S T : E.Sub) : missing S T = missing T S := by
  rw [missing_eq_total, Contact.gap_comm, Contact.total_comm, missing_eq_total]

theorem missing_of_le (h : S ≤ T) : missing S T = 0 := by simp [missing_eq_total, Contact.gap_of_le _ h, Contact.total_of_le h]

theorem missing_nonneg (hS : S.FinDeg) (hT : T.FinDeg) : 0 ≤ missing S T := by
  rw [missing_eq_total, sub_nonneg]; exact ciSup_le fun δ => Contact.contact_le_neg_gap hS hT δ.2

theorem missing_add_contact_le (hS : S.FinDeg) (hT : T.FinDeg) (h : 0 ≤ δ) :
    missing S T + contact δ S T ≤ (S ⊔ T).deg + (S ⊓ T).deg - S.deg - T.deg := by
  rw [missing_eq_total, submodularGap]; linarith [Contact.le_total hS hT h]

theorem tendsto_contact (hS : S.FinDeg) (hT : T.FinDeg) : Filter.Tendsto (fun δ : Λ => contact δ S T) .atTop
    (nhds ((S ⊔ T).deg + (S ⊓ T).deg - S.deg - T.deg - missing S T)) := by
  rw [missing, sub_sub_cancel]; exact Contact.tendsto_total hS hT

theorem missing_cocycle (hS' : S'.FinDeg) (hS : S.FinDeg) (hT : T.FinDeg) (le : S' ≤ S) :
    missing S T + missing S' (S ⊓ T) = missing S' T + missing S (S' ⊔ T) := by
  simp only [missing_eq_total]; linarith [Contact.total_cocycle hS' hS hT le, Contact.gap_cocycle Bundle.Sub.deg le T]

theorem missing_sub (e : Embedding E F) (hS : S.FinDeg) (hT : T.FinDeg) :
    missing (e.sub S) (e.sub T) = missing S T := by
  simp only [missing, e.contact_sub, ← map_sup, ← map_inf, e.deg_sub, hS, hT, hS.sup hT, hS.inf hT]

variable (t : Tensor E F P)

theorem missing_left_right (hS : S.FinDeg) (hB : B.FinDeg) : missing (t.left S) (t.right B) = 0 := by
  rw [missing_eq_total, Contact.gap_left_right t hS hB,
    Contact.total_eq_mul (S := S) (T := S) le_rfl fun δ h => by simp [t.contact_left_right h]]
  simp

theorem missing_inf_right (hS : S.FinDeg) (hT : T.FinDeg) (hB : B.FinDeg) :
    missing (t.left S ⊓ t.right B) (t.left T ⊓ t.right B) = val B * missing S T := by
  rw [missing_eq_total, missing_eq_total, Contact.total_eq_mul (S := S) (T := T) (CompleteMetricLattice.val_nonneg B) fun δ h => by
    simpa [inf_comm] using t.swap.contact_subquotientTensor h (bot_le (a := B)) S T]
  simp only [submodularGap, ← t.left_sup_inf_right, t.inf_inf_inf, inf_idem, t.deg_inf, hS, hT, hB, hS.sup hT, hS.inf hT]
  linear_combination B.deg * val_sup_add_val_inf S T

theorem missing_sup_right (hS : S.FinDeg) (hT : T.FinDeg) (hB : B.FinDeg) :
    missing (t.left S ⊔ t.right B) (t.left T ⊔ t.right B) = (F.dim - val B) * missing S T := by
  rw [missing_eq_total, missing_eq_total, Contact.total_eq_mul (S := S) (T := T) (c := F.dim - val B) (sub_nonneg.2 (val_mono le_top))
    fun δ h => by simpa [sup_comm] using t.swap.contact_subquotientTensor h (le_top (a := B)) S T]
  simp only [submodularGap, ← t.left_inf_sup_right, t.sup_sup_sup, sup_idem, Contact.deg_sup, hS, hT, hB, hS.sup hT, hS.inf hT]
  linear_combination ((⊤ : F.Sub).deg - B.deg) * val_sup_add_val_inf S T

theorem missing_inf_sup {C : F.Sub} (hS : S.FinDeg) (hT : T.FinDeg) (hC : C.FinDeg) (hB : B.FinDeg) :
    missing (t.left S ⊓ t.right C) (t.left T ⊔ t.right B) = relVal C B * missing S T + relVal S T * missing C B := by
  simp only [missing_eq_total, Contact.gap_inf_sup t hS hT hC hB, Contact.total_inf_sup t hS hT hC hB]; ring

end FontaineMazurTheory.Local.NewPlaces
