import Gln.Reciprocity.FontaineMazur.Zeros.FarGround.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Tensor
import Gln.Reciprocity.FontaineMazur.Ground.Product.DisjointFactors

open MetricLattice

namespace FontaineMazurTheory.Zeros.Koszul

open Bundle

variable {Λ : DepthSpace} {E : Bundle Λ} {X Y N T : E.Sub} {e : ℝ}

theorem le_sections (hX : X.FinDeg) (le : X ≤ Y) : X.deg + e * val X ≤ sections ⊥ Y e := by
  simpa [sections] using le_slopeExcess Sub.deg (-e) hX bot_le le

theorem exists_sections_eq (hY : Y.FinDeg) (e : ℝ) : ∃ X ≤ Y, X.FinDeg ∧ sections ⊥ Y e = X.deg + e * val X :=
  ⟨harderNarasimhanStep Sub.deg ⊥ Y (-e), harderNarasimhanStep_le, finDeg_harderNarasimhanStep, by
    simpa [sections] using slopeExcess_eq_harderNarasimhanStep Sub.deg (.bot hY) (-e)⟩

theorem sections_mono (hX : X.FinDeg) (le : X ≤ Y) : sections ⊥ X e ≤ sections ⊥ Y e := by
  obtain ⟨Z, h, fin, eq⟩ := exists_sections_eq hX e
  exact eq.trans_le (le_sections fin (h.trans le))

@[simp] theorem sections_bot : sections ⊥ (⊥ : E.Sub) e = 0 := (SlopesLE.refl .bot).slopeExcess_eq

theorem sections_supermodular (hX : X.FinDeg) (hY : Y.FinDeg) :
    sections ⊥ X e + sections ⊥ Y e ≤ sections ⊥ (X ⊔ Y) e + sections ⊥ (X ⊓ Y) e := by
  obtain ⟨A, hA, finA, eqA⟩ := exists_sections_eq hX e
  obtain ⟨B, hB, finB, eqB⟩ := exists_sections_eq hY e
  linarith [le_sections (e := e) (finA.sup finB) (sup_le_sup hA hB), le_sections (e := e) (finA.inf finB) (inf_le_inf hA hB),
    IsDegree.supermodular Sub.deg finA finB, congrArg (e * ·) (val_sup_add_val_inf A B)]

theorem sections_le_add (hX : X.FinDeg) (h : FinLE N T) (le : X ≤ T) :
    sections ⊥ X e ≤ sections ⊥ (X ⊓ N) e + sections N T e := by
  have fin := hX.inf h.finDeg_left
  exact (slopeExcess_le_add Sub.deg (.bot fin) ⟨inf_le_left, fin, hX⟩ _).trans
    (add_le_add le_rfl (slopeExcess_le_of_inf_eq Sub.deg hX h le rfl _))

variable [E.IsNeutral]

theorem sections_le_of_le_sup (hX : X.FinDeg) (hY : Y.FinDeg) (hN : N.DegGE 0) (hT : T.DegGE 0) (apart : N ⊓ T = ⊥)
    (inside : Y ≤ T) (le : X ≤ Y ⊔ N) : sections ⊥ X e ≤ sections ⊥ (X ⊓ N) e + sections ⊥ Y e := by
  have fin : FinLE N (Y ⊔ N) := ⟨le_sup_right, hN.1, hY.sup hN.1⟩
  refine (sections_le_add hX fin le).trans (add_le_add le_rfl (slopeExcess_le fin fun Z hZ ge le => ?_))
  have h₁ : Z ⊓ T ≤ Y := (inf_le_inf_right _ le).trans (by rw [sup_inf_assoc_of_le _ inside, apart, sup_bot_eq])
  have h₂ : Z ⊔ T = N ⊔ T := by order
  have v : val Z - val N = val (Z ⊓ T) := by
    have := val_sup_add_val_inf N T
    rw [apart, Bundle.val_bot, ← h₂] at this
    linarith [val_sup_add_val_inf Z T]
  rw [v]
  linarith [le_sections (e := e) (hZ.inf hT.1) h₁, IsDegree.supermodular Sub.deg hZ hT.1, hN.2, hT.2,
    IsNeutral.deg_nonpos (hZ.sup hT.1)]

theorem sections_neutral (hN : N.DegGE 0) (hT : T.DegGE 0) (le : N ≤ T) (he : 0 ≤ e) :
    sections N T e = e * (val T - val N) := by
  refine le_antisymm (slopeExcess_le ⟨le, hN.1, hT.1⟩ fun Z hZ _ h => ?_) ?_
  · linarith [hN.2, IsNeutral.deg_nonpos hZ, mul_le_mul_of_nonneg_left (val_mono h) he]
  · refine le_trans ?_ (le_slopeExcess Sub.deg (-e) hT.1 le le_rfl)
    linarith [hT.2, IsNeutral.deg_nonpos hN.1]

theorem sections_eq_val (hT : T.DegGE 0) (he : 0 ≤ e) : sections ⊥ T e = e * val T := by
  simpa using sections_neutral ⟨.bot, by simp⟩ hT bot_le he

theorem neutral_sup (hX : X.DegGE 0) (hY : Y.DegGE 0) : (X ⊔ Y).DegGE 0 :=
  ⟨hX.1.sup hY.1, by linarith [hX.2, hY.2, IsDegree.supermodular Sub.deg hX.1 hY.1, IsNeutral.deg_nonpos (hX.1.inf hY.1)]⟩

theorem neutral_inf (hX : X.DegGE 0) (hY : Y.DegGE 0) : (X ⊓ Y).DegGE 0 :=
  ⟨hX.1.inf hY.1, by linarith [hX.2, hY.2, IsDegree.supermodular Sub.deg hX.1 hY.1, IsNeutral.deg_nonpos (hX.1.sup hY.1)]⟩

theorem sections_tensor {F P : Bundle Λ} (t : Tensor E F P) (hN : N.DegGE 0) {V : F.Sub} (hV : V.FinDeg) :
    sections ⊥ (t.left N ⊓ t.right V) e = val N * sections ⊥ V e := by
  refine le_antisymm ?_ ?_
  · simpa [sections, (SlopesLE.of_neutral hN.1).slopeExcess_eq] using
      t.slopeExcess_le Sub.deg Sub.deg (.bot hN.1) (.bot hV) 0 (-e)
  · obtain ⟨A, le, fin, eq⟩ := exists_sections_eq hV e
    refine le_trans ?_ (le_sections (X := t.left N ⊓ t.right A) (by fin_deg) (inf_le_inf_left _ (t.right_mono le)))
    rw [eq, t.deg_inf hN.1 fin, t.val_inf]
    linarith [mul_nonneg (CompleteMetricLattice.val_nonneg A) hN.2]

end FontaineMazurTheory.Zeros.Koszul
