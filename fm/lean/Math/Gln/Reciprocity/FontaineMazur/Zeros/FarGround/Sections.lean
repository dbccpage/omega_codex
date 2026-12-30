import Gln.Reciprocity.FontaineMazur.Zeros.FarGround.Values

noncomputable section

open MeasureTheory MetricLattice

namespace FontaineMazurTheory.Zeros.Far

open Cover Bundle

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {E : Bundle Λ} [IsSpace E] {Q : Form K}
  {c : Chart Λ (volume : Measure (Pt K))} {old far old' far' : (Pt K → ℝ) → E.Sub} {P F : Pt K → ℝ} {U Y : E.Sub}

theorem IsFar.val_le_sections (h : IsFar c Q old far) (t : Tensor E E E) (hP : IsTestDivisor P) (hU : U.DegGE 0)
    (le : U ≤ t.left (old P)) (hY : Y.FinDeg) (v : HasValues (fun D => t.left (far D)) U (t.right Y)) :
    val U ≤ sections ⊥ Y (1 - deg P) := by
  simpa [sections, relVal] using h.relVal_right_le ((h.vanishes t (Z := ⊥) hP.isBump le_rfl).mono (le.trans le_sup_left))
    hP.isBump (.of_hasValues v) hU ⟨.bot, by simp⟩ hY bot_le

theorem IsFar.relVal_square_le (h : IsFar c Q old far) (h' : IsFar c Q old' far') (t : Tensor E E E) (hF : IsSlight F)
    (hU : U.DegGE 0) (hY : Y.FinDeg) (le : far' F ≤ Y) (v : HasValues (fun D => t.left (far D)) U (t.right Y)) :
    relVal U (square (fun D => t.left (old D)) (fun D => t.right (old' D)) F) ≤ sections (far' F) Y 1 := by
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨M, slopes⟩ := h'.exists_slopesLE_top hF
  obtain ⟨U', hU', v', cost⟩ := h.exists_values (a := M)
    ((h.vanishes t (Z := far' F) .zero le_rfl).mono (U' := U) (by simp [h.riemannRoch_copy.zero])) .zero (.of_hasValues v) hU
    ⟨le, slopes.finDeg_left, hY, fun hX ge _ => slopes.bound hX ge le_top⟩ (h'.hasOldFibres hF) pos
  refine (relVal_mono le_rfl (b' := _) (b := _) (?_ : U' ≤ _)).trans (by simpa [sections] using cost)
  simp only [square, le_iInf_iff]
  exact fun D D' hD hD' fits => h.le_of_values v' hU' (h'.degGE _) hD (h'.red_far_le hD' hF.1.isBump hD fits)

end FontaineMazurTheory.Zeros.Far
