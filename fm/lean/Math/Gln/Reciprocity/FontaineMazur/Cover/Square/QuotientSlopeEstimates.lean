import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Semicontinuity

noncomputable section

open MetricLattice

namespace FontaineMazurTheory.Tensor

open Bundle Cover

variable {Λ : DepthSpace} {E E' T : Bundle Λ} (t : Tensor E E' T) {U : T.Sub} {A' A : E.Sub} {B' B Z : E'.Sub}
  {s c ε M : ℝ}

abbrev productDeficit (A' A : E.Sub) (B' B : E'.Sub) (s : ℝ) : ℝ :=
  slopeDeficit Sub.deg (t.left A' ⊓ t.right B ⊔ t.left A ⊓ t.right B') (t.left A ⊓ t.right B) s

theorem finLE_sup_inf (hU : U.FinDeg) (hA : FinLE A' A) (hB : B.FinDeg) :
    FinLE (U ⊔ t.left A' ⊓ t.right B) (U ⊔ t.left A ⊓ t.right B) :=
  ⟨sup_le_sup_left (inf_le_inf_right _ (t.left_mono hA.le)) _, by fin_deg, by fin_deg⟩

theorem slopeDeficit_slab_quotient_le (hU : U.FinDeg) (hA : FinLE A' A) (hB : FinLE B' B) (hc : 0 ≤ c)
    (ge : SlopesGE Sub.deg ⊥ (t.left A ⊓ t.right B') (s - c)) :
    slopeDeficit Sub.deg (U ⊔ t.left A' ⊓ t.right B) (U ⊔ t.left A ⊓ t.right B) s ≤ t.productDeficit A' A B' B s +
      c * (val (U ⊔ t.left A ⊓ t.right B) - val (U ⊔ t.left A' ⊓ t.right B) - (val A - val A') * (val B - val B') +
        relVal (U ⊓ (t.left A ⊓ t.right B)) (t.left A' ⊔ t.right B')) := by
  have fin := t.finLE hA hB
  have ge := ge.sup_of_le (U := U ⊔ t.left A' ⊓ t.right B) (by fin_deg) bot_le
  rw [sup_comm (t.left A ⊓ _), sup_assoc] at ge
  rw [relVal, inf_assoc U, t.inf_inf_sup, inf_eq_right.2 hA.le, inf_eq_right.2 hB.le, ← t.val_sub_of_finLE hA hB,
    productDeficit]
  generalize t.left A' ⊓ t.right B ⊔ t.left A ⊓ t.right B' = Q at *
  generalize t.left A ⊓ t.right B = N at *
  have h₁ := slopeDeficit_le_add Sub.deg ge.finLE ⟨sup_le_sup_left fin.le U, by fin_deg, by fin_deg⟩ s
  have h₂ := slopeDeficit_le_of_sup_eq Sub.deg (T := U ⊔ N) fin ge.finDeg_right le_sup_right
    (by rw [sup_left_comm, sup_eq_left.2 fin.le]) s
  have h₃ := slopeDeficit_le_add_mul Sub.deg ge.finLE (sub_le_self s hc)
  rw [ge.slopeDeficit_eq] at h₃
  linarith [congrArg (c * ·) (val_sup_add_val_inf U Q), congrArg (c * ·) (val_sup_add_val_inf U N)]

theorem val_sup_inf_of_disjoint (h : Disjoint U (t.right Z)) (A : E.Sub) :
    val (U ⊔ t.left A ⊓ t.right Z) = val U + val A * val Z := by
  have := val_sup_add_val_inf U (t.left A ⊓ t.right Z)
  rwa [(h.mono_right inf_le_right).eq_bot, val_bot, add_zero, t.val_inf] at this

theorem exists_mul_slopeDeficit_le [IsSpace E] [IsSpace E'] (hA : FinLE A' A) (s : ℝ) (hM : 0 ≤ M) (pos : 0 < ε) :
    ∃ C, ∀ {U N' N : T.Sub} {Z : E'.Sub} {e : ℝ}, U.DegGE 0 → Z.DegGE (-e) → 0 < val Z → Disjoint U (t.right Z) →
      SlopesGE Sub.deg ⊥ N' (-M) → FinLE (U ⊔ N') (U ⊔ N) → dist (U ⊔ N') (U ⊔ t.left A' ⊓ t.right Z) ≤ e →
      dist (U ⊔ N) (U ⊔ t.left A ⊓ t.right Z) ≤ e →
      val Z * slopeDeficit Sub.deg A' A s ≤ slopeDeficit Sub.deg (U ⊔ N') (U ⊔ N) s + ε * val Z + C * e := by
  have := t.isNeutral
  obtain ⟨C, hC, stable⟩ := exists_deg_le_tensor (Y := A) fun _ => lt_add_of_pos_right _ pos
  refine ⟨2 * |s| + M + C + 2, fun {U N' N Z e} hU hZ posZ apart ge fin near' near => ?_⟩
  refine (le_div_iff₀' posZ).1 (FontaineMazurTheory.slopeDeficit_le hA fun Y hY h₁ h₂ => (le_div_iff₀' posZ).2 ?_)
  have mono {A B : E.Sub} (le : A ≤ B) : t.left A ⊓ t.right Z ≤ t.left B ⊓ t.right Z :=
    inf_le_inf_right _ (t.left_mono le)
  have hV : (t.left Y ⊓ t.right Z).DegGE (val Z * Y.deg - e) := ⟨by fin_deg, by
    have : val Y ≤ 1 := (val_mono le_top).trans (IsSpace.dim_eq (W := E)).le
    rw [t.deg_inf hY hZ.1]
    nlinarith [hZ.2, IsNeutral.deg_nonpos hZ.1]⟩
  have d₂ := dist_sup_sup_le_add (U ⊔ N') (U ⊔ t.left A' ⊓ t.right Z) (t.left Y ⊓ t.right Z) (t.left Y ⊓ t.right Z)
  have d₃ := dist_sup_sup_le_add (U ⊔ N) (U ⊔ t.left A ⊓ t.right Z) (t.left Y ⊓ t.right Z) (t.left Y ⊓ t.right Z)
  rw [dist_self, add_zero, sup_assoc U (_ ⊓ _)] at d₂ d₃
  rw [sup_eq_right.2 (mono h₁)] at d₂
  rw [sup_eq_left.2 (mono h₂)] at d₃
  have v₂ := (abs_val_sub_val_le ..).trans (d₂.trans near')
  have v₃ := (abs_val_sub_val_le ..).trans (d₃.trans near)
  have g₁ := (hU.sup hV).2
  have g₂ := ((ge.sup_of_le hU.1 bot_le).sup_right hV.1).le_deg
  rw [sup_comm N'] at g₂
  rw [t.val_sup_inf_of_disjoint apart] at v₂ v₃ g₂
  generalize t.left Y ⊓ t.right Z = W at *
  have fin₂ := fin.finDeg_left.sup hV.1
  have g₃ := (le_slopeDeficit Sub.deg s fin₂ le_rfl (sup_le_sup_right fin.le W)).trans
    (slopeDeficit_le_of_sup_eq Sub.deg fin fin₂ le_sup_left (by rw [← sup_assoc, sup_eq_left.2 fin.le]) s)
  have g₄ := (fin.finDeg_right.sup hV.1).degGE.inf (T := t.right Z) (b := -e)
    ⟨by fin_deg, by rw [t.deg_right hZ.1, IsSpace.dim_eq, one_mul]; exact hZ.2⟩
  have g₅ := stable t (Sub.DegGE.bot.slopesLE hZ.1 bot_le) g₄.1 (by simp) inf_le_right
  have d₄ := dist_inf_inf_le_add (U ⊔ N ⊔ W) (U ⊔ t.left A ⊓ t.right Z) (t.right Z) (t.right Z)
  rw [dist_self, add_zero] at d₄
  replace d₄ := d₄.trans (d₃.trans near)
  rw [sup_comm U (_ ⊓ _), sup_inf_assoc_of_le U inf_le_right, apart.eq_bot, sup_bot_eq] at d₄
  simp only [map_bot, Sub.deg_bot, val_bot, bot_sup_eq] at g₅
  have times {x : ℝ} (h : |x| ≤ e) := abs_le.1 ((abs_mul s x).trans_le (mul_le_mul_of_nonneg_left h (abs_nonneg s)))
  linarith [g₄.2, mul_le_mul_of_nonneg_left d₄ hC, mul_le_mul_of_nonneg_left (le_of_abs_le v₂) hM, (times v₂).2, (times v₃).1]

end FontaineMazurTheory.Tensor
