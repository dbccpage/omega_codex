import Gln.Reciprocity.FontaineMazur.Ground.Slope.HarderNarasimhanSteps

noncomputable section

open Set Filter Topology MetricLattice

namespace FontaineMazurTheory

open Bundle

variable {Λ : DepthSpace} {E : Bundle Λ} {f g : E.Sub → ℝ} {S' S T' T X U K : E.Sub} {a b c s t ε η : ℝ}
  {δ : Λ}

namespace Morphism

theorem refl (f : E.Sub → ℝ) [IsDegree f] (S K : E.Sub) : Morphism f f S K 0 0 :=
  fun _ _ hX hU _ _ => by linarith [IsDegree.supermodular f hX hU]

theorem of_lengthMod_le (hδ : 0 ≤ δ) (h : lengthMod δ S K ≤ η) : Morphism Sub.deg Sub.deg S K (size δ) η :=
  fun X U hX hU p q => by linarith [liouville hX hU hδ, contact.eq_1 δ X U, lengthMod_mono (le_refl δ) p q]

theorem of_red_le (hδ : 0 ≤ δ) (h : S.red δ ≤ K.red δ) : Morphism Sub.deg Sub.deg S K (size δ) 0 :=
  of_lengthMod_le hδ (lengthMod_eq_zero_iff.2 h).le

theorem of_mapLength_le {Y Z : E.Lat} (h : mapLength S Y K Z ≤ η) : Morphism Y.deg Z.deg S K 0 η :=
  fun X U hX hU p q => by
    linarith [Y.deg_add_deg_le_mapLength Z hX hU, mapLength_mono p (le_refl Y) q (le_refl Z)]

theorem _root_.FontaineMazurTheory.MapsInto.morphism {Y Z : E.Lat} (h : MapsInto S Y K Z) : Morphism Y.deg Z.deg S K 0 0 :=
  of_mapLength_le (mapLength_nonpos_iff.2 h)

theorem of_lat_le {Y Z : E.Lat} (h : Y ≤ Z) (S K : E.Sub) : Morphism Y.deg Z.deg S K 0 0 :=
  (mapsInto_of_lat_le h S K).morphism

theorem of_relVal_cut_le {Y Z Y' : E.Lat} (h : relVal (S.cut Y Z) (K.cut Y' Z) ≤ η) :
    Morphism Y.deg Z.deg S K 0 η := of_mapLength_le <| by
  rw [mapLength_eq (Y' := Y' ⊔ (Y ⊔ Z)) le_rfl (by order) (by order)]
  exact (relVal_mono le_rfl (Sub.cut_mono le_rfl le_sup_left le_rfl)).trans h

theorem mono {c' η' : ℝ} (m : Morphism f g S K c η) (h₁ : X ≤ S) (h₂ : K ≤ U) (h₃ : c' ≤ c) (h₄ : η ≤ η') :
    Morphism f g X U c' η' := fun A B hA hB p q => by
  nlinarith [m hA hB (p.trans h₁) (h₂.trans q), relVal_nonneg A B]

theorem shift {f' g' : E.Sub → ℝ} (m : Morphism f g S K c η) (hf : ∀ X, f' X = f X + a * val X)
    (hg : ∀ X, g' X = g X + b * val X) : Morphism f' g' S K (c + b - a) η := fun X U hX hU p q => by
  simp only [hf, hg]
  linear_combination m hX hU p q + b * relVal_eq_val_sup_sub X U - a * relVal.eq_1 X U

theorem of_mapLength_vadd_le {Z : E.Lat} (h : mapLength S E.o K (δ +ᵥ Z) ≤ η) :
    Morphism Sub.deg Z.deg S K (-size δ) η := by
  simpa using (of_mapLength_le h).shift (a := 0) (b := -size δ) (f' := Sub.deg) (g' := Z.deg) (by simp) (by simp)

theorem le_deg_sup (m : Morphism f g S K c η) (h : SlopesGE f S' S a) (hK : K.FinDeg) (le : S' ≤ K) :
    (a + c) * relVal S K - η ≤ g (S ⊔ K) - g K := by
  linear_combination m h.3 hK le_rfl le_rfl + h.bound (h.3.inf hK) (le_inf h.1 le) inf_le_left + a * relVal.eq_1 S K

theorem le_deg_inf (m : Morphism f g S K c η) (h : SlopesLE g K T b) (hS : S.FinDeg) (le : S ≤ T) :
    f S - f (S ⊓ K) ≤ (b - c) * relVal S K + η := by
  linear_combination m hS h.2 le_rfl le_rfl + h.bound (hS.sup h.2) le_sup_right (sup_le le h.1) -
    b * relVal_eq_val_sup_sub S K

theorem slopesGE (m : Morphism f g S K c 0) (h : SlopesGE f S' S a) (hK : K.FinDeg) (le : S' ≤ K) :
    SlopesGE g K (S ⊔ K) (a + c) := by
  refine ⟨le_sup_right, hK, by fin_deg, fun {Y} hY p q => ?_⟩
  rw [show S ⊔ K = S ⊔ Y by order, ← relVal_eq_val_sup_sub]
  simpa using (m.mono le_rfl p le_rfl le_rfl).le_deg_sup h hY (le.trans p)

theorem slopesLE (m : Morphism f g S K c 0) (h : SlopesLE g K T b) (hS : S.FinDeg) (le : S ≤ T) :
    SlopesLE f (S ⊓ K) S (b - c) := by
  refine ⟨inf_le_left, by fin_deg, hS, fun {Y} hY p q => ?_⟩
  rw [show S ⊓ K = Y ⊓ K by order]
  simpa only [add_zero, relVal] using (m.mono q le_rfl le_rfl le_rfl).le_deg_inf h hY (q.trans le)

theorem relVal_le (m : Morphism f g S K c η) (h : SlopesGE f S' S a) (h' : SlopesLE g K T b) (h₁ : S' ≤ K)
    (h₂ : S ≤ T) : (a + c - b) * relVal S K ≤ η := by
  linear_combination m.le_deg_sup h h'.2 h₁ + h'.bound (h.3.sup h'.2) le_sup_right (sup_le h₂ h'.1) -
    b * relVal_eq_val_sup_sub S K

theorem le_of_lt (m : Morphism f g S K c 0) (h : SlopesGE f S' S a) (h' : SlopesLE g K T b) (h₁ : S' ≤ K)
    (h₂ : S ≤ T) (lt : b < a + c) : S ≤ K := relVal_nonpos_iff.1 (by nlinarith [m.relVal_le h h' h₁ h₂])

theorem le_harderNarasimhanStep (m : Morphism f g S K c 0) (h : SlopesGE f S' S a) (h' : FinLE K T) (h₁ : S' ≤ K)
    (h₂ : S ≤ T) : S ≤ harderNarasimhanStep g K T (a + c) :=
  le_sup_left.trans ((m.slopesGE h h'.2 h₁).le_harderNarasimhanStep (sup_le h₂ h'.1))

theorem harderNarasimhanStep_le (m : Morphism f g S K c 0) (h' : FinLE K T) (h₁ : S' ≤ K) (h₂ : S ≤ T) (t : ℝ) :
    harderNarasimhanStep f S' S t ≤ harderNarasimhanStep g K T (t + c) :=
  sSup_le fun _ p => (m.mono p.1 le_rfl le_rfl le_rfl).le_harderNarasimhanStep p.2 h' h₁ (p.1.trans h₂)

theorem slopeExcess_le [IsDegree g] (m : Morphism f g S K c η) (hS : S.FinDeg) (h' : FinLE K T) (le : S ≤ T) (t : ℝ) :
    slopeExcess f (S ⊓ K) S t ≤ slopeExcess g K T (t + c) + η :=
  FontaineMazurTheory.slopeExcess_le ⟨inf_le_left, by fin_deg, hS⟩ fun Y hY p q => by
    rw [show S ⊓ K = Y ⊓ K by order]
    linear_combination m hY h'.2 q le_rfl + t * relVal.eq_1 Y K - (t + c) * relVal_eq_val_sup_sub Y K +
      le_slopeExcess g (t + c) (hY.sup h'.2) le_sup_right (sup_le (q.trans le) h'.1)

theorem slopeDeficit_le [IsDegree f] (m : Morphism f g S K c η) (h : FinLE S' S) (hK : K.FinDeg) (le : S' ≤ K) (t : ℝ) :
    slopeDeficit g K (S ⊔ K) (t + c) ≤ slopeDeficit f S' S t + η :=
  FontaineMazurTheory.slopeDeficit_le ⟨le_sup_right, hK, by fin_deg⟩ fun Y hY p q => by
    rw [show S ⊔ K = S ⊔ Y by order]
    linear_combination m h.3 hY le_rfl p + t * relVal.eq_1 S Y - (t + c) * relVal_eq_val_sup_sub S Y +
      le_slopeDeficit f t (h.3.inf hY) (le_inf h.1 (le.trans p)) inf_le_left

theorem relVal_le_add [IsDegree f] [IsDegree g] (m : Morphism f g S K c η) (h : FinLE S' S) (h' : FinLE K T)
    (h₁ : S' ≤ K) (h₂ : S ≤ T) (a b : ℝ) :
    (a + c - b) * relVal S K ≤ slopeDeficit f S' S a + slopeExcess g K T b + η := by
  linear_combination m h.3 h'.2 le_rfl le_rfl + a * relVal.eq_1 S K - b * relVal_eq_val_sup_sub S K +
    le_slopeDeficit f a (h.3.inf h'.2) (le_inf h.1 h₁) inf_le_left +
    le_slopeExcess g b (h.3.sup h'.2) le_sup_right (sup_le h₂ h'.1)

end Morphism

variable (f) [IsDegree f]

theorem slopeExcess_le_of_inf_eq (hS : S.FinDeg) (h : FinLE T' T) (le : S ≤ T) (e : S ⊓ T' = S') (t : ℝ) :
    slopeExcess f S' S t ≤ slopeExcess f T' T t := by
  simpa [e] using (Morphism.refl f S T').slopeExcess_le hS h le t

theorem slopeDeficit_le_of_sup_eq (h : FinLE S' S) (hT : T'.FinDeg) (le : S' ≤ T') (e : S ⊔ T' = T) (t : ℝ) :
    slopeDeficit f T' T t ≤ slopeDeficit f S' S t := by
  simpa [e] using (Morphism.refl f S T').slopeDeficit_le h hT le t

theorem slopeExcess_inf_le (h : FinLE S' S) (h' : FinLE T' S) (t : ℝ) :
    slopeExcess f (S' ⊓ T') S t ≤ slopeExcess f S' S t + slopeExcess f T' S t := by
  linarith [slopeExcess_le_add f ⟨inf_le_left, h.2.inf h'.2, h.2⟩ h t, slopeExcess_le_of_inf_eq f h.2 h' h.1 rfl t]

theorem slopeDeficit_sup_le (h : FinLE S' S) (h' : FinLE S' T) (t : ℝ) :
    slopeDeficit f S' (S ⊔ T) t ≤ slopeDeficit f S' S t + slopeDeficit f S' T t := by
  linarith [slopeDeficit_le_add f h' ⟨le_sup_right, h'.3, h.3.sup h'.3⟩ t, slopeDeficit_le_of_sup_eq f h h'.3 h'.1 rfl t]

end FontaineMazurTheory
