import Gln.Reciprocity.FontaineMazur.Fibres.MapsToJets

noncomputable section

open MetricLattice RealFiltration

namespace FontaineMazurTheory.Local.BasePoints

open Bundle FontaineMazurTheory.Fibres

variable {Λ : DepthSpace} {S W Q : Bundle Λ} (τ : Tensor S W Q) {M P : Q.Sub} {X X' : S.Sub} {Y Z : W.Lat}
  {δ δ₀ η : Λ} {σ : ℝ}

theorem mapLength_inf_le : mapLength M Q.o (τ.left X) (τ.lat S.o (Y ⊓ Z)) ≤
    mapLength M Q.o (τ.left X) (τ.lat S.o Y) + mapLength M Q.o (τ.left X) (τ.lat S.o Z) := by
  have eq {U} (ge : Y ⊓ Z ≤ U) (le : U ≤ Y ⊔ Z) : mapLength M Q.o (τ.left X) (τ.lat S.o U) =
      relVal (M.cut Q.o (τ.lat S.o (Y ⊓ Z))) ((τ.left X).cut (τ.lat S.o (Y ⊔ Z ⊔ W.o)) (τ.lat S.o U)) :=
    mapLength_eq (lat_mono τ _ ge) (τ.lat_o.ge.trans (lat_mono τ _ le_sup_right))
      (lat_mono τ _ (le_sup_of_le_left le)) _ _
  rw [eq le_rfl inf_le_sup, cut_left_inf (le_sup_of_le_left le_sup_left) (le_sup_of_le_left le_sup_right),
    eq inf_le_left le_sup_left, eq inf_le_right le_sup_right]
  exact relVal_inf_le ..

variable {τ} in
theorem mapLength_twist_le (maps : Maps τ M X Y) (hδ : 0 ≤ δ) (ge : -δ₀ +ᵥ W.o ≤ Y) :
    mapLength M Q.o (τ.left X) (τ.lat S.o ((δ ⊓ δ₀ - δ) +ᵥ Y)) ≤ lengthMod δ M (τ.left X) := by
  have le : Y ⊓ (-δ +ᵥ W.o) ≤ (δ ⊓ δ₀ - δ) +ᵥ Y := by
    rw [inf_sub, sub_self, Lat.inf_vadd, zero_vadd]
    refine inf_le_inf_left _ ?_
    calc -δ +ᵥ W.o = (δ₀ - δ) +ᵥ (-δ₀ +ᵥ W.o) := by rw [vadd_vadd]; congr 1; abel
      _ ≤ _ := by rw [← inf_eq_left, ← Lat.vadd_inf, inf_eq_left.2 ge]
  refine (mapLength_mono le_rfl le_rfl le_rfl (lat_mono τ _ le)).trans ((mapLength_inf_le τ).trans ?_)
  rw [mapLength_eq_zero_iff.2 maps, zero_add, τ.lat_vadd, τ.lat_o, mapLength_o hδ]

variable [W.IsNeutral]

theorem deg_le_of_jets (hJ : SlopesLE Sub.deg X' X σ) (fin : P.FinDeg) (ge : τ.left X' ≤ P) (le : P ≤ τ.left X)
    (a b : ℝ) : (τ.lat S.o Y).deg P - (τ.lat S.o Y).deg (τ.left X') - (σ + a) * (val P - val (τ.left X')) +
      (b - a) * relVal (τ.left X ⊓ τ.right (Y.hn.step b)) P ≤ (val X - val X') * slopeExcess Y.deg ⊥ ⊤ a := by
  have J : FinLE X' X := ⟨hJ.le, hJ.finDeg_left, hJ.finDeg_right⟩
  have hZ : FinLE (Y.hn.step b) ⊤ := ⟨le_top, Y.finDeg_step_harderNarasimhan b, .top⟩
  have top := slopeExcess_eq_harderNarasimhanStep Y.deg .bot_top b
  rw [← Y.step_harderNarasimhan] at top
  generalize Y.hn.step b = Z at *
  have rest : slopeExcess Y.deg Z ⊤ a ≤ slopeExcess Y.deg ⊥ ⊤ a - (Y.deg Z - a * val Z) :=
    slopeExcess_le hZ fun U hU _ _ => by
      have := le_slopeExcess Y.deg a hU bot_le le_top
      simp only [Lat.deg_bot, Bundle.val_bot] at this
      linarith
  have h₁ := τ.slopeExcess_le Sub.deg Y.deg J .bot_top σ b
  have h₂ := τ.slopeExcess_le Sub.deg Y.deg J hZ σ a
  have v₁ := τ.val_sub_of_finLE J .bot_top
  have v₂ := τ.val_sub_of_finLE J hZ
  have hU := τ.finLE J hZ
  simp only [map_top, map_bot, inf_top_eq, inf_bot_eq, sup_bot_eq, hJ.slopeExcess_eq, top, Lat.deg_bot,
    Bundle.val_bot] at h₁ h₂ v₁ v₂ hU
  rw [← relVal_sup_eq_of_le ge, sup_comm, relVal]
  have geU : τ.left X' ≤ τ.left X' ⊔ τ.left X ⊓ τ.right Z := le_sup_left
  generalize τ.left X' ⊔ τ.left X ⊓ τ.right Z = U at *
  have k₁ := le_slopeExcess (τ.lat S.o Y).deg (σ + b) (hU.finDeg_left.inf fin) (le_inf geU ge) (inf_le_right.trans le)
  have k₂ := le_slopeExcess (τ.lat S.o Y).deg (σ + a) (hU.finDeg_left.sup fin) le_sup_left (sup_le hU.le le)
  have k₃ := (τ.lat S.o Y).deg_supermodular hU.finDeg_left fin
  have k₄ := mul_le_mul_of_nonneg_left rest (sub_nonneg.2 (val_mono hJ.le))
  linear_combination h₁ + h₂ + k₁ + k₂ + k₃ + k₄ + (σ + a) * val_sup_add_val_inf U P + (b - a) * (v₁ - v₂)

variable {τ} in
theorem deg_leading_le (dim : W.dim = 1) (hJ : SlopesLE Sub.deg X' X σ) (fin : M.FinDeg) (le : M ≤ τ.left X)
    (maps : Maps τ M X' (η +ᵥ Y)) (hδ : 0 ≤ δ) (ge : -δ₀ +ᵥ W.o ≤ η +ᵥ Y) {a b w e : ℝ} (gap : size δ ≤ b - a)
    (he : 0 ≤ e) (sum : σ + a + size η + size (δ ⊓ δ₀) + w ≤ e) :
    M.deg + w * val M - ((M ⊓ τ.left X').deg + w * val (M ⊓ τ.left X')) +
      relVal ((τ.left X ⊓ τ.right (Y.hn.step b)).red δ) (M.red δ ⊔ (τ.left X').red δ) ≤
      (val X - val X') * (slopeExcess Y.deg ⊥ ⊤ a + e) := by
  have fin' := τ.finDeg_left hJ.finDeg_left
  have le' : M ⊔ τ.left X' ≤ τ.left X := sup_le le (OrderHomClass.mono _ hJ.le)
  have h₁ := deg_le_of_jets τ (Y := Y) hJ (fin.sup fin') le_sup_right le' a b
  have h₂ := Lat.deg_add_deg_le_mapLength Q.o (τ.lat S.o ((δ ⊓ δ₀ - δ) +ᵥ η +ᵥ Y)) fin fin'
  grw [mapLength_twist_le maps hδ ge] at h₂
  simp only [τ.lat_vadd, Lat.vadd_deg, Lat.o_deg, size_sub] at h₂
  generalize τ.left X ⊓ τ.right (Y.hn.step b) = Z at *
  have h₃ := relVal_triangle (Z.red δ) ((M ⊔ τ.left X').red δ) (M.red δ ⊔ (τ.left X').red δ)
  rw [relVal_red_sup hδ, contact, ← lengthMod, relVal_eq_val_sup_sub M] at h₃
  have h₄ := contact_nonneg hδ Z (M ⊔ τ.left X')
  rw [contact] at h₄
  have h₅ := mul_le_mul_of_nonneg_right gap (relVal_nonneg Z (M ⊔ τ.left X'))
  have m : val (M ⊔ τ.left X') - val (τ.left X') ≤ val X - val X' := by simpa [dim] using val_mono le'
  have h₆ := mul_le_mul sum m (sub_nonneg.2 (val_mono le_sup_right)) he
  linear_combination h₁ + h₂ + h₃ + h₄ + h₅ + h₆ - w * val_sup_add_val_inf M (τ.left X')

end FontaineMazurTheory.Local.BasePoints
