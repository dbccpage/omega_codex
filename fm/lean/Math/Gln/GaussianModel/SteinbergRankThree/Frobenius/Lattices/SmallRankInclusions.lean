import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.LawOfLargeNumbers
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Extension

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology ValuedField
noncomputable section

variable {K K' : Lin} [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K'] {ι κ : Type} [Finite ι] [Finite κ]

namespace IsScalingEmbedding
variable {σ : SitedFieldEmbedding K K'} {c : ℝ} (h : IsScalingEmbedding σ c) (Y Z : K.Mod ι)

@[simp] theorem apart_mod (Z : K.Mod κ) : Apart (h.mod Y) (h.mod Z) ↔ Apart Y Z := by simp [ValuedField.Apart]

@[simp] theorem mod_smul (I : K.Mod Unit) : h.mod (I • Y) = h.mod I • h.mod Y := by
  by_cases a : Apart I Y
  · obtain ⟨R, r, rfl⟩ := a.symm.exists_image
    have : Apart (sub (σ R)) (h.mod I) := by rwa [← h.mod_sub, apart_mod]
    rw [h.mod_relImage, smul_relImage, smul_relImage]; simp
  · rw [smul_of_not_apart a, smul_of_not_apart (by simpa)]; simp

@[simp] theorem mod_mul (I J : K.Mod Unit) : h.mod (I * J) = h.mod I * h.mod J := h.mod_smul J I

@[simp] theorem freeRk_mod : freeRk (h.mod Y) = freeRk Y := by simp [freeRk]

@[simp] theorem gens_mod : gens (h.mod Y) (h.mod Z) = gens Y Z := by
  obtain ⟨R, e⟩ := exists_image Y
  have a := gens_relImage e Z 0
  have b := gens_relImage ((h.mod_relImage R).symm.trans (congrArg _ e)) (h.mod Z) 0
  rw [twist_zero] at a b
  rw [a, b, ← h.mod_sub, ← Hom.map_relPreimage, lead_mod, ← Hom.map_map, Emb.rk_eq, Emb.rk_eq, zero_mul]

end IsScalingEmbedding

namespace ValuedField
variable {W X Y Z : K.Mod ι} {e : ℝ}

def lack (X Z : K.Mod ι) : ℝ := ⨆ Y : Set.Iic X, gens Y.1 Z

theorem gens_le_lack (l : Y ≤ X) (Z : K.Mod ι) : gens Y Z ≤ lack X Z :=
  le_ciSup (f := fun Y : Set.Iic X => gens Y.1 Z) ⟨rk (span X), Set.forall_mem_range.2 fun Y => (gens_le_rk ..).trans (by gcongr; exact Y.2)⟩ ⟨Y, l⟩

theorem lack_le (h : ∀ Y ≤ X, gens Y Z ≤ e) : lack X Z ≤ e := ciSup_le fun Y => h _ Y.2

@[simp] theorem lack_nonneg (X Z : K.Mod ι) : 0 ≤ lack X Z := (gens_nonneg X Z).trans (gens_le_lack le_rfl Z)

@[gcongr] theorem lack_mono (l : X ≤ Y) (l' : Z ≤ W) : lack X W ≤ lack Y Z := lack_le fun _ h => (gens_anti _ l').trans (gens_le_lack (h.trans l) Z)

theorem lack_eq_gens (X Z : K.Mod ι) (w : X ≲ Z ⊔ ball 0 := by within) : lack X Z = gens X Z :=
  (lack_le fun _ l => gens_mono l le_rfl w).antisymm (gens_le_lack le_rfl Z)

theorem lack_of_le (l : X ≤ Z) : lack X Z = 0 := by rw [lack_eq_gens X Z, gens_of_le l]

@[simp] theorem lack_self (X : K.Mod ι) : lack X X = 0 := lack_of_le le_rfl

theorem lack_triangle (X Y Z : K.Mod ι) : lack X Z ≤ lack X Y + lack Y Z := lack_le fun V l => by
  have := gens_sup_le V (V ⊓ Y) Z
  rw [sup_inf_self] at this
  grw [this, gens_anti V le_sup_left, gens_inf, gens_le_lack l, gens_le_lack inf_le_right]

theorem lack_map (f : Mat ι κ) (X : K.Mod ι) (Z : K.Mod κ) : lack (X.map f) Z = lack X (Z.comap f) := by
  refine le_antisymm (lack_le fun Y l => ?_) (lack_le fun Y l => gens_map f Y Z ▸ gens_le_lack (by gcongr) Z)
  rw [show Y = (X ⊓ Y.comap f).map f by rw [map_inf_comap, inf_eq_right.2 l], gens_map]
  exact gens_le_lack inf_le_left _

@[simp] theorem lack_inf (X Z : K.Mod ι) : lack X (X ⊓ Z) = lack X Z :=
  le_antisymm (lack_le fun Y l => by grw [← gens_le_lack l, ← gens_inf Y Z]; exact gens_anti _ (by gcongr)) (by gcongr; simp)

@[simp] theorem lack_sup (X Z : K.Mod ι) : lack (X ⊔ Z) Z = lack X Z := by
  refine le_antisymm (lack_le fun Y l => ?_) (by gcongr; simp)
  have : Y ⊔ Z = (Y ⊔ Z) ⊓ X ⊔ Z := by rw [inf_sup_assoc_of_le _ le_sup_right]; order
  rw [← gens_sup, this, gens_sup]; exact gens_le_lack inf_le_right _

theorem lack_sup_right (X Y Z : K.Mod ι) : lack (X ⊔ Z) (Y ⊔ Z) ≤ lack X Y :=
  (lack_mono (Y := X ⊔ (Y ⊔ Z)) (by order) le_rfl).trans (by rw [lack_sup]; gcongr; simp)

theorem lack_inf_right (X Y Z : K.Mod ι) : lack (X ⊓ Z) (Y ⊓ Z) ≤ lack X Y :=
  (lack_mono (Z := X ⊓ Z ⊓ Y) le_rfl (by order)).trans (by rw [lack_inf]; gcongr; simp)

theorem lack_sup_le (X Y Z : K.Mod ι) : lack (X ⊔ Y) Z ≤ lack X Z + lack Y Z := by
  grw [lack_triangle (X ⊔ Y) (Z ⊔ Y) Z, lack_sup_right, sup_comm Z, lack_sup]

theorem lack_sup_of_le (l : Y ≤ Z) (X : K.Mod ι) : lack (X ⊔ Y) Z = lack X Z := by rw [← lack_sup, sup_assoc, sup_eq_right.2 l, lack_sup]

theorem lack_map_le (f : Mat ι κ) (X Z : K.Mod ι) : lack (X.map f) (Z.map f) ≤ lack X Z := by
  rw [lack_map]; exact lack_mono le_rfl (map_le_iff.1 le_rfl)

theorem lack_comap_le (f : Mat κ ι) (X Z : K.Mod ι) : lack (X.comap f) (Z.comap f) ≤ lack X Z := by
  rw [← lack_map]; exact lack_mono (map_le_iff.2 le_rfl) le_rfl

theorem lack_relImage_le (R : K.Mod (ι ⊕ κ)) (X Z : K.Mod ι) : lack (R.relImage X) (R.relImage Z) ≤ lack X Z :=
  (lack_map_le ..).trans ((lack_inf_right ..).trans (lack_comap_le ..))

theorem lack_relPreimage_le (R : K.Mod (κ ⊕ ι)) (X Z : K.Mod ι) : lack (R.relPreimage X) (R.relPreimage Z) ≤ lack X Z := by
  simpa using lack_relImage_le R.relSymm X Z

@[simp] theorem lack_twist (t : ℝ) (X Z : K.Mod ι) : lack (twist t X) (twist t Z) = lack X Z := by
  have k (t) (X Z : K.Mod ι) : lack X Z ≤ lack (twist t X) (twist t Z) := lack_le fun Y l => gens_twist t Y Z ▸ gens_le_lack (by gcongr) _
  exact le_antisymm (by simpa [twist_twist, twist_zero] using k (-t) (twist t X) (twist t Z)) (k ..)

theorem lack_le_excess_span (X : K.Mod ι) (A : K.Sub ι) : lack X (sub A) ≤ exc (span X) A := lack_le fun Y l => by
  grw [← gens_sup, gens_le_fibreRank, freeRk, ← le_core_iff.2 (le_sup_right (a := Y) (b := sub A)), l]
  simp [exc]

@[simp] theorem lack_sub (B A : K.Sub ι) : lack (sub B) (sub A) = exc B A := by
  refine le_antisymm (by simpa using lack_le_excess_span (sub B) A) (le_trans ?_ (gens_le_lack (lat_le_sub B) _))
  rw [gens_lat, ← Hom.map_inf, fib_sub, inf_comm]; simp only [Spec.rk_eq]; linarith [rk_sup_add_inf B A, show exc B A = rk (B ⊔ A) - rk A from rfl]

theorem gens_sup_twist (X Z : K.Mod ι) {t : ℝ} (p : 0 < t) : gens X (Z ⊔ twist t X) = gens X Z :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_gens ..) (tendsto_gens ..) <| by
    filter_upwards [Ioc_mem_nhdsGT p] with s h
    rw [sup_assoc, sup_eq_right.2 (antitone_twist X h.2)]

end ValuedField
end
end RankTwoForms
