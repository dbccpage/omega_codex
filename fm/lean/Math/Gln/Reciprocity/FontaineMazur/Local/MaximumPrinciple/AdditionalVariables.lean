import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.LengthCount
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Product
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Embedding

noncomputable section

open Set MetricLattice RealFiltration EuclideanCone CatZeroCone

namespace FontaineMazurTheory.Local.Principle

open Bundle IndexRelabelling

variable {Λ : DepthSpace} {G : Ground Λ} {δ : Λ} {R R' : ℝ}

def tensorAssocReindex : ℕ ≃ ℕ where
  toFun n := if n % 4 = 0 then n / 2 else if n % 4 = 2 then n - 1 else 2 * n + 1
  invFun n := if n % 2 = 0 then 2 * n else if n % 4 = 1 then n + 1 else n / 2
  left_inv n := by dsimp only; split_ifs <;> omega
  right_inv n := by dsimp only; split_ifs <;> omega

theorem tensorAssocReindex_spec : (even.trans even).trans tensorAssocReindex.toEmbedding = even ∧
    (odd.trans even).trans tensorAssocReindex.toEmbedding = even.trans odd ∧
    odd.trans tensorAssocReindex.toEmbedding = odd.trans odd := by
  have e n : tensorAssocReindex n = if n % 4 = 0 then n / 2 else if n % 4 = 2 then n - 1 else 2 * n + 1 := rfl
  refine ⟨?_, ?_, ?_⟩ <;> ext n <;>
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, even_apply, odd_apply, e] <;>
    split_ifs <;> omega

variable (G) in
def assoc : Embedding G.toBundle G.toBundle := G.rename tensorAssocReindex.toEmbedding

variable (G) in
def comm : Embedding G.toBundle G.toBundle := G.rename (join odd even fun m n => by simp; omega)

section

variable (S : G.Sub) (X Y Z : G.Lat) (x y z : RealFiltration G.Sub)

@[simp] theorem assoc_left_left : (assoc G).sub (G.tensor.left (G.tensor.left S)) = G.tensor.left S := by
  simp only [assoc, G.left_eq, G.rename_rename_sub, tensorAssocReindex_spec.1]

@[simp] theorem assoc_left_right :
    (assoc G).sub (G.tensor.left (G.tensor.right S)) = G.tensor.right (G.tensor.left S) := by
  simp only [assoc, G.left_eq, G.right_eq, G.rename_rename_sub, tensorAssocReindex_spec.2.1]

@[simp] theorem assoc_right : (assoc G).sub (G.tensor.right S) = G.tensor.right (G.tensor.right S) := by
  simp only [assoc, G.right_eq, G.rename_rename_sub, tensorAssocReindex_spec.2.2]

@[simp] theorem assoc_lat :
    (assoc G).lat (G.tensor.lat (G.tensor.lat X Y) Z) = G.tensor.lat X (G.tensor.lat Y Z) :=
  G.lat_assoc tensorAssocReindex_spec.1 tensorAssocReindex_spec.2.1 tensorAssocReindex_spec.2.2 X Y Z

theorem assoc_surjective : Function.Surjective (assoc G).sub := fun S =>
  ⟨(G.rename tensorAssocReindex.symm.toEmbedding).sub S, by simp [assoc, G.rename_rename_sub]⟩

@[simp] theorem comm_left : (comm G).sub (G.tensor.left S) = G.tensor.right S := by
  simp only [comm, G.left_eq, G.right_eq, G.rename_rename_sub, even_trans_join]

@[simp] theorem comm_right : (comm G).sub (G.tensor.right S) = G.tensor.left S := by
  simp only [comm, G.left_eq, G.right_eq, G.rename_rename_sub, odd_trans_join]

theorem comm_sum : (comm G).filt (G.tensor.sum x y) = G.tensor.sum y x := by
  rw [Tensor.sum, Embedding.filt_coneAdd, coneAdd_comm, Tensor.sum]
  congr 1 <;> exact step_injective (funext fun _ => by simp)

theorem assoc_sum :
    (assoc G).filt (G.tensor.sum (G.tensor.sum x y) z) = G.tensor.sum x (G.tensor.sum y z) := by
  have e : G.tensor.sum x (G.tensor.sum y z) = G.tensor.sum x (G.tensor.inl y) ∔ G.tensor.sum 0 (G.tensor.inr z) := by
    rw [Tensor.sum_coneAdd_sum, coneAdd_zero]; rfl
  rw [e, Tensor.zero_sum]
  simp only [Tensor.sum, Tensor.inl, IsDimensionScalingReading.filt_coneAdd, Embedding.filt_coneAdd]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;> exact step_injective (funext fun _ => by simp)

end

theorem zero_isBounded : (0 : RealFiltration G.Sub).IsBounded 0 :=
  ⟨const_le_iff.2 fun a ha => by rw [step_zero, if_pos (by linarith)],
    le_const_iff.2 fun a ha => by rw [step_zero, if_neg ha.not_ge]⟩

def coweight (δ : Λ) (T : G.Sub) (y : RealFiltration G.Sub) : ℝ := pairing δ (.indicator T) y / size δ - y.mean

theorem covol_filtLat (hδ : 0 < δ) {y : RealFiltration G.Sub} (hy : y.IsBounded R) (T : G.Sub) :
    covol (filtLat δ y) T = size δ * coweight δ T y := by
  have := size_pos hδ
  rw [covol, coweight, pairing_indicator_eq_vol hδ.le hy, val_filtLat hδ.le hy]
  field_simp

theorem coweight_filt (hδ : 0 ≤ δ) (e : Embedding G.toBundle G.toBundle) (T : G.Sub) (y : RealFiltration G.Sub) :
    coweight δ (e.sub T) (e.filt y) = coweight δ T y := by
  rw [coweight, ← e.filt_indicator, e.pairing_filt hδ, e.mean_filt, coweight]

def length (T : G.Sub) (Z M : G.Lat) : ℝ :=
  covol ((assoc G).lat (G.tensor.lat M Z)) (G.tensor.right T) - covol (G.tensor.lat G.o Z) T

theorem length_lat (T : G.Sub) (Z Y : G.Lat) :
    length T Z (G.tensor.lat G.o Y) = covol (G.tensor.lat Y Z) T - covol (G.tensor.lat G.o Z) T := by
  simp [length, covol_lat_right]

theorem length_cut (T X : G.Sub) (Z : G.Lat) {M Y : G.Lat} (le : M ≤ G.tensor.lat G.o Y) :
    length T Z ((G.tensor.left X).cut (G.tensor.lat G.o Y) M) =
      covol ((assoc G).lat (G.tensor.lat M Z)) (G.tensor.left X ⊔ G.tensor.right T) +
        val X * covol (G.tensor.lat Y Z) T - covol (G.tensor.lat G.o Z) T := by
  rw [length, ← G.tensor.cut_left, Embedding.lat_cut, assoc_left_left, assoc_lat, covol_cut]
  rw [← assoc_lat]
  exact OrderHomClass.mono _ (G.tensor.lat_mono le le_rfl)

theorem isLength_length {X T : G.Sub} (le : G.tensor.right X ≤ T) (Z : G.Lat) :
    IsLength G (1 - val X) (length T Z) where
  nonneg := sub_nonneg.2 (val_le_one X)
  lipschitz M N := by
    have mono {A B : G.Lat} (h : A ≤ B) : (assoc G).lat (G.tensor.lat A Z) ≤ (assoc G).lat (G.tensor.lat B Z) :=
      OrderHomClass.mono _ (G.tensor.lat_mono h le_rfl)
    have h₁ := covol_anti (mono (le_sup_left : N ≤ N ⊔ M)) (G.tensor.right T)
    have h₂ := covol_sub_covol_anti (mono (le_sup_right : M ≤ N ⊔ M)) (OrderHomClass.mono G.tensor.right le)
    rw [← assoc_right, covol_map, covol_map, covol_lat_right, covol_lat_right] at h₂
    rw [relVal_eq_val_sup_sub]
    unfold length; linarith
  super M N := by
    have := covol_super ((assoc G).lat (G.tensor.lat M Z)) ((assoc G).lat (G.tensor.lat N Z)) (G.tensor.right T)
    simp only [length, Tensor.sup_lat, Tensor.inf_lat, map_sup, map_inf]
    linarith
  zero := by simpa using length_lat T Z G.o
  cut X Y Y' le := by
    rw [length_cut _ _ _ (G.tensor.lat_mono le_rfl le), assoc_lat, covol_lat, length_lat, length_lat, covol_o]
    ring

theorem length_sup_red {T T' X : G.Sub} (e : (assoc G).sub T' = G.tensor.left X ⊔ G.tensor.right T) (Z : G.Lat)
    {M : G.Lat} (hM : M ∈ Icc (-δ +ᵥ G.o) G.o) :
    length T Z (M ⊔ (G.tensor.left X).red δ) =
      covol (G.tensor.lat M Z) T' - (1 - val X) * covol (G.tensor.lat G.o Z) T := by
  have := length_cut T X Z (M := M) (Y := G.o) (by simpa using hM.2)
  rw [Tensor.lat_o, ← e, covol_map] at this
  rw [sup_comm, Sub.red, Sub.cut_sup, sup_of_le_right hM.1, this]
  ring

end FontaineMazurTheory.Local.Principle
