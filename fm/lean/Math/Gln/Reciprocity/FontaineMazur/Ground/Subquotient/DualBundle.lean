import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.Dual

noncomputable section

open Set MetricLattice

namespace FontaineMazurTheory.DualBundle

variable {Λ : DepthSpace} {E : Bundle Λ}

def Sub (E : Bundle Λ) : Type := E.Subᵒᵈ

def Lat (E : Bundle Λ) : Type := E.Latᵒᵈ

def sub : Sub E ≃ E.Sub := OrderDual.ofDual

def lat : Lat E ≃ E.Lat := OrderDual.ofDual

instance : CompleteLattice (Sub E) := inferInstanceAs (CompleteLattice E.Subᵒᵈ)

instance : MetricSpace (Sub E) := inferInstanceAs (MetricSpace E.Sub)

instance : Lattice (Lat E) := inferInstanceAs (Lattice E.Latᵒᵈ)

instance : MetricSpace (Lat E) := inferInstanceAs (MetricSpace E.Lat)

section

variable (S T : Sub E) (Y Z : Lat E)

@[simp] theorem sub_sup : sub (S ⊔ T) = sub S ⊓ sub T := rfl
@[simp] theorem sub_inf : sub (S ⊓ T) = sub S ⊔ sub T := rfl
@[simp] theorem sub_top : sub (⊤ : Sub E) = ⊥ := rfl
@[simp] theorem sub_bot : sub (⊥ : Sub E) = ⊤ := rfl
@[simp] theorem lat_sup : lat (Y ⊔ Z) = lat Y ⊓ lat Z := rfl
@[simp] theorem lat_inf : lat (Y ⊓ Z) = lat Y ⊔ lat Z := rfl
theorem sub_le : S ≤ T ↔ sub T ≤ sub S := .rfl
theorem lat_le : Y ≤ Z ↔ lat Z ≤ lat Y := .rfl

def subIsometry : Sub E ≃ᵢ E.Sub := ⟨sub, fun _ _ => rfl⟩

def latIsometry : Lat E ≃ᵢ E.Lat := ⟨lat, fun _ _ => rfl⟩

instance : CompleteMetricLattice (Sub E) where
  val S := E.dim - val (sub S)
  val_sup_add_val_inf S T := by
    rw [sub_sup, sub_inf]; linarith [val_sup_add_val_inf (sub S) (sub T)]
  val_strictMono S T h := sub_lt_sub_left (val_strictMono (show sub T < sub S from h)) _
  dist_eq S T := (MetricLattice.dist_eq (sub S) (sub T)).trans (sub_sub_sub_cancel_left ..).symm
  val_bot := sub_self E.dim
  complete := subIsometry.completeSpace

instance : MetricLattice (Lat E) where
  val Y := -val (lat Y)
  val_sup_add_val_inf Y Z := by
    rw [lat_sup, lat_inf]; linarith [val_sup_add_val_inf (lat Y) (lat Z)]
  val_strictMono Y Z h := neg_lt_neg (val_strictMono (show lat Z < lat Y from h))
  dist_eq Y Z := (MetricLattice.dist_eq (lat Y) (lat Z)).trans (neg_sub_neg ..).symm

instance : VAdd Λ (Lat E) := ⟨fun δ Y => lat.symm (-δ +ᵥ lat Y)⟩

@[simp] theorem lat_vadd (δ : Λ) : lat (δ +ᵥ Y) = -δ +ᵥ lat Y := rfl
@[simp] theorem val_sub : val S = E.dim - val (sub S) := rfl
@[simp] theorem val_lat : val Y = -val (lat Y) := rfl

instance : AddAction Λ (Lat E) where
  zero_vadd _ := lat.injective (by simp)
  add_vadd _ _ _ := lat.injective (by simp only [lat_vadd, neg_add, add_vadd])

theorem relVal_sub : relVal S T = relVal (sub T) (sub S) := by
  rw [relVal, relVal_eq_val_sup_sub, sup_comm]; simp

theorem relVal_lat : relVal Y Z = relVal (lat Z) (lat Y) := by
  rw [relVal, relVal_eq_val_sup_sub, sup_comm]; simp; ring

end

def supInfLattice (S : E.Sub) (Y Z : E.Lat) : E.Lat := S.cut (Y ⊔ Z) Y ⊓ Z

theorem supInfLattice_of_le (S : E.Sub) {Y Z : E.Lat} (h : Y ≤ Z) : supInfLattice S Y Z = S.cut Z Y := by
  rw [supInfLattice, sup_of_le_right h, inf_of_le_left (S.cut_le h)]

theorem supInfLattice_eq (S : E.Sub) {Y Z X : E.Lat} (hY : Y ≤ X) (hZ : Z ≤ X) : supInfLattice S Y Z = S.cut X Y ⊓ Z := by
  rw [supInfLattice, ← inf_of_le_right (sup_le hY hZ), ← S.cut_inf _ le_sup_left, inf_assoc,
    inf_of_le_right (le_sup_right : Z ≤ Y ⊔ Z)]

variable (E) in
@[reducible] def bundle : Bundle Λ where
  Sub := Sub E
  Lat := Lat E
  o := lat.symm E.o
  val_o := by simp
  vadd_inf' _ _ _ := lat.injective (by simp [Bundle.Lat.vadd_sup])
  inf_vadd' _ _ _ := lat.injective (by simp [neg_inf, Bundle.Lat.sup_vadd])
  val_vadd' _ _ := by simp; ring
  bounded' Y := (lat Y).exists_boundedBy.imp fun δ h => by simpa [lat_le] using ⟨h.1, h.3, h.2⟩
  isComplete_Icc' Y Z := by
    have : latIsometry '' Icc Y Z = Icc (lat Z) (lat Y) :=
      Subset.antisymm (image_subset_iff.2 fun X h => ⟨h.2, h.1⟩) fun X h => ⟨lat.symm X, ⟨h.2, h.1⟩, rfl⟩
    rw [← isComplete_image_iff latIsometry.isometry.isUniformInducing, this]
    exact Bundle.Lat.isComplete_Icc (lat Z) (lat Y)
  cut' S Y Z := lat.symm (supInfLattice (sub S) (lat Y) (lat Z))
  cut_eq' S Y Z Y₀ Z₀ h₁ h₂ h₃ := lat.injective (by
    rw [lat_le] at h₁ h₂ h₃
    simp only [Equiv.apply_symm_apply, lat_sup, lat_inf]
    rw [supInfLattice_of_le _ (h₂.trans h₁), Bundle.Sub.cut_sup, sup_of_le_right h₂, supInfLattice_eq _ h₁ h₃])
  vadd_cut' _ _ _ _ := lat.injective (by simp [supInfLattice, Bundle.Lat.vadd_sup, Bundle.Lat.vadd_inf, Bundle.Sub.vadd_cut])
  cut_mono' Y Z S T h := (lat_le _ _).2 (inf_le_inf_right (lat Z) (Bundle.Sub.cut_mono_left ((sub_le _ _).1 h) _ _))
  val_cut' S δ h := by
    simp only [val_lat, val_sub, lat_vadd, Equiv.apply_symm_apply]
    rw [supInfLattice_of_le _ (Bundle.Lat.neg_vadd_le h _), ← Bundle.Sub.red, Bundle.Sub.val_red h]; ring
  FinDeg' S := (sub S).FinDeg
  deg' S := (sub S).deg - (⊤ : E.Sub).deg
  finDeg_bot' := .top
  finDeg_top' := .bot
  finDeg_sup' h h' := h.inf h'
  finDeg_inf' h h' := h.sup h'
  deg_bot' := by simp
  dense' := E.dense_finDeg.preimage subIsometry.toHomeomorph.isOpenMap
  isClosed' a := by
    simp only [le_sub_iff_add_le]
    exact (E.isClosed' _).preimage subIsometry.continuous
  bddAbove' := E.exists_deg_le.elim fun C h => ⟨C - (⊤ : E.Sub).deg, fun S hS => sub_le_sub_right (h _ hS) _⟩
  liouville' {S T δ} hS hT h := by
    have e (X : E.Sub) : supInfLattice X E.o (δ +ᵥ E.o) = δ +ᵥ X.red δ := by
      simp [supInfLattice_of_le _ (Bundle.Lat.le_vadd h _), Bundle.Sub.red, Bundle.Sub.vadd_cut]
    have := liouville hT hS h
    rw [contact, lengthMod, sup_comm, inf_comm] at this
    simp only [relVal_sub, relVal_lat, lat_vadd, neg_neg, Equiv.apply_symm_apply, e, Bundle.Lat.relVal_vadd,
      sub_sup, sub_inf]
    linarith

variable (E) in
def dual : Dual E (bundle E) where
  sub := sub.symm
  lat := lat.symm
  sub_le_sub := .rfl
  lat_le_lat := .rfl
  val_sub _ := rfl
  val_lat _ := rfl
  lat_o := rfl
  lat_vadd δ Y := congrArg (fun η : Λ => lat.symm (η +ᵥ Y)) (neg_neg δ).symm
  lat_cut S _ _ h := congrArg lat.symm (supInfLattice_of_le S h).symm
  finDeg_sub := .rfl
  deg_sub _ := rfl

end FontaineMazurTheory.DualBundle
