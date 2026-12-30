import Gln.Reciprocity.FontaineMazur.Extension.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Semicontinuity
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.BoundedLatticeVolumes

noncomputable section

open Set MetricLattice

namespace FontaineMazurTheory

open Bundle

variable {Λ Λ' : DepthSpace} {φ : DepthHom Λ Λ'} {E : Bundle Λ} {F : Bundle Λ'}

namespace Bundle

theorem exists_boundedBy_map {Y Z : F.Lat} (h : ∃ δ, Y.BoundedBy (φ δ)) (k : ∃ δ, Z.BoundedBy (φ δ)) :
    ∃ δ, Y.BoundedBy (φ δ) ∧ Z.BoundedBy (φ δ) :=
  have ⟨δ, h⟩ := h
  have ⟨η, k⟩ := k
  ⟨δ ⊔ η, h.mono (OrderHomClass.mono φ le_sup_left), k.mono (OrderHomClass.mono φ le_sup_right)⟩

variable (F φ) in
def boundedOver : Sublattice F.Lat where
  carrier := {Y | ∃ δ, Y.BoundedBy (φ δ)}
  supClosed' _ h _ k := (exists_boundedBy_map h k).imp fun _ h => h.1.sup h.2
  infClosed' _ h _ k := (exists_boundedBy_map h k).imp fun _ h => h.1.inf h.2

theorem mem_boundedOver {X : F.Lat} (Y Z : F.boundedOver φ) (h₁ : Y.1 ≤ X) (h₂ : X ≤ Z.1) : X ∈ F.boundedOver φ :=
  (exists_boundedBy_map Y.2 Z.2).imp fun _ h => ⟨h.1.1, h.1.2.trans h₁, h₂.trans h.2.3⟩

theorem vadd_mem_boundedOver (δ : Λ) (Y : F.boundedOver φ) : φ δ +ᵥ Y.1 ∈ F.boundedOver φ :=
  have ⟨η, h⟩ := Y.2
  ⟨|δ| + η, by simpa only [abs, map_add, map_sup, map_neg] using h.vadd (φ δ)⟩

theorem cut_mem_boundedOver (S : F.Sub) (Y Z : F.boundedOver φ) : S.cut Y.1 Z.1 ∈ F.boundedOver φ := by
  rw [S.cut_eq (Z₀ := Y.1 ⊓ Z.1) inf_le_left le_rfl inf_le_right]
  exact mem_boundedOver Z (Y ⊔ Z) le_sup_right (sup_le_sup_right inf_le_right _)

theorem isComplete_boundedOver (Y Z : F.boundedOver φ) : IsComplete (Icc Y Z) := by
  rw [Subtype.isComplete_iff]
  convert Y.1.isComplete_Icc Z.1
  exact Set.ext fun X => ⟨by rintro ⟨X, h, rfl⟩; exact h, fun h => ⟨⟨X, mem_boundedOver Y Z h.1 h.2⟩, h, rfl⟩⟩

variable (F φ) in
def restrictDepths : Bundle Λ where
  Sub := F.Sub
  Lat := F.boundedOver φ
  latMetric :=
    { val a := val a.1
      val_sup_add_val_inf a b := val_sup_add_val_inf a.1 b.1
      dist_eq a b := dist_eq a.1 b.1 }
  twist :=
    { vadd δ Y := ⟨φ δ +ᵥ Y.1, vadd_mem_boundedOver δ Y⟩
      zero_vadd Y := Subtype.ext (show φ 0 +ᵥ Y.1 = Y.1 by simp)
      add_vadd δ η Y := Subtype.ext (show φ (δ + η) +ᵥ Y.1 = φ δ +ᵥ φ η +ᵥ Y.1 by simp [add_vadd]) }
  o := ⟨F.o, 0, Lat.boundedBy_o (by simp)⟩
  val_o := F.val_o
  vadd_inf' δ Y Z := Subtype.ext (Lat.vadd_inf (φ δ) Y.1 Z.1)
  inf_vadd' δ η Y := Subtype.ext ((congrArg (· +ᵥ Y.1) (map_inf φ δ η)).trans (Lat.inf_vadd ..))
  val_vadd' δ Y := φ.size_map δ ▸ Lat.val_vadd (φ δ) Y.1
  bounded' Y :=
    have ⟨δ, h⟩ := Y.2
    have h := h.mono (OrderHomClass.mono φ (le_abs_self δ))
    ⟨|δ|, abs_nonneg δ, show φ (-|δ|) +ᵥ F.o ≤ Y.1 from map_neg φ _ ▸ h.2, h.3⟩
  isComplete_Icc' := isComplete_boundedOver
  cut' S Y Z := ⟨S.cut Y.1 Z.1, cut_mem_boundedOver S Y Z⟩
  cut_eq' S _ _ _ _ h₁ h₂ h₃ := Subtype.ext (S.cut_eq h₁ h₂ h₃)
  vadd_cut' δ S Y Z := Subtype.ext (S.vadd_cut (φ δ) Y.1 Z.1)
  cut_mono' Y Z _ _ h := Sub.cut_mono_left h Y.1 Z.1
  val_cut' S δ h := φ.size_map δ ▸ S.val_cut_o (φ.nonneg h)
  FinDeg' := F.FinDeg'
  deg' := F.deg'
  finDeg_bot' := F.finDeg_bot'
  finDeg_top' := F.finDeg_top'
  finDeg_sup' := F.finDeg_sup'
  finDeg_inf' := F.finDeg_inf'
  deg_bot' := F.deg_bot'
  dense' := F.dense'
  isClosed' := F.isClosed'
  bddAbove' := F.bddAbove'
  liouville' hS hT h := by
    have := F.liouville' hS hT (φ.nonneg h)
    rw [φ.size_map, ← map_neg] at this
    exact this

instance [h : F.IsNeutral] : (F.restrictDepths φ).IsNeutral := ⟨h.1, h.2⟩

variable (F φ) in
def ofRestrictDepths : BundleMap φ (F.restrictDepths φ) F :=
  ⟨.id _, (F.boundedOver φ).subtype, fun _ => rfl, fun _ => rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl, id,
    fun _ => rfl⟩

theorem slopesLE_restrictDepths {f : F.Sub → ℝ} {S' S : F.Sub} {a : ℝ} :
    SlopesLE (E := F.restrictDepths φ) f S' S a ↔ SlopesLE f S' S a :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

theorem slopesGE_restrictDepths {f : F.Sub → ℝ} {S' S : F.Sub} {a : ℝ} :
    SlopesGE (E := F.restrictDepths φ) f S' S a ↔ SlopesGE f S' S a :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

end Bundle

namespace BaseChange

variable (b : BaseChange φ E F) {S' S : E.Sub} {Y : E.Lat} {a : ℝ}

def toEmbedding : Embedding E (F.restrictDepths φ) where
  sub := b.sub
  lat :=
    { toFun Y := ⟨b.lat Y, Y.exists_boundedBy.imp fun _ => b.boundedBy_lat⟩
      map_sup' Y Z := Subtype.ext (map_sup b.lat Y Z)
      map_inf' Y Z := Subtype.ext (map_inf b.lat Y Z) }
  val_sub := b.val_sub
  val_lat := b.val_lat
  lat_o := Subtype.ext b.lat_o
  lat_vadd δ Y := Subtype.ext (b.lat_vadd δ Y)
  lat_cut S Y Z := Subtype.ext (b.lat_cut S Y Z)
  finDeg_sub := b.finDeg_sub
  deg_sub := b.deg_sub
  lat_slopesLE h := slopesLE_restrictDepths.2 (b.lat_slopesLE h)

@[simp] theorem finDeg_sub_iff : (b.sub S).FinDeg ↔ S.FinDeg := b.toEmbedding.finDeg_sub_iff

@[simp] theorem degGE_sub_iff : (b.sub S).DegGE a ↔ S.DegGE a :=
  ⟨fun h => b.toEmbedding.degGE_sub_iff.1 ⟨h.1, h.2⟩, b.degGE_sub⟩

theorem lat_slopesLE_iff : SlopesLE (b.lat Y).deg (b.sub S') (b.sub S) a ↔ SlopesLE Y.deg S' S a :=
  slopesLE_restrictDepths.symm.trans (b.toEmbedding.slopesLE_iff Y.deg (g := (b.toEmbedding.lat Y).deg))

theorem lat_slopesGE_iff : SlopesGE (b.lat Y).deg (b.sub S') (b.sub S) a ↔ SlopesGE Y.deg S' S a :=
  slopesGE_restrictDepths.symm.trans (b.toEmbedding.slopesGE_iff Y.deg (g := (b.toEmbedding.lat Y).deg))

theorem slopesLE_iff : SlopesLE Sub.deg (b.sub S') (b.sub S) a ↔ SlopesLE Sub.deg S' S a := by
  rw [Sub.deg_eq_o_deg, Sub.deg_eq_o_deg, ← b.lat_o, lat_slopesLE_iff]

theorem slopesGE_iff : SlopesGE Sub.deg (b.sub S') (b.sub S) a ↔ SlopesGE Sub.deg S' S a := by
  rw [Sub.deg_eq_o_deg, Sub.deg_eq_o_deg, ← b.lat_o, lat_slopesGE_iff]

theorem lat_harderNarasimhanStep (Y : E.Lat) (h : FinLE S' S) (a : ℝ) :
    harderNarasimhanStep (b.lat Y).deg (b.sub S') (b.sub S) a = b.sub (harderNarasimhanStep Y.deg S' S a) :=
  .trans (congrArg sSup (Set.ext fun _ => and_congr_right' slopesGE_restrictDepths.symm))
    (b.toEmbedding.harderNarasimhanStep_sub Y.deg (g := (b.toEmbedding.lat Y).deg) h a)

theorem harderNarasimhanStep_sub (h : FinLE S' S) (a : ℝ) :
    harderNarasimhanStep Sub.deg (b.sub S') (b.sub S) a = b.sub (harderNarasimhanStep Sub.deg S' S a) := by
  rw [Sub.deg_eq_o_deg, Sub.deg_eq_o_deg, ← b.lat_o, b.lat_harderNarasimhanStep _ h]

theorem lat_slopeExcess (Y : E.Lat) (h : FinLE S' S) (a : ℝ) :
    slopeExcess (b.lat Y).deg (b.sub S') (b.sub S) a = slopeExcess Y.deg S' S a :=
  b.toEmbedding.slopeExcess_sub Y.deg (g := (b.toEmbedding.lat Y).deg) h a

theorem lat_slopeDeficit (Y : E.Lat) (h : FinLE S' S) (a : ℝ) :
    slopeDeficit (b.lat Y).deg (b.sub S') (b.sub S) a = slopeDeficit Y.deg S' S a :=
  b.toEmbedding.slopeDeficit_sub Y.deg (g := (b.toEmbedding.lat Y).deg) h a

include b in
theorem isNeutral [E.IsNeutral] : F.IsNeutral where
  deg_top := by simpa using b.deg_sub .top
  deg_nonpos h := by
    have := b.slopesLE_iff.2 (.of_neutral .top)
    rw [map_top, map_bot] at this
    simpa using this.bound h bot_le le_top

end BaseChange

end FontaineMazurTheory
