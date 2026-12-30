import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Degree

noncomputable section

open MetricLattice

namespace FontaineMazurTheory

variable {Λ : DepthSpace}

structure Dual (E F : Bundle Λ) where
  sub : E.Sub ≃ F.Sub
  lat : E.Lat ≃ F.Lat
  sub_le_sub : ∀ {S T}, sub S ≤ sub T ↔ T ≤ S
  lat_le_lat : ∀ {Y Z}, lat Y ≤ lat Z ↔ Z ≤ Y
  val_sub : ∀ S, val (sub S) = E.dim - val S
  val_lat : ∀ Y, val (lat Y) = -val Y
  lat_o : lat E.o = F.o
  lat_vadd : ∀ (δ : Λ) Y, lat (δ +ᵥ Y) = -δ +ᵥ lat Y
  lat_cut : ∀ (S : E.Sub) {Y Z}, Z ≤ Y → lat (S.cut Y Z) = (sub S).cut (lat Z) (lat Y)
  finDeg_sub : ∀ {S}, (sub S).FinDeg ↔ S.FinDeg
  deg_sub : ∀ {S}, S.FinDeg → (sub S).deg = S.deg - (⊤ : E.Sub).deg

namespace Dual

attribute [simp] sub_le_sub lat_le_lat val_sub val_lat lat_o lat_vadd finDeg_sub

variable {E F : Bundle Λ} (d : Dual E F) {δ : Λ} {a : ℝ}

def subIso : E.Subᵒᵈ ≃o F.Sub := ⟨OrderDual.ofDual.trans d.sub, d.sub_le_sub⟩

def latIso : E.Latᵒᵈ ≃o F.Lat := ⟨OrderDual.ofDual.trans d.lat, d.lat_le_lat⟩

@[simp] theorem sub_top : d.sub ⊤ = ⊥ := d.subIso.map_bot

@[simp] theorem sub_bot : d.sub ⊥ = ⊤ := d.subIso.map_top

theorem sub_sup (S T : E.Sub) : d.sub (S ⊔ T) = d.sub S ⊓ d.sub T := d.subIso.map_inf (.toDual S) (.toDual T)

theorem sub_inf (S T : E.Sub) : d.sub (S ⊓ T) = d.sub S ⊔ d.sub T := d.subIso.map_sup (.toDual S) (.toDual T)

theorem sub_iSup {ι : Sort*} (S : ι → E.Sub) : d.sub (⨆ i, S i) = ⨅ i, d.sub (S i) :=
  d.subIso.map_iInf fun i => .toDual (S i)

theorem sub_iInf {ι : Sort*} (S : ι → E.Sub) : d.sub (⨅ i, S i) = ⨆ i, d.sub (S i) :=
  d.subIso.map_iSup fun i => .toDual (S i)

theorem lat_sup (Y Z : E.Lat) : d.lat (Y ⊔ Z) = d.lat Y ⊓ d.lat Z := d.latIso.map_inf (.toDual Y) (.toDual Z)

theorem lat_inf (Y Z : E.Lat) : d.lat (Y ⊓ Z) = d.lat Y ⊔ d.lat Z := d.latIso.map_sup (.toDual Y) (.toDual Z)

include d in
theorem dim_eq : F.dim = E.dim := by
  have := d.val_sub ⊥
  rwa [d.sub_bot, E.val_bot, sub_zero] at this

include d in
theorem deg_top : (⊤ : F.Sub).deg = -(⊤ : E.Sub).deg := by simpa using d.deg_sub .bot

def symm : Dual F E where
  sub := d.sub.symm
  lat := d.lat.symm
  sub_le_sub := by intro S T; rw [← d.sub_le_sub]; simp only [Equiv.apply_symm_apply]
  lat_le_lat := by intro Y Z; rw [← d.lat_le_lat]; simp only [Equiv.apply_symm_apply]
  val_sub := d.sub.surjective.forall.2 fun S => by simp [d.dim_eq]
  val_lat := d.lat.surjective.forall.2 fun Y => by simp
  lat_o := d.lat.injective (by simp)
  lat_vadd _ _ := d.lat.injective (by simp)
  lat_cut S Y Z h := d.lat.injective (by
    rw [d.lat_cut _ (d.lat_le_lat.1 (by simpa only [Equiv.apply_symm_apply] using h))]; simp)
  finDeg_sub := by intro S; rw [← d.finDeg_sub, Equiv.apply_symm_apply]
  deg_sub := by
    intro S h
    obtain ⟨S, rfl⟩ := d.sub.surjective S
    simp [d.deg_sub (d.finDeg_sub.1 h), d.deg_top]

@[simp] theorem symm_symm : d.symm.symm = d := rfl

@[simp] theorem symm_sub_sub (S : E.Sub) : d.symm.sub (d.sub S) = S := d.sub.symm_apply_apply S

@[simp] theorem sub_symm_sub (S : F.Sub) : d.sub (d.symm.sub S) = S := d.sub.apply_symm_apply S

@[simp] theorem symm_lat_lat (Y : E.Lat) : d.symm.lat (d.lat Y) = Y := d.lat.symm_apply_apply Y

@[simp] theorem lat_symm_lat (Y : F.Lat) : d.lat (d.symm.lat Y) = Y := d.lat.apply_symm_apply Y

@[simp] theorem relVal_sub (S T : E.Sub) : relVal (d.sub S) (d.sub T) = relVal T S := by
  rw [relVal, ← d.sub_sup, relVal_eq_val_sup_sub, sup_comm]; simp

@[simp] theorem relVal_lat (Y Z : E.Lat) : relVal (d.lat Y) (d.lat Z) = relVal Z Y := by
  rw [relVal, ← d.lat_sup, relVal_eq_val_sup_sub, sup_comm, d.val_lat, d.val_lat]; ring

@[simp] theorem dist_sub (S T : E.Sub) : dist (d.sub S) (d.sub T) = dist S T := by
  simp only [dist_eq_relVal_add_relVal, relVal_sub, add_comm]

@[simp] theorem dist_lat (Y Z : E.Lat) : dist (d.lat Y) (d.lat Z) = dist Y Z := by
  simp only [dist_eq_relVal_add_relVal, relVal_lat, add_comm]

theorem isometry_sub : Isometry d.sub := .of_dist_eq d.dist_sub

theorem isometry_lat : Isometry d.lat := .of_dist_eq d.dist_lat

theorem cut_sub (S : E.Sub) (Y Z : E.Lat) :
    (d.sub S).cut (d.lat Y) (d.lat Z) = d.lat (S.cut (Y ⊔ Z) Y ⊓ Z) := by
  rw [d.lat_inf, d.lat_cut _ le_sup_left, Bundle.Sub.cut_sup, sup_of_le_right (d.lat_le_lat.2 le_sup_right)]

@[simp] theorem boundedBy_lat {Y : E.Lat} : (d.lat Y).BoundedBy δ ↔ Y.BoundedBy δ := by
  have h₁ : -δ +ᵥ F.o ≤ d.lat Y ↔ Y ≤ δ +ᵥ E.o := by rw [← d.lat_le_lat, d.lat_vadd, d.lat_o]
  have h₂ : d.lat Y ≤ δ +ᵥ F.o ↔ -δ +ᵥ E.o ≤ Y := by rw [← d.lat_le_lat, d.lat_vadd, d.lat_o, neg_neg]
  exact ⟨fun h => ⟨h.1, h₂.1 h.3, h₁.1 h.2⟩, fun h => ⟨h.1, h₁.2 h.3, h₂.2 h.2⟩⟩

theorem red_sub (h : 0 ≤ δ) (S : E.Sub) : (d.sub S).red δ = -δ +ᵥ d.lat (S.red δ) := by
  simp [Bundle.Sub.red, d.lat_cut _ (Bundle.Lat.neg_vadd_le h _), Bundle.Sub.vadd_cut]

theorem red_le_red (h : 0 ≤ δ) {S T : E.Sub} : (d.sub S).red δ ≤ (d.sub T).red δ ↔ T.red δ ≤ S.red δ := by
  simp [d.red_sub h]

theorem lengthMod_sub (h : 0 ≤ δ) (S T : E.Sub) : lengthMod δ (d.sub S) (d.sub T) = lengthMod δ T S := by
  simp [lengthMod, d.red_sub h]

theorem contact_sub (h : 0 ≤ δ) (S T : E.Sub) : contact δ (d.sub S) (d.sub T) = contact δ S T := by
  rw [contact_comm h S T]; simp [contact, d.lengthMod_sub h]

@[simp] theorem vol_sub (Y : E.Lat) (S : E.Sub) : (d.lat Y).vol (d.sub S) = Y.vol S - val Y := by
  have key : ∀ {Y Z : E.Lat}, Z ≤ Y →
      (d.lat Y).vol (d.sub S) - Y.vol S + val Y = (d.lat Z).vol (d.sub S) - Z.vol S + val Z := fun h => by
    have h₁ := Bundle.Lat.vol_sub_vol h S
    have h₂ := Bundle.Lat.vol_sub_vol (d.lat_le_lat.2 h) (d.sub S)
    rw [← d.lat_cut S h, d.val_lat, d.val_lat] at h₂
    linarith
  have := (key (inf_le_left : Y ⊓ E.o ≤ Y)).trans (key inf_le_right).symm
  simp at this
  linarith

theorem lat_deg_sub (Y : E.Lat) {S : E.Sub} (h : S.FinDeg) :
    (d.lat Y).deg (d.sub S) = Y.deg S - Y.deg ⊤ := by
  simp [Bundle.Lat.deg, d.deg_sub h]; ring

include d in
theorem isNeutral [E.IsNeutral] : F.IsNeutral := by
  refine ⟨by simp [d.deg_top], fun {S} h => ?_⟩
  obtain ⟨S, rfl⟩ := d.sub.surjective S
  simpa [d.deg_sub (d.finDeg_sub.1 h)] using Bundle.IsNeutral.deg_nonpos (d.finDeg_sub.1 h)

variable {S S' : E.Sub} {Y : E.Lat}

theorem degGE_sub_iff : (d.sub S).DegGE a ↔ S.DegGE (a + (⊤ : E.Sub).deg) :=
  ⟨fun h => ⟨d.finDeg_sub.1 h.1, by linarith [h.2, d.deg_sub (d.finDeg_sub.1 h.1)]⟩,
    fun h => ⟨d.finDeg_sub.2 h.1, by linarith [h.2, d.deg_sub h.1]⟩⟩

@[simp] theorem degGE_sub [E.IsNeutral] : (d.sub S).DegGE a ↔ S.DegGE a := by simp [degGE_sub_iff]

theorem lat_slopesLE_iff : SlopesLE (d.lat Y).deg (d.sub S) (d.sub S') a ↔ SlopesGE Y.deg S' S (-a) := by
  constructor
  · rintro ⟨le, h, h', bound⟩
    rw [d.finDeg_sub] at h h'
    refine ⟨d.sub_le_sub.1 le, h', h, fun hX h₁ h₂ => ?_⟩
    have := bound (d.finDeg_sub.2 hX) (d.sub_le_sub.2 h₂) (d.sub_le_sub.2 h₁)
    rw [d.lat_deg_sub _ hX, d.lat_deg_sub _ h, d.val_sub, d.val_sub] at this
    linarith
  · rintro ⟨le, h', h, bound⟩
    refine ⟨d.sub_le_sub.2 le, d.finDeg_sub.2 h, d.finDeg_sub.2 h', fun {X} hX h₁ h₂ => ?_⟩
    obtain ⟨X, rfl⟩ := d.sub.surjective X
    rw [d.finDeg_sub] at hX
    rw [d.lat_deg_sub _ hX, d.lat_deg_sub _ h, d.val_sub, d.val_sub]
    linarith [bound hX (d.sub_le_sub.1 h₂) (d.sub_le_sub.1 h₁)]

theorem lat_slopesGE_iff : SlopesGE (d.lat Y).deg (d.sub S) (d.sub S') a ↔ SlopesLE Y.deg S' S (-a) := by
  simpa using (d.symm.lat_slopesLE_iff (Y := d.lat Y) (S := d.sub S') (S' := d.sub S) (a := -a)).symm

theorem slopesLE_iff :
    SlopesLE Bundle.Sub.deg (d.sub S) (d.sub S') a ↔ SlopesGE Bundle.Sub.deg S' S (-a) := by
  simpa using d.lat_slopesLE_iff (Y := E.o)

theorem slopesGE_iff :
    SlopesGE Bundle.Sub.deg (d.sub S) (d.sub S') a ↔ SlopesLE Bundle.Sub.deg S' S (-a) := by
  simpa using d.lat_slopesGE_iff (Y := E.o)

theorem window_sub (h : 0 ≤ δ) (S : E.Sub) : (d.sub S).window δ = d.lat (S.window δ) := by
  simp [Bundle.Sub.window, d.lat_cut _ ((Bundle.Lat.neg_vadd_le h E.o).trans (Bundle.Lat.le_vadd h _))]

@[simp] theorem mapLength_sub (S T : E.Sub) (Y Z : E.Lat) :
    mapLength (d.sub S) (d.lat Y) (d.sub T) (d.lat Z) = mapLength T Z S Y := by
  obtain ⟨Δ, hY, hZ⟩ := (Y.eventually_boundedBy.and Z.eventually_boundedBy).exists
  rw [mapLength_eq_window hZ hY, mapLength_eq_window (d.boundedBy_lat.2 hY) (d.boundedBy_lat.2 hZ),
    d.window_sub hY.1, d.window_sub hY.1, ← d.lat_sup, ← d.lat_inf, d.relVal_lat]

end Dual

end FontaineMazurTheory
