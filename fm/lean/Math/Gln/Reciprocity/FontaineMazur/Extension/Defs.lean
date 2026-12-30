import Gln.Reciprocity.FontaineMazur.Registers.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Copies

noncomputable section

open MetricLattice

namespace FontaineMazurTheory

variable {Λ Λ' Λ'' : DepthSpace}

structure BundleMap (φ : DepthHom Λ Λ') (E : Bundle Λ) (F : Bundle Λ') where
  sub : BoundedLatticeHom E.Sub F.Sub
  lat : LatticeHom E.Lat F.Lat
  val_sub : ∀ S, val (sub S) = val S
  val_lat : ∀ Y, val (lat Y) = val Y
  lat_o : lat E.o = F.o
  lat_vadd : ∀ (δ : Λ) Y, lat (δ +ᵥ Y) = φ δ +ᵥ lat Y
  lat_cut : ∀ (S : E.Sub) Y Z, lat (S.cut Y Z) = (sub S).cut (lat Y) (lat Z)
  finDeg_sub : ∀ {S}, S.FinDeg → (sub S).FinDeg
  deg_sub : ∀ {S}, S.FinDeg → (sub S).deg = S.deg

structure BaseChange (φ : DepthHom Λ Λ') (E : Bundle Λ) (F : Bundle Λ') extends BundleMap φ E F where
  lat_slopesLE : ∀ {Y : E.Lat} {S' S a}, SlopesLE Y.deg S' S a → SlopesLE (lat Y).deg (sub S') (sub S) a

variable {φ : DepthHom Λ Λ'} {ψ : DepthHom Λ' Λ''} {E : Bundle Λ} {F : Bundle Λ'} {P : Bundle Λ''}

namespace BundleMap

attribute [simp] val_sub val_lat lat_o lat_vadd

variable (b : BundleMap φ E F) (S T : E.Sub) (Y Z : E.Lat) (δ : Λ)

include b in
theorem dim_eq : F.dim = E.dim := by
  have := b.val_sub ⊤
  rwa [map_top] at this

@[simp] theorem relVal_sub : relVal (b.sub S) (b.sub T) = relVal S T := by
  simp only [relVal, ← map_inf, val_sub]

@[simp] theorem relVal_lat : relVal (b.lat Y) (b.lat Z) = relVal Y Z := by
  simp only [relVal, ← map_inf, val_lat]

@[simp] theorem dist_sub : dist (b.sub S) (b.sub T) = dist S T := by
  simp only [dist_eq_relVal_add_relVal, relVal_sub]

@[simp] theorem dist_lat : dist (b.lat Y) (b.lat Z) = dist Y Z := by
  simp only [dist_eq_relVal_add_relVal, relVal_lat]

theorem isometry_sub : Isometry b.sub := .of_dist_eq b.dist_sub

theorem isometry_lat : Isometry b.lat := .of_dist_eq b.dist_lat

@[simp] theorem sub_le_sub {S T : E.Sub} : b.sub S ≤ b.sub T ↔ S ≤ T := by
  rw [← relVal_eq_zero_iff, relVal_sub, relVal_eq_zero_iff]

@[simp] theorem lat_le_lat {Y Z : E.Lat} : b.lat Y ≤ b.lat Z ↔ Y ≤ Z := by
  rw [← relVal_eq_zero_iff, relVal_lat, relVal_eq_zero_iff]

theorem red_sub : (b.sub S).red (φ δ) = b.lat (S.red δ) := by simp [Bundle.Sub.red, lat_cut]

@[simp] theorem lengthMod_sub : lengthMod (φ δ) (b.sub S) (b.sub T) = lengthMod δ S T := by
  simp [lengthMod, red_sub]

@[simp] theorem contact_sub : contact (φ δ) (b.sub S) (b.sub T) = contact δ S T := by simp [contact]

@[simp] theorem vol_sub : (b.lat Y).vol (b.sub S) = Y.vol S := by
  simp only [Bundle.Lat.vol, ← b.lat_o, ← lat_cut, val_lat]

theorem lat_deg_sub {S : E.Sub} (h : S.FinDeg) : (b.lat Y).deg (b.sub S) = Y.deg S := by
  simp [Bundle.Lat.deg, b.deg_sub h]

theorem degGE_sub {S : E.Sub} {a : ℝ} (h : S.DegGE a) : (b.sub S).DegGE a :=
  ⟨b.finDeg_sub h.1, h.2.trans (b.deg_sub h.1).ge⟩

theorem boundedBy_lat {Y : E.Lat} {δ : Λ} (h : Y.BoundedBy δ) : (b.lat Y).BoundedBy (φ δ) :=
  ⟨φ.nonneg h.1, by simpa using b.lat_le_lat.2 h.2, by simpa using b.lat_le_lat.2 h.3⟩

structure Carries (e : Embedding E E) (f : Embedding F F) : Prop where
  sub : ∀ S, b.sub (e.sub S) = f.sub (b.sub S)
  lat : ∀ Y, b.lat (e.lat Y) = f.lat (b.lat Y)

end BundleMap

def BaseChange.trans (b : BaseChange φ E F) (c : BaseChange ψ F P) : BaseChange (ψ.comp φ) E P where
  sub := c.sub.comp b.sub
  lat := c.lat.comp b.lat
  val_sub _ := by simp
  val_lat _ := by simp
  lat_o := by simp
  lat_vadd _ _ := by simp
  lat_cut _ _ _ := by simp [BundleMap.lat_cut]
  finDeg_sub h := c.finDeg_sub (b.finDeg_sub h)
  deg_sub h := (c.deg_sub (b.finDeg_sub h)).trans (b.deg_sub h)
  lat_slopesLE h := c.lat_slopesLE (b.lat_slopesLE h)

theorem BundleMap.Carries.trans {b : BaseChange φ E F} {c : BaseChange ψ F P} {e f g} (h : b.Carries e f)
    (k : c.Carries f g) : (b.trans c).Carries e g :=
  ⟨fun S => (congrArg c.sub (h.sub S)).trans (k.sub _), fun Y => (congrArg c.lat (h.lat Y)).trans (k.lat _)⟩

namespace Ground

structure Extension (G : Ground Λ) (G' : Ground Λ') (φ : DepthHom Λ Λ') extends
    BaseChange φ G.toBundle G'.toBundle where
  rename : ∀ f, toBundleMap.Carries (G.rename f) (G'.rename f)
  tensor_lat : ∀ Y Z, lat (G.tensor.lat Y Z) = G'.tensor.lat (lat Y) (lat Z)
  exists_perms : ∀ P : G.Perms, ∃ P' : G'.Perms, ∀ g, toBundleMap.Carries (P.perm g) (P'.perm g)

class SplitPlaces (G : Ground Λ) : Prop where
  exists_eq_vadd : ∀ {Y : G.Lat}, (∀ f, (G.rename f).lat Y = Y) → ∃ δ : Λ, Y = δ +ᵥ G.o

namespace Extension

variable {G : Ground Λ} {G' : Ground Λ'} {G'' : Ground Λ''} (e : G.Extension G' φ)
  (e' : G'.Extension G'' ψ) (S : G.Sub) {ι : Type*} [Countable ι]

def trans : G.Extension G'' (ψ.comp φ) where
  toBaseChange := e.toBaseChange.trans e'.toBaseChange
  rename f := (e.rename f).trans (e'.rename f)
  tensor_lat Y Z := (congrArg e'.lat (e.tensor_lat Y Z)).trans (e'.tensor_lat _ _)
  exists_perms P :=
    have ⟨P', h⟩ := e.exists_perms P
    (e'.exists_perms P').imp fun _ k g => (h g).trans (k g)

@[simp] theorem trans_sub : (e.trans e').sub S = e'.sub (e.sub S) := rfl

@[simp] theorem trans_lat (Y : G.Lat) : (e.trans e').lat Y = e'.lat (e.lat Y) := rfl

@[simp] theorem sub_rename (f) : e.sub ((G.rename f).sub S) = (G'.rename f).sub (e.sub S) := (e.rename f).sub S

@[simp] theorem sub_left : e.sub (G.tensor.left S) = G'.tensor.left (e.sub S) := by
  simp only [left_eq, sub_rename]

@[simp] theorem sub_right : e.sub (G.tensor.right S) = G'.tensor.right (e.sub S) := by
  simp only [right_eq, sub_rename]

@[simp] theorem sub_copy (i : ι) : e.sub ((G.copy i).sub S) = (G'.copy i).sub (e.sub S) := e.sub_rename S _

@[simp] theorem sub_copy₂ {i j : ι} (h : i ≠ j) : e.sub ((G.copy₂ h).sub S) = (G'.copy₂ h).sub (e.sub S) :=
  e.sub_rename S _

theorem on_sub {s : Set ι} {S : G.Sub} (h : G.IsSupportedOnFactors s S) : G'.IsSupportedOnFactors s (e.sub S) := fun f hf => by
  rw [← sub_rename, h f hf]

end Extension

end Ground

end FontaineMazurTheory
