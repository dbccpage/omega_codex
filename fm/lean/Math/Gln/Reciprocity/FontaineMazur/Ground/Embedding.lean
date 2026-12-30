import Gln.Reciprocity.FontaineMazur.Ground.Tensor

noncomputable section

open MetricLattice

namespace FontaineMazurTheory

variable {Λ : DepthSpace}

@[ext] structure Embedding (E F : Bundle Λ) where
  sub : BoundedLatticeHom E.Sub F.Sub
  lat : LatticeHom E.Lat F.Lat
  val_sub : ∀ S, val (sub S) = val S
  val_lat : ∀ Y, val (lat Y) = val Y
  lat_o : lat E.o = F.o
  lat_vadd : ∀ (δ : Λ) Y, lat (δ +ᵥ Y) = δ +ᵥ lat Y
  lat_cut : ∀ (S : E.Sub) Y Z, lat (S.cut Y Z) = (sub S).cut (lat Y) (lat Z)
  finDeg_sub : ∀ {S}, S.FinDeg → (sub S).FinDeg
  deg_sub : ∀ {S}, S.FinDeg → (sub S).deg = S.deg
  lat_slopesLE : ∀ {Y : E.Lat} {S' S a}, SlopesLE Y.deg S' S a → SlopesLE (lat Y).deg (sub S') (sub S) a

variable {A B E F P Q : Bundle Λ}

namespace Embedding

attribute [simp] val_sub val_lat lat_o lat_vadd

def refl (E : Bundle Λ) : Embedding E E :=
  ⟨.id _, .id _, fun _ => rfl, fun _ => rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl, id, fun _ => rfl, id⟩

def trans (e : Embedding E F) (f : Embedding F P) : Embedding E P where
  sub := f.sub.comp e.sub
  lat := f.lat.comp e.lat
  val_sub _ := by simp
  val_lat _ := by simp
  lat_o := by simp
  lat_vadd _ _ := by simp
  lat_cut _ _ _ := by simp [lat_cut]
  finDeg_sub h := f.finDeg_sub (e.finDeg_sub h)
  deg_sub h := (f.deg_sub (e.finDeg_sub h)).trans (e.deg_sub h)
  lat_slopesLE h := f.lat_slopesLE (e.lat_slopesLE h)

variable (e : Embedding E F) (f : Embedding F P) (S T : E.Sub) (Y Z : E.Lat) (δ : Λ)

@[simp] theorem refl_sub : (refl E).sub S = S := rfl

@[simp] theorem refl_lat : (refl E).lat Y = Y := rfl

@[simp] theorem trans_sub : (e.trans f).sub S = f.sub (e.sub S) := rfl

@[simp] theorem trans_lat : (e.trans f).lat Y = f.lat (e.lat Y) := rfl

include e in
theorem dim_eq : F.dim = E.dim := by
  have := e.val_sub ⊤
  rwa [map_top] at this

@[simp] theorem relVal_sub : relVal (e.sub S) (e.sub T) = relVal S T := by
  simp only [relVal, ← map_sup, ← map_inf, val_sub]

@[simp] theorem relVal_lat : relVal (e.lat Y) (e.lat Z) = relVal Y Z := by
  simp only [relVal, ← map_sup, ← map_inf, val_lat]

theorem red_sub : (e.sub S).red δ = e.lat (S.red δ) := by simp [Bundle.Sub.red, lat_cut]

@[simp] theorem lengthMod_sub : lengthMod δ (e.sub S) (e.sub T) = lengthMod δ S T := by
  simp [lengthMod, red_sub]

@[simp] theorem contact_sub : contact δ (e.sub S) (e.sub T) = contact δ S T := by simp [contact]

@[simp] theorem vol_sub : (e.lat Y).vol (e.sub S) = Y.vol S := by
  simp only [Bundle.Lat.vol, ← e.lat_o, ← lat_cut, val_lat]

theorem lat_deg_sub {S : E.Sub} (h : S.FinDeg) : (e.lat Y).deg (e.sub S) = Y.deg S := by
  simp [Bundle.Lat.deg, e.deg_sub h]

theorem degGE_sub {S : E.Sub} {a : ℝ} (h : S.DegGE a) : (e.sub S).DegGE a :=
  ⟨e.finDeg_sub h.1, h.2.trans (e.deg_sub h.1).ge⟩

end Embedding

namespace Tensor

@[simps] def map (t : Tensor E F P) (e : Embedding P Q) : Tensor E F Q where
  left := e.sub.comp t.left
  right := e.sub.comp t.right
  val_inf S T := by simp only [BoundedLatticeHom.comp_apply, ← map_inf, e.val_sub, t.val_inf]
  lat Y Z := e.lat (t.lat Y Z)
  lat_o := by simp
  inf_lat _ _ _ := by rw [t.inf_lat, map_inf]
  lat_inf _ _ _ := by rw [t.lat_inf, map_inf]
  vadd_lat _ _ _ := by simp
  lat_vadd _ _ _ := by simp
  val_lat _ _ := by simp
  cut_left _ _ _ _ := by rw [← t.cut_left, e.lat_cut]; rfl
  cut_right _ _ _ _ := by rw [← t.cut_right, e.lat_cut]; rfl
  finDeg_left h := e.finDeg_sub (t.finDeg_left h)
  finDeg_right h := e.finDeg_sub (t.finDeg_right h)
  lat_deg_inf Y Z _ _ hS hT := by
    simp only [BoundedLatticeHom.comp_apply, ← map_inf]
    rw [e.lat_deg_sub _ ((t.finDeg_left hS).inf (t.finDeg_right hT)), t.lat_deg_inf Y Z hS hT]
  lat_deg_sup Y Z _ _ hS hT := by
    have l := t.finDeg_left hS
    have r := t.finDeg_right hT
    simp only [BoundedLatticeHom.comp_apply, ← map_inf, ← map_sup]
    rw [e.lat_deg_sub _ (l.inf r), e.lat_deg_sub _ (l.sup r), e.lat_deg_sub _ l, e.lat_deg_sub _ r,
      t.lat_deg_sup Y Z hS hT]
  lat_slopesLE h h' := by simpa using e.lat_slopesLE (t.lat_slopesLE h h')

@[simps] def comap (t : Tensor E F P) (e : Embedding A E) (f : Embedding B F) : Tensor A B P where
  left := t.left.comp e.sub
  right := t.right.comp f.sub
  val_inf S T := by simp
  lat Y Z := t.lat (e.lat Y) (f.lat Z)
  lat_o := by simp
  inf_lat _ _ _ := by rw [map_inf, t.inf_lat]
  lat_inf _ _ _ := by rw [map_inf, t.lat_inf]
  vadd_lat _ _ _ := by simp
  lat_vadd _ _ _ := by simp
  val_lat _ _ := by simp [e.dim_eq, f.dim_eq]
  cut_left _ _ _ _ := by rw [e.lat_cut, ← t.cut_left]; rfl
  cut_right _ _ _ _ := by rw [f.lat_cut, ← t.cut_right]; rfl
  finDeg_left h := t.finDeg_left (e.finDeg_sub h)
  finDeg_right h := t.finDeg_right (f.finDeg_sub h)
  lat_deg_inf Y Z _ _ hS hT := by
    simpa [e.lat_deg_sub _ hS, f.lat_deg_sub _ hT] using
      t.lat_deg_inf (e.lat Y) (f.lat Z) (e.finDeg_sub hS) (f.finDeg_sub hT)
  lat_deg_sup _ _ _ _ hS hT := t.lat_deg_sup _ _ (e.finDeg_sub hS) (f.finDeg_sub hT)
  lat_slopesLE h h' := t.lat_slopesLE (e.lat_slopesLE h) (f.lat_slopesLE h')

end Tensor

end FontaineMazurTheory
