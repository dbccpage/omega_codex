import Gln.Reciprocity.FontaineMazur.Extension.Scalars.TwistedLattices
import Gln.Reciprocity.FontaineMazur.Extension.Defs

noncomputable section

open MetricLattice

namespace FontaineMazurTheory.Scalars

open Frac

variable {Λ : DepthSpace} (G : Ground Λ)

def bundle : Bundle (depthSpace G) where
  Sub := G.Sub
  Lat := NewLat.bounded G
  latMetric :=
    { val a := val a.1
      val_sup_add_val_inf a b := val_sup_add_val_inf a.1 b.1
      dist_eq a b := MetricLattice.dist_eq a.1 b.1 }
  twist :=
    { vadd δ Y := ⟨twist δ Y.1, NewLat.twist_mem δ Y.2⟩
      zero_vadd _ := Subtype.ext (zero_twist _)
      add_vadd _ _ _ := Subtype.ext (add_twist ..) }
  o := ⟨NewLat.o G, NewLat.mk_mem _⟩
  val_o := NewLat.val_o
  vadd_inf' _ _ _ := Subtype.ext (twist_inf ..)
  inf_vadd' _ _ _ := Subtype.ext (inf_twist ..)
  val_vadd' δ Y := by
    rw [G.val_top, G.dim_eq, mul_one, add_comm]; exact val_twist δ Y.1
  bounded' Y := NewLat.exists_bound Y.2
  isComplete_Icc' := NewLat.isComplete_Icc
  cut' S Y Z := ⟨NewLat.cut S Y Z, NewLat.mem_of_between Z.2 (Y ⊔ Z).2 (NewLat.le_cut ..) (NewLat.cut_le_sup ..)⟩
  cut_eq' S _ _ _ _ h₁ h₂ h₃ := Subtype.ext (NewLat.cut_eq S h₁ h₂ h₃)
  vadd_cut' _ _ _ _ := Subtype.ext (NewLat.twist_cut ..)
  cut_mono' _ _ _ _ h := NewLat.cut_mono h _ _
  val_cut' S _ h := NewLat.val_cut_o S h
  FinDeg' := G.FinDeg'
  deg' := G.deg'
  finDeg_bot' := G.finDeg_bot'
  finDeg_top' := G.finDeg_top'
  finDeg_sup' := G.finDeg_sup'
  finDeg_inf' := G.finDeg_inf'
  deg_bot' := G.deg_bot'
  dense' := G.dense'
  isClosed' := G.isClosed'
  bddAbove' := G.bddAbove'
  liouville' hS hT h := NewLat.liouville hS hT h

variable {G}

theorem lat_deg_eq (Y : (bundle G).Lat) : Y.deg = NewLat.deg Y.1 :=
  funext fun S : G.Sub => congrArg (Bundle.Sub.deg (E := G.toBundle) S + ·) (NewLat.vol_eq S Y.1)

theorem slopesLE_iff {Y : (bundle G).Lat} {S' S : (bundle G).Sub} {a : ℝ} :
    SlopesLE Y.deg S' S a ↔ SlopesLE (E := G.toBundle) (NewLat.deg Y.1) S' S a := by
  rw [lat_deg_eq]
  exact ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

def lift (σ : Embedding G.toBundle G.toBundle) [KeepsScalars σ] : Embedding (bundle G) (bundle G) where
  sub := σ.sub
  lat :=
    { toFun Y := ⟨NewLat.map σ Y.1, NewLat.map_mem σ Y.2⟩
      map_sup' _ _ := Subtype.ext ((NewLat.isShift_map σ).sup ..)
      map_inf' _ _ := Subtype.ext ((NewLat.isShift_map σ).inf ..) }
  val_sub := σ.val_sub
  val_lat Y := NewLat.val_map σ Y.1
  lat_o := Subtype.ext (NewLat.map_o σ)
  lat_vadd _ _ := Subtype.ext (NewLat.map_twist σ ..)
  lat_cut S _ _ := Subtype.ext (NewLat.map_cut S σ ..)
  finDeg_sub := σ.finDeg_sub
  deg_sub := σ.deg_sub
  lat_slopesLE h := slopesLE_iff.2 (NewLat.slopesLE_map σ (slopesLE_iff.1 h))

variable (G) in
def tensor : Tensor (bundle G) (bundle G) (bundle G) where
  left := G.tensor.left
  right := G.tensor.right
  val_inf := G.tensor.val_inf
  lat Y Z := ⟨NewLat.mul Y.1 Z.1, NewLat.mul_mem Y.2 Z.2⟩
  lat_o := Subtype.ext NewLat.mul_o
  inf_lat _ _ _ := Subtype.ext (NewLat.inf_mul ..)
  lat_inf _ _ _ := Subtype.ext (NewLat.mul_inf ..)
  vadd_lat _ _ _ := Subtype.ext (NewLat.twist_mul ..)
  lat_vadd _ _ _ := Subtype.ext (NewLat.mul_twist ..)
  val_lat Y Z := NewLat.val_mul Y.1 Z.1
  cut_left _ _ _ _ := Subtype.ext (NewLat.cut_left ..)
  cut_right _ _ _ _ := Subtype.ext (NewLat.cut_right ..)
  finDeg_left := G.tensor.finDeg_left
  finDeg_right := G.tensor.finDeg_right
  lat_deg_inf Y Z _ _ hS hT := by
    rw [lat_deg_eq Y, lat_deg_eq Z]
    exact (congrFun (lat_deg_eq _) _).trans (NewLat.deg_mul_inf hS hT Y.1 Z.1)
  lat_deg_sup Y Z _ _ hS hT := by
    erw [lat_deg_eq]; exact NewLat.deg_mul_sup hS hT Y.1 Z.1
  lat_slopesLE h k := slopesLE_iff.2 (NewLat.slopesLE_mul (slopesLE_iff.1 h) (slopesLE_iff.1 k))

variable (G) in
def baseChange : BaseChange (depthHom G) G.toBundle (bundle G) where
  sub := .id G.Sub
  lat :=
    { toFun Y := ⟨mk 0 Y, NewLat.mk_mem Y⟩
      map_sup' _ _ := Subtype.ext (mk_sup ..).symm
      map_inf' _ _ := Subtype.ext (mk_inf ..).symm }
  val_sub _ := rfl
  val_lat Y := (val_mk (0 : Scalar G) Y).trans (by rw [IsTwist.val_zero, sub_zero])
  lat_o := rfl
  lat_vadd δ Y := Subtype.ext <| show mk 0 (δ +ᵥ Y) = twist (mk 0 (ofDepth G δ)) (mk 0 Y) by simp
  lat_cut _ _ _ := Subtype.ext (NewLat.cut_mk ..).symm
  finDeg_sub := id
  deg_sub _ := rfl
  lat_slopesLE {Y S' S a} h := slopesLE_iff.2 <| show SlopesLE (NewLat.deg (mk 0 Y)) S' S a by
    rwa [show NewLat.deg (mk 0 Y) = Y.deg from funext fun _ => by simp [IsTwist.val_zero]]

section

variable {σ τ ρ : Embedding G.toBundle G.toBundle} [KeepsScalars σ] [KeepsScalars τ] [KeepsScalars ρ]

instance : KeepsScalars (σ.trans τ) := ⟨by simp [KeepsScalars.lat_vadd]⟩

theorem carries : (baseChange G).Carries σ (lift σ) := ⟨fun _ => rfl, fun _ => Subtype.ext (NewLat.map_mk ..).symm⟩

theorem lift_eq_refl (h : σ = .refl _) : lift σ = .refl _ :=
  have : ∀ x, NewLat.map σ x = x := induction₁ fun _ _ => by rw [NewLat.map_mk, h]; rfl
  Embedding.ext (congrArg Embedding.sub h :) (LatticeHom.ext fun _ => Subtype.ext (this _))

theorem lift_eq_trans (h : ρ = σ.trans τ) : lift ρ = (lift σ).trans (lift τ) :=
  have : ∀ x, NewLat.map ρ x = NewLat.map τ (NewLat.map σ x) :=
    induction₁ fun _ _ => by simp only [NewLat.map_mk]; rw [h]; rfl
  Embedding.ext (congrArg Embedding.sub h :) (LatticeHom.ext fun _ => Subtype.ext (this _))

end

variable (G)

open NewLat (map mul) in
def ground : Ground (depthSpace G) where
  toBundle := bundle G
  isNeutral := ⟨G.isNeutral.1, G.isNeutral.2⟩
  dim_eq := G.dim_eq
  rename f := lift (G.rename f)
  rename_refl := lift_eq_refl G.rename_refl
  rename_trans f g := lift_eq_trans (G.rename_trans f g)
  tensor := tensor G
  left_eq := G.left_eq
  right_eq := G.right_eq
  lat_unit _ :=
    have : ∀ x, mul x (NewLat.o G) = map (G.rename IndexRelabelling.even) x :=
      induction₁ fun _ _ => by simp [NewLat.o, G.lat_unit]
    Subtype.ext (this _)
  lat_natural {f g h} h₁ h₂ _ _ :=
    have : ∀ x y, map (G.rename h) (mul x y) = mul (map (G.rename f) x) (map (G.rename g) y) :=
      induction₂ fun _ _ _ => by simp [G.lat_natural h₁ h₂]
    Subtype.ext (this _ _)
  lat_comm {h} h₁ h₂ _ _ :=
    have : ∀ x y, map (G.rename h) (mul x y) = mul y x := induction₂ fun _ _ _ => by simp [G.lat_comm h₁ h₂]
    Subtype.ext (this _ _)
  lat_assoc {h} h₁ h₂ h₃ _ _ _ :=
    have : ∀ x y z, map (G.rename h) (mul (mul x y) z) = mul x (mul y z) :=
      induction₃ fun _ _ _ _ => by simp [G.lat_assoc h₁ h₂ h₃, add_assoc]
    Subtype.ext (this _ _ _)
  exists_constants n pos :=
    have ⟨c, h⟩ := G.exists_constants n pos
    ⟨c, fun V => ⟨(h V).1, (h V).2.1, (h V).2.2⟩⟩

theorem splitPlaces : (ground G).SplitPlaces :=
  ⟨fun {Y} h => (NewLat.exists_twist_eq (x := Y.1) fun f => congrArg Subtype.val (h f)).imp fun _ e =>
    Subtype.ext e.symm⟩

instance [P : G.Perms] (g) : KeepsScalars (P.perm g) := .of_left (P.perm_lat g)

open NewLat (map mul) in
@[reducible] def perms [P : G.Perms] : (ground G).Perms where
  perm g := lift (P.perm g)
  perm_one := lift_eq_refl P.perm_one
  perm_mul g k := lift_eq_trans (P.perm_mul g k)
  perm_trans_rename f g := (lift_eq_trans rfl).symm.trans (lift_eq_trans (P.perm_trans_rename f g))
  perm_right := P.perm_right
  perm_lat g _ _ :=
    have : ∀ x y, map (P.perm (pushPerm IndexRelabelling.even g)) (mul x y) = mul (map (P.perm g) x) y :=
      induction₂ fun _ _ _ => by simp [P.perm_lat]
    Subtype.ext (this _ _)

def extension : G.Extension (ground G) (depthHom G) where
  toBaseChange := baseChange G
  rename _ := carries
  tensor_lat Y Z := Subtype.ext <| show mk 0 (G.tensor.lat Y Z) = NewLat.mul (mk 0 Y) (mk 0 Z) by simp
  exists_perms _ := ⟨perms G, fun _ => carries⟩

end FontaineMazurTheory.Scalars
