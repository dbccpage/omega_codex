import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.Place.Lattices

noncomputable section

open MetricLattice FontaineMazurTheory.Scalars

namespace FontaineMazurTheory.Local.NewPlaces

variable (Λ : DepthSpace)

def Plus : Type := Λ × ℝ

namespace Plus

instance instAddCommGroup : AddCommGroup (Plus Λ) := inferInstanceAs (AddCommGroup (Λ × ℝ))

instance : Module ℝ (Plus Λ) := inferInstanceAs (Module ℝ (Λ × ℝ))

instance : Lattice (Plus Λ) := inferInstanceAs (Lattice (Λ × ℝ))

instance : IsOrderedAddMonoid (Plus Λ) := inferInstanceAs (IsOrderedAddMonoid (Λ × ℝ))

instance : IsOrderedModule ℝ (Plus Λ) := .of_smul_nonneg fun _ ha _ h => ⟨smul_nonneg ha h.1, mul_nonneg ha h.2⟩

instance instNontrivial : Nontrivial (Plus Λ) := inferInstanceAs (Nontrivial (Λ × ℝ))

def equiv : Plus Λ ≃ₗ[ℝ] Λ × ℝ := .refl ℝ (Λ × ℝ)

def toLp : Plus Λ ≃ₗ[ℝ] WithLp 1 (Λ × ℝ) := (equiv Λ).trans (WithLp.linearEquiv 1 ℝ _).symm

instance : NormedAddCommGroup (Plus Λ) := .induced _ _ (toLp Λ) (toLp Λ).injective

instance : NormedSpace ℝ (Plus Λ) := .induced ℝ _ _ (toLp Λ)

instance instCompleteSpace : CompleteSpace (Plus Λ) := (LinearIsometryEquiv.mk (toLp Λ) fun _ => rfl).toIsometryEquiv.completeSpace

def space : DepthSpace where
  carrier := Plus Λ
  size' := Λ.size'.coprod .id ∘ₗ (equiv Λ).toLinearMap
  norm_eq' δ := (WithLp.prod_norm_eq_of_L1 (toLp Λ δ)).trans (congrArg (· + _) (Λ.norm_eq' _))

variable {Λ}

def mk (δ : Λ) (t : ℝ) : space Λ := (δ, t)

def old (δ : space Λ) : Λ := (equiv Λ δ).1

def new (δ : space Λ) : ℝ := (equiv Λ δ).2

theorem ext {δ η : space Λ} (h : old δ = old η) (k : new δ = new η) : δ = η := Prod.ext h k

theorem size_eq (δ : space Λ) : size δ = size (old δ) + new δ := rfl

variable (Λ) in
def of : DepthHom Λ (space Λ) where
  toFun δ := mk δ 0
  map_add' _ _ := ext rfl (add_zero _).symm
  map_smul' _ _ := ext rfl (mul_zero _).symm
  map_inf' _ _ := ext rfl (min_self _).symm
  size_map' _ := add_zero _

end Plus

namespace Place

open Frac Bundle

variable {Λ} {G : Ground Λ} {D : Place G}

@[simp] theorem shift_zero (x : D.New) : shift 0 x = x := by simp [shift]

variable (D) in
@[ext] structure Lat where
  old : G.Lat
  new : D.New
  above : ∃ s, shift s D.one ≤ new
  below : ∃ t, new ≤ shift t D.one

namespace Lat

instance : Lattice D.Lat where
  le Y Z := Y.old ≤ Z.old ∧ Y.new ≤ Z.new
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.trans k.2⟩
  le_antisymm _ _ h k := Lat.ext (h.1.antisymm k.1) (h.2.antisymm k.2)
  sup Y Z := ⟨Y.old ⊔ Z.old, Y.new ⊔ Z.new, Y.above.imp fun _ => le_sup_of_le_left, let ⟨s, h⟩ := Y.below; let ⟨t, k⟩ := Z.below
    ⟨max s t, sup_le (h.trans (shift_le_shift le_sup_left le_rfl)) (k.trans (shift_le_shift le_sup_right le_rfl))⟩⟩
  inf Y Z := ⟨Y.old ⊓ Z.old, Y.new ⊓ Z.new, let ⟨s, h⟩ := Y.above; let ⟨t, k⟩ := Z.above
    ⟨min s t, le_inf ((shift_le_shift inf_le_left le_rfl).trans h) ((shift_le_shift inf_le_right le_rfl).trans k)⟩,
    Y.below.imp fun _ => inf_le_of_left_le⟩
  le_sup_left _ _ := ⟨le_sup_left, le_sup_left⟩
  le_sup_right _ _ := ⟨le_sup_right, le_sup_right⟩
  sup_le _ _ _ h k := ⟨sup_le h.1 k.1, sup_le h.2 k.2⟩
  inf_le_left _ _ := ⟨inf_le_left, inf_le_left⟩
  inf_le_right _ _ := ⟨inf_le_right, inf_le_right⟩
  le_inf _ _ _ h k := ⟨le_inf h.1 k.1, le_inf h.2 k.2⟩

variable (Y Z : D.Lat)

@[simp] theorem restrictPlace_sup : (Y ⊔ Z).old = Y.old ⊔ Z.old := rfl

@[simp] theorem sup_new : (Y ⊔ Z).new = Y.new ⊔ Z.new := rfl

@[simp] theorem restrictPlace_inf : (Y ⊓ Z).old = Y.old ⊓ Z.old := rfl

@[simp] theorem inf_new : (Y ⊓ Z).new = Y.new ⊓ Z.new := rfl

instance instMetricSpace : MetricSpace D.Lat where
  dist Y Z := dist Y.old Z.old + dist Y.new Z.new
  dist_self := by simp
  dist_comm _ _ := by simp only [dist_comm]
  dist_triangle X Y Z := by linarith [dist_triangle X.old Y.old Z.old, dist_triangle X.new Y.new Z.new]
  eq_of_dist_eq_zero h := by simpa [Lat.ext_iff] using (add_eq_zero_iff_of_nonneg dist_nonneg dist_nonneg).1 h

theorem dist_eq_add : dist Y Z = dist Y.old Z.old + dist Y.new Z.new := rfl

theorem dist_eq_sub : dist Y Z = val (Y ⊔ Z).old + val (Y ⊔ Z).new - (val (Y ⊓ Z).old + val (Y ⊓ Z).new) := by
  simp only [dist_eq_add, MetricLattice.dist_eq, restrictPlace_sup, sup_new, restrictPlace_inf, inf_new]; ring

instance : MetricLattice D.Lat where
  val Y := val Y.old + val Y.new
  val_sup_add_val_inf Y Z := by
    simp only [restrictPlace_sup, sup_new, restrictPlace_inf, inf_new]
    linarith [val_sup_add_val_inf Y.old Z.old, val_sup_add_val_inf Y.new Z.new]
  dist_eq := dist_eq_sub

theorem val_eq : val Y = val Y.old + val Y.new := rfl

theorem relVal_eq : relVal Y Z = relVal Y.old Z.old + relVal Y.new Z.new := by
  simp only [relVal, val_eq, restrictPlace_inf, inf_new]; ring

theorem isComplete_Icc : IsComplete (Set.Icc Y Z) := by
  have ind : IsUniformInducing fun X : D.Lat => (X.old, X.new) :=
    (AntilipschitzWith.of_le_mul_dist (K := 2) fun _ _ => by simp only [dist_eq_add, Prod.dist_eq, NNReal.coe_ofNat]; grind).isUniformInducing
      (LipschitzWith.mk_one fun _ _ => max_le_add_of_nonneg dist_nonneg dist_nonneg).uniformContinuous
  have := (Bundle.Lat.isComplete_Icc Y.old Z.old).completeSpace_coe
  have := (isClosed_Icc (a := Y.new) (b := Z.new)).completeSpace_coe
  rw [← isComplete_image_iff ind]
  convert ((isUniformInducing_val (Set.Icc Y.old Z.old)).prod (isUniformInducing_val (Set.Icc Y.new Z.new))).isComplete_range
  refine Set.ext fun p => ⟨fun ⟨X, h, e⟩ => ⟨(⟨X.old, h.1.1, h.2.1⟩, ⟨X.new, h.1.2, h.2.2⟩), e⟩, fun ⟨(X, x), e⟩ => ?_⟩
  exact ⟨⟨X, x, Y.above.imp fun _ h => h.trans x.2.1, Z.below.imp fun _ => x.2.2.trans⟩, ⟨⟨X.2.1, x.2.1⟩, X.2.2, x.2.2⟩, e⟩

instance : AddAction (Plus.space Λ) D.Lat where
  vadd δ Y := ⟨Plus.old δ +ᵥ Y.old, shift (Plus.new δ) Y.new,
    let ⟨_, h⟩ := Y.above; ⟨_, (shift_shift ..).ge.trans (shift_le_shift le_rfl h)⟩,
    let ⟨_, h⟩ := Y.below; ⟨_, (shift_le_shift le_rfl h).trans (shift_shift ..).le⟩⟩
  zero_vadd Y := Lat.ext (zero_vadd Λ Y.old) (shift_zero _)
  add_vadd δ η Y := Lat.ext (add_vadd (Plus.old δ) (Plus.old η) Y.old) (shift_shift (Plus.new δ) (Plus.new η) _).symm

@[simp] theorem restrictPlace_vadd (δ : Plus.space Λ) : (δ +ᵥ Y).old = Plus.old δ +ᵥ Y.old := rfl

@[simp] theorem vadd_new (δ : Plus.space Λ) : (δ +ᵥ Y).new = shift (Plus.new δ) Y.new := rfl

variable (D) in
@[simps] def of (Y : G.Lat) : D.Lat := ⟨Y, D.one, ⟨0, (shift_zero _).le⟩, 0, (shift_zero _).ge⟩

@[simps] def cut (S : G.Sub) (Y Z : D.Lat) : D.Lat := ⟨S.cut Y.old Z.old, Place.cut S Y.new Z.new,
  Z.above.imp fun _ h => h.trans (cut_spec ..).1, (Y ⊔ Z).below.imp fun _ => (cut_le_sup ..).trans⟩

theorem relVal_red (δ : Plus.space Λ) (S T : G.Sub) :
    relVal (cut S (of D G.o) (-δ +ᵥ of D G.o)) (cut T (of D G.o) (-δ +ᵥ of D G.o)) = lengthMod (Plus.old δ) S T +
      relVal (Place.cut S D.one (shift (-Plus.new δ) D.one)) (Place.cut T D.one (shift (-Plus.new δ) D.one)) := relVal_eq ..

end Lat

variable (D) in
def bundle : Bundle (Plus.space Λ) where
  Sub := G.Sub
  Lat := D.Lat
  o := .of D G.o
  val_o := by simp [Lat.val_eq]
  vadd_inf' _ _ _ := Lat.ext (Bundle.Lat.vadd_inf ..) (twist_inf ..)
  inf_vadd' δ η Y := Lat.ext (Bundle.Lat.inf_vadd (Plus.old δ) (Plus.old η) _) <|
    (congrArg (twist · Y.new) (Drop.real_mono.map_inf (Plus.new δ) (Plus.new η))).trans (inf_twist ..)
  val_vadd' δ Y := by simp [Lat.val_eq, val_twist, Plus.size_eq δ]; ring
  bounded' Y := by
    obtain ⟨δ, h⟩ := Y.old.exists_boundedBy
    obtain ⟨s, hs⟩ := Y.above
    obtain ⟨t, ht⟩ := Y.below
    exact ⟨Plus.mk δ (|s| + |t|), ⟨h.1, show 0 ≤ |s| + |t| by positivity⟩,
      ⟨h.2, (shift_le_shift (show -(|s| + |t|) ≤ s by grind) le_rfl).trans hs⟩,
      h.3, ht.trans (shift_le_shift (show t ≤ |s| + |t| by grind) le_rfl)⟩
  isComplete_Icc' := Lat.isComplete_Icc
  cut' := Lat.cut
  cut_eq' S _ _ _ _ h₁ h₂ h₃ := Lat.ext (S.cut_eq h₁.1 h₂.1 h₃.1) (cut_eq S h₁.2 h₂.2 h₃.2)
  vadd_cut' _ S _ _ := Lat.ext (Sub.vadd_cut ..) (map_cut (isShift_twist _) (vol_twist S _) ..).symm
  cut_mono' _ _ _ _ h := ⟨Sub.cut_mono_left h .., cut_mono h le_rfl _⟩
  val_cut' S δ h := by
    have le : D.one ≤ shift (Plus.new δ) D.one := (shift_zero _).ge.trans (shift_le_shift h.2 le_rfl)
    simp [Lat.val_eq, S.val_cut_o (δ := Plus.old δ) h.1, val_cut, outside, le, Plus.size_eq δ, add_mul]
  FinDeg' := Sub.FinDeg
  deg' := Sub.deg
  finDeg_bot' := .bot
  finDeg_top' := .top
  finDeg_sup' := .sup
  finDeg_inf' := .inf
  deg_bot' := G.deg_bot'
  dense' := G.dense'
  isClosed' := G.isClosed'
  bddAbove' := G.bddAbove'
  liouville' {S T δ} hS hT h := by
    rw [Lat.relVal_red, Plus.size_eq, lengthMod_eq]
    linarith [missing_add_contact_le hS hT (δ := Plus.old δ) h.1, contact_le_missing (D := D) hS hT (t := Plus.new δ) h.2]

theorem deg_eq (Y : D.Lat) (S : G.Sub) : Bundle.Lat.deg (E := D.bundle) Y S = Y.old.deg S + vol Y.new S := by
  change S.deg + (val (Lat.cut S Y (.of D G.o)) - val (Lat.cut S (.of D G.o) Y) + val Y) = _
  simp only [Lat.val_eq, Lat.cut_old, Lat.cut_new, Lat.of_old, Lat.of_new, val_cut, outside, Bundle.Lat.deg, Bundle.Lat.vol,
    val_one, vol_one, inf_comm]
  ring

theorem slopesLE_iff (Y : D.Lat) {S' S : G.Sub} {a : ℝ} :
    SlopesLE (Bundle.Lat.deg (E := D.bundle) Y) S' S a ↔ SlopesLE (fun X => Y.old.deg X + vol Y.new X) S' S a := by
  simp only [← deg_eq]
  exact ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

end Place

end FontaineMazurTheory.Local.NewPlaces
