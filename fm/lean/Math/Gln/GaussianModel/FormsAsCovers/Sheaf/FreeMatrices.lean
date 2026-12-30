import Gln.GaussianModel.Ramanujan.Sheaf.Abelian
import Mathlib.Data.Matrix.Mul
import Mathlib.CategoryTheory.Preadditive.Biproducts

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Sheaf

open CategoryTheory Limits RamanujanBound

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]

structure Free (𝒜 : G → σ) where
  ι : Type
  [fintype : Fintype ι]
  [dec : DecidableEq ι]
  deg : ι → G

attribute [instance] Free.fintype Free.dec

namespace Free

variable {U V W : Free 𝒜}

def maps (V W : Free 𝒜) : AddSubgroup (Matrix W.ι V.ι B) where
  carrier := {m | ∀ j i, m j i ∈ 𝒜 (W.deg j - V.deg i)}
  zero_mem' _ _ := zero_mem _
  add_mem' a b j i := add_mem (a j i) (b j i)
  neg_mem' a j i := neg_mem (a j i)

theorem one_mem (V : Free 𝒜) : 1 ∈ maps V V := fun j i => by
  by_cases h : j = i
  · subst h; simpa using SetLike.one_mem_graded 𝒜
  · simp [h]

instance instCategory : Category.{0} (Free 𝒜) where
  Hom V W := maps V W
  id V := ⟨1, V.one_mem⟩
  comp f g := ⟨g.1 * f.1, fun k i => sum_mem fun j _ => by simpa using SetLike.mul_mem_graded (g.2 k j) (f.2 j i)⟩
  id_comp _ := Subtype.ext (Matrix.mul_one _)
  comp_id _ := Subtype.ext (Matrix.one_mul _)
  assoc _ _ _ := Subtype.ext (Matrix.mul_assoc ..).symm

instance instPreadditive : Preadditive (Free 𝒜) where
  homGroup V W := inferInstanceAs (AddCommGroup (maps V W))
  add_comp _ _ _ _ _ _ := Subtype.ext (Matrix.mul_add ..)
  comp_add _ _ _ _ _ _ := Subtype.ext (Matrix.add_mul ..)

def mat (f : V ⟶ W) : Matrix W.ι V.ι B := Subtype.val f

def homMk (m : W.ι → V.ι → B) (h : ∀ j i, m j i ∈ 𝒜 (W.deg j - V.deg i)) : V ⟶ W := ⟨m, h⟩

theorem mat_mem (f : V ⟶ W) (j i) : mat f j i ∈ 𝒜 (W.deg j - V.deg i) := f.2 j i

@[ext] theorem hom_ext {f g : V ⟶ W} (h : ∀ j i, mat f j i = mat g j i) : f = g := Subtype.ext (Matrix.ext h)
@[simp] theorem mat_homMk (m h j i) : mat (homMk m h : V ⟶ W) j i = m j i := rfl
@[simp] theorem mat_id : mat (𝟙 V) = 1 := rfl
theorem mat_comp (f : U ⟶ V) (g : V ⟶ W) (k i) : mat (f ≫ g) k i = ∑ j, mat g k j * mat f j i := rfl
@[simp] theorem mat_zero (j i) : mat (0 : V ⟶ W) j i = 0 := rfl
@[simp] theorem mat_add (f g : V ⟶ W) (j i) : mat (f + g) j i = mat f j i + mat g j i := rfl
@[simp] theorem mat_neg (f : V ⟶ W) (j i) : mat (-f) j i = -mat f j i := rfl
@[simp] theorem mat_sub (f g : V ⟶ W) (j i) : mat (f - g) j i = mat f j i - mat g j i := rfl

@[simp] theorem mat_sum {J : Type*} (s : Finset J) (f : J → (V ⟶ W)) (j i) : mat (∑ k ∈ s, f k) j i = ∑ k ∈ s, mat (f k) j i :=
  map_sum (AddMonoidHom.mk' (fun f : V ⟶ W => mat f j i) fun _ _ => rfl) ..

variable (𝒜) in
abbrev cells (ι : Type) [Fintype ι] [DecidableEq ι] (a : G) : Free 𝒜 := ⟨ι, fun _ => a⟩

def In (V : Free 𝒜) (S : Set G) : Prop := ∀ i, V.deg i ∈ S

def incl (e : V.ι → W.ι) (h : ∀ i, W.deg (e i) = V.deg i) : V ⟶ W := homMk (fun j i => (1 : Matrix _ _ B) j (e i)) fun j i => h i ▸ W.one_mem j _
def proj (e : V.ι → W.ι) (h : ∀ i, W.deg (e i) = V.deg i) : W ⟶ V := homMk (fun j i => (1 : Matrix _ _ B) (e j) i) fun j i => h j ▸ W.one_mem _ i

@[simp] theorem mat_incl_comp (e : V.ι → W.ι) (h) (f : W ⟶ U) (j i) : mat (incl e h ≫ f) j i = mat f j (e i) := by simp [mat_comp, incl, Matrix.one_apply]
@[simp] theorem mat_comp_proj (e : V.ι → W.ι) (h) (f : U ⟶ W) (j i) : mat (f ≫ proj e h) j i = mat f (e j) i := by simp [mat_comp, proj, Matrix.one_apply]

section
variable {J : Type} [Fintype J] [DecidableEq J] (V : J → Free 𝒜)

abbrev sigma : Free 𝒜 := ⟨Σ j, (V j).ι, fun p => (V p.1).deg p.2⟩

abbrev bicone : Bicone V where
  pt := sigma V
  π j := proj (V := V j) (W := sigma V) (fun i => ⟨j, i⟩) fun _ => rfl
  ι j := incl (V := V j) (W := sigma V) (fun i => ⟨j, i⟩) fun _ => rfl
  ι_π j k := by
    ext a b
    rw [mat_incl_comp]
    by_cases h : j = k
    · subst h; simp [proj, Matrix.one_apply]
    · simp [proj, h, Ne.symm h]

theorem bicone_total : ∑ j, (bicone V).π j ≫ (bicone V).ι j = 𝟙 _ := by
  ext a b
  rw [← Category.id_comp (𝟙 _), mat_sum, mat_comp]
  exact (Fintype.sum_sigma fun s : Σ j, (V j).ι => mat (𝟙 (sigma V)) a s * mat (𝟙 (sigma V)) s b).symm

end

instance : HasFiniteBiproducts (Free 𝒜) := ⟨fun _ => ⟨fun V => hasBiproduct_of_total _ (bicone_total V)⟩⟩
instance : HasBinaryBiproducts (Free 𝒜) := hasBinaryBiproducts_of_finite_biproducts _

variable (𝒜) in
abbrev twist (g : G) : Free 𝒜 ⥤ Free 𝒜 where
  obj V := ⟨V.ι, fun i => V.deg i + g⟩
  map {V W} f := homMk (fun j i => mat (V := V) (W := W) f j i) fun j i => by simpa using mat_mem f j i

instance (g) : (twist 𝒜 g).Additive := ⟨rfl⟩

def mul (V : Free 𝒜) (x : B) (a b : G) (h : x ∈ 𝒜 (b - a)) : (twist 𝒜 a).obj V ⟶ (twist 𝒜 b).obj V :=
  homMk (fun j i => if j = i then x else 0) fun j i => by by_cases e : j = i <;> simp [e, h]

theorem mul_comm (f : V ⟶ W) {x : B} {a b : G} (h : x ∈ 𝒜 (b - a)) (c : ∀ j i, Commute x (mat f j i)) :
    (twist 𝒜 a).map f ≫ W.mul x a b h = V.mul x a b h ≫ (twist 𝒜 b).map f := by
  ext j i; simp [mat_comp, mul, (c j i).eq]

variable {C D : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C] [Category D] [Preadditive D] [HasFiniteBiproducts D]

@[reducible] def val (M : GrMod 𝒜 C) : Free 𝒜 ⥤ C where
  obj V := ⨁ fun i => M.obj (V.deg i)
  map f := biproduct.matrix fun i j => M.act _ _ (mat f j i)
  map_id V := by
    ext j i
    by_cases h : j = i
    · subst h; simp [M.act_one]
    · simp [h, Ne.symm h]
  map_comp f g := by
    ext k i
    simp only [biproduct.matrix_π, biproduct.ι_desc, Category.assoc, biproduct.ι_matrix_assoc, biproduct.lift_desc, mat_comp, map_sum]
    exact Finset.sum_congr rfl fun j _ => (M.act_comp (mat_mem f j i) ..).symm

instance (M : GrMod 𝒜 C) : (val M).Additive := ⟨by intros; ext; simp⟩

theorem val_twist (M : GrMod 𝒜 C) (g : G) : val (M.twist g) = twist 𝒜 g ⋙ val M := rfl

@[simps] def valNat {M N : GrMod 𝒜 C} (u : M ⟶ N) : val M ⟶ val N where
  app V := biproduct.map fun _ => u.app _
  naturality _ _ f := by ext; simp [u.comm]

def valIso (M : GrMod 𝒜 C) (T : C ⥤ D) [T.Additive] : val M ⋙ T ≅ val (M.map T) := .symm <|
  NatIso.ofComponents (fun V => (T.mapBiproduct fun i => M.obj (V.deg i)).symm) fun {V W} f => by
    rw [Iso.symm_hom, Iso.comp_inv_eq]
    refine biproduct.hom_ext _ _ fun j => biproduct.hom_ext' _ _ fun i => ?_
    simp only [Iso.symm_hom, Functor.mapBiproduct_hom, Functor.mapBiproduct_inv, Category.assoc]
    erw [biproduct.lift_π, biproduct.ι_desc_assoc, biproduct.ι_desc_assoc]
    simp [← T.map_comp]

end Free

variable {G' T τ : Type} [AddCommGroup G'] [DecidableEq G'] [Ring T] [SetLike τ T] [AddSubgroupClass τ T] {𝒯 : G' → τ} [GradedRing 𝒯]
  {A α : Type} [Ring A] [SetLike α A] [AddSubgroupClass α A] {ℬ : G → α} [GradedRing ℬ] {C : Type*} [Category C] [Preadditive C]

variable (𝒯 𝒜) in
structure RingMap where
  deg : G' →+ G
  ring : T →+* B
  mem (g) : ∀ x ∈ 𝒯 g, ring x ∈ 𝒜 (deg g)

abbrev both (M : GrMod 𝒜 C) (φ : A →+* B) (h : ∀ g, ∀ x ∈ ℬ g, φ x ∈ 𝒜 g) (ψ : RingMap 𝒜 𝒯) (c : ∀ x y, Commute (φ x) (ψ.ring y)) :
    GrMod ℬ (GrMod 𝒯 C) where
  obj a := .mk' (fun s => M.obj (a + ψ.deg s)) (fun _ _ y _ => M.act _ _ (ψ.ring y)) (by simp) (by simp) fun s t u x y hx _ _ => by
    rw [map_mul, M.act_comp (by simpa using ψ.mem _ _ hx)]
  act a b := .mk' (fun x => GrMod.homMk (fun s => M.act _ _ (φ x)) fun s t y hy => by
    rw [GrMod.mk'_act hy, GrMod.mk'_act hy, M.act_comp (by simpa using ψ.mem _ _ hy), M.act_comp' (by simpa using ψ.mem _ _ hy), (c x y).eq])
    fun x y => by ext; simp
  act_of_ne m n := GrMod.hom_ext fun s => M.act_of_ne (h _ _ m) (by simpa [← add_assoc])
  act_one a := by ext; simp
  act_mul c y m e := GrMod.hom_ext fun s => (congrArg _ (map_mul φ ..)).trans (M.act_mul _ _ (h _ _ m) (by simpa [← add_assoc]))

abbrev central (M : GrMod 𝒜 C) (ψ : RingMap 𝒜 𝒯) (c : ∀ x y, Commute x (ψ.ring y)) : GrMod 𝒜 (GrMod 𝒯 C) :=
  both M (.id B) (fun _ _ => id) ψ c

instance instHasFiniteBiproductsGrMod {C : Type*} [Category C] [Abelian C] : HasFiniteBiproducts (GrMod 𝒯 C) := Abelian.hasFiniteBiproducts

def rowIso {C : Type*} [Category C] [Abelian C] [HasFiniteBiproducts C] (M : GrMod 𝒜 C) (ψ : RingMap 𝒜 𝒯) (c) (s : G') :
    Free.val (central M ψ c) ⋙ GrMod.eval 𝒯 C s ≅ Free.twist 𝒜 (ψ.deg s) ⋙ Free.val M := Free.valIso (central M ψ c) (GrMod.eval 𝒯 C s)

end FormsAsCovers.Sheaf
