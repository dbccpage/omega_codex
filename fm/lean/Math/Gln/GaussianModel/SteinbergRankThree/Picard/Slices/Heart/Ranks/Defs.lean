import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.StabilityConditions.Defs
import Gln.GaussianModel.Foundations.Classes.GraphMaps
import Mathlib.CategoryTheory.Triangulated.Triangulated
import Mathlib.CategoryTheory.IsomorphismClasses

noncomputable section

namespace SteinbergRankThree.Picard.Slices
open GaussianFoundations CategoryTheory Limits Pretriangulated Triangles ZeroObject

variable {T : Type} [Category.{0} T] {α : Type}

variable (T) in
def Cls : Type := Quotient (isIsomorphicSetoid T)

def cls (X : T) : Cls T := Quotient.mk _ X

theorem cls_surjective : Function.Surjective (cls (T := T)) := Quotient.mk_surjective

theorem cls_eq {X Y : T} : cls X = cls Y ↔ Nonempty (X ≅ Y) := Quotient.eq

variable [Preadditive T] [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] [IsTriangulated T]

omit [IsTriangulated T] in
theorem exists_triangle {t : Triangle T} {X Y Z : T} (m : t ∈ distTriang T) (a : cls t.obj₁ = cls X) (b : cls t.obj₂ = cls Y) (c : cls t.obj₃ = cls Z) :
    ∃ (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang T := by
  obtain ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := And.intro (cls_eq.1 a) (And.intro (cls_eq.1 b) (cls_eq.1 c))
  exact ⟨a.inv ≫ t.mor₁ ≫ b.hom, b.inv ≫ t.mor₂ ≫ c.hom, c.inv ≫ t.mor₃ ≫ a.hom⟦1⟧',
    isomorphic_distinguished _ m _ (Triangle.isoMk _ _ a b c (by simp) (by simp) (by simp)).symm⟩

instance : Triangles (Cls T) where
  Tri A E Q := ∃ t ∈ distTriang T, cls t.obj₁ = A ∧ cls t.obj₂ = E ∧ cls t.obj₃ = Q
  shift := ⟨Quotient.map (·⟦(1 : ℤ)⟧) fun _ _ => Nonempty.map (shiftFunctor ..).mapIso,
    Quotient.map (·⟦(-1 : ℤ)⟧) fun _ _ => Nonempty.map (shiftFunctor ..).mapIso,
    Quotient.ind fun X => Quotient.sound ⟨shiftShiftNeg X 1⟩, Quotient.ind fun X => Quotient.sound ⟨shiftNegShift X 1⟩⟩
  zero := cls 0
  tri_zero := Quotient.ind fun X => ⟨_, contractible_distinguished₁ X, rfl, rfl, rfl⟩
  rotate := by
    rintro ⟨A⟩ ⟨E⟩ ⟨Q⟩
    constructor <;> rintro ⟨t, m, a, b, c⟩
    · obtain ⟨f, g, h, n⟩ := exists_triangle m a b c
      exact ⟨_, rot_of_distTriang _ n, rfl, rfl, rfl⟩
    · obtain ⟨f, g, h, n⟩ := exists_triangle (Z := A⟦(1 : ℤ)⟧) m a b c
      exact ⟨_, inv_rot_of_distTriang _ n, cls_eq.2 ⟨shiftShiftNeg A 1⟩, rfl, rfl⟩
  assoc := by
    rintro ⟨A⟩ ⟨B⟩ ⟨E⟩ ⟨P⟩ ⟨Q⟩ ⟨_, m, a, b, c⟩ ⟨_, n, a', b', c'⟩
    obtain ⟨f, _, _, m⟩ := exists_triangle m a b c
    obtain ⟨g, _, _, n⟩ := exists_triangle n a' b' c'
    obtain ⟨R, _, _, o⟩ := distinguished_cocone_triangle (f ≫ g)
    exact ⟨cls R, ⟨_, o, rfl, rfl, rfl⟩, _, (Triangulated.someOctahedron rfl m n o).mem, rfl, rfl, rfl⟩

def cone {X Y : T} (f : X ⟶ Y) : Cls T := cls (distinguished_cocone_triangle f).choose

variable (T) in
structure Rank where
  rk {X Y : T} : (X ⟶ Y) → ℝ
  nonneg {X Y} (f : X ⟶ Y) : 0 ≤ rk f
  exact {t} : t ∈ distTriang T → rk t.mor₁ + rk t.mor₂ = rk (𝟙 t.obj₂)
  rk_zero {X Y} : rk (0 : X ⟶ Y) = 0
  rk_desc {B t} (m : t ∈ distTriang T) (g : B ⟶ t.obj₂) : rk (biprod.desc t.mor₁ g) = rk t.mor₁ + rk (g ≫ t.mor₂)

attribute [simp] Rank.rk_zero

structure Picture (ρ : Rank T) (X : α → T) where
  L : Lin
  [ranked : Ranked L]
  [complete : Complete L]
  unit : ℝ
  unit_pos : 0 < unit
  im (a) {B} : (B ⟶ X a) → L.Sub Unit
  rk_im (a) {B} (f : B ⟶ X a) : rk (im a f) = unit * ρ.rk f
  im_desc (a) {B B'} (f : B ⟶ X a) (g : B' ⟶ X a) : im a (biprod.desc f g) = im a f ⊔ im a g
  dense {a Y} : Y ≤ im a (𝟙 _) → ∀ ε > 0, ∃ (B : T) (f : B ⟶ X a), dist (im a f) Y < ε
  map (a b) : (X a ⟶ X b) →+ L.Map Unit Unit
  map_id {a x} : x ∈ im a (𝟙 _) → map a a (𝟙 _) x = x
  map_comp {a b c} (f : X a ⟶ X b) (g : X b ⟶ X c) : map a c (f ≫ g) = map b c g * map a b f
  im_comp {a b B} (f : B ⟶ X a) (g : X a ⟶ X b) : im b (f ≫ g) = (map a b g).image (im a f)

attribute [instance] Picture.ranked Picture.complete

end SteinbergRankThree.Picard.Slices
