import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Ranks.Defs
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Defs

noncomputable section

namespace SteinbergRankThree.Picard.Slices
open GaussianFoundations CategoryTheory Limits Pretriangulated Triangles

variable {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S] {D : ι → ℕ} (R : Pencils ι S)

structure Lines.IsModule {C : Type} [Triangles C] [AddAction (ι → ℤ) C] (𝓛 : Lines C ι) (D : ι → ℕ) (Y : (ι → ℕ) → C) (r : (ι → ℕ) → ℝ) (ε : ℝ) : Prop where
  Z_eq (c) : 𝓛.base.Z ((corner c : ι → ℤ) +ᵥ Y 0) = r (corner c)
  above (c) : 𝓛.base.above 0 ((corner c : ι → ℤ) +ᵥ Y 0) = 0
  below {a} : a + 1 ≤ D → ∀ c, 𝓛.base.below 0 ((corner c : ι → ℤ) +ᵥ Y a) = 0
  twist {a} : a + 1 ≤ D → ∃ N, Tri ((fun k => (a k : ℤ)) +ᵥ Y 0) (Y a) N ∧ ∀ c, 𝓛.base.mass ((corner c : ι → ℤ) +ᵥ N) ≤ ε

structure Complexes (E : Graded R.sec D) (C : ℝ) where
  T : Type
  [category : Category.{0} T]
  [preadditive : Preadditive T]
  [hasZero : HasZeroObject T]
  [hasShift : HasShift T ℤ]
  [additive : ∀ n : ℤ, (shiftFunctor T n).Additive]
  [pretriangulated : Pretriangulated T]
  [triangulated : IsTriangulated T]
  [action : AddAction (ι → ℤ) (Cls T)]
  lines : Lines (Cls T) ι
  X : (ι → ℕ) → T
  isModule : lines.IsModule D (fun a => cls (X a)) E.rank 0
  act (a b) : S → (X a ⟶ X b)
  act_one {a} : a + 1 ≤ D → act a a 1 = 𝟙 _
  act_add {a d b s t} : a + d = b → b + 1 ≤ D → s ∈ R.sec d → t ∈ R.sec d → act a b (s + t) = act a b s + act a b t
  act_mul {a d b e c s t} : a + d = b → b + e = c → c + 1 ≤ D → s ∈ R.sec e → t ∈ R.sec d → act a c (s * t) = act a b t ≫ act b c s
  act_eq_zero {a s} : a + 1 ≤ D → s ∈ R.sec 0 → E.Kills 0 s → act a a s = 0
  exact {a b c k} : a + Pi.single k 1 = b → b + Pi.single k 1 = c → c + 1 ≤ D → cone (biprod.lift (act a b (R.x k 0)) (act a b (R.x k 1))) = cls (X c)
  prev {a b k B} (f : B ⟶ X b) : a + Pi.single k 1 = b → b + 2 ≤ D → ∃ (B' : T) (f' : B' ⟶ X a), (∀ c, ∃ g, g ≫ f = f' ≫ act a b (R.x k c)) ∧
    cls B' = (-Pi.single k 1 : ι → ℤ) +ᵥ cls B ∧ cone f' = (-Pi.single k 1 : ι → ℤ) +ᵥ cone f
  next {a b k B} (f : B ⟶ X a) : 1 ≤ a → a + Pi.single k 1 = b → b + 1 ≤ D → ∃ (B' : T) (f' : B' ⟶ X b) (g : B ⊞ B ⟶ B'),
    g ≫ f' = biprod.desc (f ≫ act a b (R.x k 1)) (-f ≫ act a b (R.x k 0)) ∧ cone g = shift ((-Pi.single k 1 : ι → ℤ) +ᵥ cls B) ∧
      cls B' = (Pi.single k 1 : ι → ℤ) +ᵥ cls B ∧ cone f' = (Pi.single k 1 : ι → ℤ) +ᵥ cone f
  sub : E.Sub → (ι → ℕ) → T
  incl (A a) : sub A a ⟶ X a
  incl_act {A B : E.Sub} {a d b s} : B.obj ≤ A.obj → a + d = b → b + 1 ≤ D → s ∈ R.sec d → ∃ g, incl B a ≫ act a b s = g ≫ incl A b
  isModule_sub {A : E.Sub} {η} : 0 ≤ η → A.graded.Regular R.x η → lines.IsModule D (fun a => cls (sub A a)) A.graded.rank (C * η)
  isModule_cone {A : E.Sub} {η} : 0 ≤ η → A.graded.Regular R.x η → ∃ r, lines.IsModule D (fun a => cone (incl A a)) r (C * η)

attribute [instance] Complexes.category Complexes.preadditive Complexes.hasZero Complexes.hasShift Complexes.additive Complexes.pretriangulated
  Complexes.triangulated Complexes.action

end SteinbergRankThree.Picard.Slices
