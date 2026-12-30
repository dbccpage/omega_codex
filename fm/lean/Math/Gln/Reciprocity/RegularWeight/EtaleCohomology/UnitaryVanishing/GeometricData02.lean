import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.CorrespondenceSpecialisation
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
import Gln.Functoriality.SmallRank.Schemes.ProjectiveSpace.ProjectiveLineGluing
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Rank
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory NumberField IsLocalRing Polynomial
open scoped Matrix
noncomputable section
namespace IwahoriModel
variable [Rank]
open _root_.MiddleDegreeVanishing (SmoothAmbientOverTrait GenericallyEtaleCorrespondence IsFrobeniusOnProjectiveLine IsHecke Reach satakeElementarySymmetric)
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {n : ℕ}
section
variable {E : Type} [Field E] [NumberField E] (w : AutomorphyLiftingStatement.Pl E)
abbrev LocalGL₃ : Type := UnitarySimilitudeShimura.GLw w (2 * Rank.r)
abbrev KLf : Subgroup (LocalGL₃ w) := UnitarySimilitudeShimura.KOs w (2 * Rank.r)
abbrev VLf : Type := Fin (2 * Rank.r) → DefiniteUnitaryGroup.Ew E w
variable {w}
def SameInv (W₁ W₂ : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)) (δ δ' : LocalGL₃ w) : Prop :=
  UnitarySimilitudeShimura.lat w (2 * Rank.r) δ ∩ W₁ = UnitarySimilitudeShimura.lat w (2 * Rank.r) δ' ∩ W₁ ∧ W₂.mkQ '' UnitarySimilitudeShimura.lat w (2 * Rank.r) δ = W₂.mkQ '' UnitarySimilitudeShimura.lat w (2 * Rank.r) δ' ∧
    Valued.v δ.val.det = Valued.v δ'.val.det
def IsFLat (W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)) (δ δ' : LocalGL₃ w) : Prop :=
  ∀ y, y ∈ UnitarySimilitudeShimura.lat w (2 * Rank.r) δ' ↔ ∃ a ∈ UnitarySimilitudeShimura.lat w (2 * Rank.r) δ ∩ W, ∃ b ∈ UnitarySimilitudeShimura.lat w (2 * Rank.r) δ, ∃ c : DefiniteUnitaryGroup.Ew E w, Valued.v c < 1 ∧ y = a + c • b
end
structure Geo (A : SmoothAmbientOverTrait O K n) {E : Type} [Field E] [NumberField E] (w : AutomorphyLiftingStatement.Pl E) where
  P : Type 1
  act : P → LocalGL₃ w → P
  act_one : ∀ p, act p 1 = p
  act_mul : ∀ p g h, act p (g * h) = act (act p g) h
  pt : P → A.Lifts
  pt_K : ∀ p, ∀ a ∈ KLf w, pt (act p a) = pt p
  red_surj : ∀ x : A.Pts, ∃ p, (pt p).red = x
  T : ℕ → GenericallyEtaleCorrespondence A
  cnt : ∀ j, 1 ≤ j → j ≤ 2 * Rank.r → ∀ p, ∃ e : {y : Sp O ⟶ (T j).C // y ≫ (T j).c₂ = (pt p).1} ≃
    {δ : LocalGL₃ w ⧸ KLf w // δ.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ w (2 * Rank.r) j}, ∀ y, y.1 ≫ (T j).c₁ = (pt (act p (e y).1.out)).1
  Y : Set A.Xs
  clY : IsClosed Y
  dimY : ∃ m, m + 1 ≤ n ∧ TrLe A.fs Y m
  W₁ : P → Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)
  W₂ : P → Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)
  W₁_act : ∀ p δ, W₁ (act p δ) = (W₁ p).comap δ.val.mulVecLin
  W₂_act : ∀ p δ, W₂ (act p δ) = (W₂ p).comap δ.val.mulVecLin
  W_ord : ∀ p, (pt p).red.pt ∉ Y → W₁ p = W₂ p ∧ Module.finrank (DefiniteUnitaryGroup.Ew E w) (W₁ p) = Rank.r
  W_non : ∀ p, (pt p).red.pt ∈ Y → W₁ p ≤ W₂ p ∧ Module.finrank (DefiniteUnitaryGroup.Ew E w) (W₁ p) + 1 ≤ Rank.r ∧
    Rank.r + 1 ≤ Module.finrank (DefiniteUnitaryGroup.Ew E w) (W₂ p)
  red_eq : ∀ p δ δ', (pt p).red.pt ∉ Y → SameInv (W₁ p) (W₂ p) δ δ' → (pt (act p δ)).red = (pt (act p δ')).red
  fin : ∀ j, 1 ≤ j → j ≤ 2 * Rank.r → ∀ x : A.Pts, x.pt ∉ Y → {x' | (T j).Rel x' x}.Finite
  F : A.Xs ⟶ A.Xs
  F_over : F ≫ A.fs = A.fs
  F_rel : ∀ x : A.Pts, (T Rank.r).Rel (x.map F F_over) x
  F_ord : ∀ p δ, (pt p).red.pt ∉ Y → IsFLat (W₁ p) 1 δ → (pt (act p δ)).red = (pt p).red.map F F_over
  S : A.Xs ≅ A.Xs
  S_over₂ : S.hom ≫ A.fs = A.fs
  S_rel : ∀ x' x : A.Pts, (T (2 * Rank.r)).Rel x' x ↔ x' = x.map S.hom S_over₂
  FS : F ≫ S.hom = S.hom ≫ F
def Stab {A : SmoothAmbientOverTrait O K n} {E : Type} [Field E] [NumberField E] {ι : Type} {w : ι → AutomorphyLiftingStatement.Pl E} (G : ∀ v, Geo A (w v)) : Prop :=
  ∀ v v' j, 1 ≤ j → j ≤ 2 * Rank.r → ∀ x' x : A.Pts, ((G v).T j).Rel x' x →
    (x'.pt ∈ (G v').Y ↔ x.pt ∈ (G v').Y)
end IwahoriModel
