import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.ReductionSystems
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.Statement
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChangeLemmas
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
section
open NumberField
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank] {E : Type} [Field E] [NumberField E]
def diagonalPrimePowers (u : AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0) (e : Fin (2 * Rank.r) → ℤ) : LocalGL₃ u :=
  ⟨Matrix.diagonal fun i => (l : DefiniteUnitaryGroup.Ew E u) ^ e i, Matrix.diagonal fun i => (l : DefiniteUnitaryGroup.Ew E u) ^ (-e i), by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i
    rw [← zpow_add₀ (by exact_mod_cast hl)]; simp, by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i
    rw [← zpow_add₀ (by exact_mod_cast hl)]; simp⟩
def dlt (u : AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0) (a : ℕ) : LocalGL₃ u := diagonalPrimePowers u l hl fun i => if i.val < a then 0 else 1
def lam (u : AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0) (j : ℕ) : LocalGL₃ u := diagonalPrimePowers u l hl fun i => if i.val < j then 1 else 0
variable {ι : Type} (v : ι → AutomorphyLiftingStatement.Pl E)
abbrev GG : Type := ∀ a, LocalGL₃ (v a)
def LatticeChainStabiliser (l : ℕ) (hl : l ≠ 0) (S : Set (ι × ℕ)) : Subgroup (GG v) :=
  Subgroup.pi Set.univ (fun a => KLf (v a)) ⊓
    ⨅ x ∈ S, ((KLf (v x.1)).map (MulAut.conj (dlt (v x.1) l hl x.2)).toMonoidHom).comap (Pi.evalMonoidHom _ x.1)
def SIw (ι : Type) : Set (ι × ℕ) := {x | 1 ≤ x.2 ∧ x.2 < 2 * Rank.r}
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
structure AllPlacesAboveLSetting : Type 1 extends Cy where
  ι : Type
  [fι : Fintype ι]
  [dι : DecidableEq ι]
  w : ι → D.I
  E : Type
  [fE : Field E]
  [nE : NumberField E]
  v : ι → AutomorphyLiftingStatement.Pl E
  lw : ∀ a, PELLocalDataAtPlace D L (w a) (v a)
  inc : GG v →* D.G
  inc_one : ∀ a δ, inc (Pi.mulSingle a δ) = (lw a).inc δ
  off : ∀ a b, a ≠ b → ∀ y, (lw b).ι₁ y ∈ (lw a).Vo ∧ (lw b).ι₂ y ∈ (lw a).Vo
  rep : ∀ u, ∃ a, u = w a ∨ u = L.c (w a)
  sep : ∀ a b, a ≠ b → w a ≠ w b ∧ w a ≠ L.c (w b)
  hdm : dm = Rank.r ^ 2 * Fintype.card ι
  J : ∀ a j, j ≤ 2 * Rank.r → HeckeCorrespondenceScheme toCy.toCx (w a) j
attribute [instance] AllPlacesAboveLSetting.fι AllPlacesAboveLSetting.dι AllPlacesAboveLSetting.fE AllPlacesAboveLSetting.nE
namespace AllPlacesAboveLSetting
variable (c : AllPlacesAboveLSetting)
abbrev cx : Cx := c.toCy.toCx
theorem lne : c.L.l ≠ 0 := c.L.prime.ne_zero
abbrev SubgroupSchemeAtPlace (a : c.ι) (b : ℕ) : HeckeCorrespondenceScheme c.cx (c.w a) (2 * Rank.r - b) := c.J a _ (Nat.sub_le _ _)
abbrev dl (a : c.ι) (b : ℕ) : LocalGL₃ (c.v a) := dlt (c.v a) c.L.l c.lne b
abbrev lm (a : c.ι) (j : ℕ) : LocalGL₃ (c.v a) := lam (c.v a) c.L.l c.lne j
abbrev LocalLevelStabiliser (S : Set (c.ι × ℕ)) : Subgroup (GG c.v) := LatticeChainStabiliser c.v c.L.l c.lne S
def SchemeLevelSubgroup (S : Set (c.ι × ℕ)) : Set c.D.G := {g | g ∈ c.i.K ∧ (fun a => (c.lw a).cw g) ∈ c.LocalLevelStabiliser S}
end AllPlacesAboveLSetting
def GenEt (c : AllPlacesAboveLSetting) {C X : SmallScheme₄} (m : C ⟶ X) (f : X ⟶ Sp c.O₀) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (s : c.O₀ →+* K) (Xe Ce : SmallScheme₄) (g : Xe ⟶ X) (fe : Xe ⟶ Sp K) (gC : Ce ⟶ C)
    (d : Ce ⟶ Xe), Function.Injective s → IsPullback g fe f (spm s) → IsPullback gC d m g → IsFinite d ∧ Etale d
structure XL₀ (c : AllPlacesAboveLSetting) (S : Set (c.ι × ℕ)) : Type 1 where
  C : SmallScheme₄
  π : C ⟶ c.S.X
  pr : ∀ x ∈ S, C ⟶ (c.SubgroupSchemeAtPlace x.1 x.2).C
  ov : ∀ x hx, pr x hx ≫ (c.SubgroupSchemeAtPlace x.1 x.2).c₂ = π
def StdAt (c : AllPlacesAboveLSetting) (S : Set (c.ι × ℕ)) {Ω : Type} [Field Ω] (s : c.O₀ →+* Ω) (y : Sp Ω ⟶ c.S.X)
    (z : ∀ x ∈ S, Sp Ω ⟶ (c.SubgroupSchemeAtPlace x.1 x.2).C) (p : InfiniteLevelPoint c.D (s.comp c.s₀)) : Prop :=
  c.cx.IsPointOfTowerPoint s p y ∧ ∀ x hx, ∃ p', IsPt (c.SubgroupSchemeAtPlace x.1 x.2) s ((c.lw x.1).inc (c.dl x.1 x.2)) (z x hx) p p'
variable {c : AllPlacesAboveLSetting} {S S' : Set (c.ι × ℕ)}
abbrev XL₀.f (X : XL₀ c S) : X.C ⟶ Sp c.O₀ := X.π ≫ c.S.f
def XL₀.IsLevelPointOf (X : XL₀ c S) {Ω : Type} [Field Ω] (s : c.O₀ →+* Ω) (z : Sp Ω ⟶ X.C) (p : InfiniteLevelPoint c.D (s.comp c.s₀)) : Prop :=
  StdAt c S s (z ≫ X.π) (fun x hx => z ≫ X.pr x hx) p
variable (c S) in
structure FlagLevelScheme : Type 1 extends XL₀ c S where
  flat : Flat toXL₀.f
  red : IsReduced C
  isProperProj : IsProper π
  qp : ∃ (Xb : SmallScheme₄) (fb : Xb ⟶ Sp c.O₀) (m : C ⟶ Xb), EtaleCohomologyTheory.IsProj fb ∧ m ≫ fb = toXL₀.f ∧ LocallyQuasiFinite m
  ext : ∀ (T : SmallScheme₄) (z z' : T ⟶ C), z ≫ π = z' ≫ π → (∀ x hx, z ≫ pr x hx = z' ≫ pr x hx) → z = z'
  surj : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : c.O₀ →+* Ω) (z : Sp Ω ⟶ C), Function.Injective s →
    z ≫ toXL₀.f = spm s → ∃ p, toXL₀.IsLevelPointOf s z p
  lift : ∀ (T : SmallScheme₄) (y : T ⟶ c.S.X) (z : ∀ x ∈ S, T ⟶ (c.SubgroupSchemeAtPlace x.1 x.2).C), IsReduced T →
    (∀ t : T, ∃ t' : T, t' ⤳ t ∧ ((y ≫ c.S.f) t').asIdeal = ⊥) → (∀ x hx, z x hx ≫ (c.SubgroupSchemeAtPlace x.1 x.2).c₂ = y) →
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : c.O₀ →+* Ω) (t : Sp Ω ⟶ T), Function.Injective s →
      t ≫ y ≫ c.S.f = spm s → ∃ p, StdAt c S s (t ≫ y) (fun x hx => t ≫ z x hx) p) →
    ∃ m : T ⟶ C, m ≫ π = y ∧ ∀ x hx, m ≫ pr x hx = z x hx
  et : GenEt c π c.S.f
structure XC₀ (X : FlagLevelScheme c S) (X' : FlagLevelScheme c S') (a : c.ι) (j : ℕ) (hj : j ≤ 2 * Rank.r) : Type 1 where
  C : SmallScheme₄
  c₁ : C ⟶ X'.C
  c₂ : C ⟶ X.C
  m : C ⟶ (c.J a j hj).C
  m₁ : m ≫ (c.J a j hj).c₁ = c₁ ≫ X'.π
  m₂ : m ≫ (c.J a j hj).c₂ = c₂ ≫ X.π
  ov : c₁ ≫ X'.toXL₀.f = c₂ ≫ X.toXL₀.f
def XC₀.IsCorrespondencePointOf {X : FlagLevelScheme c S} {X' : FlagLevelScheme c S'} {a : c.ι} {j : ℕ} {hj : j ≤ 2 * Rank.r} (γ : XC₀ X X' a j hj) (g : LocalGL₃ (c.v a))
    {Ω : Type} [Field Ω] (s : c.O₀ →+* Ω) (z : Sp Ω ⟶ γ.C) (p p' : InfiniteLevelPoint c.D (s.comp c.s₀)) : Prop :=
  X.toXL₀.IsLevelPointOf s (z ≫ γ.c₂) p ∧ X'.toXL₀.IsLevelPointOf s (z ≫ γ.c₁) p' ∧ IsPt (c.J a j hj) s ((c.lw a).inc g) (z ≫ γ.m) p p'
structure HeckeCorrespondenceScheme₃ (X : FlagLevelScheme c S) (X' : FlagLevelScheme c S') (a : c.ι) (j : ℕ) (hj : j ≤ 2 * Rank.r) (g : LocalGL₃ (c.v a)) : Type 1
    extends XC₀ X X' a j hj where
  flat : Flat (c₂ ≫ X.toXL₀.f)
  red : IsReduced C
  fin : IsFinite (pullback.lift c₁ c₂ ov)
  pr₁ : IsProper c₁
  pr₂ : IsProper c₂
  ext : ∀ (T : SmallScheme₄) (z z' : T ⟶ C), z ≫ c₁ = z' ≫ c₁ → z ≫ c₂ = z' ≫ c₂ → z ≫ m = z' ≫ m → z = z'
  surj : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : c.O₀ →+* Ω) (z : Sp Ω ⟶ C), Function.Injective s →
    z ≫ c₂ ≫ X.toXL₀.f = spm s → ∃ p p', toXC₀.IsCorrespondencePointOf g s z p p'
  ex : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : c.O₀ →+* Ω) (p p' : InfiniteLevelPoint c.D (s.comp c.s₀)),
    Function.Injective s → Rel ((c.lw a).inc g) p p' → ∃ z, toXC₀.IsCorrespondencePointOf g s z p p'
  et₁ : GenEt c c₁ X'.toXL₀.f
  et₂ : GenEt c c₂ X.toXL₀.f
def Cfg (c : AllPlacesAboveLSetting) {I : Type} (pl : I → c.ι) (r : I → ℕ) (γ : ∀ i, LocalGL₃ (c.v (pl i))) {Ω : Type} [Field Ω] (s : c.O₀ →+* Ω)
    (u : NaiveModuliObject c.i Ω) (u' : I → AbS Ω c.D.g) (Φ : ∀ i, Hom u.X (u' i)) (p : InfiniteLevelPoint c.D (s.comp c.s₀)) : Prop :=
  ∃ θ, IwahoriModel.IsogenyCorrespondence.IsLevelImageBy c.i p u θ ∧ ∀ i (y : VLf (c.v (pl i))), Hom.app (Φ i) _ (Hom.app θ _ (p.μ.η ((c.lw (pl i)).ι₁ y))) = 0 ↔
    (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v (pl i))) ^ r i • y ∈ UnitarySimilitudeShimura.lat (c.v (pl i)) (2 * Rank.r) (γ i)
def TorsInv : Prop := ∀ (c : AllPlacesAboveLSetting) (I : Type) [Finite I] (pl : I → c.ι) (r : I → ℕ) (γ : ∀ i, LocalGL₃ (c.v (pl i))) (T : Type)
  [CommRing T] [IsNoetherianRing T] [IsLocalRing T] [Algebra ℚ T] (s : c.O₀ →+* T) (x : Sp T ⟶ c.S.X) (u : NaiveModuliObject c.i T)
  (u' : I → AbS T c.D.g) (Φ : ∀ i, Hom u.X (u' i)) (N : ℕ), c.cx.IsObjectAtPoint s x u →
  0 < N → (∀ i, ∃ ψ : Hom (u' i) u.X, Hom.comp ψ (Φ i) = N • Hom.id u.X) →
  ∀ (Ω₁ Ω₂ : Type) [Field Ω₁] [IsAlgClosed Ω₁] [CharZero Ω₁] [Field Ω₂] [IsAlgClosed Ω₂] [CharZero Ω₂] (σ₁ : T →+* Ω₁)
    (σ₂ : T →+* Ω₂) (u₁ : NaiveModuliObject c.i Ω₁) (u₂ : NaiveModuliObject c.i Ω₂) (u₁' : I → AbS Ω₁ c.D.g) (u₂' : I → AbS Ω₂ c.D.g)
    (g₁ : u₁.X.A ⟶ u.X.A) (g₂ : u₂.X.A ⟶ u.X.A) (g₁' : ∀ i, (u₁' i).A ⟶ (u' i).A) (g₂' : ∀ i, (u₂' i).A ⟶ (u' i).A)
    (Φ₁ : ∀ i, Hom u₁.X (u₁' i)) (Φ₂ : ∀ i, Hom u₂.X (u₂' i)), IsBaseChangeUpToLocallyTrivial σ₁ u u₁ g₁ → IsBaseChangeUpToLocallyTrivial σ₂ u u₂ g₂ →
    (∀ i, IsBC σ₁ (u' i) (u₁' i) (g₁' i) ∧ Hom.m (Φ₁ i) ≫ g₁' i = g₁ ≫ Hom.m (Φ i)) →
    (∀ i, IsBC σ₂ (u' i) (u₂' i) (g₂' i) ∧ Hom.m (Φ₂ i) ≫ g₂' i = g₂ ≫ Hom.m (Φ i)) →
    (∃ p, Cfg c pl r γ (σ₁.comp s) u₁ u₁' Φ₁ p) → ∃ p, Cfg c pl r γ (σ₂.comp s) u₂ u₂' Φ₂ p
def KerPt : Prop := ∀ (c : AllPlacesAboveLSetting) (a : c.ι) (j : ℕ) (J : HeckeCorrespondenceScheme c.cx (c.w a) j) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  (s : c.O₀ →+* Ω) (z : Sp Ω ⟶ J.C) (u u' : NaiveModuliObject c.i Ω) (φ : Hom u.X u'.X) (p : InfiniteLevelPoint c.D (s.comp c.s₀)) (θ : Hom p.X u.X),
  1 ≤ j → j ≤ 2 * Rank.r → Function.Injective s → J.Rep s z u u' φ → IwahoriModel.IsogenyCorrespondence.IsLevelImageBy c.i p u θ →
  ∀ δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ (c.v a) (2 * Rank.r) j,
  ((∃ p', IsPt J s ((c.lw a).inc δ) z p p') ↔ ∀ y : VLf (c.v a), Hom.app φ _ (Hom.app θ _ (p.μ.η ((c.lw a).ι₁ y))) = 0 ↔
    (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) • y ∈ UnitarySimilitudeShimura.lat (c.v a) (2 * Rank.r) δ) ∧
  ∀ p', IsPt J s ((c.lw a).inc δ) z p p' → ∃ θ', IwahoriModel.IsogenyCorrespondence.IsLevelImageBy c.i p' u' θ' ∧
    ∀ y, Hom.app φ _ (Hom.app θ _ (p.μ.η ((c.lw a).inc δ • y))) = Hom.app θ' _ (p'.μ.η (c.L.l • y))
def LocalGroupProperties : Prop := ∀ c : AllPlacesAboveLSetting,
  (∀ a b, b ≤ 2 * Rank.r → c.dl a b ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ (c.v a) (2 * Rank.r) (2 * Rank.r - b) ∧
    c.lm a b ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ (c.v a) (2 * Rank.r) b) ∧
  (∀ g a, (c.lw a).cw (c.inc g) = g a) ∧ (∀ g, c.inc g ∈ c.i.K ↔ ∀ a, g a ∈ KLf (c.v a)) ∧
  (∀ k ∈ c.i.K, (∀ a, (c.lw a).cw k ∈ KLf (c.v a)) ∧ ∀ g, Commute (k * (c.inc fun a => (c.lw a).cw k)⁻¹) (c.inc g)) ∧
  ∀ S, ((c.LocalLevelStabiliser S).subgroupOf (c.LocalLevelStabiliser ∅)).FiniteIndex
def LevelModelsExist : Prop := ∀ (c : AllPlacesAboveLSetting) (S : Set (c.ι × ℕ)), S ⊆ SIw c.ι → Nonempty (FlagLevelScheme c S)
def CorrespondenceModelsExist : Prop := ∀ (c : AllPlacesAboveLSetting) (S S' : Set (c.ι × ℕ)) (X : FlagLevelScheme c S) (X' : FlagLevelScheme c S') (a : c.ι) (j : ℕ) (hj : j ≤ 2 * Rank.r),
  S ⊆ SIw c.ι → S' ⊆ SIw c.ι → 1 ≤ j → ∀ g ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ (c.v a) (2 * Rank.r) j, Nonempty (HeckeCorrespondenceScheme₃ X X' a j hj g)
def LevelModelGeometricPoints : Prop := ∀ (c : AllPlacesAboveLSetting) (S : Set (c.ι × ℕ)), S ⊆ SIw c.ι → ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  (s : c.O₀ →+* Ω), Function.Injective s →
  (∀ p, ∃ y z, StdAt c S s y z p) ∧
  ∀ y z p y' z' p', StdAt c S s y z p → StdAt c S s y' z' p' → (y = y' ∧ z = z' ↔ ∃ k ∈ c.SchemeLevelSubgroup S, Rel k p p')
end UnitaryVanishing
end
end
section
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
structure ModuliProblemHypotheses : Prop where
  basicHypotheses : IwahoriModel.LocalIsogenyCalculus
  height : IwahoriModel.Height
  rkCalc : IwahoriModel.RkCalc
  nilCalc : IwahoriModel.NilCalc
  factP : IwahoriModel.OrdinaryIsogenyDeterminedByPoints
  rsysW : IwahoriModel.ReductionSystemSubspaces
  latT : IwahoriModel.LatticesOfHeckeType
  ordCM : IwahoriModel.OrdinaryCMPoints₂
  polOf : IwahoriModel.SG.PolOf
  isogO : IwahoriModel.SG.IsogenyAttachedCharZero
  typLat : IwahoriModel.SG.TypeIsogenyFromLattice
  spCalc : IwahoriModel.SG.SpecializationMapOntoTorsion
  isogT : IwahoriModel.SG.IsogenyReductionCommonRing
  isogM : IwahoriModel.SG.IsogenyReductionAlgebraicModels
  relCalc : IwahoriModel.SG.RelCalc
  act : IwahoriModel.SG.Act
  entry : IwahoriModel.SG.Entry
  lvCalc : IwahoriModel.SG.LevelStructureCalculus
  objAt : IwahoriModel.IsogenyCorrespondence.ObjAt
  killingLocusClosed : IwahoriModel.IsogenyCorrespondence.KillsKernelIsClosed
  isogMult : IwahoriModel.IsogenyCorrespondence.IsogMult
  dict : IwahoriModel.IsogenyCorrespondence.IsogenyLatticeDictionary
  correspondenceExists : IwahoriModel.IsogenyCorrespondence.HeckeCorrespondenceExists
  cjProp : IwahoriModel.IsogenyCorrespondence.HeckeCorrLegsProper
  legsFiniteEtale : IwahoriModel.IsogenyCorrespondence.HeckeCorrLegsFiniteEtale
  cjFour : IwahoriModel.IsogenyCorrespondence.HeckeCorrTopLegsIso
  cjPts : IwahoriModel.IsogenyCorrespondence.HeckeCorrGeometricPoints
  corrOf : IwahoriModel.IsogenyCorrespondence.HeckeCorrIntegralPoints
  atwOf : IwahoriModel.IsogenyCorrespondence.IsogenyAtPlaceIffClosedConditions
  strMem : IwahoriModel.IsogenyCorrespondence.StrMem
  strEq : IwahoriModel.IsogenyCorrespondence.StrEq
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
namespace ModelFibreProductPoints

structure CorrespondenceFibreProduct₃ (c : AllPlacesAboveLSetting) (S : Set (c.ι × ℕ)) : Type 1 extends XL₀ c S where
  isProperFibreProductProj : IsProper π
  qc : QuasiCompact toXL₀.f
  lft : LocallyOfFiniteType toXL₀.f
  qp : ∃ (Xb : SmallScheme₄) (fb : Xb ⟶ Sp c.O₀) (m : C ⟶ Xb), EtaleCohomologyTheory.IsProj fb ∧ m ≫ fb = toXL₀.f ∧ LocallyQuasiFinite m
  ext : ∀ (T : SmallScheme₄) (z z' : T ⟶ C), z ≫ π = z' ≫ π → (∀ x hx, z ≫ pr x hx = z' ≫ pr x hx) → z = z'
  lift : ∀ (T : SmallScheme₄) (y : T ⟶ c.S.X) (z : ∀ x ∈ S, T ⟶ (c.SubgroupSchemeAtPlace x.1 x.2).C), (∀ x hx, z x hx ≫ (c.SubgroupSchemeAtPlace x.1 x.2).c₂ = y) →
    ∃ m : T ⟶ C, m ≫ π = y ∧ ∀ x hx, m ≫ pr x hx = z x hx
  et : GenEt c π c.S.f

variable {c : AllPlacesAboveLSetting} {S : Set (c.ι × ℕ)}

def CorrespondenceFibreProduct₃.IsGen (W : CorrespondenceFibreProduct₃ c S) (t : W.C) : Prop := (W.f.base t).asIdeal = ⊥

def CorrespondenceFibreProduct₃.good (W : CorrespondenceFibreProduct₃ c S) : Set W.C := {t | W.IsGen t ∧ ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  (s : c.O₀ →+* Ω) (q : Sp Ω ⟶ W.C), Function.Injective s → q ≫ W.f = spm s → q.base (closedPoint Ω) = t →
    ∃ p, W.IsLevelPointOf s q p}

theorem geo_pt {O : Type} [CommRing O] [CharZero O] {X : SmallScheme₄} (f : X ⟶ Sp O) (t : X) (ht : (f.base t).asIdeal = ⊥) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : CharZero Ω) (s : O →+* Ω) (q : Sp Ω ⟶ X),
      Function.Injective s ∧ q ≫ f = spm s ∧ q.base (closedPoint Ω) = t := by
  let Ω := AlgebraicClosure (X.residueField t)
  let q : Sp Ω ⟶ X := spm (algebraMap (X.residueField t) Ω) ≫ X.fromSpecResidueField t
  let s : O →+* Ω := (Spec.preimage (q ≫ f)).hom
  have hs : spm s = q ≫ f := Spec.map_preimage _
  have hq : q.base (closedPoint Ω) = t := by
    show (X.fromSpecResidueField t).base ((spm (algebraMap (X.residueField t) Ω)).base (closedPoint Ω)) = t
    exact X.fromSpecResidueField_apply t _
  have hinj : Function.Injective s := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have h1 : ((spm s).base (closedPoint Ω)).asIdeal = ⊥ := by
      rw [hs]; change (f.base (q.base (closedPoint Ω))).asIdeal = ⊥; rw [hq]; exact ht
    have h2 : a ∈ ((spm s).base (closedPoint Ω)).asIdeal := by
      change s a ∈ (closedPoint Ω).asIdeal
      rw [ha]; exact Ideal.zero_mem _
    rw [h1] at h2; exact h2
  have : CharZero Ω := charZero_of_injective_ringHom hinj
  exact ⟨Ω, inferInstance, inferInstance, this, s, q, hinj, hs.symm, hq⟩

theorem lift_red {G Y Z : SmallScheme₄} (i : G ⟶ Y) [IsClosedImmersion i] [IsReduced Z] (f : Z ⟶ Y)
    (h : Set.range f.base ⊆ Set.range i.base) : ∃ g : Z ⟶ G, g ≫ i = f := by
  have : Surjective (pullback.snd i f) := ⟨fun z => by
    have hz : z ∈ Set.range (pullback.snd i f).base := by
      rw [Scheme.Pullback.range_snd]
      exact h ⟨z, rfl⟩
    exact hz⟩
  have := isIso_of_isClosedImmersion_of_surjective (pullback.snd i f)
  exact ⟨inv (pullback.snd i f) ≫ pullback.fst i f, by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

end ModelFibreProductPoints
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryVanishing
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
namespace SpecMapFactorization₂

theorem specMap_comp_eq₅ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    spm (g.comp f) = spm g ≫ spm f := by
  simp only [spm, CommRingCat.ofHom_comp, Spec.map_comp]

theorem specMap_inj₂ {A B : Type} [CommRing A] [CommRing B] {f g : A →+* B} (h : spm f = spm g) : f = g := by
  have := Spec.map_injective h
  exact CommRingCat.hom_ext_iff.1 this |>.trans rfl

abbrev ratAlg (T : Type) [CommRing T] (h : ∀ n : ℕ, n ≠ 0 → IsUnit (n : T)) : Algebra ℚ T :=
  (IsLocalization.lift (M := nonZeroDivisors ℤ) (S := ℚ) (g := Int.castRingHom T) (fun y => by
    have hy : (y : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero y
    have hn : (y : ℤ).natAbs ≠ 0 := Int.natAbs_ne_zero.2 hy
    rcases Int.natAbs_eq (y : ℤ) with e | e
    · rw [e]; simpa using h _ hn
    · rw [e]; simpa using (h _ hn).neg)).toAlgebra

theorem fac_one {X : SmallScheme₄} {Ω : Type} [Field Ω] (q : Sp Ω ⟶ X) {b : X} (h : q.base (closedPoint Ω) ⤳ b) :
    ∃ σ : X.presheaf.stalk b →+* Ω, spm σ ≫ X.fromSpecStalk b = q := by
  refine ⟨(X.presheaf.stalkSpecializes h ≫ Scheme.stalkClosedPointTo q).hom, ?_⟩
  have e1 := Scheme.Spec_stalkClosedPointTo_fromSpecStalk q
  have e2 := Scheme.SpecMap_stalkSpecializes_fromSpecStalk h
  show Spec.map (X.presheaf.stalkSpecializes h ≫ Scheme.stalkClosedPointTo q) ≫ X.fromSpecStalk b = q
  rw [Spec.map_comp, Category.assoc, e2]
  exact e1

theorem fac {O : Type} [CommRing O] [IsNoetherianRing O] [CharZero O] {X : SmallScheme₄} (f : X ⟶ Sp O) [LocallyOfFiniteType f]
    {a b : X} (hab : a ⤳ b) (hb : (f.base b).asIdeal = ⊥) {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] (q₁ : Sp Ω₁ ⟶ X)
    (q₂ : Sp Ω₂ ⟶ X) (h₁ : q₁.base (closedPoint Ω₁) = a ∨ q₁.base (closedPoint Ω₁) = b)
    (h₂ : q₂.base (closedPoint Ω₂) = a ∨ q₂.base (closedPoint Ω₂) = b) :
    ∃ (T : Type) (_ : CommRing T) (_ : IsNoetherianRing T) (_ : IsLocalRing T) (_ : Algebra ℚ T) (s : O →+* T)
      (y : Sp T ⟶ X) (σ₁ : T →+* Ω₁) (σ₂ : T →+* Ω₂), y ≫ f = spm s ∧ spm σ₁ ≫ y = q₁ ∧ spm σ₂ ≫ y = q₂ := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have sp : ∀ {Ω : Type} [Field Ω] (q : Sp Ω ⟶ X), (q.base (closedPoint Ω) = a ∨ q.base (closedPoint Ω) = b) →
      q.base (closedPoint Ω) ⤳ b := fun q h => h.elim (fun e => e ▸ hab) (fun e => e ▸ specializes_rfl)
  obtain ⟨σ₁, e₁⟩ := fac_one q₁ (sp q₁ h₁)
  obtain ⟨σ₂, e₂⟩ := fac_one q₂ (sp q₂ h₂)
  let T := X.presheaf.stalk b
  let y : Sp T ⟶ X := X.fromSpecStalk b
  let s : O →+* T := (Spec.preimage (y ≫ f)).hom
  have hs : spm s = y ≫ f := Spec.map_preimage _
  have hc : ((spm s).base (closedPoint T)).asIdeal = ⊥ := by
    rw [hs]; change (f.base (y.base (closedPoint T))).asIdeal = ⊥
    rw [show y.base (closedPoint T) = b from Scheme.fromSpecStalk_closedPoint]; exact hb
  have hu : ∀ n : ℕ, n ≠ 0 → IsUnit (n : T) := fun n hn => by
    rw [← map_natCast s n, ← IsLocalRing.notMem_maximalIdeal]
    intro hm
    have h2 : (n : O) ∈ ((spm s).base (closedPoint T)).asIdeal := hm
    rw [hc] at h2
    exact hn (Nat.cast_eq_zero.1 h2)
  exact ⟨T, inferInstance, inferInstance, inferInstance, ratAlg T hu, s, y, σ₁, σ₂, hs.symm, e₁, e₂⟩

theorem comp_eq {O : Type} [CommRing O] {X : SmallScheme₄} (f : X ⟶ Sp O) {T Ω : Type} [CommRing T] [Field Ω] {s : O →+* T}
    {y : Sp T ⟶ X} {σ : T →+* Ω} {q : Sp Ω ⟶ X} {s' : O →+* Ω} (hy : y ≫ f = spm s) (hq : spm σ ≫ y = q)
    (hs : q ≫ f = spm s') : σ.comp s = s' :=
  specMap_inj₂ (by rw [specMap_comp_eq₅, ← hy, ← hs, ← hq, Category.assoc])

end SpecMapFactorization₂
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
namespace GenericallyEtaleStability
variable {c : AllPlacesAboveLSetting}

theorem genEt_comp {C Y X : SmallScheme₄} (m₁ : C ⟶ Y) (m₂ : Y ⟶ X) (f : X ⟶ Sp c.O₀) (h₁ : GenEt c m₁ (m₂ ≫ f))
    (h₂ : GenEt c m₂ f) : GenEt c (m₁ ≫ m₂) f := by
  intro K _ _ s Xe Ce g fe gC d hs hX hC
  have hY : IsPullback (pullback.fst m₂ g) (pullback.snd m₂ g) m₂ g := IsPullback.of_hasPullback m₂ g
  have hYK := hY.paste_vert hX
  let d₁ : Ce ⟶ pullback m₂ g := hY.lift (gC ≫ m₁) d (by rw [Category.assoc, hC.w])
  have e : d₁ ≫ pullback.snd m₂ g = d := hY.lift_snd _ _ _
  have hC₁ : IsPullback gC d₁ m₁ (pullback.fst m₂ g) :=
    IsPullback.of_bot (by rw [e]; exact hC) (hY.lift_fst _ _ _).symm hY
  obtain ⟨f₁, e₁⟩ := h₁ K s _ _ _ _ _ _ hs hYK hC₁
  obtain ⟨f₂, e₂⟩ := h₂ K s _ _ _ _ _ _ hs hX hY
  rw [← e]
  exact ⟨inferInstance, inferInstance⟩

theorem genericallyEtale_baseChange {C X C' X' : SmallScheme₄} (m : C ⟶ X) (f : X ⟶ Sp c.O₀) (m' : C' ⟶ X') (h' : C' ⟶ C) (h : X' ⟶ X)
    (hP : IsPullback h' m' m h) (hm : GenEt c m f) : GenEt c m' (h ≫ f) := by
  intro K _ _ s Xe Ce g fe gC d hs hX hC
  have hX₀ : IsPullback (pullback.fst f (spm s)) (pullback.snd f (spm s)) f (spm s) := IsPullback.of_hasPullback _ _
  let k : Xe ⟶ pullback f (spm s) := hX₀.lift (g ≫ h) fe (by rw [Category.assoc, hX.w])
  have hC₀ : IsPullback (pullback.fst m (pullback.fst f (spm s))) (pullback.snd m (pullback.fst f (spm s))) m
    (pullback.fst f (spm s)) := IsPullback.of_hasPullback _ _
  obtain ⟨f₀, e₀⟩ := hm K s _ _ _ _ _ _ hs hX₀ hC₀
  have hk : g ≫ h = k ≫ pullback.fst f (spm s) := (hX₀.lift_fst _ _ _).symm
  have big : IsPullback (gC ≫ h') d m (k ≫ pullback.fst f (spm s)) := by
    rw [← hk]; exact hC.paste_horiz hP
  let e : Ce ⟶ pullback m (pullback.fst f (spm s)) := hC₀.lift (gC ≫ h') (d ≫ k) (by rw [big.w, Category.assoc])
  have sq : IsPullback e d (pullback.snd m (pullback.fst f (spm s))) k :=
    IsPullback.of_right (by rw [hC₀.lift_fst]; exact big) (hC₀.lift_snd _ _ _) hC₀
  exact ⟨MorphismProperty.of_isPullback sq f₀, MorphismProperty.of_isPullback sq e₀⟩

end GenericallyEtaleStability
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open ModelFibreProductPoints
namespace GenericallyEtaleStep

theorem et_step (h : ModuliProblemHypotheses) {c : AllPlacesAboveLSetting} {S : Set (c.ι × ℕ)} (W : CorrespondenceFibreProduct₃ c S) {x : c.ι × ℕ} (hx : x ∈ SIw c.ι) :
    GenEt c (pullback.fst W.π (c.SubgroupSchemeAtPlace x.1 x.2).c₂ ≫ W.π) c.S.f := by
  intro K _ _ s Xe Ce g fe gC d hs hpb hA
  have hj1 : 1 ≤ 2 * Rank.r - x.2 := by have := hx.2; omega
  obtain ⟨hJf, hJe⟩ := h.legsFiniteEtale c.cx (c.w x.1) _ (c.SubgroupSchemeAtPlace x.1 x.2) c.E (c.v x.1) (c.lw x.1) K s Xe
    (pullback (c.SubgroupSchemeAtPlace x.1 x.2).c₂ g) g fe (pullback.fst _ _) (pullback.snd _ _) hj1 (Nat.sub_le _ _) hs hpb
    (Or.inl (IsPullback.of_hasPullback _ _))
  obtain ⟨hWf, hWe⟩ := W.et K s Xe (pullback W.π g) g fe (pullback.fst _ _) (pullback.snd _ _) hs hpb
    (IsPullback.of_hasPullback _ _)
  have hB := IsPullback.of_hasPullback W.π g
  have hP := IsPullback.of_hasPullback W.π (c.SubgroupSchemeAtPlace x.1 x.2).c₂
  obtain ⟨u, hu1, hu2⟩ : ∃ u : Ce ⟶ pullback W.π g, u ≫ pullback.fst _ _ = gC ≫ pullback.fst _ _ ∧
      u ≫ pullback.snd _ _ = d :=
    ⟨pullback.lift _ _ (by rw [Category.assoc]; exact hA.w), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have s1 : IsPullback (u ≫ pullback.snd W.π g) gC g (pullback.fst W.π (c.SubgroupSchemeAtPlace x.1 x.2).c₂ ≫ W.π) := by
    rw [hu2]; exact hA.flip
  have hC : IsPullback u gC (pullback.fst W.π g) (pullback.fst W.π (c.SubgroupSchemeAtPlace x.1 x.2).c₂) :=
    IsPullback.of_right s1 hu1 hB.flip
  have h3 := IsPullback.paste_horiz hC.flip hP.flip
  rw [hB.w] at h3
  obtain ⟨v, hv1, hv2⟩ : ∃ v : Ce ⟶ pullback (c.SubgroupSchemeAtPlace x.1 x.2).c₂ g,
      v ≫ pullback.fst _ _ = gC ≫ pullback.snd W.π (c.SubgroupSchemeAtPlace x.1 x.2).c₂ ∧ v ≫ pullback.snd _ _ = u ≫ pullback.snd _ _ :=
    ⟨pullback.lift _ _ (by simpa only [Category.assoc] using h3.w), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have s2 : IsPullback (v ≫ pullback.fst (c.SubgroupSchemeAtPlace x.1 x.2).c₂ g) u (c.SubgroupSchemeAtPlace x.1 x.2).c₂ (pullback.snd W.π g ≫ g) := by
    rw [hv1]; exact h3
  have h4 : IsPullback v u (pullback.snd (c.SubgroupSchemeAtPlace x.1 x.2).c₂ g) (pullback.snd W.π g) :=
    IsPullback.of_right s2 hv2 (IsPullback.of_hasPullback _ _)
  have hu : IsFinite u := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsFinite) h4 hJf
  have hu' : Etale u := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale) h4 hJe
  rw [← hu2]
  exact ⟨inferInstance, inferInstance⟩

end GenericallyEtaleStep
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
namespace CorrespondenceModelLegs
variable {c : AllPlacesAboveLSetting} {S S' : Set (c.ι × ℕ)} (X : FlagLevelScheme c S) (X' : FlagLevelScheme c S') {a : c.ι} {j : ℕ} (J : IwahoriModel.IsogenyCorrespondence.HeckeCorrespondenceScheme c.cx (c.w a) j)

abbrev WW : SmallScheme₄ := pullback (pullback.fst J.c₂ X.π ≫ J.c₁) X'.π
abbrev w₁ : WW X X' J ⟶ X'.C := pullback.snd _ _
abbrev w₂ : WW X X' J ⟶ X.C := pullback.fst _ _ ≫ pullback.snd _ _
abbrev wm : WW X X' J ⟶ J.C := pullback.fst _ _ ≫ pullback.fst _ _

theorem m₁ : wm X X' J ≫ J.c₁ = w₁ X X' J ≫ X'.π := by
  simp only [wm, w₁, Category.assoc]; exact pullback.condition

theorem m₂ : wm X X' J ≫ J.c₂ = w₂ X X' J ≫ X.π := by
  simp only [wm, w₂, Category.assoc, pullback.condition]

theorem ov : w₁ X X' J ≫ X'.toXL₀.f = w₂ X X' J ≫ X.toXL₀.f := by
  simp only [XL₀.f]
  rw [← Category.assoc, ← m₁, Category.assoc, J.ov, ← Category.assoc, m₂, Category.assoc]

abbrev pm : pullback X'.toXL₀.f X.toXL₀.f ⟶ pullback c.cx.S.f c.cx.S.f :=
  pullback.map _ _ _ _ X'.π X.π (𝟙 _) (by simp [XL₀.f]) (by simp [XL₀.f])

theorem sq_gen {Cj Sx Xc Xc' O : Scheme} (c₁ c₂ : Cj ⟶ Sx) (π : Xc ⟶ Sx) (π' : Xc' ⟶ Sx) (f : Sx ⟶ O)
    (ov : c₁ ≫ f = c₂ ≫ f) (ov' : (pullback.snd (pullback.fst c₂ π ≫ c₁) π') ≫ π' ≫ f =
      (pullback.fst (pullback.fst c₂ π ≫ c₁) π' ≫ pullback.snd c₂ π) ≫ π ≫ f) :
    IsPullback (pullback.fst (pullback.fst c₂ π ≫ c₁) π' ≫ pullback.fst c₂ π)
      (pullback.lift _ _ ov') (pullback.lift c₁ c₂ ov)
      (pullback.map (π' ≫ f) (π ≫ f) f f π' π (𝟙 _) (by simp) (by simp)) := by
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => pullback.lift (pullback.lift s.fst (s.snd ≫ pullback.snd _ _) ?_)
    (s.snd ≫ pullback.fst _ _) ?_) ?_ ?_ ?_⟩⟩
  · apply pullback.hom_ext
    · simp [pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.map, pullback.condition]
    · simp [pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.map, pullback.condition]
  · have h := congrArg (· ≫ pullback.snd f f) s.condition
    simpa [pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.map] using h
  · have h := congrArg (· ≫ pullback.fst f f) s.condition
    simpa [pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.map] using h
  · intro s; simp [pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.map]
  · intro s; apply pullback.hom_ext <;> simp [pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.map]
  · intro s l h1 h2
    have e1 := congrArg (· ≫ pullback.fst _ _) h2
    have e2 := congrArg (· ≫ pullback.snd _ _) h2
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.map] at e1 e2
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simpa [pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.map] using h1
      · simpa [pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.map] using e2
    · simpa [pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.map] using e1

theorem fin (hK : ModuliProblemHypotheses) : IsFinite (pullback.lift (w₁ X X' J) (w₂ X X' J) (ov X X' J)) := by
  haveI := J.fin
  exact MorphismProperty.of_isPullback (P := @IsFinite) (sq_gen J.c₁ J.c₂ X.π X'.π c.cx.S.f J.ov (ov X X' J)) J.fin

theorem isProper_fst_leg (hK : ModuliProblemHypotheses) : IsProper (w₁ X X' J) := by
  haveI := (hK.cjProp _ _ _ J).1
  haveI := X.isProperProj
  infer_instance

theorem isProper_snd_leg (hK : ModuliProblemHypotheses) : IsProper (w₂ X X' J) := by
  haveI := (hK.cjProp _ _ _ J).2
  haveI := X'.isProperProj
  infer_instance

theorem genericallyEtale_snd_leg (hK : ModuliProblemHypotheses) (h1 : 1 ≤ j) (hj : j ≤ 2 * Rank.r) : GenEt c J.c₂ c.cx.S.f :=
  fun K _ _ s Xe Ce g fe gC d hs hX hC =>
    hK.legsFiniteEtale c.cx (c.w a) j J c.E (c.v a) (c.lw a) K s Xe Ce g fe gC d h1 hj hs hX (Or.inl hC)

theorem genericallyEtale_fst_leg (hK : ModuliProblemHypotheses) (h1 : 1 ≤ j) (hj : j ≤ 2 * Rank.r) : GenEt c J.c₁ c.cx.S.f :=
  fun K _ _ s Xe Ce g fe gC d hs hX hC =>
    hK.legsFiniteEtale c.cx (c.w a) j J c.E (c.v a) (c.lw a) K s Xe Ce g fe gC d h1 hj hs hX (Or.inr hC)

theorem et₂ (hK : ModuliProblemHypotheses) (h1 : 1 ≤ j) (hj : j ≤ 2 * Rank.r) : GenEt c (w₂ X X' J) X.toXL₀.f := by
  have hA : GenEt c (pullback.snd J.c₂ X.π) (X.π ≫ c.cx.S.f) :=
    GenericallyEtaleStability.genericallyEtale_baseChange J.c₂ c.cx.S.f _ _ _ (IsPullback.of_hasPullback _ _) (genericallyEtale_snd_leg J hK h1 hj)
  have hW := GenericallyEtaleStability.genericallyEtale_baseChange X'.π c.cx.S.f (pullback.fst (pullback.fst J.c₂ X.π ≫ J.c₁) X'.π) _ _
    (IsPullback.of_hasPullback _ _).flip X'.et
  have e : (pullback.fst J.c₂ X.π ≫ J.c₁) ≫ c.cx.S.f = pullback.snd J.c₂ X.π ≫ X.π ≫ c.cx.S.f := by
    rw [Category.assoc, J.ov, ← Category.assoc, pullback.condition, Category.assoc]
  rw [e] at hW
  exact GenericallyEtaleStability.genEt_comp _ _ _ hW hA

theorem et₁ (hK : ModuliProblemHypotheses) (h1 : 1 ≤ j) (hj : j ≤ 2 * Rank.r) : GenEt c (w₁ X X' J) X'.toXL₀.f := by
  have hA := GenericallyEtaleStability.genericallyEtale_baseChange X.π c.cx.S.f (pullback.fst J.c₂ X.π) _ _ (IsPullback.of_hasPullback _ _).flip X.et
  rw [← J.ov] at hA
  have hB := GenericallyEtaleStability.genEt_comp _ _ _ hA (genericallyEtale_fst_leg J hK h1 hj)
  exact GenericallyEtaleStability.genericallyEtale_baseChange _ c.cx.S.f _ _ _ (IsPullback.of_hasPullback _ _) hB

end CorrespondenceModelLegs
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open scoped Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ VLf)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace LatticeMultiplicationMembership
variable {c : AllPlacesAboveLSetting}

def gg (a : c.ι) (g : LocalGL₃ (c.v a)) (b : c.ι) : LocalGL₃ (c.v b) := Pi.mulSingle (M := fun b : c.ι => LocalGL₃ (c.v b)) a g b

theorem l_ne0 (b : c.ι) : (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v b)) ≠ 0 := by
  intro h0
  have h := (c.lw b).deg.2
  rw [h0, map_zero] at h
  exact WithZero.coe_ne_zero h.symm

theorem inc_ι (a b : c.ι) (g : LocalGL₃ (c.v a)) (y : VLf (c.v b)) :
    (c.lw a).inc g • (c.lw b).ι₁ y = (c.lw b).ι₁ ((gg a g b).val *ᵥ y) := by
  by_cases h : b = a
  · subst h
    simp only [gg]; rw [Pi.mulSingle_eq_same]
    exact (c.lw b).inc₁ g y
  · have e : gg a g b = 1 := by simp only [gg]; exact Pi.mulSingle_eq_of_ne (M := fun b : c.ι => LocalGL₃ (c.v b)) h g
    rw [e, Units.val_one, Matrix.one_mulVec]
    exact (c.lw a).inc₀ g _ (c.off a b (fun e' => h e'.symm) y).1

theorem mv_inv (b : c.ι) (k : LocalGL₃ (c.v b)) (y : VLf (c.v b)) : (k⁻¹).val *ᵥ (k.val *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

theorem mv_inv' (b : c.ι) (k : LocalGL₃ (c.v b)) (y : VLf (c.v b)) : k.val *ᵥ ((k⁻¹).val *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]

theorem mem_lat_mul (b : c.ι) (k d : LocalGL₃ (c.v b)) (y : VLf (c.v b)) :
    y ∈ UnitarySimilitudeShimura.lat (c.v b) (2 * Rank.r) (k * d) ↔ (k⁻¹).val *ᵥ y ∈ UnitarySimilitudeShimura.lat (c.v b) (2 * Rank.r) d := by
  rw [UnitarySimilitudeShimura.CC.lat_mul]
  constructor
  · rintro ⟨x, hx, rfl⟩; rwa [mv_inv]
  · intro hy; exact ⟨_, hy, mv_inv' b k y⟩

end LatticeMultiplicationMembership
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open scoped Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ VLf)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
open LatticeMultiplicationMembership
namespace LatticeKernelComposition
variable {c : AllPlacesAboveLSetting}

theorem key {Ω : Type} [Field Ω] {s : c.O₀ →+* Ω} (p p' : InfiniteLevelPoint c.D (s.comp c.s₀)) {A B C : AbS Ω c.D.g}
    (θ : Hom p.X A) (θ' : Hom p'.X B) (F : Hom A B) (G : Hom B C) (a b : c.ι) (g : LocalGL₃ (c.v a))
    (hrel : ∀ y, Hom.app F _ (Hom.app θ _ (p.μ.η ((c.lw a).inc g • y))) = Hom.app θ' _ (p'.μ.η (c.L.l • y)))
    (y : VLf (c.v b)) :
    Hom.app (Hom.comp G F) _ (Hom.app θ _ (p.μ.η ((c.lw b).ι₁ y))) =
      Hom.app G _ (Hom.app θ' _ (p'.μ.η ((c.lw b).ι₁ ((c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v b)) • ((gg a g b)⁻¹.val *ᵥ y))))) := by
  conv_lhs => rw [← mv_inv' b (gg a g b) y, ← inc_ι]
  rw [Hom.comp_app, hrel, ← map_nsmul, ← Nat.cast_smul_eq_nsmul (DefiniteUnitaryGroup.Ew c.E (c.v b))]

theorem smul_mem_lattice_mul_iff (b : c.ι) (k d : LocalGL₃ (c.v b)) (y : VLf (c.v b)) :
    (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v b)) ^ 2 • y ∈ UnitarySimilitudeShimura.lat (c.v b) (2 * Rank.r) (k * d) ↔
      (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v b)) • ((c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v b)) • ((k⁻¹).val *ᵥ y)) ∈ UnitarySimilitudeShimura.lat (c.v b) (2 * Rank.r) d := by
  rw [mem_lat_mul, Matrix.mulVec_smul, smul_smul, sq]

theorem fwd_comp {Ω : Type} [Field Ω] {s : c.O₀ →+* Ω} (p p' : InfiniteLevelPoint c.D (s.comp c.s₀)) {A B C : AbS Ω c.D.g}
    (θ : Hom p.X A) (θ' : Hom p'.X B) (F : Hom A B) (G : Hom B C) (a b : c.ι) (g : LocalGL₃ (c.v a)) (d : LocalGL₃ (c.v b))
    (hrel : ∀ y, Hom.app F _ (Hom.app θ _ (p.μ.η ((c.lw a).inc g • y))) = Hom.app θ' _ (p'.μ.η (c.L.l • y)))
    (hP : ∀ w : VLf (c.v b), Hom.app G _ (Hom.app θ' _ (p'.μ.η ((c.lw b).ι₁ w))) = 0 ↔
      (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v b)) • w ∈ UnitarySimilitudeShimura.lat (c.v b) (2 * Rank.r) d) (y : VLf (c.v b)) :
    Hom.app (Hom.comp G F) _ (Hom.app θ _ (p.μ.η ((c.lw b).ι₁ y))) = 0 ↔
      (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v b)) ^ 2 • y ∈ UnitarySimilitudeShimura.lat (c.v b) (2 * Rank.r) (gg a g b * d) := by
  rw [key p p' θ θ' F G a b g hrel, hP, smul_mem_lattice_mul_iff]

theorem comp_level_eq_zero_iff_mem_lattice {Ω : Type} [Field Ω] {s : c.O₀ →+* Ω} (p p' : InfiniteLevelPoint c.D (s.comp c.s₀)) {A B C : AbS Ω c.D.g}
    (θ : Hom p.X A) (θ' : Hom p'.X B) (F : Hom A B) (G : Hom B C) (a b : c.ι) (g : LocalGL₃ (c.v a)) (d : LocalGL₃ (c.v b))
    (hrel : ∀ y, Hom.app F _ (Hom.app θ _ (p.μ.η ((c.lw a).inc g • y))) = Hom.app θ' _ (p'.μ.η (c.L.l • y)))
    (hQ : ∀ y : VLf (c.v b), Hom.app (Hom.comp G F) _ (Hom.app θ _ (p.μ.η ((c.lw b).ι₁ y))) = 0 ↔
      (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v b)) ^ 2 • y ∈ UnitarySimilitudeShimura.lat (c.v b) (2 * Rank.r) (gg a g b * d)) (w : VLf (c.v b)) :
    Hom.app G _ (Hom.app θ' _ (p'.μ.η ((c.lw b).ι₁ w))) = 0 ↔
      (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v b)) • w ∈ UnitarySimilitudeShimura.lat (c.v b) (2 * Rank.r) d := by
  have e := hQ ((gg a g b).val *ᵥ ((c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v b))⁻¹ • w))
  rw [key p p' θ θ' F G a b g hrel, smul_mem_lattice_mul_iff, mv_inv, smul_smul, mul_inv_cancel₀ (l_ne0 b), one_smul] at e
  exact e

end LatticeKernelComposition
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open scoped Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ VLf)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
open LatticeMultiplicationMembership CorrespondenceModelLegs
namespace ChainIsogenyIndices
variable {c : AllPlacesAboveLSetting} {S S' : Set (c.ι × ℕ)}

abbrev IsogenyPlaceIndex (S S' : Set (c.ι × ℕ)) : Type := {x // x ∈ S} ⊕ (Unit ⊕ {x // x ∈ S'})

def pl (a : c.ι) : IsogenyPlaceIndex S S' → c.ι := Sum.elim (fun x => x.1.1) (Sum.elim (fun _ => a) (fun x => x.1.1))

def rr : IsogenyPlaceIndex S S' → ℕ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (fun _ => 2))

def γf (a : c.ι) (g : LocalGL₃ (c.v a)) : ∀ i : IsogenyPlaceIndex S S', LocalGL₃ (c.v (pl a i))
  | Sum.inl x => c.dl x.1.1 x.1.2
  | Sum.inr (Sum.inl _) => g
  | Sum.inr (Sum.inr x) => gg a g x.1.1 * c.dl x.1.1 x.1.2

def fam {Ω : Type} [CommRing Ω] (A : {x // x ∈ S} → AbS Ω c.D.g) (B : AbS Ω c.D.g) (C : {x // x ∈ S'} → AbS Ω c.D.g) :
    IsogenyPlaceIndex S S' → AbS Ω c.D.g := Sum.elim A (Sum.elim (fun _ => B) C)

def isogenyFamily {Ω : Type} [CommRing Ω] {U : AbS Ω c.D.g} (A : {x // x ∈ S} → AbS Ω c.D.g) (B : AbS Ω c.D.g)
    (C : {x // x ∈ S'} → AbS Ω c.D.g) (φ : ∀ x, Hom U (A x)) (ψ : Hom U B) (χ : ∀ x, Hom B (C x)) :
    ∀ i, Hom U (fam A B C i)
  | Sum.inl x => φ x
  | Sum.inr (Sum.inl _) => ψ
  | Sum.inr (Sum.inr x) => Hom.comp (χ x) ψ

theorem pw1 {K V : Type} [Field K] [AddCommGroup V] [Module K V] (l : K) (n : ℕ) (hn : n = 1) (y : V) (L : Set V) :
    l ^ n • y ∈ L ↔ l • y ∈ L := by subst hn; rw [pow_one]

variable (X : FlagLevelScheme c S) (X' : FlagLevelScheme c S') (a : c.ι) (j : ℕ) (hj : j ≤ 2 * Rank.r)

theorem fwd (h : ModuliProblemHypotheses) (h2 : KerPt) (h3 : LocalGroupProperties) (hS : S ⊆ SIw c.ι) (hS' : S' ⊆ SIw c.ι) (hj1 : 1 ≤ j) (g : LocalGL₃ (c.v a))
    (hg : g ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ (c.v a) (2 * Rank.r) j) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : c.O₀ →+* Ω)
    (hs : Function.Injective s) (z : Sp Ω ⟶ WW X X' (c.J a j hj)) (u : NaiveModuliObject c.i Ω) (ux : {x // x ∈ S} → NaiveModuliObject c.i Ω)
    (φx : ∀ x, Hom u.X (ux x).X)
    (hx : ∀ x : {x // x ∈ S}, (c.SubgroupSchemeAtPlace x.1.1 x.1.2).Rep s ((z ≫ w₂ X X' (c.J a j hj)) ≫ X.pr x.1 x.2) u (ux x) (φx x))
    (u' : NaiveModuliObject c.i Ω) (φg : Hom u.X u'.X) (hm : (c.J a j hj).Rep s (z ≫ wm X X' (c.J a j hj)) u u' φg)
    (u'x : {x // x ∈ S'} → NaiveModuliObject c.i Ω) (φ'x : ∀ x, Hom u'.X (u'x x).X)
    (hx' : ∀ x : {x // x ∈ S'}, (c.SubgroupSchemeAtPlace x.1.1 x.1.2).Rep s ((z ≫ w₁ X X' (c.J a j hj)) ≫ X'.pr x.1 x.2) u' (u'x x) (φ'x x))
    (p p' : InfiniteLevelPoint c.D (s.comp c.s₀)) (θ : Hom p.X u.X) (hθ : IwahoriModel.IsogenyCorrespondence.IsLevelImageBy c.i p u θ)
    (hC : X.toXL₀.IsLevelPointOf s (z ≫ w₂ X X' (c.J a j hj)) p ∧ X'.toXL₀.IsLevelPointOf s (z ≫ w₁ X X' (c.J a j hj)) p' ∧
      IsPt (c.J a j hj) s ((c.lw a).inc g) (z ≫ wm X X' (c.J a j hj)) p p') :
    Cfg c (pl a) rr (γf a g) s u (fam (fun x => (ux x).X) u'.X (fun x => (u'x x).X))
      (isogenyFamily (fun x => (ux x).X) u'.X (fun x => (u'x x).X) φx φg φ'x) p := by
  have K := h2 c a j (c.J a j hj) Ω s _ u u' φg p θ hj1 hj hs hm hθ g hg
  refine ⟨θ, hθ, ?_⟩
  rintro (x | _ | x) y
  · have hb : x.1.2 < 2 * Rank.r := (hS x.2).2
    obtain ⟨q, hq⟩ := hC.1.2 x.1 x.2
    have Kx := (h2 c x.1.1 _ (c.SubgroupSchemeAtPlace x.1.1 x.1.2) Ω s _ u (ux x) (φx x) p θ (by omega) (Nat.sub_le _ _) hs (hx x) hθ
      (c.dl x.1.1 x.1.2) ((h3 c).1 x.1.1 x.1.2 hb.le).1).1.1 ⟨q, hq⟩
    exact (Kx y).trans (pw1 _ _ rfl _ _).symm
  · exact (K.1.1 ⟨p', hC.2.2⟩ y).trans (pw1 _ _ rfl _ _).symm
  · have hb : x.1.2 < 2 * Rank.r := (hS' x.2).2
    obtain ⟨θ', hθ', hrel⟩ := K.2 p' hC.2.2
    obtain ⟨q, hq⟩ := hC.2.1.2 x.1 x.2
    have Kx := (h2 c x.1.1 _ (c.SubgroupSchemeAtPlace x.1.1 x.1.2) Ω s _ u' (u'x x) (φ'x x) p' θ' (by omega) (Nat.sub_le _ _) hs (hx' x) hθ'
      (c.dl x.1.1 x.1.2) ((h3 c).1 x.1.1 x.1.2 hb.le).1).1.1 ⟨q, hq⟩
    exact LatticeKernelComposition.fwd_comp p p' θ θ' φg (φ'x x) a x.1.1 g (c.dl x.1.1 x.1.2) hrel Kx y

theorem bwd (h : ModuliProblemHypotheses) (h2 : KerPt) (h3 : LocalGroupProperties) (hS : S ⊆ SIw c.ι) (hS' : S' ⊆ SIw c.ι) (hj1 : 1 ≤ j) (g : LocalGL₃ (c.v a))
    (hg : g ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ (c.v a) (2 * Rank.r) j) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : c.O₀ →+* Ω)
    (hs : Function.Injective s) (z : Sp Ω ⟶ WW X X' (c.J a j hj)) (u : NaiveModuliObject c.i Ω) (ux : {x // x ∈ S} → NaiveModuliObject c.i Ω)
    (φx : ∀ x, Hom u.X (ux x).X)
    (hx : ∀ x : {x // x ∈ S}, (c.SubgroupSchemeAtPlace x.1.1 x.1.2).Rep s ((z ≫ w₂ X X' (c.J a j hj)) ≫ X.pr x.1 x.2) u (ux x) (φx x))
    (u' : NaiveModuliObject c.i Ω) (φg : Hom u.X u'.X) (hm : (c.J a j hj).Rep s (z ≫ wm X X' (c.J a j hj)) u u' φg)
    (u'x : {x // x ∈ S'} → NaiveModuliObject c.i Ω) (φ'x : ∀ x, Hom u'.X (u'x x).X)
    (hx' : ∀ x : {x // x ∈ S'}, (c.SubgroupSchemeAtPlace x.1.1 x.1.2).Rep s ((z ≫ w₁ X X' (c.J a j hj)) ≫ X'.pr x.1 x.2) u' (u'x x) (φ'x x))
    (p : InfiniteLevelPoint c.D (s.comp c.s₀))
    (hc : Cfg c (pl a) rr (γf a g) s u (fam (fun x => (ux x).X) u'.X (fun x => (u'x x).X))
      (isogenyFamily (fun x => (ux x).X) u'.X (fun x => (u'x x).X) φx φg φ'x) p) :
    ∃ p', X.toXL₀.IsLevelPointOf s (z ≫ w₂ X X' (c.J a j hj)) p ∧ X'.toXL₀.IsLevelPointOf s (z ≫ w₁ X X' (c.J a j hj)) p' ∧
      IsPt (c.J a j hj) s ((c.lw a).inc g) (z ≫ wm X X' (c.J a j hj)) p p' := by
  obtain ⟨θ, hθ, hc⟩ := hc
  have K := h2 c a j (c.J a j hj) Ω s _ u u' φg p θ hj1 hj hs hm hθ g hg
  obtain ⟨p', hp'⟩ := K.1.2 (fun y => by
    exact (hc (Sum.inr (Sum.inl ())) y).trans (pw1 _ _ rfl _ _))
  obtain ⟨θ', hθ', hrel⟩ := K.2 p' hp'
  have P := h.cjPts c.cx (c.w a) j (c.J a j hj) c.E (c.v a) (c.lw a) Ω s hj1 hj hs g hg
  have e₂ : (z ≫ wm X X' (c.J a j hj)) ≫ (c.J a j hj).c₂ = (z ≫ w₂ X X' (c.J a j hj)) ≫ X.π := by
    rw [Category.assoc, m₂]; simp only [Category.assoc]
  have e₁ : (z ≫ wm X X' (c.J a j hj)) ≫ (c.J a j hj).c₁ = (z ≫ w₁ X X' (c.J a j hj)) ≫ X'.π := by
    rw [Category.assoc, m₁]; simp only [Category.assoc]
  refine ⟨p', ⟨⟨u, ⟨θ, hθ⟩, ?_⟩, fun x hxS => ?_⟩, ⟨?_, fun x hxS => ?_⟩, hp'⟩
  · have A := (c.J a j hj).at₂ hm
    rw [e₂] at A; exact A
  · have hb : x.2 < 2 * Rank.r := (hS hxS).2
    exact (h2 c x.1 _ (c.SubgroupSchemeAtPlace x.1 x.2) Ω s _ u (ux ⟨x, hxS⟩) (φx ⟨x, hxS⟩) p θ (by omega) (Nat.sub_le _ _) hs (hx ⟨x, hxS⟩) hθ
      (c.dl x.1 x.2) ((h3 c).1 x.1 x.2 hb.le).1).1.2 (fun y => by
        exact (hc (Sum.inl ⟨x, hxS⟩) y).trans (pw1 _ _ rfl _ _))
  · have A := (P.2.1 _ p p' hp').2
    rw [e₁] at A; exact A
  · have hb : x.2 < 2 * Rank.r := (hS' hxS).2
    exact (h2 c x.1 _ (c.SubgroupSchemeAtPlace x.1 x.2) Ω s _ u' (u'x ⟨x, hxS⟩) (φ'x ⟨x, hxS⟩) p' θ' (by omega) (Nat.sub_le _ _) hs
      (hx' ⟨x, hxS⟩) hθ' (c.dl x.1 x.2) ((h3 c).1 x.1 x.2 hb.le).1).1.2
      (LatticeKernelComposition.comp_level_eq_zero_iff_mem_lattice p p' θ θ' φg (φ'x ⟨x, hxS⟩) a x.1 g (c.dl x.1 x.2) hrel (hc (Sum.inr (Sum.inr ⟨x, hxS⟩))))

end ChainIsogenyIndices
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ VLf)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
open LatticeMultiplicationMembership CorrespondenceModelLegs ChainIsogenyIndices
namespace TorsionIsogenyData
variable {c : AllPlacesAboveLSetting} {S S' : Set (c.ι × ℕ)} (X : FlagLevelScheme c S) (X' : FlagLevelScheme c S') (a : c.ι) (j : ℕ) (hj : j ≤ 2 * Rank.r)

theorem exists_objects_isogenies_along_point (h : ModuliProblemHypotheses) {T : Type} [CommRing T] [IsNoetherianRing T] (sT : c.O₀ →+* T)
    (τ : Sp T ⟶ WW X X' (c.J a j hj)) (e : (τ ≫ w₂ X X' (c.J a j hj)) ≫ X.toXL₀.f = spm sT) :
    ∃ (u : NaiveModuliObject c.i T) (ux : {x // x ∈ S} → NaiveModuliObject c.i T) (φx : ∀ x, Hom u.X (ux x).X) (u' : NaiveModuliObject c.i T)
      (φg : Hom u.X u'.X) (u'x : {x // x ∈ S'} → NaiveModuliObject c.i T) (φ'x : ∀ x, Hom u'.X (u'x x).X),
      c.cx.IsObjectAtPoint sT ((τ ≫ w₂ X X' (c.J a j hj)) ≫ X.π) u ∧
      (∀ x : {x // x ∈ S}, (c.SubgroupSchemeAtPlace x.1.1 x.1.2).Rep sT ((τ ≫ w₂ X X' (c.J a j hj)) ≫ X.pr x.1 x.2) u (ux x) (φx x)) ∧
      (c.J a j hj).Rep sT (τ ≫ wm X X' (c.J a j hj)) u u' φg ∧
      (∀ x : {x // x ∈ S'}, (c.SubgroupSchemeAtPlace x.1.1 x.1.2).Rep sT ((τ ≫ w₁ X X' (c.J a j hj)) ≫ X'.pr x.1 x.2) u' (u'x x) (φ'x x)) := by
  have OA := h.objAt c.cx
  have ex : (τ ≫ w₂ X X' (c.J a j hj)) ≫ X.π ≫ c.cx.S.f = spm sT := by rw [← e]
  obtain ⟨u, hu⟩ := OA.1 T sT _ (by rw [Category.assoc]; exact ex)
  have HS : ∀ x : {x // x ∈ S}, ∃ (v : NaiveModuliObject c.i T) (φ : Hom u.X v.X),
      (c.SubgroupSchemeAtPlace x.1.1 x.1.2).Rep sT ((τ ≫ w₂ X X' (c.J a j hj)) ≫ X.pr x.1 x.2) u v φ := by
    intro x
    have e2 : ((τ ≫ w₂ X X' (c.J a j hj)) ≫ X.pr x.1 x.2) ≫ (c.SubgroupSchemeAtPlace x.1.1 x.1.2).c₂ = (τ ≫ w₂ X X' (c.J a j hj)) ≫ X.π := by
      rw [Category.assoc, X.ov]
    have e1 : (((τ ≫ w₂ X X' (c.J a j hj)) ≫ X.pr x.1 x.2) ≫ (c.SubgroupSchemeAtPlace x.1.1 x.1.2).c₁) ≫ c.cx.S.f = spm sT := by
      rw [Category.assoc, (c.SubgroupSchemeAtPlace x.1.1 x.1.2).ov, ← Category.assoc, e2, Category.assoc]; exact ex
    obtain ⟨v, hv⟩ := OA.1 T sT _ e1
    obtain ⟨φ, hφ⟩ := (c.SubgroupSchemeAtPlace x.1.1 x.1.2).ex sT _ u v (by rw [e2]; exact hu) hv
    exact ⟨v, φ, hφ⟩
  choose ux φx hx using HS
  have m2 : (τ ≫ wm X X' (c.J a j hj)) ≫ (c.J a j hj).c₂ = (τ ≫ w₂ X X' (c.J a j hj)) ≫ X.π := by
    rw [Category.assoc, m₂]; simp only [Category.assoc]
  have m1 : (τ ≫ wm X X' (c.J a j hj)) ≫ (c.J a j hj).c₁ = (τ ≫ w₁ X X' (c.J a j hj)) ≫ X'.π := by
    rw [Category.assoc, m₁]; simp only [Category.assoc]
  have e1 : ((τ ≫ wm X X' (c.J a j hj)) ≫ (c.J a j hj).c₁) ≫ c.cx.S.f = spm sT := by
    rw [Category.assoc, (c.J a j hj).ov, ← Category.assoc, m2, Category.assoc]; exact ex
  obtain ⟨u', hu'⟩ := OA.1 T sT _ e1
  obtain ⟨φg, hg⟩ := (c.J a j hj).ex sT _ u u' (by rw [m2]; exact hu) hu'
  have HS' : ∀ x : {x // x ∈ S'}, ∃ (v : NaiveModuliObject c.i T) (φ : Hom u'.X v.X),
      (c.SubgroupSchemeAtPlace x.1.1 x.1.2).Rep sT ((τ ≫ w₁ X X' (c.J a j hj)) ≫ X'.pr x.1 x.2) u' v φ := by
    intro x
    have e2 : ((τ ≫ w₁ X X' (c.J a j hj)) ≫ X'.pr x.1 x.2) ≫ (c.SubgroupSchemeAtPlace x.1.1 x.1.2).c₂ = (τ ≫ wm X X' (c.J a j hj)) ≫ (c.J a j hj).c₁ := by
      rw [Category.assoc, X'.ov, m1]
    have e3 : (((τ ≫ w₁ X X' (c.J a j hj)) ≫ X'.pr x.1 x.2) ≫ (c.SubgroupSchemeAtPlace x.1.1 x.1.2).c₁) ≫ c.cx.S.f = spm sT := by
      rw [Category.assoc, (c.SubgroupSchemeAtPlace x.1.1 x.1.2).ov, ← Category.assoc, e2]; exact e1
    obtain ⟨v, hv⟩ := OA.1 T sT _ e3
    obtain ⟨φ, hφ⟩ := (c.SubgroupSchemeAtPlace x.1.1 x.1.2).ex sT _ u' v (by rw [e2]; exact hu') hv
    exact ⟨v, φ, hφ⟩
  choose u'x φ'x hx' using HS'
  exact ⟨u, ux, φx, u', φg, u'x, φ'x, hu, hx, hg, hx'⟩

theorem psiN {T : Type} [CommRing T] [IsNoetherianRing T] (sT : c.O₀ →+* T) (τ : Sp T ⟶ WW X X' (c.J a j hj))
    (u : NaiveModuliObject c.i T) (ux : {x // x ∈ S} → NaiveModuliObject c.i T) (φx : ∀ x, Hom u.X (ux x).X)
    (hx : ∀ x : {x // x ∈ S}, (c.SubgroupSchemeAtPlace x.1.1 x.1.2).Rep sT ((τ ≫ w₂ X X' (c.J a j hj)) ≫ X.pr x.1 x.2) u (ux x) (φx x))
    (u' : NaiveModuliObject c.i T) (φg : Hom u.X u'.X) (hm : (c.J a j hj).Rep sT (τ ≫ wm X X' (c.J a j hj)) u u' φg)
    (u'x : {x // x ∈ S'} → NaiveModuliObject c.i T) (φ'x : ∀ x, Hom u'.X (u'x x).X)
    (hx' : ∀ x : {x // x ∈ S'}, (c.SubgroupSchemeAtPlace x.1.1 x.1.2).Rep sT ((τ ≫ w₁ X X' (c.J a j hj)) ≫ X'.pr x.1 x.2) u' (u'x x) (φ'x x)) :
    ∀ i, ∃ ψ : Hom (fam (fun x => (ux x).X) u'.X (fun x => (u'x x).X) i) u.X,
      @Eq (Hom u.X u.X) (Hom.comp ψ (isogenyFamily (U := u.X) (fun x => (ux x).X) u'.X (fun x => (u'x x).X) φx φg φ'x i)) ((c.L.l ^ 4) • Hom.id u.X) := by
  obtain ⟨fg, hfg⟩ := ((c.J a j hj).atPlace₃ hm).1.qi
  rintro (x | _ | x)
  · obtain ⟨f, hf⟩ := ((c.SubgroupSchemeAtPlace x.1.1 x.1.2).atPlace₃ (hx x)).1.qi
    refine ⟨c.L.l ^ 2 • f, ?_⟩
    show Hom.comp (c.L.l ^ 2 • f) (φx x) = _
    rw [Hom.nsmul_comp, hf]
    simp only [IwahoriModel.SplitPlaceIdempotents.mul, smul_smul, ← pow_add]
  · refine ⟨c.L.l ^ 2 • fg, ?_⟩
    show Hom.comp (c.L.l ^ 2 • fg) φg = _
    rw [Hom.nsmul_comp, hfg]
    simp only [IwahoriModel.SplitPlaceIdempotents.mul, smul_smul, ← pow_add]
  · obtain ⟨f, hf⟩ := ((c.SubgroupSchemeAtPlace x.1.1 x.1.2).atPlace₃ (hx' x)).1.qi
    refine ⟨Hom.comp fg f, ?_⟩
    show Hom.comp (Hom.comp fg f) (Hom.comp (φ'x x) φg) = _
    rw [Hom.comp_assoc, ← Hom.comp_assoc f, hf]
    simp only [IwahoriModel.SplitPlaceIdempotents.mul, Hom.nsmul_comp, Hom.id_comp, Hom.comp_nsmul, hfg, smul_smul, ← pow_add]

end TorsionIsogenyData
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace TorsionBijectionTransport

structure IsTorsionKernelBijection {c : AllPlacesAboveLSetting} {I : Type} {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] {u₁ : NaiveModuliObject c.i Ω₁} {u₂ : NaiveModuliObject c.i Ω₂}
    {u₁' : I → AbS Ω₁ c.D.g} {u₂' : I → AbS Ω₂ c.D.g} (Φ₁ : ∀ i, Hom u₁.X (u₁' i)) (Φ₂ : ∀ i, Hom u₂.X (u₂' i))
    (N : ℕ) (β : u₁.X.P Ω₁ → u₂.X.P Ω₂) : Prop where
  add : ∀ (n : ℕ) z z', 0 < n → n • z = 0 → n • z' = 0 → β (z + z') = β z + β z'
  lin : ∀ (b : c.D.O) (n : ℕ) z, 0 < n → n • z = 0 → β (_root_.UnitaryShimuraModels.orderActionOnPoints u₁.ι b z) = _root_.UnitaryShimuraModels.orderActionOnPoints u₂.ι b (β z)
  tor : ∀ (n : ℕ) z, 0 < n → n • z = 0 → n • β z = 0
  ker : ∀ (n : ℕ) z, 0 < n → n • z = 0 → ∀ i, (Hom.app (Φ₂ i) _ (β z) = 0 ↔ Hom.app (Φ₁ i) _ z = 0)
  inj : ∀ (n : ℕ) z, 0 < n → n • z = 0 → β z = 0 → z = 0
  surj : ∀ (n : ℕ) z', 0 < n → n • z' = 0 → ∃ z, n • z = 0 ∧ β z = z'
  kernelTorsionFst : ∀ i (z : u₁.X.P Ω₁), Hom.app (Φ₁ i) _ z = 0 → N • z = 0
  kernelTorsionSnd : ∀ i (z' : u₂.X.P Ω₂), Hom.app (Φ₂ i) _ z' = 0 → N • z' = 0

def Bij : Prop := ∀ (c : AllPlacesAboveLSetting) (I : Type) [Finite I] (T : Type) [CommRing T] [IsNoetherianRing T] [IsLocalRing T]
  [Algebra ℚ T] (u : NaiveModuliObject c.i T) (u' : I → AbS T c.D.g) (Φ : ∀ i, Hom u.X (u' i)) (N : ℕ)
  (s : c.O₀ →+* T) (x : Sp T ⟶ c.S.X), c.cx.IsObjectAtPoint s x u →
  0 < N → (∀ i, ∃ ψ : Hom (u' i) u.X, Hom.comp ψ (Φ i) = N • Hom.id u.X) →
  ∀ (Ω₁ Ω₂ : Type) [Field Ω₁] [IsAlgClosed Ω₁] [CharZero Ω₁] [Field Ω₂] [IsAlgClosed Ω₂] [CharZero Ω₂] (σ₁ : T →+* Ω₁)
    (σ₂ : T →+* Ω₂) (u₁ : NaiveModuliObject c.i Ω₁) (u₂ : NaiveModuliObject c.i Ω₂) (u₁' : I → AbS Ω₁ c.D.g) (u₂' : I → AbS Ω₂ c.D.g)
    (g₁ : u₁.X.A ⟶ u.X.A) (g₂ : u₂.X.A ⟶ u.X.A) (g₁' : ∀ i, (u₁' i).A ⟶ (u' i).A) (g₂' : ∀ i, (u₂' i).A ⟶ (u' i).A)
    (Φ₁ : ∀ i, Hom u₁.X (u₁' i)) (Φ₂ : ∀ i, Hom u₂.X (u₂' i)), IsBaseChangeUpToLocallyTrivial σ₁ u u₁ g₁ → IsBaseChangeUpToLocallyTrivial σ₂ u u₂ g₂ →
    (∀ i, IsBC σ₁ (u' i) (u₁' i) (g₁' i) ∧ Hom.m (Φ₁ i) ≫ g₁' i = g₁ ≫ Hom.m (Φ i)) →
    (∀ i, IsBC σ₂ (u' i) (u₂' i) (g₂' i) ∧ Hom.m (Φ₂ i) ≫ g₂' i = g₂ ≫ Hom.m (Φ i)) →
    ∃ β, IsTorsionKernelBijection Φ₁ Φ₂ N β

def Transp : Prop := ∀ (c : AllPlacesAboveLSetting) (I : Type) [Finite I] (pl : I → c.ι) (r : I → ℕ) (γ : ∀ i, IwahoriModel.LocalGL₃ (c.v (pl i)))
  (Ω₁ Ω₂ : Type) [Field Ω₁] [IsAlgClosed Ω₁] [CharZero Ω₁] [Field Ω₂] [IsAlgClosed Ω₂] [CharZero Ω₂]
  (s₁ : c.O₀ →+* Ω₁) (s₂ : c.O₀ →+* Ω₂) (u₁ : NaiveModuliObject c.i Ω₁) (u₂ : NaiveModuliObject c.i Ω₂) (u₁' : I → AbS Ω₁ c.D.g)
  (u₂' : I → AbS Ω₂ c.D.g) (Φ₁ : ∀ i, Hom u₁.X (u₁' i)) (Φ₂ : ∀ i, Hom u₂.X (u₂' i)) (N : ℕ)
  (β : u₁.X.P Ω₁ → u₂.X.P Ω₂), 0 < N → IsTorsionKernelBijection Φ₁ Φ₂ N β →
  (∃ (q : InfiniteLevelPoint c.D (s₂.comp c.s₀)) (θ : Hom q.X u₂.X), IwahoriModel.IsogenyCorrespondence.IsLevelImageBy c.i q u₂ θ) →
  (∃ p, Cfg c pl r γ s₁ u₁ u₁' Φ₁ p) → ∃ p, Cfg c pl r γ s₂ u₂ u₂' Φ₂ p

end TorsionBijectionTransport
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace TorsionInvarianceFromBijection
open TorsionBijectionTransport

theorem inj_base (c : AllPlacesAboveLSetting) {Ω : Type} [Field Ω] [CharZero Ω] (f : c.O₀ →+* Ω) : Function.Injective f := by
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hne
  have hm : (RingHom.ker f).IsMaximal := (RingHom.ker_isPrime f).isMaximal hne
  have hl : ((c.L.l : ℕ) : c.O₀) ∈ RingHom.ker f := (IsLocalRing.eq_maximalIdeal hm) ▸ c.ov.1
  rw [RingHom.mem_ker, map_natCast] at hl
  exact c.lne (Nat.cast_eq_zero.1 hl)

theorem torsion_invariance_of_bijection_transport (h : ModuliProblemHypotheses) (hB : Bij) (hT : Transp) : TorsInv := by
  intro c I _ pl r γ T _ _ _ _ s x u u' Φ N hx hN hψ Ω₁ Ω₂ _ _ _ _ _ _ σ₁ σ₂ u₁ u₂ u₁' u₂' g₁ g₂ g₁' g₂' Φ₁ Φ₂
    h₁ h₂ h₁' h₂' hp
  obtain ⟨β, hβ⟩ := hB c I T u u' Φ N s x hx hN hψ Ω₁ Ω₂ σ₁ σ₂ u₁ u₂ u₁' u₂' g₁ g₂ g₁' g₂' Φ₁ Φ₂ h₁ h₂ h₁' h₂'
  obtain ⟨-, -, O3, -⟩ := h.objAt c.cx
  have hA : c.cx.IsObjectAtPoint (σ₂.comp s) (spm σ₂ ≫ x) u₂ := (O3 T Ω₂ s σ₂ x u u₂ hx).2 ⟨g₂, h₂⟩
  have hadm := (c.S.adm (σ₂.comp s) u₂ (inj_base c _)).1 ⟨_, hA⟩
  have hdis : IsUnit (((σ₂.comp s).comp c.s₀) c.D.dis) := c.ok.2.2.map (σ₂.comp s)
  obtain ⟨q, θ, hq⟩ := ((h.lvCalc c.k c.D Ω₂ ((σ₂.comp s).comp c.s₀) c.i hdis).1 u₂).1 hadm
  exact hT c I pl r γ Ω₁ Ω₂ (σ₁.comp s) (σ₂.comp s) u₁ u₂ u₁' u₂' Φ₁ Φ₂ N β hN hβ ⟨q, θ, hq⟩ hp

end TorsionInvarianceFromBijection
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace TorsionBijectionInverse
open TorsionBijectionTransport
set_option linter.unusedSectionVars false

section Gen
variable {A B : Type} [AddCommGroup A] [AddCommGroup B] {β : A → B}
  (hadd : ∀ (n : ℕ) z z', 0 < n → n • z = 0 → n • z' = 0 → β (z + z') = β z + β z')

include hadd in
theorem map_zero' : β 0 = 0 := by
  have := hadd 1 0 0 one_pos (smul_zero _) (smul_zero _)
  rw [add_zero] at this
  exact add_left_cancel (this.symm.trans (add_zero _).symm)

include hadd in
theorem add₂ {n m : ℕ} {z w : A} (hn : 0 < n) (hm : 0 < m) (hz : n • z = 0) (hw : m • w = 0) :
    β (z + w) = β z + β w :=
  hadd (n * m) z w (Nat.mul_pos hn hm) (by rw [mul_smul, smul_comm, hz, smul_zero])
    (by rw [mul_smul, hw, smul_zero])

include hadd in
theorem neg' {m : ℕ} {w : A} (hm : 0 < m) (hw : m • w = 0) : β (-w) = -β w := by
  have := add₂ hadd hm hm hw (by rw [smul_neg, hw, neg_zero])
  rw [add_neg_cancel, map_zero' hadd] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

include hadd in
theorem nsmul' {m : ℕ} {w : A} (hm : 0 < m) (hw : m • w = 0) (k : ℕ) : β (k • w) = k • β w := by
  induction k with
  | zero => rw [zero_smul, zero_smul, map_zero' hadd]
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul, add₂ hadd hm hm (by rw [smul_comm, hw, smul_zero]) hw, ih]

include hadd in
theorem uniq (hinj : ∀ (n : ℕ) z, 0 < n → n • z = 0 → β z = 0 → z = 0) {n m : ℕ} {z w : A} (hn : 0 < n)
    (hm : 0 < m) (hz : n • z = 0) (hw : m • w = 0) (e : β z = β w) : z = w := by
  have h1 : (n * m) • (z + -w) = 0 := by
    have a : (n * m) • z = 0 := by rw [mul_smul, smul_comm, hz, smul_zero]
    have b : (n * m) • w = 0 := by rw [mul_smul, hw, smul_zero]
    rw [smul_add, smul_neg, a, b, neg_zero, add_zero]
  have h2 : β (z + -w) = 0 := by
    rw [add₂ hadd hn hm hz (by rw [smul_neg, hw, neg_zero]), neg' hadd hm hw, e, add_neg_cancel]
  have := hinj _ _ (Nat.mul_pos hn hm) h1 h2
  rwa [← sub_eq_add_neg, sub_eq_zero] at this

variable (hsurj : ∀ (n : ℕ) z', 0 < n → n • z' = 0 → ∃ z, n • z = 0 ∧ β z = z')

open Classical in
def inv (z' : B) : A :=
  if h : ∃ n : ℕ, 0 < n ∧ n • z' = 0 then Classical.choose (hsurj h.choose z' h.choose_spec.1 h.choose_spec.2) else 0

theorem inv_spec {n : ℕ} {z' : B} (hn : 0 < n) (hz : n • z' = 0) :
    (∃ m : ℕ, 0 < m ∧ m • inv hsurj z' = 0) ∧ β (inv hsurj z') = z' := by
  have h : ∃ n : ℕ, 0 < n ∧ n • z' = 0 := ⟨n, hn, hz⟩
  unfold inv
  rw [dif_pos h]
  have := Classical.choose_spec (hsurj h.choose z' h.choose_spec.1 h.choose_spec.2)
  exact ⟨⟨_, h.choose_spec.1, this.1⟩, this.2⟩

include hadd in
theorem inv_eq (hinj : ∀ (n : ℕ) z, 0 < n → n • z = 0 → β z = 0 → z = 0) {n : ℕ} {z : A} (hn : 0 < n)
    (hz : n • z = 0) (hz' : n • β z = 0) : inv hsurj (β z) = z := by
  obtain ⟨⟨m, hm, hm'⟩, e⟩ := inv_spec hsurj hn hz'
  exact uniq hadd hinj hm hn hm' hz e

include hadd in
theorem inv_tor (hinj : ∀ (n : ℕ) z, 0 < n → n • z = 0 → β z = 0 → z = 0) {n : ℕ} {z' : B} (hn : 0 < n)
    (hz : n • z' = 0) : n • inv hsurj z' = 0 := by
  obtain ⟨⟨m, hm, hm'⟩, e⟩ := inv_spec hsurj hn hz
  refine uniq hadd hinj hm (by norm_num) (by rw [smul_comm, hm', smul_zero]) (smul_zero 1) ?_
  rw [nsmul' hadd hm hm', e, hz, map_zero' hadd]

end Gen

end TorsionBijectionInverse
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace TorsionBijectionEquivalence
open TorsionBijectionTransport TorsionBijectionInverse
set_option linter.unusedSectionVars false

variable {c : AllPlacesAboveLSetting} {I : Type} {Ω₁ Ω₂ Ω₃ : Type} [Field Ω₁] [Field Ω₂] [Field Ω₃] {u₁ : NaiveModuliObject c.i Ω₁} {u₂ : NaiveModuliObject c.i Ω₂}
  {u₃ : NaiveModuliObject c.i Ω₃} {u₁' : I → AbS Ω₁ c.D.g} {u₂' : I → AbS Ω₂ c.D.g} {u₃' : I → AbS Ω₃ c.D.g}
  {Φ₁ : ∀ i, Hom u₁.X (u₁' i)} {Φ₂ : ∀ i, Hom u₂.X (u₂' i)} {Φ₃ : ∀ i, Hom u₃.X (u₃' i)} {N : ℕ}

theorem act_nsmul {Ω : Type} [Field Ω] (u : NaiveModuliObject c.i Ω) (b : c.D.O) (n : ℕ) (z : u.X.P Ω) :
    _root_.UnitaryShimuraModels.orderActionOnPoints u.ι b (n • z) = n • _root_.UnitaryShimuraModels.orderActionOnPoints u.ι b z :=
  map_nsmul (Hom.app (End.h (u.ι b)) _) n z

theorem act_zero {Ω : Type} [Field Ω] (u : NaiveModuliObject c.i Ω) (b : c.D.O) : _root_.UnitaryShimuraModels.orderActionOnPoints u.ι b (0 : u.X.P Ω) = 0 :=
  map_zero (Hom.app (End.h (u.ι b)) _)

theorem symm {β : u₁.X.P Ω₁ → u₂.X.P Ω₂} (hb : IsTorsionKernelBijection Φ₁ Φ₂ N β) : ∃ β', IsTorsionKernelBijection Φ₂ Φ₁ N β' := by
  have it := fun {n : ℕ} {z'} (hn : 0 < n) (hz : n • z' = 0) => inv_tor hb.add hb.surj hb.inj hn hz
  have is := fun {n : ℕ} {z'} (hn : 0 < n) (hz : n • z' = 0) => (inv_spec hb.surj hn hz).2
  have ie := fun {n : ℕ} {z} (hn : 0 < n) (hz : n • z = 0) (hz' : n • β z = 0) => inv_eq hb.add hb.surj hb.inj hn hz hz'
  refine ⟨inv hb.surj, ⟨fun n z z' hn hz hz' => ?_, fun b n z hn hz => ?_, fun n z hn hz => it hn hz,
    fun n z hn hz i => ?_, fun n z hn hz e => ?_, fun n z hn hz => ⟨β z, hb.tor n z hn hz, ie hn hz (hb.tor n z hn hz)⟩,
    hb.kernelTorsionSnd, hb.kernelTorsionFst⟩⟩
  · have ha : n • (inv hb.surj z + inv hb.surj z') = 0 := by rw [smul_add, it hn hz, it hn hz', add_zero]
    have e : β (inv hb.surj z + inv hb.surj z') = z + z' := by
      rw [hb.add n _ _ hn (it hn hz) (it hn hz'), is hn hz, is hn hz']
    rw [← e, ie hn ha (by rw [e, smul_add, hz, hz', add_zero])]
  · have ha : n • _root_.UnitaryShimuraModels.orderActionOnPoints u₁.ι b (inv hb.surj z) = 0 := by rw [← act_nsmul, it hn hz, act_zero]
    have e : β (_root_.UnitaryShimuraModels.orderActionOnPoints u₁.ι b (inv hb.surj z)) = _root_.UnitaryShimuraModels.orderActionOnPoints u₂.ι b z := by
      rw [hb.lin b n _ hn (it hn hz), is hn hz]
    rw [← e, ie hn ha (by rw [e, ← act_nsmul, hz, act_zero])]
  · have := hb.ker n (inv hb.surj z) hn (it hn hz) i
    rw [is hn hz] at this
    exact this.symm
  · rw [← is hn hz, e, map_zero' hb.add]

theorem trans {β₁ : u₁.X.P Ω₁ → u₂.X.P Ω₂} {β₂ : u₂.X.P Ω₂ → u₃.X.P Ω₃} (h₁ : IsTorsionKernelBijection Φ₁ Φ₂ N β₁)
    (h₂ : IsTorsionKernelBijection Φ₂ Φ₃ N β₂) : IsTorsionKernelBijection Φ₁ Φ₃ N (β₂ ∘ β₁) := by
  refine ⟨fun n z z' hn hz hz' => ?_, fun b n z hn hz => ?_, fun n z hn hz => h₂.tor n _ hn (h₁.tor n z hn hz),
    fun n z hn hz i => (h₂.ker n _ hn (h₁.tor n z hn hz) i).trans (h₁.ker n z hn hz i),
    fun n z hn hz e => h₁.inj n z hn hz (h₂.inj n _ hn (h₁.tor n z hn hz) e), fun n z hn hz => ?_, h₁.kernelTorsionFst, h₂.kernelTorsionSnd⟩
  · show β₂ (β₁ (z + z')) = β₂ (β₁ z) + β₂ (β₁ z')
    rw [h₁.add n z z' hn hz hz', h₂.add n _ _ hn (h₁.tor n z hn hz) (h₁.tor n z' hn hz')]
  · show β₂ (β₁ _) = _root_.UnitaryShimuraModels.orderActionOnPoints u₃.ι b (β₂ (β₁ z))
    rw [h₁.lin b n z hn hz, h₂.lin b n _ hn (h₁.tor n z hn hz)]
  · obtain ⟨y, hy, e⟩ := h₂.surj n z hn hz
    obtain ⟨x, hx, e'⟩ := h₁.surj n y hn hy
    exact ⟨x, hx, by show β₂ (β₁ x) = z; rw [e', e]⟩

end TorsionBijectionEquivalence
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace TorsionBijectionExistence
open TorsionBijectionTransport TorsionBijectionEquivalence

def TorsionBijectionOverClosedPoint : Prop := ∀ (c : AllPlacesAboveLSetting) (I : Type) [Finite I] (T : Type) [CommRing T] [IsNoetherianRing T] [IsLocalRing T]
  [Algebra ℚ T] (u : NaiveModuliObject c.i T) (u' : I → AbS T c.D.g) (Φ : ∀ i, Hom u.X (u' i)) (N : ℕ)
  (s : c.O₀ →+* T) (x : Sp T ⟶ c.S.X), c.cx.IsObjectAtPoint s x u →
  0 < N → (∀ i, ∃ ψ : Hom (u' i) u.X, Hom.comp ψ (Φ i) = N • Hom.id u.X) →
  ∀ (Ω₁ Ω₂ : Type) [Field Ω₁] [IsAlgClosed Ω₁] [CharZero Ω₁] [Field Ω₂] [IsAlgClosed Ω₂] [CharZero Ω₂] (σ₁ : T →+* Ω₁)
    (σ₂ : T →+* Ω₂) (u₁ : NaiveModuliObject c.i Ω₁) (u₂ : NaiveModuliObject c.i Ω₂) (u₁' : I → AbS Ω₁ c.D.g) (u₂' : I → AbS Ω₂ c.D.g)
    (g₁ : u₁.X.A ⟶ u.X.A) (g₂ : u₂.X.A ⟶ u.X.A) (g₁' : ∀ i, (u₁' i).A ⟶ (u' i).A) (g₂' : ∀ i, (u₂' i).A ⟶ (u' i).A)
    (Φ₁ : ∀ i, Hom u₁.X (u₁' i)) (Φ₂ : ∀ i, Hom u₂.X (u₂' i)), RingHom.ker σ₂ = maximalIdeal T →
    IsBaseChangeUpToLocallyTrivial σ₁ u u₁ g₁ → IsBaseChangeUpToLocallyTrivial σ₂ u u₂ g₂ →
    (∀ i, IsBC σ₁ (u' i) (u₁' i) (g₁' i) ∧ Hom.m (Φ₁ i) ≫ g₁' i = g₁ ≫ Hom.m (Φ i)) →
    (∀ i, IsBC σ₂ (u' i) (u₂' i) (g₂' i) ∧ Hom.m (Φ₂ i) ≫ g₂' i = g₂ ≫ Hom.m (Φ i)) →
    ∃ β, IsTorsionKernelBijection Φ₁ Φ₂ N β

theorem bij_of (h : ModuliProblemHypotheses) (hD : TorsionBijectionOverClosedPoint) : Bij := by
  intro c I _ T _ _ _ _ u u' Φ N s x hx hN hψ Ω₁ Ω₂ _ _ _ _ _ _ σ₁ σ₂ u₁ u₂ u₁' u₂' g₁ g₂ g₁' g₂' Φ₁ Φ₂
    h₁ h₂ h₁' h₂'
  let σ₀ : T →+* AlgebraicClosure (ResidueField T) :=
    (algebraMap (ResidueField T) (AlgebraicClosure (ResidueField T))).comp (residue T)
  have hk : RingHom.ker σ₀ = maximalIdeal T := by
    ext t
    rw [RingHom.mem_ker]
    show algebraMap (ResidueField T) (AlgebraicClosure (ResidueField T)) (residue T t) = 0 ↔ _
    rw [map_eq_zero_iff _ (algebraMap (ResidueField T) _).injective, residue_eq_zero_iff]
  have : CharZero (AlgebraicClosure (ResidueField T)) :=
    charZero_of_injective_ringHom (σ₀.comp (algebraMap ℚ T)).injective
  obtain ⟨O1, O2, O3, -⟩ := h.objAt c.cx
  have hf : (spm σ₀ ≫ x) ≫ c.S.f = spm (σ₀.comp s) := by
    rw [Category.assoc, O2 T s x u hx]
    exact (AbS.specMap_comp₂₈ s σ₀).symm
  obtain ⟨u₀, hu₀⟩ := O1 _ (σ₀.comp s) (spm σ₀ ≫ x) hf
  obtain ⟨g₀, hg₀⟩ := (O3 T _ s σ₀ x u u₀ hx).1 hu₀
  choose X₀ gX₀ hX₀ using fun i => UnitaryShimuraModels.bcEx_holds T _ σ₀ c.D.g (u' i)
  choose b hb using fun i =>
    UnitaryShimuraModels.bcHom_holds T _ σ₀ c.D.g c.D.g u.X u₀.X g₀ (u' i) (X₀ i) (gX₀ i) hg₀.1 (hX₀ i)
  have h₀ : ∀ i, IsBC σ₀ (u' i) (X₀ i) (gX₀ i) ∧ Hom.m (b i (Φ i)) ≫ gX₀ i = g₀ ≫ Hom.m (Φ i) :=
    fun i => ⟨hX₀ i, (hb i (Φ i)).1⟩
  obtain ⟨β₁, hb₁⟩ := hD c I T u u' Φ N s x hx hN hψ Ω₁ _ σ₁ σ₀ u₁ u₀ u₁' X₀ g₁ g₀ g₁' gX₀ Φ₁
    (fun i => b i (Φ i)) hk h₁ hg₀ h₁' h₀
  obtain ⟨β₂, hb₂⟩ := hD c I T u u' Φ N s x hx hN hψ Ω₂ _ σ₂ σ₀ u₂ u₀ u₂' X₀ g₂ g₀ g₂' gX₀ Φ₂
    (fun i => b i (Φ i)) hk h₂ hg₀ h₂' h₀
  obtain ⟨β₃, hb₃⟩ := symm hb₂
  exact ⟨_, trans hb₁ hb₃⟩

end TorsionBijectionExistence
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace TransportByRealization
open TorsionBijectionTransport

def Realise : Prop := ∀ (c : AllPlacesAboveLSetting) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : c.O₀ →+* Ω) (u : NaiveModuliObject c.i Ω)
  (q : InfiniteLevelPoint c.D (s.comp c.s₀)) (θ : Hom q.X u.X) (k : GG c.v), IwahoriModel.IsogenyCorrespondence.IsLevelImageBy c.i q u θ → (∀ a, k a ∈ IwahoriModel.KLf (c.v a)) →
  ∃ (p : InfiniteLevelPoint c.D (s.comp c.s₀)) (θ' : Hom p.X u.X), IwahoriModel.IsogenyCorrespondence.IsLevelImageBy c.i p u θ' ∧
    ∀ y, Hom.app θ' _ (p.μ.η y) = Hom.app θ _ (q.μ.η (c.inc k • y))

def Compare : Prop := ∀ (c : AllPlacesAboveLSetting) (I : Type) [Finite I] (pl : I → c.ι)
  (Ω₁ Ω₂ : Type) [Field Ω₁] [IsAlgClosed Ω₁] [CharZero Ω₁] [Field Ω₂] [IsAlgClosed Ω₂] [CharZero Ω₂]
  (s₁ : c.O₀ →+* Ω₁) (s₂ : c.O₀ →+* Ω₂) (u₁ : NaiveModuliObject c.i Ω₁) (u₂ : NaiveModuliObject c.i Ω₂) (u₁' : I → AbS Ω₁ c.D.g)
  (u₂' : I → AbS Ω₂ c.D.g) (Φ₁ : ∀ i, Hom u₁.X (u₁' i)) (Φ₂ : ∀ i, Hom u₂.X (u₂' i)) (N : ℕ)
  (β : u₁.X.P Ω₁ → u₂.X.P Ω₂), 0 < N → IsTorsionKernelBijection Φ₁ Φ₂ N β →
  ∀ (p : InfiniteLevelPoint c.D (s₁.comp c.s₀)) (θ₁ : Hom p.X u₁.X) (q : InfiniteLevelPoint c.D (s₂.comp c.s₀)) (θ : Hom q.X u₂.X),
  IwahoriModel.IsogenyCorrespondence.IsLevelImageBy c.i p u₁ θ₁ → IwahoriModel.IsogenyCorrespondence.IsLevelImageBy c.i q u₂ θ →
  ∃ k : GG c.v, (∀ a, k a ∈ IwahoriModel.KLf (c.v a)) ∧ ∀ i (y : IwahoriModel.VLf (c.v (pl i))),
    (Hom.app (Φ₂ i) _ (Hom.app θ _ (q.μ.η (c.inc k • (c.lw (pl i)).ι₁ y))) = 0 ↔
      Hom.app (Φ₁ i) _ (Hom.app θ₁ _ (p.μ.η ((c.lw (pl i)).ι₁ y))) = 0)

theorem transp_rc (hR : Realise) (hC : Compare) : Transp := by
  intro c I _ pl r γ Ω₁ Ω₂ _ _ _ _ _ _ s₁ s₂ u₁ u₂ u₁' u₂' Φ₁ Φ₂ N β hN hb ⟨q, θ, hq⟩ ⟨p₁, θ₁, hp₁, hk₁⟩
  obtain ⟨k, hkK, hkc⟩ := hC c I pl Ω₁ Ω₂ s₁ s₂ u₁ u₂ u₁' u₂' Φ₁ Φ₂ N β hN hb p₁ θ₁ q θ hp₁ hq
  obtain ⟨p, θ', hp, he⟩ := hR c Ω₂ s₂ u₂ q θ k hq hkK
  refine ⟨p, θ', hp, fun i y => ?_⟩
  rw [he, hkc i y]
  exact hk₁ i y

end TransportByRealization
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
section abstract
variable {G A : Type} [Group G]
def IsRightInvariantUnder (H : Subgroup G) (f : G → A) : Prop := ∀ x, ∀ k ∈ H, f (x * k) = f x
def doubleCosetOperator₄ [AddCommGroup A] (H₁ H₂ : Subgroup G) (g : G) (f : G → A) (x : G) : A :=
  ∑ᶠ c ∈ MulAction.orbit H₁ (g : G ⧸ H₂), f (x * c.out)
end abstract
variable [Rank] {E : Type} [Field E] [NumberField E] (u : AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0)
abbrev Ixh : Type := Fin (2 * Rank.r)
abbrev Subs : Type := Submodule (DefiniteUnitaryGroup.Ew E u) (VLf u)
def ParahoricSubgroup (S : Set ℕ) : Subgroup (LocalGL₃ u) := KLf u ⊓ ⨅ b ∈ S, (KLf u).map (MulAut.conj (dlt u l hl b)).toMonoidHom
def sAll : Set ℕ := {b | 1 ≤ b ∧ b < 2 * Rank.r}
def indicesExcept (i : ℕ) : Set ℕ := {b | 1 ≤ b ∧ b < 2 * Rank.r ∧ b ≠ i}
abbrev PairAcrossCut (j : ℕ) : Type := {x : Ixh × Ixh // x.1.val < j ∧ j ≤ x.2.val}
variable {u}
def cutMatrix (j : ℕ) (M : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u) : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u) :=
  Matrix.of fun a b => if h : a.val < j ∧ j ≤ b.val then M ⟨(a, b), h⟩ else 0
theorem cutMatrix_mul_cutMatrix (j : ℕ) (M M' : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u) : cutMatrix j M * cutMatrix j M' = 0 := by
  refine Matrix.ext fun a b => ?_
  show ∑ c, cutMatrix j M a c * cutMatrix j M' c b = 0
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases h : c.val < j
  · have : ¬ (a.val < j ∧ j ≤ c.val) := fun h' => by omega
    simp [cutMatrix, this]
  · have : ¬ (c.val < j ∧ j ≤ b.val) := fun h' => h h'.1
    simp [cutMatrix, this]
def upU (j : ℕ) (M : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u) : LocalGL₃ u :=
  ⟨1 + cutMatrix j M, 1 - cutMatrix j M, by simp [add_mul, mul_sub, cutMatrix_mul_cutMatrix], by simp [mul_add, sub_mul, cutMatrix_mul_cutMatrix]⟩
def lowerBlockUnipotent₂ (j : ℕ) (M : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u) : LocalGL₃ u :=
  ⟨(upU j M).valᵀ, (upU j M).invᵀ, by rw [← Matrix.transpose_mul, (upU j M).inv_val, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, (upU j M).val_inv, Matrix.transpose_one]⟩
variable (u)
def upR (j : ℕ) (N : PairAcrossCut j → Fin l) : LocalGL₃ u := upU j (fun x => ((N x).val : DefiniteUnitaryGroup.Ew E u)) * lam u l hl j
def loR (j : ℕ) (N : PairAcrossCut j → Fin l) : LocalGL₃ u := lowerBlockUnipotent₂ j (fun x => (l : DefiniteUnitaryGroup.Ew E u) * ((N x).val : DefiniteUnitaryGroup.Ew E u)) * (lam u l hl j)⁻¹
def Mid {j : ℕ} (x : PairAcrossCut j) : Prop := x.1.1.val + 1 = j ∧ x.1.2.val = j
open Classical in
def loT (j : ℕ) (N : PairAcrossCut j → Fin l) : LocalGL₃ u :=
  lowerBlockUnipotent₂ j (fun x => (if Mid x then 1 else (l : DefiniteUnitaryGroup.Ew E u)) * ((N x).val : DefiniteUnitaryGroup.Ew E u)) * (lam u l hl j)⁻¹
def localPermutationMatrix₂ (σ : Equiv.Perm Ixh) : LocalGL₃ u :=
  ⟨σ⁻¹.permMatrix _, σ.permMatrix _, by rw [← Matrix.permMatrix_mul]; simp, by rw [← Matrix.permMatrix_mul]; simp⟩
def adjacentTransposition (i : ℕ) : Equiv.Perm Ixh :=
  if h : 1 ≤ i ∧ i < 2 * Rank.r then Equiv.swap ⟨i - 1, by omega⟩ ⟨i, h.2⟩ else 1
def halfRotation : Equiv.Perm Ixh := (finRotate (2 * Rank.r)) ^ Rank.r
def chainRotation : LocalGL₃ u := localPermutationMatrix₂ u halfRotation * lam u l hl Rank.r
variable {u}
def Jmp (W : Subs u) (b : Ixh) : Prop :=
  ∃ y ∈ W, (∀ c, Valued.v (y c) ≤ 1) ∧ Valued.v (y b) = 1 ∧ ∀ c, b < c → Valued.v (y c) < 1
abbrev mvW (g : LocalGL₃ u) (W : Subs u) : Subs u := W.comap g.val.mulVecLin
variable (u) in
def coordinateSubspace₃ (τ : Ixh → Fin 3) (t : Fin 3) : Subs u where
  carrier := {y | ∀ b, t < τ b → y b = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb b h := by simp [ha b h, hb b h]
  smul_mem' c y hy b h := by simp [hy b h]
def HasJumpPatternOn (K : Ixh → Prop) (τ : Ixh → Fin 3) (W₁ W₂ : Subs u) : Prop :=
  ∀ b, K b → (Jmp W₁ b ↔ τ b = 0) ∧ (Jmp W₂ b ↔ τ b ≠ 2)
def IsOffBlock (i : ℕ) (b : Ixh) : Prop := b.val + 1 ≠ i ∧ b.val ≠ i
def InPar (τ : Ixh → Fin 3) (g : LocalGL₃ u) : Prop := ∀ a b, τ b < τ a → g.val a b = 0
def LevEq (τ : Ixh → Fin 3) (g g' : LocalGL₃ u) : Prop :=
  (∀ a b, τ a = τ b → τ a ≠ 1 → g.val a b = g'.val a b) ∧ Valued.v g.val.det = Valued.v g'.val.det
def LevInv {A : Type} (τ : Ixh → Fin 3) (F : LocalGL₃ u → A) : Prop :=
  ∀ g g', InPar τ g → InPar τ g' → LevEq τ g g' → F g = F g'
variable {l}
def IsUpperAdmissible (τ : Ixh → Fin 3) {j : ℕ} (N : PairAcrossCut j → Fin l) : Prop := ∀ x, τ x.1.2 < τ x.1.1 → (N x).val = 0
def IsLowerAdmissible (τ : Ixh → Fin 3) {j : ℕ} (N : PairAcrossCut j → Fin l) : Prop := ∀ x, τ x.1.1 < τ x.1.2 → (N x).val = 0
def NoMid {j : ℕ} (N : PairAcrossCut j → Fin l) : Prop := ∀ x, Mid x → (N x).val = 0
variable (u l)
section ops
variable {A : Type} [AddCommGroup A] (τ : Ixh → Fin 3)
open Classical
def stU (j : ℕ) (F : LocalGL₃ u → A) (g : LocalGL₃ u) : A := ∑ N : PairAcrossCut j → Fin l with IsUpperAdmissible τ N, F (g * upR u l hl j N)
def stL (j : ℕ) (F : LocalGL₃ u → A) (g : LocalGL₃ u) : A := ∑ N : PairAcrossCut j → Fin l with IsLowerAdmissible τ N, F (g * loR u l hl j N)
def stS (i : ℕ) (F : LocalGL₃ u → A) (g : LocalGL₃ u) : A := ∑ N : PairAcrossCut i → Fin l with IsUpperAdmissible (τ ∘ adjacentTransposition i) N ∧ NoMid N,
  F (g * (localPermutationMatrix₂ u (adjacentTransposition i) * upR u l hl i N * localPermutationMatrix₂ u (adjacentTransposition i)))
def stT (i : ℕ) (F : LocalGL₃ u → A) (g : LocalGL₃ u) : A := stU u l hl τ i F g + stS u l hl τ i F g
def stK (i : ℕ) (F : LocalGL₃ u → A) (g : LocalGL₃ u) : A :=
  (∑ N : PairAcrossCut i → Fin l with IsLowerAdmissible τ N, F (g * loT u l hl i N)) +
  ∑ N : PairAcrossCut i → Fin l with IsLowerAdmissible (τ ∘ adjacentTransposition i) N ∧ NoMid N, F (g * (localPermutationMatrix₂ u (adjacentTransposition i) * loR u l hl i N * localPermutationMatrix₂ u (adjacentTransposition i)))
end ops
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
variable [Rank]
def IsLevelVertex (S : Set ℕ) (j : ℕ) : Prop := j = 0 ∨ j = 2 * Rank.r ∨ (j ∈ S ∧ j < 2 * Rank.r)
def LevelDoubleCosetDecomposition : Prop := ∀ (E : Type) [Field E] [NumberField E] (u : AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0), DegOne u l → ∀ S : Set ℕ,
  (∀ k : LocalGL₃ u, k ∈ ParahoricSubgroup u l hl S ↔ k ∈ KLf u ∧ ∀ b ∈ S, ∀ x y : Ixh, y.val < b → b ≤ x.val → Valued.v (k.val x y) < 1) ∧
  (∀ (S' : Set ℕ) (g : LocalGL₃ u), (MulAction.orbit (ParahoricSubgroup u l hl S) (g : LocalGL₃ u ⧸ ParahoricSubgroup u l hl S')).Finite) ∧
  ∀ (A : Type) [AddCommGroup A] (f : LocalGL₃ u → A) (j : ℕ), IsLevelVertex S j → IsRightInvariantUnder (ParahoricSubgroup u l hl S) f → ∀ x,
    doubleCosetOperator₄ (ParahoricSubgroup u l hl S) (ParahoricSubgroup u l hl S) (lam u l hl j) f x = ∑ N : PairAcrossCut j → Fin l, f (x * upR u l hl j N) ∧
    doubleCosetOperator₄ (ParahoricSubgroup u l hl S) (ParahoricSubgroup u l hl S) (lam u l hl j)⁻¹ f x = ∑ N : PairAcrossCut j → Fin l, f (x * loR u l hl j N)
def ParahoricDoubleCosetDecomposition : Prop := ∀ (E : Type) [Field E] [NumberField E] (u : AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0), DegOne u l →
  ∀ (A : Type) [AddCommGroup A] (f : LocalGL₃ u → A) (i : ℕ), 1 ≤ i → i < 2 * Rank.r → IsRightInvariantUnder (ParahoricSubgroup u l hl (indicesExcept i)) f → ∀ x,
    doubleCosetOperator₄ (ParahoricSubgroup u l hl (indicesExcept i)) (ParahoricSubgroup u l hl (indicesExcept i)) (lam u l hl i) f x = stT u l hl (fun _ => 1) i f x ∧
    doubleCosetOperator₄ (ParahoricSubgroup u l hl (indicesExcept i)) (ParahoricSubgroup u l hl (indicesExcept i)) (lam u l hl i)⁻¹ f x = stK u l hl (fun _ => 1) i f x
def UOperatorsCommute : Prop := ∀ (E : Type) [Field E] [NumberField E] (u : AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0), DegOne u l →
  ∀ (S : Set ℕ), (S = sAll ∨ ∃ i, 1 ≤ i ∧ i < 2 * Rank.r ∧ S = indicesExcept i) → ∀ (A : Type) [AddCommGroup A] (f : LocalGL₃ u → A) (j j' : ℕ),
  j ≤ 2 * Rank.r → j' ≤ 2 * Rank.r → IsRightInvariantUnder (ParahoricSubgroup u l hl S) f →
  IsRightInvariantUnder (ParahoricSubgroup u l hl S) (doubleCosetOperator₄ (ParahoricSubgroup u l hl S) (ParahoricSubgroup u l hl S) (lam u l hl j) f) ∧
  doubleCosetOperator₄ (ParahoricSubgroup u l hl S) (ParahoricSubgroup u l hl S) (lam u l hl j) (doubleCosetOperator₄ (ParahoricSubgroup u l hl S) (ParahoricSubgroup u l hl S) (lam u l hl j') f) =
    doubleCosetOperator₄ (ParahoricSubgroup u l hl S) (ParahoricSubgroup u l hl S) (lam u l hl j') (doubleCosetOperator₄ (ParahoricSubgroup u l hl S) (ParahoricSubgroup u l hl S) (lam u l hl j) f)
def JumpNormalFormRotation : Prop := ∀ (E : Type) [Field E] [NumberField E] (u : AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0), DegOne u l →
  (∀ W : Subs u, (Finset.univ.filter (Jmp W)).card = Module.finrank (DefiniteUnitaryGroup.Ew E u) W) ∧
  (∀ (W : Subs u) (b : Ixh), (Jmp W b ↔ UnitarySimilitudeShimura.lat u _ (dlt u l hl (b.val + 1)) ∩ W ≠ UnitarySimilitudeShimura.lat u _ (dlt u l hl b.val) ∩ W) ∧
    (Jmp W b ↔ ∀ y ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl (b.val + 1)), ∃ z ∈ W, y - z ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl b.val))) ∧
  (∀ (W : Subs u) (S : Set ℕ) (b : Ixh), IsLevelVertex S b.val → IsLevelVertex S (b.val + 1) → ∀ k ∈ ParahoricSubgroup u l hl S, Jmp (mvW k W) b ↔ Jmp W b) ∧
  (∀ (τ : Ixh → Fin 3) (t : Fin 3) (b : Ixh), Jmp (coordinateSubspace₃ u τ t) b ↔ τ b ≤ t) ∧
  (∀ (τ : Ixh → Fin 3) (t : Fin 3) (g : LocalGL₃ u), InPar τ g → mvW g (coordinateSubspace₃ u τ t) = coordinateSubspace₃ u τ t ∧ InPar τ g⁻¹ ∧
    ∀ g', InPar τ g' → InPar τ (g * g')) ∧
  (∀ (τ : Ixh → Fin 3) (t : Fin 3) (σ : Equiv.Perm Ixh), mvW (localPermutationMatrix₂ u σ) (coordinateSubspace₃ u τ t) = coordinateSubspace₃ u (τ ∘ σ) t) ∧
  (∀ (τ : Ixh → Fin 3) (W₁ W₂ : Subs u), W₁ ≤ W₂ → HasJumpPatternOn (fun _ => True) τ W₁ W₂ →
    ∃ k ∈ ParahoricSubgroup u l hl sAll, mvW k W₁ = coordinateSubspace₃ u τ 0 ∧ mvW k W₂ = coordinateSubspace₃ u τ 1) ∧
  (∀ i, localPermutationMatrix₂ u (adjacentTransposition i) ∈ ParahoricSubgroup u l hl (indicesExcept i)) ∧
  (∀ (W : Subs u) (b : Ixh), Jmp (mvW (chainRotation u l hl) W) b ↔ Jmp W (halfRotation b)) ∧
  chainRotation u l hl ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ u (2 * Rank.r) Rank.r ∧
  ∀ k : LocalGL₃ u, k ∈ ParahoricSubgroup u l hl sAll ↔ (chainRotation u l hl)⁻¹ * k * chainRotation u l hl ∈ ParahoricSubgroup u l hl sAll
def AtB (τ : Ixh → Fin 3) (i : ℕ) (s t : Fin 3) : Prop := ∀ b : Ixh, (b.val + 1 = i → τ b = s) ∧ (b.val = i → τ b = t)
def CellRepresentativeInParabolic : Prop := ∀ (E : Type) [Field E] [NumberField E] (u : AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0), DegOne u l →
  ∀ (τ : Ixh → Fin 3) (j : ℕ) (N : PairAcrossCut j → Fin l),
  (IsUpperAdmissible τ N → InPar τ (upR u l hl j N)) ∧ (IsLowerAdmissible τ N → InPar τ (loR u l hl j N)) ∧
  (HasJumpPatternOn (fun _ => True) τ (mvW (upR u l hl j N) (coordinateSubspace₃ u τ 0)) (mvW (upR u l hl j N) (coordinateSubspace₃ u τ 1)) → IsUpperAdmissible τ N) ∧
  ∀ i, 1 ≤ i → i < 2 * Rank.r →
    ((j ≠ i ∨ AtB τ i 0 2 ∨ AtB τ i 1 1 ∨ (AtB τ i 2 0 ∧ NoMid N)) →
      HasJumpPatternOn (IsOffBlock i) τ (mvW (upR u l hl j N) (coordinateSubspace₃ u τ 0)) (mvW (upR u l hl j N) (coordinateSubspace₃ u τ 1)) → IsUpperAdmissible τ N) ∧
    (AtB τ i 1 1 → (HasJumpPatternOn (IsOffBlock i) τ (mvW (loR u l hl j N) (coordinateSubspace₃ u τ 0)) (mvW (loR u l hl j N) (coordinateSubspace₃ u τ 1)) → IsLowerAdmissible τ N) ∧
      (j = i → (IsLowerAdmissible τ N → InPar τ (loT u l hl j N)) ∧
        (HasJumpPatternOn (IsOffBlock i) τ (mvW (loT u l hl j N) (coordinateSubspace₃ u τ 0)) (mvW (loT u l hl j N) (coordinateSubspace₃ u τ 1)) → IsLowerAdmissible τ N)))
def LatticeInvariantsDependOnLevi : Prop := ∀ (E : Type) [Field E] [NumberField E] (u : AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0), DegOne u l →
  ∀ (τ : Ixh → Fin 3) (g g' : LocalGL₃ u), InPar τ g → InPar τ g' → LevEq τ g g' →
  ∀ b : ℕ, SameInv (coordinateSubspace₃ u τ 0) (coordinateSubspace₃ u τ 1) (g * dlt u l hl b) (g' * dlt u l hl b)
def SupersingularLocusCount : Prop := ∀ (E : Type) [Field E] [NumberField E] (u : AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0), DegOne u l →
  ∀ (τ : Ixh → Fin 3) (i : ℕ), 1 ≤ i → i < 2 * Rank.r → AtB τ i 1 1 → (∀ b, IsOffBlock i b → τ b ≠ 1) →
  ∀ (A : Type) [AddCommGroup A] (F : LocalGL₃ u → A), LevInv τ F → ∀ g, InPar τ g →
  stT u l hl τ i (stT u l hl τ i F) g = ((l + 1) ^ 2 : ℕ) • stU u l hl τ (i - 1) (stU u l hl τ (i + 1) F) g ∧
  stK u l hl τ i (stK u l hl τ i F) g = ((l + 1) ^ 2 : ℕ) • stL u l hl τ (i + 1) (stL u l hl τ (i - 1) F) g
def OrdinaryLocusCount : Prop := ∀ (E : Type) [Field E] [NumberField E] (u : AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0), DegOne u l →
  ∀ (τ : Ixh → Fin 3) (i : ℕ), 1 ≤ i → i < 2 * Rank.r → AtB τ i 0 2 → (∀ b, τ b ≠ 1) →
  ∀ (A : Type) [AddCommGroup A] (F : LocalGL₃ u → A), LevInv τ F → IsRightInvariantUnder (ParahoricSubgroup u l hl sAll) F → ∀ g, InPar τ g →
  stU u l hl τ i (stS u l hl τ i F) g = l • stU u l hl τ (i - 1) (stU u l hl τ (i + 1) F) g ∧
  stS u l hl τ i (stU u l hl τ i F) g = l • stU u l hl τ (i - 1) (stU u l hl τ (i + 1) F) g
structure IsPar {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {A : Type} [AddCommGroup A] (s : VLf u →+ A)
    (W : Subs u) (B : AddSubgroup A) : Prop where
  ker : ∀ y, s y = 0 ↔ ∃ a ∈ W, IwahoriModel.IsIntegralLocalVector (y - a)
  range : s.range = B
def SameFlagsDifferByLevel : Prop := ∀ (E : Type) [Field E] [NumberField E] (u : AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0), DegOne u l →
  ∀ (S : Set ℕ), (S = sAll ∨ ∃ i, 1 ≤ i ∧ i < 2 * Rank.r ∧ S = indicesExcept i) →
  ∀ (A : Type) [AddCommGroup A] (s₁ s₂ s₁' s₂' : VLf u →+ A) (W₂ U W₂' U' : Subs u) (B₁ B₂ : AddSubgroup A),
  IsPar s₁ W₂ B₁ → IsPar s₁' W₂' B₁ → IsPar s₂ U B₂ → IsPar s₂' U' B₂ → IwahoriModel.perp U ≤ W₂ → IwahoriModel.perp U' ≤ W₂' →
  (∀ b ∈ S, (fun y => s₁ ((l : DefiniteUnitaryGroup.Ew E u)⁻¹ • y)) '' UnitarySimilitudeShimura.lat u _ (dlt u l hl b) =
      (fun y => s₁' ((l : DefiniteUnitaryGroup.Ew E u)⁻¹ • y)) '' UnitarySimilitudeShimura.lat u _ (dlt u l hl b) ∧
    (fun y => s₂ (((dlt u l hl b)⁻¹.val)ᵀ *ᵥ y)) '' {y | IwahoriModel.IsIntegralLocalVector y} =
      (fun y => s₂' (((dlt u l hl b)⁻¹.val)ᵀ *ᵥ y)) '' {y | IwahoriModel.IsIntegralLocalVector y}) →
  ∃ k ∈ ParahoricSubgroup u l hl S, (∀ y, s₁ (k.val *ᵥ y) = s₁' y) ∧ ∀ y, s₂ ((k⁻¹.val)ᵀ *ᵥ y) = s₂' y
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
namespace PermutationMatrixParahoric
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

theorem localPermutationMatrix_val_symm (σ : Equiv.Perm Ixh) (a b : Ixh) : (localPermutationMatrix₂ u σ).val a b = if σ.symm a = b then 1 else 0 := by
  simp [localPermutationMatrix₂, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

theorem permMatrix_inv_val (σ : Equiv.Perm Ixh) (a b : Ixh) : (localPermutationMatrix₂ u σ)⁻¹.val a b = if σ a = b then 1 else 0 := by
  show σ.permMatrix _ a b = _
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

theorem permMatrix_mem_KLf (σ : Equiv.Perm Ixh) : localPermutationMatrix₂ u σ ∈ KLf u := by
  refine UnitarySimilitudeShimura.CC.mem_integralGL_iff.2 ⟨fun a b => ?_, fun a b => ?_⟩
  · rw [localPermutationMatrix_val_symm]; split_ifs <;> simp
  · rw [permMatrix_inv_val]; split_ifs <;> simp

theorem adjacentTransposition_matrix_mem_parahoric (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (i : ℕ) : localPermutationMatrix₂ u (adjacentTransposition i) ∈ ParahoricSubgroup u l hl (indicesExcept i) := by
  refine ((h E u l hl hd _).1 _).2 ⟨permMatrix_mem_KLf _, fun b hb x y hy hx => ?_⟩
  obtain ⟨hb1, hb2, hbi⟩ := hb
  rw [localPermutationMatrix_val_symm, if_neg]; · simp
  intro e
  unfold adjacentTransposition at e
  split_ifs at e with hi
  · rw [Equiv.symm_swap, Equiv.swap_apply_def] at e
    split_ifs at e with h1 h2
    · subst e; rw [Fin.ext_iff] at h1; simp at h1 hy; omega
    · subst e; rw [Fin.ext_iff] at h2; simp at h2 hy; omega
    · subst e; omega
  · have e' : x = y := e
    subst e'; omega

theorem rot_T (hd : DegOne u l) : chainRotation u l hl ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ u (2 * Rank.r) Rank.r := by
  refine ⟨localPermutationMatrix₂ u halfRotation, UnitarySimilitudeShimura.CC.mem_integralGL_iff.1 (permMatrix_mem_KLf _), 1, UnitarySimilitudeShimura.CC.mem_integralGL_iff.1 (one_mem _), l, hd.2, ?_⟩
  rw [chainRotation, Units.val_mul, Units.val_one, mul_one]
  congr 1
  simp only [lam, diagonalPrimePowers]
  congr 1; funext i
  split_ifs <;> simp
end PermutationMatrixParahoric
end UnitaryVanishing
end
end
