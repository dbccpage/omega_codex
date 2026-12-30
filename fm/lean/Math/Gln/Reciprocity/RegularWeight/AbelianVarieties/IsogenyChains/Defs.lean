import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.SchemeCriteria
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Reciprocity.RegularWeight.Valuations.Determinants.DeterminantValuation
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.UnramifiedAlgebraPoints
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W]
structure PlaceEmbeddings (L : SplitPlaceIdempotents O W) (T : Type) [CommRing T] where
  χ : W → (O →+* T)
  un : ∀ w b, L.IsUnitAtPlace w b → IsUnit (χ w b)
  sep : ∀ u w, u ≠ w → ∃ b, IsUnit (χ w b - χ u b)
variable {L : SplitPlaceIdempotents O W} {T : Type} [CommRing T] {g : ℕ}
def PlaceEmbeddings.map (E : PlaceEmbeddings L T) {T' : Type} [CommRing T'] (σ : T →+* T') : PlaceEmbeddings L T' where
  χ w := σ.comp (E.χ w)
  un w b h := (E.un w b h).map σ
  sep u w h := (E.sep u w h).imp fun b hb => by simpa using hb.map σ
def dif {g' : ℕ} {X : AbS T g} {Y : AbS T g'} (d : X.Lie) (d' : Y.Lie) (φ : Hom X Y) : d.V →ₗ[T] d'.V :=
  Classical.epsilon (Lie.IsDifferentialOf d d' φ)
structure Frm (E : PlaceEmbeddings L T) (X : AbelianSchemeWithAction O T g) : Type 1 where
  d : X.X.Lie
  β : Module.Basis (W × Fin Rank.r) T d.V
  eig : ∀ (b : O) u i, dif d d (End.h (X.i b)) (β (u, i)) = E.χ u b • β (u, i)
variable {E : PlaceEmbeddings L T} {X Y : AbelianSchemeWithAction O T g}
def Frm.mat (F : Frm E X) (F' : Frm E Y) (w : W) (φ : Hom X.X Y.X) : Matrix (Fin Rank.r) (Fin Rank.r) T :=
  Matrix.of fun k i => F'.β.repr (dif F.d F'.d φ (F.β (w, i))) (w, k)
variable (E) in
def IsDifferentialDetAt (w : W) (φ : Hom X.X Y.X) (δ : T) : Prop := ∃ (F : Frm E X) (F' : Frm E Y), δ = (F.mat F' w φ).det
variable (L) in
structure IsogenyChainAtPlace (w : W) (t : ℕ) (X : AbelianSchemeWithAction O T g) (c : Cl.Pic X.X.A) (J : Finset ℕ) : Type 1 where
  y : ℕ → Tgt X t
  pol : IsPol X c t
  hgt : L.HasKernelDegreeAtPlace w (L.mul X 1) (2 * Rank.r)
  bot : 0 ∈ J
  top : 2 * Rank.r ∈ J
  typ : ∀ a ∈ J, a ≤ 2 * Rank.r ∧ L.IsIsogenyOfHeckeType w (2 * Rank.r - a) c (y a).c (y a).f
  dv : ∀ a ∈ J, ∀ b ∈ J, a ≤ b → L.DividesAtPlace w (y a).f (y b).f
namespace IsogenyChainAtPlace
variable {w : W} {t : ℕ} {c : Cl.Pic X.X.A} {J : Finset ℕ} (C : IsogenyChainAtPlace L w t X c J)
def StE (A : Type) [CommRing A] [Algebra T A] (a b : ℕ) : Prop :=
  ∃ x : X.X.P A, L.IsPrimaryPoint X w x ∧ Hom.app (C.y b).f _ x = 0 ∧ Hom.app (C.y a).f _ x ≠ 0
def StM (A : Type) [CommRing A] [Algebra T A] (a b : ℕ) : Prop :=
  ∃ x : X.X.P A, L.IsPrimaryPoint X (L.c w) x ∧ Hom.app (C.y a).f _ x = 0 ∧ Hom.app (C.y b).f _ x ≠ 0
def Det (E : PlaceEmbeddings L T) (u : W) (δ : ℕ → T) : Prop := ∀ a ∈ J, IsDifferentialDetAt E u (C.y a).f (δ a)
def IsChainBaseChange {T' : Type} [CommRing T'] (σ : T →+* T') {X' : AbelianSchemeWithAction O T' g} {c' : Cl.Pic X'.X.A} (C' : IsogenyChainAtPlace L w t X' c' J)
    (e : X'.X.A ⟶ X.X.A) (ea : ∀ a, (C'.y a).Y.X.A ⟶ (C.y a).Y.X.A) : Prop :=
  IsActionBaseChange σ X X' e ∧ Mult c' (Cl.pbc e c) (Hom.id X'.X) 1 ∧ ∀ a ∈ J, IsActionBaseChange σ (C.y a).Y (C'.y a).Y (ea a) ∧
    Mult (C'.y a).c (Cl.pbc (ea a) (C.y a).c) (Hom.id (C'.y a).Y.X) 1 ∧ Hom.m (C'.y a).f ≫ ea a = e ≫ Hom.m (C.y a).f
end IsogenyChainAtPlace
def primaryTorsionPointCard (L : SplitPlaceIdempotents O W) (u : W) (X : AbelianSchemeWithAction O T g) (A : Type) [CommRing A] [Algebra T A] : ℕ :=
  Nat.card {x : X.X.P A // L.KernelAtPlace u (L.mul X 1) A x}
def Cong {X : AbS T g} {A : Type} [CommRing A] [Algebra T A] (a : A) (z : X.P A) : Prop :=
  P.map X (Ideal.Quotient.mkₐ T (Ideal.span {a})) z = 0
abbrev jA : Finset ℕ := Finset.range (2 * Rank.r + 1)
abbrev jP (i : ℕ) : Finset ℕ := jA.erase i
structure IsUCorrespondencePoint {w : W} {t : ℕ} {X X' : AbelianSchemeWithAction O T g} {c : Cl.Pic X.X.A} {c' : Cl.Pic X'.X.A} (C : IsogenyChainAtPlace L w t X c jA)
    (C' : IsogenyChainAtPlace L w t X' c' jA) (γ : Hom X.X X'.X) (j : ℕ) (A : Type) [CommRing A] [Algebra T A] : Prop where
  quasiIsogeny : IsLinearQuasiInvertible γ
  le : j ≤ 2 * Rank.r
  dis : ∀ x : X.X.P A, L.IsPrimaryPoint X w x → Hom.app γ _ x = 0 → Hom.app (C.y j).f _ x = 0 → x = 0
  low : ∀ a ≤ j, ∀ x : X.X.P A, L.IsPrimaryPoint X w x → (Hom.app (C'.y a).f _ (Hom.app γ _ x) = 0 ↔
    ∃ x₁ x₂ : X.X.P A, L.IsPrimaryPoint X w x₁ ∧ L.IsPrimaryPoint X w x₂ ∧ x = x₁ + x₂ ∧ Hom.app (C.y a).f _ x₁ = 0 ∧ Hom.app γ _ x₂ = 0)
  high : ∀ a, j ≤ a → a ≤ 2 * Rank.r → ∀ x : X.X.P A, L.IsPrimaryPoint X w x → (Hom.app (C'.y a).f _ (Hom.app γ _ x) = 0 ↔
    Hom.app γ _ (L.l • x) = 0 ∧ Hom.app (C.y a).f _ (L.l • x) = 0)
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
section
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {L : SplitPlaceIdempotents O W} {g : ℕ}
namespace IsogenyChainAtPlace
variable {T : Type} [CommRing T] {X : AbelianSchemeWithAction O T g} {w : W} {t : ℕ} {c : Cl.Pic X.X.A} {J : Finset ℕ} (C : IsogenyChainAtPlace L w t X c J)
  (A : Type) [CommRing A] [Algebra T A]
def HasMultiplicativeSteps (I : Finset ℕ) : Prop := J = jA ∧ I ⊆ Finset.range (2 * Rank.r) ∧ I.card = Rank.r ∧
  ∀ a < 2 * Rank.r, (a ∈ I → C.StM A a (a + 1)) ∧ (a ∉ I → C.StE A a (a + 1))
def WdP (i : ℕ) (I : Finset ℕ) : Prop := J = jP (i + 1) ∧ i + 2 ≤ 2 * Rank.r ∧ I ⊆ Finset.range (2 * Rank.r) ∧ i ∉ I ∧ i + 1 ∉ I ∧
  I.card + 1 = Rank.r ∧ ∀ a < 2 * Rank.r, a ≠ i → a ≠ i + 1 → (a ∈ I → C.StM A a (a + 1)) ∧ (a ∉ I → C.StE A a (a + 1))
def Good : Prop := (∃ I, C.HasMultiplicativeSteps A I) ∨ ∃ i I, C.WdP A i I
end IsogenyChainAtPlace
variable {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
abbrev fsT (κ M : Type) [Field κ] [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M] :
    TrivSqZeroExt κ M →+* κ := (TrivSqZeroExt.fstHom κ κ M).toRingHom
abbrev inT (κ M : Type) [Field κ] [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M] :
    κ →+* TrivSqZeroExt κ M := algebraMap κ _
abbrev alT (l : M →ₗ[κ] κ) : TrivSqZeroExt κ M →+* DualNumber κ := (TrivSqZeroExt.map l).toRingHom
variable (L) in
structure SquareZeroDeformation (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) : Type 1 where
  X₀ : AbelianSchemeWithAction O κ g
  e₀ : X₀.X.A ⟶ X.X.A
  bc₀ : IsActionBaseChange (fsT κ M) X X₀ e₀
  X₀' : AbelianSchemeWithAction O κ g
  τ₀ : L.FrobeniusTwistData₃ 1 X₀ X₀'
  X' : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g
  τ : L.FrobeniusTwistData₃ 1 X X'
  k : X'.X.A ⟶ X₀'.X.A
  isBaseChange₂ : IsActionBaseChange (inT κ M) X₀' X' k
  gA : τ.gA = k ≫ τ₀.gA ≫ e₀
  s : X₀'.X.A ⟶ X'.X.A
  baseChangeStatement₂ : IsActionBaseChange (fsT κ M) X' X₀' s
  sk : s ≫ k = 𝟙 _
  sV : s ≫ Hom.m τ.V = Hom.m τ₀.V ≫ e₀
namespace SquareZeroDeformation
variable {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} (D : SquareZeroDeformation L X) (w : W) (I : Ideal (TrivSqZeroExt κ M))
def KillsConstantKernel₂ : Prop := ∀ (A : Type) [CommRing A] [Algebra (TrivSqZeroExt κ M) A] [Algebra κ A]
  [IsScalarTower κ (TrivSqZeroExt κ M) A] (x : D.X'.X.P A) (x₀ : D.X₀'.X.P A), I ≤ RingHom.ker (algebraMap _ A) →
  x₀.1 = x.1 ≫ D.k → L.KernelAtPlace w D.τ₀.V A x₀ → Hom.app D.τ.V _ x = 0
def KillsTangentKernel : Prop := ∀ (A : Type) [CommRing A] [Algebra (TrivSqZeroExt κ M) A] [Algebra κ A]
  [IsScalarTower κ (TrivSqZeroExt κ M) A] (x : D.X'.X.P A) (x₁ : D.X₀'.X.P (DualNumber κ)) (ψ : DualNumber κ →ₐ[κ] A),
  I ≤ RingHom.ker (algebraMap _ A) → (P.map D.X₀'.X ψ x₁).1 = x.1 ≫ D.k → L.KernelAtPlace w D.τ₀.V _ x₁ → Hom.app D.τ.V _ x = 0
end SquareZeroDeformation
def CstBy {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} (c : Cl.Pic X.X.A) {X₁ X₂ : AbelianSchemeWithAction O (DualNumber κ) g} (e₁ : X₁.X.A ⟶ X.X.A)
    (e₂ : X₂.X.A ⟶ X.X.A) (θ : Hom X₁.X X₂.X) : Prop :=
  IsIso (Hom.m θ) ∧ IsOrderLinearHom X₁.i X₂.i θ ∧ Mult (Cl.pbc e₁ c) (Cl.pbc e₂ c) θ 1 ∧
  (∀ (X₀ : AbelianSchemeWithAction O κ g) (a : X₀.X.A ⟶ X₁.X.A), IsActionBaseChange (fsT κ κ) X₁ X₀ a → a ≫ Hom.m θ ≫ e₂ = a ≫ e₁) ∧
  ∀ (N : ℕ) (x : X.X.Pt (𝟙 _)) (x₁ : X₁.X.Pt (𝟙 _)) (x₂ : X₂.X.Pt (𝟙 _)), (N : κ) ≠ 0 → N • x = 0 →
    x₁.1 ≫ e₁ = (x₁.1 ≫ e₁ ≫ X.X.f) ≫ x.1 → x₂.1 ≫ e₂ = (x₂.1 ≫ e₂ ≫ X.X.f) ≫ x.1 → Hom.app θ _ x₁ = x₂
def Cst (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (c : Cl.Pic X.X.A) (l : M →ₗ[κ] κ) : Prop :=
  ∀ (X₁ X₂ : AbelianSchemeWithAction O (DualNumber κ) g) (e₁ : X₁.X.A ⟶ X.X.A) (e₂ : X₂.X.A ⟶ X.X.A), IsActionBaseChange (alT l) X X₁ e₁ →
    IsActionBaseChange (alT (0 : M →ₗ[κ] κ)) X X₂ e₂ → ∃ θ, CstBy c e₁ e₂ θ
structure Fam (L : SplitPlaceIdempotents O W) (t : ℕ) (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (c : Cl.Pic X.X.A) (ι : Type) : Type 1 where
  w : ι → W
  all : ∀ u, ∃ v, u = w v ∨ u = L.c (w v)
  J : ι → Finset ℕ
  C : ∀ v, IsogenyChainAtPlace L (w v) t X c (J v)
  E : PlaceEmbeddings L (TrivSqZeroExt κ M)
  fr : Nonempty (Frm E X) ∧ ∀ v, ∀ a ∈ J v, Nonempty (Frm E ((C v).y a).Y)
  rk : ∀ (X₀ : AbelianSchemeWithAction O κ g) e, IsActionBaseChange (fsT κ M) X X₀ e → L.HasHeightAndDimension X₀
  good : ∀ v, letI := (fsT κ M).toAlgebra; (C v).Good κ
def Fam.Cst {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} {c : Cl.Pic X.X.A} {ι : Type} (Φ : Fam L t X c ι) (l : M →ₗ[κ] κ) : Prop :=
  UnitaryVanishing.Cst X c l ∧ ∀ v, ∀ a ∈ Φ.J v, UnitaryVanishing.Cst ((Φ.C v).y a).Y ((Φ.C v).y a).c l
def linearFormKerIdeal (l : M →ₗ[κ] κ) : Ideal (TrivSqZeroExt κ M) := RingHom.ker (alT l)
end
def DeformationDataExists : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (M : Type) [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
  [Module.Finite κ M], (L.l : κ) = 0 →
  (∀ X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g, Nonempty (SquareZeroDeformation L X)) ∧
  ∀ (X Y : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (D : SquareZeroDeformation L X) (D' : SquareZeroDeformation L Y) (f : Hom X.X Y.X),
    ∃ (f₀ : Hom D.X₀.X D'.X₀.X) (f₀' : Hom D.X₀'.X D'.X₀'.X) (f' : Hom D.X'.X D'.X'.X), Hom.m f₀ ≫ D'.e₀ = D.e₀ ≫ Hom.m f ∧
      D.τ₀.Map D'.τ₀ f₀ f₀' ∧ D.τ.Map D'.τ f f' ∧ Hom.m f' ≫ D'.k = D.k ≫ Hom.m f₀'
def SmK : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (M : Type) [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
  [Module.Finite κ M], (L.l : κ) = 0 →
  ∀ (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (D : SquareZeroDeformation L X) (w : W) (I : Ideal (TrivSqZeroExt κ M)), L.HasHeightAndDimension D.X₀ →
  L.l ^ (Rank.r - 1) ≤ primaryTorsionPointCard L w D.X₀ κ → D.KillsTangentKernel w I → D.KillsConstantKernel₂ w I
def SmC : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (M : Type) [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
  [Module.Finite κ M], (L.l : κ) = 0 →
  ∀ (l : M →ₗ[κ] κ) (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (c : Cl.Pic X.X.A),
  (∀ (t : ℕ) (D : SquareZeroDeformation L X), ¬ L.l ∣ t → IsPol X c t → (∀ u, D.KillsConstantKernel₂ u (linearFormKerIdeal l) ∨ D.KillsConstantKernel₂ (L.c u) (linearFormKerIdeal l)) → Cst X c l) ∧
  (∀ (D : SquareZeroDeformation L X) u, Cst X c l → D.KillsConstantKernel₂ u (linearFormKerIdeal l)) ∧
  ∀ (Y : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (c' : Cl.Pic Y.X.A) (f : Hom X.X Y.X) (X₁ X₂ Y₁ Y₂ : AbelianSchemeWithAction O (DualNumber κ) g) e₁ e₂ e₁' e₂'
    (θ : Hom X₁.X X₂.X) (θ' : Hom Y₁.X Y₂.X) (f₁ : Hom X₁.X Y₁.X) (f₂ : Hom X₂.X Y₂.X), IsActionBaseChange (alT l) X X₁ e₁ →
    IsActionBaseChange (alT (0 : M →ₗ[κ] κ)) X X₂ e₂ → IsActionBaseChange (alT l) Y Y₁ e₁' → IsActionBaseChange (alT (0 : M →ₗ[κ] κ)) Y Y₂ e₂' → CstBy c e₁ e₂ θ →
    CstBy c' e₁' e₂' θ' → Hom.m f₁ ≫ e₁' = e₁ ≫ Hom.m f → Hom.m f₂ ≫ e₂' = e₂ ≫ Hom.m f → Hom.comp θ' f₁ = Hom.comp f₂ θ
def StepCorankLeOne : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], (L.l : κ) = 0 →
  ∀ (E : PlaceEmbeddings L κ) (w : W) (t : ℕ) (X : AbelianSchemeWithAction O κ g) (c : Cl.Pic X.X.A) (J : Finset ℕ) (C : IsogenyChainAtPlace L w t X c J) (a a' : ℕ) (b : O)
    (ρ : Hom (C.y a).Y.X (C.y a').Y.X) (F : Frm E (C.y a).Y) (F' : Frm E (C.y a').Y), ¬ L.l ∣ t → L.HasHeightAndDimension X → a ∈ J → a' ∈ J →
  L.IsUnitAtPlace w b → Hom.comp (C.y a').f (End.h (X.i b)) = Hom.comp ρ (C.y a).f → (a' = a + 1 ∨ ∃ I, C.WdP κ a I ∧ a' = a + 2) →
  Module.finrank κ (LinearMap.ker (F.mat F' w ρ).mulVecLin) ≤ 1 ∧
  (a' = a + 1 → C.StM κ a a' → ∀ (Y' : AbelianSchemeWithAction O κ g) (τ : L.FrobeniusTwistData₃ 1 (C.y a).Y Y') (Z' : AbelianSchemeWithAction O κ g) (τ' : L.FrobeniusTwistData₃ 1 (C.y a').Y Z')
    (ρ' : Hom Y'.X Z'.X) (G : Frm E Y') (G' : Frm E Z') (x : Fin Rank.r → κ), τ.Map τ' ρ ρ' → G.mat G' w ρ' *ᵥ x = 0 →
    G.mat F w τ.V *ᵥ x = 0 → x = 0)
def SmP : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (M : Type) [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
  [Module.Finite κ M], (L.l : κ) = 0 →
  ∀ (t : ℕ) (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (c : Cl.Pic X.X.A) (ι : Type) [Fintype ι] (Φ : Fam L t X c ι), ¬ L.l ∣ t →
  Rank.r ^ 2 * Fintype.card ι < Module.finrank κ M → ∃ l : M →ₗ[κ] κ, l ≠ 0 ∧ Φ.Cst l
def HasseZeroParameterDrop : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (M : Type) [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
  [Module.Finite κ M], (L.l : κ) = 0 →
  ∀ (t : ℕ) (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (c : Cl.Pic X.X.A) (ι : Type) [Fintype ι] (Φ : Fam L t X c ι) (v : ι) (i : ℕ)
    (I : Finset ℕ) (Y' : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (τ : L.FrobeniusTwistData₃ 1 ((Φ.C v).y i).Y Y'), ¬ L.l ∣ t →
  (letI := (fsT κ M).toAlgebra; (Φ.C v).WdP κ i I) → IsDifferentialDetAt Φ.E (Φ.w v) τ.V 0 →
  Rank.r ^ 2 * Fintype.card ι ≤ Module.finrank κ M → ∃ l : M →ₗ[κ] κ, l ≠ 0 ∧ Φ.Cst l
def SmE : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (M : Type) [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
  [Module.Finite κ M], (L.l : κ) = 0 →
  ∀ (t : ℕ) (X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g) (c : Cl.Pic X.X.A) (ι : Type) [Fintype ι] (Φ : Fam L t X c ι) (l : M →ₗ[κ] κ),
  ¬ L.l ∣ t → (∀ v, letI := (fsT κ M).toAlgebra; (Φ.C v).HasMultiplicativeSteps κ (Finset.range Rank.r)) → Cst X c l → Φ.Cst l
def HasseW : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (w : W),
  (∀ (T : Type) [CommRing T] [IsNoetherianRing T] (E : PlaceEmbeddings L T) (X : AbelianSchemeWithAction O T g), (L.l : T) = 0 → Nonempty (Frm E X) →
    ∃ h : T, ∀ (T' : Type) [CommRing T'] [IsNoetherianRing T'] (σ : T →+* T') (Y Y' : AbelianSchemeWithAction O T' g) (a : Y.X.A ⟶ X.X.A)
      (τ : L.FrobeniusTwistData₃ 1 Y Y'), IsActionBaseChange σ X Y a → IsDifferentialDetAt (E.map σ) w τ.V (σ h)) ∧
  ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (E : PlaceEmbeddings L κ) (Y Y' : AbelianSchemeWithAction O κ g) (τ : L.FrobeniusTwistData₃ 1 Y Y') (h : κ), (L.l : κ) = 0 →
    L.HasHeightAndDimension Y → IsDifferentialDetAt E w τ.V h → (h ≠ 0 ↔ L.IsOrdinaryAtPlace₂ w Y)
end UnitaryVanishing
end
end
section
open CategoryTheory
noncomputable section
namespace UnitaryVanishing
namespace InversePointMap
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS
variable {R : Type} [CommRing R] {g g' : ℕ} {X : AbS R g} {Y : AbS R g'}

theorem app_inj (θ : Hom X Y) [IsIso (Hom.m θ)] {T : SmallScheme₄} (t : T ⟶ Sp R) {a b : X.Pt t}
    (h : Hom.app θ t a = Hom.app θ t b) : a = b := by
  apply Subtype.ext
  have := congrArg Subtype.val h
  simp only [Hom.app_val] at this
  exact (cancel_mono _).1 this

def invPt (θ : Hom X Y) [IsIso (Hom.m θ)] : X.Pt Y.f :=
  ⟨inv (Hom.m θ), by rw [← Hom.over θ, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]⟩

theorem app_invPt (θ : Hom X Y) [IsIso (Hom.m θ)] {T : SmallScheme₄} {t : T ⟶ Sp R} (z : Y.Pt t) :
    Hom.app θ t (Pt.res X z.1 z.2 (invPt θ)) = z := by
  apply Subtype.ext
  simp only [Hom.app_val, Pt.res_val]
  show (z.1 ≫ inv (Hom.m θ)) ≫ Hom.m θ = z.1
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

def inverseHom (θ : Hom X Y) [IsIso (Hom.m θ)] : Hom Y X :=
  ⟨invPt θ, fun t x y => app_inj θ t (by rw [map_add, app_invPt, app_invPt, app_invPt])⟩

theorem comp_inverseHom (θ : Hom X Y) [IsIso (Hom.m θ)] : Hom.comp θ (inverseHom θ) = Hom.id Y := by
  apply Hom.ext'
  show inv (Hom.m θ) ≫ Hom.m θ = 𝟙 _
  exact IsIso.inv_hom_id _

theorem inverseHom_comp (θ : Hom X Y) [IsIso (Hom.m θ)] : Hom.comp (inverseHom θ) θ = Hom.id X := by
  apply Hom.ext'
  show Hom.m θ ≫ inv (Hom.m θ) = 𝟙 _
  exact IsIso.hom_inv_id _

theorem linear_inverseHom {O : Type} [Ring O] {i : O →+* End X} {i' : O →+* End Y} (θ : Hom X Y) [IsIso (Hom.m θ)]
    (h : IsOrderLinearHom i i' θ) : IsOrderLinearHom i' i (inverseHom θ) := by
  intro b
  apply Hom.ext'
  have h2 := congrArg Hom.m (h b)
  simp only [Hom.comp_m] at h2 ⊢
  show Hom.m (End.h (i' b)) ≫ inv (Hom.m θ) = inv (Hom.m θ) ≫ Hom.m (End.h (i b))
  rw [IsIso.comp_inv_eq, Category.assoc, h2, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]

end InversePointMap
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry IsLocalRing TensorProduct
noncomputable section
namespace UnitaryVanishing
namespace AugmentationQuotient
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS UnitaryVanishing.IdentityChartExistence

section Sq
variable {T : Type} [CommRing T] {A : Type} [CommRing A] [Algebra T A] (ε : A →ₐ[T] T)

abbrev AugmentationSquareQuotient : Type := A ⧸ (RingHom.ker ε) ^ 2
abbrev AugmentationConormalIdeal : Ideal (AugmentationSquareQuotient ε) := (RingHom.ker ε).map (Ideal.Quotient.mk ((RingHom.ker ε) ^ 2))

theorem Je_mul_self_eq_bot : AugmentationConormalIdeal ε * AugmentationConormalIdeal ε = ⊥ := by
  rw [← Ideal.map_mul, ← pow_two, Ideal.map_quotient_self]

abbrev ConormalFreeCover : Type := AugmentationConormalIdeal ε →₀ T
abbrev FreeCoverSquareZeroExt : Type := TrivSqZeroExt T (ConormalFreeCover ε)

def gF : ConormalFreeCover ε →ₗ[T] AugmentationSquareQuotient ε := ((AugmentationConormalIdeal ε).subtype.restrictScalars T).comp (Finsupp.linearCombination T (fun j : AugmentationConormalIdeal ε => j))

theorem gF_mem_Je (f : ConormalFreeCover ε) : gF ε f ∈ AugmentationConormalIdeal ε := (Finsupp.linearCombination T (fun j : AugmentationConormalIdeal ε => j) f).2

def uB : FreeCoverSquareZeroExt ε →ₐ[T] AugmentationSquareQuotient ε :=
  TrivSqZeroExt.lift (Algebra.ofId T (AugmentationSquareQuotient ε)) (gF ε)
    (fun x y => by
      have h := Ideal.mul_mem_mul (gF_mem_Je ε x) (gF_mem_Je ε y)
      rw [Je_mul_self_eq_bot] at h
      exact Ideal.mem_bot.mp h)
    (fun r x => by rw [map_smul, Algebra.ofId_apply, Algebra.smul_def])
    (fun r x => by rw [op_smul_eq_smul, map_smul, Algebra.ofId_apply, Algebra.smul_def, mul_comm])

abbrev FreeCoverSquareZeroIdeal : Ideal (FreeCoverSquareZeroExt ε) := RingHom.ker (TrivSqZeroExt.fstHom T T (ConormalFreeCover ε))

theorem inr_snd_eq_of_mem_freeCoverIdeal (z : FreeCoverSquareZeroExt ε) (hz : z ∈ FreeCoverSquareZeroIdeal ε) : TrivSqZeroExt.inr z.snd = z := by
  have h := TrivSqZeroExt.inl_fst_add_inr_snd_eq z
  have h0 : z.fst = 0 := hz
  rw [h0, TrivSqZeroExt.inl_zero, zero_add] at h
  exact h

theorem JF_mul_self_eq_bot : FreeCoverSquareZeroIdeal ε * FreeCoverSquareZeroIdeal ε = ⊥ := by
  refine eq_bot_iff.mpr (Ideal.mul_le.mpr fun a ha b hb => ?_)
  rw [Ideal.mem_bot, ← inr_snd_eq_of_mem_freeCoverIdeal ε a ha, ← inr_snd_eq_of_mem_freeCoverIdeal ε b hb, TrivSqZeroExt.inr_mul_inr]

theorem uB_mem_augmentationConormalIdeal (z : FreeCoverSquareZeroExt ε) (hz : z ∈ FreeCoverSquareZeroIdeal ε) : uB ε z ∈ AugmentationConormalIdeal ε := by
  rw [← inr_snd_eq_of_mem_freeCoverIdeal ε z hz, uB, TrivSqZeroExt.lift_apply_inr]
  exact gF_mem_Je ε _

def uJ : FreeCoverSquareZeroIdeal ε →ₗ[T] AugmentationConormalIdeal ε where
  toFun z := ⟨uB ε z, uB_mem_augmentationConormalIdeal ε z z.2⟩
  map_add' a b := Subtype.ext (map_add (uB ε) (a : FreeCoverSquareZeroExt ε) (b : FreeCoverSquareZeroExt ε))
  map_smul' r a := Subtype.ext (by
    show uB ε (r • (a : FreeCoverSquareZeroExt ε)) = r • uB ε a
    exact map_smul (uB ε) r (a : FreeCoverSquareZeroExt ε))

theorem uJ_surjective : Function.Surjective (uJ ε) := by
  intro j
  have hm : (TrivSqZeroExt.inr (Finsupp.single j 1) : FreeCoverSquareZeroExt ε) ∈ FreeCoverSquareZeroIdeal ε := by
    show (TrivSqZeroExt.inr (Finsupp.single j (1 : T)) : FreeCoverSquareZeroExt ε).fst = 0
    rfl
  refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
  show uB ε (TrivSqZeroExt.inr (Finsupp.single j 1)) = j
  rw [uB, TrivSqZeroExt.lift_apply_inr, gF, LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul]
  rfl

end Sq

end AugmentationQuotient
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry IsLocalRing TensorProduct
noncomputable section
namespace UnitaryVanishing
namespace TorsionNearIdentity
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS UnitaryVanishing.IdentityChartExistence UnitaryVanishing.AugmentationQuotient

variable {T : Type} [CommRing T] {g : ℕ} (Y : AbS T g)

theorem pmap_comp {A B C : Type} [CommRing A] [Algebra T A] [CommRing B] [Algebra T B] [CommRing C]
    [Algebra T C] (f : A →ₐ[T] B) (f' : B →ₐ[T] C) (x : Y.P A) :
    P.map Y f' (P.map Y f x) = P.map Y (f'.comp f) x :=
  Subtype.ext (by
    show spm f'.toRingHom ≫ spm f.toRingHom ≫ x.1 = spm (f'.comp f).toRingHom ≫ x.1
    rw [← Category.assoc, ← UnitaryVanishing.LocalRingAtOrigin.specMap_comp₇]; rfl)

variable {A : Type} [CommRing A] [Algebra T A] (ε : A →ₐ[T] T)

theorem y0_van (x : Y.P A) (hε : P.map Y ε x = 0) :
    P.map Y (Ideal.Quotient.mkₐ T (AugmentationConormalIdeal ε)) (P.map Y (Ideal.Quotient.mkₐ T _) x) = 0 := by
  have e : (Ideal.Quotient.mkₐ T (AugmentationConormalIdeal ε)).comp (Ideal.Quotient.mkₐ T ((RingHom.ker ε) ^ 2)) =
      (Algebra.ofId T _).comp ε := by
    refine AlgHom.ext fun a => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Algebra.ofId_apply, IsScalarTower.algebraMap_apply T (AugmentationSquareQuotient ε),
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq,
      IsScalarTower.algebraMap_apply T A (AugmentationSquareQuotient ε), Ideal.Quotient.algebraMap_eq, ← map_sub]
    refine Ideal.mem_map_of_mem _ ?_
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  rw [pmap_comp, e, ← pmap_comp, hε, map_zero]


theorem nat_u (d : Y.Lie) (t' : FreeCoverSquareZeroIdeal ε ⊗[T] d.V) :
    P.map Y (uB ε) (d.τ (FreeCoverSquareZeroExt ε) (FreeCoverSquareZeroIdeal ε) (JF_mul_self_eq_bot ε) t') =
      d.τ (AugmentationSquareQuotient ε) (AugmentationConormalIdeal ε) (Je_mul_self_eq_bot ε) ((uJ ε).rTensor d.V t') := by
  induction t' using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | tmul a v =>
    rw [LinearMap.rTensor_tmul]
    exact d.nat _ _ (uB ε) _ _ _ _ a (uJ ε a) v rfl
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

theorem JF_le_of_isMaximal (M : Ideal (FreeCoverSquareZeroExt ε)) (hM : M.IsMaximal) : FreeCoverSquareZeroIdeal ε ≤ M := by
  intro z hz
  have h : z * z ∈ M := by
    have h2 := Ideal.mul_mem_mul hz hz
    rw [JF_mul_self_eq_bot, Ideal.mem_bot] at h2
    rw [h2]; exact M.zero_mem
  exact hM.isPrime.mem_or_mem h |>.elim id id

theorem fst_van (d : Y.Lie) (t' : FreeCoverSquareZeroIdeal ε ⊗[T] d.V) :
    P.map Y (TrivSqZeroExt.fstHom T T (ConormalFreeCover ε)) (d.τ (FreeCoverSquareZeroExt ε) (FreeCoverSquareZeroIdeal ε) (JF_mul_self_eq_bot ε) t') = 0 := by
  have e : TrivSqZeroExt.fstHom T T (ConormalFreeCover ε) =
      (@Ideal.Quotient.liftₐ T (FreeCoverSquareZeroExt ε) T _ CommRing.toRing _ _ _ (FreeCoverSquareZeroIdeal ε) _ (TrivSqZeroExt.fstHom T T (ConormalFreeCover ε)) (fun a ha => RingHom.mem_ker.mp ha)).comp
        (@Ideal.Quotient.mkₐ T (FreeCoverSquareZeroExt ε) _ CommRing.toRing _ (FreeCoverSquareZeroIdeal ε) _) := AlgHom.ext fun _ => rfl
  have h1 := pmap_comp (B := FreeCoverSquareZeroExt ε ⧸ FreeCoverSquareZeroIdeal ε) (C := T) Y (@Ideal.Quotient.mkₐ T (FreeCoverSquareZeroExt ε) _ CommRing.toRing _ (FreeCoverSquareZeroIdeal ε) _)
    (@Ideal.Quotient.liftₐ T (FreeCoverSquareZeroExt ε) T _ CommRing.toRing _ _ _ (FreeCoverSquareZeroIdeal ε) _ (TrivSqZeroExt.fstHom T T (ConormalFreeCover ε)) (fun a ha => RingHom.mem_ker.mp ha))
    (d.τ (FreeCoverSquareZeroExt ε) (FreeCoverSquareZeroIdeal ε) (JF_mul_self_eq_bot ε) t')
  rw [(d.range _ _ _ _).mp ⟨t', rfl⟩, map_zero] at h1
  rw [e]; exact h1.symm

theorem near_y [IsLocalRing T] (d : Y.Lie) (t' : FreeCoverSquareZeroIdeal ε ⊗[T] d.V) :
    ClosedPointsOverOrigin Y (d.τ (FreeCoverSquareZeroExt ε) (FreeCoverSquareZeroIdeal ε) (JF_mul_self_eq_bot ε) t') := by
  intro M hM
  have hker := JF_le_of_isMaximal ε M hM
  set φ : FreeCoverSquareZeroExt ε →+* T := (TrivSqZeroExt.fstHom T T (ConormalFreeCover ε)).toRingHom
  have hs : Function.Surjective φ := fun t => ⟨TrivSqZeroExt.inl t, rfl⟩
  have hM' : (M.map φ).IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le hs hker
  have e1 : Ideal.comap φ (M.map φ) = M := by
    rw [Ideal.comap_map_of_surjective φ hs, ← RingHom.ker_eq_comap_bot, sup_eq_left]; exact hker
  have e2 : φ.comp (algebraMap T (FreeCoverSquareZeroExt ε)) = RingHom.id T := RingHom.ext fun t => rfl
  constructor
  · rw [← e1, Ideal.comap_comap, e2, Ideal.comap_id, IsLocalRing.eq_maximalIdeal hM']
  · have e : @Ideal.Quotient.mkₐ T (FreeCoverSquareZeroExt ε) _ CommRing.toRing _ M _ = (@Ideal.Quotient.factorₐ T (FreeCoverSquareZeroExt ε) _ CommRing.toRing _ (FreeCoverSquareZeroIdeal ε) M _ _ hker).comp (@Ideal.Quotient.mkₐ T (FreeCoverSquareZeroExt ε) _ CommRing.toRing _ (FreeCoverSquareZeroIdeal ε) _) :=
      AlgHom.ext fun _ => rfl
    have h1 := pmap_comp (B := FreeCoverSquareZeroExt ε ⧸ FreeCoverSquareZeroIdeal ε) (C := FreeCoverSquareZeroExt ε ⧸ M) Y (@Ideal.Quotient.mkₐ T (FreeCoverSquareZeroExt ε) _ CommRing.toRing _ (FreeCoverSquareZeroIdeal ε) _) (@Ideal.Quotient.factorₐ T (FreeCoverSquareZeroExt ε) _ CommRing.toRing _ (FreeCoverSquareZeroIdeal ε) M _ _ hker)
      (d.τ (FreeCoverSquareZeroExt ε) (FreeCoverSquareZeroIdeal ε) (JF_mul_self_eq_bot ε) t')
    rw [(d.range _ _ _ _).mp ⟨t', rfl⟩, map_zero] at h1
    rw [e]; exact h1.symm

theorem torsCore [IsDomain T] [IsLocalRing T] (x : Y.P A)
    (hmono : ∀ (D : Type) [CommRing D] [Algebra T D] (h h' : A →ₐ[T] D), P.map Y h x = P.map Y h' x → h = h')
    (hfac : ∀ (D : Type) [CommRing D] [Algebra T D] (y : Y.P D), ClosedPointsOverOrigin Y y → ∃ h : A →ₐ[T] D, P.map Y h x = y)
    (hε : P.map Y ε x = 0) (n : ℕ) (hn : (n : T) ≠ 0) :
    ∀ u ∈ RingHom.ker ε, (n : A) * u ∈ RingHom.ker ε ^ 2 → u ∈ RingHom.ker ε ^ 2 := by
  intro u hu hnu
  obtain ⟨⟨d⟩, -⟩ := UnitaryShimuraModels.lieEx_holds T g Y
  obtain ⟨t, ht⟩ := (d.range (AugmentationSquareQuotient ε) (AugmentationConormalIdeal ε) (Je_mul_self_eq_bot ε) _).mpr (y0_van Y ε x hε)
  obtain ⟨t', ht'⟩ := LinearMap.rTensor_surjective d.V (uJ_surjective ε) t
  obtain ⟨h, hh⟩ := hfac (FreeCoverSquareZeroExt ε) _ (near_y Y ε d t')
  have h1 : (uB ε).comp h = Ideal.Quotient.mkₐ T ((RingHom.ker ε) ^ 2) := by
    apply hmono
    rw [← pmap_comp, hh, nat_u, ht', ht]
  have h2 : (TrivSqZeroExt.fstHom T T (ConormalFreeCover ε)).comp h = ε := by
    apply hmono
    rw [← pmap_comp, hh, hε]; exact fst_van Y ε d t'
  have hfst : ∀ a ∈ RingHom.ker ε, h a ∈ FreeCoverSquareZeroIdeal ε := fun a ha => by
    show (TrivSqZeroExt.fstHom T T (ConormalFreeCover ε)) (h a) = 0
    rw [← AlgHom.comp_apply, h2]; exact ha
  have hI2 : ∀ a ∈ RingHom.ker ε ^ 2, h a = 0 := by
    intro a ha
    rw [pow_two] at ha
    refine Submodule.mul_induction_on ha (fun b hb c hc => ?_) (fun b c hb hc => ?_)
    · rw [map_mul, ← inr_snd_eq_of_mem_freeCoverIdeal ε _ (hfst b hb), ← inr_snd_eq_of_mem_freeCoverIdeal ε _ (hfst c hc), TrivSqZeroExt.inr_mul_inr]
    · rw [map_add, hb, hc, add_zero]
  have hz : h u = 0 := by
    have e := hI2 _ hnu
    rw [map_mul, map_natCast] at e
    have e2 := congrArg TrivSqZeroExt.snd e
    rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_natCast, TrivSqZeroExt.fst_natCast, smul_zero, add_zero,
      TrivSqZeroExt.snd_zero] at e2
    have e3 : (h u).snd = 0 := (smul_eq_zero.mp e2).resolve_left hn
    rw [← inr_snd_eq_of_mem_freeCoverIdeal ε _ (hfst u hu), e3, TrivSqZeroExt.inr_zero]
  have e := congrArg (· u) h1
  simp only [AlgHom.comp_apply, hz, map_zero] at e
  exact (Ideal.Quotient.eq_zero_iff_mem.mp e.symm)

end TorsionNearIdentity
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
namespace IdentityChart
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
variable {T : Type} [CommRing T] {g : ℕ}

def Near [IsLocalRing T] (Y : AbS T g) {D : Type} [CommRing D] [Algebra T D] (y : Y.P D) : Prop :=
  ∀ M : Ideal D, M.IsMaximal → maximalIdeal T ≤ Ideal.comap (algebraMap T D) M ∧
    P.map Y (Ideal.Quotient.mkₐ T M) y = 0

structure Chart [IsLocalRing T] (Y : AbS T g) {A : Type} [CommRing A] [Algebra T A] (x : Y.P A) : Prop where
  mono : ∀ (D : Type) [CommRing D] [Algebra T D] (h h' : A →ₐ[T] D), P.map Y h x = P.map Y h' x → h = h'
  fac : ∀ (D : Type) [CommRing D] [Algebra T D] (y : Y.P D), Near Y y → ∃ h : A →ₐ[T] D, P.map Y h x = y
  near : Near Y x

theorem geoEx [IsLocalRing T] [IsNoetherianRing T] (Y : AbS T g) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra T A) (x : Y.P A), Chart Y x := by
  obtain ⟨A, i1, i2, x, h1, h2, h3⟩ := UnitaryVanishing.IdentityChartExistence.chartEx Y
  exact ⟨A, i1, i2, x, ⟨h1, h2, h3⟩⟩

theorem torsFree [IsDomain T] [IsLocalRing T] [IsNoetherianRing T] (Y : AbS T g) {A : Type} [CommRing A]
    [Algebra T A] (x : Y.P A) (hc : Chart Y x) (ε : A →ₐ[T] T) (hε : P.map Y ε x = 0) (n : ℕ) (hn : (n : T) ≠ 0) :
    ∀ u ∈ RingHom.ker ε, (n : A) * u ∈ RingHom.ker ε ^ 2 → u ∈ RingHom.ker ε ^ 2 :=
  UnitaryVanishing.TorsionNearIdentity.torsCore Y ε x hc.mono hc.fac hε n hn

theorem near_app [IsLocalRing T] (Y : AbS T g) {D : Type} [CommRing D] [Algebra T D] (y : Y.P D) (hy : Near Y y)
    (φ : Hom Y Y) : Near Y (Hom.app φ _ y) := fun M hM =>
  ⟨(hy M hM).1, by rw [← UnitaryShimuraModels.Lie.app_map, (hy M hM).2, map_zero]⟩

theorem near_smul [IsLocalRing T] (Y : AbS T g) {D : Type} [CommRing D] [Algebra T D] (y : Y.P D) (hy : Near Y y)
    (n : ℕ) : Near Y (n • y) := fun M hM =>
  ⟨(hy M hM).1, by rw [map_nsmul, (hy M hM).2, smul_zero]⟩

theorem near_zero [IsLocalRing T] (Y : AbS T g) : Near Y (0 : Y.P T) := fun M hM =>
  ⟨by rw [IsLocalRing.eq_maximalIdeal hM]; exact le_of_eq (by rfl), by rw [map_zero]⟩

end IdentityChart
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace FrobeniusAnnihilation

theorem injPts {T : Type} [CommRing T] {g : ℕ} (Y : AbS T g) {D D' : Type} [CommRing D] [Algebra T D] [CommRing D']
    [Algebra T D'] (u : D →ₐ[T] D') (hu : Function.Injective u) : Function.Injective (P.map Y u) := by
  intro y y' h
  have hv : spm u.toRingHom ≫ y.1 = spm u.toRingHom ≫ y'.1 := congrArg Subtype.val h
  have := Y.bundle.proper
  have : Y.A.IsSeparated := ⟨by rw [← terminal.comp_from Y.f]; infer_instance⟩
  have hk : (equalizer.ι y.1 y'.1).ker = ⊥ := by
    refine le_bot_iff.mp ((Scheme.Hom.le_ker_comp (equalizer.lift (spm u.toRingHom) hv) _).trans ?_)
    rw [equalizer.lift_ι, Scheme.ker_of_isAffine]
    have hi : Function.Injective (spm u.toRingHom).appTop.hom := by
      have e := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom u.toRingHom)
      have : (spm u.toRingHom).appTop = (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom u.toRingHom ≫
          (Scheme.ΓSpecIso _).inv := by
        rw [← Category.assoc, ← e, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [this]
      simp only [CommRingCat.hom_comp, RingHom.coe_comp]
      exact (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.symm.injective.comp
        (hu.comp (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.injective)
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hi]
    exact le_of_eq (map_bot Scheme.IdealSheafData.equivOfIsAffine.symm)
  have : IsIso (equalizer.ι y.1 y'.1) := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hk
  exact Subtype.ext ((cancel_epi (equalizer.ι y.1 y'.1)).mp (equalizer.condition _ _))

theorem zero_val {R : Type} [CommRing R] {g : ℕ} (X : AbS R g) {S : SmallScheme₄} {s s' : S ⟶ Sp R} (h : s = s') :
    (0 : X.Pt s).1 = (0 : X.Pt s').1 := by subst h; rfl

theorem nsmul_app {R : Type} [CommRing R] {g : ℕ} {X Y : AbS R g} (φ : Hom X Y) (n : ℕ) {S : SmallScheme₄} (t : S ⟶ Sp R)
    (x : X.Pt t) : Hom.app (n • φ) t x = n • Hom.app φ t x := by
  show Pt.res Y x.1 x.2 (n • φ).1 = n • Pt.res Y x.1 x.2 φ.1
  rw [AddSubgroup.coe_nsmul, map_nsmul]

theorem id_app {R : Type} [CommRing R] {g : ℕ} (X : AbS R g) {S : SmallScheme₄} (t : S ⟶ Sp R) (x : X.Pt t) :
    Hom.app (Hom.id X) t x = x := Subtype.ext (Category.comp_id _)

theorem specMap_comp_specMap₁₆ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    spm g ≫ spm f = spm (g.comp f) := by
  rw [← Spec.map_comp]; rfl

theorem frobKill {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents O W) {g : ℕ} {T : Type}
    [CommRing T] (Y Z : AbelianSchemeWithAction O T g) (ρ : Hom Y.X Z.X) (Y₀ Z₀ Z₀' : AbelianSchemeWithAction O (T ⧸ Ideal.span {(L.l : T)}) g)
    (a : Y₀.X.A ⟶ Y.X.A) (b : Z₀.X.A ⟶ Z.X.A) (ρ₀ : Hom Y₀.X Z₀.X) (τ : L.FrobeniusTwistData₃ 1 Z₀ Z₀')
    (oY : IsActionBaseChange (Ideal.Quotient.mk _) Y Y₀ a) (oZ : IsActionBaseChange (Ideal.Quotient.mk _) Z Z₀ b) (hm : Hom.m ρ₀ ≫ b = a ≫ Hom.m ρ)
    (β : O) (ν : Hom Z₀'.X Y₀.X) (hν : Hom.comp (L.mul Y₀ 1) (End.h (Y₀.i β)) = Hom.comp ν (Hom.comp τ.F ρ₀))
    (D : Type) [CommRing D] [Algebra T D] (hD : (L.l : D) = 0) (y : Y.X.P D) (N : Ideal D)
    (hN : ∀ f ∈ N, f ^ L.l = 0) (hy : P.map Z.X (Ideal.Quotient.mkₐ T N) (Hom.app ρ _ y) = 0) :
    L.l • orderActionOnPoints Y.i β y = 0 := by
  rcases subsingleton_or_nontrivial D with hD1 | hD1
  · have : IsEmpty (Sp D) := inferInstanceAs (IsEmpty (PrimeSpectrum D))
    exact Subtype.ext (IsInitial.hom_ext isInitialOfIsEmpty _ _)
  have hker : ∀ c ∈ Ideal.span {(L.l : T)}, algebraMap T D c = 0 := by
    intro c hc
    obtain ⟨e, rfl⟩ := Ideal.mem_span_singleton'.mp hc
    rw [map_mul, map_natCast, hD, mul_zero]
  let φD : T ⧸ Ideal.span {(L.l : T)} →+* D := Ideal.Quotient.lift _ (algebraMap T D) hker
  letI : Algebra (T ⧸ Ideal.span {(L.l : T)}) D := φD.toAlgebra
  let t₀ : Sp D ⟶ Sp (T ⧸ Ideal.span {(L.l : T)}) := spm φD
  have ht : t₀ ≫ spm (Ideal.Quotient.mk _) = spm (algebraMap T D) := by
    rw [specMap_comp_specMap₁₆]; rfl
  let y₀ : Y₀.X.Pt t₀ := ⟨oY.bc.pb.lift y.1 t₀ (y.2.trans ht.symm), oY.bc.pb.lift_snd _ _ _⟩
  have hy0 : y₀.1 ≫ a = y.1 := oY.bc.pb.lift_fst _ _ _
  let z₀ : Z₀.X.Pt t₀ := Hom.app ρ₀ t₀ y₀
  let qN : Sp (D ⧸ N) ⟶ Sp D := spm (Ideal.Quotient.mk N)
  have hz : Pt.res Z₀.X qN rfl z₀ = 0 := by
    apply UnitaryAlgebraSetting.pt_ext oZ.bc
    have h1 := congrArg Subtype.val hy
    have z0 : (0 : Z₀.X.Pt (qN ≫ t₀)).1 ≫ b = (0 : Z.X.Pt ((qN ≫ t₀) ≫ spm (Ideal.Quotient.mk _))).1 :=
      congrArg Subtype.val (map_zero (UnitaryAlgebraSetting.toB oZ.bc (qN ≫ t₀)))
    have hs : (qN ≫ t₀) ≫ spm (Ideal.Quotient.mk _) = spm (algebraMap T (D ⧸ N)) := by
      rw [Category.assoc, ht, specMap_comp_specMap₁₆]
    rw [z0, zero_val Z.X hs, ← h1]
    show (qN ≫ (y₀.1 ≫ Hom.m ρ₀)) ≫ b = spm (Ideal.Quotient.mkₐ T N).toRingHom ≫ (y.1 ≫ Hom.m ρ)
    rw [Category.assoc, Category.assoc, hm, ← Category.assoc y₀.1, hy0]; rfl
  have Fz : Hom.app τ.F t₀ z₀ = 0 := by
    have : CharP D L.l := (CharP.charP_iff_prime_eq_zero L.prime).mpr hD
    have : Fact L.l.Prime := ⟨L.prime⟩
    let s : D ⧸ N →+* D := Ideal.Quotient.lift N (frobenius D L.l) (fun f hf => by rw [frobenius_def]; exact hN f hf)
    have hsc : s.comp (Ideal.Quotient.mk N) = frobenius D L.l := Ideal.Quotient.lift_comp_mk _ _ _
    have hF := τ.frob D (frobenius D L.l) z₀ (fun c => by rw [frobenius_def, pow_one])
    apply UnitaryAlgebraSetting.pt_ext τ.bc
    rw [hF]
    have z1 : (0 : Z₀'.X.Pt t₀).1 ≫ τ.gA = (0 : Z₀.X.Pt (t₀ ≫ spm τ.σ)).1 :=
      congrArg Subtype.val (map_zero (UnitaryAlgebraSetting.toB τ.bc t₀))
    have z2 : spm s ≫ (0 : Z₀.X.Pt (qN ≫ t₀)).1 = (0 : Z₀.X.Pt (spm s ≫ qN ≫ t₀)).1 :=
      congrArg Subtype.val (map_zero (Pt.res Z₀.X (spm s) rfl))
    have hst : spm s ≫ qN ≫ t₀ = t₀ ≫ spm τ.σ := by
      have hr : (frobenius D L.l).comp φD = φD.comp τ.σ := RingHom.ext fun c => by
        rw [RingHom.comp_apply, RingHom.comp_apply, τ.hσ, pow_one, map_pow, frobenius_def]
      rw [specMap_comp_specMap₁₆, specMap_comp_specMap₁₆, specMap_comp_specMap₁₆, ← RingHom.comp_assoc, hsc]
      exact congrArg (fun f => spm f) hr
    rw [z1, ← zero_val Z₀.X hst, ← z2, ← congrArg Subtype.val hz]
    show spm (frobenius D L.l) ≫ z₀.1 = spm s ≫ (qN ≫ z₀.1)
    rw [← Category.assoc, specMap_comp_specMap₁₆, hsc]
  have K : L.l • orderActionOnPoints Y₀.i β y₀ = 0 := by
    have e : L.l • orderActionOnPoints Y₀.i β y₀ = Hom.app (Hom.comp (L.mul Y₀ 1) (End.h (Y₀.i β))) t₀ y₀ := by
      rw [Hom.comp_app]
      show _ = Hom.app (L.l ^ 1 • Hom.id Y₀.X) t₀ _
      rw [nsmul_app, id_app, pow_one]
    rw [e, hν, Hom.comp_app, Hom.comp_app]
    change Hom.app ν t₀ (Hom.app τ.F t₀ z₀) = 0
    rw [Fz, map_zero]
  let G : Y₀.X.Pt t₀ →+ Y.X.P D :=
    (Pt.res Y.X (𝟙 _) (by rw [Category.id_comp, ht])).comp (UnitaryAlgebraSetting.toB oY.bc t₀)
  have hG : G y₀ = y := Subtype.ext (by
    show 𝟙 _ ≫ (y₀.1 ≫ a) = y.1
    rw [Category.id_comp, hy0])
  have hGl : ∀ z, orderActionOnPoints Y.i β (G z) = G (orderActionOnPoints Y₀.i β z) := fun z => Subtype.ext (by
    show (𝟙 _ ≫ (z.1 ≫ a)) ≫ Hom.m (End.h (Y.i β)) = 𝟙 _ ≫ ((z.1 ≫ Hom.m (End.h (Y₀.i β))) ≫ a)
    rw [Category.id_comp, Category.id_comp, Category.assoc, Category.assoc, oY.lin])
  rw [← hG, hGl, ← map_nsmul, K, map_zero]

end FrobeniusAnnihilation
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
namespace LieMultiplicationStep
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IdentityChart
variable {T : Type} [CommRing T] {g : ℕ}

theorem lie_mul (Y : AbS T g) (d : Y.Lie) {D : Type} [CommRing D] [Algebra T D] (N : Ideal D) (hN : N * N = ⊥)
    (u : D →ₐ[T] D) (n : ℕ) (hu : ∀ a ∈ N, u a = n • a) (z : Y.P D)
    (hz : P.map Y (Ideal.Quotient.mkₐ T N) z = 0) : P.map Y u z = n • z := by
  obtain ⟨t, rfl⟩ := AddMonoidHom.mem_range.mp ((d.range D N hN z).mpr hz)
  clear hz
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, smul_zero]
  | tmul a v =>
    have hua : u a ∈ N := by rw [hu a a.2]; exact N.smul_of_tower_mem n a.2
    rw [d.nat D D u N N hN hN a ⟨u a, hua⟩ v rfl]
    have e : (⟨u a, hua⟩ : N) = n • a := Subtype.ext (by simp [hu a a.2])
    rw [e, ← TensorProduct.smul_tmul', map_nsmul]
  | add x y hx hy => rw [map_add, map_add, smul_add]; exact congrArg₂ (· + ·) hx hy

def mulN {A : Type} [CommRing A] [Algebra T A] (ε : A →ₐ[T] T) (n : ℕ) :
    (A ⧸ RingHom.ker ε ^ 2) →ₐ[T] (A ⧸ RingHom.ker ε ^ 2) :=
  let q := Ideal.Quotient.mkₐ T (RingHom.ker ε ^ 2)
  let ι := Algebra.linearMap T A
  let f : A →ₗ[T] (A ⧸ RingHom.ker ε ^ 2) := q.toLinearMap ∘ₗ ι ∘ₗ ε.toLinearMap +
    n • (q.toLinearMap ∘ₗ (LinearMap.id - ι ∘ₗ ε.toLinearMap))
  have key : ∀ x y : A, q (x - algebraMap T A (ε x)) * q (y - algebraMap T A (ε y)) = 0 := fun x y => by
    rw [← map_mul]
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
    rw [pow_two]
    refine Ideal.mul_mem_mul ?_ ?_ <;> rw [RingHom.mem_ker, map_sub, AlgHom.commutes] <;> simp
  have hf : ∀ x, f x = q (algebraMap T A (ε x)) + (n : A ⧸ RingHom.ker ε ^ 2) * (q x - q (algebraMap T A (ε x))) := by
    intro x
    simp only [f, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, AlgHom.toLinearMap_apply, map_sub, nsmul_eq_mul]
    rfl
  let g : A →ₐ[T] (A ⧸ RingHom.ker ε ^ 2) := AlgHom.ofLinearMap f (by rw [hf]; simp) (fun x y => by
    rw [hf, hf, hf, map_mul ε, map_mul, map_mul, map_mul]
    have k := key x y
    rw [map_sub, map_sub] at k
    linear_combination ((n : A ⧸ RingHom.ker ε ^ 2) - (n : A ⧸ RingHom.ker ε ^ 2) ^ 2) * k)
  Ideal.Quotient.liftₐ (RingHom.ker ε ^ 2) g (fun a ha => by
    show f a = 0
    have hq : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    have hε0 : ε a = 0 := by
      have : a ∈ RingHom.ker ε := Ideal.pow_le_self two_ne_zero ha
      exact this
    rw [hf, hq, hε0, map_zero, map_zero, sub_zero, mul_zero, add_zero])

theorem mulN_mk {A : Type} [CommRing A] [Algebra T A] (ε : A →ₐ[T] T) (n : ℕ) (a : A) :
    mulN ε n (Ideal.Quotient.mkₐ T _ a) = Ideal.Quotient.mkₐ T _ (algebraMap T A (ε a)) +
      (n : A ⧸ RingHom.ker ε ^ 2) * (Ideal.Quotient.mkₐ T _ a - Ideal.Quotient.mkₐ T _ (algebraMap T A (ε a))) := by
  change Ideal.Quotient.mkₐ T _ (algebraMap T A (ε a)) + n • Ideal.Quotient.mkₐ T _ (a - algebraMap T A (ε a)) = _
  rw [nsmul_eq_mul, map_sub]

theorem lieStep [IsLocalRing T] (Y : AbS T g) {A : Type} [CommRing A] [Algebra T A]
    (x : Y.P A) (hc : Chart Y x) (ε : A →ₐ[T] T) (hε : P.map Y ε x = 0) (φ : Hom Y Y) (n : ℕ) (μ lam : A →ₐ[T] A)
    (hμ : P.map Y μ x = Hom.app φ _ x) (hl : P.map Y lam x = n • Hom.app φ _ x) :
    ∀ c ∈ RingHom.ker ε, lam c - (n : A) * μ c ∈ RingHom.ker ε ^ 2 := by
  obtain ⟨⟨d⟩, -⟩ := lieEx_holds T g Y
  let q := Ideal.Quotient.mkₐ T (RingHom.ker ε ^ 2)
  let N : Ideal (A ⧸ RingHom.ker ε ^ 2) := Ideal.map q (RingHom.ker ε)
  have hNN : N * N = ⊥ := by
    rw [← Ideal.map_mul, ← pow_two, eq_bot_iff]
    rintro _ hy
    obtain ⟨b, hb, rfl⟩ := (Ideal.mem_map_iff_of_surjective q (Ideal.Quotient.mkₐ_surjective T _)).mp hy
    exact (Submodule.mem_bot _).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hb)
  have hεμ : ε.comp μ = ε := hc.mono T _ _ (by rw [← UnitaryShimuraModels.Lie.map_map, hμ, ← UnitaryShimuraModels.Lie.app_map, hε, map_zero])
  have hu : ∀ a ∈ N, mulN ε n a = n • a := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := (Ideal.mem_map_iff_of_surjective q (Ideal.Quotient.mkₐ_surjective T _)).mp ha
    rw [mulN_mk, RingHom.mem_ker.mp hb, map_zero, map_zero, sub_zero, zero_add, nsmul_eq_mul]
  have hz : P.map Y (Ideal.Quotient.mkₐ T N) (P.map Y q (Hom.app φ _ x)) = 0 := by
    rw [UnitaryShimuraModels.Lie.map_map]
    have e : (Ideal.Quotient.mkₐ T N).comp q = (Algebra.ofId T _).comp ε := by
      ext a
      simp only [AlgHom.comp_apply, Algebra.ofId_apply]
      rw [← AlgHom.commutes (Ideal.Quotient.mkₐ T N) (ε a), ← AlgHom.commutes q (ε a), ← sub_eq_zero, ← map_sub,
        ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem q (by
        rw [RingHom.mem_ker, map_sub, AlgHom.commutes]; simp))
    rw [e, ← UnitaryShimuraModels.Lie.map_map, ← UnitaryShimuraModels.Lie.app_map, hε, map_zero, map_zero]
  have key := lie_mul Y d N hNN (mulN ε n) n hu _ hz
  have hm : q.comp lam = (mulN ε n).comp (q.comp μ) := hc.mono _ _ _ (by
    rw [← UnitaryShimuraModels.Lie.map_map, hl, map_nsmul, ← UnitaryShimuraModels.Lie.map_map, ← UnitaryShimuraModels.Lie.map_map, hμ, key])
  intro c hc0
  have e := congrArg (fun f => f c) hm
  simp only [AlgHom.comp_apply] at e
  have hμc : ε (μ c) = 0 := (congrArg (fun f => f c) hεμ).trans (RingHom.mem_ker.mp hc0)
  rw [mulN_mk, hμc, map_zero, map_zero, sub_zero, zero_add] at e
  have h2 : q (lam c - (n : A) * μ c) = 0 := by rw [map_sub, map_mul, map_natCast, e, sub_self]
  exact Ideal.Quotient.eq_zero_iff_mem.mp h2

end LieMultiplicationStep
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace TangentAnnihilationCoordinates
section
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {L : SplitPlaceIdempotents O W} {g : ℕ}
  {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
theorem map_comp {R : Type} [CommRing R] {X : AbS R g} {T₁ T₂ T₃ : Type} [CommRing T₁] [CommRing T₂] [CommRing T₃]
    [Algebra R T₁] [Algebra R T₂] [Algebra R T₃] (f : T₁ →ₐ[R] T₂) (h : T₂ →ₐ[R] T₃) (x : X.P T₁) :
    P.map X (h.comp f) x = P.map X h (P.map X f x) := by
  apply Subtype.ext
  simp only [P.map, Pt.res_val]
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl
theorem app_map {R : Type} [CommRing R] {g' : ℕ} {X : AbS R g} {Y : AbS R g'} (φ : Hom X Y) {T₁ T₂ : Type} [CommRing T₁]
    [CommRing T₂] [Algebra R T₁] [Algebra R T₂] (f : T₁ →ₐ[R] T₂) (x : X.P T₁) :
    Hom.app φ _ (P.map X f x) = P.map Y f (Hom.app φ _ x) := by
  apply Subtype.ext
  simp only [P.map, Pt.res_val, Hom.app_val, Category.assoc]
end
section
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {L : SplitPlaceIdempotents O W} {g : ℕ}
  {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
  {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g}
theorem lift_uniq (D : SquareZeroDeformation L X) {A : Type} [CommRing A] [Algebra (TrivSqZeroExt κ M) A] (x y : D.X'.X.P A)
    (h : x.1 ≫ D.k = y.1 ≫ D.k) : x = y := by
  obtain ⟨e, he⟩ := bcPt_holds _ _ (inT κ M) g D.X₀'.X D.X'.X D.k D.isBaseChange₂.bc _ (spm (algebraMap _ A))
  apply e.injective
  apply Subtype.ext
  rw [he, he, h]
end
section
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {L : SplitPlaceIdempotents O W} {g : ℕ}
  {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
  {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g}
  {U : Type} [CommRing U] [Algebra (TrivSqZeroExt κ M) U] [Algebra κ U] [IsScalarTower κ (TrivSqZeroExt κ M) U]
theorem lift_ex (D : SquareZeroDeformation L X) (ψu : DualNumber κ →ₐ[κ] U) (x₁ : D.X₀'.X.P (DualNumber κ)) :
    ∃ xu : D.X'.X.P U, xu.1 ≫ D.k = (P.map D.X₀'.X ψu x₁).1 := by
  obtain ⟨e, he⟩ := bcPt_holds _ _ (inT κ M) g D.X₀'.X D.X'.X D.k D.isBaseChange₂.bc _ (spm (algebraMap _ U))
  refine ⟨e.symm ⟨(P.map D.X₀'.X ψu x₁).1, (P.map D.X₀'.X ψu x₁).2.trans ?_⟩, ?_⟩
  · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  · rw [← he]
    exact congrArg Subtype.val (e.apply_symm_apply _)
theorem killsTangentKernel_of_universal_point (D : SquareZeroDeformation L X) (w : W) (l : M →ₗ[κ] κ) (ψu : DualNumber κ →ₐ[κ] U) (J : Ideal U)
    (huniv : ∀ (A : Type) [CommRing A] [Algebra (TrivSqZeroExt κ M) A] [Algebra κ A]
      [IsScalarTower κ (TrivSqZeroExt κ M) A] (ψ : DualNumber κ →ₐ[κ] A),
      linearFormKerIdeal l ≤ RingHom.ker (algebraMap (TrivSqZeroExt κ M) A) →
      ∃ φ : U →ₐ[TrivSqZeroExt κ M] A, (φ.restrictScalars κ).comp ψu = ψ ∧ J ≤ RingHom.ker φ)
    (hU : ∀ (xu : D.X'.X.P U) (x₁ : D.X₀'.X.P (DualNumber κ)), xu.1 ≫ D.k = (P.map D.X₀'.X ψu x₁).1 →
      L.KernelAtPlace w D.τ₀.V _ x₁ → P.map X.X (Ideal.Quotient.mkₐ (TrivSqZeroExt κ M) J) (Hom.app D.τ.V _ xu) = 0) :
    D.KillsTangentKernel w (linearFormKerIdeal l) := by
  intro A _ _ _ _ x x₁ ψ hI hx hK
  obtain ⟨xu, hxu⟩ := lift_ex D ψu x₁
  obtain ⟨φ, hφ, hJ⟩ := huniv A ψ hI
  have hφψ : (spm φ.toRingHom : Spec (CommRingCat.of A) ⟶ _) ≫ spm ψu.toRingHom = spm ψ.toRingHom := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hφ]
    rfl
  have e1 : x = P.map D.X'.X φ xu := by
    apply lift_uniq D
    simp only [P.map, Pt.res_val, Category.assoc]
    rw [hxu, ← hx]
    simp only [P.map, Pt.res_val, ← Category.assoc, hφψ]
  have e2 : φ = (Ideal.Quotient.liftₐ J φ (fun a ha => hJ ha)).comp
      (Ideal.Quotient.mkₐ (TrivSqZeroExt κ M) J) := by
    ext a
    rfl
  rw [e1, app_map, e2, map_comp, hU xu x₁ hxu hK, map_zero]
end
section
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {L : SplitPlaceIdempotents O W} {g : ℕ}
  {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
  {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g}
theorem zero_val_congr {R : Type} [CommRing R] {Y : AbS R g} {T : SmallScheme₄} {t₁ t₂ : T ⟶ Sp R} (h : t₁ = t₂) :
    (0 : Y.Pt t₁).1 = (0 : Y.Pt t₂).1 := by
  subst h
  rfl
theorem alg_fst {A : Type} [CommRing A] [Algebra (TrivSqZeroExt κ M) A] [Algebra κ A]
    [IsScalarTower κ (TrivSqZeroExt κ M) A] (hI : RingHom.ker (fsT κ M) ≤ RingHom.ker (algebraMap _ A)) :
    algebraMap (TrivSqZeroExt κ M) A = (algebraMap κ A).comp (fsT κ M) := by
  refine RingHom.ext fun a => ?_
  have h1 : a - algebraMap κ (TrivSqZeroExt κ M) a.fst ∈ RingHom.ker (fsT κ M) := by
    rw [RingHom.mem_ker, map_sub]
    simp
  have h2 := hI h1
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h2
  exact h2.trans (IsScalarTower.algebraMap_apply κ _ A a.fst).symm
theorem killsTangentKernel_ker_fst (D : SquareZeroDeformation L X) (w : W) : D.KillsTangentKernel w (RingHom.ker (fsT κ M)) := by
  intro A _ _ _ _ x x₁ ψ hI hx hK
  have hA := alg_fst hI
  have hb : spm (algebraMap κ A) ≫ spm (fsT κ M) = spm (algebraMap (TrivSqZeroExt κ M) A) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hA]
  set x₂ := P.map D.X₀'.X ψ x₁ with hx₂
  let y : D.X'.X.P A := ⟨x₂.1 ≫ D.s, by
    rw [Category.assoc, D.baseChangeStatement₂.bc.pb.w, ← Category.assoc, x₂.2, hb]⟩
  have e1 : x = y := by
    apply lift_uniq D
    show x.1 ≫ D.k = (x₂.1 ≫ D.s) ≫ D.k
    rw [Category.assoc, D.sk, Category.comp_id, hx₂, hx]
  have h0 : Hom.app D.τ₀.V _ x₂ = 0 := by
    rw [hx₂, app_map, hK.1, map_zero]
  obtain ⟨e, he⟩ := bcPt_holds _ _ (fsT κ M) g X.X D.X₀.X D.e₀ D.bc₀.bc _ (spm (algebraMap κ A))
  apply Subtype.ext
  rw [e1]
  show (x₂.1 ≫ D.s) ≫ Hom.m D.τ.V = _
  rw [Category.assoc, D.sV, ← Category.assoc]
  have h3 : x₂.1 ≫ Hom.m D.τ₀.V = (0 : D.X₀.X.Pt (spm (algebraMap κ A))).1 := congrArg Subtype.val h0
  rw [h3, ← he, map_zero]
  exact zero_val_congr hb
end
section
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {L : SplitPlaceIdempotents O W} {g : ℕ}
  {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
  {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g}
  {U : Type} [CommRing U] [Algebra (TrivSqZeroExt κ M) U] [Algebra κ U] [IsScalarTower κ (TrivSqZeroExt κ M) U]
theorem v_tau (D : SquareZeroDeformation L X) (w : W) (d : X.X.Lie) (ψu : DualNumber κ →ₐ[κ] U) (I : Ideal U) (hI : I * I = ⊥)
    (hM : ∀ a ∈ RingHom.ker (fsT κ M), algebraMap (TrivSqZeroExt κ M) U a ∈ I) (xu : D.X'.X.P U)
    (x₁ : D.X₀'.X.P (DualNumber κ)) (hx : xu.1 ≫ D.k = (P.map D.X₀'.X ψu x₁).1) (hK : L.KernelAtPlace w D.τ₀.V _ x₁) :
    ∃ z, d.τ U I hI z = Hom.app D.τ.V _ xu := by
  suffices h0 : P.map X.X (Ideal.Quotient.mkₐ (TrivSqZeroExt κ M) I) (Hom.app D.τ.V _ xu) = 0 by
    obtain ⟨z, hz⟩ := (d.range U I hI _).2 h0
    exact ⟨z, hz⟩
  rw [← app_map]
  refine killsTangentKernel_ker_fst D w (U ⧸ I) _ x₁ (((Ideal.Quotient.mkₐ (TrivSqZeroExt κ M) I).restrictScalars κ).comp ψu)
    (fun a ha => ?_) ?_ hK
  · rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply (TrivSqZeroExt κ M) U (U ⧸ I),
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact hM a ha
  · simp only [P.map, Pt.res_val, Category.assoc]
    rw [hx]
    simp only [P.map, Pt.res_val, ← Category.assoc]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
end
section
variable {R : Type} [CommRing R] {U : Type} [CommRing U] [Algebra R U] {V : Type} [AddCommGroup V] [Module R V]
  {ι : Type} [Fintype ι] [DecidableEq ι]
theorem tensor_basis_sum (I : Ideal U) (β : Module.Basis ι R V) (z : I ⊗[R] V) :
    ∃ c : ι → I, z = ∑ b, c b ⊗ₜ[R] β b := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul a v =>
    refine ⟨fun b => β.repr v b • a, ?_⟩
    conv_lhs => rw [← β.sum_repr v]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨c₁, rfl⟩ := h₁
    obtain ⟨c₂, rfl⟩ := h₂
    exact ⟨c₁ + c₂, by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]⟩
end
section
variable {R : Type} [CommRing R] {g : ℕ} {X : AbS R g} {U : Type} [CommRing U] [Algebra R U]
  {ι : Type} [Fintype ι]
theorem tau_mod (d : X.Lie) (β : ι → d.V) (I J : Ideal U) (hI : I * I = ⊥) (c : ι → I) (hc : ∀ b, (c b : U) ∈ J) :
    P.map X (Ideal.Quotient.mkₐ R J) (d.τ U I hI (∑ b, c b ⊗ₜ[R] β b)) = 0 := by
  have hI' : I.map (Ideal.Quotient.mk J) * I.map (Ideal.Quotient.mk J) = ⊥ := by
    rw [← Ideal.map_mul, hI, Ideal.map_bot]
  rw [map_sum, map_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  have h0 : (Ideal.Quotient.mkₐ R J) (c b) = ((0 : I.map (Ideal.Quotient.mk J)) : U ⧸ J) := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 (hc b)]
    rfl
  rw [d.nat U (U ⧸ J) (Ideal.Quotient.mkₐ R J) I _ hI hI' (c b) 0 (β b) h0, TensorProduct.zero_tmul, map_zero]
end
section
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {L : SplitPlaceIdempotents O W} {g : ℕ}
  {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
  {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g}
  {U : Type} [CommRing U] [Algebra (TrivSqZeroExt κ M) U] [Algebra κ U] [IsScalarTower κ (TrivSqZeroExt κ M) U]
  {ι : Type} [Fintype ι] [DecidableEq ι]
theorem killsTangentKernel_of_coordinates (D : SquareZeroDeformation L X) (w : W) (l : M →ₗ[κ] κ) (d : X.X.Lie) (β : Module.Basis ι (TrivSqZeroExt κ M) d.V)
    (ψu : DualNumber κ →ₐ[κ] U) (I J : Ideal U) (hI : I * I = ⊥)
    (hM : ∀ a ∈ RingHom.ker (fsT κ M), algebraMap (TrivSqZeroExt κ M) U a ∈ I)
    (huniv : ∀ (A : Type) [CommRing A] [Algebra (TrivSqZeroExt κ M) A] [Algebra κ A]
      [IsScalarTower κ (TrivSqZeroExt κ M) A] (ψ : DualNumber κ →ₐ[κ] A),
      linearFormKerIdeal l ≤ RingHom.ker (algebraMap (TrivSqZeroExt κ M) A) →
      ∃ φ : U →ₐ[TrivSqZeroExt κ M] A, (φ.restrictScalars κ).comp ψu = ψ ∧ J ≤ RingHom.ker φ)
    (hc : ∀ (xu : D.X'.X.P U) (x₁ : D.X₀'.X.P (DualNumber κ)), xu.1 ≫ D.k = (P.map D.X₀'.X ψu x₁).1 →
      L.KernelAtPlace w D.τ₀.V _ x₁ → ∀ c : ι → I, Hom.app D.τ.V _ xu = d.τ U I hI (∑ b, c b ⊗ₜ β b) → ∀ b, (c b : U) ∈ J) :
    D.KillsTangentKernel w (linearFormKerIdeal l) := by
  refine killsTangentKernel_of_universal_point D w l ψu J huniv fun xu x₁ hx hK => ?_
  obtain ⟨z, hz⟩ := v_tau D w d ψu I hI hM xu x₁ hx hK
  obtain ⟨c, rfl⟩ := tensor_basis_sum I β z
  rw [← hz]
  exact tau_mod d β I J hI c (hc xu x₁ hx hK c hz.symm)
end
end TangentAnnihilationCoordinates
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryVanishing
namespace UniversalTangentRing
section
variable {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
abbrev SqZeroExtDualNumberRing (κ M : Type) [Field κ] [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M] : Type :=
  Polynomial (TrivSqZeroExt κ M) ⧸ Ideal.span {(Polynomial.X : Polynomial (TrivSqZeroExt κ M)) ^ 2}
def dualGeneratorClass : SqZeroExtDualNumberRing κ M := Ideal.Quotient.mk _ Polynomial.X
theorem dualGeneratorClass_mul_self : (dualGeneratorClass : SqZeroExtDualNumberRing κ M) * dualGeneratorClass = 0 := by
  rw [dualGeneratorClass, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← sq]
  exact Ideal.subset_span rfl
def dualNumberToSqZeroExt : DualNumber κ →ₐ[κ] SqZeroExtDualNumberRing κ M :=
  DualNumber.lift ⟨(Algebra.ofId κ _, dualGeneratorClass), dualGeneratorClass_mul_self, fun a => Commute.all (dualGeneratorClass : SqZeroExtDualNumberRing κ M) _⟩
theorem dualNumberToSqZeroExt_eps : dualNumberToSqZeroExt (κ := κ) (M := M) DualNumber.eps = dualGeneratorClass := by
  simp [dualNumberToSqZeroExt]
def toU : TrivSqZeroExt κ M →+* SqZeroExtDualNumberRing κ M := algebraMap (TrivSqZeroExt κ M) (SqZeroExtDualNumberRing κ M)
def idM (κ M : Type) [Field κ] [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M] :
    Ideal (SqZeroExtDualNumberRing κ M) := Ideal.map toU (RingHom.ker (fsT κ M))
def extendedKernelIdeal (l : M →ₗ[κ] κ) : Ideal (SqZeroExtDualNumberRing κ M) := Ideal.map toU (linearFormKerIdeal l)
theorem ker_sq : RingHom.ker (fsT κ M) * RingHom.ker (fsT κ M) = ⊥ := by
  refine le_bot_iff.1 (Ideal.mul_le.2 fun a ha b hb => ?_)
  rw [RingHom.mem_ker] at ha hb
  rw [Ideal.mem_bot]
  have ha' : a.fst = 0 := ha
  have hb' : b.fst = 0 := hb
  ext
  · simp [ha']
  · simp [TrivSqZeroExt.snd_mul, ha', hb']
theorem idM_sq : idM κ M * idM κ M = ⊥ := by
  have h := Ideal.map_mul toU (RingHom.ker (fsT κ M)) (RingHom.ker (fsT κ M))
  rw [ker_sq, Ideal.map_bot] at h
  exact h.symm
theorem idM_mem (a : TrivSqZeroExt κ M) (ha : a ∈ RingHom.ker (fsT κ M)) :
    toU a ∈ idM κ M :=
  Ideal.mem_map_of_mem toU ha
theorem univ (l : M →ₗ[κ] κ) (A : Type) [CommRing A] [Algebra (TrivSqZeroExt κ M) A] [Algebra κ A]
    [IsScalarTower κ (TrivSqZeroExt κ M) A] (ψ : DualNumber κ →ₐ[κ] A)
    (hI : linearFormKerIdeal l ≤ RingHom.ker (algebraMap (TrivSqZeroExt κ M) A)) :
    ∃ φ : SqZeroExtDualNumberRing κ M →ₐ[TrivSqZeroExt κ M] A, (φ.restrictScalars κ).comp dualNumberToSqZeroExt = ψ ∧ extendedKernelIdeal l ≤ RingHom.ker φ := by
  have hsq : ∀ p ∈ Ideal.span {(Polynomial.X : Polynomial (TrivSqZeroExt κ M)) ^ 2},
      Polynomial.aeval (ψ DualNumber.eps) p = 0 := by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
    rw [map_mul, map_pow, Polynomial.aeval_X, sq, ← map_mul, DualNumber.eps_mul_eps, map_zero, mul_zero]
  let φ : SqZeroExtDualNumberRing κ M →ₐ[TrivSqZeroExt κ M] A := Ideal.Quotient.liftₐ _ (Polynomial.aeval (ψ DualNumber.eps)) hsq
  refine ⟨φ, ?_, ?_⟩
  · apply DualNumber.algHom_ext
    have h1 : φ dualGeneratorClass = ψ DualNumber.eps := by
      simp only [φ, dualGeneratorClass, Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk]
      exact Polynomial.aeval_X _
    simpa [dualNumberToSqZeroExt_eps] using h1
  · rw [extendedKernelIdeal, Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker]
    have h2 : φ (toU a) = algebraMap (TrivSqZeroExt κ M) A a := φ.commutes a
    rw [h2]
    exact hI ha
end
end UniversalTangentRing
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace SpecialFibreTangentEquiv
section
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {L : SplitPlaceIdempotents O W} {g : ℕ}
  {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
  {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g}
theorem kEquiv (D : SquareZeroDeformation L X) (U : Type) [CommRing U] [Algebra (TrivSqZeroExt κ M) U] [Algebra κ U]
    [IsScalarTower κ (TrivSqZeroExt κ M) U] : ∃ e : D.X'.X.P U →+ D.X₀'.X.P U, ∀ x, (e x).1 = x.1 ≫ D.k := by
  obtain ⟨e, he⟩ := UnitaryShimuraModels.bcPt_holds κ (TrivSqZeroExt κ M) (inT κ M) g D.X₀'.X D.X'.X D.k D.isBaseChange₂.bc (Sp U)
    (spm (algebraMap (TrivSqZeroExt κ M) U))
  have ht : 𝟙 _ ≫ spm (algebraMap (TrivSqZeroExt κ M) U) ≫ spm (inT κ M) = spm (algebraMap κ U) := by
    rw [Category.id_comp, spm, spm, spm, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      IsScalarTower.algebraMap_eq κ (TrivSqZeroExt κ M) U]
  refine ⟨(Pt.res D.X₀'.X (𝟙 _) ht).comp e.toAddMonoidHom, fun x => ?_⟩
  show 𝟙 _ ≫ (e x).1 = _
  rw [Category.id_comp, he]
def kE (D : SquareZeroDeformation L X) (U : Type) [CommRing U] [Algebra (TrivSqZeroExt κ M) U] [Algebra κ U]
    [IsScalarTower κ (TrivSqZeroExt κ M) U] : D.X'.X.P U →+ D.X₀'.X.P U := Classical.choose (kEquiv D U)
theorem kE_val_eq_comp (D : SquareZeroDeformation L X) (U : Type) [CommRing U] [Algebra (TrivSqZeroExt κ M) U] [Algebra κ U]
    [IsScalarTower κ (TrivSqZeroExt κ M) U] (x : D.X'.X.P U) : (kE D U x).1 = x.1 ≫ D.k :=
  Classical.choose_spec (kEquiv D U) x
theorem kE_injective (D : SquareZeroDeformation L X) (U : Type) [CommRing U] [Algebra (TrivSqZeroExt κ M) U] [Algebra κ U]
    [IsScalarTower κ (TrivSqZeroExt κ M) U] : Function.Injective (kE D U) := fun x y h =>
  TangentAnnihilationCoordinates.lift_uniq D x y (by rw [← kE_val_eq_comp, ← kE_val_eq_comp, h])
theorem kE_surjective (D : SquareZeroDeformation L X) (U : Type) [CommRing U] [Algebra (TrivSqZeroExt κ M) U] [Algebra κ U]
    [IsScalarTower κ (TrivSqZeroExt κ M) U] : Function.Surjective (kE D U) := fun y₀ => by
  obtain ⟨e, he⟩ := UnitaryShimuraModels.bcPt_holds κ (TrivSqZeroExt κ M) (inT κ M) g D.X₀'.X D.X'.X D.k D.isBaseChange₂.bc (Sp U)
    (spm (algebraMap (TrivSqZeroExt κ M) U))
  have ht : spm (algebraMap (TrivSqZeroExt κ M) U) ≫ spm (inT κ M) = spm (algebraMap κ U) := by
    rw [spm, spm, spm, ← Spec.map_comp, ← CommRingCat.ofHom_comp, IsScalarTower.algebraMap_eq κ (TrivSqZeroExt κ M) U]
  refine ⟨e.symm ⟨y₀.1, by rw [ht]; exact y₀.2⟩, Subtype.ext ?_⟩
  rw [kE_val_eq_comp, ← he]
  exact congrArg Subtype.val (e.apply_symm_apply _)
end
section
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {L : SplitPlaceIdempotents O W} {g : ℕ}
  {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
  {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} (D : SquareZeroDeformation L X) (I : Ideal (TrivSqZeroExt κ M))
def Cond (x₁ : D.X₀'.X.P (DualNumber κ)) : Prop := ∀ (A : Type) [CommRing A] [Algebra (TrivSqZeroExt κ M) A]
  [Algebra κ A] [IsScalarTower κ (TrivSqZeroExt κ M) A] (x : D.X'.X.P A) (ψ : DualNumber κ →ₐ[κ] A),
  I ≤ RingHom.ker (algebraMap _ A) → (P.map D.X₀'.X ψ x₁).1 = x.1 ≫ D.k → Hom.app D.τ.V _ x = 0
def Gd (x₁ : D.X₀'.X.P (DualNumber κ)) : Prop := ∀ (A : Type) [CommRing A] [Algebra (TrivSqZeroExt κ M) A]
  [Algebra κ A] [IsScalarTower κ (TrivSqZeroExt κ M) A] (ψ : DualNumber κ →ₐ[κ] A),
  I ≤ RingHom.ker (algebraMap _ A) → ∀ x, kE D A x = P.map D.X₀'.X ψ x₁ → Hom.app D.τ.V _ x = 0
theorem cond_iff (x₁ : D.X₀'.X.P (DualNumber κ)) : Cond D I x₁ ↔ Gd D I x₁ := by
  constructor
  · intro h A _ _ _ _ ψ hI x hx
    exact h A x ψ hI (by rw [← hx, kE_val_eq_comp])
  · intro h A _ _ _ _ x ψ hI hx
    exact h A ψ hI x (Subtype.ext (by rw [kE_val_eq_comp, hx]))
theorem isCompatibleDualPoint_zero : Gd D I 0 := by
  intro A _ _ _ _ ψ _ x hx
  rw [map_zero] at hx
  have : x = 0 := kE_injective D A (by rw [hx, map_zero])
  rw [this, map_zero]
theorem isCompatibleDualPoint_add {x₁ y₁ : D.X₀'.X.P (DualNumber κ)} (hx : Gd D I x₁) (hy : Gd D I y₁) : Gd D I (x₁ + y₁) := by
  intro A _ _ _ _ ψ hI x hxe
  obtain ⟨a, ha⟩ := kE_surjective D A (P.map D.X₀'.X ψ x₁)
  obtain ⟨b, hb⟩ := kE_surjective D A (P.map D.X₀'.X ψ y₁)
  have : x = a + b := kE_injective D A (by rw [hxe, map_add, map_add, ha, hb])
  rw [this, map_add, hx A ψ hI a ha, hy A ψ hI b hb, add_zero]
theorem condition_neg {x₁ : D.X₀'.X.P (DualNumber κ)} (hx : Gd D I x₁) : Gd D I (-x₁) := by
  intro A _ _ _ _ ψ hI x hxe
  obtain ⟨a, ha⟩ := kE_surjective D A (P.map D.X₀'.X ψ x₁)
  have : x = -a := kE_injective D A (by rw [hxe, map_neg, map_neg, ha])
  rw [this, map_neg, hx A ψ hI a ha, neg_zero]
theorem isCompatibleDualPoint_map {x₁ : D.X₀'.X.P (DualNumber κ)} (hx : Gd D I x₁) (φ : DualNumber κ →ₐ[κ] DualNumber κ) :
    Gd D I (P.map D.X₀'.X φ x₁) := by
  intro A _ _ _ _ ψ hI x hxe
  rw [← TangentAnnihilationCoordinates.map_comp] at hxe; exact hx A _ hI x hxe
def gdS : AddSubgroup (D.X₀'.X.P (DualNumber κ)) where
  carrier := {x | Gd D I x}
  zero_mem' := isCompatibleDualPoint_zero D I
  add_mem' := isCompatibleDualPoint_add D I
  neg_mem' := condition_neg D I
end
end SpecialFibreTangentEquiv
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace TangentTensorEquiv
section
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {L : SplitPlaceIdempotents O W} {g : ℕ}
  {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
  {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g}
theorem kEquiv (D : SquareZeroDeformation L X) (U : Type) [CommRing U] [Algebra (TrivSqZeroExt κ M) U] [Algebra κ U]
    [IsScalarTower κ (TrivSqZeroExt κ M) U] : ∃ e : D.X'.X.P U →+ D.X₀'.X.P U, ∀ x, (e x).1 = x.1 ≫ D.k := by
  obtain ⟨e, he⟩ := UnitaryShimuraModels.bcPt_holds κ (TrivSqZeroExt κ M) (inT κ M) g D.X₀'.X D.X'.X D.k D.isBaseChange₂.bc (Sp U)
    (spm (algebraMap (TrivSqZeroExt κ M) U))
  have ht : 𝟙 _ ≫ spm (algebraMap (TrivSqZeroExt κ M) U) ≫ spm (inT κ M) = spm (algebraMap κ U) := by
    rw [Category.id_comp, spm, spm, spm, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      IsScalarTower.algebraMap_eq κ (TrivSqZeroExt κ M) U]
  refine ⟨(Pt.res D.X₀'.X (𝟙 _) ht).comp e.toAddMonoidHom, fun x => ?_⟩
  show 𝟙 _ ≫ (e x).1 = _
  rw [Category.id_comp, he]
def kE (D : SquareZeroDeformation L X) (U : Type) [CommRing U] [Algebra (TrivSqZeroExt κ M) U] [Algebra κ U]
    [IsScalarTower κ (TrivSqZeroExt κ M) U] : D.X'.X.P U →+ D.X₀'.X.P U := Classical.choose (kEquiv D U)
theorem val_kE (D : SquareZeroDeformation L X) (U : Type) [CommRing U] [Algebra (TrivSqZeroExt κ M) U] [Algebra κ U]
    [IsScalarTower κ (TrivSqZeroExt κ M) U] (x : D.X'.X.P U) : (kE D U x).1 = x.1 ≫ D.k :=
  Classical.choose_spec (kEquiv D U) x
theorem injective_kE (D : SquareZeroDeformation L X) (U : Type) [CommRing U] [Algebra (TrivSqZeroExt κ M) U] [Algebra κ U]
    [IsScalarTower κ (TrivSqZeroExt κ M) U] : Function.Injective (kE D U) := fun x y h =>
  TangentAnnihilationCoordinates.lift_uniq D x y (by rw [← val_kE, ← val_kE, h])
theorem surjective_kE (D : SquareZeroDeformation L X) (U : Type) [CommRing U] [Algebra (TrivSqZeroExt κ M) U] [Algebra κ U]
    [IsScalarTower κ (TrivSqZeroExt κ M) U] : Function.Surjective (kE D U) := fun y₀ => by
  obtain ⟨e, he⟩ := UnitaryShimuraModels.bcPt_holds κ (TrivSqZeroExt κ M) (inT κ M) g D.X₀'.X D.X'.X D.k D.isBaseChange₂.bc (Sp U)
    (spm (algebraMap (TrivSqZeroExt κ M) U))
  have ht : spm (algebraMap (TrivSqZeroExt κ M) U) ≫ spm (inT κ M) = spm (algebraMap κ U) := by
    rw [spm, spm, spm, ← Spec.map_comp, ← CommRingCat.ofHom_comp, IsScalarTower.algebraMap_eq κ (TrivSqZeroExt κ M) U]
  refine ⟨e.symm ⟨y₀.1, by rw [ht]; exact y₀.2⟩, Subtype.ext ?_⟩
  rw [val_kE, ← he]
  exact congrArg Subtype.val (e.apply_symm_apply _)
end
section
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ]
theorem kernelAt_map {X : AbelianSchemeWithAction O κ g} {Y : AbS κ g} (V : Hom X.X Y) (w : W) {A B : Type} [CommRing A] [Algebra κ A]
    [CommRing B] [Algebra κ B] (h : A →ₐ[κ] B) (y : X.X.P A) (hy : L.KernelAtPlace w V A y) : L.KernelAtPlace w V B (P.map X.X h y) := by
  refine ⟨?_, ?_⟩
  · rw [TangentAnnihilationCoordinates.app_map, hy.1, map_zero]
  · obtain ⟨n, h1, h2⟩ := hy.2
    refine ⟨n, ?_, ?_⟩
    · rw [← map_nsmul, h1, map_zero]
    · show Hom.app _ _ (P.map X.X h y) = 0
      rw [TangentAnnihilationCoordinates.app_map, show Hom.app (End.h (X.i ((1 - L.e w) ^ n))) _ y = 0 from h2, map_zero]
end
section
variable {R : Type} [CommRing R] {g : ℕ} {X : AbS R g}
theorem tau_nat (d : X.Lie) {T T' : Type} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T'] (u : T →ₐ[R] T')
    (I : Ideal T) (I' : Ideal T') (h : I * I = ⊥) (h' : I' * I' = ⊥) (f : I →ₗ[R] I') (hf : ∀ a, (f a : T') = u a)
    (ξ : I ⊗[R] d.V) : P.map X u (d.τ T I h ξ) = d.τ T' I' h' (f.rTensor d.V ξ) := by
  induction ξ using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | tmul a v => rw [LinearMap.rTensor_tmul]; exact d.nat T T' u I I' h h' a (f a) v (hf a).symm
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add]
theorem equiv_rTensor {ι N N' V' : Type} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N'] [DecidableEq ι]
    [AddCommGroup V'] [Module R V'] (b : Module.Basis ι R V') (f : N →ₗ[R] N') (ξ : N ⊗[R] V') (i : ι) :
    TensorProduct.equivFinsuppOfBasisRight b (f.rTensor V' ξ) i = f (TensorProduct.equivFinsuppOfBasisRight b ξ i) := by
  induction ξ using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
end
end TangentTensorEquiv
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace TangentMapAdditive
open SquareZeroUniversalAlgebra TangentTensorEquiv
section
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {L : SplitPlaceIdempotents O W} {g : ℕ}
  {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
  {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g}
theorem verschiebung_app_eq_zero_of_inr_eq_zero (D : SquareZeroDeformation L X) (w : W) (Ab : Type) [CommRing Ab] [Algebra (TrivSqZeroExt κ M) Ab] [Algebra κ Ab]
    [IsScalarTower κ (TrivSqZeroExt κ M) Ab]
    (hM : ∀ m : M, algebraMap (TrivSqZeroExt κ M) Ab (TrivSqZeroExt.inr m) = 0)
    (y : D.X'.X.P Ab) (y₀ : D.X₀'.X.P Ab) (hy : y₀.1 = y.1 ≫ D.k) (hK : L.KernelAtPlace w D.τ₀.V Ab y₀) :
    Hom.app D.τ.V _ y = 0 := by
  have hfac : algebraMap (TrivSqZeroExt κ M) Ab = (algebraMap κ Ab).comp (fsT κ M) := by
    refine RingHom.ext fun z => ?_
    rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq z, map_add, hM, add_zero, RingHom.comp_apply, map_add,
      IsScalarTower.algebraMap_apply κ (TrivSqZeroExt κ M) Ab, TrivSqZeroExt.algebraMap_eq_inl]
    simp
  have hsp : spm (algebraMap κ Ab) ≫ spm (fsT κ M) = spm (algebraMap (TrivSqZeroExt κ M) Ab) := by
    rw [hfac, spm, spm, spm, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hts : y.1 ≫ D.X'.X.f = spm (algebraMap κ Ab) ≫ spm (fsT κ M) := by rw [y.2, hsp]
  have hz := D.baseChangeStatement₂.bc.pb.lift_fst y.1 (spm (algebraMap κ Ab)) hts
  have hz0 : D.baseChangeStatement₂.bc.pb.lift y.1 (spm (algebraMap κ Ab)) hts = y₀.1 := by
    have h2 := congrArg (· ≫ D.k) hz
    simp only [Category.assoc, D.sk, Category.comp_id] at h2
    rw [hy]; exact h2
  rw [hz0] at hz
  obtain ⟨e, he⟩ := UnitaryShimuraModels.bcPt_holds (TrivSqZeroExt κ M) κ (fsT κ M) g X.X D.X₀.X D.e₀ D.bc₀.bc (Sp Ab) (spm (algebraMap κ Ab))
  refine Subtype.ext ?_
  rw [Hom.app_val, ← hz, Category.assoc, D.sV, ← Category.assoc]
  have h1 : y₀.1 ≫ Hom.m D.τ₀.V = (Hom.app D.τ₀.V _ y₀).1 := rfl
  rw [h1, hK.1, ← he, map_zero]
  exact TangentAnnihilationCoordinates.zero_val_congr hsp
theorem kE_map_algHom (D : SquareZeroDeformation L X) {U U' : Type} [CommRing U] [Algebra (TrivSqZeroExt κ M) U] [Algebra κ U]
    [IsScalarTower κ (TrivSqZeroExt κ M) U] [CommRing U'] [Algebra (TrivSqZeroExt κ M) U'] [Algebra κ U']
    [IsScalarTower κ (TrivSqZeroExt κ M) U'] (u : U →ₐ[TrivSqZeroExt κ M] U') (x : D.X'.X.P U) :
    kE D U' (P.map D.X'.X u x) = P.map D.X₀'.X (u.restrictScalars κ) (kE D U x) := by
  apply Subtype.ext
  rw [val_kE]
  simp only [P.map, Pt.res_val, Category.assoc]
  rw [val_kE]
  rfl
end
section
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {L : SplitPlaceIdempotents O W} {g : ℕ}
  {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
  {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} (D : SquareZeroDeformation L X) (w : W) {m : ℕ} (Φ : M →ₗ[κ] (Fin m → κ)) (d : X.X.Lie)
  {ι : Type} [DecidableEq ι] (bV : Module.Basis ι (TrivSqZeroExt κ M) d.V)
def yU (A : Type) [CommRing A] [Algebra κ A] (y : D.X₀'.X.P A) : D.X₀'.X.P (SquareZeroFreeExtension Φ A) := P.map D.X₀'.X (squareZeroFreeInl Φ A) y
def xl (A : Type) [CommRing A] [Algebra κ A] (y : D.X₀'.X.P A) : D.X'.X.P (SquareZeroFreeExtension Φ A) :=
  Function.surjInv (surjective_kE D (SquareZeroFreeExtension Φ A)) (yU D Φ A y)
theorem kE_xl_eq_yU (A : Type) [CommRing A] [Algebra κ A] (y : D.X₀'.X.P A) : kE D (SquareZeroFreeExtension Φ A) (xl D Φ A y) = yU D Φ A y :=
  Function.surjInv_eq _ _
def vx (A : Type) [CommRing A] [Algebra κ A] (y : D.X₀'.X.P A) : X.X.P (SquareZeroFreeExtension Φ A) := Hom.app D.τ.V _ (xl D Φ A y)
def xi (A : Type) [CommRing A] [Algebra κ A] (y : D.X₀'.X.P A) : SquareZeroFreeIdeal Φ A ⊗[TrivSqZeroExt κ M] d.V :=
  Function.invFun (d.τ (SquareZeroFreeExtension Φ A) (SquareZeroFreeIdeal Φ A) (squareZeroFreeIdeal_mul_self Φ A)) (vx D Φ A y)
def co (i : ι) (j : Fin m) (A : Type) [CommRing A] [Algebra κ A] (y : D.X₀'.X.P A) : A :=
  TrivSqZeroExt.snd ((TensorProduct.equivFinsuppOfBasisRight bV (xi D Φ d A y) i : SquareZeroFreeIdeal Φ A) : SquareZeroFreeExtension Φ A) j
theorem xl_map_add (A : Type) [CommRing A] [Algebra κ A] (y₁ y₂ : D.X₀'.X.P A) :
    xl D Φ A (y₁ + y₂) = xl D Φ A y₁ + xl D Φ A y₂ := by
  apply injective_kE D
  rw [map_add, kE_xl_eq_yU, kE_xl_eq_yU, kE_xl_eq_yU, yU, yU, yU, map_add]
theorem auxiliaryPointMap_add (A : Type) [CommRing A] [Algebra κ A] (y₁ y₂ : D.X₀'.X.P A) :
    vx D Φ A (y₁ + y₂) = vx D Φ A y₁ + vx D Φ A y₂ := by
  rw [vx, vx, vx, xl_map_add, map_add]
theorem exists_tau_eq_vx (A : Type) [CommRing A] [Algebra κ A] (y : D.X₀'.X.P A) (hy : L.KernelAtPlace w D.τ₀.V A y) :
    ∃ ξ, d.τ (SquareZeroFreeExtension Φ A) (SquareZeroFreeIdeal Φ A) (squareZeroFreeIdeal_mul_self Φ A) ξ = vx D Φ A y := by
  refine AddMonoidHom.mem_range.mp ((d.range (SquareZeroFreeExtension Φ A) (SquareZeroFreeIdeal Φ A) (squareZeroFreeIdeal_mul_self Φ A) (vx D Φ A y)).2 ?_)
  rw [vx, ← TangentAnnihilationCoordinates.app_map]
  refine verschiebung_app_eq_zero_of_inr_eq_zero D w (SquareZeroFreeExtension Φ A ⧸ SquareZeroFreeIdeal Φ A) (fun m' => ?_) _ (P.map D.X₀'.X (Ideal.Quotient.mkₐ κ (SquareZeroFreeIdeal Φ A)) (yU D Φ A y)) ?_
    (kernelAt_map D.τ₀.V w _ _ (kernelAt_map D.τ₀.V w _ y hy))
  · rw [IsScalarTower.algebraMap_apply (TrivSqZeroExt κ M) (SquareZeroFreeExtension Φ A) (SquareZeroFreeExtension Φ A ⧸ SquareZeroFreeIdeal Φ A),
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem, mem_squareZeroFreeIdeal, algebraMap_eq]
    show (sig Φ A (TrivSqZeroExt.inr m')).fst = 0
    rw [sig_inr, gM_apply]; rfl
  · simp only [P.map, Pt.res_val, Category.assoc]
    rw [← val_kE, kE_xl_eq_yU]
    rfl
end
end TangentMapAdditive
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace TranslationInvariantDerivation
def AlgCore : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (l : ℕ), l.Prime → (l : κ) = 0 → ∀ (g r : ℕ) (Y : AbS κ g)
  (G : PointSubfunctor Y), G.IsGrp → l ^ (r - 1) ≤ Nat.card {x : Y.P κ // G κ x} →
  ∀ (B : Type) [CommRing B] [Algebra κ B] (u : Y.P B), Module.Finite κ B → Module.Free κ B → Module.finrank κ B = l ^ r →
  (∀ (T : Type) [CommRing T] [Algebra κ T] (x : Y.P T), (G T x ↔ ∃ h : B →ₐ[κ] T, P.map Y h u = x) ∧
    ∀ h h' : B →ₐ[κ] T, P.map Y h u = P.map Y h' u → h = h') →
  ∀ φ : B, (∀ h : B →ₐ[κ] DualNumber κ, h φ = 0) →
  (∀ (A : Type) [CommRing A] [Algebra κ A] (h₁ h₂ h₃ : B →ₐ[κ] A), P.map Y h₃ u = P.map Y h₁ u + P.map Y h₂ u →
    h₃ φ = h₁ φ + h₂ φ) → φ = 0
section alg
variable {κ : Type} [Field κ] {g : ℕ} {Y : AbS κ g} {B : Type} [CommRing B] [Algebra κ B]
theorem points_map_id (u : Y.P B) : P.map Y (AlgHom.id κ B) u = u := by
  refine Subtype.ext ?_
  change spm ((AlgHom.id κ B).toRingHom) ≫ u.1 = u.1
  have e : spm ((AlgHom.id κ B).toRingHom) = 𝟙 _ := by simp [spm]
  rw [e, Category.id_comp]
theorem trans_fix {G : PointSubfunctor Y} (hG : G.IsGrp) (u : Y.P B)
    (hrep : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : Y.P T), (G T x ↔ ∃ h : B →ₐ[κ] T, P.map Y h u = x) ∧
      ∀ h h' : B →ₐ[κ] T, P.map Y h u = P.map Y h' u → h = h')
    (φ : B) (htan : ∀ h : B →ₐ[κ] DualNumber κ, h φ = 0)
    (hadd : ∀ (A : Type) [CommRing A] [Algebra κ A] (h₁ h₂ h₃ : B →ₐ[κ] A), P.map Y h₃ u = P.map Y h₁ u + P.map Y h₂ u →
      h₃ φ = h₁ φ + h₂ φ) (p : B →ₐ[κ] κ) :
    p φ = 0 ∧ ∃ T : B →ₐ[κ] B, P.map Y T u = u + P.map Y ((Algebra.ofId κ B).comp p) u ∧ T φ = φ := by
  have hp : p φ = 0 := by
    have h := htan ((Algebra.ofId κ (DualNumber κ)).comp p)
    simp only [AlgHom.comp_apply, Algebra.ofId_apply] at h
    exact (FaithfulSMul.algebraMap_eq_zero_iff κ (DualNumber κ)).1 h
  refine ⟨hp, ?_⟩
  have hu : G B u := (hrep B u).1.2 ⟨AlgHom.id κ B, points_map_id u⟩
  have hv : G B (P.map Y ((Algebra.ofId κ B).comp p) u) := (hrep B _).1.2 ⟨_, rfl⟩
  have hs : G B (u + P.map Y ((Algebra.ofId κ B).comp p) u) := by
    have h0 := (hG B).1
    have h1 := (hG B).2 _ _ h0 hv
    have h2 := (hG B).2 _ _ hu h1
    rwa [zero_sub, sub_neg_eq_add] at h2
  obtain ⟨T, hT⟩ := (hrep B _).1.1 hs
  refine ⟨T, hT, ?_⟩
  have e := hadd B (AlgHom.id κ B) ((Algebra.ofId κ B).comp p) T (by rw [hT, points_map_id])
  rw [e]; simp [hp]
set_option backward.isDefEq.respectTransparency false in
open TrivSqZeroExt in
theorem inv_der {G : PointSubfunctor Y} (hG : G.IsGrp) (u : Y.P B)
    (hrep : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : Y.P T), (G T x ↔ ∃ h : B →ₐ[κ] T, P.map Y h u = x) ∧
      ∀ h h' : B →ₐ[κ] T, P.map Y h u = P.map Y h' u → h = h')
    (φ : B) (htan : ∀ h : B →ₐ[κ] DualNumber κ, h φ = 0)
    (hadd : ∀ (A : Type) [CommRing A] [Algebra κ A] (h₁ h₂ h₃ : B →ₐ[κ] A), P.map Y h₃ u = P.map Y h₁ u + P.map Y h₂ u →
      h₃ φ = h₁ φ + h₂ φ) (e : B →ₐ[κ] κ) (he : P.map Y e u = 0) (t : B →ₐ[κ] DualNumber κ) (ht : ∀ b, (t b).fst = e b) :
    ∃ D : Derivation κ B B, D φ = 0 ∧ ∀ b, e (D b) = (t b).snd := by
  let inc : DualNumber κ →ₐ[κ] DualNumber B := lift (Algebra.ofId κ _)
    ((inrHom B B).restrictScalars κ ∘ₗ Algebra.linearMap κ B) (fun x y => inr_mul_inr B _ _)
    (fun r x => by rw [map_smul]; exact Algebra.smul_def (A := DualNumber B) r _)
    (fun r x => by rw [op_smul_eq_smul, map_smul, mul_comm]; exact Algebra.smul_def (A := DualNumber B) r _)
  let E : DualNumber B →ₐ[κ] DualNumber κ := lift ((inlAlgHom κ κ κ).comp e)
    ((inrHom κ κ).restrictScalars κ ∘ₗ e.toLinearMap) (fun x y => inr_mul_inr κ _ _)
    (fun r x => by ext <;> simp [mul_comm]) (fun r x => by ext <;> simp [mul_comm])
  have hu : G B u := (hrep B u).1.2 ⟨AlgHom.id κ B, points_map_id u⟩
  have hw : G _ (P.map Y (inlAlgHom κ B B) u) := (hrep _ _).1.2 ⟨_, rfl⟩
  have hv : G _ (P.map Y (inc.comp t) u) := (hrep _ _).1.2 ⟨_, rfl⟩
  have hs : G _ (P.map Y (inlAlgHom κ B B) u + P.map Y (inc.comp t) u) := by
    have h1 := (hG _).2 _ _ (hG _).1 hv
    have h2 := (hG _).2 _ _ hw h1
    rwa [zero_sub, sub_neg_eq_add] at h2
  obtain ⟨H, hH⟩ := (hrep _ _).1.1 hs
  have hφ : H φ = inl φ := by
    rw [hadd _ _ _ H hH]; simp [htan t]
  have hfst : (fstHom κ B B).comp H = AlgHom.id κ B := by
    refine (hrep B u).2 _ _ ?_
    rw [← UnitaryShimuraModels.FiniteSubgroupOrder.pmap_comp, hH, map_add, UnitaryShimuraModels.FiniteSubgroupOrder.pmap_comp, UnitaryShimuraModels.FiniteSubgroupOrder.pmap_comp, points_map_id]
    have e1 : (fstHom κ B B).comp (inlAlgHom κ B B) = AlgHom.id κ B := AlgHom.ext fun b => rfl
    have e2 : (fstHom κ B B).comp (inc.comp t) = (Algebra.ofId κ B).comp e := AlgHom.ext fun b => by
      simp [inc, lift_def, ht, IsScalarTower.algebraMap_apply κ B (DualNumber B), algebraMap_eq_inl]
    rw [e1, e2, ← UnitaryShimuraModels.FiniteSubgroupOrder.pmap_comp, he, map_zero, points_map_id, add_zero]
  have hE : E.comp H = t := by
    refine (hrep (DualNumber κ) (P.map Y t u)).2 _ _ ?_
    rw [← UnitaryShimuraModels.FiniteSubgroupOrder.pmap_comp, hH, map_add, UnitaryShimuraModels.FiniteSubgroupOrder.pmap_comp, UnitaryShimuraModels.FiniteSubgroupOrder.pmap_comp]
    have e1 : E.comp (inlAlgHom κ B B) = (inlAlgHom κ κ κ).comp e := AlgHom.ext fun b => by simp [E]
    have e2 : E.comp (inc.comp t) = t := by
      rw [← AlgHom.comp_assoc]
      have : E.comp inc = AlgHom.id κ _ := DualNumber.algHom_ext (by
        change E (inc (inr 1)) = inr 1
        simp only [inc, E, lift_apply_inr, LinearMap.comp_apply, Algebra.linearMap_apply, map_one,
          LinearMap.coe_restrictScalars, inrHom_apply, AlgHom.toLinearMap_apply])
      rw [this, AlgHom.id_comp]
    rw [e1, e2, ← UnitaryShimuraModels.FiniteSubgroupOrder.pmap_comp, he, map_zero, zero_add]
  have hfb : ∀ b, (H b).fst = b := fun b => congrArg (fun f : B →ₐ[κ] B => f b) hfst
  let Dl : B →ₗ[κ] B := ((sndHom B B).restrictScalars κ) ∘ₗ H.toLinearMap
  refine ⟨Derivation.mk' Dl (fun a b => ?_), ?_, fun b => ?_⟩
  · simp only [Dl, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, LinearMap.coe_restrictScalars,
      sndHom_apply, map_mul, snd_mul, hfb, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    ring
  · show (H φ).snd = 0
    rw [hφ]; rfl
  · have := congrArg (fun f : B →ₐ[κ] DualNumber κ => (f b).snd) hE
    simp only [AlgHom.comp_apply] at this
    rw [← this]
    simp [E, lift_def, Dl]
end alg
end TranslationInvariantDerivation
end UnitaryVanishing
end
end
