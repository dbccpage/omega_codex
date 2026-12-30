import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.Defs
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.GeometricData02
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.FixedPoints
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.Statement
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.HeckePolynomials
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.DegreeNormPower
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.LocalDivisionRamification
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.DedekindDomains.CompletionFiniteResidueField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.DedekindDomains.CompletionIntegersAdicComplete
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix
noncomputable section
namespace IwahoriModel
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints IsFrob Ord) 
open _root_.UnitaryShimuraModels.AbS
section
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}
def IsIntegralLocalVector (y : VLf u) : Prop := ∀ i, Valued.v (y i) ≤ 1
def HasBoundedDenominators (l r : ℕ) (δ : LocalGL₃ u) : Prop :=
  (∀ i j, Valued.v ((l : DefiniteUnitaryGroup.Ew E u) ^ r * δ.val i j) ≤ 1) ∧ ∀ i j, Valued.v ((l : DefiniteUnitaryGroup.Ew E u) ^ r * δ⁻¹.val i j) ≤ 1
def DegOne (u : AutomorphyLiftingStatement.Pl E) (l : ℕ) : Prop := UnitarySimilitudeShimura.qw u = l ∧ Valued.v (l : DefiniteUnitaryGroup.Ew E u) = WithZero.exp (-1 : ℤ)
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {κ : Type} [Field κ] {g : ℕ}
structure IsRed (L : SplitPlaceIdempotents O W) (w : W) (r : ℕ) (δ : LocalGL₃ u) {X Y : AbelianSchemeWithAction O κ g} (c : _root_.UnitaryShimuraModels.Cl.Pic X.X.A)
    (c' : _root_.UnitaryShimuraModels.Cl.Pic Y.X.A) (s₁ s₂ : VLf u →+ X.X.P κ) (s₁' s₂' : VLf u →+ Y.X.P κ) (φ : Hom X.X Y.X) : Prop where
  atPlace₃ : L.AtW w r c c' φ
  h₁ : ∀ y, Hom.app φ _ (s₁ (δ.val *ᵥ y)) = L.l ^ r • s₁' y
  h₂ : ∀ y, Hom.app φ _ (s₂ ((δ⁻¹.val)ᵀ *ᵥ y)) = L.l ^ r • s₂' y
  dv : (∀ i j, Valued.v (δ.val i j) ≤ 1) → L.DividesAtPlace w φ (L.mul X r)
  divisorCondition : (∀ i j, Valued.v (δ⁻¹.val i j) ≤ 1) → L.DividesAtPlace (L.c w) φ (L.mul X r)
  dg : ∀ a : ℕ, Valued.v ((L.l : DefiniteUnitaryGroup.Ew E u) ^ (2 * Rank.r * r) * δ⁻¹.val.det) = WithZero.exp (-(a : ℤ)) →
    L.HasKernelDegreeAtPlace w φ a ∧ L.HasKernelDegreeAtPlace (L.c w) φ (4 * Rank.r * r - a)
structure IsPrimaryPointsMarking (L : SplitPlaceIdempotents O W) (w : W) (X : AbelianSchemeWithAction O κ g) (s : VLf u →+ X.X.P κ) : Prop where
  int : ∀ y, IsIntegralLocalVector y → s y = 0
  pr : ∀ y, L.IsPrimaryPoint X w (s y)
  surj : ∀ (n : ℕ) (x : X.X.P κ), L.IsPrimaryPoint X w x → L.l ^ n • x = 0 → ∃ y, IsIntegralLocalVector (L.l ^ n • y) ∧ s y = x
def conn {A : Type} [AddCommGroup A] (s : VLf u →+ A) : Submodule (DefiniteUnitaryGroup.Ew E u) (VLf u) where
  carrier := {y | ∀ a : DefiniteUnitaryGroup.Ew E u, s (a • y) = 0}
  zero_mem' := fun a => by simp
  add_mem' := fun ha hb a => by rw [smul_add, map_add, ha, hb, add_zero]
  smul_mem' := fun a y hy b => by rw [smul_smul]; exact hy _
def perp (U : Submodule (DefiniteUnitaryGroup.Ew E u) (VLf u)) : Submodule (DefiniteUnitaryGroup.Ew E u) (VLf u) where
  carrier := {y | ∀ z ∈ U, y ⬝ᵥ z = 0}
  zero_mem' := fun z _ => by simp
  add_mem' := fun ha hb z hz => by rw [add_dotProduct, ha z hz, hb z hz, add_zero]
  smul_mem' := fun a y hy z hz => by rw [smul_dotProduct, hy z hz, smul_zero]
variable (κ g) in
structure ReductionSystem (L : SplitPlaceIdempotents O W) (w : W) (u : AutomorphyLiftingStatement.Pl E) (t : ℕ) where
  P : Type 1
  act : P → LocalGL₃ u → P
  act_one : ∀ p, act p 1 = p
  act_mul : ∀ p a b, act p (a * b) = act (act p a) b
  ob : P → AbelianSchemeWithAction O κ g
  c : ∀ p, _root_.UnitaryShimuraModels.Cl.Pic (ob p).X.A
  pol : ∀ p, IsPol (ob p) (c p) t
  rk : ∀ p, L.HasHeightAndDimension (ob p)
  s₁ : ∀ p, VLf u →+ (ob p).X.P κ
  s₂ : ∀ p, VLf u →+ (ob p).X.P κ
  sp₁ : ∀ p, IsPrimaryPointsMarking L w (ob p) (s₁ p)
  sp₂ : ∀ p, IsPrimaryPointsMarking L (L.c w) (ob p) (s₂ p)
  isog : ∀ p δ r, HasBoundedDenominators L.l r δ →
    ∃ φ, IsRed L w r δ (c p) (c (act p δ)) (s₁ p) (s₂ p) (s₁ (act p δ)) (s₂ (act p δ)) φ
namespace ReductionSystem
variable {L : SplitPlaceIdempotents O W} {w : W} {t : ℕ} (S : ReductionSystem κ g L w u t)
def W₂ (p : S.P) : Submodule (DefiniteUnitaryGroup.Ew E u) (VLf u) := conn (S.s₁ p)
def W₁ (p : S.P) : Submodule (DefiniteUnitaryGroup.Ew E u) (VLf u) := perp (conn (S.s₂ p))
abbrev Red (p : S.P) (δ : LocalGL₃ u) (r : ℕ) (φ : Hom (S.ob p).X (S.ob (S.act p δ)).X) : Prop :=
  IsRed L w r δ (S.c p) (S.c (S.act p δ)) (S.s₁ p) (S.s₂ p) (S.s₁ (S.act p δ)) (S.s₂ (S.act p δ)) φ
end ReductionSystem
end
namespace SG
variable {k : Type} [Field k] [NumberField k]
structure PELLocalDataAtPlace (D : Dat k) (L : SplitPlaceIdempotents D.O D.I) (j : D.I) {E : Type} [Field E] [NumberField E] (u : AutomorphyLiftingStatement.Pl E) where
  deg : DegOne u L.l
  ι₁ : VLf u →+ D.V
  ι₂ : VLf u →+ D.V
  Vo : Submodule ℚ D.V
  dec : ∀ y, ∃ a b, ∃ z ∈ Vo, y = ι₁ a + ι₂ b + z
  mem : ∀ a b, ∀ z ∈ Vo, ι₁ a + ι₂ b + z ∈ D.Λ ↔ IsIntegralLocalVector a ∧ IsIntegralLocalVector b ∧ z ∈ D.Λ
  pr₁ : ∀ a, ∃ n : ℕ, L.l ^ n • ι₁ a ∈ D.Λ ∧ (1 - L.e j) ^ n • ι₁ a ∈ D.Λ
  pr₂ : ∀ a, ∃ n : ℕ, L.l ^ n • ι₂ a ∈ D.Λ ∧ (1 - L.e (L.c j)) ^ n • ι₂ a ∈ D.Λ
  off : ∀ z ∈ Vo, ∃ b : D.O, L.IsUnitAtPlace j b ∧ L.IsUnitAtPlace (L.c j) b ∧ b • z ∈ D.Λ
  inc : LocalGL₃ u →* D.G
  inc₁ : ∀ δ a, inc δ • ι₁ a = ι₁ (δ.val *ᵥ a)
  inc₂ : ∀ δ a, inc δ • ι₂ a = ι₂ ((δ⁻¹.val)ᵀ *ᵥ a)
  inc₀ : ∀ δ, ∀ z ∈ Vo, inc δ • z = z
  sim : ∀ δ y y', D.ψ (inc δ • y) (inc δ • y') = D.ψ y y'
  cw : D.G →* LocalGL₃ u
  cw₁ : ∀ (γ : D.G) a, γ • ι₁ a = ι₁ ((cw γ).val *ᵥ a)
  cw₂ : ∀ γ : D.G, ∃ ν : DefiniteUnitaryGroup.Ew E u, ∀ a, γ • ι₂ a = ι₂ (ν • ((cw γ)⁻¹.val)ᵀ *ᵥ a)
  cw₀ : ∀ γ : D.G, ∀ z ∈ Vo, γ • z ∈ Vo
def OvL {D : Dat k} (L : SplitPlaceIdempotents D.O D.I) {R : Type} [CommRing R] [IsLocalRing R] (s : 𝓞 k →+* R) : Prop :=
  (L.l : R) ∈ maximalIdeal R ∧ (∀ j, L.c j = D.cI j) ∧ ∀ j j', s (D.τ j (L.e j')) - (if j = j' then 1 else 0) ∈ maximalIdeal R
variable {D : Dat k}
abbrev PObj.ob {t : ℕ} {T : Type} [CommRing T] (x : PObj D t T) : AbelianSchemeWithAction D.O T D.g := ⟨x.X, x.i⟩
abbrev PObj.cl {t : ℕ} {T : Type} [CommRing T] (x : PObj D t T) : _root_.UnitaryShimuraModels.Cl.Pic x.X.A := _root_.UnitaryShimuraModels.Cl.cl x.L x.inv
structure PointModel₂ {Ω : Type} [Field Ω] {𝒪 : ValuationSubring Ω} {s : 𝓞 k →+* Ω} {T : Type} [CommRing T] (ρ : T →+* 𝒪) (t : ℕ)
    (p : InfiniteLevelPoint D s) : Type 1 where
  u : PObj D t T
  gA : p.X.A ⟶ u.X.A
  bc : IsBC (𝒪.subtype.comp ρ) u.X p.X gA
  lin : ∀ b, Hom.m (End.h (p.i b)) ≫ gA = gA ≫ Hom.m (End.h (u.i b))
  pol : LocallyIsomorphicOnBase p.X (pb gA u.L) (tp p.L t)
  v : PObj D t (ResidueField 𝒪)
  gv : v.X.A ⟶ u.X.A
  bcv : u.IsPolarisedBaseChange ((residue 𝒪).comp ρ) v gv
  sp : D.V →+ v.X.P (ResidueField 𝒪)
  specialisation_spec : ∀ y, ∃ z : Sp 𝒪 ⟶ u.X.A, z ≫ u.X.f = spm ρ ∧ spm 𝒪.subtype ≫ z = (p.μ.η y).1 ≫ gA ∧
    spm (residue 𝒪) ≫ z = (sp y).1 ≫ gv
end SG
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix
noncomputable section
namespace IwahoriModel
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints IsFrob Ord KEq)
open _root_.UnitaryShimuraModels.AbS
def ReductionSystemSubspaces : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (E : Type) [Field E] [NumberField E] (u : AutomorphyLiftingStatement.Pl E) (w : W) (t : ℕ)
  (S : ReductionSystem κ g L w u t), (L.l : κ) = 0 → DegOne u L.l → ¬ L.l ∣ t → ∀ p : S.P,
  (∀ δ, S.W₁ (S.act p δ) = (S.W₁ p).comap δ.val.mulVecLin ∧ S.W₂ (S.act p δ) = (S.W₂ p).comap δ.val.mulVecLin) ∧
  (∀ y, S.s₁ p y = 0 ↔ ∃ a ∈ S.W₂ p, IsIntegralLocalVector (y - a)) ∧ (∀ y, S.s₂ p y = 0 ↔ ∃ a ∈ conn (S.s₂ p), IsIntegralLocalVector (y - a)) ∧
  (L.IsOrdinaryAtPlace₂ w (S.ob p) ↔ L.IsOrdinaryAtPlace₂ (L.c w) (S.ob p)) ∧
  (L.IsOrdinaryAtPlace₂ w (S.ob p) → S.W₁ p = S.W₂ p ∧ Module.finrank (DefiniteUnitaryGroup.Ew E u) (S.W₁ p) = Rank.r) ∧
  (¬ L.IsOrdinaryAtPlace₂ w (S.ob p) → S.W₁ p ≤ S.W₂ p ∧ Module.finrank (DefiniteUnitaryGroup.Ew E u) (S.W₁ p) + 1 ≤ Rank.r ∧
    Rank.r + 1 ≤ Module.finrank (DefiniteUnitaryGroup.Ew E u) (S.W₂ p))
def RSysEq : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (E : Type) [Field E] [NumberField E] (u : AutomorphyLiftingStatement.Pl E) (w : W) (t : ℕ)
  (S : ReductionSystem κ g L w u t), (L.l : κ) = 0 → DegOne u L.l → ¬ L.l ∣ t → ∀ (p : S.P) δ δ' r φ φ', HasBoundedDenominators L.l r δ → HasBoundedDenominators L.l r δ' → S.Red p δ r φ → S.Red p δ' r φ' →
  (L.IsOrdinaryAtPlace₂ w (S.ob p) → SameInv (S.W₁ p) (S.W₂ p) δ δ' → IsoBy (S.c _) (S.c _) φ φ') ∧
  (L.IsOrdinaryAtPlace₂ w (S.ob p) → δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ u (2 * Rank.r) Rank.r → r = 1 → (L.IsFrobeniusType w (S.c _) (S.c _) φ ↔ IsFLat (S.W₁ p) 1 δ))
def LatticesOfHeckeType : Prop := ∀ (E : Type) [Field E] [NumberField E] (u : AutomorphyLiftingStatement.Pl E) (l : ℕ), DegOne u l →
  (∀ δ : LocalGL₃ u, ∃ r, ∀ r' ≥ r, HasBoundedDenominators l r' δ) ∧
  (∀ j ≤ 2 * Rank.r, ∀ δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ u (2 * Rank.r) j, HasBoundedDenominators l 1 δ ∧ (∀ a b, Valued.v (δ.val a b) ≤ 1) ∧
    Valued.v ((l : DefiniteUnitaryGroup.Ew E u) ^ (2 * Rank.r * 1) * δ⁻¹.val.det) = WithZero.exp (-((2 * Rank.r - j : ℕ) : ℤ))) ∧
  ∀ U : Submodule (DefiniteUnitaryGroup.Ew E u) (VLf u), Module.finrank (DefiniteUnitaryGroup.Ew E u) U = Rank.r →
    (∀ δ, IsFLat U 1 δ → δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ u (2 * Rank.r) Rank.r) ∧ (∃ δ, IsFLat U 1 δ) ∧
    True
def OrdinaryCMPoints₂ : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], (L.l : κ) = 0 → ∀ (X : AbelianSchemeWithAction O κ g), L.HasHeightAndDimension X → Fintype.card W * Rank.r = g →
  ((∀ w, L.IsOrdinaryAtPlace₂ w X) ↔ Nat.card {x : X.X.P κ // L.l • x = 0} = L.l ^ g) ∧
  (∀ (Y : AbS κ g) (f : Hom X.X Y) (f' : Hom Y X.X) (n : ℕ), 0 < n → Hom.comp f' f = n • Hom.id X.X →
    Nat.card {x : X.X.P κ // L.l • x = 0} = Nat.card {x : Y.P κ // L.l • x = 0}) ∧
  ∀ (β : End X.X) (a N : ℤ) (d : X.X.Lie) (μ : κ), β * β - a • β + N • 1 = 0 → a ^ 2 < 4 * N → (L.l : ℤ) ∣ N →
    μ ≠ 0 → Lie.IsDifferentialOf d d (End.h β) (μ • LinearMap.id) → ∀ w, L.IsOrdinaryAtPlace₂ w X
namespace SG
def PolOf : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (t : ℕ) (T : Type) [CommRing T] [IsNoetherianRing T],
  (∀ x : PObj D t T, IsPol x.ob x.cl t) ∧
  (∀ (x y : PObj D t T) (φ : Hom x.X y.X) (m : ℕ), Mult x.cl y.cl φ m ↔ SameCl x.X (pb (Hom.m φ) y.L) (tp x.L m)) ∧
  (∀ (x y : PObj D t T) (θ : Hom x.X y.X), IsIso (Hom.m θ) → IsOrderLinearHom x.i y.i θ → Mult x.cl y.cl θ 1 → PObj.IsIsoBy x y θ) ∧
  ∀ (L : SplitPlaceIdempotents D.O D.I) (κ : Type) [Field κ] [IsAlgClosed κ] (s : 𝓞 k →+* κ) (X : AbelianSchemeWithAction D.O κ D.g), OvL L s →
    IsUnit (s D.dis) → KottwitzCondition D s X.X X.i → L.HasHeightAndDimension X ∧ ∀ (j : D.I) (d : X.X.Lie) (Dα : Module.End κ d.V),
      Lie.IsDifferentialOf d d (End.h (X.i D.α)) Dα → L.LieAlgebraPart j X d = LinearMap.ker (Dα - s (D.τ j D.α) • (1 : Module.End κ d.V))
def IsogenyAttachedCharZero : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (L : SplitPlaceIdempotents D.O D.I) (j : D.I) (E : Type) [Field E] [NumberField E]
  (u : AutomorphyLiftingStatement.Pl E) (lw : PELLocalDataAtPlace D L j u) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : 𝓞 k →+* Ω) (p p' : InfiniteLevelPoint D s) (δ : LocalGL₃ u) (r : ℕ), Rel (lw.inc δ) p p' → HasBoundedDenominators L.l r δ →
  (∃ φ : Hom p.X p'.X, IsOrderLinearHom p.i p'.i φ ∧ ∀ y, Hom.app φ _ (p.μ.η (lw.inc δ • y)) = p'.μ.η (L.l ^ r • y)) ∧
  ∀ φ : Hom p.X p'.X, (∀ y, Hom.app φ _ (p.μ.η (lw.inc δ • y)) = p'.μ.η (L.l ^ r • y)) →
    IsRed L j r δ (X := p.toPObj.ob) (Y := p'.toPObj.ob) p.toPObj.cl p'.toPObj.cl (p.μ.η.comp lw.ι₁) (p.μ.η.comp lw.ι₂)
      (p'.μ.η.comp lw.ι₁) (p'.μ.η.comp lw.ι₂) φ
def TypeIsogenyFromLattice : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (L : SplitPlaceIdempotents D.O D.I) (j : D.I) (E : Type) [Field E] [NumberField E]
  (u : AutomorphyLiftingStatement.Pl E) (lw : PELLocalDataAtPlace D L j u) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : 𝓞 k →+* Ω) (p p' : InfiniteLevelPoint D s) (φ : Hom p.X p'.X) (i : ℕ), IsUnit (s D.dis) → i ≤ 2 * Rank.r →
  L.AtW j 1 (X := p.toPObj.ob) (Y := p'.toPObj.ob) p.toPObj.cl p'.toPObj.cl φ →
  L.DividesAtPlace j (X := p.toPObj.ob) (Y₁ := p'.toPObj.ob) (Y₂ := p.toPObj.ob) φ (L.mul p.toPObj.ob 1) →
  Nat.card {x : p.X.P Ω // L.KernelAtPlace j (X := p.toPObj.ob) φ Ω x} = L.l ^ (2 * Rank.r - i) →
  ∃ δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ u (2 * Rank.r) i, ∃ a : D.G, (∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ) ∧ Rel (lw.inc δ * a) p p' ∧
    (∀ y, Hom.app φ _ (p.μ.η ((lw.inc δ * a) • y)) = p'.μ.η (L.l • y)) ∧
    (∀ y, y ∈ UnitarySimilitudeShimura.lat u (2 * Rank.r) δ ↔ Hom.app φ _ (p.μ.η (lw.ι₁ ((L.l : DefiniteUnitaryGroup.Ew E u)⁻¹ • y))) = 0) ∧
    L.IsIsogenyOfHeckeType j i (X := p.toPObj.ob) (Y := p'.toPObj.ob) p.toPObj.cl p'.toPObj.cl φ
def SpecializationMapOntoTorsion : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  (s : 𝓞 k →+* Ω) (𝒪 : ValuationSubring Ω) (T : Type) [CommRing T] [IsNoetherianRing T] [IsLocalRing T] (ρ : T →+* 𝒪)
  [IsLocalHom ρ] (t : ℕ) (p : InfiniteLevelPoint D s),
  (∀ (x : PObj D t T) (gA : p.X.A ⟶ x.X.A) (v : PObj D t (ResidueField 𝒪)) (gv : v.X.A ⟶ x.X.A),
    IsBC (𝒪.subtype.comp ρ) x.X p.X gA → x.IsPolarisedBaseChange ((residue 𝒪).comp ρ) v gv →
    ∃! sp : D.V →+ v.X.P (ResidueField 𝒪), ∀ y, ∃ z : Sp 𝒪 ⟶ x.X.A, z ≫ x.X.f = spm ρ ∧
      spm 𝒪.subtype ≫ z = (p.μ.η y).1 ≫ gA ∧ spm (residue 𝒪) ≫ z = (sp y).1 ≫ gv) ∧
  ∀ M : PointModel₂ ρ t p, (∀ (b : D.O) y, M.sp (b • y) = orderActionOnPoints M.v.i b (M.sp y)) ∧ (∀ y ∈ D.Λ, M.sp y = 0) ∧
    (∀ (n : ℕ) (x : M.v.X.P (ResidueField 𝒪)), 0 < n → n • x = 0 → ∃ y, n • y ∈ D.Λ ∧ M.sp y = x) ∧
    (∀ (n : ℕ) y, (n : ResidueField 𝒪) ≠ 0 → n • y ∈ D.Λ → M.sp y = 0 → y ∈ D.Λ) ∧
    ∀ (L : SplitPlaceIdempotents D.O D.I) (j : D.I) (E : Type) [Field E] [NumberField E] (u : AutomorphyLiftingStatement.Pl E) (lw : PELLocalDataAtPlace D L j u),
      IsPrimaryPointsMarking L j M.v.ob (M.sp.comp lw.ι₁) ∧ IsPrimaryPointsMarking L (L.c j) M.v.ob (M.sp.comp lw.ι₂)
def IsogenyReductionCommonRing : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (L : SplitPlaceIdempotents D.O D.I) (j : D.I) (E : Type) [Field E] [NumberField E]
  (u : AutomorphyLiftingStatement.Pl E) (lw : PELLocalDataAtPlace D L j u) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : 𝓞 k →+* Ω) (𝒪 : ValuationSubring Ω) (T : Type) [CommRing T] [IsNoetherianRing T] [IsLocalRing T]
  (ρ : T →+* 𝒪) [IsLocalHom ρ] (t : ℕ) (p p' : InfiniteLevelPoint D s) (M : PointModel₂ ρ t p) (M' : PointModel₂ ρ t p') (δ : LocalGL₃ u) (r : ℕ)
  (φ : Hom p.X p'.X) (φT : Hom M.u.X M'.u.X) (φv : Hom M.v.X M'.v.X), Function.Injective ρ → ¬ L.l ∣ t → 0 < t →
  Rel (lw.inc δ) p p' → HasBoundedDenominators L.l r δ → (∀ y, Hom.app φ _ (p.μ.η (lw.inc δ • y)) = p'.μ.η (L.l ^ r • y)) →
  Hom.m φ ≫ M'.gA = M.gA ≫ Hom.m φT → Hom.m φv ≫ M'.gv = M.gv ≫ Hom.m φT →
  (∀ y, Hom.app φv _ (M.sp (lw.inc δ • y)) = M'.sp (L.l ^ r • y)) ∧
  L.AtW j r (X := M.u.ob) (Y := M'.u.ob) M.u.cl M'.u.cl φT ∧
  IsRed L j r δ (X := M.v.ob) (Y := M'.v.ob) M.v.cl M'.v.cl (M.sp.comp lw.ι₁) (M.sp.comp lw.ι₂)
    (M'.sp.comp lw.ι₁) (M'.sp.comp lw.ι₂) φv
def ValuedInNumberField {Ω : Type} [Field Ω] [CharZero Ω] {𝒪 : ValuationSubring Ω} {T : Type} [CommRing T] (ρ : T →+* 𝒪) : Prop :=
  ∃ K : IntermediateField ℚ Ω, FiniteDimensional ℚ K ∧ ∀ x, (ρ x : Ω) ∈ K
def IsogenyReductionAlgebraicModels : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (L : SplitPlaceIdempotents D.O D.I) (j : D.I) (E : Type) [Field E] [NumberField E]
  (u : AutomorphyLiftingStatement.Pl E) (lw : PELLocalDataAtPlace D L j u) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : 𝓞 k →+* Ω) (𝒪 : ValuationSubring Ω) (T T' : Type) [CommRing T] [CommRing T'] (ρ : T →+* 𝒪) (ρ' : T' →+* 𝒪)
  (t : ℕ) (p p' : InfiniteLevelPoint D s) (M : PointModel₂ ρ t p) (M' : PointModel₂ ρ' t p') (δ : LocalGL₃ u) (r : ℕ), Algebra.IsAlgebraic ℚ Ω →
  (L.l : ResidueField 𝒪) = 0 → ValuedInNumberField ρ → ValuedInNumberField ρ' → ¬ L.l ∣ t → 0 < t → Rel (lw.inc δ) p p' → HasBoundedDenominators L.l r δ →
  ∃ φv : Hom M.v.X M'.v.X, (∀ y, Hom.app φv _ (M.sp (lw.inc δ • y)) = M'.sp (L.l ^ r • y)) ∧
    IsRed L j r δ (X := M.v.ob) (Y := M'.v.ob) M.v.cl M'.v.cl (M.sp.comp lw.ι₁) (M.sp.comp lw.ι₂)
      (M'.sp.comp lw.ι₁) (M'.sp.comp lw.ι₂) φv
end SG
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry
open scoped ComplexConjugate
noncomputable section
namespace IwahoriModel
section grp
variable (F : Type) [Field F] [NumberField F] [IsCMField F]
def GUa : Subgroup (GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) where
  carrier := {g | ∃ ν : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ, g.valᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * g.val = ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F)}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro a b ⟨μ, hμ⟩ ⟨ν, hν⟩
    refine ⟨μ * ν, ?_⟩
    rw [Units.val_mul, conjTranspose_mul, show b.valᴴ * a.valᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (a.val * b.val) =
      b.valᴴ * (a.valᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * a.val) * b.val by simp only [Matrix.mul_assoc], hμ, Matrix.mul_smul,
      Matrix.smul_mul, hν, smul_smul]
    simp [mul_comm]
  inv_mem' := by
    rintro a ⟨μ, hμ⟩
    refine ⟨μ⁻¹, ?_⟩
    have e : (a⁻¹).valᴴ * (a.valᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * a.val) * (a⁻¹).val = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
      have h1 : (a⁻¹).valᴴ * a.valᴴ = 1 := by
        rw [← conjTranspose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, conjTranspose_one]
      have h2 : a.val * (a⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc _ = ((a⁻¹).valᴴ * a.valᴴ) * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (a.val * (a⁻¹).val) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    rw [hμ, Matrix.mul_smul, Matrix.smul_mul] at e
    calc _ = (((μ⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • ((μ : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) •
          ((a⁻¹).valᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (a⁻¹).val) := by
          rw [smul_smul, ← Subring.coe_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]; simp
      _ = _ := by rw [e]
def GUq : Subgroup (GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) where
  carrier := {g | ∃ c : ℚ, 0 < c ∧ g.valᴴ * UnitaryLift.EvenFormMatrix Rank.r F * g.val = (c : F) • UnitaryLift.EvenFormMatrix Rank.r F}
  one_mem' := ⟨1, one_pos, by simp⟩
  mul_mem' := by
    rintro a b ⟨μ, h0, hμ⟩ ⟨ν, h1, hν⟩
    refine ⟨μ * ν, mul_pos h0 h1, ?_⟩
    rw [Units.val_mul, conjTranspose_mul, show b.valᴴ * a.valᴴ * UnitaryLift.EvenFormMatrix Rank.r F * (a.val * b.val) =
      b.valᴴ * (a.valᴴ * UnitaryLift.EvenFormMatrix Rank.r F * a.val) * b.val by simp only [Matrix.mul_assoc], hμ, Matrix.mul_smul,
      Matrix.smul_mul, hν, smul_smul]
    push_cast; ring_nf
  inv_mem' := by
    rintro a ⟨μ, h0, hμ⟩
    refine ⟨μ⁻¹, inv_pos.2 h0, ?_⟩
    have e : (a⁻¹).valᴴ * (a.valᴴ * UnitaryLift.EvenFormMatrix Rank.r F * a.val) * (a⁻¹).val = UnitaryLift.EvenFormMatrix Rank.r F := by
      have h1 : (a⁻¹).valᴴ * a.valᴴ = 1 := by
        rw [← conjTranspose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, conjTranspose_one]
      have h2 : a.val * (a⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc _ = ((a⁻¹).valᴴ * a.valᴴ) * UnitaryLift.EvenFormMatrix Rank.r F * (a.val * (a⁻¹).val) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    rw [hμ, Matrix.mul_smul, Matrix.smul_mul] at e
    have hμ' : (μ : F) ≠ 0 := by exact_mod_cast h0.ne'
    calc _ = ((μ⁻¹ : ℚ) : F) • (μ : F) • ((a⁻¹).valᴴ * UnitaryLift.EvenFormMatrix Rank.r F * (a⁻¹).val) := by
          rw [smul_smul]; push_cast; rw [inv_mul_cancel₀ hμ', one_smul]
      _ = _ := by rw [e]
end grp
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace IwahoriModel
namespace DegreeOnePlaceValuation
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ}

theorem v_coe (c : u.adicCompletionIntegers E) : Valued.v (c : DefiniteUnitaryGroup.Ew E u) ≤ 1 := c.2

theorem v_le_one_nat (n : ℕ) : Valued.v ((n : DefiniteUnitaryGroup.Ew E u)) ≤ 1 :=
  v_coe (u := u) (n : u.adicCompletionIntegers E) |>.trans_eq' (by simp)

theorem v_pow_l (hd : DegOne u l) (n : ℕ) : Valued.v ((l : DefiniteUnitaryGroup.Ew E u) ^ n) = WithZero.exp (-(n : ℤ)) := by
  rw [map_pow, hd.2, ← WithZero.exp_nsmul]; simp

theorem l_ne (hd : DegOne u l) : (l : DefiniteUnitaryGroup.Ew E u) ≠ 0 := fun h => by
  have := hd.2
  rw [h, map_zero] at this
  exact WithZero.exp_ne_zero this.symm

def primeUniformiser (_hd : DegOne u l) : u.adicCompletionIntegers E := (l : u.adicCompletionIntegers E)

theorem lam_coe (hd : DegOne u l) : ((primeUniformiser hd : u.adicCompletionIntegers E) : DefiniteUnitaryGroup.Ew E u) = l := by
  simp [primeUniformiser]

theorem lam_irr (hd : DegOne u l) : Irreducible (primeUniformiser hd) := by
  have hv : Valued.v ((primeUniformiser hd : u.adicCompletionIntegers E) : DefiniteUnitaryGroup.Ew E u) = WithZero.exp (-1 : ℤ) := by
    rw [lam_coe]; exact hd.2
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := (HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one).1 hu
    rw [hv] at this
    have h2 := WithZero.exp_eq_one.1 this
    omega
  · have h1 : Valued.v ((a : DefiniteUnitaryGroup.Ew E u)) * Valued.v (b : DefiniteUnitaryGroup.Ew E u) = WithZero.exp (-1 : ℤ) := by
      rw [← map_mul, ← Subring.coe_mul, ← hab, hv]
    by_contra hn
    rw [not_or] at hn
    have key : ∀ c : u.adicCompletionIntegers E, ¬ IsUnit c → Valued.v (c : DefiniteUnitaryGroup.Ew E u) ≠ 0 →
        Valued.v (c : DefiniteUnitaryGroup.Ew E u) ≤ WithZero.exp (-1 : ℤ) := by
      intro c hc h0
      have ne1 : Valued.v (c : DefiniteUnitaryGroup.Ew E u) ≠ 1 :=
        fun h => hc ((HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one).2 h)
      have h3 : WithZero.exp (WithZero.log (Valued.v (c : DefiniteUnitaryGroup.Ew E u))) < WithZero.exp (0 : ℤ) := by
        rw [WithZero.exp_log h0, WithZero.exp_zero]
        exact lt_of_le_of_ne c.2 ne1
      have h4 := WithZero.exp_lt_exp.1 h3
      rw [← WithZero.exp_log h0]
      exact WithZero.exp_le_exp.2 (by omega)
    have ha0 : Valued.v (a : DefiniteUnitaryGroup.Ew E u) ≠ 0 := fun h => by
      rw [h, zero_mul] at h1; exact WithZero.exp_ne_zero h1.symm
    have hb0 : Valued.v (b : DefiniteUnitaryGroup.Ew E u) ≠ 0 := fun h => by
      rw [h, mul_zero] at h1; exact WithZero.exp_ne_zero h1.symm
    have h5 := mul_le_mul' (key a hn.1 ha0) (key b hn.2 hb0)
    rw [h1, ← WithZero.exp_add, WithZero.exp_le_exp] at h5
    omega

theorem res_nat (hd : DegOne u l) (hp : l.Prime) (r : ResidueField (u.adicCompletionIntegers E)) :
    ∃ m : ℕ, (m : ResidueField (u.adicCompletionIntegers E)) = r := by
  haveI := Fact.mk hp
  haveI := DefiniteUnitaryGroup.res_fin u
  have h0 : (l : ResidueField (u.adicCompletionIntegers E)) = 0 := by
    have : residue (u.adicCompletionIntegers E) (primeUniformiser hd) = 0 := by
      rw [residue_eq_zero_iff, (lam_irr hd).maximalIdeal_eq]
      exact Ideal.mem_span_singleton_self _
    simpa [primeUniformiser] using this
  haveI : CharP (ResidueField (u.adicCompletionIntegers E)) l := (CharP.charP_iff_prime_eq_zero hp).2 h0
  have hc : Nat.card (ResidueField (u.adicCompletionIntegers E)) = l := by
    rw [AutomorphyLiftingStatement.card_res u, ← hd.1, UnitarySimilitudeShimura.qw, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hb : Function.Bijective (ZMod.castHom (dvd_refl l) (ResidueField (u.adicCompletionIntegers E))) := by
    refine Function.Injective.bijective_of_nat_card_le (RingHom.injective _) ?_
    rw [hc, Nat.card_zmod]
  obtain ⟨z, rfl⟩ := hb.2 r
  exact ⟨z.val, by simp⟩

theorem approx (hd : DegOne u l) (hp : l.Prime) (c : u.adicCompletionIntegers E) (N : ℕ) :
    ∃ (n : ℕ) (c' : u.adicCompletionIntegers E), c = n + (l : u.adicCompletionIntegers E) ^ N * c' := by
  induction N with
  | zero => exact ⟨0, c, by simp⟩
  | succ N ih =>
    obtain ⟨n, c', rfl⟩ := ih
    obtain ⟨m, hm⟩ := res_nat hd hp (residue _ c')
    have h1 : c' - m ∈ maximalIdeal (u.adicCompletionIntegers E) := by
      rw [← residue_eq_zero_iff, map_sub, ← hm, map_natCast, sub_self]
    rw [(lam_irr hd).maximalIdeal_eq, Ideal.mem_span_singleton] at h1
    obtain ⟨d, hd'⟩ := h1
    refine ⟨n + l ^ N * m, d, ?_⟩
    have : c' = m + (l : u.adicCompletionIntegers E) * d := by
      have e : primeUniformiser hd = (l : u.adicCompletionIntegers E) := rfl
      rw [← e, ← hd']; ring
    rw [this]; push_cast; ring

theorem isIntegralLocalVector_nsmul {y : VLf u} (hy : IsIntegralLocalVector y) (n : ℕ) : IsIntegralLocalVector (n • y) := fun i => by
  rw [Pi.smul_apply, nsmul_eq_mul, map_mul]
  exact mul_le_one' (v_le_one_nat n) (hy i)

theorem isIntegralLocalVector_add {y z : VLf u} (hy : IsIntegralLocalVector y) (hz : IsIntegralLocalVector z) : IsIntegralLocalVector (y + z) := fun i =>
  (Valuation.map_add _ _ _).trans (max_le (hy i) (hz i))

theorem isIntegralLocalVector_sub {y z : VLf u} (hy : IsIntegralLocalVector y) (hz : IsIntegralLocalVector z) : IsIntegralLocalVector (y - z) := fun i =>
  (Valuation.map_sub _ _ _).trans (max_le (hy i) (hz i))

theorem clear_one (hd : DegOne u l) (c : DefiniteUnitaryGroup.Ew E u) : ∃ N : ℕ, Valued.v ((l ^ N : ℕ) • c) ≤ 1 := by
  by_cases hc : c = 0
  · exact ⟨0, by simp [hc]⟩
  have h0 : Valued.v c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  refine ⟨(WithZero.log (Valued.v c)).toNat, ?_⟩
  rw [nsmul_eq_mul, Nat.cast_pow, map_mul, v_pow_l hd]
  nth_rw 2 [← WithZero.exp_log h0]
  rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

theorem clear (hd : DegOne u l) (y : VLf u) : ∃ N : ℕ, IsIntegralLocalVector ((l ^ N : ℕ) • y) := by
  choose N hN using fun i => clear_one hd (y i)
  refine ⟨∑ i, N i, fun i => ?_⟩
  have : ∑ j, N j = (∑ j, N j - N i) + N i :=
    (Nat.sub_add_cancel (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))).symm
  rw [this, pow_add, mul_smul, Pi.smul_apply, Pi.smul_apply]
  rw [nsmul_eq_mul, map_mul]
  exact mul_le_one' (v_le_one_nat _) (hN i)

variable {A : Type} [AddCommGroup A]

def kernelIntegerSubmodule (hd : DegOne u l) (hp : l.Prime) (s : VLf u →+ A) (hint : ∀ y, IsIntegralLocalVector y → s y = 0) :
    Submodule (u.adicCompletionIntegers E) (Fin (2 * Rank.r) → DefiniteUnitaryGroup.Ew E u) where
  carrier := {y | s y = 0}
  zero_mem' := map_zero s
  add_mem' := fun {a b} ha hb => by
    show s (a + b) = 0
    rw [map_add, show s a = 0 from ha, show s b = 0 from hb, add_zero]
  smul_mem' := fun a y hy => by
    obtain ⟨N, hN⟩ := clear hd y
    obtain ⟨n, c', e⟩ := approx hd hp a N
    have h : a • y = n • y + (c' • ((l ^ N : ℕ) • y)) := by
      funext i
      show a • y i = n • y i + c' • ((l ^ N : ℕ) • y i)
      simp only [nsmul_eq_mul]
      simp only [Algebra.smul_def, e]
      simp only [map_add, map_mul, map_natCast, map_pow, Nat.cast_pow]
      ring
    have hI : IsIntegralLocalVector (c' • ((l ^ N : ℕ) • y)) := fun i => by
      rw [Pi.smul_apply, Algebra.smul_def, map_mul]
      exact mul_le_one' c'.2 (hN i)
    show s (a • y) = 0
    rw [h, map_add, map_nsmul, show s y = 0 from hy, smul_zero, zero_add]
    exact hint _ hI

theorem ker_eq (hd : DegOne u l) (hp : l.Prime) (s : VLf u →+ A) (hint : ∀ y, IsIntegralLocalVector y → s y = 0)
    (hdiv : ∀ y, s y = 0 → ∃ y', s y' = 0 ∧ ∃ z, IsIntegralLocalVector z ∧ y = l • y' + z) (y : VLf u) :
    s y = 0 ↔ ∃ a ∈ conn s, IsIntegralLocalVector (y - a) := by
  haveI := HeightOneSpectrum.finite_residueField_adicCompletionIntegers (R := 𝓞 E) E u
  haveI := HeightOneSpectrum.isAdicComplete_adicCompletionIntegers (R := 𝓞 E) E u
  obtain ⟨W, h1, h2, -⟩ := UnitaryShimuraModels.divSub_holds (u.adicCompletionIntegers E) (DefiniteUnitaryGroup.Ew E u) (2 * Rank.r) (primeUniformiser hd) (kernelIntegerSubmodule hd hp s hint)
    (lam_irr hd) (fun z => hint _ fun i => v_coe (z i)) (fun y hy => by
      obtain ⟨y', hy', z, hz, e⟩ := hdiv y hy
      refine ⟨y', hy', fun i => ⟨z i, hz i⟩, ?_⟩
      funext i
      have h := congrFun e i
      change y i = l • y' i + z i at h
      show y i = primeUniformiser hd • y' i + z i
      rw [h, nsmul_eq_mul, Algebra.smul_def,
        show algebraMap (u.adicCompletionIntegers E) (DefiniteUnitaryGroup.Ew E u) (primeUniformiser hd) = (l : DefiniteUnitaryGroup.Ew E u) from lam_coe hd])
  have hW : ∀ a, a ∈ W ↔ a ∈ conn s := fun a => h1 a
  constructor
  · intro hy
    obtain ⟨a, ha, z, e⟩ := (h2 y).1 hy
    refine ⟨a, (hW a).1 ha, ?_⟩
    rw [e, add_sub_cancel_left]
    exact fun i => v_coe (z i)
  · rintro ⟨a, ha, hz⟩
    have h3 : s a = 0 := by simpa using (show a ∈ conn s from ha) 1
    rw [← sub_add_cancel y a, map_add, hint _ hz, h3, add_zero]
end DegreeOnePlaceValuation
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace IwahoriModel
namespace AdaptedIntegralMatrices
open DegreeOnePlaceValuation
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ}

def IsIntegralLocalMatrix (B : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u)) : Prop := ∀ i j, Valued.v (B i j) ≤ 1

structure Adapted (U : Submodule (DefiniteUnitaryGroup.Ew E u) (VLf u)) (B B' : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u)) (I : Finset (Fin (2 * Rank.r))) :
    Prop where
  ib : IsIntegralLocalMatrix B
  ib' : IsIntegralLocalMatrix B'
  m1 : B * B' = 1
  mem : ∀ y, y ∈ U ↔ ∀ i, i ∉ I → (B' *ᵥ y) i = 0

theorem Adapted.m2 {U : Submodule (DefiniteUnitaryGroup.Ew E u) (VLf u)} {B B' : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u)} {I : Finset (Fin (2 * Rank.r))}
    (h : Adapted U B B' I) : B' * B = 1 := mul_eq_one_comm.1 h.m1

def embL : (Fin (2 * Rank.r) → u.adicCompletionIntegers E) →ₗ[u.adicCompletionIntegers E] (Fin (2 * Rank.r) → DefiniteUnitaryGroup.Ew E u) :=
  LinearMap.compLeft (Algebra.linearMap _ _) _

theorem em_mulVec (P : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (u.adicCompletionIntegers E)) (z : Fin (2 * Rank.r) → u.adicCompletionIntegers E) :
    (P.map (algebraMap _ (DefiniteUnitaryGroup.Ew E u))) *ᵥ (embL z) = embL (P *ᵥ z) := by
  funext i
  simp only [embL, LinearMap.compLeft_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply,
    Algebra.linearMap_apply, map_sum, map_mul]

theorem exists_adapted (U : Submodule (DefiniteUnitaryGroup.Ew E u) (VLf u)) : ∃ B B' I, Adapted U B B' I := by
  let 𝒪 := u.adicCompletionIntegers E
  let N : Submodule 𝒪 (Fin (2 * Rank.r) → 𝒪) := (U.restrictScalars 𝒪).comap embL
  obtain ⟨n, S⟩ := Submodule.smithNormalForm (Pi.basisFun 𝒪 (Fin (2 * Rank.r))) N
  let P := (Pi.basisFun 𝒪 (Fin (2 * Rank.r))).toMatrix S.bM
  let P' := S.bM.toMatrix (Pi.basisFun 𝒪 (Fin (2 * Rank.r)))
  have e1 : P * P' = 1 := Module.Basis.toMatrix_mul_toMatrix_flip _ _
  have hrep : ∀ z, P' *ᵥ z = S.bM.repr z := fun z => by
    have e := Module.Basis.toMatrix_mulVec_repr (Pi.basisFun 𝒪 (Fin (2 * Rank.r))) S.bM z
    have e' : ⇑((Pi.basisFun 𝒪 (Fin (2 * Rank.r))).repr z) = z := by ext i; simp
    rw [e'] at e
    exact e
  have hmem : ∀ j, embL (S.bM (S.f j)) ∈ U := fun j => by
    have h1 : (S.bN j : Fin (2 * Rank.r) → 𝒪) ∈ N := (S.bN j).2
    rw [S.snf, Submodule.mem_comap, map_smul] at h1
    have ha : S.a j ≠ 0 := fun h => by
      have := S.snf j
      rw [h, zero_smul] at this
      exact S.bN.ne_zero j (Subtype.ext this)
    have ha' : algebraMap 𝒪 (DefiniteUnitaryGroup.Ew E u) (S.a j) ≠ 0 := fun h =>
      ha (IsFractionRing.injective 𝒪 (DefiniteUnitaryGroup.Ew E u) (by rw [h, map_zero]))
    have h2 : (algebraMap 𝒪 (DefiniteUnitaryGroup.Ew E u) (S.a j)) • embL (S.bM (S.f j)) ∈ U := by
      rw [algebraMap_smul]; exact h1
    exact (U.smul_mem_iff ha').1 h2
  have hN : ∀ z, z ∈ N → ∀ i, i ∉ Finset.univ.map S.f → S.bM.repr z i = 0 := fun z hz i hi => by
    have e := S.bN.sum_repr ⟨z, hz⟩
    have e' : z = ∑ j, (S.bN.repr ⟨z, hz⟩ j * S.a j) • S.bM (S.f j) := by
      have := congrArg Subtype.val e
      simp only [Submodule.coe_sum, Submodule.coe_smul, S.snf, smul_smul] at this
      exact this.symm
    rw [e', map_sum]
    simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, Finsupp.single_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg, smul_zero]
    rintro rfl
    exact hi (Finset.mem_map_of_mem _ (Finset.mem_univ j))
  have hM : ∀ z, (∀ i, i ∉ Finset.univ.map S.f → S.bM.repr z i = 0) → embL z ∈ U := fun z hz => by
    rw [← S.bM.sum_repr z, map_sum]
    refine U.sum_mem fun i _ => ?_
    by_cases hi : i ∈ Finset.univ.map S.f
    · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
      rw [map_smul, ← algebraMap_smul (DefiniteUnitaryGroup.Ew E u)]
      exact U.smul_mem _ (hmem j)
    · rw [hz i hi, zero_smul, map_zero]; exact U.zero_mem
  refine ⟨P.map (algebraMap 𝒪 _), P'.map (algebraMap 𝒪 _), Finset.univ.map S.f,
    fun i j => v_coe _, fun i j => v_coe _, ?_, fun y => ?_⟩
  · rw [← Matrix.map_mul, e1, Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors 𝒪) y
  choose z hz using hc
  have hc0 : algebraMap 𝒪 (DefiniteUnitaryGroup.Ew E u) c.1 ≠ 0 := fun h =>
    nonZeroDivisors.ne_zero c.2 (IsFractionRing.injective 𝒪 (DefiniteUnitaryGroup.Ew E u) (by rw [h, map_zero]))
  have hy : embL z = algebraMap 𝒪 (DefiniteUnitaryGroup.Ew E u) c.1 • y := by
    funext i
    simpa [embL, Algebra.smul_def] using hz i
  have hB : P'.map (algebraMap 𝒪 _) *ᵥ embL z = algebraMap 𝒪 (DefiniteUnitaryGroup.Ew E u) c.1 • (P'.map (algebraMap 𝒪 _) *ᵥ y) := by
    rw [hy, Matrix.mulVec_smul]
  have hR : ∀ i, (P'.map (algebraMap 𝒪 _) *ᵥ y) i = 0 ↔ S.bM.repr z i = 0 := fun i => by
    have h1 := congrFun hB i
    rw [em_mulVec, hrep] at h1
    have h2 : algebraMap 𝒪 (DefiniteUnitaryGroup.Ew E u) (S.bM.repr z i) =
      algebraMap 𝒪 (DefiniteUnitaryGroup.Ew E u) c.1 * (P'.map (algebraMap 𝒪 _) *ᵥ y) i := by simpa [embL] using h1
    rw [← (IsFractionRing.injective 𝒪 (DefiniteUnitaryGroup.Ew E u)).eq_iff, map_zero, h2, mul_eq_zero]
    simp
  constructor
  · intro h i hi
    rw [hR]
    refine hN z ?_ i hi
    show embL z ∈ U
    rw [hy]
    exact U.smul_mem _ h
  · intro h
    have := hM z fun i hi => (hR i).1 (h i hi)
    rw [hy] at this
    exact (U.smul_mem_iff hc0).1 this

section
variable {U : Submodule (DefiniteUnitaryGroup.Ew E u) (VLf u)} {B B' : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u)} {I : Finset (Fin (2 * Rank.r))}

theorem dot_mulVec (B : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u)) (y z : VLf u) : y ⬝ᵥ (B *ᵥ z) = (Bᵀ *ᵥ y) ⬝ᵥ z := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

theorem mulVec_cancel (h : Adapted U B B' I) (y : VLf u) : B *ᵥ (B' *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, h.m1, Matrix.one_mulVec]

theorem mulVec_cancel' (h : Adapted U B B' I) (y : VLf u) : B' *ᵥ (B *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, h.m2, Matrix.one_mulVec]

theorem Adapted.perp (h : Adapted U B B' I) : Adapted (IwahoriModel.perp U) B'ᵀ Bᵀ Iᶜ where
  ib := fun i j => h.ib' j i
  ib' := fun i j => h.ib j i
  m1 := by rw [← Matrix.transpose_mul, h.m1, Matrix.transpose_one]
  mem := fun y => by
    constructor
    · intro hy i hi
      have hc : B *ᵥ Pi.single i 1 ∈ U := (h.mem _).2 fun j hj => by
        rw [mulVec_cancel' h, Pi.single_apply, if_neg]
        rintro rfl
        exact hj (by simpa using hi)
      have := hy _ hc
      rw [dot_mulVec, dotProduct_single, mul_one] at this
      exact this
    · intro hy z hz
      rw [← mulVec_cancel h z, dot_mulVec]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i ∈ I
      · rw [hy i (by simpa using hi), zero_mul]
      · rw [(h.mem z).1 hz i hi, mul_zero]

theorem perp_perp (U : Submodule (DefiniteUnitaryGroup.Ew E u) (VLf u)) : IwahoriModel.perp (IwahoriModel.perp U) = U := by
  obtain ⟨B, B', I, h⟩ := exists_adapted U
  have h2 := h.perp.perp
  simp only [Matrix.transpose_transpose, compl_compl] at h2
  ext y
  rw [h2.mem, h.mem]

def supp (I : Finset (Fin (2 * Rank.r))) : Submodule (DefiniteUnitaryGroup.Ew E u) (VLf u) where
  carrier := {v | ∀ i, i ∉ I → v i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun ha hb i hi => by rw [Pi.add_apply, ha i hi, hb i hi, add_zero]
  smul_mem' := fun c v hv i hi => by rw [Pi.smul_apply, hv i hi, smul_zero]

theorem finrank_supp (I : Finset (Fin (2 * Rank.r))) : Module.finrank (DefiniteUnitaryGroup.Ew E u) (supp (u := u) I) = I.card := by
  classical
  let e : (supp (u := u) I) ≃ₗ[DefiniteUnitaryGroup.Ew E u] (I → DefiniteUnitaryGroup.Ew E u) :=
    { toFun := fun v i => v.1 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun a => ⟨fun i => if h : i ∈ I then a ⟨i, h⟩ else 0, fun i hi => by simp [hi]⟩
      left_inv := fun v => by
        ext i
        by_cases h : i ∈ I
        · simp [h]
        · simp [h, v.2 i h]
      right_inv := fun a => by ext i; simp }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

theorem Adapted.finrank (h : Adapted U B B' I) : Module.finrank (DefiniteUnitaryGroup.Ew E u) U = I.card := by
  rw [← finrank_supp (u := u) I]
  let e : U ≃ₗ[DefiniteUnitaryGroup.Ew E u] (supp (u := u) I) :=
    { toFun := fun y => ⟨B' *ᵥ y.1, (h.mem y.1).1 y.2⟩
      map_add' := fun a b => Subtype.ext (by simp [Matrix.mulVec_add])
      map_smul' := fun c a => Subtype.ext (by simp [Matrix.mulVec_smul])
      invFun := fun v => ⟨B *ᵥ v.1, (h.mem _).2 fun i hi => by rw [mulVec_cancel' h]; exact v.2 i hi⟩
      left_inv := fun y => Subtype.ext (mulVec_cancel h y.1)
      right_inv := fun v => Subtype.ext (mulVec_cancel' h v.1) }
  exact e.finrank_eq

theorem int_mul {A C : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u)} (hA : IsIntegralLocalMatrix A) (hC : IsIntegralLocalMatrix C) : IsIntegralLocalMatrix (A * C) := fun i j => by
  rw [Matrix.mul_apply]
  exact Valuation.map_sum_le _ fun k _ => by
    rw [map_mul]; exact mul_le_one' (hA i k) (hC k j)

theorem int_mulVec {A : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u)} {y : VLf u} (hA : IsIntegralLocalMatrix A) (hy : IsIntegralLocalVector y) :
    IsIntegralLocalVector (A *ᵥ y) := fun i => by
  show Valued.v (∑ k, A i k * y k) ≤ 1
  exact Valuation.map_sum_le _ fun k _ => by
    rw [map_mul]; exact mul_le_one' (hA i k) (hy k)

def primePowerDiagonal (l : ℕ) (J : Finset (Fin (2 * Rank.r))) (n : ℕ) : Fin (2 * Rank.r) → DefiniteUnitaryGroup.Ew E u := fun i => if i ∈ J then 1 else (l : DefiniteUnitaryGroup.Ew E u) ^ n

theorem primePowerDiagonal_mul_inv (hd : DegOne u l) (J : Finset (Fin (2 * Rank.r))) (n : ℕ) (i : Fin (2 * Rank.r)) :
    primePowerDiagonal (u := u) l J n i * (primePowerDiagonal l J n i)⁻¹ = 1 := by
  refine mul_inv_cancel₀ ?_
  unfold primePowerDiagonal
  split_ifs
  · exact one_ne_zero
  · exact pow_ne_zero _ (l_ne hd)

def glDiag (hd : DegOne u l) (m1 : B * B' = 1) (J : Finset (Fin (2 * Rank.r))) (n : ℕ) : LocalGL₃ u where
  val := B * Matrix.diagonal (primePowerDiagonal l J n) * B'
  inv := B * Matrix.diagonal (fun i => (primePowerDiagonal l J n i)⁻¹) * B'
  val_inv := by
    have m2 := mul_eq_one_comm.1 m1
    calc _ = B * (Matrix.diagonal (primePowerDiagonal l J n) * (B' * B) * Matrix.diagonal (fun i => (primePowerDiagonal l J n i)⁻¹)) * B' := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [m2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          simp only [primePowerDiagonal_mul_inv hd, Matrix.diagonal_one, Matrix.mul_one, m1]
  inv_val := by
    have m2 := mul_eq_one_comm.1 m1
    calc _ = B * (Matrix.diagonal (fun i => (primePowerDiagonal l J n i)⁻¹) * (B' * B) * Matrix.diagonal (primePowerDiagonal l J n)) * B' := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [m2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          simp only [mul_comm _ (primePowerDiagonal l J n _), primePowerDiagonal_mul_inv hd, Matrix.diagonal_one, Matrix.mul_one, m1]

end

end AdaptedIntegralMatrices
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace IwahoriModel
namespace DiagonalLatticeDivisibility
open DegreeOnePlaceValuation AdaptedIntegralMatrices
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ}
  {U : Submodule (DefiniteUnitaryGroup.Ew E u) (VLf u)} {B B' : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u)} {I : Finset (Fin (2 * Rank.r))}

theorem int_diag {d : Fin (2 * Rank.r) → DefiniteUnitaryGroup.Ew E u} (h : ∀ i, Valued.v (d i) ≤ 1) : IsIntegralLocalMatrix (Matrix.diagonal d) := fun i j => by
  by_cases e : i = j
  · subst e; simpa using h i
  · simp [Matrix.diagonal_apply_ne _ e]

theorem primePowerDiagonal_integral (hd : DegOne u l) (J : Finset (Fin (2 * Rank.r))) (n : ℕ) (i : Fin (2 * Rank.r)) : Valued.v (primePowerDiagonal (u := u) l J n i) ≤ 1 := by
  unfold primePowerDiagonal
  split_ifs
  · simp
  · rw [v_pow_l hd, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega

theorem v_inv_le (hd : DegOne u l) (J : Finset (Fin (2 * Rank.r))) (n : ℕ) (i : Fin (2 * Rank.r)) :
    Valued.v ((l : DefiniteUnitaryGroup.Ew E u) ^ n * (primePowerDiagonal (u := u) l J n i)⁻¹) ≤ 1 := by
  unfold primePowerDiagonal
  split_ifs
  · rw [inv_one, mul_one, v_pow_l hd, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  · rw [mul_inv_cancel₀ (pow_ne_zero _ (l_ne hd)), map_one]

theorem gl_val (hd : DegOne u l) (m1 : B * B' = 1) (J : Finset (Fin (2 * Rank.r))) (n : ℕ) :
    (glDiag hd m1 J n).val = B * Matrix.diagonal (primePowerDiagonal l J n) * B' := rfl

theorem gl_inv (hd : DegOne u l) (m1 : B * B' = 1) (J : Finset (Fin (2 * Rank.r))) (n : ℕ) :
    (glDiag hd m1 J n)⁻¹.val = B * Matrix.diagonal (fun i => (primePowerDiagonal l J n i)⁻¹) * B' := rfl

theorem gl_int (hd : DegOne u l) (h : Adapted U B B' I) (J : Finset (Fin (2 * Rank.r))) (n : ℕ) :
    IsIntegralLocalMatrix (glDiag hd h.m1 J n).val := by
  rw [gl_val]
  exact int_mul (int_mul h.ib (int_diag (primePowerDiagonal_integral hd J n))) h.ib'

theorem gl_inv_smul (hd : DegOne u l) (h : Adapted U B B' I) (J : Finset (Fin (2 * Rank.r))) (n : ℕ) :
    IsIntegralLocalMatrix (((l : DefiniteUnitaryGroup.Ew E u) ^ n) • (glDiag hd h.m1 J n)⁻¹.val) := by
  have e : ((l : DefiniteUnitaryGroup.Ew E u) ^ n) • (glDiag hd h.m1 J n)⁻¹.val =
      B * Matrix.diagonal (fun i => (l : DefiniteUnitaryGroup.Ew E u) ^ n * (primePowerDiagonal l J n i)⁻¹) * B' := by
    have d : Matrix.diagonal (fun i => (l : DefiniteUnitaryGroup.Ew E u) ^ n * (primePowerDiagonal l J n i)⁻¹) =
        ((l : DefiniteUnitaryGroup.Ew E u) ^ n) • Matrix.diagonal (fun i => (primePowerDiagonal (u := u) l J n i)⁻¹) := by
      ext i j
      by_cases e : i = j
      · subst e; simp
      · simp [Matrix.diagonal_apply_ne _ e]
    rw [gl_inv, d, Matrix.mul_smul, Matrix.smul_mul]
  rw [e]
  exact int_mul (int_mul h.ib (int_diag (v_inv_le hd J n))) h.ib'

theorem smul_int {A : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u)} (hd : DegOne u l) (hA : IsIntegralLocalMatrix A) (n : ℕ) :
    IsIntegralLocalMatrix (((l : DefiniteUnitaryGroup.Ew E u) ^ n) • A) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, v_pow_l hd]
  exact mul_le_one' (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega) (hA i j)

theorem hasBoundedDenominators_glDiag (hd : DegOne u l) (h : Adapted U B B' I) (J : Finset (Fin (2 * Rank.r))) (n : ℕ) :
    HasBoundedDenominators l n (glDiag hd h.m1 J n) :=
  ⟨fun i j => smul_int hd (gl_int hd h J n) n i j, fun i j => gl_inv_smul hd h J n i j⟩

theorem hasBoundedDenominators_inv {δ : LocalGL₃ u} {r : ℕ} (h : HasBoundedDenominators l r δ) : HasBoundedDenominators l r δ⁻¹ :=
  ⟨h.2, fun i j => by simpa using h.1 i j⟩

theorem gl_det (hd : DegOne u l) (h : Adapted U B B' I) (J : Finset (Fin (2 * Rank.r))) (n : ℕ) :
    (glDiag hd h.m1 J n).val.det = (l : DefiniteUnitaryGroup.Ew E u) ^ (n * Jᶜ.card) := by
  have h2 : B'.det * B.det = 1 := by rw [← Matrix.det_mul, h.m2, Matrix.det_one]
  rw [gl_val, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_right_comm, mul_comm B.det, h2, one_mul]
  unfold primePowerDiagonal
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, pow_mul]
  congr 2
  ext i; simp

theorem gl_inv_det (hd : DegOne u l) (h : Adapted U B B' I) (J : Finset (Fin (2 * Rank.r))) (n : ℕ) :
    (glDiag hd h.m1 J n)⁻¹.val.det = ((l : DefiniteUnitaryGroup.Ew E u) ^ (n * Jᶜ.card))⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← gl_det hd h J n, ← Matrix.det_mul]
  simp

theorem gl_apply (hd : DegOne u l) (h : Adapted U B B' I) (J : Finset (Fin (2 * Rank.r))) (n : ℕ) (y : VLf u) (i : Fin (2 * Rank.r)) :
    (B' *ᵥ ((glDiag hd h.m1 J n).val *ᵥ y)) i = primePowerDiagonal l J n i * (B' *ᵥ y) i := by
  rw [gl_val, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.m2, Matrix.one_mul,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]

theorem int_dvd (hd : DegOne u l) (hp : l.Prime) (n : ℕ) : ∀ k : ℤ,
    Valued.v ((k : DefiniteUnitaryGroup.Ew E u)) ≤ WithZero.exp (-(n : ℤ)) → (l : ℤ) ^ n ∣ k := by
  induction n with
  | zero => intro k _; simp
  | succ n ih =>
    intro k hk
    have h1 : (l : ℤ) ∣ k := by
      by_contra hn
      have hc : IsCoprime k (l : ℤ) :=
        (Int.isCoprime_iff_gcd_eq_one.2 (by
          have := (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => hn (Int.natCast_dvd.2 h))
          rw [Int.gcd_comm]; exact this))
      obtain ⟨a, b, e⟩ := hc
      have e' : (a : DefiniteUnitaryGroup.Ew E u) * k + b * l = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → DefiniteUnitaryGroup.Ew E u) e
      have hlt : ∀ c : ℤ, Valued.v ((c : DefiniteUnitaryGroup.Ew E u)) ≤ 1 := fun c => by
        have := v_coe (u := u) (c : u.adicCompletionIntegers E)
        simpa using this
      have h3 : Valued.v ((a : DefiniteUnitaryGroup.Ew E u) * k + b * l) < 1 := by
        refine Valuation.map_add_lt _ ?_ ?_
        · rw [map_mul]
          refine lt_of_le_of_lt (mul_le_of_le_one_left' (hlt a)) (lt_of_le_of_lt hk ?_)
          rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; push_cast; omega
        · rw [map_mul, hd.2]
          refine lt_of_le_of_lt (mul_le_of_le_one_left' (hlt b)) ?_
          rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
      rw [e', map_one] at h3
      exact lt_irrefl _ h3
    obtain ⟨k', rfl⟩ := h1
    have h2 : Valued.v ((k' : DefiniteUnitaryGroup.Ew E u)) ≤ WithZero.exp (-(n : ℤ)) := by
      have e : Valued.v (((l * k' : ℤ) : DefiniteUnitaryGroup.Ew E u)) = WithZero.exp (-1 : ℤ) * Valued.v ((k' : DefiniteUnitaryGroup.Ew E u)) := by
        push_cast; rw [map_mul, hd.2]
      rw [e, show (-((n + 1 : ℕ) : ℤ)) = -1 + -(n : ℤ) by push_cast; ring, WithZero.exp_add] at hk
      exact le_of_mul_le_mul_left hk (by simp [WithZero.exp_pos] )
    rw [pow_succ, mul_comm]
    exact mul_dvd_mul_left _ (ih k' h2)

end DiagonalLatticeDivisibility
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace IwahoriModel
namespace TorsionPointCardinality
open DegreeOnePlaceValuation AdaptedIntegralMatrices DiagonalLatticeDivisibility
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ}
  {C : Submodule (DefiniteUnitaryGroup.Ew E u) (VLf u)} {B B' : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u)} {I : Finset (Fin (2 * Rank.r))}
  {A : Type} [AddCommGroup A] {s : VLf u →+ A}

def primePowerFractionVector (l n : ℕ) (I : Finset (Fin (2 * Rank.r))) (a : (Iᶜ : Finset (Fin (2 * Rank.r))) → Fin (l ^ n)) : VLf u :=
  fun i => if h : i ∈ Iᶜ then ((a ⟨i, h⟩ : ℕ) : DefiniteUnitaryGroup.Ew E u) / (l : DefiniteUnitaryGroup.Ew E u) ^ n else 0

theorem vc_mem {n : ℕ} (a : (Iᶜ : Finset (Fin (2 * Rank.r))) → Fin (l ^ n)) {i : Fin (2 * Rank.r)} (h : i ∈ Iᶜ) :
    primePowerFractionVector (u := u) l n I a i = ((a ⟨i, h⟩ : ℕ) : DefiniteUnitaryGroup.Ew E u) / (l : DefiniteUnitaryGroup.Ew E u) ^ n := dif_pos h

theorem vc_not {n : ℕ} (a : (Iᶜ : Finset (Fin (2 * Rank.r))) → Fin (l ^ n)) {i : Fin (2 * Rank.r)} (h : i ∉ Iᶜ) :
    primePowerFractionVector (u := u) l n I a i = 0 := dif_neg h

theorem cnt_inj (hd : DegOne u l) (hp : l.Prime) (h : Adapted C B B' I)
    (hker : ∀ y, s y = 0 ↔ ∃ a ∈ C, IsIntegralLocalVector (y - a)) (n : ℕ) :
    Function.Injective fun a : (Iᶜ : Finset (Fin (2 * Rank.r))) → Fin (l ^ n) => s (B *ᵥ primePowerFractionVector l n I a) := by
  intro a b e
  have e0 : s (B *ᵥ (primePowerFractionVector l n I a - primePowerFractionVector l n I b)) = 0 := by
    rw [Matrix.mulVec_sub, map_sub, sub_eq_zero]; exact e
  obtain ⟨c, hc, hi⟩ := (hker _).1 e0
  have h1 := int_mulVec h.ib' hi
  rw [Matrix.mulVec_sub, mulVec_cancel' h] at h1
  funext ⟨i, hI⟩
  have h2 := h1 i
  have hi' : i ∉ I := by simpa using hI
  rw [Pi.sub_apply, (h.mem c).1 hc i hi', sub_zero, Pi.sub_apply, vc_mem a hI, vc_mem b hI, ← sub_div] at h2
  have hl0 : (l : DefiniteUnitaryGroup.Ew E u) ^ n ≠ 0 := pow_ne_zero _ (l_ne hd)
  have hv : Valued.v ((((a ⟨i, hI⟩ : ℕ) : ℤ) - ((b ⟨i, hI⟩ : ℕ) : ℤ) : ℤ) : DefiniteUnitaryGroup.Ew E u) ≤ WithZero.exp (-(n : ℤ)) := by
    have e2 : ((((a ⟨i, hI⟩ : ℕ) : ℤ) - ((b ⟨i, hI⟩ : ℕ) : ℤ) : ℤ) : DefiniteUnitaryGroup.Ew E u) =
        (((a ⟨i, hI⟩ : ℕ) : DefiniteUnitaryGroup.Ew E u) - ((b ⟨i, hI⟩ : ℕ) : DefiniteUnitaryGroup.Ew E u)) / (l : DefiniteUnitaryGroup.Ew E u) ^ n * (l : DefiniteUnitaryGroup.Ew E u) ^ n := by
      rw [div_mul_cancel₀ _ hl0]; push_cast; ring
    rw [e2, map_mul, v_pow_l hd]
    exact mul_le_of_le_one_left' h2
  have hdv := int_dvd hd hp n _ hv
  have hlt : |((a ⟨i, hI⟩ : ℕ) : ℤ) - ((b ⟨i, hI⟩ : ℕ) : ℤ)| < (l : ℤ) ^ n := by
    have h3 := (a ⟨i, hI⟩).2
    have h4 := (b ⟨i, hI⟩).2
    rw [abs_lt]
    have h5 : ((l ^ n : ℕ) : ℤ) = (l : ℤ) ^ n := by push_cast; rfl
    omega
  have := Int.eq_zero_of_abs_lt_dvd hdv hlt
  exact Fin.ext (by omega)

theorem cnt_surj (hd : DegOne u l) (hp : l.Prime) (h : Adapted C B B' I) (hint : ∀ y, IsIntegralLocalVector y → s y = 0)
    (hC : ∀ a ∈ C, s a = 0) (y : VLf u) (hy : IsIntegralLocalVector ((l ^ 1 : ℕ) • y)) :
    ∃ a : (Iᶜ : Finset (Fin (2 * Rank.r))) → Fin (l ^ 1), s y = s (B *ᵥ primePowerFractionVector l 1 I a) := by
  have hv := int_mulVec h.ib' hy
  have hlp : 0 < l ^ 1 := pow_pos hp.pos 1
  have key : ∀ i, ∃ (a : Fin (l ^ 1)) (d : DefiniteUnitaryGroup.Ew E u), Valued.v d ≤ 1 ∧
      (B' *ᵥ ((l ^ 1 : ℕ) • y)) i = (a : ℕ) + l * d := fun i => by
    obtain ⟨n, c', e⟩ := approx hd hp ⟨_, hv i⟩ 1
    have e' : (B' *ᵥ ((l ^ 1 : ℕ) • y)) i = (n : DefiniteUnitaryGroup.Ew E u) + l * (c' : DefiniteUnitaryGroup.Ew E u) := by
      have := congrArg (Subtype.val) e
      simpa using this
    refine ⟨⟨n % l ^ 1, Nat.mod_lt _ hlp⟩, ((n / l ^ 1 : ℕ) : DefiniteUnitaryGroup.Ew E u) + c', ?_, ?_⟩
    · exact (Valuation.map_add _ _ _).trans (max_le (v_le_one_nat _) (v_coe c'))
    · rw [e']
      have h1 : (n : DefiniteUnitaryGroup.Ew E u) = ((n % l ^ 1 : ℕ) : DefiniteUnitaryGroup.Ew E u) + l * ((n / l ^ 1 : ℕ) : DefiniteUnitaryGroup.Ew E u) := by
        have := Nat.mod_add_div n (l ^ 1)
        rw [pow_one] at this ⊢
        exact_mod_cast congrArg (Nat.cast : ℕ → DefiniteUnitaryGroup.Ew E u) this.symm
      rw [h1]; simp only []; ring
  choose a d hd₁ hd₂ using key
  refine ⟨fun i => a i.1, ?_⟩
  set v := primePowerFractionVector (u := u) l 1 I (fun i => a i.1) with hvdef
  have hl0 : (l : DefiniteUnitaryGroup.Ew E u) ≠ 0 := l_ne hd
  have hoff : ∀ i, i ∉ I → (B' *ᵥ y) i - v i = d i := fun i hi => by
    have hI : i ∈ Iᶜ := by simpa using hi
    have e1 : (B' *ᵥ ((l ^ 1 : ℕ) • y)) i = l * (B' *ᵥ y) i := by
      rw [Matrix.mulVec_smul, Pi.smul_apply, nsmul_eq_mul]; simp
    have e2 := hd₂ i
    rw [e1] at e2
    rw [hvdef, vc_mem _ hI]
    simp only [pow_one]
    field_simp
    rw [mul_comm] at e2 ⊢
    linear_combination e2
  let w₁ : VLf u := fun i => if i ∈ I then (B' *ᵥ y) i - v i else 0
  let w₂ : VLf u := fun i => if i ∈ I then 0 else d i
  have hw : B' *ᵥ y = v + (w₁ + w₂) := by
    funext i
    by_cases hi : i ∈ I
    · simp [w₁, w₂, hi]
    · simp only [Pi.add_apply, w₁, w₂, hi, if_false, zero_add, ← hoff i hi]; ring
  have h1 : B *ᵥ w₁ ∈ C := (h.mem _).2 fun i hi => by rw [mulVec_cancel' h]; simp [w₁, hi]
  have h2 : IsIntegralLocalVector (B *ᵥ w₂) := int_mulVec h.ib fun i => by
    by_cases hi : i ∈ I
    · simp [w₂, hi]
    · simpa [w₂, hi] using hd₁ i
  have e1 : y = B *ᵥ v + (B *ᵥ w₁ + B *ᵥ w₂) := by
    rw [← Matrix.mulVec_add, ← Matrix.mulVec_add, ← hw, mulVec_cancel h]
  conv_lhs => rw [e1]
  rw [map_add, map_add, hC _ h1, hint _ h2, add_zero, add_zero]

theorem tor_card (hd : DegOne u l) (hp : l.Prime) (h : Adapted C B B' I) (hint : ∀ y, IsIntegralLocalVector y → s y = 0)
    (hker : ∀ y, s y = 0 ↔ ∃ a ∈ C, IsIntegralLocalVector (y - a)) {Q : A → Prop} (h1 : ∀ y, IsIntegralLocalVector ((l ^ 1 : ℕ) • y) → Q (s y))
    (h2 : ∀ x, Q x → ∃ y, IsIntegralLocalVector ((l ^ 1 : ℕ) • y) ∧ s y = x) : Nat.card {x // Q x} = l ^ Iᶜ.card := by
  have hC : ∀ a ∈ C, s a = 0 := fun a ha => (hker a).2 ⟨a, ha, by simp [IsIntegralLocalVector]⟩
  have hI : ∀ a, IsIntegralLocalVector ((l ^ 1 : ℕ) • (B *ᵥ primePowerFractionVector l 1 I a)) := fun a => by
    rw [← Matrix.mulVec_smul]
    refine int_mulVec h.ib fun i => ?_
    by_cases hi : i ∈ Iᶜ
    · rw [Pi.smul_apply, vc_mem a hi, nsmul_eq_mul]
      have hl0 : (l : DefiniteUnitaryGroup.Ew E u) ≠ 0 := l_ne hd
      have : ((l ^ 1 : ℕ) : DefiniteUnitaryGroup.Ew E u) * (((a ⟨i, hi⟩ : ℕ) : DefiniteUnitaryGroup.Ew E u) / (l : DefiniteUnitaryGroup.Ew E u) ^ 1) = ((a ⟨i, hi⟩ : ℕ) : DefiniteUnitaryGroup.Ew E u) := by
        push_cast; field_simp
      rw [this]; exact v_le_one_nat _
    · rw [Pi.smul_apply, vc_not a hi]; simp
  let f : ((Iᶜ : Finset (Fin (2 * Rank.r))) → Fin (l ^ 1)) → {x // Q x} := fun a => ⟨s (B *ᵥ primePowerFractionVector l 1 I a), h1 _ (hI a)⟩
  have hf : Function.Bijective f := ⟨fun a b e => cnt_inj hd hp h hker 1 (congrArg Subtype.val e), fun x => by
    obtain ⟨y, hy, e⟩ := h2 x.1 x.2
    obtain ⟨a, ha⟩ := cnt_surj hd hp h hint hC y hy
    exact ⟨a, Subtype.ext (ha.symm.trans e)⟩⟩
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    pow_one]

end TorsionPointCardinality
end IwahoriModel
end
end
