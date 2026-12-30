import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Rank
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.Polarisation
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.NoetherianSpectrum
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace IwahoriModel
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
structure SplitPlaceIdempotents (O : Type) [CommRing O] [StarRing O] (W : Type) [Fintype W] where
  l : ℕ
  prime : l.Prime
  c : W → W
  cc : ∀ w, c (c w) = w
  c_ne : ∀ w, c w ≠ w
  e : W → O
  e_sum : ∃ b, ∑ w, e w = 1 + (l : O) * b
  e_orth : ∀ w w', w ≠ w' → ∃ b, e w * e w' = (l : O) * b
  e_star : ∀ w, ∃ b, star (e w) = e (c w) + (l : O) * b
  split : ∀ w b, ∃ (n : ℤ) (b' : O), b * e w = n * e w + (l : O) * b'
  e_ne : ∀ w b, e w ≠ (l : O) * b
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W]
variable (O) in
structure AbelianSchemeWithAction (R : Type) [CommRing R] (g : ℕ) : Type 1 where
  X : AbS R g
  i : O →+* End X
variable {R : Type} [CommRing R] {g : ℕ}
def IsLinearQuasiInvertible {X Y : AbelianSchemeWithAction O R g} (f : Hom X.X Y.X) : Prop := IsOrderLinearHom X.i Y.i f ∧ HasQuasiInverse f
structure IsPol (X : AbelianSchemeWithAction O R g) (c : Cl.Pic X.X.A) (t : ℕ) : Prop where
  ros : ∀ (b : O) (T : SmallScheme₄) (s : T ⟶ Sp R) (x y : X.X.Pt s),
    Cl.bil c (orderActionOnPoints X.i b x) y = Cl.bil c x (orderActionOnPoints X.i (star b) y)
  ker : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.X.P T),
    (∀ (T' : SmallScheme₄) (ψ : T' ⟶ Sp T) (y : X.X.Pt (ψ ≫ spm (algebraMap R T))), Cl.bil c (Pt.res X.X ψ rfl x) y = 0) → t • x = 0
def Mult {X Y : AbS R g} (c : Cl.Pic X.A) (c' : Cl.Pic Y.A) (f : Hom X Y) (m : ℕ) : Prop :=
  ∀ (T : SmallScheme₄) (s : T ⟶ Sp R) (x y : X.Pt s), Cl.bil c' (Hom.app f s x) (Hom.app f s y) = m • Cl.bil c x y
def Adj {X Y : AbS R g} (c : Cl.Pic X.A) (c' : Cl.Pic Y.A) (h : Hom X Y) (h' : Hom Y X) : Prop :=
  ∀ (T : SmallScheme₄) (s : T ⟶ Sp R) (x : X.Pt s) (y : Y.Pt s), Cl.bil c' (Hom.app h s x) y = Cl.bil c x (Hom.app h' s y)
abbrev PointSubfunctor (X : AbS R g) : Type 1 := ∀ (T : Type) [CommRing T] [Algebra R T], X.P T → Prop
def PointSubfunctor.le {X : AbS R g} (S S' : PointSubfunctor X) : Prop := ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T), S T x → S' T x
def PointSubfunctor.IsGrp {X : AbS R g} (S : PointSubfunctor X) : Prop := ∀ (T : Type) [CommRing T] [Algebra R T],
  S T 0 ∧ ∀ x y : X.P T, S T x → S T y → S T (x - y)
def PointSubfunctor.ker {g' : ℕ} {X : AbS R g} {Y : AbS R g'} (S : PointSubfunctor X) (h : Hom X Y) : PointSubfunctor X :=
  fun T _ _ x => S T x ∧ Hom.app h _ x = 0
namespace SplitPlaceIdempotents
variable (L : SplitPlaceIdempotents O W)
def IsUnitAtPlace (w : W) (b : O) : Prop := ∀ b', b * L.e w ≠ (L.l : O) * b'
def IsPrimaryPoint (X : AbelianSchemeWithAction O R g) (w : W) {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.X.Pt t) : Prop :=
  ∃ n : ℕ, L.l ^ n • x = 0 ∧ orderActionOnPoints X.i ((1 - L.e w) ^ n) x = 0
def KernelAtPlace (w : W) {X : AbelianSchemeWithAction O R g} {Y : AbS R g} (f : Hom X.X Y) : PointSubfunctor X.X := fun _ _ _ x => Hom.app f _ x = 0 ∧ L.IsPrimaryPoint X w x
def DividesAtPlace (w : W) {X Y₁ Y₂ : AbelianSchemeWithAction O R g} (f₁ : Hom X.X Y₁.X) (f₂ : Hom X.X Y₂.X) : Prop :=
  ∃ (b : O) (ρ : Hom Y₁.X Y₂.X), L.IsUnitAtPlace w b ∧ Hom.comp f₂ (End.h (X.i b)) = Hom.comp ρ f₁
def Eqv (w : W) {X Y₁ Y₂ : AbelianSchemeWithAction O R g} (f₁ : Hom X.X Y₁.X) (f₂ : Hom X.X Y₂.X) : Prop := L.DividesAtPlace w f₁ f₂ ∧ L.DividesAtPlace w f₂ f₁
def HasKernelDegreeAtPlace (w : W) {X : AbelianSchemeWithAction O R g} {Y : AbS R g} (f : Hom X.X Y) (d : ℕ) : Prop := Ord X.X (L.KernelAtPlace w f) (L.l ^ d)
abbrev mul (X : AbelianSchemeWithAction O R g) (r : ℕ) : Hom X.X X.X := L.l ^ r • Hom.id X.X
structure AtW (w : W) (r : ℕ) {X Y : AbelianSchemeWithAction O R g} (c : Cl.Pic X.X.A) (c' : Cl.Pic Y.X.A) (f : Hom X.X Y.X) : Prop where
  lin : IsOrderLinearHom X.i Y.i f
  qi : ∃ f' : Hom Y.X X.X, Hom.comp f' f = L.mul X (2 * r)
  mult : Mult c c' f (L.l ^ (2 * r))
  off : ∀ u, u ≠ w → u ≠ L.c w → L.Eqv u f (L.mul X r)
structure IsIsogenyOfHeckeType (w : W) (j : ℕ) {X Y : AbelianSchemeWithAction O R g} (c : Cl.Pic X.X.A) (c' : Cl.Pic Y.X.A) (f : Hom X.X Y.X) : Prop
    extends L.AtW w 1 c c' f where
  dv : L.DividesAtPlace w f (L.mul X 1)
  dg : L.HasKernelDegreeAtPlace w f (2 * Rank.r - j)
  dgc : L.HasKernelDegreeAtPlace (L.c w) f (2 * Rank.r + j)
structure FrobeniusTwistData₃ (n : ℕ) (X X' : AbelianSchemeWithAction O R g) where
  σ : R →+* R
  hσ : ∀ y, σ y = y ^ L.l ^ n
  gA : X'.X.A ⟶ X.X.A
  bc : IsBC σ X.X X'.X gA
  lin : ∀ b, Hom.m (End.h (X'.i b)) ≫ gA = gA ≫ Hom.m (End.h (X.i b))
  F : Hom X.X X'.X
  V : Hom X'.X X.X
  frob : IsFrob gA (L.l ^ n) F
  VF : Hom.comp V F = L.mul X n
def FrobeniusTwistData₃.Map {L : SplitPlaceIdempotents O W} {n : ℕ} {X X' Y Y' : AbelianSchemeWithAction O R g} (τ : L.FrobeniusTwistData₃ n X X') (τ' : L.FrobeniusTwistData₃ n Y Y') (f : Hom X.X Y.X)
    (f' : Hom X'.X Y'.X) : Prop := Hom.m f' ≫ τ'.gA = τ.gA ≫ Hom.m f
def HasHeightAndDimension (X : AbelianSchemeWithAction O R g) : Prop := ∀ w, L.HasKernelDegreeAtPlace w (L.mul X 1) (2 * Rank.r) ∧ ∀ X' (τ : L.FrobeniusTwistData₃ 1 X X'), L.HasKernelDegreeAtPlace w τ.F Rank.r
def IsFrobeniusType (w : W) {X Y : AbelianSchemeWithAction O R g} (c : Cl.Pic X.X.A) (c' : Cl.Pic Y.X.A) (f : Hom X.X Y.X) : Prop :=
  L.IsIsogenyOfHeckeType w Rank.r c c' f ∧ ∀ X' (τ : L.FrobeniusTwistData₃ 1 X X'), L.Eqv w f τ.F
def IsPhi (w : W) {X Y : AbelianSchemeWithAction O R g} (c : Cl.Pic X.X.A) (c' : Cl.Pic Y.X.A) (h : Hom X.X Y.X) : Prop :=
  L.AtW w 1 c c' h ∧ ∀ X' (τ : L.FrobeniusTwistData₃ 2 X X'), L.Eqv w h τ.F
section field
variable {κ : Type} [Field κ]
def IsOrdinaryAtPlace₂ (w : W) (X : AbelianSchemeWithAction O κ g) : Prop := Nat.card {x : X.X.P κ // L.KernelAtPlace w (L.mul X 1) κ x} = L.l ^ Rank.r
def Nil (w : W) (X : AbelianSchemeWithAction O κ g) : Prop := ∃ n X', ∃ τ : L.FrobeniusTwistData₃ n X X', L.DividesAtPlace w (L.mul X' 1) τ.V
def Bas (w : W) (X : AbelianSchemeWithAction O κ g) : Prop := L.Nil w X ∧ L.Nil (L.c w) X
def SSp (w : W) (X : AbelianSchemeWithAction O κ g) : Prop := ∃ X', ∃ τ : L.FrobeniusTwistData₃ 2 X X', L.DividesAtPlace w (L.mul X 1) τ.F
def LieAlgebraPart (w : W) (X : AbelianSchemeWithAction O κ g) (d : X.X.Lie) : Submodule κ d.V :=
  ⨆ (D : d.V →ₗ[κ] d.V) (_ : Lie.IsDifferentialOf d d (End.h (X.i (L.e w))) D), LinearMap.range D
def TangentKernelAt (w : W) (X : AbelianSchemeWithAction O κ g) (d : X.X.Lie) {Y : AbS κ g} (h : Hom X.X Y) : Submodule κ d.V :=
  L.LieAlgebraPart w X d ⊓ ⨅ (d' : Y.Lie) (D : d.V →ₗ[κ] d'.V) (_ : Lie.IsDifferentialOf d d' h D), LinearMap.ker D
def IsLine (w : W) {X Y : AbelianSchemeWithAction O κ g} (d : X.X.Lie) (f : Hom X.X Y.X) (ℓ₀ : Submodule κ d.V) : Prop :=
  ∃ (b : O) (f₀ : Hom X.X Y.X), L.IsUnitAtPlace (L.c w) b ∧ Hom.comp f (End.h (X.i b)) = L.l • f₀ ∧ ℓ₀ = L.TangentKernelAt (L.c w) X d f₀
end field
end SplitPlaceIdempotents
def IsoBy {X Y₁ Y₂ : AbelianSchemeWithAction O R g} (c₁ : Cl.Pic Y₁.X.A) (c₂ : Cl.Pic Y₂.X.A) (f₁ : Hom X.X Y₁.X) (f₂ : Hom X.X Y₂.X) : Prop :=
  ∃ θ : Hom Y₁.X Y₂.X, IsIso (Hom.m θ) ∧ IsOrderLinearHom Y₁.i Y₂.i θ ∧ Mult c₁ c₂ θ 1 ∧ Hom.comp θ f₁ = f₂
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain Polynomial
open scoped TensorProduct MonoidalCategory
noncomputable section
namespace IwahoriModel.SG
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
structure Dat (k : Type) [Field k] [NumberField k] : Type 1 where
  g : ℕ
  O : Type
  [ring : CommRing O]
  [str : StarRing O]
  [dom : IsDomain O]
  [free : Module.Free ℤ O]
  [fin : Module.Finite ℤ O]
  g_pos : 0 < g
  rk : Rank.r * Module.finrank ℤ O = g
  a : Subring.center O
  t₀ : ℤ
  m₀ : ℤ
  odd : Odd t₀
  a_tr : (a : O) + star (a : O) = t₀
  a_mul_star : (a : O) * star (a : O) = m₀
  I : Type
  [fI : Fintype I]
  [dI : DecidableEq I]
  τ : I → (O →+* 𝓞 k)
  cardI : Fintype.card I = Module.finrank ℤ O
  cI : I → I
  τ_c : ∀ j b, τ (cI j) b = τ j (star b)
  cI_ne : ∀ j, cI j ≠ j
  α : O
  sep : Function.Injective fun j => τ j α
  pol : ℤ[X]
  pol_α : aeval α pol = 0
  pol_map : pol.map (Int.castRingHom (𝓞 k)) = ∏ j, (X - C (τ j α))
  dZ : ℤ
  dZ_ne_zero : dZ ≠ 0
  gen : ∀ b : O, ∃ Q : ℤ[X], dZ • b = aeval α Q
  V : Type
  [addCommGroup₂ : AddCommGroup V]
  [modQ : Module ℚ V]
  [modO : Module O V]
  Λ : Submodule O V
  tors : ∀ y : V, ∃ n : ℕ, 0 < n ∧ n • y ∈ Λ
  e : Fin (2 * g) → V
  e_mem : ∀ j, e j ∈ Λ
  e_span : ∀ (n : ℕ) (y : V), 0 < n → y ∈ Λ → ∃ (c : Fin (2 * g) → ℤ) (z : V), z ∈ Λ ∧ y = ∑ j, c j • e j + n • z
  e_ind : ∀ (n : ℕ) (c : Fin (2 * g) → ℤ) (z : V), z ∈ Λ → ∑ j, c j • e j = n • z → ∀ j, (n : ℤ) ∣ c j
  ψ : V →+ V →+ RatModInt
  perf : ∀ y, y ∈ Λ ↔ ∀ y' ∈ Λ, ψ y y' = 0
  ψ_skew : ∀ y y', ψ y y' = -ψ y' y
  ψ_adj : ∀ (b : O) y y', ψ (b • y) y' = ψ y (star b • y')
  G : Type
  [grp : Group G]
  [act : DistribMulAction G V]
  G_lin : ∀ (δ : G) (b : O) (y : V), δ • b • y = b • δ • y
  G_commensurable : ∀ δ : G, ∃ n : ℕ, 0 < n ∧ ∀ y ∈ Λ, n • δ • y ∈ Λ
  G_sim : ∀ δ : G, ∃ (c : ℚ) (u : RatModInt ≃+ RatModInt), 0 < c ∧ ∀ y y', ψ (δ • y) (δ • y') = u (ψ (c • y) y')
  G_full : ∀ (α : (V ⧸ Λ) ≃ₗ[O] (V ⧸ Λ)) (u : RatModInt ≃+ RatModInt),
    (∀ (m : ℕ) (y y' z z' : V), 0 < m → m • y ∈ Λ → m • y' ∈ Λ → α (Λ.mkQ y) = Λ.mkQ z → α (Λ.mkQ y') = Λ.mkQ z' →
      ψ (m • z) z' = u (ψ (m • y) y')) →
    ∃ δ : G, (∀ y, δ • y ∈ Λ ↔ y ∈ Λ) ∧ ∀ y, Λ.mkQ (δ • y) = α (Λ.mkQ y)
  G_faith : ∀ δ : G, (∀ y, δ • y - y ∈ Λ) → δ = 1
attribute [instance] Dat.ring Dat.str Dat.dom Dat.free Dat.fin Dat.fI Dat.dI Dat.addCommGroup₂ Dat.modQ Dat.modO Dat.grp Dat.act
variable {k : Type} [Field k] [NumberField k]
namespace Dat
variable (D : Dat k)
abbrev Z : Type := Subring.center D.O
def a' : D.Z := D.t₀ - D.a
def dis : 𝓞 k := (D.dZ : 𝓞 k) * ∏ j, ∏ j' ∈ Finset.univ.erase j, (D.τ j D.α - D.τ j' D.α)
def Sim (δ : D.G) (c : ℚ) : Prop := ∃ u : RatModInt ≃+ RatModInt, ∀ y y', D.ψ (δ • y) (δ • y') = u (D.ψ (c • y) y')
end Dat
variable {D : Dat k}
variable (D) in
def KottwitzCondition {T : Type} [CommRing T] (s : 𝓞 k →+* T) (X : AbS T D.g) (i : D.O →+* End X) : Prop :=
  ∃ (d : X.Lie) (Dv : D.O →+* Module.End T d.V), (∀ b, Lie.IsDifferentialOf d d (End.h (i b)) (Dv b)) ∧
    ∀ (j : D.I) (𝔭 : PrimeSpectrum T), Module.rankAtStalk
      (LinearMap.ker (Dv D.α - s (D.τ j D.α) • (1 : Module.End T d.V))) 𝔭 = Rank.r
variable (D) in
structure PObj (t : ℕ) (T : Type) [CommRing T] : Type 1 where
  X : AbS T D.g
  i : D.O →+* End X
  L : X.A.Modules
  inv : Inv L
  ker : KEq X L t
  nrm : Nrm X i (D.a : D.O) L
  ros : Ros X i L
def PObj.IsIsoBy {t : ℕ} {T : Type} [CommRing T] (u u' : PObj D t T) (θ : Hom u.X u'.X) : Prop :=
  IsIso (Hom.m θ) ∧ IsOrderLinearHom u.i u'.i θ ∧ LocallyIsomorphicOnBase u.X (pb (Hom.m θ) u'.L) u.L
def PObj.IsPolarisedBaseChange {t : ℕ} {T T' : Type} [CommRing T] [CommRing T'] (φ : T →+* T') (u : PObj D t T) (u' : PObj D t T')
    (gA : u'.X.A ⟶ u.X.A) : Prop :=
  IsBC φ u.X u'.X gA ∧ (∀ b, Hom.m (End.h (u'.i b)) ≫ gA = gA ≫ Hom.m (End.h (u.i b))) ∧
    LocallyIsomorphicOnBase u'.X (pb gA u.L) u'.L
variable (D) in
structure Mark {Ω : Type} [Field Ω] (X : AbS Ω D.g) (i : D.O →+* End X) (L : X.A.Modules) (t : ℕ) where
  η : D.V →+ X.P Ω
  lin : ∀ (b : D.O) y, η (b • y) = orderActionOnPoints i b (η y)
  ker : ∀ y, η y = 0 ↔ y ∈ D.Λ
  surj : ∀ (x : X.P Ω) (n : ℕ), 0 < n → n • x = 0 → ∃ y, η y = x
  weil : ∃ ζ : Multiplicative RatModInt →* Ωˣ, Function.Injective ζ ∧ ∀ (m : ℕ) (y y' : D.V), 0 < m →
    m • y ∈ D.Λ → m • y' ∈ D.Λ → RiemannForm.IsLevelPairingValue X.f X.L L m (η y) (η y')
      (ζ (Multiplicative.ofAdd (D.ψ ((t * m) • y) y')) : Ωˣ)
variable (D) in
structure InfiniteLevelPoint {Ω : Type} [Field Ω] (s : 𝓞 k →+* Ω) : Type 1 extends PObj D 1 Ω where
  pos : Pos X L
  kott : KottwitzCondition D s X i
  μ : Mark D X i L 1
def Rel {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} (δ : D.G) (p p' : InfiniteLevelPoint D s) : Prop :=
  ∃ (m c c' : ℕ) (φ : Hom p.X p'.X), 0 < m ∧ 0 < c ∧ 0 < c' ∧ IsOrderLinearHom p.i p'.i φ ∧
    SameCl p.X (tp (pb (Hom.m φ) p'.L) c') (tp p.L c) ∧ ∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p'.μ.η (m • y)
variable (D) in
structure Lev where
  n : ℕ
  t : ℕ
  r : ℕ
  m : ℕ
  x : Fin r → D.V
  hn : 3 ≤ n
  ht : 4 ≤ t
  hm : 0 < m
  hx : ∀ s, m • x s ∈ D.Λ
namespace Lev
variable (i : Lev D)
instance : NeZero i.t := ⟨by have := i.ht; omega⟩
def K : Subgroup D.G where
  carrier := {δ | (∀ y, δ • y ∈ D.Λ ↔ y ∈ D.Λ) ∧ (∀ j, δ • ((i.n : ℚ)⁻¹ • D.e j) - (i.n : ℚ)⁻¹ • D.e j ∈ D.Λ) ∧
    ∀ s, δ • i.x s - i.x s ∈ D.Λ}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    have h : ∀ y : D.V, a • y - y ∈ D.Λ → b • y - y ∈ D.Λ → (a * b) • y - y ∈ D.Λ := fun y h1 h2 => by
      have := D.Λ.add_mem ((ha.1 _).2 h2) h1
      rwa [smul_sub, sub_add_sub_cancel, ← mul_smul] at this
    exact ⟨fun y => by rw [mul_smul, ha.1, hb.1], fun j => h _ (ha.2.1 j) (hb.2.1 j),
      fun s => h _ (ha.2.2 s) (hb.2.2 s)⟩
  inv_mem' := fun {a} ha => by
    have h : ∀ y : D.V, a • y - y ∈ D.Λ → a⁻¹ • y - y ∈ D.Λ := fun y h1 => by
      rw [← ha.1, smul_sub, smul_inv_smul, ← neg_sub]; exact D.Λ.neg_mem h1
    exact ⟨fun y => by rw [← ha.1, smul_inv_smul], fun j => h _ (ha.2.1 j), fun s => h _ (ha.2.2 s)⟩
def Ok {R : Type} [CommRing R] (s : 𝓞 k →+* R) : Prop :=
  IsUnit (i.n : R) ∧ IsUnit (i.t : R) ∧ IsUnit (s D.dis)
end Lev
structure NaiveModuliObject (i : Lev D) (T : Type) [CommRing T] : Type 1 where
  u : PolarisedAbelianScheme D.g (i.t ^ D.g - 1 + 1) i.n T
  theta : PolarisedAbelianScheme.ThetaTypeLocally (fun _ : Fin D.g => i.t) T u
  ι : D.O →+* End (ofPolarisedAbelianScheme u)
  nrm : Nrm (ofPolarisedAbelianScheme u) ι (D.a : D.O) u.pol
  ros : Ros (ofPolarisedAbelianScheme u) ι u.pol
  Q : Fin i.r → (ofPolarisedAbelianScheme u).Pt (𝟙 _)
  Q_tors : ∀ s, i.m • Q s = 0
namespace NaiveModuliObject
variable {i : Lev D} {T T' : Type} [CommRing T] [CommRing T']
abbrev X (u : NaiveModuliObject i T) : AbS T D.g := ofPolarisedAbelianScheme u.u
def Iso (u u' : NaiveModuliObject i T) : Prop := ∃ θ : Hom u.X u'.X, IsIso (Hom.m θ) ∧ IsOrderLinearHom u.ι u'.ι θ ∧
  LocallyIsomorphicOnBase u.X (pb (Hom.m θ) u'.u.pol) u.u.pol ∧ (∀ j, (u.u.P j).1 ≫ Hom.m θ = (u'.u.P j).1) ∧
  ∀ s, (u.Q s).1 ≫ Hom.m θ = (u'.Q s).1
def IsNaiveObjectBaseChange (φ : T →+* T') (u : NaiveModuliObject i T) (u' : NaiveModuliObject i T') (gA : u'.X.A ⟶ u.X.A) : Prop :=
  IsBC φ u.X u'.X gA ∧ (∀ b, Hom.m (End.h (u'.ι b)) ≫ gA = gA ≫ Hom.m (End.h (u.ι b))) ∧
    Nonempty (pb gA u.u.pol ≅ u'.u.pol) ∧ (∀ j, (u'.u.P j).1 ≫ gA = spm φ ≫ (u.u.P j).1) ∧
    ∀ s, (u'.Q s).1 ≫ gA = spm φ ≫ (u.Q s).1
def toP (u : NaiveModuliObject i T) (h : KEq u.X u.u.pol i.t) : PObj D i.t T :=
  ⟨u.X, u.ι, u.u.pol, u.u.pol_isInvertible, h, u.nrm, u.ros⟩
def Adm {Ω : Type} [Field Ω] (s : 𝓞 k →+* Ω) (u : NaiveModuliObject i Ω) : Prop :=
  KottwitzCondition D s u.X u.ι ∧ ∃ μ : Mark D u.X u.ι u.u.pol i.t,
    (∀ j, (μ.η ((i.n : ℚ)⁻¹ • D.e j)).1 = spm (algebraMap Ω Ω) ≫ (u.u.P j).1) ∧
    ∀ r, (μ.η (i.x r)).1 = spm (algebraMap Ω Ω) ≫ (u.Q r).1
end NaiveModuliObject
def IsImageAtLevel {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} (i : Lev D) (p : InfiniteLevelPoint D s) (u : NaiveModuliObject i Ω) : Prop :=
  ∃ θ : Hom p.X u.X, IsIso (Hom.m θ) ∧ IsOrderLinearHom p.i u.ι θ ∧ LocallyIsomorphicOnBase p.X (pb (Hom.m θ) u.u.pol) (tp p.L i.t) ∧
    (∀ j, (p.μ.η ((i.n : ℚ)⁻¹ • D.e j)).1 ≫ Hom.m θ = spm (algebraMap Ω Ω) ≫ (u.u.P j).1) ∧
    ∀ r, (p.μ.η (i.x r)).1 ≫ Hom.m θ = spm (algebraMap Ω Ω) ≫ (u.Q r).1
structure Mod (i : Lev D) (R : Type) [CommRing R] : Type 1 where
  M : SmallScheme₄
  π : M ⟶ Sp R
  qp : IsFiniteOverQuasiProjective π
  pt : ∀ {T : Type} [CommRing T], (R →+* T) → NaiveModuliObject i T → (Sp T ⟶ M)
  pt_over : ∀ {T : Type} [CommRing T] (s : R →+* T) (u : NaiveModuliObject i T), pt s u ≫ π = spm s
  pt_surj : ∀ {T : Type} [CommRing T] (s : R →+* T) (x : Sp T ⟶ M), x ≫ π = spm s → ∃ u, pt s u = x
  pt_iff : ∀ {T : Type} [CommRing T] (s : R →+* T) (u u' : NaiveModuliObject i T), pt s u = pt s u' ↔ u.Iso u'
  pt_bc : ∀ {T T' : Type} [CommRing T] [CommRing T'] (s : R →+* T) (φ : T →+* T') (u : NaiveModuliObject i T)
    (u' : NaiveModuliObject i T') (gA : u'.X.A ⟶ u.X.A), u.IsNaiveObjectBaseChange φ u' gA → pt (φ.comp s) u' = spm φ ≫ pt s u
structure Sh (i : Lev D) {R : Type} [CommRing R] (s₀ : 𝓞 k →+* R) : Type 1 extends Mod i R where
  X : SmallScheme₄
  c : X ⟶ M
  cl : IsClosedImmersion c
  flat : Flat (c ≫ π)
  red : IsReduced X
  adm : ∀ {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : R →+* Ω) (u : NaiveModuliObject i Ω), Function.Injective s →
    ((∃ x : Sp Ω ⟶ X, x ≫ c = pt s u) ↔ u.Adm (s.comp s₀))
  opn : ∃ U : M.Opens, ∀ x : M, (π.base x).asIdeal = ⊥ → (x ∈ U ↔ x ∈ Set.range c.base)
abbrev Sh.f {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) : S.X ⟶ Sp R := S.c ≫ S.π
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
def Kills {T : Type} [CommRing T] {g : ℕ} {X Y Z : AbS T g} (h : Hom X Y) (f : Hom X Z) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra T A] (x : X.P A), Hom.app h _ x = 0 → Hom.app f _ x = 0
def KillsKernelIsClosed : Prop := ∀ (T : Type) [CommRing T] [IsNoetherianRing T] (g : ℕ) (X Y Z : AbS T g) (h : Hom X Y) (f : Hom X Z),
  (IsIsog h → ∃ J : Ideal T, ∀ (A : Type) [CommRing A] (σ : T →+* A) (X' Y' Z' : AbS A g) (gX : X'.A ⟶ X.A) (gY : Y'.A ⟶ Y.A)
    (gZ : Z'.A ⟶ Z.A) (h' : Hom X' Y') (f' : Hom X' Z'), IsBC σ X X' gX → IsBC σ Y Y' gY → IsBC σ Z Z' gZ →
    Hom.m h' ≫ gY = gX ≫ Hom.m h → Hom.m f' ≫ gZ = gX ≫ Hom.m f → (Kills h' f' ↔ J ≤ RingHom.ker σ)) ∧
  (∀ (L : X.A.Modules) (N : Z.A.Modules), Inv L → Inv N → Scheme.Modules.ClosedImmersionBySections L X.f →
    Scheme.Modules.ClosedImmersionBySections N Z.f → ∃ J : Ideal T, ∀ (A : Type) [CommRing A] (σ : T →+* A) (X' Z' : AbS A g) (gX : X'.A ⟶ X.A) (gZ : Z'.A ⟶ Z.A)
    (f' : Hom X' Z'), IsBC σ X X' gX → IsBC σ Z Z' gZ → Hom.m f' ≫ gZ = gX ≫ Hom.m f → (f' = 0 ↔ J ≤ RingHom.ker σ)) ∧
  ∀ x : X.Pt (𝟙 _), ∃ J : Ideal T, ∀ (A : Type) [CommRing A] (σ : T →+* A) (X' : AbS A g) (gX : X'.A ⟶ X.A)
    (x' : X'.Pt (𝟙 _)), IsBC σ X X' gX → x'.1 ≫ gX = spm σ ≫ x.1 → (x' = 0 ↔ J ≤ RingHom.ker σ)
open _root_.IwahoriModel.SG
variable {k : Type} [Field k] [NumberField k] {D : IwahoriModel.SG.Dat k}
def pcl {i : IwahoriModel.SG.Lev D} {T : Type} [CommRing T] (u : IwahoriModel.SG.NaiveModuliObject i T) : Cl.Pic u.X.A := Cl.cl u.u.pol u.u.pol_isInvertible
abbrev ObjectHomProperty (i i' : IwahoriModel.SG.Lev D) (R : Type) [CommRing R] : Type 1 :=
  ∀ (T : Type) [CommRing T] (_ : R →+* T) (u : IwahoriModel.SG.NaiveModuliObject i T) (u' : IwahoriModel.SG.NaiveModuliObject i' T), Hom u.X u'.X → Prop
def IsBaseChangeUpToLocallyTrivial {i : IwahoriModel.SG.Lev D} {T T' : Type} [CommRing T] [CommRing T'] (σ : T →+* T') (u : IwahoriModel.SG.NaiveModuliObject i T) (v : IwahoriModel.SG.NaiveModuliObject i T')
    (g : v.X.A ⟶ u.X.A) : Prop :=
  IsBC σ u.X v.X g ∧ (∀ b, Hom.m (End.h (v.ι b)) ≫ g = g ≫ Hom.m (End.h (u.ι b))) ∧
    LocallyIsomorphicOnBase v.X (pb g u.u.pol) v.u.pol ∧ (∀ j, (v.u.P j).1 ≫ g = spm σ ≫ (u.u.P j).1) ∧ ∀ s, (v.Q s).1 ≫ g = spm σ ≫ (u.Q s).1
def ObjectHomProperty.Closed {i i' : IwahoriModel.SG.Lev D} {R : Type} [CommRing R] (P : ObjectHomProperty i i' R) : Prop :=
  ∀ (T : Type) [CommRing T] [IsNoetherianRing T] (s : R →+* T) (u : IwahoriModel.SG.NaiveModuliObject i T) (u' : IwahoriModel.SG.NaiveModuliObject i' T) (φ : Hom u.X u'.X),
  ∃ J : Ideal T, ∀ (A : Type) [CommRing A] (σ : T →+* A) (v : IwahoriModel.SG.NaiveModuliObject i A) (v' : IwahoriModel.SG.NaiveModuliObject i' A) (g : v.X.A ⟶ u.X.A)
    (g' : v'.X.A ⟶ u'.X.A) (φ' : Hom v.X v'.X), IsBaseChangeUpToLocallyTrivial σ u v g → IsBaseChangeUpToLocallyTrivial σ u' v' g' → Hom.m φ' ≫ g' = g ≫ Hom.m φ →
    (P A (σ.comp s) v v' φ' ↔ J ≤ RingHom.ker σ)
structure HomTripleScheme {i i' : IwahoriModel.SG.Lev D} {R : Type} [CommRing R] (S : IwahoriModel.SG.Mod i R) (S' : IwahoriModel.SG.Mod i' R) (P : ObjectHomProperty i i' R) where
  H : SmallScheme₄
  a₂ : H ⟶ S.M
  a₁ : H ⟶ S'.M
  ov : a₁ ≫ S'.π = a₂ ≫ S.π
  fin : IsFinite (pullback.lift a₁ a₂ ov)
  pt : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] (s : R →+* T) {u : IwahoriModel.SG.NaiveModuliObject i T} {u' : IwahoriModel.SG.NaiveModuliObject i' T} (φ : Hom u.X u'.X),
    P T s u u' φ → (Sp T ⟶ H)
  pt₂ : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] (s : R →+* T) {u u'} φ (h : P T s u u' φ), pt s φ h ≫ a₂ = S.pt s u
  pt₁ : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] (s : R →+* T) {u u'} φ (h : P T s u u' φ), pt s φ h ≫ a₁ = S'.pt s u'
  surj : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] (s : R →+* T) (u u') (z : Sp T ⟶ H), z ≫ a₂ = S.pt s u → z ≫ a₁ = S'.pt s u' →
    ∃ φ h, pt s (u := u) (u' := u') φ h = z
  inj : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] (s : R →+* T) {u u'} φ φ' (h : P T s u u' φ) (h' : P T s u u' φ'),
    pt s φ h = pt s φ' h' → φ = φ'
  bc : ∀ {T T' : Type} [CommRing T] [IsNoetherianRing T] [CommRing T'] [IsNoetherianRing T'] (s : R →+* T) (σ : T →+* T') {u u' v v'} φ φ' (h : P T s u u' φ)
    (h' : P T' (σ.comp s) v v' φ') (g : v.X.A ⟶ u.X.A) (g' : v'.X.A ⟶ u'.X.A), IsBaseChangeUpToLocallyTrivial σ u v g → IsBaseChangeUpToLocallyTrivial σ u' v' g' →
    Hom.m φ' ≫ g' = g ≫ Hom.m φ → pt (σ.comp s) φ' h' = spm σ ≫ pt s φ h
def HomRep : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : IwahoriModel.SG.Dat k) (i i' : IwahoriModel.SG.Lev D) (R : Type) [CommRing R]
  [IsNoetherianRing R] (S : IwahoriModel.SG.Mod i R) (S' : IwahoriModel.SG.Mod i' R) (m : ℕ) (P : ObjectHomProperty i i' R), 0 < m → i.t = i'.t →
  IsUnit (i.n : R) → IsUnit (i'.n : R) → IsUnit (i.t : R) → P.Closed →
  (∀ (T : Type) [CommRing T] s u u' φ, P T s u u' φ → Mult (pcl u) (pcl u') φ m) → Nonempty (HomTripleScheme S S' P)
def MultiplierConditionClosed₂ : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : IwahoriModel.SG.Dat k) (i i' : IwahoriModel.SG.Lev D) (R : Type) [CommRing R]
  (m : ℕ), ObjectHomProperty.Closed (i := i) (i' := i') (R := R) fun _ _ _ u u' φ => Mult (pcl u) (pcl u') φ m
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace IwahoriModel
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
def AdjCalc : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (g : ℕ) (X Y : AbS R g) (c : Cl.Pic X.A) (c' : Cl.Pic Y.A),
  (∀ (f : Hom X Y) (f' : Hom Y X) (m : ℕ), 0 < m → Mult c c' f m → Hom.comp f' f = m • Hom.id X →
    Adj c c' f f' ∧ Mult c' c f' m) ∧
  (∀ (f : Hom X Y) (m n : ℕ), 0 < n → Mult c c' (n • f) (n ^ 2 * m) → Mult c c' f m) ∧
  (∀ (Z : AbS R g) (c'' : Cl.Pic Z.A) (f : Hom X Y) (f' : Hom Y X) (h : Hom Y Z) (m n N : ℕ), 0 < N → 0 < m →
    Hom.comp f' f = N • Hom.id X → Mult c c' f m → Mult c c'' (Hom.comp h f) (m * n) → Mult c' c'' h n) ∧
  ∀ (O : Type) [CommRing O] [StarRing O] (i : O →+* End Y) (t N : ℕ) (h : Hom X Y) (h' k' : Hom Y X),
    IsPol ⟨Y, i⟩ c' t → 0 < N → Nat.Coprime t N → Adj c c' h h' → h' = N • k' → ∃ k, h = N • k
def DivisibilityAtPlaceCalculus : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (R : Type) [CommRing R] [IsNoetherianRing R],
  (∀ w, L.IsUnitAtPlace w 1 ∧ L.IsUnitAtPlace w (L.e w) ∧ (∀ b b', L.IsUnitAtPlace w b → L.IsUnitAtPlace w b' → L.IsUnitAtPlace w (b * b')) ∧
    (∀ b, L.IsUnitAtPlace w b ↔ L.IsUnitAtPlace (L.c w) (star b)) ∧ (∀ b, L.IsUnitAtPlace w b → b ≠ 0) ∧ (∀ n : ℕ, ¬ L.l ∣ n → L.IsUnitAtPlace w n) ∧
    ∀ n : ℕ, ∃ b, L.IsUnitAtPlace w b ∧ (∃ b' b'', b - 1 = (L.l : O) ^ n * b' + (1 - L.e w) ^ n * b'') ∧
      ∀ u, u ≠ w → ∃ b' b'', b = (L.l : O) ^ n * b' + (1 - L.e u) ^ n * b'') ∧
  (∀ (X : AbelianSchemeWithAction O R g) (b : O), b ≠ 0 → IsLinearQuasiInvertible (X := X) (Y := X) (End.h (X.i b))) ∧
  (∀ (X Y Z : AbelianSchemeWithAction O R g) (f : Hom X.X Y.X) (f' : Hom Y.X Z.X), IsLinearQuasiInvertible f → IsLinearQuasiInvertible f' → IsLinearQuasiInvertible (Hom.comp f' f)) ∧
  (∀ (X Y : AbelianSchemeWithAction O R g) (f : Hom X.X Y.X) (f' : Hom Y.X X.X) (n : ℕ), 0 < n → IsOrderLinearHom X.i Y.i f →
    Hom.comp f' f = n • Hom.id X.X → IsLinearQuasiInvertible f' ∧ Hom.comp f f' = n • Hom.id Y.X) ∧
  (∀ (X Y Z : AbelianSchemeWithAction O R g) (f : Hom X.X Y.X) (ρ ρ' : Hom Y.X Z.X), IsLinearQuasiInvertible f →
    (Hom.comp ρ f = Hom.comp ρ' f → ρ = ρ') ∧ (IsOrderLinearHom X.i Z.i (Hom.comp ρ f) → IsOrderLinearHom Y.i Z.i ρ) ∧
    (IsLinearQuasiInvertible (Hom.comp ρ f) → IsLinearQuasiInvertible ρ) ∧ ∀ n : ℕ, 0 < n → n • ρ = n • ρ' → ρ = ρ') ∧
  ∀ (w : W) (X Y₁ Y₂ : AbelianSchemeWithAction O R g) (f₁ : Hom X.X Y₁.X) (f₂ : Hom X.X Y₂.X), IsLinearQuasiInvertible f₁ → IsOrderLinearHom X.i Y₂.i f₂ →
    (L.DividesAtPlace w f₁ f₂ ↔ (L.KernelAtPlace w f₁).le (L.KernelAtPlace w f₂)) ∧
    (∀ (Z : AbelianSchemeWithAction O R g) (h : Hom Z.X X.X), IsLinearQuasiInvertible h → (L.DividesAtPlace w (Hom.comp f₁ h) (Hom.comp f₂ h) ↔ L.DividesAtPlace w f₁ f₂)) ∧
    (∀ r : ℕ, L.DividesAtPlace w (L.l ^ r • f₁) (L.l ^ r • f₂) ↔ L.DividesAtPlace w f₁ f₂) ∧
    ∀ (r : ℕ) (f' : Hom Y₁.X X.X), Hom.comp f' f₁ = L.mul X r → (∀ u, L.DividesAtPlace u f₁ f₂) → ∃ ρ, Hom.comp ρ f₁ = f₂
def IsogenyDeterminedByKernelAt : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (R : Type) [CommRing R] [IsNoetherianRing R] (w : W) (r t : ℕ) (X Y₁ Y₂ : AbelianSchemeWithAction O R g) (c : Cl.Pic X.X.A) (c₁ : Cl.Pic Y₁.X.A)
  (c₂ : Cl.Pic Y₂.X.A) (f₁ : Hom X.X Y₁.X) (f₂ : Hom X.X Y₂.X), ¬ L.l ∣ t → IsPol Y₁ c₁ t → IsPol Y₂ c₂ t →
  (∀ (g₁ : Hom Y₁.X X.X) (g₂ : Hom Y₂.X X.X), IsOrderLinearHom X.i Y₁.i f₁ → IsOrderLinearHom X.i Y₂.i f₂ → Hom.comp g₁ f₁ = L.mul X r →
    Hom.comp g₂ f₂ = L.mul X r → Mult c c₁ f₁ (L.l ^ r) → Mult c c₂ f₂ (L.l ^ r) →
    (L.DividesAtPlace w f₁ f₂ ↔ L.DividesAtPlace (L.c w) f₂ f₁) ∧ ((∀ u, L.Eqv u f₁ f₂ ∨ L.Eqv (L.c u) f₁ f₂) → IsoBy c₁ c₂ f₁ f₂)) ∧
  (L.AtW w r c c₁ f₁ → L.AtW w r c c₂ f₂ → L.Eqv w f₁ f₂ ∨ L.Eqv (L.c w) f₁ f₂ → IsoBy c₁ c₂ f₁ f₂)
def AtCalc : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (R : Type) [CommRing R] [IsNoetherianRing R] (w : W) (X Y Z : AbelianSchemeWithAction O R g) (c : Cl.Pic X.X.A) (c' : Cl.Pic Y.X.A) (c'' : Cl.Pic Z.X.A),
  (∀ r, L.AtW w r c c (L.mul X r)) ∧ ∀ (r : ℕ) (f : Hom X.X Y.X), L.AtW w r c c' f → IsLinearQuasiInvertible f ∧ L.AtW (L.c w) r c c' f ∧
    (∀ s, L.AtW w (s + r) c c' (L.l ^ s • f)) ∧
    (∀ (s : ℕ) (f' : Hom Y.X Z.X), L.AtW w s c' c'' f' → L.AtW w (r + s) c c'' (Hom.comp f' f)) ∧
    (∀ (s t : ℕ) (f' : Hom Y.X Z.X), ¬ L.l ∣ t → IsPol Y c' t → L.AtW w (r + s) c c'' (Hom.comp f' f) → L.AtW w s c' c'' f') ∧
    (∀ f' : Hom Y.X X.X, Hom.comp f' f = L.mul X (2 * r) → L.AtW w r c' c f') ∧
    ∀ (s t : ℕ) (f₀ : Hom X.X Y.X), ¬ L.l ∣ t → IsPol X c t → f = L.l ^ s • f₀ → s ≤ r → L.AtW w (r - s) c c' f₀
def DegreeAtPlaceCalculus : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (w : W) (X Y Z : AbelianSchemeWithAction O R g) (f : Hom X.X Y.X), IsLinearQuasiInvertible f →
  (∃ d, L.HasKernelDegreeAtPlace w f d) ∧ (∀ d d', L.HasKernelDegreeAtPlace w f d → L.HasKernelDegreeAtPlace w f d' → d = d') ∧
  (∀ (f' : Hom Y.X Z.X) d d', IsLinearQuasiInvertible f' → L.HasKernelDegreeAtPlace w f d → L.HasKernelDegreeAtPlace w f' d' → L.HasKernelDegreeAtPlace w (Hom.comp f' f) (d + d')) ∧
  (∀ (f' : Hom X.X Z.X) d d', IsLinearQuasiInvertible f' → L.HasKernelDegreeAtPlace w f d → L.HasKernelDegreeAtPlace w f' d' → L.DividesAtPlace w f f' → d ≤ d' ∧ (d = d' → L.DividesAtPlace w f' f)) ∧
  (L.HasKernelDegreeAtPlace w f 0 ↔ L.DividesAtPlace w f (Hom.id X.X)) ∧ ∀ b, L.IsUnitAtPlace w b → L.HasKernelDegreeAtPlace w (End.h (X.i b)) 0
def Height : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (w : W) (X : AbelianSchemeWithAction O R g), 0 < g → Rank.r * Module.finrank ℤ O = g →
  L.HasKernelDegreeAtPlace w (L.mul X 1) (2 * Rank.r)
structure IsActionBaseChange {O : Type} [CommRing O] {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (φ : R →+* R') (X : AbelianSchemeWithAction O R g)
    (X' : AbelianSchemeWithAction O R' g) (a : X'.X.A ⟶ X.X.A) : Prop where
  bc : IsBC φ X.X X'.X a
  lin : ∀ b, Hom.m (End.h (X'.i b)) ≫ a = a ≫ Hom.m (End.h (X.i b))
def BCCalc : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (R : Type) [CommRing R] [IsNoetherianRing R] (R' : Type) [CommRing R'] [IsNoetherianRing R'] (φ : R →+* R'),
  (∀ X : AbelianSchemeWithAction O R g, ∃ X' a, IsActionBaseChange φ X X' a) ∧
  ∀ (X Y Z : AbelianSchemeWithAction O R g) (X' Y' Z' : AbelianSchemeWithAction O R' g) (a : _) (b : _) (e : _), IsActionBaseChange φ X X' a → IsActionBaseChange φ Y Y' b → IsActionBaseChange φ Z Z' e →
  (∀ c t, IsPol X c t → IsPol X' (Cl.pbc a c) t) ∧
  ((L.l : R) = 0 → ∀ n (τ : L.FrobeniusTwistData₃ n X Y) (X'' : AbelianSchemeWithAction O R' g) (τ' : L.FrobeniusTwistData₃ n X' X''), ∃ e' : X''.X.A ⟶ Y.X.A, IsActionBaseChange φ Y X'' e' ∧
    e' ≫ τ.gA = τ'.gA ≫ a ∧ Hom.m τ'.F ≫ e' = a ≫ Hom.m τ.F ∧ Hom.m τ'.V ≫ a = e' ≫ Hom.m τ.V) ∧
  ∀ (f : Hom X.X Y.X) (f' : Hom X'.X Y'.X), Hom.m f' ≫ b = a ≫ Hom.m f →
    (IsOrderLinearHom X.i Y.i f → IsOrderLinearHom X'.i Y'.i f') ∧ (IsLinearQuasiInvertible f → IsLinearQuasiInvertible f') ∧
    (∀ c c' m, Mult c c' f m → Mult (Cl.pbc a c) (Cl.pbc b c') f' m) ∧
    (∀ w d, Nontrivial R' → L.HasKernelDegreeAtPlace w f d → L.HasKernelDegreeAtPlace w f' d) ∧
    (∀ w r c c', L.AtW w r c c' f → L.AtW w r (Cl.pbc a c) (Cl.pbc b c') f') ∧
    ∀ (w : W) (h : Hom X.X Z.X) (h' : Hom X'.X Z'.X), Hom.m h' ≫ e = a ≫ Hom.m h → (L.DividesAtPlace w f h → L.DividesAtPlace w f' h') ∧
      (φ.FaithfullyFlat → IsLinearQuasiInvertible f → IsOrderLinearHom X.i Z.i h → L.DividesAtPlace w f' h' → L.DividesAtPlace w f h)
def TwCalc : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (R : Type) [CommRing R] [IsNoetherianRing R], (L.l : R) = 0 →
  (∀ n (X : AbelianSchemeWithAction O R g), ∃ X', Nonempty (L.FrobeniusTwistData₃ n X X')) ∧
  (∀ n (X' : AbelianSchemeWithAction O R g), Function.Bijective (fun y : R => y ^ L.l) → ∃ X, Nonempty (L.FrobeniusTwistData₃ n X X')) ∧
  (∀ n (X X' : AbelianSchemeWithAction O R g) (τ : L.FrobeniusTwistData₃ n X X'), IsLinearQuasiInvertible τ.F ∧ IsLinearQuasiInvertible τ.V ∧ Hom.comp τ.F τ.V = L.mul X' n ∧
    (∀ c, Mult c (Cl.pbc τ.gA c) τ.F (L.l ^ n) ∧ Adj c (Cl.pbc τ.gA c) τ.F τ.V) ∧
    (∀ X'' (τ' : L.FrobeniusTwistData₃ n X X''), ∃ θ : Hom X'.X X''.X, IsIso (Hom.m θ) ∧ IsOrderLinearHom X'.i X''.i θ ∧ Hom.m θ ≫ τ'.gA = τ.gA ∧
      Hom.comp θ τ.F = τ'.F ∧ Hom.comp τ'.V θ = τ.V) ∧
    (∀ m X'' (τ' : L.FrobeniusTwistData₃ m X' X''), ∃ τ'' : L.FrobeniusTwistData₃ (n + m) X X'', τ''.gA = τ'.gA ≫ τ.gA ∧ τ''.F = Hom.comp τ'.F τ.F ∧
      τ''.V = Hom.comp τ.V τ'.V) ∧
    (Function.Bijective (fun y : R => y ^ L.l) → ∀ c' t, IsPol X' c' t → ∃ c, Cl.pbc τ.gA c = c' ∧ IsPol X c t) ∧
    ∀ (Y Y' : AbelianSchemeWithAction O R g) (τ' : L.FrobeniusTwistData₃ n Y Y'),
      (∀ f : Hom X.X Y.X, ∃ f', τ.Map τ' f f') ∧
      (Function.Bijective (fun y : R => y ^ L.l) → ∀ f' : Hom X'.X Y'.X, ∃ f, τ.Map τ' f f') ∧
      ∀ f f', τ.Map τ' f f' → Hom.comp τ'.F f = Hom.comp f' τ.F ∧ Hom.comp f τ.V = Hom.comp τ'.V f' ∧
        (Function.Bijective (fun y : R => y ^ L.l) → (IsLinearQuasiInvertible f' → IsLinearQuasiInvertible f) ∧ (IsOrderLinearHom X'.i Y'.i f' → IsOrderLinearHom X.i Y.i f)))
def QuotEx : Prop := ∀ (O : Type) [CommRing O] [StarRing O] (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (X : AbelianSchemeWithAction O κ g)
  (S : PointSubfunctor X.X) (n N : ℕ), S.IsGrp → Ord X.X S n → 0 < N →
  (∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.X.P T), S T x → N • x = 0 ∧ ∀ b, S T (orderActionOnPoints X.i b x)) →
  ∃ (Y : AbelianSchemeWithAction O κ g) (π : Hom X.X Y.X) (π' : Hom Y.X X.X), IsOrderLinearHom X.i Y.i π ∧ Hom.comp π' π = N • Hom.id X.X ∧
    ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.X.P T), Hom.app π _ x = 0 ↔ S T x
def TanIn {κ : Type} [Field κ] {g : ℕ} {X : AbS κ g} (d : X.Lie) (S : PointSubfunctor X) (v : d.V) : Prop :=
  ∀ (h : Ideal.span {(DualNumber.eps : DualNumber κ)} * Ideal.span {DualNumber.eps} = ⊥),
    S (DualNumber κ) (d.τ (DualNumber κ) _ h (⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ ⊗ₜ v))
def FinSub : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (g : ℕ) (X : AbS κ g) (d : X.Lie) (S : PointSubfunctor X) (n : ℕ), Ord X S n →
  (∀ (g' : ℕ) (Y : AbS κ g') (h : Hom X Y), ∃ n', n' ≤ n ∧ Ord X (S.ker h) n') ∧
  Finite {x : X.P κ // S κ x} ∧ Nat.card {x : X.P κ // S κ x} ≤ n ∧
  (S.IsGrp → (Nat.card {x : X.P κ // S κ x} = n ↔ ∀ v, TanIn d S v → v = 0)) ∧
  (S κ 0 → (∀ x, S κ x → x = 0) →
    ((∀ v v', TanIn d S v → TanIn d S v' → ¬ LinearIndependent κ ![v, v']) → ∀ (S₁ S₂ : PointSubfunctor X) n₁ n₂, Ord X S₁ n₁ →
      Ord X S₂ n₂ → S₁.le S → S₂.le S → S₁.le S₂ ∨ S₂.le S₁) ∧
    ∀ (p f : ℕ) (σ : κ →+* κ) (X' : AbS κ g) (gA : X'.A ⟶ X.A) (F : Hom X X'), p.Prime → (p : κ) = 0 →
      (∀ y, σ y = y ^ p ^ f) → IsBC σ X X' gA → IsFrob gA (p ^ f) F →
      (n ≤ p ^ f → S.le (S.ker F)) ∧
      ((∀ v v', TanIn d S v → TanIn d S v' → ¬ LinearIndependent κ ![v, v']) → S.le (S.ker F) → n ≤ p ^ f)) ∧
  ∀ (p f : ℕ) (σ : κ →+* κ) (g' : ℕ) (Y Y' : AbS κ g') (gA : Y'.A ⟶ Y.A) (F : Hom Y Y') (h : Hom X Y), p.Prime → (p : κ) = 0 →
    (∀ y, σ y = y ^ p ^ f) → IsBC σ Y Y' gA → IsFrob gA (p ^ f) F → n ≤ p ^ f → (∀ x, S κ x → Hom.app h _ x = 0) →
    S.le (S.ker (Hom.comp F h))
def ZeroDifferentialFrobeniusDegree : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], (L.l : κ) = 0 → ∀ (w : W) (X X' : AbelianSchemeWithAction O κ g) (τ : L.FrobeniusTwistData₃ 1 X X') (d : X.X.Lie),
  L.HasKernelDegreeAtPlace w τ.F (Module.finrank κ (L.LieAlgebraPart w X d)) ∧
  (∀ (Y : AbelianSchemeWithAction O κ g) (h : Hom X.X Y.X), IsOrderLinearHom X.i Y.i h →
    (∀ v, v ∈ L.TangentKernelAt w X d h ↔ TanIn d (L.KernelAtPlace w h) v) ∧ (L.DividesAtPlace w τ.F h ↔ L.TangentKernelAt w X d h = L.LieAlgebraPart w X d)) ∧
  ∀ (D : O →+* Module.End κ d.V), (∀ b, Lie.IsDifferentialOf d d (End.h (X.i b)) (D b)) →
    L.LieAlgebraPart w X d = LinearMap.range (D (L.e w)) ∧ ∀ v, v ∈ L.LieAlgebraPart w X d ↔ D (L.e w) v = v
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
structure LocalIsogenyCalculus : Prop where
  adj : AdjCalc
  dv : DivisibilityAtPlaceCalculus
  fw : IsogenyDeterminedByKernelAt
  atPlace₃ : AtCalc
  dg : DegreeAtPlaceCalculus
  bc : BCCalc
  tw : TwCalc
  qt : QuotEx
  fs : FinSub
  dz : ZeroDifferentialFrobeniusDegree
def RkCalc : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], (L.l : κ) = 0 → ∀ (X : AbelianSchemeWithAction O κ g),
  (∀ d : X.X.Lie, (∀ w, L.HasKernelDegreeAtPlace w (L.mul X 1) (2 * Rank.r)) → ((∀ w, Module.finrank κ (L.LieAlgebraPart w X d) = Rank.r) ↔ L.HasHeightAndDimension X)) ∧
  (L.HasHeightAndDimension X → (∀ (Y : AbelianSchemeWithAction O κ g) (f : Hom X.X Y.X), IsLinearQuasiInvertible f → L.HasHeightAndDimension Y) ∧ (∀ (Y : AbelianSchemeWithAction O κ g) (f : Hom Y.X X.X), IsLinearQuasiInvertible f → L.HasHeightAndDimension Y) ∧
    ∀ w n X' (τ : L.FrobeniusTwistData₃ n X X'), L.HasKernelDegreeAtPlace w τ.F (Rank.r * n) ∧ L.HasKernelDegreeAtPlace w τ.V (Rank.r * n) ∧ L.HasKernelDegreeAtPlace w (L.mul X n) (2 * Rank.r * n))
def NilCalc : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], (L.l : κ) = 0 → ∀ (w : W) (X : AbelianSchemeWithAction O κ g), L.HasHeightAndDimension X →
  True ∧
  (∀ X' (τ : L.FrobeniusTwistData₃ 1 X X') (d : X'.X.Lie), True ∧
    (L.IsOrdinaryAtPlace₂ w X ↔ L.TangentKernelAt w X' d τ.V = ⊥) ∧ True ∧
    (L.IsOrdinaryAtPlace₂ w X → ∀ (T : Type) [CommRing T] [Algebra κ T] [IsLocalRing T] [Module.Finite κ T] (x : X.X.P T) (ρ : T →ₐ[κ] κ),
      L.KernelAtPlace w (L.mul X 1) T x → P.map X.X ρ x = 0 → Hom.app τ.F _ x = 0)) ∧
  (∃ e ≤ Rank.r, Nat.card {x : X.X.P κ // L.KernelAtPlace w (L.mul X 1) κ x} = L.l ^ e) ∧
  True ∧ True ∧
  (∀ (Y : AbelianSchemeWithAction O κ g) (f : Hom X.X Y.X), IsLinearQuasiInvertible f → True ∧ (L.IsOrdinaryAtPlace₂ w X ↔ L.IsOrdinaryAtPlace₂ w Y) ∧
    True) ∧
  (∀ n X' (τ : L.FrobeniusTwistData₃ n X X'), L.IsOrdinaryAtPlace₂ w X → ∀ (d : X'.X.Lie), 2 ≤ n → Module.finrank κ (L.TangentKernelAt w X' d τ.V) ≤ 1) ∧ True
def OrdinaryIsogenyDeterminedByPoints : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], (L.l : κ) = 0 → ∀ (w : W) (r t : ℕ) (X Y₁ Y₂ : AbelianSchemeWithAction O κ g) (c : Cl.Pic X.X.A) (c₁ : Cl.Pic Y₁.X.A)
  (c₂ : Cl.Pic Y₂.X.A) (f₁ : Hom X.X Y₁.X) (f₂ : Hom X.X Y₂.X) (d : ℕ), ¬ L.l ∣ t → L.HasHeightAndDimension X → IsPol X c t → IsPol Y₁ c₁ t →
  IsPol Y₂ c₂ t → L.AtW w r c c₁ f₁ → L.AtW w r c c₂ f₂ → L.IsOrdinaryAtPlace₂ w X → L.IsOrdinaryAtPlace₂ (L.c w) X → L.HasKernelDegreeAtPlace w f₁ d → L.HasKernelDegreeAtPlace w f₂ d →
  (∀ x : X.X.P κ, L.IsPrimaryPoint X w x ∨ L.IsPrimaryPoint X (L.c w) x → (Hom.app f₁ _ x = 0 ↔ Hom.app f₂ _ x = 0)) → IsoBy c₁ c₂ f₁ f₂
structure Tgt {O : Type} [CommRing O] [StarRing O] {R : Type} [CommRing R] {g : ℕ} (X : AbelianSchemeWithAction O R g) (t : ℕ) : Type 1 where
  Y : AbelianSchemeWithAction O R g
  c : Cl.Pic Y.X.A
  pol : IsPol Y c t
  f : Hom X.X Y.X
def FinCl {O : Type} [CommRing O] [StarRing O] {R : Type} [CommRing R] {g : ℕ} {X : AbelianSchemeWithAction O R g} {t : ℕ}
    (A : Tgt X t → Prop) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (lab : Tgt X t → ι), ∀ y y', A y → A y' → lab y = lab y' → IsoBy y.c y'.c y.f y'.f
def FiniteIsogenyType : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], (L.l : κ) = 0 → ∀ (w : W) (r t : ℕ) (X : AbelianSchemeWithAction O κ g) (c : Cl.Pic X.X.A), ¬ L.l ∣ t → L.HasHeightAndDimension X → IsPol X c t →
  L.IsOrdinaryAtPlace₂ w X → L.IsOrdinaryAtPlace₂ (L.c w) X → FinCl fun y : Tgt X t => L.AtW w r c y.c y.f
def FrobeniusAtPlaceCalculus : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (R : Type) [CommRing R] [IsNoetherianRing R], (L.l : R) = 0 → ∀ (w : W) (t : ℕ) (X Y₁ Y₂ : AbelianSchemeWithAction O R g) (c : Cl.Pic X.X.A) (c₁ : Cl.Pic Y₁.X.A)
  (c₂ : Cl.Pic Y₂.X.A), ¬ L.l ∣ t → IsPol X c t → IsPol Y₁ c₁ t → IsPol Y₂ c₂ t →
  (∀ f₁ f₂, L.IsFrobeniusType w c c₁ f₁ → L.IsFrobeniusType w c c₂ f₂ → IsoBy c₁ c₂ f₁ f₂) ∧
  (∀ f₁ f₂, L.IsPhi w c c₁ f₁ → L.IsPhi w c c₂ f₂ → IsoBy c₁ c₂ f₁ f₂) ∧
  (IsLocalRing R → ∀ f₁ f₂, L.IsIsogenyOfHeckeType w (2 * Rank.r) c c₁ f₁ → L.IsIsogenyOfHeckeType w (2 * Rank.r) c c₂ f₂ → IsoBy c₁ c₂ f₁ f₂) ∧
  (IsLocalRing R → ∀ (Y₃ : AbelianSchemeWithAction O R g) (c₃ : Cl.Pic Y₃.X.A) a₁ a₂ s, IsPol Y₃ c₃ t → L.IsFrobeniusType w c c₁ a₁ → L.IsFrobeniusType w c₁ c₂ a₂ →
    L.IsIsogenyOfHeckeType w (2 * Rank.r) c₃ c₂ s → ∃ h, L.IsPhi w c c₃ h ∧ Hom.comp s h = Hom.comp a₂ a₁)
inductive PhiIsogenyChain {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents O W) {R : Type} [CommRing R] {g : ℕ}
    (t : ℕ) (X : AbelianSchemeWithAction O R g) (c : Cl.Pic X.X.A) : List W → Tgt X t → Prop
  | nil (h : IsPol X c t) : PhiIsogenyChain L t X c [] ⟨X, c, h, Hom.id X.X⟩
  | cons (w : W) (ws : List W) (y : Tgt X t) (Z : AbelianSchemeWithAction O R g) (c' : Cl.Pic Z.X.A) (hp : IsPol Z c' t) (h : Hom y.Y.X Z.X) :
      PhiIsogenyChain L t X c ws y → L.IsPhi w y.c c' h → PhiIsogenyChain L t X c (w :: ws) ⟨Z, c', hp, Hom.comp h y.f⟩
def AllPhi : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (R : Type) [CommRing R] [IsNoetherianRing R], (L.l : R) = 0 → ∀ (t : ℕ) (X X' : AbelianSchemeWithAction O R g) (c : Cl.Pic X.X.A) (ws : List W) (y : Tgt X t)
  (τ : L.FrobeniusTwistData₃ 2 X X'), ¬ L.l ∣ t → IsPol X c t → ws ≠ [] → ws.Nodup → (∀ w, w ∈ ws ↔ L.c w ∉ ws) → PhiIsogenyChain L t X c ws y →
  IsoBy y.c (Cl.pbc τ.gA c) y.f (L.l ^ (ws.length - 1) • τ.F)
def FrobeniusAtPlaceRecognition : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], (L.l : κ) = 0 → ∀ (w : W) (t : ℕ) (X Y : AbelianSchemeWithAction O κ g) (c : Cl.Pic X.X.A) (c' : Cl.Pic Y.X.A), ¬ L.l ∣ t →
  L.HasHeightAndDimension X → IsPol X c t → IsPol Y c' t →
  (∀ f (d : X.X.Lie), L.IsIsogenyOfHeckeType w Rank.r c c' f → (L.IsFrobeniusType w c c' f ↔ L.TangentKernelAt w X d f = L.LieAlgebraPart w X d)) ∧
  (∀ f, L.IsIsogenyOfHeckeType w Rank.r c c' f → L.IsOrdinaryAtPlace₂ w X → (L.IsFrobeniusType w c c' f ↔ ∀ x : X.X.P κ, L.KernelAtPlace w f κ x → x = 0)) ∧ True ∧ True
def LangFixedBasis : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (p f n : ℕ) (V : Type) [AddCommGroup V] [Module κ V]
  [Module.Finite κ V] (Φ : V →+ V), p.Prime → (p : κ) = 0 → 0 < f → Module.finrank κ V = n → Function.Injective Φ →
  (∀ (a : κ) v, Φ (a • v) = a ^ p ^ f • Φ v) → ∃ b : Module.Basis (Fin n) κ V, ∀ i, Φ (b i) = b i
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS Inv KEq IsOrderLinearHom HasQuasiInverse Sp spm tp)
open AbS
variable {k : Type} [Field k] [NumberField k]
def ModEx : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (R : Type) [CommRing R],
  IsUnit (i.n : R) → IsUnit (i.t : R) → Nonempty (Mod i R)
def ObjectBaseChange₂ : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (T T' : Type) [CommRing T] [CommRing T']
  (φ : T →+* T'),
  (∀ (i : Lev D) (u : NaiveModuliObject i T), ∃ (u' : NaiveModuliObject i T') (gA : u'.X.A ⟶ u.X.A), u.IsNaiveObjectBaseChange φ u' gA) ∧
  (∀ (t : ℕ) (u : PObj D t T), ∃ (u' : PObj D t T') (gA : u'.X.A ⟶ u.X.A), u.IsPolarisedBaseChange φ u' gA) ∧
  ∀ (X : AbS T D.g) (X' : AbS T' D.g) (gA : X'.A ⟶ X.A) (ι : D.O →+* End X) (ι' : D.O →+* End X'),
    IsBC φ X X' gA → (∀ b, Hom.m (End.h (ι' b)) ≫ gA = gA ≫ Hom.m (End.h (ι b))) →
    (∀ s : 𝓞 k →+* T, IsUnit (s D.dis) → KottwitzCondition D s X ι → KottwitzCondition D (φ.comp s) X' ι') ∧
    ∀ (L : X.A.Modules) (L' : X'.A.Modules) (t : ℕ), Inv L → Inv L' → LocallyIsomorphicOnBase X' (pb gA L) L' → KEq X L t → KEq X' L' t
def DescInj : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (T : Type) [CommRing T]
  [IsNoetherianRing T] (s : 𝓞 k →+* T) (u : NaiveModuliObject i T), i.Ok s →
  (∀ x : T, x ≠ 0 → ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (φ : T →+* Ω) (u' : NaiveModuliObject i Ω)
    (gA : u'.X.A ⟶ u.X.A), φ x ≠ 0 ∧ u.IsNaiveObjectBaseChange φ u' gA ∧ KottwitzCondition D (φ.comp s) u'.X u'.ι ∧ KEq u'.X u'.u.pol i.t) →
  KottwitzCondition D s u.X u.ι ∧ KEq u.X u.u.pol i.t
def RelCalc : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [CharZero Ω] (s : 𝓞 k →+* Ω),
  (∀ p : InfiniteLevelPoint D s, Rel 1 p p) ∧
  (∀ δ δ' (p p' p'' : InfiniteLevelPoint D s), Rel δ p p' → Rel δ' p' p'' → Rel (δ * δ') p p'') ∧
  (∀ δ (p p' : InfiniteLevelPoint D s), Rel δ p p' → Rel δ⁻¹ p' p) ∧
  (∀ p p' : InfiniteLevelPoint D s, Rel 1 p p' → ∃ θ, PObj.IsIsoBy p.toPObj p'.toPObj θ ∧ ∀ y, Hom.app θ _ (p.μ.η y) = p'.μ.η y) ∧
  (∀ (δ : D.G) (p p' : InfiniteLevelPoint D s) (m : ℕ), Rel δ p p' → 0 < m → (∀ y ∈ D.Λ, m • δ⁻¹ • y ∈ D.Λ) →
    ∃ φ : Hom p.X p'.X, IsOrderLinearHom p.i p'.i φ ∧ HasQuasiInverse φ ∧ (∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p'.μ.η (m • y)) ∧
      ∀ (c : ℚ) (c₁ c₂ : ℕ), D.Sim δ c → 0 < c → 0 < c₂ → (c₁ : ℚ) * c = m ^ 2 * c₂ →
        SameCl p.X (tp (pb (Hom.m φ) p'.L) c₂) (tp p.L c₁)) ∧
  ∀ (i : Lev D) (a : D.G) (p : InfiniteLevelPoint D s), a ∈ i.K → Rel a p p → a = 1
def Act : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [CharZero Ω] (s : 𝓞 k →+* Ω) (p : InfiniteLevelPoint D s) (δ : D.G), IsUnit (s D.dis) → ∃ p', Rel δ p p'
def Entry : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [CharZero Ω] (s : 𝓞 k →+* Ω) (i : Lev D) (p : InfiniteLevelPoint D s), ∃ u, IsImageAtLevel i p u
def LevelStructureCalculus : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [CharZero Ω] (s : 𝓞 k →+* Ω) (i : Lev D), IsUnit (s D.dis) →
  (∀ u : NaiveModuliObject i Ω, u.Adm s ↔ ∃ p : InfiniteLevelPoint D s, IsImageAtLevel i p u) ∧
  (∀ u : NaiveModuliObject i Ω, u.Adm s → KEq u.X u.u.pol i.t) ∧
  ∀ (p p' : InfiniteLevelPoint D s) (u u' : NaiveModuliObject i Ω), IsImageAtLevel i p u → IsImageAtLevel i p' u' → (u.Iso u' ↔ ∃ a ∈ i.K, Rel a p p')
def AdmClopen : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (T : Type) [CommRing T]
  [IsNoetherianRing T] [Algebra ℚ T] (s : 𝓞 k →+* T) (u : NaiveModuliObject i T), IsUnit (s D.dis) →
  ∃ C : Set (PrimeSpectrum T), IsClopen C ∧ ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (φ : T →+* Ω)
    (u' : NaiveModuliObject i Ω) (gA : u'.X.A ⟶ u.X.A), u.IsNaiveObjectBaseChange φ u' gA →
    (u'.Adm (φ.comp s) ↔ PrimeSpectrum.comap φ (closedPoint Ω) ∈ C)
def ShEx : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (R : Type) [CommRing R]
  [IsDedekindDomain R] (s₀ : 𝓞 k →+* R), Function.Injective s₀ → i.Ok s₀ →
  Nonempty (Sh i s₀) ∧ ∀ S : Sh i s₀,
    (∀ (R' : Type) [CommRing R'] [IsDomain R'] [Algebra R R'] (M₀ : Submonoid R) [IsLocalization M₀ R'],
      ∃ (S' : Sh i ((algebraMap R R').comp s₀)) (jM : S'.M ⟶ S.M) (j : S'.X ⟶ S.X),
        IsPullback j S'.f S.f (spm (algebraMap R R')) ∧ j ≫ S.c = S'.c ≫ jM ∧
        ∀ (T : Type) [CommRing T] (s : R' →+* T) (u : NaiveModuliObject i T),
          S'.pt s u ≫ jM = S.pt (s.comp (algebraMap R R')) u) ∧
    ∀ (T : Type) [CommRing T] (s : R →+* T) (u : NaiveModuliObject i T) (x : Sp T ⟶ S.X) (U : S.X.Opens),
      IsAffineOpen U → ⊤ ≤ x ⁻¹ᵁ U → x ≫ S.c = S.pt s u →
      KottwitzCondition D (s.comp s₀) u.X u.ι ∧ KEq u.X u.u.pol i.t
def Lev.full {D : Dat k} (i : Lev D) (M : ℕ) (hM : 0 < M) : Lev D where
  n := i.n
  t := i.t
  r := i.r + 2 * D.g
  m := i.m * M
  x := Fin.append i.x fun j => (M : ℚ)⁻¹ • D.e j
  hn := i.hn
  ht := i.ht
  hm := Nat.mul_pos i.hm hM
  hx := fun s => by
    refine Fin.addCases (fun a => ?_) (fun j => ?_) s
    · rw [Fin.append_left, mul_comm, mul_smul]; exact nsmul_mem (i.hx a) _
    · rw [Fin.append_right, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ M, smul_smul,
        mul_inv_cancel₀ (by exact_mod_cast hM.ne'), one_smul]
      exact nsmul_mem (D.e_mem j) _
def IsHeckeMap {D : Dat k} {i j : Lev D} {K : Type} [Field K] {s₀ : 𝓞 k →+* K} (S : Sh i s₀) (S' : Sh j s₀)
    (δ : D.G) (a : S.X ⟶ S'.X) : Prop :=
  a ≫ S'.f = S.f ∧ ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : K →+* Ω) (p p' : InfiniteLevelPoint D (s.comp s₀))
    (u : NaiveModuliObject i Ω) (u' : NaiveModuliObject j Ω) (x : Sp Ω ⟶ S.X), Rel δ p p' → IsImageAtLevel i p u → IsImageAtLevel j p' u' →
    x ≫ S.c = S.pt s u → x ≫ a ≫ S'.c = S'.pt s u'
def EtFor : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (M : ℕ) (hM : 0 < M)
  (K : Type) [Field K] [CharZero K] (s₀ : 𝓞 k →+* K) (S : Sh (i.full M hM) s₀) (S' : Sh i s₀),
  Function.Injective s₀ → ∃ a, IsHeckeMap S S' 1 a ∧ IsFinite a ∧ Etale a ∧ Surjective a
def HeckeFull : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i j : Lev D) (δ : D.G),
  ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ∀ (K : Type) [Field K] [CharZero K] (s₀ : 𝓞 k →+* K)
    (S : Sh (i.full M hM) s₀) (S' : Sh j s₀), Function.Injective s₀ → IsProper S'.f → ∃ a, IsHeckeMap S S' δ a
def HeckeMap : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (K : Type) [Field K] [CharZero K]
  (s₀ : 𝓞 k →+* K), Function.Injective s₀ → (∀ (i : Lev D) (S : Sh i s₀), IsProper S.f) →
  ∀ (i j : Lev D) (δ : D.G) (S : Sh i s₀) (S' : Sh j s₀), (∀ a ∈ i.K, δ⁻¹ * a * δ ∈ j.K) →
  ∃ a, IsHeckeMap S S' δ a ∧ IsFinite a ∧ Etale a ∧ Surjective a ∧ ∀ a', IsHeckeMap S S' δ a' → a' = a

def ExtObj : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (O : Type) [CommRing O]
  [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (K : Type) [Field K] [Algebra O K] [IsFractionRing O K]
  (u : NaiveModuliObject i K) (Y : AbS O D.g) (gY : u.X.A ⟶ Y.A), IsUnit (i.n : O) → IsUnit (i.t : O) →
  IsBC (algebraMap O K) Y u.X gY → KEq u.X u.u.pol i.t →
  ∃ (O' K' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : Field K')
    (_ : Algebra O' K') (_ : IsFractionRing O' K') (φ : O →+* O') (_ : IsLocalHom φ) (χ : K →+* K')
    (v : NaiveModuliObject i O') (u' : NaiveModuliObject i K') (g₁ : u'.X.A ⟶ u.X.A) (g₂ : u'.X.A ⟶ v.X.A),
    χ.comp (algebraMap O K) = (algebraMap O' K').comp φ ∧ u.IsNaiveObjectBaseChange χ u' g₁ ∧ v.IsNaiveObjectBaseChange (algebraMap O' K') u' g₂
end SG

end
end
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS Inv KEq Nrm IsOrderLinearHom Pos RatModInt Ros orderActionOnPoints spm tp)
open AbS
namespace LevelGroupActionPolarization
open _root_.UnitaryShimuraModels.LevelGroupActionPolarization

def KottwitzIsogenyInvariant : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω : Type) [Field Ω] [CharZero Ω]
  (s : 𝓞 k →+* Ω) (X X' : AbS Ω D.g) (i : D.O →+* End X) (i' : D.O →+* End X') (φ : Hom X X')
  (ψ : Hom X' X) (n : ℕ), 0 < n → IsOrderLinearHom i i' φ → Hom.comp ψ φ = n • Hom.id X →
  Hom.comp φ ψ = n • Hom.id X' → KottwitzCondition D s X i → KottwitzCondition D s X' i'

def Pol : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [CharZero Ω] (s : 𝓞 k →+* Ω) (p : InfiniteLevelPoint D s) (δ : D.G) (m : ℕ) (X' : AbS Ω D.g) (i' : D.O →+* End X')
  (φ : Hom p.X X') (ψ : Hom X' p.X) (n : ℕ) (η' : D.V →+ X'.P Ω), 0 < m → 0 < n → IsOrderLinearHom p.i i' φ →
  Hom.comp ψ φ = n • Hom.id p.X → Hom.comp φ ψ = n • Hom.id X' →
  (∀ (b : D.O) y, η' (b • y) = orderActionOnPoints i' b (η' y)) → (∀ y, η' y = 0 ↔ y ∈ D.Λ) →
  (∀ (x : X'.P Ω) (N : ℕ), 0 < N → N • x = 0 → ∃ y, η' y = x) →
  (∀ y, Hom.app φ (spm (algebraMap Ω Ω)) (p.μ.η (δ • y)) = η' (m • y)) →
  ∃ (L' : X'.A.Modules) (c c' : ℕ), Inv L' ∧ KEq X' L' 1 ∧ Nrm X' i' (D.a : D.O) L' ∧ Ros X' i' L' ∧
    Pos X' L' ∧ 0 < c ∧ 0 < c' ∧ SameCl p.X (tp (pb (Hom.m φ) L') c') (tp p.L c) ∧
    ∃ ζ : Multiplicative RatModInt →* Ωˣ, Function.Injective ζ ∧ ∀ (r : ℕ) (y y' : D.V), 0 < r →
      r • y ∈ D.Λ → r • y' ∈ D.Λ → RiemannForm.IsLevelPairingValue X'.f X'.L L' r (η' y) (η' y')
        (ζ (Multiplicative.ofAdd (D.ψ ((1 * r) • y) y')) : Ωˣ)

end LevelGroupActionPolarization
end SG

end
end
section
open CategoryTheory AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS)
open AbS
namespace LevelGroupActionPolarization
open _root_.UnitaryShimuraModels.LevelGroupActionPolarization
variable {k : Type} [Field k] [NumberField k]

def tw (D : Dat k) (δ : D.G) (m : ℕ) : D.V →+ D.V :=
  (DistribSMul.toAddMonoidHom D.V ((m : ℚ)⁻¹)).comp (DistribSMul.toAddMonoidHom D.V δ)

theorem tw_apply (D : Dat k) (δ : D.G) (m : ℕ) (y : D.V) : tw D δ m y = (m : ℚ)⁻¹ • δ • y := rfl

theorem g_nsmul (D : Dat k) (δ : D.G) (m : ℕ) (y : D.V) : δ • (m • y) = m • δ • y :=
  map_nsmul (DistribSMul.toAddMonoidHom D.V δ) m y

theorem inv_nsmul (D : Dat k) (m : ℕ) (hm : 0 < m) (y : D.V) : (m : ℚ)⁻¹ • (m • y) = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hm.ne'), one_smul]

theorem nsmul_inv (D : Dat k) (m : ℕ) (hm : 0 < m) (y : D.V) : m • ((m : ℚ)⁻¹ • y) = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hm.ne'), one_smul]

theorem tw_nsmul (D : Dat k) (δ : D.G) (m : ℕ) (hm : 0 < m) (y : D.V) : tw D δ m (m • y) = δ • y := by
  rw [tw_apply, g_nsmul, inv_nsmul _ _ hm]

theorem back_tw (D : Dat k) (δ : D.G) (m : ℕ) (hm : 0 < m) (y : D.V) : m • δ⁻¹ • tw D δ m y = y := by
  rw [tw_apply, ← g_nsmul, nsmul_inv _ _ hm, inv_smul_smul]

theorem tw_back (D : Dat k) (δ : D.G) (m : ℕ) (hm : 0 < m) (y : D.V) : tw D δ m (m • δ⁻¹ • y) = y := by
  rw [tw_nsmul _ _ _ hm, smul_inv_smul]

theorem nsmul_tw (D : Dat k) (δ : D.G) (m : ℕ) (hm : 0 < m) (y : D.V) : m • tw D δ m y = δ • y := by
  rw [tw_apply, nsmul_inv _ _ hm]

theorem tw_O (D : Dat k) (δ : D.G) (m : ℕ) (b : D.O) (y : D.V) : tw D δ m (b • y) = b • tw D δ m y := by
  rw [tw_apply, tw_apply, D.G_lin]
  exact (map_rat_smul (DistribSMul.toAddMonoidHom D.V b) _ _).symm

end LevelGroupActionPolarization
end SG

end
end
section
open CategoryTheory AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS orderActionOnPoints spm)
open AbS
namespace LevelGroupActionPolarization
open _root_.UnitaryShimuraModels.LevelGroupActionPolarization
export _root_.UnitaryShimuraModels.LevelGroupActionPolarization (Quot)

theorem act_aux (hQ : Quot) (hK : KottwitzIsogenyInvariant) (hP : Pol) {k : Type} [Field k] [NumberField k] (D : Dat k)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : 𝓞 k →+* Ω) (p : InfiniteLevelPoint D s) (δ : D.G) :
    ∃ p', Rel δ p p' := by
  obtain ⟨m, hm, hmΛ⟩ := D.G_commensurable δ⁻¹
  obtain ⟨n₀, hn₀, hn₀Λ⟩ := D.G_commensurable δ
  set t := spm (algebraMap Ω Ω) with ht
  let H : AddSubgroup (p.X.P Ω) := AddSubgroup.map (p.μ.η.comp (tw D δ m)) D.Λ.toAddSubgroup
  have memH : ∀ x, x ∈ H ↔ ∃ z ∈ D.Λ, p.μ.η (tw D δ m z) = x := fun x => Iff.rfl
  have hHt : ∃ N : ℕ, 0 < N ∧ ∀ x ∈ H, N • x = 0 := by
    refine ⟨n₀ * m, Nat.mul_pos hn₀ hm, fun x hx => ?_⟩
    obtain ⟨z, hz, rfl⟩ := (memH x).1 hx
    rw [← map_nsmul, (p.μ.ker _), ← smul_smul, nsmul_tw _ _ _ hm]
    exact hn₀Λ z hz
  have hHO : ∀ (b : D.O) (x : p.X.P Ω), x ∈ H → orderActionOnPoints p.i b x ∈ H := by
    intro b x hx
    obtain ⟨z, hz, rfl⟩ := (memH _).1 hx
    exact (memH _).2 ⟨b • z, D.Λ.smul_mem b hz, by rw [tw_O, p.μ.lin]⟩
  obtain ⟨X', i', φ, ψ, n, hn, hOL, hψφ, hφψ, hsurj, hker⟩ := hQ Ω D.g p.X D.O p.i H hHt hHO
  let η' : D.V →+ X'.P Ω := (Hom.app φ t).comp (p.μ.η.comp (tw D δ m))
  have η'_apply : ∀ y, η' y = Hom.app φ t (p.μ.η (tw D δ m y)) := fun y => rfl
  have hrel : ∀ y, Hom.app φ t (p.μ.η (δ • y)) = η' (m • y) := fun y => by
    rw [η'_apply, tw_nsmul _ _ _ hm]
  have hlin : ∀ (b : D.O) y, η' (b • y) = orderActionOnPoints i' b (η' y) := fun b y => by
    rw [η'_apply, η'_apply, tw_O, p.μ.lin]
    show _ = Hom.app (End.h (i' b)) t _
    rw [← Hom.comp_app, hOL b, Hom.comp_app]
  have hkerη : ∀ y, η' y = 0 ↔ y ∈ D.Λ := fun y => by
    rw [η'_apply, hker, memH]
    constructor
    · rintro ⟨z, hz, he⟩
      have h1 : p.μ.η (tw D δ m (z - y)) = 0 := by rw [map_sub, map_sub, he, sub_self]
      rw [p.μ.ker] at h1
      have h2 := hmΛ _ h1
      rw [back_tw _ _ _ hm] at h2
      have := D.Λ.sub_mem hz h2
      rwa [sub_sub_cancel] at this
    · intro hy; exact ⟨y, hy, rfl⟩
  have hsur : ∀ (x : X'.P Ω) (N : ℕ), 0 < N → N • x = 0 → ∃ y, η' y = x := by
    intro x' N hN hx'
    obtain ⟨x, rfl⟩ := hsurj x'
    rw [← map_nsmul, hker] at hx'
    obtain ⟨N', hN', hN'H⟩ := hHt
    have h0 : (N' * N) • x = 0 := by rw [← smul_smul]; exact hN'H _ hx'
    obtain ⟨y, rfl⟩ := p.μ.surj x (N' * N) (Nat.mul_pos hN' hN) h0
    exact ⟨m • δ⁻¹ • y, by rw [η'_apply, tw_back _ _ _ hm]⟩
  obtain ⟨L', c, c', hinv, hK1, hnrm, hros, hpos, hc, hc', hsame, hweil⟩ :=
    hP k D Ω s p δ m X' i' φ ψ n η' hm hn hOL hψφ hφψ hlin hkerη hsur hrel
  have hkott : KottwitzCondition D s X' i' := hK k D Ω s p.X X' p.i i' φ ψ n hn hOL hψφ hφψ p.kott
  let p' : InfiniteLevelPoint D s :=
    { X := X', i := i', L := L', inv := hinv, ker := hK1, nrm := hnrm, ros := hros, pos := hpos,
      kott := hkott, μ := { η := η', lin := hlin, ker := hkerη, surj := hsur, weil := hweil } }
  exact ⟨p', m, c, c', φ, hm, hc, hc', hOL, hsame, hrel⟩

end LevelGroupActionPolarization

theorem levelGroupAction_of_quot_kottwitz_pol (hQ : LevelGroupActionPolarization.Quot) (hK : LevelGroupActionPolarization.KottwitzIsogenyInvariant) (hP : LevelGroupActionPolarization.Pol) : SG.Act :=
  fun k _ _ D Ω _ _ _ s p δ _ => LevelGroupActionPolarization.act_aux hQ hK hP D Ω s p δ

end SG

end
end
section
open CategoryTheory AlgebraicGeometry NumberField
open scoped TensorProduct
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS ExistsUniqueLieDifferential LieEx)
open AbS
namespace LevelGroupActionPolarization
open _root_.UnitaryShimuraModels.LevelGroupActionPolarization
export _root_.UnitaryShimuraModels.LevelGroupActionPolarization (cj conj_apply_linearEquiv dcomp_eq)

theorem kottwitzIsogenyInvariant_of (hE : LieEx) (hD : ExistsUniqueLieDifferential) : KottwitzIsogenyInvariant := by
  intro k _ _ D Ω _ _ s X X' i i' φ ψ n hn hOL hψφ hφψ hK
  obtain ⟨d, Dv, hDv, hrk⟩ := hK
  obtain ⟨d'⟩ := (hE Ω D.g X').1
  obtain ⟨A, hA, -⟩ := hD Ω D.g D.g X X' d d' φ
  obtain ⟨B, hB, -⟩ := hD Ω D.g D.g X' X d' d ψ
  have hBA := dcomp_eq hD d d' φ ψ n A B hA hB hψφ
  have hAB := dcomp_eq hD d' d ψ φ n B A hB hA hφψ
  have hn' : (n : Ω) ≠ 0 := by exact_mod_cast hn.ne'
  let e : d.V ≃ₗ[Ω] d'.V := LinearEquiv.ofLinear A ((n : Ω)⁻¹ • B)
    (by
      ext v; have h := LinearMap.congr_fun hAB v
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h ⊢
      rw [map_smul, h, ← Nat.cast_smul_eq_nsmul Ω, smul_smul, inv_mul_cancel₀ hn', one_smul])
    (by
      ext v; have h := LinearMap.congr_fun hBA v
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h ⊢
      rw [h, ← Nat.cast_smul_eq_nsmul Ω, smul_smul, inv_mul_cancel₀ hn', one_smul])
  have he : ∀ v, e v = A v := fun v => rfl
  refine ⟨d', (cj e).comp Dv, ?_, ?_⟩
  · intro b T _ _ I h a v'
    obtain ⟨v, rfl⟩ := e.surjective v'
    rw [RingHom.comp_apply, conj_apply_linearEquiv, he, he, ← hA, ← hA, ← Hom.comp_app, ← hOL b, Hom.comp_app, hDv b]
  · intro j 𝔭
    set c := s (D.τ j D.α)
    have hmap : (LinearMap.ker (Dv D.α - c • (1 : Module.End Ω d.V))).map (e : d.V →ₗ[Ω] d'.V) =
        LinearMap.ker (((cj e).comp Dv) D.α - c • (1 : Module.End Ω d'.V)) := by
      ext x
      obtain ⟨v, rfl⟩ := e.surjective x
      rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker, e.symm_apply_apply]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, RingHom.comp_apply, conj_apply_linearEquiv]
      rw [← map_smul, ← map_sub, LinearEquiv.map_eq_zero_iff]
    rw [← congrFun (Module.rankAtStalk_eq_of_equiv (LinearEquiv.ofSubmodules e _ _ hmap)) 𝔭]
    exact hrk j 𝔭

end LevelGroupActionPolarization
end SG

end
end
section
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (lieD_holds lieEx_holds)

theorem Act_of_quot_pol (hQ : LevelGroupActionPolarization.Quot) (hP : LevelGroupActionPolarization.Pol) : SG.Act :=
  levelGroupAction_of_quot_kottwitz_pol hQ (LevelGroupActionPolarization.kottwitzIsogenyInvariant_of lieEx_holds lieD_holds) hP

end SG

end
end
section
open CategoryTheory AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS Inv KEq Nrm Pos RatModInt Ros orderActionOnPoints tp)
open AbS
namespace LevelGroupActionPolarization
open _root_.UnitaryShimuraModels.LevelGroupActionPolarization
export _root_.UnitaryShimuraModels.LevelGroupActionPolarization (PolPull)

def PolRoot : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [CharZero Ω] (X : AbS Ω D.g) (i : D.O →+* End X) (N : X.A.Modules) (η : D.V →+ X.P Ω) (s : ℕ)
  (ζ : Multiplicative RatModInt →* Ωˣ), 0 < s → Inv N → Ros X i N → Pos X N →
  (∀ (b : D.O) y, η (b • y) = orderActionOnPoints i b (η y)) → (∀ y, η y = 0 ↔ y ∈ D.Λ) →
  (∀ (x : X.P Ω) (M : ℕ), 0 < M → M • x = 0 → ∃ y, η y = x) → Function.Injective ζ →
  (∀ (r : ℕ) (y y' : D.V), 0 < r → r • y ∈ D.Λ → r • y' ∈ D.Λ →
    RiemannForm.IsLevelPairingValue X.f X.L N r (η y) (η y') (ζ (Multiplicative.ofAdd (D.ψ ((s * r) • y) y')) : Ωˣ)) →
  ∃ L' : X.A.Modules, Inv L' ∧ KEq X L' 1 ∧ Nrm X i (D.a : D.O) L' ∧ Ros X i L' ∧ Pos X L' ∧
    (∀ (g' : ℕ) (Y : AbS Ω g') (φ : Hom Y X), SameCl Y (tp (pb (Hom.m φ) L') s) (pb (Hom.m φ) N)) ∧
    ∃ ζ' : Multiplicative RatModInt →* Ωˣ, Function.Injective ζ' ∧ ∀ (r : ℕ) (y y' : D.V), 0 < r →
      r • y ∈ D.Λ → r • y' ∈ D.Λ → RiemannForm.IsLevelPairingValue X.f X.L L' r (η y) (η y')
        (ζ' (Multiplicative.ofAdd (D.ψ ((1 * r) • y) y')) : Ωˣ)

end LevelGroupActionPolarization
end SG

end
end
section
open CategoryTheory AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS ClCalc)
open AbS
namespace LevelGroupActionPolarization
open _root_.UnitaryShimuraModels.LevelGroupActionPolarization
export _root_.UnitaryShimuraModels.LevelGroupActionPolarization (PolPull)

variable {k : Type} [Field k] [NumberField k]

theorem psi_move (D : Dat k) (a : ℕ) (x y : D.V) : D.ψ x (a • y) = D.ψ (a • x) y := by
  rw [map_nsmul, map_nsmul, AddMonoidHom.nsmul_apply]

theorem g_rat (D : Dat k) (δ : D.G) (q : ℚ) (y : D.V) : δ • (q • y) = q • δ • y :=
  map_rat_smul (DistribSMul.toAddMonoidHom D.V δ) q y

end LevelGroupActionPolarization
end SG

end
end
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
section
open Polynomial NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
namespace Adm
open _root_.UnitaryShimuraModels.Adm
export _root_.UnitaryShimuraModels.Adm (isUnit_of_ne_zero)
variable {k : Type} [Field k] [NumberField k] (D : Dat k) {R : Type} [CommRing R] (s : 𝓞 k →+* R)
  {E : Type} [Ring E] [Algebra R E] (ρ : D.O →+* E)

theorem a_rel : (D.a : D.O) * D.a - D.t₀ * D.a + D.m₀ = 0 := by
  have h1 : star (D.a : D.O) = D.t₀ - D.a := eq_sub_of_add_eq' D.a_tr
  have h2 := D.a_mul_star
  rw [h1, mul_sub, ← Int.cast_comm] at h2
  rw [← h2]; abel

theorem quad_rel : aeval (ρ D.α) (∏ j, (X - C (s (D.τ j D.α)))) = 0 := by
  have h : (∏ j, (X - C (s (D.τ j D.α)))) = D.pol.map (Int.castRingHom R) := by
    rw [show Int.castRingHom R = s.comp (Int.castRingHom (𝓞 k)) from RingHom.ext_int _ _, ← Polynomial.map_map,
      D.pol_map, Polynomial.map_prod]
    simp
  rw [h, ← algebraMap_int_eq, aeval_map_algebraMap]
  exact (Polynomial.aeval_algHom_apply ρ.toIntAlgHom D.α D.pol).trans (by rw [D.pol_α, map_zero])

theorem z_rel [Algebra ℚ R] (j : D.I) : ∃ Q : R[X],
    (ρ D.α - algebraMap R E (s (D.τ j D.α))) * aeval (ρ D.α) Q = 0 ∧ IsUnit (Q.eval (s (D.τ j D.α))) := by
  refine ⟨∏ j' ∈ Finset.univ.erase j, (X - C (s (D.τ j' D.α))), ?_, ?_⟩
  · have h := _root_.IwahoriModel.SG.Adm.quad_rel D s ρ
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_sub, aeval_X, aeval_C] at h
    exact h
  · have h : eval (s (D.τ j D.α)) (∏ j' ∈ Finset.univ.erase j, (X - C (s (D.τ j' D.α)))) =
        s (∏ j' ∈ Finset.univ.erase j, (D.τ j D.α - D.τ j' D.α)) := by
      simp [eval_prod, map_prod]
    rw [h]
    exact isUnit_of_ne_zero s _ (Finset.prod_ne_zero_iff.mpr fun j' hj' =>
      sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj') (D.sep h).symm)

end Adm
end SG

end
end
section
open CategoryTheory AlgebraicGeometry TensorProduct Module NumberField IsLocalRing
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS LieAlgebraBaseChange ExistsUniqueLieDifferential LieEx)
open AbS
namespace Adm
open _root_.UnitaryShimuraModels.Adm
export _root_.UnitaryShimuraModels.Adm (LieDifferentialRingHom Dv_eq_conj_baseChange isD_Dv eq_Dv_of_isD baseChangeConj baseChangeConj_algebraMap conj_zero_iff finrank_conj isClopen_iInter isClopen_rank ker_eq_range quadE zE)
variable {k : Type} [Field k] [NumberField k]

namespace LagrangeEigenspaceKernel
open Polynomial
variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]

theorem aeval_eigen (A : Module.End R M) (x : R) (v : M) (h : A v = x • v) (q : R[X]) :
    aeval A q v = q.eval x • v := by
  have hp : ∀ n : ℕ, (A ^ n) v = x ^ n • v := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Module.End.mul_apply, h, map_smul, ih, smul_smul, ← pow_succ']
  induction q using Polynomial.induction_on' with
  | add p q hp' hq' => rw [map_add, LinearMap.add_apply, hp', hq', eval_add, add_smul]
  | monomial n a => rw [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, hp, eval_monomial, smul_smul]

theorem ker_lagrange (A : Module.End R M) (x : R) (q : R[X]) (h0 : aeval A ((X - C x) * q) = 0) (h1 : q.eval x = 1) :
    IsIdempotentElem (aeval A q) ∧ LinearMap.ker (A - x • (1 : Module.End R M)) = LinearMap.range (aeval A q) := by
  have hw : ∀ w, A (aeval A q w) = x • aeval A q w := fun w => by
    have := LinearMap.congr_fun h0 w
    rw [map_mul, map_sub, aeval_X, aeval_C, Module.End.mul_apply, LinearMap.sub_apply, Module.algebraMap_end_apply,
      LinearMap.zero_apply, sub_eq_zero] at this
    exact this
  have hfix : ∀ v, A v = x • v → aeval A q v = v := fun v hv => by rw [aeval_eigen A x v hv, h1, one_smul]
  refine ⟨LinearMap.ext fun w => hfix _ (hw w), ?_⟩
  ext v
  simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    sub_eq_zero]
  exact ⟨fun hv => ⟨v, hfix v hv⟩, fun ⟨w, hw'⟩ => hw' ▸ hw w⟩

theorem baseChangeConj_aeval {T : Type} [CommRing T] {V : Type} [AddCommGroup V] [Module T V] {Ω : Type} [Field Ω] [Algebra T Ω]
    {W : Type} [AddCommGroup W] [Module Ω W] (e : Ω ⊗[T] V ≃ₗ[Ω] W) (A : Module.End T V) (q : T[X]) :
    baseChangeConj e (aeval A q) = aeval (baseChangeConj e A) (q.map (algebraMap T Ω)) := by
  rw [aeval_def, aeval_def, eval₂_map, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun t => baseChangeConj_algebraMap e t

theorem lagrange_poly {k : Type} [Field k] [NumberField k] (D : Dat k) {T V : Type} [CommRing T] [AddCommGroup V]
    [Module T V] (s : 𝓞 k →+* T) (ρ : D.O →+* Module.End T V) (hs : IsUnit (s D.dis)) (j : D.I) :
    ∃ q : T[X], aeval (ρ D.α) ((X - C (s (D.τ j D.α))) * q) = 0 ∧ q.eval (s (D.τ j D.α)) = 1 := by
  have h1 := isUnit_of_mul_isUnit_right (by simpa only [Dat.dis, map_mul] using hs)
  rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)] at h1
  have h2 := isUnit_of_mul_isUnit_left h1
  simp only [map_prod, map_sub] at h2
  obtain ⟨c, hc⟩ := h2
  refine ⟨C (↑c⁻¹ : T) * ∏ j' ∈ Finset.univ.erase j, (X - C (s (D.τ j' D.α))), ?_, ?_⟩
  · rw [mul_left_comm, Finset.mul_prod_erase _ (fun j' => X - C (s (D.τ j' D.α))) (Finset.mem_univ j), map_mul,
      _root_.IwahoriModel.SG.Adm.quad_rel D s ρ, mul_zero]
  · rw [eval_mul, eval_C, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    rw [← hc, Units.inv_mul]

end LagrangeEigenspaceKernel

theorem kottwitzCondition_clopen (hEx : LieEx) (hD : ExistsUniqueLieDifferential) (hBC : LieAlgebraBaseChange) (D : Dat k) (T : Type) [CommRing T]
    [IsNoetherianRing T] [Algebra ℚ T] (s : 𝓞 k →+* T) (hs : IsUnit (s D.dis)) (X : AbS T D.g)
    (ι : D.O →+* End X) :
    ∃ C : Set (PrimeSpectrum T), IsClopen C ∧ ∀ (Ω : Type) [Field Ω] (φ : T →+* Ω) (X' : AbS Ω D.g)
      (ι' : D.O →+* End X') (gA : X'.A ⟶ X.A), IsBC φ X X' gA →
      (∀ b, Hom.m (End.h (ι' b)) ≫ gA = gA ≫ Hom.m (End.h (ι b))) →
      (KottwitzCondition D (φ.comp s) X' ι' ↔ PrimeSpectrum.comap φ (closedPoint Ω) ∈ C) := by
  obtain ⟨d⟩ := (hEx T D.g X).1
  set ρ := (LieDifferentialRingHom d hD).comp ι
  choose q hq0 hq1 using LagrangeEigenspaceKernel.lagrange_poly D s ρ hs
  have hE : ∀ j, IsIdempotentElem (Polynomial.aeval (ρ D.α) (q j)) := fun j =>
    (LagrangeEigenspaceKernel.ker_lagrange _ _ _ (hq0 j) (hq1 j)).1
  refine ⟨⋂ j, {x | rankAtStalk (LinearMap.range (Polynomial.aeval (ρ D.α) (q j))) x = Rank.r},
    isClopen_iInter T _ fun j => isClopen_rank _ (hE j) Rank.r, ?_⟩
  intro Ω _ φ X' ι' gA hX hι
  letI := φ.toAlgebra
  have core : ∀ (d' : X'.Lie) (Dv' : D.O →+* Module.End Ω d'.V), (∀ b, Dv' b = LieDifferentialRingHom d' hD (ι' b)) →
      ((∀ (j : D.I) (𝔭 : PrimeSpectrum Ω), rankAtStalk
        (LinearMap.ker (Dv' D.α - (φ.comp s) (D.τ j D.α) • (1 : Module.End Ω d'.V))) 𝔭 = Rank.r) ↔
      PrimeSpectrum.comap φ (closedPoint Ω) ∈
        ⋂ j, {x | rankAtStalk (LinearMap.range (Polynomial.aeval (ρ D.α) (q j))) x = Rank.r}) := by
    intro d' Dv' hDv'
    obtain ⟨e, he⟩ := hBC T Ω D.g X X' gA hX d d'
    have hΦ : ∀ b, Dv' b = baseChangeConj e (ρ b) := fun b =>
      (hDv' b).trans (Dv_eq_conj_baseChange hD X X' gA hX d d' e he (ι b) (ι' b) (hι b))
    have hker : ∀ j, LinearMap.ker (Dv' D.α - (φ.comp s) (D.τ j D.α) • (1 : Module.End Ω d'.V)) =
        LinearMap.range (baseChangeConj e (Polynomial.aeval (ρ D.α) (q j))) := fun j => by
      have hx : (φ.comp s) (D.τ j D.α) = algebraMap T Ω (s (D.τ j D.α)) := rfl
      rw [LagrangeEigenspaceKernel.baseChangeConj_aeval, hΦ]
      refine (LagrangeEigenspaceKernel.ker_lagrange _ _ _ ?_ ?_).2
      · rw [hx, ← Polynomial.map_X (algebraMap T Ω), ← Polynomial.map_C, ← Polynomial.map_sub,
          ← Polynomial.map_mul, ← LagrangeEigenspaceKernel.baseChangeConj_aeval, hq0, map_zero]
      · rw [hx, Polynomial.eval_map, Polynomial.eval₂_at_apply, hq1, map_one]
    have hrk : ∀ j (𝔭 : PrimeSpectrum Ω), rankAtStalk
        (LinearMap.ker (Dv' D.α - (φ.comp s) (D.τ j D.α) • (1 : Module.End Ω d'.V))) 𝔭 =
        rankAtStalk (LinearMap.range (Polynomial.aeval (ρ D.α) (q j))) (PrimeSpectrum.comap φ (closedPoint Ω)) :=
      fun j 𝔭 => by
        rw [hker, rankAtStalk_eq_finrank_of_free]
        exact finrank_conj e _ (hE j) (closedPoint Ω)
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    exact ⟨fun h j => (hrk j (closedPoint Ω)).symm.trans (h j _), fun h j 𝔭 => (hrk j 𝔭).trans (h j)⟩
  constructor
  · rintro ⟨d'', Dv'', hIsD, hr⟩
    exact (core d'' Dv'' (fun b => eq_Dv_of_isD d'' hD (ι' b) _ (hIsD b))).mp hr
  · intro hx
    obtain ⟨d'⟩ := (hEx Ω D.g X').1
    exact ⟨d', (LieDifferentialRingHom d' hD).comp ι', fun b => isD_Dv d' hD (ι' b), (core d' ((LieDifferentialRingHom d' hD).comp ι') (fun b => rfl)).mpr hx⟩

end Adm
end SG

end
end
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace HeckeMapPointExt
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

def Deep (b : D.G) (N : ℕ) : Prop := ∀ y ∈ D.Λ, ∃ z ∈ D.Λ, b • y - y = N • z

theorem nsmul_cancel {d : ℕ} (hd : 0 < d) {x y : D.V} (h : d • x = d • y) : x = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at h
  exact smul_right_injective _ (by exact_mod_cast hd.ne' : (d : ℚ) ≠ 0) h

theorem nsmul_inv {d : ℕ} (hd : 0 < d) (y : D.V) : d • ((d : ℚ)⁻¹ • y) = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hd.ne'), one_smul]

theorem deep_full (i : Lev D) {N : ℕ} (hN : 0 < N) {b : D.G} (hb : b ∈ (i.full N hN).K) : Deep b N := by
  intro y hy
  obtain ⟨c, z, hz, rfl⟩ := D.e_span N y hN hy
  let f : D.V →+ D.V := DistribSMul.toAddMonoidHom D.V b - AddMonoidHom.id _
  have hf : ∀ y, f y = b • y - y := fun _ => rfl
  let w : Fin (2 * D.g) → D.V := fun j => f ((N : ℚ)⁻¹ • D.e j)
  have h1 : ∀ j, f (D.e j) = N • w j := fun j => by
    rw [← map_nsmul, nsmul_inv hN]
  have h2 : ∀ j, w j ∈ D.Λ := fun j => by
    have := hb.2.2 (Fin.natAdd i.r j)
    change b • ((N : ℚ)⁻¹ • D.e j) - (N : ℚ)⁻¹ • D.e j ∈ D.Λ
    simpa [Lev.full, Fin.append_right] using this
  refine ⟨∑ j, c j • w j + f z, D.Λ.add_mem (D.Λ.sum_mem fun j _ => D.Λ.toAddSubgroup.zsmul_mem (h2 j) (c j))
    (D.Λ.sub_mem ((hb.1 z).2 hz) hz), ?_⟩
  rw [← hf, map_add, map_sum, map_nsmul, smul_add, Finset.smul_sum]
  refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_zsmul, h1, smul_comm]

theorem deep_conj {M N : ℕ} (hM : 0 < M) {δ b : D.G} (hδ : ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ)
    (hb : Deep b (M * M * N)) : Deep (δ * b * δ⁻¹) N := by
  intro y hy
  obtain ⟨z, hz, e⟩ := hb _ (hδ y hy).2
  refine ⟨M • δ • z, (hδ z hz).1, nsmul_cancel hM ?_⟩
  have : δ • (b • (M • δ⁻¹ • y) - M • δ⁻¹ • y) = M • ((δ * b * δ⁻¹) • y - y) := by
    rw [smul_sub, nsmul_sub, smul_comm b M, smul_comm δ M, smul_comm δ M, smul_inv_smul, mul_smul, mul_smul]
  rw [← this, e, smul_comm δ, smul_smul, smul_smul]
  congr 1
  ring

theorem deep_tors {N d : ℕ} {c : D.G} (hc : Deep c N) (hd : 0 < d) (hN : d ∣ N) {y : D.V} (hy : d • y ∈ D.Λ) :
    c • y - y ∈ D.Λ := by
  obtain ⟨z, hz, e⟩ := hc _ hy
  obtain ⟨q, rfl⟩ := hN
  have : c • y - y = q • z := nsmul_cancel hd (by rw [nsmul_sub, ← smul_comm, e, mul_nsmul'])
  rw [this]; exact nsmul_mem hz q

theorem deep_stab {N : ℕ} {c : D.G} (hc : Deep c N) {y : D.V} (hy : y ∈ D.Λ) : c • y ∈ D.Λ := by
  obtain ⟨z, hz, e⟩ := hc _ hy
  rw [sub_eq_iff_eq_add.1 e]; exact D.Λ.add_mem (nsmul_mem hz N) hy

theorem conj_mem {M : ℕ} (hM : 0 < M) {δ : D.G} (hδ : ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ) (i j : Lev D)
    (hN : 0 < M * M * (j.n * j.m)) {b : D.G} (hb : b ∈ (i.full _ hN).K) : δ * b * δ⁻¹ ∈ j.K := by
  have hn : 0 < j.n := by have := j.hn; omega
  have h1 := deep_conj hM hδ (deep_full i hN hb)
  have h2 : Deep (δ * b * δ⁻¹)⁻¹ (j.n * j.m) := by
    have := deep_conj hM hδ (deep_full i hN (inv_mem hb))
    simpa [mul_assoc] using this
  refine ⟨fun y => ⟨fun h => ?_, deep_stab h1⟩, fun s => ?_, fun s => ?_⟩
  · have := deep_stab h2 h
    rwa [inv_smul_smul] at this
  · exact deep_tors h1 hn (Dvd.intro _ rfl) (by rw [nsmul_inv hn]; exact D.e_mem s)
  · exact deep_tors h1 j.hm (Dvd.intro_left _ rfl) (j.hx s)

end HeckeMapPointExt
end IwahoriModel.SG
end
end
