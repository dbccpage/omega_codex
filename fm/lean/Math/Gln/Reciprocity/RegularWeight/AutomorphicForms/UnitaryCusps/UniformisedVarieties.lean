import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.MatrixInequalities
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ComplexAnalysis
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.Hypothesis
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.UniformisedVarieties
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (IsFibreCompactification Cor)
variable (F : Type) [Field F] [NumberField F] [IsCMField F]
abbrev unitaryDomainDim : ℕ := IwahoriModel.Rank.r ^ 2 * Fintype.card (InfinitePlace F)
def Codim : Prop := 1 < IwahoriModel.Rank.r ∨ 1 < Fintype.card (InfinitePlace F)
structure Unif {X Y : SmallScheme₂} (f : Y ⟶ Sp ℂ) (ω : Coc X) (a : Y ⟶ X) where
  J : Type
  [fin : Fintype J]
  Γ : J → Subgroup (GL BlockIndex₅ F)
  Λ : J → Submodule (𝓞 F) (BlockIndex₅ → F)
  n : ℕ
  ari : ∀ j, Arith (Γ j) (Λ j) n
  π : J → InfiniteFrame F → (Sp ℂ ⟶ Y)
  ovr : ∀ j Z, IsNeg Z → π j Z ≫ f = 𝟙 _
  surj : ∀ y : Sp ℂ ⟶ Y, y ≫ f = 𝟙 _ → ∃ j Z, IsNeg Z ∧ π j Z = y
  eq_iff : ∀ j j' Z Z', IsNeg Z → IsNeg Z' →
    (π j Z = π j' Z' ↔ j = j' ∧ ∃ γ ∈ Γ j, ∃ h, placeDetProduct h ≠ 0 ∧ Z' = changeFrame₂ (actF γ.val Z) h)
  φ : ω.I → J → InfiniteFrame F → ℂ
  φ_ne : ∀ i j Z, IsNeg Z → ⊤ ≤ (π j Z ≫ a) ⁻¹ᵁ ω.U i → φ i j Z ≠ 0
  φ_hom : ∀ i j Z h, IsNeg Z → placeDetProduct h ≠ 0 → φ i j (changeFrame₂ Z h) = placeDetProduct h ^ 2 * φ i j Z
  φ_inv : ∀ i j Z, IsNeg Z → ∀ γ ∈ Γ j, φ i j (actF γ.val Z) = φ i j Z
  φ_chg : ∀ i i' j Z (h : ⊤ ≤ (π j Z ≫ a) ⁻¹ᵁ (ω.U i ⊓ ω.U i')), IsNeg Z →
    φ i j Z = evalAt _ _ h (ω.c i i' : Γ(X, ω.U i ⊓ ω.U i')) * φ i' j Z
  hol : ∀ (i : ω.I) (T : Type) [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] (e : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension e ℂ T] (y : Sp T ⟶ Y) (σ₀ : T →ₐ[ℂ] ℂ),
    y ≫ f = specMapOfRingHom₂ (algebraMap ℂ T) → ⊤ ≤ (y ≫ a) ⁻¹ᵁ ω.U i →
    ∃ (c : Chart T e σ₀) (j : J) (v : (Fin e → ℂ) → InfiniteFrame F), DifferentiableOn ℂ v (Metric.ball 0 c.r) ∧
      DifferentiableOn ℂ (fun z => φ i j (v z)) (Metric.ball 0 c.r) ∧
      ∀ z ∈ Metric.ball 0 c.r, IsNeg (v z) ∧ π j (v z) = specMapOfRingHom₂ (c.σ z).toRingHom ≫ y
  hb : ∀ i, ∃ (c₀ : Γ(Y, a ⁻¹ᵁ ω.U i)) (S : Finset Γ(Y, a ⁻¹ᵁ ω.U i)) (N : ℕ) (C : ℝ),
    c₀ ∈ nonZeroDivisors Γ(Y, a ⁻¹ᵁ ω.U i) ∧ ∀ j Z (h : ⊤ ≤ π j Z ⁻¹ᵁ (a ⁻¹ᵁ ω.U i)), IsNeg Z →
      ‖φ i j Z‖ * ‖evalAt _ _ h c₀‖ ^ N ≤ C * (1 + ∑ s ∈ S, ‖evalAt _ _ h s‖) ^ N * petF Z
attribute [instance] Unif.fin
variable {F}
def cuspLeviElement (g : GL BlockIndex₅ F) (one : Fin IwahoriModel.Rank.r) (T : ℕ) : Matrix BlockIndex₅ BlockIndex₅ F :=
  g.val * diagonal (fun i => (T : F) ^ wtW one i) * g⁻¹.val
def _root_.UniformisedCompactification.Cor.AdaptedR {l : ℕ} {R : Type} [CommRing R] [Algebra R ℂ] {X XC : SmallScheme₂} {f : X ⟶ Sp R} {ω : Coc X}
    {fC : XC ⟶ Sp ℂ} {b : XC ⟶ X} (c : Cor l f ω) (u : Unif F fC ω b) (j : u.J) (g : GL BlockIndex₅ F) (one : Fin IwahoriModel.Rank.r)
    (T : ℕ) : Prop :=
  ∃ (YC : SmallScheme₂) (gC : YC ⟶ Sp ℂ) (b' : YC ⟶ c.Y) (_ : IsPullback b' gC (c.p₁ ≫ f) (specMapOfRingHom₂ (algebraMap R ℂ)))
    (u' : Unif F gC ω (b' ≫ c.p₁)) (ι : u'.J → u.J) (j' : u'.J) (κ : ℂ), ι j' = j ∧ κ ≠ 0 ∧
    (∀ m, u'.Γ m ≤ u.Γ (ι m) ∧ ∀ Z, IsNeg Z → u'.π m Z ≫ b' ≫ c.p₁ = u.π (ι m) Z ≫ b ∧
      ∀ i, u'.φ i m Z = u.φ i (ι m) Z) ∧
    (∀ Z, IsNeg Z → u'.π j' Z ≫ b' ≫ c.p₂ = u.π j (actF (cuspLeviElement g one T) Z) ≫ b) ∧
    (∀ i i' Z (h : ⊤ ≤ (u'.π j' Z ≫ b') ⁻¹ᵁ (c.p₁ ⁻¹ᵁ ω.U i ⊓ c.p₂ ⁻¹ᵁ ω.U i')), IsNeg Z →
      u.φ i j Z = κ * evalAt _ _ h (c.θ i i' : Γ(c.Y, _)) * u.φ i' j (actF (cuspLeviElement g one T) Z)) ∧
    ∀ δ : c.Δ, (∃ m, m ≠ j' ∧ ∃ γ : GL BlockIndex₅ F, IsUni γ ∧
        ∀ Z, IsNeg Z → u'.π j' Z ≫ b' ≫ c.σ δ = u'.π m (actF γ.val Z) ≫ b') ∨
      ∃ γ ∈ u.Γ j, (∀ Z, IsNeg Z → u'.π j' Z ≫ b' ≫ c.σ δ = u'.π j' (actF γ.val Z) ≫ b') ∧
        ((∃ γ' ∈ u'.Γ j', ∀ v, (γ' * γ).val *ᵥ v ∈ cuspSubspace g one ↔ v ∈ cuspSubspace g one) → δ ∈ c.Δ')
def MainAbs : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (l : ℕ) (R : Type) [CommRing R]
  [IsDomain R] [IsNoetherianRing R] [Algebra R ℂ] [FaithfulSMul R ℂ] (X XC : SmallScheme₂) [IsQuasiCompactSeparated X] (f : X ⟶ Sp R)
  [SmoothOfRelativeDimension (unitaryDomainDim F) f] (ω : Coc X) (fC : XC ⟶ Sp ℂ) (b : XC ⟶ X) (u : Unif F fC ω b)
  (𝒞 : Type) (c : 𝒞 → Cor l f ω), Codim F → IsPullback b fC f (specMapOfRingHom₂ (algebraMap R ℂ)) →
  (∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∃ G₀ 𝔖, IsSieg Γ G₀ 𝔖) →
  (∀ (j : u.J) (g : GL BlockIndex₅ F) (one : Fin IwahoriModel.Rank.r) (T₀ : ℕ), IsUni g → ∃ (g' : GL BlockIndex₅ F) (T : ℕ) (x : 𝒞), IsUni g' ∧
    cuspSubspace g' one = cuspSubspace g one ∧ T₀ ≤ T ∧ (c x).AdaptedR u j g' one T) →
  ∃ r : R, r ≠ 0 ∧ ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (ρ : R →+* κ), ρ r ≠ 0 →
    ∀ (Z : SmallScheme₂) (h : Z ⟶ Sp κ) (a : Z ⟶ X), IsPullback a h f (specMapOfRingHom₂ ρ) →
    ∀ (m : ℕ) (s : ∀ i, Γ(Z, a ⁻¹ᵁ ω.U i)), 0 < m → ω.Sec a m s → (∀ x, (c x).Compat h a m s) →
      IsFibreCompactification l (unitaryDomainDim F) h (ω.nz a s)
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def hermitianProduct (v v' : BlockIndex₅ → F) : F := (fun i => cmConjugation F (v i)) ⬝ᵥ (Sfm F *ᵥ v')
def UniAt (Λ : Submodule (𝓞 F) (BlockIndex₅ → F)) (t : ℕ) : Prop := ∃ c : F, c ≠ 0 ∧ ∀ v : BlockIndex₅ → F,
  (∃ s : ℕ, s.Coprime t ∧ s • v ∈ Λ) ↔
    ∀ v' ∈ Λ, ∃ (s : ℕ) (x : 𝓞 F), s.Coprime t ∧ (s : F) * (c * hermitianProduct v v') = algebraMap (𝓞 F) F x
def AdaptBasis : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (Λ : Submodule (𝓞 F) (BlockIndex₅ → F))
  (t : ℕ) (g : GL BlockIndex₅ F) (one : Fin IwahoriModel.Rank.r) (T₀ : ℕ), Λ.FG → Submodule.span F (Λ : Set (BlockIndex₅ → F)) = ⊤ → t.Prime → t ≠ 2 →
  UniAt Λ t → IsUni g → ∃ (g' a : GL BlockIndex₅ F) (r : ℕ), IsUni g' ∧ IsUni a ∧ cuspSubspace g' one = cuspSubspace g one ∧ T₀ ≤ t ^ r ∧
    a.val = cuspLeviElement g' one (t ^ r) ∧ (∀ v ∈ Λ, (t ^ r) • (a.val *ᵥ v) ∈ Λ ∧ (t ^ r) • (a⁻¹.val *ᵥ v) ∈ Λ) ∧
    ∀ (n : ℕ) (γ : GL BlockIndex₅ F), IsUni γ → (∀ v, γ.val *ᵥ v ∈ cuspSubspace g one ↔ v ∈ cuspSubspace g one) →
      (∀ v ∈ Λ, ∃ v' ∈ Λ, γ.val *ᵥ v - v = n • v') → ∀ v ∈ Λ, ∃ v' ∈ Λ, (a * γ * a⁻¹).val *ᵥ v - v = n • v'
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (AllF Contr Cor Good LocalSectionFamily₂)
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def SiegAll (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∃ G₀ 𝔖, IsSieg Γ G₀ 𝔖
def CoreC : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (l : ℕ) (R : Type) [CommRing R]
  [Algebra R ℂ] (X XC : SmallScheme₂) [IsQuasiCompactSeparated X] (f : X ⟶ Sp R)
  [SmoothOfRelativeDimension (unitaryDomainDim F) f] (ω : Coc X) (fC : XC ⟶ Sp ℂ) (b : XC ⟶ X) (u : Unif F fC ω b)
  (𝒞 : Type) (c : 𝒞 → Cor l f ω), Codim F → IsPullback b fC f (specMapOfRingHom₂ (algebraMap R ℂ)) → SiegAll F →
  (∀ (j : u.J) (g : GL BlockIndex₅ F) (one : Fin IwahoriModel.Rank.r) (T₀ : ℕ), IsUni g → ∃ (g' : GL BlockIndex₅ F) (T : ℕ) (x : 𝒞), IsUni g' ∧
    cuspSubspace g' one = cuspSubspace g one ∧ T₀ ≤ T ∧ (c x).AdaptedR u j g' one T) →
  ∃ (k M : ℕ) (s : Fin M → LocalSectionFamily₂ ω b) (r : ∀ i, Fin M → Γ(XC, ω.nz b (s i))) (G : ∀ i, Finset Γ(XC, ω.nz b (s i))),
    Good ω b fC k M s r G ∧ ∀ i, Contr c (algebraMap R ℂ) fC b (ω.nz b (s i)) (G i)
def HasBoundaryValues (f : InfiniteFrame F → ℂ) : Prop := ∀ g : GL BlockIndex₅ F, IsUni g → ∃ v : CuspBoundaryDatum F → ℂ,
  (∀ c, DifferentiableOn ℂ (fun z : BoundaryCoordinates F c => v ⟨c, z⟩) {z | InBoundaryDomain z}) ∧
  ∀ ζ δ, IsStandardBoundarySequence ζ δ → Tendsto (fun m => f (actF g.val (standardFrame (ζ m)))) atTop (𝓝 (v δ))
def IsCusp (f : InfiniteFrame F → ℂ) : Prop := ∀ g : GL BlockIndex₅ F, IsUni g →
  ∀ ζ δ, IsStandardBoundarySequence ζ δ → Tendsto (fun m => f (actF g.val (standardFrame (ζ m)))) atTop (𝓝 0)
def NoLim (Γ : Subgroup (GL BlockIndex₅ F)) (Z : ℕ → InfiniteFrame F) : Prop := ∀ (Z₀ : InfiniteFrame F) (φ : ℕ → ℕ) (γ : ℕ → GL BlockIndex₅ F)
  (h : ℕ → PlacewiseMatrix F), IsNeg Z₀ → StrictMono φ → (∀ m, γ m ∈ Γ) → (∀ m, placeDetProduct (h m) ≠ 0) →
  ¬ Tendsto (fun m => changeFrame₂ (actF (γ m).val (Z (φ m))) (h m)) atTop (𝓝 Z₀)
structure FormFamilyWithoutCommonZero (Γ : Subgroup (GL BlockIndex₅ F)) (k : ℕ) {M : ℕ} (f : Fin M → InfiniteFrame F → ℂ) : Prop where
  mf : ∀ i, IsUnitaryModularForm Γ k (f i)
  mod : ∃ Λ : Submodule (𝓞 F) (BlockIndex₅ → F), Λ.FG ∧ Submodule.span F (Λ : Set (BlockIndex₅ → F)) = ⊤ ∧ ∀ i, HasLatticeModerateGrowth Λ k (f i)
  bv : ∀ i, HasBoundaryValues (f i)
  int : ∀ Z, IsNeg Z → ∃ i, f i Z ≠ 0
  boundary₂ : ∀ g : GL BlockIndex₅ F, IsUni g → ∀ ζ δ, IsStandardBoundarySequence ζ δ →
    ∃ i, ¬ Tendsto (fun m => f i (actF g.val (standardFrame (ζ m)))) atTop (𝓝 0)
  low : ∃ c : ℝ, 0 < c ∧ ∀ Z, IsNeg Z → ∃ i, c ≤ ‖f i Z‖ ^ 2 * petF Z ^ k
def EisensteinSeriesBoundaryValues : Prop := AllF fun F _ _ _ => SiegAll F → ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n L k, Arith Γ Λ n → IsSemi L → IsWt k →
  IsUnitaryModularForm Γ k (poincareEisensteinSeries Γ L k) ∧ HasLatticeModerateGrowth Λ k (poincareEisensteinSeries Γ L k) ∧ HasBoundaryValues (poincareEisensteinSeries Γ L k) ∧ ∀ g : GL BlockIndex₅ F, IsUni g → ∀ ζ δ, IsStandardBoundarySequence ζ δ →
    ¬ Tendsto (fun m => poincareEisensteinSeries Γ L k (actF g.val (standardFrame (ζ m)))) atTop (𝓝 0) →
    ∃ γ ∈ Γ, (cuspSubspace g δ.1).map γ.val.mulVecLin ≤ planeRadical L
def ExistsAdaptedSeries : Prop := AllF fun F _ _ _ => ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ g : GL BlockIndex₅ F, IsUni g →
  ∀ ζ δ, IsStandardBoundarySequence ζ δ → ∃ L k₀, IsSemi L ∧ planeRadical L = cuspSubspace g δ.1 ∧ ∀ k, k₀ ≤ k → IsWt k →
    ¬ Tendsto (fun m => poincareEisensteinSeries Γ L k (actF g.val (standardFrame (ζ m)))) atTop (𝓝 0)
def StandardSequenceProperties : Prop := AllF fun F _ _ _ => (∀ ζ : PlacewiseMatrix F, InDom ζ → ∀ g : GL BlockIndex₅ F, IsUni g → IsNeg (actF g.val (standardFrame ζ))) ∧
  (∀ (Z : InfiniteFrame F) (g : GL BlockIndex₅ F), IsUni g → IsNeg Z → IsNeg (actF g.val Z)) ∧
  (∀ (Z : InfiniteFrame F) (h : PlacewiseMatrix F), placeDetProduct h ≠ 0 → IsNeg Z → IsNeg (changeFrame₂ Z h)) ∧
  (∀ (g g' : GL BlockIndex₅ F) ζ δ, IsUni g → IsUni g' → IsStandardBoundarySequence ζ δ → cuspSubspace g' δ.1 = cuspSubspace g δ.1 →
    ∃ (ζ' : ℕ → PlacewiseMatrix F) (δ' : CuspBoundaryDatum F) (h : ℕ → PlacewiseMatrix F), δ'.1 = δ.1 ∧ IsStandardBoundarySequence ζ' δ' ∧
      ∀ m, placeDetProduct (h m) ≠ 0 ∧ actF g.val (standardFrame (ζ m)) = changeFrame₂ (actF g'.val (standardFrame (ζ' m))) (h m)) ∧
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n (g : GL BlockIndex₅ F) ζ δ, Arith Γ Λ n → IsUni g → IsStandardBoundarySequence ζ δ →
    NoLim Γ fun m => actF g.val (standardFrame (ζ m))
def familySupNorm {M : ℕ} (f : Fin M → InfiniteFrame F → ℂ) (Z : InfiniteFrame F) : ℝ := ⨆ i, ‖f i Z‖
def CuspFormArcDecay : Prop := AllF fun F _ _ _ => SiegAll F → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (Γ Γ' : Subgroup (GL BlockIndex₅ F)) Λ n Λ' n',
  Arith Γ Λ n → Arith Γ' Λ' n' → Γ' ≤ Γ → ∀ (g : GL BlockIndex₅ F) (one : Fin IwahoriModel.Rank.r) (T : ℕ) (p N : ℝ), IsUni g → 0 < T → 0 < p →
  N * p < c₀ * T ^ 2 → ∀ (k e m M : ℕ) (s : Fin M → InfiniteFrame F → ℂ) (f : InfiniteFrame F → ℂ) (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F),
  FormFamilyWithoutCommonZero Γ k s → IsUnitaryModularForm Γ (k * e) f → IsCusp f → (∃ C : ℝ, ∀ Z, IsNeg Z → ‖f Z‖ ≤ C * familySupNorm s Z ^ e) →
  (∀ γ ∈ Γ', ∀ Z, IsNeg Z → f (actF (cuspLeviElement g one T) (actF γ.val Z)) = f (actF (cuspLeviElement g one T) Z)) →
  IsSemi L → planeRadical L = cuspSubspace g one → IsWt (k * m) →
  ∀ (Z : ℂ → InfiniteFrame F) (γ : GL BlockIndex₅ F) (x : ℕ → ℂ) (ε B : ℝ), DifferentiableOn ℂ Z {v | 0 < v.im} →
  (∀ v : ℂ, 0 < v.im → IsNeg (Z v)) → γ ∈ Γ →
  (∀ v : ℂ, 0 < v.im → ∃ h, placeDetProduct h ≠ 0 ∧ Z (v + p) = changeFrame₂ (actF γ.val (Z v)) h) →
  (∀ i, 0 < (x i).im ∧ |(x i).re| ≤ B) → Tendsto (fun i => (x i).im) atTop atTop → NoLim Γ (fun i => Z (x i)) →
  0 < ε → (∀ i, ε * familySupNorm s (Z (x i)) ^ m ≤ ‖poincareEisensteinSeries Γ' L (k * m) (Z (x i))‖) →
  ∃ C : ℝ, ∀ i, ‖f (actF (cuspLeviElement g one T) (Z (x i)))‖ ≤ C * Real.exp (-N * (x i).im) * familySupNorm s (Z (x i)) ^ e
section alg
variable {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X} (u : Unif F f ω a)
def Unif.Rep (m : ℕ) (s : LocalSectionFamily₂ ω a) (φ : u.J → InfiniteFrame F → ℂ) : Prop :=
  ∀ i j Z (h : ⊤ ≤ u.π j Z ⁻¹ᵁ (a ⁻¹ᵁ ω.U i)), IsNeg Z → evalAt _ _ h (s i) = φ j Z * u.φ i j Z ^ m
structure Unif.Fam (k M : ℕ) (s : Fin M → LocalSectionFamily₂ ω a) (φ : Fin M → u.J → InfiniteFrame F → ℂ) : Prop where
  pos : 0 < k
  sec : ∀ i, ω.Sec a k (s i)
  rep : ∀ i, u.Rep k (s i) (φ i)
  fam : ∀ j, FormFamilyWithoutCommonZero (u.Γ j) (2 * k) fun i => φ i j
  fib : ∀ t : Fin M → ℂ, {y : Sp ℂ ⟶ Y | ∃ j Z, ∃ c : ℂ, IsNeg Z ∧ u.π j Z = y ∧ ∀ i, φ i j Z = c * t i}.Finite
end alg
def ForallUniformisations (P : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (X Y : SmallScheme₂) (f : Y ⟶ Sp ℂ) (ω : Coc X) (a : Y ⟶ X),
    Unif F f ω a → Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (X Y : SmallScheme₂) [IsQuasiCompactSeparated Y]
  (f : Y ⟶ Sp ℂ) [SmoothOfRelativeDimension (unitaryDomainDim F) f] (ω : Coc X) (a : Y ⟶ X) [IsAffineHom a] (u : Unif F f ω a),
  P F X Y f ω a u
open Classical in
def EisensteinSeriesAreSections : Prop := ForallUniformisations fun F _ _ _ _ _ _ ω a u => SiegAll F → ∀ j L m, IsSemi L → IsWt (2 * m) →
  ∃ s, ω.Sec a m s ∧ u.Rep m s fun j' Z => if j' = j then poincareEisensteinSeries (u.Γ j) L (2 * m) Z else 0
def SectionsAreForms : Prop := ForallUniformisations fun F _ _ _ _ _ _ ω a u => ∀ m s, ω.Sec a m s →
  ∃ φ : u.J → InfiniteFrame F → ℂ, (∀ j, IsUnitaryModularForm (u.Γ j) (2 * m) (φ j)) ∧ u.Rep m s φ
def ExistsSectionFamily : Prop := ForallUniformisations fun F _ _ _ _ _ _ _ _ u => SiegAll F → ∃ k M s φ, u.Fam k M s φ
def UniformisationContinuousOpen : Prop := ForallUniformisations fun F _ _ _ _ Y _ _ _ u =>
  (∀ j (Z : ℕ → InfiniteFrame F) Z₀ (U : Y.Opens) (h₀ : ⊤ ≤ u.π j Z₀ ⁻¹ᵁ U), (∀ m, IsNeg (Z m)) → IsNeg Z₀ →
    Tendsto Z atTop (𝓝 Z₀) → (∀ᶠ m in atTop, ⊤ ≤ u.π j (Z m) ⁻¹ᵁ U) ∧ ∀ (h : ∀ m, ⊤ ≤ u.π j (Z m) ⁻¹ᵁ U) (t : Γ(Y, U)),
      Tendsto (fun m => evalAt _ _ (h m) t) atTop (𝓝 (evalAt _ _ h₀ t))) ∧
  ∀ j j₀ (Z : ℕ → InfiniteFrame F) Z₀ (U : Y.Opens) (h₀ : ⊤ ≤ u.π j₀ Z₀ ⁻¹ᵁ U) (h : ∀ m, ⊤ ≤ u.π j (Z m) ⁻¹ᵁ U),
    IsAffineOpen U → (∀ m, IsNeg (Z m)) → IsNeg Z₀ →
    (∀ t : Γ(Y, U), Tendsto (fun m => evalAt _ _ (h m) t) atTop (𝓝 (evalAt _ _ h₀ t))) → ¬ NoLim (u.Γ j) Z
def BranchLiftsWithMonodromy : Prop := ForallUniformisations fun F _ _ _ _ Y f _ _ u => ∀ (e D : ℕ) (T : Type) [CommRing T] [Algebra ℂ T]
  (P : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] T) (η : MvPolynomial (Fin (e + 1)) ℂ) (hη : IsUnit (P η)) (y : Sp T ⟶ Y),
  y ≫ f = specMapOfRingHom₂ (algebraMap ℂ T) →
  (IsLocalization.Away.lift (S := Localization.Away η) η (g := P.toRingHom) hη).Finite →
  (IsLocalization.Away.lift (S := Localization.Away η) η (g := P.toRingHom) hη).Etale →
  (∀ c : Fin (e + 1) → ℂ, {χ : T →ₐ[ℂ] ℂ | ∀ i, χ (P (MvPolynomial.X i)) = c i}.ncard ≤ D) →
  ∀ (c : Fin (e + 1) → ℂ) (ε : ℝ), 0 < ε →
  (∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → MvPolynomial.eval (c + Pi.single 0 s) η ≠ 0) →
  ∃ (B : Type) (_ : Finite B) (j : B → u.J) (Z : B → ℂ → InfiniteFrame F) (γ : B → GL BlockIndex₅ F),
    (∀ β, DifferentiableOn ℂ (Z β) {v | 0 < v.im} ∧ γ β ∈ u.Γ (j β) ∧ ∀ v : ℂ, 0 < v.im → IsNeg (Z β v) ∧
      ∃ h, placeDetProduct h ≠ 0 ∧ Z β (v + (D.factorial : ℝ)) = changeFrame₂ (actF (γ β).val (Z β v)) h) ∧
    ∀ (χ : T →ₐ[ℂ] ℂ) (v : ℂ), 0 < v.im →
      (∀ i, χ (P (MvPolynomial.X i)) = (c + Pi.single 0 (ε * Complex.exp (2 * Real.pi * Complex.I * v)) : Fin (e + 1) → ℂ) i) →
      ∃ β, u.π (j β) (Z β v) = specMapOfRingHom₂ χ.toRingHom ≫ y
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (AllF)
def SeriesFamilyNoCommonZero : Prop := AllF fun F _ _ _ => SiegAll F → ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ K₀ : ℕ, 0 < K₀ →
  ∃ (M K : ℕ) (L : Fin M → Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (k : Fin M → ℕ), 0 < K ∧ K₀ ∣ K ∧ (∀ i, IsSemi (L i) ∧ IsWt (k i) ∧ k i ∣ K) ∧
    FormFamilyWithoutCommonZero Γ K fun i Z => poincareEisensteinSeries Γ (L i) (k i) Z ^ (K / k i)
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (AllF)
namespace SectionFamilyEquivalence
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem formFamilyWithoutCommonZero_of_nonvanishing {Γ : Subgroup (GL BlockIndex₅ F)} {k M : ℕ} {f : Fin M → InfiniteFrame F → ℂ} (h : NonvanishingFormFamily Γ k f) : FormFamilyWithoutCommonZero Γ k f :=
  ⟨h.mf, h.mod, h.bv, h.int, h.boundary₂, h.low⟩
theorem nonvanishingFormFamily_of_withoutCommonZero {Γ : Subgroup (GL BlockIndex₅ F)} {k M : ℕ} {f : Fin M → InfiniteFrame F → ℂ} (h : FormFamilyWithoutCommonZero Γ k f) : NonvanishingFormFamily Γ k f :=
  ⟨h.mf, h.mod, h.bv, h.int, h.boundary₂, h.low⟩
end SectionFamilyEquivalence
open SectionFamilyEquivalence
theorem eisensteinSeriesBoundaryValues_of_forall (hE : AllF EisensteinModerateGrowth) (hB : AllF SeriesBoundaryValues) : EisensteinSeriesBoundaryValues := by
  intro F _ _ _ hS Γ Λ n L k hA hL hk
  obtain ⟨h1, h2⟩ := hE F hS Γ Λ n hA L hL k hk
  obtain ⟨h3, h4⟩ := hB F Γ Λ n hA L hL k hk
  exact ⟨h1, h2, h3, h4⟩
theorem existsAdaptedSeries_of_forall (hN : AllF TNz) : ExistsAdaptedSeries := fun F _ _ _ => hN F
theorem standardSequenceProperties_of_forall (hT : AllF TStd) : StandardSequenceProperties := fun F _ _ _ => hT F
theorem seriesFamilyNoCommonZero_of_forall (hF : AllF ExistsSeriesProductFamily) : SeriesFamilyNoCommonZero := by
  intro F _ _ _ hS Γ Λ n hA K₀ hK
  obtain ⟨M, K, L, k, h0, h1, h2, h3⟩ := hF F hS Γ Λ n hA K₀ hK
  exact ⟨M, K, L, k, h0, h1, h2, formFamilyWithoutCommonZero_of_nonvanishing h3⟩
theorem cuspFormArcDecay_of_forall (hA : AllF TArc) : CuspFormArcDecay := by
  intro F _ _ _ hS
  obtain ⟨c₀, hc, H⟩ := hA F hS
  refine ⟨c₀, hc, ?_⟩
  intro Γ Γ' Λ n Λ' n' h1 h2 h3 g one T p N hg hT hp hN k e m M s f L hs hf hc' hb hi hL hr hw Z γ x ε B hZ hn hγ hm hx hxi hnl hε hε'
  exact H Γ Γ' Λ n Λ' n' h1 h2 h3 g one T p N hg hT hp hN k e m M s f L (nonvanishingFormFamily_of_withoutCommonZero hs) hf hc' hb hi hL hr hw Z γ x ε B hZ hn hγ hm hx hxi hnl hε hε'
end UnitaryCusps
end
end
