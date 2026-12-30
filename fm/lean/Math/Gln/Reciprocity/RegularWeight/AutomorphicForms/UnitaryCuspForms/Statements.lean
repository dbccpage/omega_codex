import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.Statements
import Gln.Reciprocity.RegularWeight.Families.Classicality.Statements
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.TwistedDatum
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.DeepLevelOperators

open ChangeOfWeight Filter NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
def FamilyAtQLastClause {l : ℕ} [Fact l.Prime] {E : Cf l} {q N : ℕ} (ϖ : OE E) (B : Finset (Fin N)) (τ : PlaceRankIndex q N → (OE E)ˣ) (η' : Fin q → OE E) (κ : ℕ → ℕ)
    (c : ℕ → PlaceRankIndex q N → Fin 1 → LaurentRingAtQ (OE E) q N) : Prop :=
    ∀ j, ∀ᶠ n in atTop, ∀ i (b : Bool), ∃ (r : ℕ) (x : Fin r → LaurentRingAtQ (OE E) q N) (g : Fin r → Fin j → LaurentRingAtQ (OE E) q N) (y : LaurentRingAtQ (OE E) q N),
      (∀ s, BlkInv B (x s)) ∧ BlkInv B y ∧ (∀ s k, g s k = algebraMap _ _ ϖ ∨ ∃ x', g s k = blockEsymmSub B τ x') ∧
      ∏ a ∈ (if b then B else Bᶜ), (1 + algebraMap _ _ ϖ * c n (i, a) 0) =
        algebraMap _ _ (if b then ∏ a ∈ B, (1 + ϖ * η' i * ((τ (i, a))⁻¹ : (OE E)ˣ)) else 1) + ∑ s, x s * ∏ k, g s k +
          algebraMap _ _ (ϖ ^ κ n) * y
section
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {E : Cf l} {Lc : LocalDataAtPrime l (OE E) E} {pv : Lc.V → Pl L}
  (κ : ∀ v, Lc.K v ≃+* Fv L (pv v))
structure PlaceEmbeddingRepresentatives (v₀ : Lc.V) (j : Qb →+* Ql l) (em : PadicHodge.Γ l → Lc.Emb) (T : Finset (PadicHodge.Γ l)) : Prop where
  pl : ∀ δ, Lc.pl (em δ) = v₀
  val : ∀ δ (x : L), ((Lc.τ (em δ) ((κ _).symm (algebraMap L _ x)) : E) : Ql l) = δ (j x)
  bij : Set.BijOn em T {e | Lc.pl e = v₀}
def piE (Lc : LocalDataAtPrime l (OE E) E) (e : Lc.Emb) : Ql l := ((Lc.τ e (Lc.ϖ (Lc.pl e) : Lc.K (Lc.pl e)) : E) : Ql l)
def normalisedUpEigenvalue (v₀ : Lc.V) (q : ℕ) {N : ℕ} (μ : Lc.Emb → Fin N → ℤ) (u : ℕ → Ql l) (i : ℕ) : Ql l :=
  (q : Ql l) ^ (i * (i - 1) / 2) * u i * ∏ e ∈ Finset.univ.filter (Lc.pl · = v₀), piE Lc e ^ PeriodModule.partialWeightSum (μ e) i
end
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ} (F : UnitaryHeckeFrame l E L q U)
def UnitaryHeckeFrame.PlacesWithAuxiliary (n : ℕ) : Finset (Pl L) := WeightedShifting.addTaylorWilesPlaces F.S (F.Λ.w n)
def UnitaryHeckeFrame.tG (n : ℕ) : F.𝒬₂.T F.I n →+* MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n) := MvPolynomial.C.comp (F.𝒬₂.tW _ n)
def UnitaryHeckeFrame.tU (n : ℕ) : F.𝒬t.T F.I n →+* MvPolynomial (IxU Rank.r) (TensorExtensionRing (OE E) (PS E 2) (F.𝒬t.WeylInvariantLevelRing F.I n)) :=
  (MvPolynomial.C.comp (TensorExtensionRing.inl _ _ _)).comp (F.𝒬t.tW _ n)
def UnitaryHeckeFrame.iU (n : ℕ) (w : UnitaryTraceFormula.Ix (2 * Rank.r) (F.PlacesWithAuxiliary n)) : F.𝒬t.T F.I n :=
  if h : ∃ i, F.twistedPlaceIndex n i = (w.1.1, w.2.val) then MvPolynomial.X h.choose else 0
abbrev UnitaryHeckeFrame.UnitaryPolynomialRing : Type := ∀ n, MvPolynomial (IxU Rank.r) (TensorExtensionRing (OE E) (PS E 2) (F.𝒬t.WeylInvariantLevelRing F.I n))
def UnitaryHeckeFrame.yT (y : F.UnitaryPolynomialRing →+* Ql l) (w : ∀ n, UnitaryTraceFormula.Ix (2 * Rank.r) (F.PlacesWithAuxiliary n)) : Ql l := y fun n => F.tU n (F.iU n (w n))
def UnitaryHeckeFrame.yU (y : F.UnitaryPolynomialRing →+* Ql l) (i : ℕ) : Ql l := if h : i < 2 * Rank.r + 1 then y fun _ => MvPolynomial.X (.inr ⟨i, h⟩) else 1
def IsGaloisSequence (L : Fld) (γ : ℕ → G) : Prop := ∀ n, γ n ∈ Gal L
variable {F}
structure PointGaloisData (Z : TwistedFamilyData F) : Type where
  ι : Ql l ≃+* ℂ
  E₀ : Fld
  cx : G
  c : ℕ
  χ : G → (Ol l)ˣ
  χU : (ℕ → G) → (Ql l)ˣ
  ρ : (ℕ → G) → GL (Fin Rank.r) (Ql l)
  R₁ : AutomorphyLiftingStatement.Rep Rank.r (Ol l)
  θ : G → (Ol l)ˣ
  l₂ : ℕ
  N₀ : ℕ
  q₂ : Pl L
  τ : PlaceRankIndex q (2 * Rank.r) → (OE E)ˣ
  η' : Fin q → OE E
  V₀ : UnitarySimilitudeShimura.Over L (F.pv F.v₀)
  j : Qb →+* Ql l
  f : ℕ
  em : PadicHodge.Γ l → F.Lc.Emb
  T : Finset (PadicHodge.Γ l)
variable {Z : TwistedFamilyData F} (𝒢 : PointGaloisData Z)
def firstBlock (m : ℕ) : Finset (Fin (2 * m)) := Finset.univ.image (posB m false)
def PointGaloisData.W (n : ℕ) : Set (Pl L) := WeightedShifting.ComparisonPlaces₃ l 𝒢.c 𝒢.E₀ (F.PlacesWithAuxiliary n)
def PointGaloisData.r₀ (γ : ℕ → G) : Matrix (Fin (Rank.r + Rank.r)) (Fin (Rank.r + Rank.r)) (Ql l) := Matrix.reindex finSumFinEquiv finSumFinEquiv
  (Matrix.fromBlocks (((𝒢.χU γ ^ Rank.r : (Ql l)ˣ) : Ql l) • (𝒢.ρ γ).val) 0 0
    (((𝒢.χU γ ^ (Rank.r - 1) : (Ql l)ˣ) : Ql l) • ((𝒢.ρ fun n => 𝒢.cx * γ n * 𝒢.cx⁻¹)⁻¹).val.transpose))
structure PointGaloisData.Ok : Prop where
  base : UnitarySimilitudeShimura.Base L 𝒢.E₀ ∧ UnitaryTraceFormula.IsLargeCMField L (2 * Rank.r) ∧ MiddleDegreeVanishing.HasImagQuadraticSplitAtTwo L ∧ AutomorphicRepresentationsGL.IsCx 𝒢.cx
  iw : ∀ v, F.Jt (F.pv v) = AutomorphicRepresentationsGL.Iw (F.pv v) (2 * Rank.r) ∧ F.Jt (cP (F.pv v)) = SymplecticTransfer.IntegralGLSubgroup _ (Fin (2 * Rank.r))
  nea : ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicUnitary₂ L) (unitaryProductLevel₂ (Function.update F.Jt (F.pv F.v₀) (SymplecticTransfer.IntegralGLSubgroup _ (Fin (2 * Rank.r)))))
  spl : ∀ w ∈ F.S, UnitarySimilitudeShimura.SplitE 𝒢.E₀ w
  spq : ∀ n i, UnitarySimilitudeShimura.SplitE 𝒢.E₀ (F.Λ.w n i)
  chi : AutomorphyLiftingStatement.IsHom (Gal L) 𝒢.χ ∧ ContinuousOn (fun g => (((𝒢.χ g : (Ol l)ˣ) : Ol l) : Ql l)) (Gal L) ∧
    ∀ (w : Pl L) φ, w ∉ UnitaryTraceFormula.ovP L l → FrAt w φ → ((𝒢.χ φ⁻¹ : (Ol l)ˣ) : Ol l) = Ideal.absNorm w.asIdeal
  chU : ∀ γ, IsGaloisSequence L γ → Tendsto (fun n => (((𝒢.χ (γ n) : (Ol l)ˣ) : Ol l) : Ql l)) (U : Filter ℕ) (nhds (𝒢.χU γ : Ql l))
  big : ∀ e : ℕ, 0 < e → e ≤ (4 * Rank.r) ^ 2 + 2 → ∃ g ∈ Gal L, ‖(l : Ql l)‖ ^ (𝒢.c + 1) < ‖(((𝒢.χ g ^ (2 * e) : (Ol l)ˣ) : Ol l) : Ql l) - 1‖
  seq : IsInternalSequenceRep L U (fun n => F.PlacesWithAuxiliary n) 𝒢.ρ
  irr : Submodule.span (Ql l) ((fun γ => (𝒢.ρ γ).val) '' {γ | IsGaloisSequence L γ}) = ⊤
  hk : ∀ (w : ℕ → Pl L) (φ : ℕ → G) (k : ℕ) (b : Bool) (i : ∀ n, F.𝒬₂.I n), (∀ n, w n ∈ 𝒢.W n ∧ FrAt (w n) (φ n) ∧ F.ix₂ n (i n) = (w n, k, b)) →
    (𝒢.χU (fun n => (φ n)⁻¹) : Ql l) ^ (k * (k - 1) / 2) * Z.ζ (fun n => F.tG n (MvPolynomial.X (i n))) =
      ((eig (𝒢.ρ fun n => (φ n)⁻¹).val).map fun x => if b then x else (𝒢.χU (fun n => (φ n)⁻¹) : Ql l) ^ (Rank.r - 1) / x).esymm k
  ell : ∀ bad : ℕ → Finset ℕ, ∃ ℓ : ℕ → ℕ, (∀ n, (ℓ n).Prime ∧ ℓ n ∉ bad n ∧ MiddleDegreeVanishing.SplitsCompletelyIn L (ℓ n) ∧
      ∀ w : Pl L, ((ℓ n : ℕ) : 𝓞 L) ∈ w.asIdeal → w ∈ 𝒢.W n) ∧
    ∀ (w : ℕ → Pl L) (φ : ℕ → G), (∀ n, ((ℓ n : ℕ) : 𝓞 L) ∈ (w n).asIdeal ∧ FrAt (w n) (φ n)) →
      (∀ i, 1 ≤ i → i ≤ 2 * Rank.r → 𝒢.χU (fun n => (φ n)⁻¹) ^ i ≠ 1) ∧ ∀ x ∈ eig (𝒢.ρ fun n => (φ n)⁻¹).val,
        (∀ y ∈ eig (𝒢.ρ fun n => (φ n)⁻¹).val, x ≠ 𝒢.χU (fun n => (φ n)⁻¹) * y) ∧
        ∀ y ∈ eig (𝒢.ρ fun n => 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹).val, ∀ e : ℤ, x * y ≠ (𝒢.χU (fun n => (φ n)⁻¹) ^ e : (Ql l)ˣ)
  res : AutomorphyLiftingStatement.IsRep (Gal L) 𝒢.R₁ ∧ (∀ (w : Pl L) P, w ∉ F.S ∨ w = 𝒢.q₂ ∨ w = cP 𝒢.q₂ → TameTaylorWilesSystems.Ov w P → AutomorphyLiftingStatement.Unram L P 𝒢.R₁) ∧
    ∀ γ, IsGaloisSequence L γ → ∀ᶠ n in (U : Filter ℕ), ∀ a b,
      ‖(𝒢.ρ γ).val a b - ((𝒢.θ (γ n) : (Ol l)ˣ) : Ol l) * (AutomorphyLiftingStatement.gen 𝒢.R₁ (γ n)).val a b‖ < 1
  th : 𝒢.l₂.Prime ∧ (2 * Rank.r).choose Rank.r ≤ 𝒢.l₂ ∧ 𝒢.l₂ ≠ l ∧ 𝒢.N₀.Coprime 𝒢.l₂ ∧ AutomorphyLiftingStatement.IsHom (Gal L) 𝒢.θ ∧ LocalLiftingRing.Sm (Gal L) 𝒢.θ ∧
    (∀ g ∈ Gal L, 𝒢.θ g ^ 𝒢.l₂ = 1) ∧ (∀ (w : Pl L) P, w ≠ 𝒢.q₂ → TameTaylorWilesSystems.Ov w P → ∀ g ∈ CharactersWithLocalConditions.Ine P ⊓ Gal L, 𝒢.θ g = 1) ∧
    ∃ P, TameTaylorWilesSystems.Ov 𝒢.q₂ P ∧ ∃ g ∈ CharactersWithLocalConditions.Ine P ⊓ Gal L, 𝒢.θ g ≠ 1
  q2 : 𝒢.q₂ ∉ UnitaryTraceFormula.ovP L l ∧ cP 𝒢.q₂ ≠ 𝒢.q₂ ∧ 𝒢.q₂ ∈ F.S ∧ ∀ u : GL (Fin Rank.r) (Fv L (cP 𝒢.q₂)),
    (∃ x : Fv L (cP 𝒢.q₂), ‖x‖ = 1 ∧ u.val = Matrix.scalar _ x) → u ∈ F.J (cP 𝒢.q₂)
  sep : ∀ i, ∃ θ₀ θ₁ : Ql l, θ₀ ^ 𝒢.l₂ = 1 ∧ θ₁ ^ 𝒢.l₂ = 1 ∧ θ₀ ≠ θ₁ ∧ ∀ a,
    ‖((((𝒢.τ (i, a) : (OE E)ˣ) : OE E) : Ql l) / if a ∈ firstBlock Rank.r then θ₀ else θ₁) ^ 𝒢.N₀ - 1‖ < 1
  det : ∀ i (φ : ℕ → G), (∀ n, FrAt (F.Λ.w n i) (φ n)) →
    ‖(∏ a ∈ firstBlock Rank.r, (((𝒢.τ (i, a) : (OE E)ˣ) : OE E) : Ql l)) - (𝒢.ρ fun n => (φ n)⁻¹).val.det‖ < 1
  tau : ∀ x (y : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n), (∀ n, InvariantRing.val _ _ (y n) = Z.ρ n (F.𝒬t.laurentToHecke F.I n (blockEsymmSub (firstBlock Rank.r) 𝒢.τ x))) →
    Z.ζ (fun n => MvPolynomial.C (y n)) = 0
  fam : FamilyAtQLastClause F.ϖ (firstBlock Rank.r) 𝒢.τ 𝒢.η' F.Λ.κ Z.ct
  uu : ∀ a, Z.ζ (fun _ => MvPolynomial.X a) ≠ 0
  loc : PadicHodge.Ind 𝒢.j 𝒢.V₀.P ∧ UnitarySimilitudeShimura.qw (F.pv F.v₀) = l ^ 𝒢.f ∧ PlaceEmbeddingRepresentatives F.κ F.v₀ 𝒢.j 𝒢.em 𝒢.T
def IsSidonDirection {o : F.Lc.V → Bool} (M : ℕ) (s : Fin (2 * Rank.r) → ℤ) : Prop :=
  0 < M ∧ (∀ e, F.Lc.pl e = F.v₀ → wtU F.Lc.pl o Z.η 0 e = fun i => M * s i) ∧ StrictMono s ∧
    (∀ n : Fin (2 * Rank.r) → ℕ, ∑ i, n i = 2 * Rank.r → ∑ i, (n i : ℤ) * s i = ∑ i, s i → n = 1) ∧
    ∀ I : Finset (Fin (2 * Rank.r)), I.card = Rank.r → ∑ i ∈ I, s i ≠ ∑ i ∈ Iᶜ, s i
end
namespace T
def ForallBoundedGaloisData (Φ : ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
    [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 2)] (F : UnitaryHeckeFrame l E L q U) (Z : TwistedFamilyData F), PointGaloisData Z → Prop) : Prop :=
  AllF fun l _ E L _ _ q U _ _ F Z => ZigzagFinitenessBounds Z → ∀ 𝒢 : PointGaloisData Z, 𝒢.Ok → Φ l E L q U F Z 𝒢
def GenericElementExists : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∃ g, KillsOutsideMiddleDegree Z g
def SiegelStratumTorsion : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ M s, (∀ o, o F.v₀ = true → IsSidonDirection (Z := Z) (o := o) M s) → SiegelStratumTorsion₂ Z
def BdZ : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => HBd Z
def UCusp : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o) M s, Φ.Ok → IsSidonDirection (Z := Z) (o := o) M s →
  ∃ N k₀ : ℕ, ∀ k ≥ k₀, ∀ y : F.UnitaryPolynomialRing →+* Ql l, IsIntegralPoint₂ ((Φ.𝒳t.al (IxU Rank.r)).comp MvPowerSeries.C) y →
    (∀ t, ‖y t - Φ.pointOnThirdRing t‖ ≤ ‖(l : Ql l)‖ ^ N) →
    IsFiniteUpToPower (Φ.𝒳t.al (IxU Rank.r)) l (((Φ.𝒳t.cy (Y := UnitaryLines L) F.Pt IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp
      (filteredQuotientSMul Φ.Mt (MvPowerSeries.X 0 - (l : PS E 2) ^ k))).cone Φ.θU).L U (AutomorphicCohomology.middleDegree L + 1)) →
    ¬ ZeroAt (RingHom.ker y) (LinearMap.range (((Φ.𝒳t.int F.Pt (bdU L) (filteredQuotientSMul Φ.Mt (MvPowerSeries.X 0 - (l : PS E 2) ^ k))).cone Φ.θU).lm U
      (AutomorphicCohomology.middleDegree L + 1))) →
    let μ : F.Lc.Emb → Fin (2 * Rank.r) → ℤ := fun e i => wtU F.Lc.pl o Z.β Rank.r e i + l ^ k * wtU F.Lc.pl o Z.η 0 e i
    let u := normalisedUpEigenvalue F.v₀ (l ^ 𝒢.f) μ (F.yU y)
    ∃ (wt : (L →+* ℂ) → Fin (2 * Rank.r) → ℤ) (κ : Ql l) (a : ℕ → Ql l), κ ≠ 0 ∧ (∀ τ, Antitone (wt τ)) ∧
      (∀ δ i, htW 𝒢.ι wt 𝒢.j δ i = μ (𝒢.em δ) i + i.val) ∧
      ∑ e ∈ Finset.range (2 * Rank.r + 1), Polynomial.C (a e) * Polynomial.X ^ e =
        Polynomial.C κ * ∏ i : Fin (2 * Rank.r), (Polynomial.X - Polynomial.C (u (i.val + 1) / u i.val)) ∧
      CuspLim 𝒢.ι U F.PlacesWithAuxiliary (F.pv F.v₀) wt κ (F.yT y) a
def LimitPointsOfSidonDirection : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o) M s, Φ.Ok → Φ.Out → IsSidonDirection (Z := Z) (o := o) M s →
  LimPts (PadicHodge.localGaloisComap 𝒢.j L 𝒢.V₀.P) 𝒢.f 𝒢.T (fun δ => piE F.Lc (𝒢.em δ)) Rank.r M (fun g => 𝒢.r₀ fun _ => PadicHodge.res 𝒢.j g)
    (fun δ i => wtU F.Lc.pl o Z.β Rank.r (𝒢.em δ) (i.cast (two_mul _).symm) + i.val) (fun _ i => s (i.cast (two_mul _).symm))
    (normalisedUpEigenvalue F.v₀ (l ^ 𝒢.f) (wtU F.Lc.pl o Z.β Rank.r) (F.yU Φ.pointOnThirdRing)) ∧
  EmbeddingRepresentatives (PadicHodge.localGaloisComap 𝒢.j L 𝒢.V₀.P) 𝒢.f 𝒢.T fun δ => piE F.Lc (𝒢.em δ)
def GenVOf : Prop := UnitaryCohomologyVanishing → GenericElementExists
def TorsPOf : Prop := AbstractClassicality → ConcreteClassicalityData → CentralElementsAction → UnitEx → PrincipalSplitPrimeExists → RayClassFieldExists → ResidualCentralCharacter → ResSep → UnitTors → IntPt → FinitenessAndCompactness → MonomialModuleCompactness → SiegelStratumInflation → IwahoriLevelBounds → SiegelStratumTorsion
def BdZOf : Prop := BdAnn → WeightedShifting.ProperFaceAnnihilatorPoints → IntPt → FinitenessAndCompactness → MonomialModuleCompactness → MonomialModuleProperties → BdZ
def UCuspOf : Prop := ClS → MonomialModuleProperties → MonomialModuleCompactness → IntCl → KerLaw → IntAdj → IntSh → LevelIsInducedModule → UnitaryCohomologyVanishing → IwahoriHeckeIdentity → (∀ [Rank], IwahoriGaloisDeterminant) → SidonMultisetUnique → UCusp
def A2LimOf : Prop := Curve → UCusp → LimitCuspFormGaloisRep → (∀ (p : ℕ) [Fact p.Prime], LocPer p ∧ PhiModuleTheory.T.ConjugatesConvergeOfTraces p) → SidonMultisetUnique → SeqLim → RefinedPointConjStable → PrincipalSplitPrimeExists → RayClassFieldExists → LimitPointsOfSidonDirection
end T
end Classicality
