import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.Statements
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.GeneralLinearDatum

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb Zb Ine Dec)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
structure ThD (l : ℕ) [Fact l.Prime] (L : Fld) [NumberField L] (m : ℕ) : Type where
  l₂ : ℕ
  q₂ : Pl L
  Q₂ : Ideal Zb
  θ : G → (Ol l)ˣ
  θA : GLa L m →* (Ol l)ˣ
structure ThD.Ok {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] [IsCMField L] {m : ℕ} (Θ : ThD l L m) (S : Finset (Pl L)) (N₀ : ℕ)
    (M E₀ : Fld) (cx : G) : Prop where
  pr : Θ.l₂.Prime ∧ (2 * m).choose m ≤ Θ.l₂ ∧ Θ.l₂ ≠ l ∧ N₀.Coprime Θ.l₂
  pl : cP Θ.q₂ ≠ Θ.q₂ ∧ TameTaylorWilesSystems.Ov Θ.q₂ Θ.Q₂ ∧ UnitarySimilitudeShimura.SplitE E₀ Θ.q₂ ∧ ∀ r : ℕ, r.Prime → (r : 𝓞 L) ∈ Θ.q₂.asIdeal →
    r ≠ l ∧ MiddleDegreeVanishing.SplitsCompletelyIn L r ∧ (∀ w ∈ S, (r : 𝓞 L) ∉ w.asIdeal) ∧ ∀ P : Ideal Zb, P.IsMaximal → (r : Zb) ∈ P → Ine P ≤ Gal L ⊓ Gal M
  hom : AutomorphyLiftingStatement.IsHom (Gal L) Θ.θ ∧ LocalLiftingRing.Sm (Gal L) Θ.θ ∧ ∀ g ∈ Gal L, Θ.θ g ^ Θ.l₂ = 1
  unr : ∀ (w : Pl L) P, w ≠ Θ.q₂ → TameTaylorWilesSystems.Ov w P → ∀ g ∈ Ine P ⊓ Gal L, Θ.θ g = 1
  ram : ∃ g ∈ Ine Θ.Q₂ ⊓ Gal L, Θ.θ g ≠ 1
  atl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ AutomorphyLiftingStatement.loc L P, Θ.θ g = 1
  onto : ∀ z₁ z₂ : (Ol l)ˣ, z₁ ^ Θ.l₂ = 1 → z₂ ^ Θ.l₂ = 1 →
    ∃ g ∈ Gal M ⊓ (Gal L ⊓ ⨅ n : ℕ, Gal (AutomorphyLiftingStatement.cyc (l ^ n))), Θ.θ g = z₁ ∧ Θ.θ (cx * g * cx⁻¹) = z₂
  rat : ∀ γ, Θ.θA (rationalToAdelicGL₅ L m γ) = 1
  lev : ∀ g ∈ prodGL fun w => if w ∈ UnitaryTraceFormula.ovP L l then ⊤ else if w = Θ.q₂ then UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m 1 else SymplecticTransfer.IntegralGLSubgroup w (Fin m), Θ.θA g = 1
  frobeniusValue : ∀ (w : Pl L) φ (g : GL (Fin m) (Fv L w)) (k : ℤ), w ≠ Θ.q₂ → FrAt w φ → ‖g.val.det‖ = ‖(SymplecticTransfer.unif w : Fv L w)‖ ^ k →
    Θ.θA (localToAdelicGL w g) = Θ.θ φ⁻¹ ^ k
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)}
structure GaloisInput (X : GLmLevelInput l E L Λ 𝒬) : Type where
  ι : Ql l ≃+* ℂ
  E₀ : Fld
  cx : G
  c : ℕ
  χ : G → (Ol l)ˣ
  χU : (ℕ → G) → (Ql l)ˣ
  ρ : (ℕ → G) → GL (Fin Rank.r) (Ql l)
  R' : AutomorphyLiftingStatement.Rep Rank.r (Ol l)
  g₀ : G
  V₀ : UnitarySimilitudeShimura.Over L (X.pv X.v₀)
  j : Qb →+* Ql l
structure GaloisInput.Ok {X : GLmLevelInput l E L Λ 𝒬} (𝒢 : GaloisInput X) (S : Finset (Pl L)) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool) (Θ : ThD l L Rank.r)
    (N₀ : ℕ) : Prop where
  base : UnitarySimilitudeShimura.Base L 𝒢.E₀ ∧ UnitaryTraceFormula.IsLargeCMField L (2 * Rank.r) ∧ MiddleDegreeVanishing.HasImagQuadraticSplitAtTwo L ∧ AutomorphicRepresentationsGL.IsCx 𝒢.cx
  spl : (∀ w ∈ S, UnitarySimilitudeShimura.SplitE 𝒢.E₀ w) ∧ ∀ n i, UnitarySimilitudeShimura.SplitE 𝒢.E₀ (Λ.w n i)
  chi : AutomorphyLiftingStatement.IsHom (Gal ⊥) 𝒢.χ ∧ ContinuousOn (fun g => (((𝒢.χ g : (Ol l)ˣ) : Ol l) : Ql l)) (Gal ⊥) ∧
    ∀ (w : Pl L) φ, w ∉ UnitaryTraceFormula.ovP L l → FrAt w φ → ((𝒢.χ φ⁻¹ : (Ol l)ˣ) : Ol l) = Ideal.absNorm w.asIdeal
  chU : ∀ γ, IsGaloisSequence L γ → Tendsto (fun n => (((𝒢.χ (γ n) : (Ol l)ˣ) : Ol l) : Ql l)) (U : Filter ℕ) (nhds (𝒢.χU γ : Ql l))
  big : ∀ e : ℕ, 0 < e → e ≤ (4 * Rank.r) ^ 2 + 2 → ∃ g ∈ Gal L, ‖(l : Ql l)‖ ^ (𝒢.c + 1) < ‖(((𝒢.χ g ^ (2 * e) : (Ol l)ˣ) : Ol l) : Ql l) - 1‖
  seq : IsInternalSequenceRep L U (fun n => {w | w ∈ S ∨ ∃ i, w = Λ.w n i}) 𝒢.ρ
  irr : Submodule.span (Ql l) ((fun γ => (𝒢.ρ γ).val) '' {γ | IsGaloisSequence L γ}) = ⊤
  all : ∀ n, ∀ w ∈ WeightedShifting.ComparisonPlaces₃ l 𝒢.c 𝒢.E₀ (WeightedShifting.addTaylorWilesPlaces S (Λ.w n)), ∀ k, 0 < k → k ≤ Rank.r → ∃ i, ix n i = (w, k, true)
  hk : ∀ (w : ℕ → Pl L) (φ : ℕ → G) (k : ℕ) (i : ∀ n, 𝒬.I n),
    (∀ n, w n ∈ WeightedShifting.ComparisonPlaces₃ l 𝒢.c 𝒢.E₀ (WeightedShifting.addTaylorWilesPlaces S (Λ.w n)) ∧ FrAt (w n) (φ n) ∧ ix n (i n) = (w n, k, true)) → 0 < k →
    (𝒢.χU (fun n => (φ n)⁻¹) : Ql l) ^ (k * (k - 1) / 2) * X.ζ (cR _ fun n => 𝒬.tW _ n (MvPolynomial.X (i n))) =
      (eig (𝒢.ρ fun n => (φ n)⁻¹).val).esymm k
  res : AutomorphyLiftingStatement.IsRep (Gal L) 𝒢.R' ∧ (∀ (w : Pl L) P, w ∉ S → TameTaylorWilesSystems.Ov w P → AutomorphyLiftingStatement.Unram L P 𝒢.R') ∧
    ∀ γ, IsGaloisSequence L γ → ∀ᶠ n in (U : Filter ℕ), ∀ a b, ‖(𝒢.ρ γ).val a b - (AutomorphyLiftingStatement.gen 𝒢.R' (γ n)).val a b‖ < 1
  det : ∀ i (φ : ℕ → G) (x : ∀ n, 𝒬.WeylInvariantLevelRing _ n), (∀ n, FrAt (Λ.w n i) (φ n) ∧ 𝒬.IsElementarySymmetricInvariant _ n i Rank.r (x n)) →
    ‖X.ζ (cR _ x) - (𝒢.ρ fun n => (φ n)⁻¹).val.det‖ < 1
  eta : ∀ i, ‖((X.η i : OE E) : Ql l)‖ < ‖((Rank.r * l : ℕ) : Ql l)‖
  thetaFrobeniusValues : ∀ i, ∃ z₁ z₂, z₁ * z₂ ≠ 1 ∧ ∀ n φ, FrAt (Λ.w n i) φ → Θ.θ φ = z₁ ∧ Θ.θ (𝒢.cx * φ * 𝒢.cx⁻¹) = z₂
  gen : (∀ σ : G, σ * 𝒢.g₀ * σ⁻¹ ∈ Gal L) ∧ ‖(l : Ql l)‖ ^ (𝒢.c + 1) < ‖(((𝒢.χ 𝒢.g₀ ^ 2 : (Ol l)ˣ) : Ol l) : Ql l) - 1‖ ∧
    (∀ i, 1 ≤ i → i ≤ 2 * Rank.r → 𝒢.χ 𝒢.g₀ ^ i ≠ 1) ∧
    ∀ σ : G, ∀ x ∈ eig (𝒢.ρ fun _ => σ * 𝒢.g₀ * σ⁻¹).val, ∀ y ∈ eig (𝒢.ρ fun _ => σ * 𝒢.g₀ * σ⁻¹).val,
      x ≠ (((𝒢.χ 𝒢.g₀ : (Ol l)ˣ) : Ol l) : Ql l) * y
  fld : ∀ g ∈ Gal L, (∀ x ∈ eig (AutomorphyLiftingStatement.gen 𝒢.R' g).val, ‖x ^ N₀ - 1‖ < 1) ∧ ‖(((𝒢.χ g ^ N₀ : (Ol l)ˣ) : Ol l) : Ql l) - 1‖ < 1
  uu : ∀ a, X.ζ (fun _ => MvPolynomial.X a) ≠ 0
  loc : PadicHodge.Ind 𝒢.j 𝒢.V₀.P
def AuxiliaryPrimesExist {X : GLmLevelInput l E L Λ 𝒬} (𝒢 : GaloisInput X) (Sn : ℕ → Finset (Pl L)) (ρ : (ℕ → G) → GL (Fin Rank.r) (Ql l)) : Prop :=
  ∀ bad : ℕ → Finset ℕ, ∃ ℓ : ℕ → ℕ, (∀ n, (ℓ n).Prime ∧ ℓ n ∉ bad n ∧ MiddleDegreeVanishing.SplitsCompletelyIn L (ℓ n) ∧
      ∀ w : Pl L, ((ℓ n : ℕ) : 𝓞 L) ∈ w.asIdeal → w ∈ WeightedShifting.ComparisonPlaces₃ l 𝒢.c 𝒢.E₀ (Sn n)) ∧
    ∀ (w : ℕ → Pl L) (φ : ℕ → G), (∀ n, ((ℓ n : ℕ) : 𝓞 L) ∈ (w n).asIdeal ∧ FrAt (w n) (φ n)) →
      (∀ i, 1 ≤ i → i ≤ 2 * Rank.r → 𝒢.χU (fun n => (φ n)⁻¹) ^ i ≠ 1) ∧ ∀ x ∈ eig (ρ fun n => (φ n)⁻¹).val,
        (∀ y ∈ eig (ρ fun n => (φ n)⁻¹).val, x ≠ 𝒢.χU (fun n => (φ n)⁻¹) * y) ∧
        ∀ y ∈ eig (ρ fun n => 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹).val, ∀ e : ℤ, x * y ≠ (𝒢.χU (fun n => (φ n)⁻¹) ^ e : (Ql l)ˣ)
def IsCharacterTwistOnSequences {X : GLmLevelInput l E L Λ 𝒬} (𝒢 : GaloisInput X) (Θ : ThD l L Rank.r) (j : ℤ) (ρ' : (ℕ → G) → GL (Fin Rank.r) (Ql l)) : Prop :=
  ∀ γ, IsGaloisSequence L γ → ∀ᶠ n in (U : Filter ℕ), (ρ' γ).val = ((((Θ.θ (γ n) : (Ol l)ˣ) : Ol l) : Ql l) * (𝒢.χU γ ^ j : (Ql l)ˣ)) • (𝒢.ρ γ).val
end
namespace T
def ThetaV : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Fld) [NumberField L] [IsCMField L] (m : ℕ) (S : Finset (Pl L)) (N₀ : ℕ) (M E₀ : Fld) (cx : G),
  0 < N₀ → FiniteDimensional ℚ M → FiniteDimensional ℚ E₀ → UnitarySimilitudeShimura.Base L E₀ → AutomorphicRepresentationsGL.IsCx cx → ∃ Θ : ThD l L m, Θ.Ok S N₀ M E₀ cx
def EllEx : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
  (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (X : GLmLevelInput l E L Λ 𝒬) (𝒢 : GaloisInput X) (S : Finset (Pl L)) ix (Θ : ThD l L Rank.r) N₀ M (Sn : ℕ → Finset (Pl L))
  (j : ℤ) ρ', (U : Filter ℕ) ≤ cofinite → (∀ i (w : Pl L), ∀ᶠ n in (U : Filter ℕ), Λ.w n i ≠ w) → UnitaryTraceFormula.ovP L l ⊆ S → 𝒢.Ok S ix Θ N₀ →
  Θ.Ok S N₀ M 𝒢.E₀ 𝒢.cx → IsCharacterTwistOnSequences 𝒢 Θ j ρ' → AuxiliaryPrimesExist 𝒢 Sn ρ'
end T
end Classicality
