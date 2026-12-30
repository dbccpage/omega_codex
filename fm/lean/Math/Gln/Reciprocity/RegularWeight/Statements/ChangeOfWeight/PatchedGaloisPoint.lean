import Gln.Reciprocity.RegularWeight.Families.LimitPoints.EndpointStatement
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.FullComponents
import Gln.Reciprocity.RegularWeight.Statements.ChangeOfWeight.TaylorWilesFrame
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.Main
section

open ChangeOfWeight Classicality Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical Pointwise

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly.A
def rhoP [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} (Z : PatchedRingCoordinates D q k) (ψ : Pt Z.R) (hr : Rank.r = m)
    (γ : ℕ → G) : GL (Fin Rank.r) (Ql l) :=
  let M : Matrix (Fin Rank.r) (Fin Rank.r) (Ql l) :=
    Matrix.reindex (finCongr hr.symm) (finCongr hr.symm) (((Z.r γ).toBlocks₁₁).map ψ)
  if h : IsUnit M.det then Matrix.nonsingInvUnit M h else 1

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)}
structure IsAdmissibleFrame (Φ : GlobalFieldFrame l L Rank.r) (S : Finset (AdelicSymplecticBasics.Pl L)) (ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool) (Θ : ThD l L Rank.r)
    (N₀ : ℕ) : Prop where
  base : UnitarySimilitudeShimura.Base L Φ.E₀ ∧ UnitaryTraceFormula.IsLargeCMField L (2 * Rank.r) ∧ MiddleDegreeVanishing.HasImagQuadraticSplitAtTwo L ∧ AutomorphicRepresentationsGL.IsCx Φ.cx
  spl : (∀ w ∈ S, UnitarySimilitudeShimura.SplitE Φ.E₀ w) ∧ ∀ n i, UnitarySimilitudeShimura.SplitE Φ.E₀ (Λ.w n i)
  chi : AutomorphyLiftingStatement.IsHom (Gal ⊥) Φ.χ ∧ ContinuousOn (fun g => (((Φ.χ g : (Ol l)ˣ) : Ol l) : Ql l)) (Gal ⊥) ∧
    ∀ (w : AdelicSymplecticBasics.Pl L) φ, w ∉ UnitaryTraceFormula.ovP L l → FrAt w φ → ((Φ.χ φ⁻¹ : (Ol l)ˣ) : Ol l) = Ideal.absNorm w.asIdeal
  chU : ∀ γ, IsGaloisSequence L γ → Tendsto (fun n => (((Φ.χ (γ n) : (Ol l)ˣ) : Ol l) : Ql l)) (U : Filter ℕ) (nhds (Φ.χU γ : Ql l))
  big : ∀ e : ℕ, 0 < e → e ≤ (4 * Rank.r) ^ 2 + 2 → ∃ g ∈ Gal L, ‖(l : Ql l)‖ ^ (Φ.c + 1) < ‖(((Φ.χ g ^ (2 * e) : (Ol l)ˣ) : Ol l) : Ql l) - 1‖
  all : ∀ n, ∀ w ∈ WeightedShifting.ComparisonPlaces₃ l Φ.c Φ.E₀ (WeightedShifting.addTaylorWilesPlaces S (Λ.w n)), ∀ k, 0 < k → k ≤ Rank.r → ∃ i, ix n i = (w, k, true)
  thetaFrobeniusValues : ∀ i, ∃ z₁ z₂, z₁ * z₂ ≠ 1 ∧ ∀ n φ, FrAt (Λ.w n i) φ → Θ.θ φ = z₁ ∧ Θ.θ (Φ.cx * φ * Φ.cx⁻¹) = z₂
  gen : (∀ σ : G, σ * Φ.g₀ * σ⁻¹ ∈ Gal L) ∧ ‖(l : Ql l)‖ ^ (Φ.c + 1) < ‖(((Φ.χ Φ.g₀ ^ 2 : (Ol l)ˣ) : Ol l) : Ql l) - 1‖ ∧
    (∀ i, 1 ≤ i → i ≤ 2 * Rank.r → Φ.χ Φ.g₀ ^ i ≠ 1)
  fld : ∀ g ∈ Gal L, (∀ x ∈ eig (AutomorphyLiftingStatement.gen Φ.R' g).val, ‖x ^ N₀ - 1‖ < 1) ∧ ‖(((Φ.χ g ^ N₀ : (Ol l)ˣ) : Ol l) : Ql l) - 1‖ < 1
end

def PatchedGaloisPointExistence : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
  [IsDiscreteValuationRing (OE E)] (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) ix (J : LvJ L Rank.r) (S : Finset (AdelicSymplecticBasics.Pl L))
  (hA : ℕ) [IsLocalRing (PS E hA)] (O' : Subring E) [IsLocalRing O'] (LB : LocalDataAtP O') (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U)
  (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (z : 𝔇.Tr l →+* Ql l) (Φ : GlobalFieldFrame l L Rank.r) (Θ : ThD l L Rank.r) (N₀ : ℕ)
  (m k : ℕ) (D : GlobalLiftingData l E m) (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Z : PatchedRingCoordinates D q k) (ψ : Pt Z.R) (hr : Rank.r = m) (ε : ℝ),
  IsAdmissibleFrame (Λ := Λ) (𝒬 := 𝒬) (U := U) Φ S ix Θ N₀ → D.Ok → Z.A U → Z.C U ex Q → (∀ n, (Q n).Ok l n D.F D.L D.T) →
  D.L = L → (∀ n (w : AdelicSymplecticBasics.Pl L) (P : Ideal Zb), w ∉ S → (∀ i, w ≠ Λ.w n i ∧ w ≠ cP (Λ.w n i)) → TameTaylorWilesSystems.Ov w P →
    P.IsMaximal ∧ GreenbergWilesCohomology.Out D.F D.T P ∧ ∀ i, ¬ Same D.F ((Q n).P i) P) →
  (∀ g ∈ Gal L, (AutomorphyLiftingStatement.gen Φ.R' g).val = Matrix.reindex (finCongr hr.symm) (finCongr hr.symm) (((D.R' g).toBlocks₁₁).map ((↑) : OE E → Ql l))) →
  0 ≤ ε → ε < 1 →
  (∀ σ : G, ∀ x ∈ eig (rhoP Z ψ hr fun _ => σ * Φ.g₀ * σ⁻¹).val, ∀ y ∈ eig (rhoP Z ψ hr fun _ => σ * Φ.g₀ * σ⁻¹).val,
    x ≠ (((Φ.χ Φ.g₀ : (Ol l)ˣ) : Ol l) : Ql l) * y) →
  (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j (s : OE E), IsUltrafilterLimit U (fun n => D.R' (γ n) i j) s → ‖ψ (Z.r γ i j) - s‖ ≤ ε) →
  (∀ n i, TameTaylorWilesSystems.Ov (Λ.w n i) ((Q n).P i)) →
  (∀ (w : ℕ → AdelicSymplecticBasics.Pl L) (k' : ℕ) (i : ∀ n, 𝒬.I n),
    (∀ n, w n ∈ WeightedShifting.ComparisonPlaces₃ l Φ.c Φ.E₀ (WeightedShifting.addTaylorWilesPlaces S (Λ.w n)) ∧ ix n (i n) = (w n, k', true)) → 0 < k' → ∃ φ : ℕ → G, (∀ n, FrAt (w n) (φ n)) ∧
    (Φ.χU (fun n => (φ n)⁻¹) : Ql l) ^ (k' * (k' - 1) / 2) * W.heckeRingValue z (fun n => 𝒬.tW _ n (MvPolynomial.X (i n))) =
      (eig (rhoP Z ψ hr fun n => (φ n)⁻¹).val).esymm k') →
  (∀ i (x : ∀ n, 𝒬.WeylInvariantLevelRing _ n), (∀ n, 𝒬.IsElementarySymmetricInvariant _ n i Rank.r (x n)) →
    ‖W.heckeRingValue z x - (rhoP Z ψ hr fun n => ((Q n).φ i)⁻¹).val.det‖ < 1) →
  (∀ i, ‖z (𝔇.alg l (W.η i))‖ < ‖((Rank.r * l : ℕ) : Ql l)‖) → (∀ t : LB.IwahoriDoubleCoset₃, z (𝔇.utT l t) ≠ 0) →
  (∃ g : Fin Rank.r × Fin Rank.r → G, (∀ p, g p ∈ Gal L) ∧
    ε < ‖(Matrix.of fun (p p' : Fin Rank.r × Fin Rank.r) => (AutomorphyLiftingStatement.gen Φ.R' (g p)).val p'.1 p'.2).det‖) →
  (∃ E' : LocalLiftingRing.Cf l, FiniteDimensional ℚ_[l] E' ∧ ∀ a, IsSequenceInSubgroup (Gal D.L) a → ∀ i j, ψ (Z.r a i j) ∈ LocalLiftingRing.OE E') →
  (∀ K : ℕ, ∃ ρ : ℕ → G → Matrix (Fin Rank.r) (Fin Rank.r) (Ol l),
    (∀ᶠ n in (U : Filter ℕ),
      (∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ g ∈ Gal L, ∀ h ∈ Gal L ⊓ Gal M,
        FramedDeformation.CrystallineBox.Small K ((ρ n (g * h) - ρ n g).map (↑) : Matrix _ _ (Ql l))) ∧
      (∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out D.F D.T P → (∀ i, ¬ Same D.F ((Q n).P i) P) → ∀ g ∈ Gal L, ∀ h ∈ Ine P ⊓ Gal L,
        FramedDeformation.CrystallineBox.Small K ((ρ n (g * h) - ρ n g).map (↑) : Matrix _ _ (Ql l))) ∧
      ∀ i, ∀ g ∈ Gal L, ∀ h ∈ Ine (Φ.cx • (Q n).P i) ⊓ Gal L,
        FramedDeformation.CrystallineBox.Small K ((ρ n (g * h) - ρ n g).map (↑) : Matrix _ _ (Ql l))) ∧
    ∀ a, IsSequenceInSubgroup (Gal D.L) a → ∀ᶠ n in (U : Filter ℕ), FramedDeformation.CrystallineBox.Small K ((ρ n (a n)).map (↑) -
      Matrix.reindex (finCongr hr.symm) (finCongr hr.symm) (((Z.r a).toBlocks₁₁).map ψ) : Matrix _ _ (Ql l))) →
  IsGaloisPoint W z Φ (rhoP Z ψ hr) S ix Θ N₀
end ReciprocityAssembly.A
end
end
section

open ChangeOfWeight Classicality Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly.A
def FrPre : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (L : Fld) [NumberField L] [IsCMField L] (J : LvJ L Rank.r)
  (S : Finset (AdelicSymplecticBasics.Pl L)) (E₀ : Fld) (R' : AutomorphyLiftingStatement.Rep Rank.r (Ol l)) (M : Fld) (N₁ : ℕ),
  NormFunctor.AdmissibleFieldData l Rank.r L E₀ S → DeRhamReciprocity.ContainsTwoPRootsOfUnity l L → UnitaryLift.Unr L → 2 ≤ Rank.r → FiniteDimensional ℚ M → 0 < N₁ →
  AutomorphyLiftingStatement.IsRep (Gal L) R' →
  ∃ (Θ : ThD l L Rank.r) (N₀ : ℕ) (Mf Kθ : Fld) (cx : G),
    N₁ ∣ N₀ ∧ M ≤ Mf ∧ ZFrame l L J S E₀ R' Θ N₀ Mf cx ∧
    FiniteDimensional ℚ Kθ ∧ GalOver (kp L) Kθ ∧ (∀ g ∈ Gal L, ∀ g' ∈ Gal L, g * g' * g⁻¹ * g'⁻¹ ∈ Gal Kθ) ∧
    (∀ g ∈ Gal L ⊓ Gal Kθ, Θ.θ g = 1 ∧ Θ.θ (cx * g * cx⁻¹) = 1) ∧
    ∀ z₁ z₂ : (Ol l)ˣ, z₁ ^ Θ.l₂ = 1 → z₂ ^ Θ.l₂ = 1 → ∀ h ∈ CyclotomicTowerGroup l L,
      ∃ h₁ ∈ CyclotomicTowerGroup l L, h⁻¹ * h₁ ∈ Gal M ∧ Θ.θ h₁ = z₁ ∧ Θ.θ (cx * h₁ * cx⁻¹) = z₂
end ReciprocityAssembly.A
end
end
section

open ChangeOfWeight Classicality Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements PadicHodge PH PadicHodge.Z
open IwahoriModel (Rank)
open scoped Classical Pointwise

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly.A
def GaloisPointExists : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : LocalLiftingRing.Cf l) (L : Fld) [NumberField L] [IsCMField L] (m q k : ℕ) (D : GlobalLiftingData l E m)
  (Z : PatchedRingCoordinates D q k) (hr : Rank.r = m) (P₀ : Ideal Zb) (N : Fld) (Wp : Type) [Fintype Wp] (Pw : Wp → Ideal Zb) (γw : Wp → G)
  (Ks : ℕ) (Xs : Wp → Fin (Ks + 1) → AutomorphyLiftingStatement.Rep m (Ol l)) (Dg : Set (Pt Z.R)) (U : Ultrafilter ℕ),
  D.Ok → Z.A U → D.L = L → FiniteDimensional ℚ N → P₀.IsMaximal → (l : Zb) ∈ P₀ → (∀ σ : G, ∀ g ∈ Gal N, σ * g * σ⁻¹ ∈ Gal L) →
  (∀ w, Pw w = γw w • P₀) → (∀ σ : G, ∃ w, σ * (γw w)⁻¹ ∈ Gal L) →
  (∀ N' : Fld, FiniteDimensional ℚ N' → ∃ g ∈ Dec P₀ ⊓ Gal N', (∀ i : ℕ, 0 < i → eps l g ^ i ≠ 1) ∧
    ∀ w s, ∃ lam : Fin m → Ql l, (AutomorphyLiftingStatement.gen (Xs w s) (γw w * g * (γw w)⁻¹)).val.charpoly =
        ∏ a, (Polynomial.X - Polynomial.C (lam a)) ∧
      (∀ a b (e : ℤ), |e| ≤ 2 * m + 2 → (a ≠ b ∨ e ≠ 0) → lam a ≠ eps l g ^ e * lam b) ∧
      ∀ a w' x, ((AutomorphyLiftingStatement.gen (Xs w' s) (γw w' * g * (γw w')⁻¹)).val.charpoly).IsRoot x →
        lam a * x ∉ Set.range (algebraMap ℚ_[l] (Ql l))) →
  (∀ ψ ∈ Dg, ∃ s, ∀ w, ∃ X : GL (Fin Rank.r) (Ql l), ∀ g ∈ Dec (Pw w) ⊓ Gal L,
    (rhoP Z ψ hr fun _ => g).val = X.val * Matrix.reindex (finCongr hr.symm) (finCongr hr.symm)
      (AutomorphyLiftingStatement.gen (Xs w s) g).val * (X⁻¹ : GL (Fin Rank.r) (Ql l)).val) →
  ∃ g₀ ∈ Dec P₀ ⊓ Gal N, (∀ i : ℕ, 0 < i → eps l g₀ ^ i ≠ 1) ∧
    ∀ ψ₀ ∈ Dg, ∃ ε₁ > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ ψ : Pt Z.R,
      (∀ w (i : ℕ), ‖(rhoP Z ψ hr fun _ => γw w * g₀ * (γw w)⁻¹).val.charpoly.coeff i -
        (rhoP Z ψ₀ hr fun _ => γw w * g₀ * (γw w)⁻¹).val.charpoly.coeff i‖ ≤ ε₁) →
      ∀ σ σ' : G, (eig (rhoP Z ψ hr fun _ => σ * g₀ * σ⁻¹).val).Nodup ∧
        ∀ x ∈ eig (rhoP Z ψ hr fun _ => σ * g₀ * σ⁻¹).val, ∀ y ∈ eig (rhoP Z ψ hr fun _ => σ * g₀ * σ⁻¹).val,
        ∀ y' ∈ eig (rhoP Z ψ hr fun _ => σ' * g₀ * σ'⁻¹).val,
          κ ≤ ‖x‖ ∧ (∀ e : ℤ, |e| ≤ 2 * m + 2 → (x ≠ y ∨ e ≠ 0) → κ ≤ ‖x - eps l g₀ ^ e * y‖) ∧
          ∀ e : ℤ, κ ≤ ‖x * y' - eps l g₀ ^ e‖
end ReciprocityAssembly.A
end
end
