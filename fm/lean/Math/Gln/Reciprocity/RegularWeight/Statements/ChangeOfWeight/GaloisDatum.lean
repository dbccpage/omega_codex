import Gln.Reciprocity.RegularWeight.Statements.WeightChange.Main

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup BlockMatrix₃ GlobalLiftingData BlockLocalCondition OPt)
set_option linter.unusedVariables false

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
noncomputable section
namespace ChangeOfWeight.GaloisSetting

def ChangeOfWeightGaloisSetting : Prop := ∀ (l : ℕ) [Fact l.Prime] (n₀ mC : ℕ) (L : Fld) (B : Finset ℕ) (a : G → Ql l)
  (r r' : G → BlockMatrix₃ (n₀ * mC) (Ql l)) (R R' : Rep (n₀ * mC) (Ol l)) (ν ν' : HodgeTateWeightFamily l) (𝒞 : FramedDeformation.LocalRepCondition l (n₀ * mC)) (Y Z : Fld) (ρ₀ : ℝ → ℝ),
  FramedDeformation.Pair False L B a r r' → FramedDeformation.InertiallyConjugateAwayFromEll L B r r' → FramedDeformation.Ext L r R → FramedDeformation.Ext L r' R' → IsRep (Gal L) R → 𝒞.Inv → 𝒞.Tr → 𝒞.Cut →
  SemistableCompatibility.WeightChangeHypothesisAtL L R' R ν' ν 𝒞 →
  (∀ (j : Qb →+* Ql l) (g : G), g ∈ Gal L → ν (j.comp (g : Qb →+* Qb)) = ν j ∧ ν' (j.comp (g : Qb →+* Qb)) = ν' j) →
  FiniteDimensional ℚ Y → GalOver (kp L) Y → FiniteDimensional ℚ Z → DeRhamReciprocity.ContainsTwoPRootsOfUnity l L → (∀ x : ℝ, 0 < x → 0 < ρ₀ x) →
  (∃ k₁ : Fld, k₁ ≤ kp L ∧ (n₀ * mC) ^ 2 + 14 ≤ Module.finrank ℚ k₁ ∧
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal k₁) →
  ∃ (L' M : Fld) (_ : NumberField L') (_ : IsCMField L') (u : ℕ) (h : Fin u → G) (δ : ℝ), FieldTower₃ L L' ∧ Fd L' ∧ LinearlyDisjointFromGalois (kp L) (kp L') Y ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → AutomorphyLiftingStatement.loc (kp L') P ≤ Gal L' ⊓ Gal Z) ∧
    FiniteDimensional ℚ M ∧ GalOver (kp L') M ∧ L' ≤ M ∧ (∀ g ∈ Gal M, ∀ i j, ‖(r' g - 1) i j‖ < 1) ∧
    (∀ i, h i ∈ CyclotomicTowerGroup l L') ∧ 0 < u ∧ 0 < δ ∧
    Submodule.span (Ql l) ((fun g => (r g).toBlocks₁₁) '' CyclotomicTowerGroup l L') = ⊤ ∧
    Submodule.span (Ql l) ((fun g => (r' g).toBlocks₁₁) '' CyclotomicTowerGroup l L') = ⊤ ∧
    DeRhamReciprocity.ContainsTwoPRootsOfUnity l L' ∧ UnitaryLift.Unr L' ∧ (∃ k₁ : Fld, k₁ ≤ kp L' ∧ (n₀ * mC) ^ 2 + 14 ≤ Module.finrank ℚ k₁ ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal k₁) ∧
    ∀ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ →
    ∃ (E : Cf l) (D : GlobalLiftingData l E (n₀ * mC)) (rE : G → BlockMatrix₃ (n₀ * mC) (OE E)) (ϖ : OE E) (b c N N₀ dp : ℕ) (A Λ : CompleteNoetherianLocalAlgebra E)
      (t : A.R) (j : Λ.R →ₐ[OE E] A.R ⧸ FramedDeformation.spanAlgebraMapPow ϖ N A.R) (a₀ a₁ : OPt A) (rt : G → BlockMatrix₃ (n₀ * mC) Λ.R) (ε : G → Λ.R)
      (x₀ : D.R₀.R →ₐ[OE E] Λ.R) (y₀ y₁ : OPt D.R₀) (β : Λ.R) (σ₀ : G) (Ks : ℕ) (yk : Fin (Ks + 1) → OPt D.R₀),
      E₁ ≤ E ∧ D.F = kp L' ∧ D.L = L' ∧ (∀ g ∈ Gal (kp L'), (D.a g : Ql l) = a g) ∧
      FramedDeformation.AgreesOn₂ (Gal (kp L')) D.R' r' ∧ FramedDeformation.AgreesOn₂ (Gal (kp L')) rE r ∧
      (∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out D.F D.T P ↔ Off B P)) ∧
      WeightChangeGaloisSetting L' M (fun g => (D.R' g).map ((↑) : OE E → Ql l)) h δ D rE ϖ b c N N₀ dp A Λ t j a₀ a₁ rt ε x₀ y₀ y₁ β σ₀ 𝒞 Ks yk ν ν' ∧
      ‖((ϖ : OE E) : Ql l)‖ ^ (c - (Ks + 3) * b) ≤ ρ₀ δ ∧
      ∀ (h' : Fin u → G) (K : ℕ → Fld) (bad : Finset ℕ), (∀ i, h' i ∈ CyclotomicTowerGroup l L' ∧ (h i)⁻¹ * h' i ∈ Gal M) →
        (∀ n, FiniteDimensional ℚ (K n)) → (∀ n, ∀ g ∈ Gal L', ∀ g' ∈ Gal L', g * g' * g⁻¹ * g'⁻¹ ∈ Gal (K n)) →
      ∃ (q : ℕ) (ι : Fin q → Fin u) (Q : ℕ → TaylorWilesPrimes q), AutomorphicCohomology.lz L' (n₀ * mC) ≤ q ∧
        ∀ n, Function.Injective (Q n).φ ∧ (Q n).Ok l (N₀ + n) D.F D.L D.T ∧
        FramedDeformation.DualKill D.F (FramedDeformation.adW D.pol rt) ε D.T (Q n) (fun i => FramedDeformation.eW D.pol (fun _ : Fin 1 => 1) rt ((Q n).φ i))
          ((2 * β) ^ 3) ∧
        ∀ i, (∀ p' ∈ bad, p'.Prime → (p' : Zb) ∉ (Q n).P i) ∧ Dec ((Q n).P i) ≤ Gal L' ∧ (h' (ι i))⁻¹ * (Q n).φ i ∈ Gal M ⊓ Gal (K n) ∧
          δ ≤ ‖(r' ((Q n).φ i)).toBlocks₁₁.charpoly.discr‖

end ChangeOfWeight.GaloisSetting
