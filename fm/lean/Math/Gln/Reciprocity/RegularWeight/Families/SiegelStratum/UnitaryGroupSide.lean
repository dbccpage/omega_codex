import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.TwistedDatum

open ChangeOfWeight Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace UnitarySideUnfolded
open T
def Con {l : ℕ} [Fact l.Prime] {E : Cf l} {Γ 𝒢 σ : Type} [Group Γ] [Group 𝒢] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
    (𝒳 : PrimeToPFunctor (PS E 2) Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (M : ProfiniteCoefficientModule (PS E 2) P.Δ) {Y₀ : Type} [MulAction Γ Y₀] (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y₀) (D₀ : ℕ)
    (θ : ∀ n, MvPolynomial σ (R n)) (zU : (∀ n, MvPolynomial σ (R n)) →+* Ql l) : Prop :=
  (∀ k : ℕ, 0 < k → IsFiniteUpToPower (𝒳.al σ) l (((𝒳.cy (Y := Y₀) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (filteredQuotientSMul M (MvPowerSeries.X 0 - (l : PS E 2) ^ k))).cone θ).L U
    (D₀ + 1))) ∧
  ∃ 𝔮 : Ideal (∀ n, MvPolynomial σ (R n)), 𝔮.IsPrime ∧ 𝔮 ≤ RingHom.ker zU ∧ 𝒳.al σ (MvPowerSeries.X 0) ∉ 𝔮 ∧
    ((Ideal.Quotient.mk 𝔮).comp (𝒳.al σ)).Finite ∧
    ∀ᶠ k in atTop, ∀ y : Ideal (∀ n, MvPolynomial σ (R n)), y.IsPrime → 𝔮 ≤ y → (l : ∀ n, MvPolynomial σ (R n)) ∉ y →
      𝒳.al σ (MvPowerSeries.X 0 - (l : PS E 2) ^ k) ∈ y →
      ¬ ZeroAt y (LinearMap.range (((𝒳.int P 𝒮 (filteredQuotientSMul M (MvPowerSeries.X 0 - (l : PS E 2) ^ k))).cone θ).lm U (D₀ + 1)))

set_option maxHeartbeats 1000000 in
theorem uS (us : UnitaryGroupPart) {l : ℕ} [Fact l.Prime] {E : Cf l} {ϖ : OE E} {Γ 𝒢 σ Mo : Type} [Group Γ] [Group 𝒢] {U : Ultrafilter ℕ} {R₀ : ℕ → Type}
    [∀ n, CommRing (R₀ n)] [∀ n, Algebra (OE E) (R₀ n)] [IsLocalRing (PS E 2)] {𝒳₀ : PrimeToPFunctor (OE E) Γ U R₀} {P : HeckeMonoidDatum Γ 𝒢 σ} {deg : Mo → ℕ} {C : ℕ}
    {𝔞 : MonoidActionMatrices (PowerSeries (OE E)) P.Δ Mo (PowerSeries.C ϖ) deg C} {𝒳 : PrimeToPFunctor (PS E 2) Γ U fun n => TensorExtensionRing (OE E) (PS E 2) (R₀ n)} {e}
    {f : PowerSeries (OE E) →+* PS E 2} {M : ProfiniteCoefficientModule (PS E 2) P.Δ} {a : σ} {ζ : (∀ n, MvPolynomial σ (R₀ n)) →+* Ql l}
    {ε : PS E 2 →ₐ[OE E] OE E} (fd : FiniteDimensional ℚ_[l] E) (irr : Irreducible ϖ) (hI0 : 𝒳₀.I = Ideal.span {ϖ}) (hext : IsExt 𝒳₀ 𝒳 e)
    (hbij : ∀ n X, Function.Bijective (e n X)) (hmax : 𝒳.I = maximalIdeal (PS E 2)) (x0 : IsFirstVariableInclusion f) (mt : IsMono 𝔞 f Set.univ M)
    (d1 : ∀ j i, j ≠ i → 𝔞.a (P.t a) j i = 0) (d2 : ∀ j, PowerSeries.C ϖ ^ deg j ∣ 𝔞.a (P.t a) j j) (hc : ∀ o, ζ (𝒳₀.al σ o) = o)
    (hε : ∀ x, ε x = MvPowerSeries.constantCoeff x) {Y₀ : Type} [MulAction Γ Y₀] {𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y₀} {D D₀ : ℕ} {u : OE E} {g : ∀ n, R₀ n}
    {S Pc Pw : Type} [CommRing S] [AddCommGroup Pc] [Module S Pc] [AddCommGroup Pw] [Module S Pw]
    {ρ₀ : (∀ n, MvPolynomial σ (TensorExtensionRing (OE E) (PS E 2) (R₀ n))) →+* S} (zP : S →+* Ql l) {κ : Pc →ₗ[S] Pw}
    (θ : ∀ n, MvPolynomial σ (TensorExtensionRing (OE E) (PS E 2) (R₀ n))) (hθ : θ = 𝒳.th a (MvPowerSeries.C u * (1 + MvPowerSeries.X 1)))
    (zU : (∀ n, MvPolynomial σ (TensorExtensionRing (OE E) (PS E 2) (R₀ n))) →+* Ql l) (hk : ζ.comp (piPolynomialAugmentation R₀ σ ε) = zU) (hP : zP.comp ρ₀ = zU)
    (hu : u ≠ 0) (hD1 : FinAll (Y := Y₀) 𝒳₀ P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D) (hD2 : FinAll 𝒳₀ P IntegralDuality.InvariantDownwardFamily.all 𝒮 D)
    (k1 : ∀ j < D₀, KillsAllFiniteCohomology (Y := Y₀) 𝒳₀ P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp j g) (k2 : ∀ j > D₀, KillsAllFiniteCohomology 𝒳₀ P IntegralDuality.InvariantDownwardFamily.all 𝒮 j g) (hg : ζ (cR σ g) ≠ 0)
    (hsd : SiegelStratumModuleData (Nc' := ((𝒳.cy P IntegralDuality.InvariantDownwardFamily.all 𝒮 M).cone θ).L U (D₀ + 2)) ρ₀ (((𝒳.int P 𝒮 M).cone θ).lm U (D₀ + 1)) κ)
    (htr : ∀ x : Pc, ∃ b, zU b ≠ 0 ∧ ∃ i : ℕ, ρ₀ (b * 𝒳.al σ (MvPowerSeries.X 0) ^ i) • x = 0)
    (h1 : ¬ ZeroAt (RingHom.ker zP) Pw) (h2 : ZeroAt (RingHom.ker zP) (Pw ⧸ LinearMap.range κ)) : Con 𝒳 P M 𝒮 D₀ θ zU := by
  subst hθ hk
  have : (RingHom.ker zP).IsPrime := RingHom.ker_isPrime _
  have H := us l E ϖ Γ 𝒢 σ Mo U R₀ 𝒳₀ P deg C 𝔞 𝒳 e f M a ζ ε fd irr hI0 hext hbij hmax x0 mt d1 d2 hc hε Y₀ 𝒮 D D₀ u g S Pc Pw ρ₀
    (RingHom.ker zP) κ
  dsimp only at H
  have hcm : (RingHom.ker zP).comap ρ₀ = RingHom.ker (ζ.comp (piPolynomialAugmentation R₀ σ ε)) := by rw [← hP]; exact RingHom.comap_ker zP ρ₀
  have H1 := H hu hD1 hD2 k1 k2 hg hcm
  have H2 := H1 hsd
  have H3 := H2 (fun x => (htr x).imp fun b hb => ⟨hb.1, hb.2⟩) h1 h2
  unfold Con
  exact H3
end UnitarySideUnfolded
end Classicality
