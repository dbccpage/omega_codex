import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMapsAndIsogenies
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PatchedHeckeAlgebra

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality

noncomputable section
namespace ChangeOfWeight
namespace T

def VShiftM : Prop := ∀ (A Γ 𝒢 σ Y : Type) [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] (U : Ultrafilter ℕ)
  (R : ℕ → Type) [∀ n, CommRing (R n)] (𝒞 ℰ : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (ι : Type)
  [Fintype ι] (M : ℕ → ℕ) (δ : ∀ n, ι → (R n)ˣ) (Pl : ∀ n, ι → R n) (V : ProfiniteCoefficientModule A P.Δ)
  (g : ∀ n, MvPolynomial σ (R n)) (q : ℕ), IsElim 𝒞 ℰ M δ Pl → 𝒞.Sees V →
  (∀ j < q, ((𝒞.tw P V).cy 𝒜 ℬ).KillsCohomology₂ U j g) → ∀ j < q, ((ℰ.tw P V).cy 𝒜 ℬ).KillsCohomology₂ U j (g ^ (q + 1) ^ Fintype.card ι)

def NormTowerSupportTorsionPoints : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (h : ℕ) [IsLocalRing (PS E h)] (A Γ 𝒢 σ Y : Type)
  [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)]
  (W : Type) [Group W] [Fintype W] [∀ n, MulSemiringAction W (R n)] (ι : Type) [Fintype ι]
  (𝒞 ℰ : PrimeToPFunctor A Γ U R) (𝒟 : PrimeToPFunctor A Γ U fun n => InvariantRing (R n) W) (M : ℕ → ℕ) (δ : ∀ n, ι → (R n)ˣ) (Pl : ∀ n, ι → R n)
  (sW : ∀ n, W → ∀ X, ((ℰ.F n).obj X).V →+ ((ℰ.F n).obj X).V) (iN : ∀ n X, ((𝒟.F n).obj X).V →+ ((ℰ.F n).obj X).V)
  (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (V : ProfiniteCoefficientModule A P.Δ) (s N D : ℕ) (g : ∀ n, MvPolynomial σ (InvariantRing (R n) W))
  (𝔍 : Fin (s + 1) → ∀ n, Ideal (MvPolynomial σ (R n))) (G : ℕ) (γ : ∀ n, Fin G → R n)
  (sS : ∀ n, PS E h →+* MvPolynomial σ (InvariantRing (R n) W)) (𝔄 : Ideal (∀ n, MvPolynomial σ (InvariantRing (R n) W)))
  (z : (∀ n, MvPolynomial σ (InvariantRing (R n) W)) →+* Ql l),
  FiniteDimensional ℚ_[l] E → IsElim 𝒞 ℰ M δ Pl → IsNorm ℰ 𝒟 sW iN → 𝒞.Sees V →
  (∀ j, D < j → ((ℰ.tw P V).cy 𝒜 ℬ).KillsCohomology₂ U j 1) →
  (∀ b : ∀ n, MvPolynomial σ (R n), (∀ n, b n ∈ (Ideal.span {upW W σ R g n} * ∏ i, 𝔍 i n) ^ N) →
    ∀ j, ((𝒞.tw P V).cy 𝒜 ℬ).KillsCohomology₂ U j b) →
  (∀ f, (∀ j, ((𝒟.tw P V).cy 𝒜 ℬ).KillsCohomology₂ U j f) → f ∈ 𝔄.radical) →
  ((Ideal.Quotient.mk 𝔄).comp (RingHom.pi sS)).Finite → NormFunctor.Intl U sS 𝔄 →
  (∀ n, Submodule.span (FixedPoints.subring (R n) W) (Set.range (γ n)) = ⊤) →
  (∀ o : OE E, z (fun n => sS n (MvPowerSeries.C o)) = o) → 𝔄 ≤ RingHom.ker z → z g ≠ 0 →
  ∃ (i : Fin (s + 1)) (E' : Cf l) (zz : (∀ n, MvPolynomial σ (R n)) →+* OE E'), E ≤ E' ∧ FiniteDimensional ℚ_[l] E' ∧
    (∀ f, (zz (upW W σ R f) : Ql l) = z f) ∧
    ∀ k : ℕ, ∃ S ∈ U, ∃ x : ∀ n ∈ S, MvPolynomial σ (R n) →+* OE E' ⧸ Ideal.span {(l : OE E') ^ k},
      (∀ n hn, 𝔍 i n ⊔ (NormFunctor.diamondEliminationIdeal (δ n) (Pl n)).map MvPolynomial.C ≤ RingHom.ker (x n hn)) ∧
      ∀ f, ∀ᶠ n in (U : Filter ℕ), ∀ hn : n ∈ S, x n hn (f n) = Ideal.Quotient.mk _ (zz f)
end T
end ChangeOfWeight
