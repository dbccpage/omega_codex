import Gln.Reciprocity.RegularWeight.Statements.WeightChange.LocalFamily
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.LocalDataComparison
import Gln.Reciprocity.RegularWeight.Families.Classicality.ClassicalQuotient
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.Defs

noncomputable section
namespace ChangeOfWeight
open PhiModuleTheory.D IsLocalRing

namespace T
def LocBEx : Prop := ∀ (p : ℕ) [Fact p.Prime] (O E : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field E] [Algebra O E] [Algebra ℚ_[p] E] [Algebra ℤ_[p] O] (ϖ : O) (LC : Classicality.LocalDataAtPrime p O E) (m : ℕ),
  Classicality.CoefficientRingConditions p O E ϖ → ∃ (O' : Subring E) (_ : IsLocalRing O') (LB : LocalDataAtP O') (D : LocalDataDictionary O' LB LC), LB.m = m ∧
    (∀ s, 1 ≤ s → LocalHypotheses₂ LB s (D.oe ϖ)) ∧ (∀ n : ℕ, ¬ p ∣ n → IsUnit ((n : ℕ) : O')) ∧
    ∃ (e : ℕ) (w : O'ˣ), 0 < e ∧ ((p : ℕ) : O') = D.oe ϖ ^ e * w ∧ BinomialWeightLine.BinSetting p e (D.oe ϖ) (w : O')
def LocPEx : Prop := ∀ (p : ℕ) [Fact p.Prime] (O E : Type) [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  (O' : Subring E) (LB : LocalDataAtP O') (LC : Classicality.LocalDataAtPrime p O E) (D : LocalDataDictionary O' LB LC) (Γ : Type) [Group Γ]
  (ι : Γ →* LC.G LB.m), ∃ (P : Classicality.HeckeMonoidDatum Γ (LC.G LB.m) LB.IwahoriDoubleCoset₃) (e : P.Δ ≃* LB.IwahoriTorusMonoid), P.ι = ι ∧ P.K = LC.SemilocalIwahoriSubgroup LB.m ∧
    (∀ δ : P.Δ, (D.φ (e δ) : LC.G LB.m) = δ) ∧
    (∀ t, ∃ a : LC.V → Fin LB.m → ℤ, (∀ v, Antitone (a v) ∧ 0 ≤ a v) ∧ (P.t t : LC.G LB.m) = LC.tor a) ∧
    (∀ (δ : LB.IwahoriTorusMonoid) a, (D.φ δ : LC.G LB.m) = LC.tor a → (P.t (LB.cls δ) : LC.G LB.m) = LC.tor a) ∧
    (∀ (δ : P.Δ) t, (∃ k ∈ P.K, ∃ k' ∈ P.K, (δ : LC.G LB.m) = k * P.t t * k') ↔ LB.cls (e δ) = t) ∧
    (P.t 1 : LC.G LB.m) = 1 ∧ (∀ δ : P.Δ, (δ : LC.G LB.m) ∈ P.K ↔ (e δ).1 ∈ LB.IwahoriSet₂) ∧
    e (P.t LB.t0c) = ⟨LB.t0, LB.t0_mem⟩ ∧
    ∀ t t', (∀ δ δ' : P.Δ, LB.cls (e δ) = t → LB.cls (e δ') = t' → LB.cls (e (δ * δ')) = LB.cls (e (P.t t * P.t t'))) ∧
      ∀ g : P.Δ, LB.cls (e g) = LB.cls (e (P.t t * P.t t')) → ∃! x : LC.G LB.m ⧸ P.K,
        (∃ δ : P.Δ, LB.cls (e δ) = t ∧ (δ : LC.G LB.m) = x.out) ∧
        ∃ δ' : P.Δ, LB.cls (e δ') = t' ∧ (δ' : LC.G LB.m) = x.out⁻¹ * g
def DoubleCosetHypotheses : Prop := ∀ (A Γ 𝒢 Δ Tp Y : Type) [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [One Tp] [MulAction Γ Y]
  (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)] (𝒳 : Classicality.PrimeToPFunctor A Γ U R) (P : Classicality.HeckeMonoidDatum Γ 𝒢 Tp)
  (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (e : P.Δ ≃* Δ) (𝔇 : PatchedFunctor A Δ Tp U) φ ε (t : Tp), Classicality.IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε → (P.t 1 : 𝒢) = 1 →
  DcH 𝔇 t (e (P.t t)) ∧ (∀ δ : P.Δ, 𝔇.cls (e δ) = 1 ↔ (δ : 𝒢) ∈ P.K) ∧
  (∀ k δ k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ * k') = 𝔇.cls δ) ∧
  {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ δ, 𝔇.cls δ = t ∧ ((𝔇.emb δ : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite
def PowerSeriesVariablesRegular : Prop := ∀ (O O' : Type) [CommRing O] [IsDomain O] [IsLocalRing O] [CommRing O'] (oe : O ≃+* O') (N r c₁ : ℕ)
  (ϖ : O') (j : Fin r → Fin N) [Algebra O' (MvPowerSeries (Fin N) O)], IsNoetherianRing O →
  IsAdicComplete (maximalIdeal O) O → oe.symm ϖ ∈ maximalIdeal O → 1 ≤ c₁ → Function.Injective j →
  (∀ x : O', algebraMap O' (MvPowerSeries (Fin N) O) x = MvPowerSeries.C (oe.symm x)) →
  RegPar (MvPowerSeries (Fin N) O) ϖ c₁ fun i => MvPowerSeries.X (j i)
def PowerSeriesQuotient : Prop := ∀ (O O' : Type) [CommRing O] [IsDomain O] [IsLocalRing O] [CommRing O'] (oe : O ≃+* O') (N r c₁ : ℕ)
  (ϖ : O') (j : Fin r → Fin N) (n : Fin r → ℕ) [Algebra O' (MvPowerSeries (Fin N) O)], IsNoetherianRing O →
  IsAdicComplete (maximalIdeal O) O → oe.symm ϖ ∈ maximalIdeal O → 1 ≤ c₁ → Function.Injective j →
  (∀ x : O', algebraMap O' (MvPowerSeries (Fin N) O) x = MvPowerSeries.C (oe.symm x)) →
  Nonempty ((MvPowerSeries (Fin N) O ⧸ parI (fun i => MvPowerSeries.X (j i)) r (parameterValues (MvPowerSeries (Fin N) O) ϖ c₁ n))
    ≃ₐ[O] MvPowerSeries (Fin (N - r)) O)
def ShiftedPowerSeriesVariables : Prop := ∀ (O O' : Type) [CommRing O] [IsDomain O] [IsLocalRing O] [CommRing O'] (oe : O ≃+* O')
  (N r c₁ : ℕ) (ϖ : O') (j : Fin r → Fin N) (a : Fin r → O) [Algebra O' (MvPowerSeries (Fin N) O)],
  IsNoetherianRing O → IsAdicComplete (maximalIdeal O) O → oe.symm ϖ ∈ maximalIdeal O → 1 ≤ c₁ →
  Function.Injective j → (∀ i, a i ∈ maximalIdeal O) →
  (∀ x : O', algebraMap O' (MvPowerSeries (Fin N) O) x = MvPowerSeries.C (oe.symm x)) →
  RegPar (MvPowerSeries (Fin N) O) ϖ c₁ (fun i => MvPowerSeries.X (j i) - MvPowerSeries.C (a i)) ∧
  ∀ n : Fin r → ℕ, Nonempty ((MvPowerSeries (Fin N) O ⧸ parI (fun i => MvPowerSeries.X (j i) - MvPowerSeries.C (a i)) r
    (parameterValues (MvPowerSeries (Fin N) O) ϖ c₁ n)) ≃ₐ[O] MvPowerSeries (Fin (N - r)) O)
def BadIso : Prop := ∀ (F : Type) [Field F] (O : Subring F) (L : LocalDataAtP O) (s : ℕ) (A : Type) [CommRing A] (ϖ : A)
  (𝔪 : Ideal A) (B B' : Type) [CommRing B] [Algebra A B] [Algebra O B] [CommRing B'] [Algebra A B'] [Algebra O B']
  (φ : B ≃ₐ[A] B') (lam w : L.Emb → Fin L.m → ℤ) (M : ProfiniteCoefficientModule A L.IwahoriTorusMonoid),
  (∀ x : O, φ (algebraMap O B x) = algebraMap O B' x) → PhiModuleTheory.O.IsBad L s A ϖ 𝔪 B lam w M → PhiModuleTheory.O.IsBad L s A ϖ 𝔪 B' lam w M
end T
end ChangeOfWeight
