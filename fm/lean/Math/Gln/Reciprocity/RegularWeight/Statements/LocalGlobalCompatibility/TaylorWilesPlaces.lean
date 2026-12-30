import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.MatricesFromTraces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.DeepLevelOperators
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
def SpQ {F : Fld} [NumberField F] [IsCMField F] (E₀ : Fld) {n : ℕ} {S : Finset (Pl F)} {κ : Type} : IxG n S ⊕ κ → Prop :=
  Sum.elim (SpV E₀) fun _ => True
def LGq : Prop := ∀ (p : ℕ) [Fact p.Prime] (m cΞ a : ℕ), 0 < m → ∃ Lq : ℕ, ∀ (F : Fld) [NumberField F] [IsCMField F]
  (ι : Ql p ≃+* ℂ) (E₀ : Fld) (χ : G →* ℤ_[p]ˣ) (S : Finset (Pl F)) (q Ew : ℕ) (w : Fin q → Pl F) (φ τ : Fin q → G)
  (Pq : Fin q → Ideal Zb) (c : G) (K : ℕ) (E E' : Cf p) (hE : E ≤ E')
  (x : MvPolynomial (IxG m S ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1))) (OE E) →+* FramedDeformation.Trc E' K)
  (J : Type) [Fintype J] (Xq : J → TaylorWilesGaloisPoint p ι E₀ (2 * m) q m Ew S w φ τ) (j : ℤ)
  (ρ ρ₂ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (κ : G → (FramedDeformation.Trc E' K)ˣ) (t δ : Fin q × Fin m → OE E')
  (b2 : Fin q × Fin (m + 1) → OE E'),
  UnitarySimilitudeShimura.Base F E₀ → FiniteDimensional ℚ_[p] E → IsCyc F χ → OkS p S → AutomorphicRepresentationsGL.IsCx c → (∀ g ∈ Gal F, c * g * c ∈ Gal F) →
  (∀ i, (p : 𝓞 F) ∉ (w i).asIdeal ∧ TameTaylorWilesSystems.Ov (w i) (Pq i) ∧ IsFrob F (Pq i) (φ i) ∧ τ i ∈ Ine (Pq i) ⊓ Gal F ∧
    (Ideal.absNorm (w i).asIdeal : FramedDeformation.Trc E' K) = 1) →
  IsIntegersAlgebraMap hE x → KillP (SpQ E₀) x ((vanishingIdealTaylorWiles Xq).map (satakeTaylorWiles p m q S w j)) → Trip F χ ρ ρ₂ κ →
  TrId E₀ S (fun v => xv (x.comp (rename Sum.inl).toRingHom) v true 1) (fun v => xv (x.comp (rename Sum.inl).toRingHom) (cP v) false 1)
    ρ ρ₂ κ j → TwistedPairSpanContainsPrimePow F a ρ ρ₂ κ j →
  (∀ z, IsUnit (t z)) → (∀ z, x (X (Sum.inr (Sum.inl z))) = NormFunctor.mkT E' K (δ z)) →
  (∀ z : Fin q × Fin m, x (X (Sum.inr (Sum.inr (Sum.inl z)))) =
    NormFunctor.mkT E' K (∏ b ∈ (Finset.univ : Finset (Fin m)).filter (fun b => b ≤ z.2), t (z.1, b))) →
  (∀ z, x (X (Sum.inr (Sum.inr (Sum.inr z)))) = NormFunctor.mkT E' K (b2 z)) →
  (∀ i, ‖(p : Ql p)‖ ^ cΞ ≤ ‖((xiQ (fun _ => (1 : OE E')) t i * crossQ Ew (fun _ => (1 : (OE E')ˣ)) t b2 i : OE E') : Ql p)‖) →
  (∀ i, ∃ A B : Polynomial (FramedDeformation.Trc E' K), A * (∏ s, (Polynomial.X - Polynomial.C (NormFunctor.mkT E' K (t (i, s))))) +
    B * (ρ₂ (φ i)⁻¹).charpoly = 1) →
  (∀ i, ∃ A B : Polynomial (FramedDeformation.Trc E' K), A * (∏ s, (Polynomial.C (NormFunctor.mkT E' K (t (i, s))) * Polynomial.X - 1)) +
    B * (ρ (c * (φ i)⁻¹ * c)).charpoly = 1) →
  ∀ i, (ρ (φ i)⁻¹).charpoly.map (truncationReduction₂ E' (Nat.sub_le K Lq)) =
      ∏ s, (Polynomial.X - Polynomial.C (NormFunctor.mkT E' (K - Lq) (t (i, s)))) ∧
    (∀ k : ℕ, truncationReduction₂ E' (Nat.sub_le K Lq) (ρ (τ i) * ρ (φ i)⁻¹ ^ k).trace = ∑ s, NormFunctor.mkT E' (K - Lq) (δ (i, s) * t (i, s) ^ k)) ∧
    (∀ h ∈ Ine (Pq i) ⊓ Gal F, (ρ₂ h).map (truncationReduction₂ E' (Nat.sub_le K Lq)) = 1 ∧ (ρ (c * h * c)).map (truncationReduction₂ E' (Nat.sub_le K Lq)) = 1) ∧
    (ρ (c * (φ i)⁻¹ * c)).charpoly.map (truncationReduction₂ E' (Nat.sub_le K Lq)) =
      ∑ k : Fin (m + 1), Polynomial.C ((-1) ^ (k : ℕ) * NormFunctor.mkT E' (K - Lq) (b2 (i, k))) * Polynomial.X ^ (m - k)
def CyclotomicTwistDirectSum : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (F : Fld) [NumberField F] [IsCMField F]
  (ι : Ql p ≃+* ℂ) (E₀ : Fld) (χ : G →* ℤ_[p]ˣ) (S : Finset (Pl F)) (q Ew : ℕ) (w : Fin q → Pl F) (φ τ : Fin q → G)
  (K : ℕ) (E E' : Cf p) (hE : E ≤ E')
  (x : MvPolynomial (IxG m S ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1))) (OE E) →+* FramedDeformation.Trc E' K)
  (J : Type) [Fintype J] (Xq : J → TaylorWilesGaloisPoint p ι E₀ (2 * m) q m Ew S w φ τ) (j : ℤ)
  (ρ ρ₂ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (κ : G → (FramedDeformation.Trc E' K)ˣ) (t δ : Fin q × Fin m → OE E')
  (b2 : Fin q × Fin (m + 1) → OE E'), 0 < m → UnitarySimilitudeShimura.Base F E₀ → FiniteDimensional ℚ_[p] E → IsCyc F χ → OkS p S →
  (∀ i, (p : 𝓞 F) ∉ (w i).asIdeal ∧ (Ideal.absNorm (w i).asIdeal : FramedDeformation.Trc E' K) = 1) →
  IsIntegersAlgebraMap hE x → KillP (SpQ E₀) x ((vanishingIdealTaylorWiles Xq).map (satakeTaylorWiles p m q S w j)) → Trip F χ ρ ρ₂ κ →
  TrId E₀ S (fun v => xv (x.comp (rename Sum.inl).toRingHom) v true 1) (fun v => xv (x.comp (rename Sum.inl).toRingHom) (cP v) false 1)
    ρ ρ₂ κ j → (∀ z, IsUnit (t z)) → (∀ z, x (X (Sum.inr (Sum.inl z))) = NormFunctor.mkT E' K (δ z)) →
  (∀ z : Fin q × Fin m, x (X (Sum.inr (Sum.inr (Sum.inl z)))) =
    NormFunctor.mkT E' K (∏ b ∈ (Finset.univ : Finset (Fin m)).filter (fun b => b ≤ z.2), t (z.1, b))) →
  (∀ z, x (X (Sum.inr (Sum.inr (Sum.inr z)))) = NormFunctor.mkT E' K (b2 z)) →
  ∀ Q : MvPolynomial (Gal F ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1))) ℤ_[p],
    (∀ y, aeval (Sum.elim (fun g : Gal F => (AutomorphyLiftingStatement.gen (Xq y).r g).val.trace) (Sum.elim (fun z => (((Xq y).δ z : Ol p) : Ql p))
      (Sum.elim (fun z => (((Xq y).t z : Ol p) : Ql p)) fun z => (((Xq y).b2 z : Ol p) : Ql p)))) Q = 0) →
    ∀ u : Gal F → OE E', (∀ g : Gal F, NormFunctor.mkT E' K (u g) = (ρ g).trace * (κ g ^ ((m : ℤ) + j) : (FramedDeformation.Trc E' K)ˣ) +
      (ρ₂ g).trace * (κ g ^ (-j) : (FramedDeformation.Trc E' K)ˣ)) →
    Cg p K (aeval (Sum.elim (fun g => (u g : Ql p)) (Sum.elim (fun z => (δ z : Ql p))
      (Sum.elim (fun z => (t z : Ql p)) fun z => (b2 z : Ql p)))) Q) 0
def CyclotomicTwistDirectSumReduction : Prop := ClosureOfFinitelyManyPoints → FrobAp → CyclotomicTwistDirectSum
def LocalGlobalTaylorWilesReduction : Prop := CyclotomicTwistDirectSum → NewtonPowerSumsCharpolyWithLoss → LGq
end WeightedShifting
