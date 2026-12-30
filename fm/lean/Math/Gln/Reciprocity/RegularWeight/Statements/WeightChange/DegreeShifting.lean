import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.PointIdeals
import Gln.Functoriality.SmallRank.Statements.VanishingBelowMiddleDegree.Statement

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup)
open NormFunctor
set_option linter.unusedVariables false

noncomputable section
namespace ChangeOfWeight
def CyclotomicGramBound {m l : ℕ} [Fact l.Prime] (L : Fld) (a : ℕ) (R' : Rep m (Ol l)) : Prop :=
  ∃ g : Fin m × Fin m → G, (∀ k, g k ∈ CyclotomicTowerGroup l L) ∧
    ‖(l : Ql l)‖ ^ a ≤ ‖(Matrix.of fun k k' => ((gen R' (g k * g k')).val.trace : Ql l)).det‖
def NonvanishingAtGenericRoots (l : ℕ) [Fact l.Prime] {m d : ℕ} (cc : Fin d → Fin d) (𝓔 : Finset ℤ)
    (Γ : MvPolynomial (Option (Fin d × Fin m)) ℤ) : Prop :=
  ∀ (q : Ql l) (α : Fin d → Fin m → Ql l) (t : Fin d × Fin m → Ql l), q ≠ 0 → (∀ i, 1 ≤ i → i ≤ 2 * m → q ^ i ≠ 1) →
    (∀ k s, α k s ≠ 0) → (∀ k (i : Fin m), q ^ ((i.val + 1) * i.val / 2) * t (k, i) = elementarySymmetricValue (α k) (i.val + 1)) →
    (∀ k s s', α k s ≠ q * α k s') → (∀ k s s', ∀ e ∈ 𝓔, α k s * α (cc k) s' ≠ q ^ e) →
    aeval (fun o : Option (Fin d × Fin m) => o.elim q t) Γ ≠ 0
section gl
variable {L : Fld} [NumberField L] {m l : ℕ} {J : LvJ L m} [Fact l.Prime] {E : Cf l} [IsCMField L]
def DegreeShiftingOneLevel {S : Finset (Pl L)} {d q n : ℕ} (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (θ' : IxS m S → OE E)
    (T : Finset (Ideal Zb)) (𝒯 : TorsionLocalCondition l (Fin m)) (R' : Rep m (Ol l)) (N₁ : ℕ) (ε' : ℝ → ℝ) (Kf : ℕ → ℝ → ℕ → ℕ)
    (Cw : Set (Pl L)) (b : ℕ) (Q : TaylorWilesPrimes q) (Y : TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J) (sphericalHeckeMultiset m S)) {s : ℕ}
    (g : MvPolynomial Y.I (OE E)) (𝔍 : Fin (s + 1) → Ideal Y.T₁) : Prop :=
  (∀ f ∈ (Ideal.span {rename Sum.inl g} * ∏ i, 𝔍 i) ^ N₁, ∀ j, AnnihilatesLatticeCohomology Y.a₁ (arithmeticSubgroupEmbedding l J) W (IntegersModPrimePow E b) j f) ∧
    ∀ (i : Fin (s + 1)) (a₂ : ℕ) (ε : ℝ) (K K' : ℕ) (E' : Cf l) (hE : E ≤ E') (x : Y.T₁ →+* Trc E' K)
      (t δ : Fin q × Fin m → OE E'), 0 < ε → Kf a₂ ε K' ≤ K → K ≤ b → FiniteDimensional ℚ_[l] E' →
      𝔍 i ≤ RingHom.ker x → (∀ o, x (C o) = mkT E' K (incO hE o)) → (∀ z, IsUnit (t z)) →
      (∃ o : OE E', mkT E' K o = x (rename Sum.inl g) ∧ ‖(l : Ql l)‖ ^ a₂ ≤ ‖(o : Ql l)‖) →
      (∀ z, x (X (Sum.inr (Sum.inl z))) = mkT E' K (δ z)) →
      (∀ z : Fin q × Fin m, x (X (Sum.inr (Sum.inr z))) = mkT E' K (∏ a ∈ TameTaylorWilesSystems.firstS m (z.2.val + 1), t (z.1, a))) →
      (∀ a, (Y.inj a).1.1 ∈ Cw → HasRepresentativeNear (ε' ε) (x (X (Sum.inl a))) (θ' (Y.inj a))) → (∀ z, ‖(δ z : Ql l) - 1‖ ≤ ε' ε) →
      (∀ z : Fin q × Fin m, ‖((elementarySymmetricValue (fun a => t (z.1, a)) (z.2.val + 1) : OE E') : Ql l) - θ' (Y.sph z)‖ ≤ ε' ε) →
      ∃ ρ : G → Matrix (Fin m) (Fin m) (Trc E' K'),
        TorsionRepOfLevel L T R' 𝒯 Q ε (fun z => mkT E' K' (t z)) (fun z => mkT E' K' (δ z)) ρ ∧
        ∀ a P φ, (Y.inj a).1.1 ∈ Cw → TameTaylorWilesSystems.Ov (Y.inj a).1.1 P → IsFrob L P φ →
          Cmn (((-1) ^ ((Y.inj a).2.val + 1) * (Ideal.absNorm (Y.inj a).1.1.asIdeal : Trc E' K) ^
            (((Y.inj a).2.val + 1) * (Y.inj a).2.val / 2)) * x (X (Sum.inl a)))
            ((ρ φ⁻¹).charpoly.coeff (m - ((Y.inj a).2.val + 1)))
def DegreeShiftingAllWeights (ι : Ql l ≃+* ℂ) (J : LvJ L m) (S : Finset (Pl L)) (E₀ : Fld) (box : ℕ → TorsionLocalCondition l (Fin m))
    (R' : Rep m (Ol l)) (δ₀ : ℝ) (ε' : ℝ → ℝ) : Prop :=
  ∀ (M : Fld) (u : ℕ) (h : Fin u → G), FiniteDimensional ℚ M → GalOver (kp L) M → L ≤ M →
  (∀ g ∈ Gal M, ∀ i j, ‖((gen R' g).val - 1) i j‖ < 1) → (∀ i, h i ∈ CyclotomicTowerGroup l L) →
  ∃ (E₂ : Cf l) (h' : Fin u → G) (Kn : ℕ → Fld) (K0 : Fld) (c₀ : ℕ), FiniteDimensional ℚ_[l] E₂ ∧ FiniteDimensional ℚ K0 ∧
    (∀ i, h' i ∈ CyclotomicTowerGroup l L ∧ (h i)⁻¹ * h' i ∈ Gal M) ∧ (∀ n, FiniteDimensional ℚ (Kn n)) ∧
    (∀ n, ∀ g ∈ Gal L, ∀ g' ∈ Gal L, g * g' * g⁻¹ * g'⁻¹ ∈ Gal (Kn n)) ∧
  ∀ c ≥ c₀, ∀ E : Cf l, E₂ ≤ E → FiniteDimensional ℚ_[l] E → (∀ g ∈ Gal L, ∀ i j, (gen R' g).val i j ∈ OE E) →
  ∀ (θ' : IxS m S → OE E) (T : Finset (Ideal Zb)) (q : ℕ) (ιq : Fin q → Fin u) (dL : ℕ) (cc : Fin dL → Fin dL),
    (∀ x, IsHeckeEigenvalueOfRep R' x.1.1 (x.2.val + 1) (θ' x)) → (∀ w P, TameTaylorWilesSystems.Ov w P → (GreenbergWilesCohomology.Out (kp L) T P ↔ w ∉ S)) →
  ∀ (A : ℕ) (wt : (L →+* ℂ) → Fin m → ℤ) (V : Type) [AddCommGroup V] [Module ℂ V] (ρC : Representation ℂ (GLq L m) V)
    (d : ℕ) (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)),
    (∀ τ i, |wt τ i| ≤ A) → (∀ τ, Antitone (wt τ)) → AutomorphicCohomology.IsWt wt ρC → LatOf ι ρC W →
  ∃ (s N₁ : ℕ) (Kf : ℕ → ℝ → ℕ → ℕ) (𝓔 : Finset ℤ) (Γ : MvPolynomial (Option (Fin dL × Fin m)) ℤ),
    NonvanishingAtGenericRoots l cc 𝓔 Γ ∧ (∀ e ∈ 𝓔, e ≤ -2 * (A : ℤ) ∨ 2 * ((m : ℤ) + A) - 2 ≤ e) ∧
  ∀ (n b : ℕ) (Q : TaylorWilesPrimes q) (Y : TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J) (sphericalHeckeMultiset m S)), b ≤ n → Q.Ok l n (kp L) L T →
    (∀ i, Dec (Q.P i) ≤ Gal L ∧ (h' (ιq i))⁻¹ * Q.φ i ∈ Gal M ⊓ Gal (Kn n) ∧ δ₀ ≤ ‖(gen R' (Q.φ i)).val.charpoly.discr‖) →
    TwOf Y Q (placesOverSplitPrimes E₀ L) →
  ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → MiddleDegreeVanishing.SplitsCompletelyIn L ℓ → (∀ k, 0 < k → k ≤ m → ¬ l ^ (c + 1) ∣ ℓ ^ (2 * k) - 1) →
    (∀ P : Ideal Zb, P.IsMaximal → (ℓ : Zb) ∈ P → Dec P ≤ Gal K0) →
    ∀ (w : Fin dL → Pl L) (ix : Fin dL × Fin m → Y.I), Function.Injective w →
      (∀ v : Pl L, (ℓ : 𝓞 L) ∈ v.asIdeal ↔ v ∈ Set.range w) → (∀ k, w (cc k) = UnitaryLift.cP (w k)) →
      (∀ z, (Y.inj (ix z)).1.1 = w z.1 ∧ (Y.inj (ix z)).2 = z.2) →
    ∃ 𝔍 : Fin (s + 1) → Ideal Y.T₁, DegreeShiftingOneLevel W θ' T (box A) R' N₁ ε' Kf
      (heckeComparisonPlaces₂ l c E₀ L ∪ Set.range fun i => UnitaryLift.cP (Y.w i)) b Q Y
      (aeval (fun o : Option (Fin dL × Fin m) => o.elim (ℓ : MvPolynomial Y.I (OE E)) fun z => X (ix z)) Γ) 𝔍
end gl
namespace T
def DegreeShiftingLocalGlobalWeight : Prop := ∀ m : ℕ, 1 < m → ∃ lo hi : ℕ → ℤ, (∀ A, lo A ≤ hi A) ∧ ∀ (l : ℕ) [Fact l.Prime],
  ∃ rad : ℕ → ℝ → ℝ → ℝ, (∀ a δ₀ ε, 0 < δ₀ → 0 < ε → 0 < rad a δ₀ ε) ∧
  ∀ (L : Fld) [NumberField L] [IsCMField L] (ι : Ql l ≃+* ℂ) (J : LvJ L m) (S : Finset (Pl L)) (E₀ : Fld)
    (R' : Rep m (Ol l)) (a : ℕ) (δ₀ : ℝ), AdmissibleFieldData l m L E₀ S → (∀ z : Qb, z ^ l = 1 → z ∈ L) → IsHyperspecialOutsideLevel l J S →
    (∀ w ∈ UnitaryTraceFormula.ovP L l, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin m)) → IsPrincipalCongruenceLevel l J → IsRep (Gal L) R' →
    (∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → Unram L P R') → CyclotomicGramBound L a R' → 0 < δ₀ →
    DegreeShiftingAllWeights ι J S E₀ (fun A => torBox l m (lo A) (hi A)) R' δ₀ (rad a δ₀)
end T
end ChangeOfWeight
