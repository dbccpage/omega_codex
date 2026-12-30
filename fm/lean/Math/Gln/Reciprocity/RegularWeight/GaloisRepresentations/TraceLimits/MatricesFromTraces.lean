import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.GaloisStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.CosetSums.TranslatesAndDiamonds
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryEndoscopy.DefiniteKappaSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
section
open MvPolynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
def Cg (p : ℕ) [Fact p.Prime] (K : ℕ) (x y : Ql p) : Prop := ‖x - y‖ ≤ ‖(p : Ql p)‖ ^ K
def ClosureOfFinitelyManyPoints : Prop := ∀ (p : ℕ) [Fact p.Prime] (E E' E'' : Cf p) (hE : E ≤ E') (K : ℕ) (I J : Type) [Fintype J] (H : Subgroup G)
  (b : J → I → Ol p) (f : J → G → Ol p) (D : Set G) (v : G → I) (x : MvPolynomial I (OE E) →+* FramedDeformation.Trc E' K),
  FiniteDimensional ℚ_[p] E → FiniteDimensional ℚ_[p] E'' → (∀ j i, (b j i : Ql p) ∈ E'') →
  (∀ j, ContinuousOn (fun g => (f j g : Ql p)) H) → D ⊆ H → (H : Set G) ⊆ closure D → (∀ j, ∀ d ∈ D, f j d = b j (v d)) →
  (∀ o, x (C o) = NormFunctor.mkT E' K (NormFunctor.incO hE o)) →
  (∀ Q : MvPolynomial I (OE E), (∀ j, eval₂ (integersInclusion E) (b j) Q = 0) → x Q = 0) →
  ∃ τ : G → FramedDeformation.Trc E' K, (∀ d ∈ D, τ d = x (X (v d))) ∧
    (∃ N : ℕ, ∀ g ∈ H, ∀ g' ∈ H, (∀ j, Cg p N (f j g) (f j g')) → τ g = τ g') ∧
    ∀ Q : MvPolynomial (H ⊕ I) (OE E), (∀ j, eval₂ (integersInclusion E) (Sum.elim (fun g : H => f j g) (b j)) Q = 0) →
      eval₂ (x.comp C) (Sum.elim (fun g : H => τ g) fun i => x (X i)) Q = 0
def TrM {p : ℕ} [Fact p.Prime] {H : Type} [Group H] {m : ℕ} {E E' : Cf p} (R' : H →* Matrix (Fin m) (Fin m) (OE E))
    (K M : ℕ) (a : H → OE E') : Prop :=
  (∀ x y, Cg p K (a (x * y)) (a (y * x))) ∧ Cg p K (a 1) m ∧
  (∀ x y : Fin (m ^ 2 + 1) → H, Cg p K (Matrix.of fun i j => (a (x i * y j) : Ql p)).det 0) ∧
  ∀ g, Cg p M (a g) (((R' g).trace : OE E) : Ql p)
def GramDetValuationLe {p : ℕ} [Fact p.Prime] {H : Type} [Group H] {m : ℕ} {E : Cf p} (R' : H →* Matrix (Fin m) (Fin m) (OE E)) (a : ℕ)
    (g : Fin m × Fin m → H) : Prop :=
  ‖(p : Ql p)‖ ^ a ≤ ‖(Matrix.of fun k l => (((R' (g k * g l)).trace : OE E) : Ql p)).det‖
def DefMat : Prop := ∀ (p : ℕ) [Fact p.Prime] (m a₀ : ℕ), 0 < m → ∃ e : ℕ, ∀ (H : Type) [Group H] (E : Cf p)
  (R' : H →* Matrix (Fin m) (Fin m) (OE E)) (g₀ : Fin m × Fin m → H), GramDetValuationLe R' a₀ g₀ →
  ∀ (E' : Cf p), E ≤ E' → ∀ (K M : ℕ) (a : H → OE E'), e ≤ M → M ≤ K → TrM R' K M a →
    ∃ ρ : H →* Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' (K - e)), (∀ g, (ρ g).trace = NormFunctor.mkT E' (K - e) (a g)) ∧
      (∀ g i i', ∃ o : OE E', NormFunctor.mkT E' (K - e) o = ρ g i i' ∧ Cg p (M - e) o ((R' g i i' : OE E) : Ql p)) ∧
      ∀ g g', (∀ h, Cg p K (a (g * h)) (a (g' * h))) → ρ g = ρ g'
def IdN {p : ℕ} [Fact p.Prime] {H : Type} [Group H] {E' : Cf p} (N K : ℕ) (t : H → OE E') : Prop :=
  ∀ Q : MvPolynomial H ℤ, (∀ (L : Type) [Field L] [CharZero L] (ρ : H →* Matrix (Fin N) (Fin N) L),
    eval (fun g => (ρ g).trace) (Q.map (Int.castRingHom L)) = 0) →
    Cg p K (eval (fun g => (t g : Ql p)) (Q.map (Int.castRingHom (Ql p)))) 0
def sQ {p : ℕ} [Fact p.Prime] {H : Type} [Group H] (s : H →* ℤ_[p]ˣ) (g : H) : Ql p :=
  algebraMap ℚ_[p] (Ql p) (((s g : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])
def SepLim : Prop := ∀ (p : ℕ) [Fact p.Prime] (m a₀ : ℕ), 0 < m → ∃ e : ℕ, ∀ (H : Type) [Group H] (c : ℕ) (E : Cf p)
  (s : H →* ℤ_[p]ˣ) (σ : H) (R' R₂ : H →* Matrix (Fin m) (Fin m) (OE E)) (g₁ g₂ : Fin m × Fin m → H),
  (∀ e : ℕ, 0 < e → s σ ^ e ≠ 1) → ¬ Cg p (c + 1) (sQ s σ) 1 → ¬ Cg p (c + 1) (sQ s (σ * σ)) 1 →
  (∀ k, s (g₁ k) = 1 ∧ s (g₂ k) = 1) → GramDetValuationLe R' a₀ g₁ → GramDetValuationLe R₂ a₀ g₂ →
  ∀ M K'' : ℕ, e ≤ M → ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ (E' : Cf p), E ≤ E' → ∀ t : ℕ → H → OE E',
    (∀ i ≤ 2 * m + 1, IdN (2 * m) K (t i)) →
    (∀ i ≤ 2 * m + 1, ∀ g, Cg p K ((1 - sQ s g) * ((t 0 g : Ql p) - t i g)) ((1 - sQ s g ^ i) * ((t 0 g : Ql p) - t 1 g))) →
    (∀ g, ¬ Cg p (c + 1) (sQ s g) 1 → ∃ α β : Ql p, Cg p M α (((R' g).trace : OE E) : Ql p) ∧
      Cg p M β (((R₂ g).trace : OE E) : Ql p) ∧ ∀ i ≤ 1, Cg p K (t i g) (β + sQ s g ^ i * α)) →
    ∃ a b : H → OE E', TrM R' K'' (M - e) a ∧ TrM R₂ K'' (M - e) b ∧
      (∀ i ≤ 2 * m + 1, ∀ g, Cg p K'' (t i g) ((b g : Ql p) + sQ s g ^ i * a g)) ∧
      ∀ g g', Cg p K (sQ s g) (sQ s g') → (∀ i ≤ 1, ∀ h, Cg p K (t i (g * h)) (t i (g' * h))) →
        Cg p K'' (a g) (a g') ∧ Cg p K'' (b g) (b g')
def NewtonPowerSumsCharpolyWithLoss : Prop := ∀ (A : Type) [CommRing A] (m : ℕ) (Y Z : Matrix (Fin m) (Fin m) A),
  (∀ k, 1 ≤ k → k ≤ m → (Y ^ k).trace = (Z ^ k).trace) → ∀ i, ((m.factorial : A) ^ m) * (Y.charpoly.coeff i - Z.charpoly.coeff i) = 0
end WeightedShifting
end
end
section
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
section defs
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
def KillP {E E' : Cf p} {K : ℕ} {ι : Type} (P : ι → Prop) (x : MvPolynomial ι (OE E) →+* FramedDeformation.Trc E' K)
    (I : Ideal (MvPolynomial ι (Ol p))) : Prop :=
  ∀ t : MvPolynomial ι (OE E), (∀ v ∈ t.vars, P v) → t.map (integersInclusion E) ∈ I → x t = 0
def SpV (E₀ : Fld) {n : ℕ} {S : Finset (Pl F)} (v : IxG n S) : Prop := UnitarySimilitudeShimura.SplitE E₀ v.1.1
def truncationReduction₂ (E' : Cf p) {K' K : ℕ} (h : K' ≤ K) : FramedDeformation.Trc E' K →+* FramedDeformation.Trc E' K' :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ h))
structure IsCyc (F : Fld) [NumberField F] (χ : G →* ℤ_[p]ˣ) : Prop where
  inf : ∀ g ∈ FramedDeformation.CyclotomicTowerGroup p F, χ g = 1
  frob : ∀ (w : Pl F) (P : Ideal Zb) (φ : G), (p : 𝓞 F) ∉ w.asIdeal → TameTaylorWilesSystems.Ov w P → IsFrob F P φ →
    ((χ φ⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = (Ideal.absNorm w.asIdeal : ℕ)
  unr : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∀ h ∈ Ine P, χ h = 1
  cx : ∀ c : G, AutomorphicRepresentationsGL.IsCx c → ∀ g, χ (c * g * c) = χ g
  lc : ∀ K : ℕ, ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ g ∈ Gal M, Cg p K (sQ χ g) 1
def RepGramDetValuationLe (F : Fld) {m : ℕ} (R' : Rep m (Ol p)) (a : ℕ) (g : Fin m × Fin m → G) : Prop := (∀ k, g k ∈ FramedDeformation.CyclotomicTowerGroup p F) ∧
  ‖(p : Ql p)‖ ^ a ≤ ‖(Matrix.of fun k l => (AutomorphyLiftingStatement.gen R' (g k * g l)).val.trace).det‖
def xv {m K : ℕ} {S : Finset (Pl F)} {E E' : Cf p} (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (w : Pl F) (b : Bool)
    (i : ℕ) : FramedDeformation.Trc E' K :=
  if i = 0 then 1 else if h : w ∉ S ∧ cP w ≠ w ∧ i ≤ m then x (X (⟨w, h.1, h.2.1⟩, ⟨i, by omega⟩, b)) else 0
def companionMatrix₂ {A : Type} [CommRing A] (m : ℕ) (P : Polynomial A) : Matrix (Fin m) (Fin m) A :=
  Matrix.of fun i j => if (j : ℕ) + 1 = m then -P.coeff i else if (i : ℕ) = j + 1 then 1 else 0
def HeckeValuesNearTrace {m K : ℕ} {S : Finset (Pl F)} {E E' : Cf p} (E₀ : Fld) (c M : ℕ) (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K)
    (b : Bool) (R : Rep m (Ol p)) : Prop :=
  ∀ w ∈ ComparisonPlaces₃ p c E₀ S, ∀ (P : Ideal Zb) (φ : G), TameTaylorWilesSystems.Ov w P → IsFrob F P φ →
    ∃ o : OE E', NormFunctor.mkT E' K o = xv x (if b then w else cP w) b 1 ∧ Cg p M o (AutomorphyLiftingStatement.gen R φ⁻¹).val.trace
def RepCongruentModPrimePow (F : Fld) {m K : ℕ} {E' : Cf p} (M : ℕ) (ρ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (R : Rep m (Ol p)) : Prop :=
  ∀ g ∈ Gal F, ∀ i i', ∃ o : OE E', NormFunctor.mkT E' K o = ρ g i i' ∧ Cg p M o ((AutomorphyLiftingStatement.gen R g).val i i')
structure Trip (F : Fld) {m K : ℕ} {E' : Cf p} (χ : G →* ℤ_[p]ˣ) (ρ ρ₂ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K))
    (κ : G → (FramedDeformation.Trc E' K)ˣ) : Prop where
  h1 : IsHom (Gal F) ρ ∧ ρ 1 = 1 ∧ LocalLiftingRing.Sm (Gal F) ρ
  h2 : IsHom (Gal F) ρ₂ ∧ ρ₂ 1 = 1 ∧ LocalLiftingRing.Sm (Gal F) ρ₂
  hk : ∀ g, ∃ o : OE E', (κ g : FramedDeformation.Trc E' K) = NormFunctor.mkT E' K o ∧ (o : Ql p) = sQ χ g
def TrId (E₀ : Fld) (S : Finset (Pl F)) {m K : ℕ} {E' : Cf p} (a b : Pl F → FramedDeformation.Trc E' K)
    (ρ ρ₂ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (κ : G → (FramedDeformation.Trc E' K)ˣ) (j : ℤ) : Prop :=
  ∀ (w : Pl F) (P : Ideal Zb) (φ : G), w ∉ S → UnitarySimilitudeShimura.SplitE E₀ w → TameTaylorWilesSystems.Ov w P → IsFrob F P φ →
    a w * (κ φ⁻¹ ^ ((m : ℤ) + j) : (FramedDeformation.Trc E' K)ˣ) + b w * (κ φ⁻¹ ^ (-j) : (FramedDeformation.Trc E' K)ˣ) =
      (ρ φ⁻¹).trace * (κ φ⁻¹ ^ ((m : ℤ) + j) : (FramedDeformation.Trc E' K)ˣ) + (ρ₂ φ⁻¹).trace * (κ φ⁻¹ ^ (-j) : (FramedDeformation.Trc E' K)ˣ)
def TwistedPairSpanContainsPrimePow (F : Fld) {m K : ℕ} {E' : Cf p} (a : ℕ) (ρ ρ₂ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (κ : G → (FramedDeformation.Trc E' K)ˣ)
    (j : ℤ) : Prop := ∀ X Y : Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K), ∃ y : G →₀ FramedDeformation.Trc E' K, (∀ h ∈ y.support, h ∈ Gal F) ∧
  (y.sum fun h b => (b * (κ h ^ ((m : ℤ) + j) : (FramedDeformation.Trc E' K)ˣ)) • ρ h) = ((p : FramedDeformation.Trc E' K) ^ a) • X ∧
  (y.sum fun h b => (b * (κ h ^ (-j) : (FramedDeformation.Trc E' K)ˣ)) • ρ₂ h) = ((p : FramedDeformation.Trc E' K) ^ a) • Y
def OkS (p : ℕ) (S : Finset (Pl F)) : Prop := (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) ∧ UnitaryTraceFormula.ovP F p ⊆ S
def IsIntegersAlgebraMap {E E' : Cf p} (hE : E ≤ E') {K : ℕ} {ι : Type} (x : MvPolynomial ι (OE E) →+* FramedDeformation.Trc E' K) : Prop :=
  ∀ o, x (C o) = NormFunctor.mkT E' K (NormFunctor.incO hE o)
def GenericElementValuationLe {m K : ℕ} {S : Finset (Pl F)} {E E' : Cf p} (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (ℓ : ℕ) (j₀ : ℤ)
    (cg : ℕ) : Prop := ∀ j : ℤ, j₀ - m ≤ j → j ≤ j₀ + 2 * m + 1 →
  ∃ g : MvPolynomial (IxG m S) (OE E), g.map (integersInclusion E) = siegelSatake p m S j (gen p (2 * m) S ℓ) ∧
    ∃ o : OE E', NormFunctor.mkT E' K o = x g ∧ ‖(p : Ql p)‖ ^ cg ≤ ‖(o : Ql p)‖
abbrev UltraproductAlgebraicClosure (p : ℕ) [Fact p.Prime] (U : Ultrafilter ℕ) [(ultrafilterNullIdeal p U).IsPrime] : Type :=
  AlgebraicClosure (FractionRing ((ℕ → Ol p) ⧸ ultrafilterNullIdeal p U))
def ultraproductClass (U : Ultrafilter ℕ) [(ultrafilterNullIdeal p U).IsPrime] (f : ℕ → Ol p) : UltraproductAlgebraicClosure p U :=
  algebraMap (FractionRing ((ℕ → Ol p) ⧸ ultrafilterNullIdeal p U)) _
    (algebraMap ((ℕ → Ol p) ⧸ ultrafilterNullIdeal p U) (FractionRing ((ℕ → Ol p) ⧸ ultrafilterNullIdeal p U)) (Ideal.Quotient.mk (ultrafilterNullIdeal p U) f))
end defs
def CycEx : Prop := ∀ (F : Fld) [NumberField F] (p : ℕ) [Fact p.Prime], ∃ χ : G →* ℤ_[p]ˣ, IsCyc F χ
def FrobAp : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (E₀ M : Fld) (S : Finset (Pl F)) (g : G), UnitarySimilitudeShimura.Base F E₀ →
  FiniteDimensional ℚ M → g ∈ Gal F → ∃ (w : Pl F) (P : Ideal Zb) (φ : G), w ∉ S ∧ cP w ∉ S ∧ cP w ≠ w ∧ UnitarySimilitudeShimura.SplitE E₀ w ∧
    UnitarySimilitudeShimura.SplitE E₀ (cP w) ∧ TameTaylorWilesSystems.Ov w P ∧ IsFrob F P φ ∧ φ * g ∈ Gal M
def FinOne : Prop := ∀ (m : ℕ) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld)
  (S : Finset (Pl F)) (E E' : Cf p) (hE : E ≤ E') (K : ℕ) (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (J : Type) [Fintype J]
  (Y : J → GPt p ι E₀ (2 * m) S) (j : ℤ), 0 < m → UnitarySimilitudeShimura.Base F E₀ → FiniteDimensional ℚ_[p] E → OkS p S → IsIntegersAlgebraMap hE x →
  KillP (SpV E₀) x ((galoisPointVanishingIdeal p ι Y).map (siegelSatake p m S j)) →
  ∃ τ : Gal F → OE E', IdN (2 * m) K τ ∧
    (∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ g g' : Gal F, ((g⁻¹ * g' : Gal F) : G) ∈ Gal M → Cg p K (τ g) (τ g')) ∧
    (∀ y : Gal F →₀ ℤ_[p], (∀ i, (y.sum fun g a => a • (AutomorphyLiftingStatement.gen (Y i).r g).val.trace) = 0) →
      Cg p K (y.sum fun g a => a • (τ g : Ql p)) 0) ∧
    ∀ (w : Pl F) (P : Ideal Zb) (φ : Gal F) (u : (FramedDeformation.Trc E' K)ˣ) (k : ℕ), w ∉ S → UnitarySimilitudeShimura.SplitE E₀ w → TameTaylorWilesSystems.Ov w P → IsFrob F P φ →
      (u : FramedDeformation.Trc E' K) = (Ideal.absNorm w.asIdeal : ℕ) → NormFunctor.mkT E' K (τ (φ⁻¹ ^ k)) =
        (u ^ ((k : ℤ) * ((m : ℤ) + j)) : (FramedDeformation.Trc E' K)ˣ) * (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x w true)) ^ k).trace +
        (u ^ (-((k : ℤ) * j)) : (FramedDeformation.Trc E' K)ˣ) * (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x (cP w) false)) ^ k).trace
def LGp : Prop := ∀ (p : ℕ) [Fact p.Prime] (m a₀ : ℕ), 0 < m → ∃ e : ℕ, ∀ (F : Fld) [NumberField F] [IsCMField F]
  (ι : Ql p ≃+* ℂ) (E₀ : Fld) (E : Cf p) (R' R₂ : Rep m (Ol p)) (g₁ g₂ : Fin m × Fin m → G) (χ : G →* ℤ_[p]ˣ) (c : ℕ) (j₀ : ℤ),
  UnitarySimilitudeShimura.Base F E₀ → IsLargePrimeExponent F p c 2 → FiniteDimensional ℚ_[p] E → IsCyc F χ → IsRep (Gal F) R' → IsRep (Gal F) R₂ →
  (∀ g ∈ Gal F, ∀ i i', (AutomorphyLiftingStatement.gen R' g).val i i' ∈ OE E ∧ (AutomorphyLiftingStatement.gen R₂ g).val i i' ∈ OE E) → RepGramDetValuationLe F R' a₀ g₁ → RepGramDetValuationLe F R₂ a₀ g₂ →
  ∀ M K' : ℕ, e ≤ M → ∃ K₀ : ℕ, ∀ (K : ℕ) (hK : K' ≤ K), K₀ ≤ K → ∀ (S : Finset (Pl F)) (E' : Cf p) (hE : E ≤ E')
    (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (J : ℤ → Type) (_ : ∀ j, Fintype (J j))
    (Xf : ∀ j, J j → GPt p ι E₀ (2 * m) S), OkS p S → IsIntegersAlgebraMap hE x → (∀ j i, UnrOff S (Xf j i).r) →
    (∀ j, j₀ ≤ j → j ≤ j₀ + 2 * m + 1 → KillP (SpV E₀) x ((galoisPointVanishingIdeal p ι (Xf j)).map (siegelSatake p m S j))) →
    HeckeValuesNearTrace E₀ c M x true R' → HeckeValuesNearTrace E₀ c M x false R₂ →
    ∃ (ρ ρ₂ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K')) (κ : G → (FramedDeformation.Trc E' K')ˣ), Trip F χ ρ ρ₂ κ ∧
      (∀ j, TrId E₀ S (fun w => truncationReduction₂ E' hK (xv x w true 1)) (fun w => truncationReduction₂ E' hK (xv x (cP w) false 1)) ρ ρ₂ κ j) ∧
      (∀ (w : Pl F) (P : Ideal Zb), w ∉ S → TameTaylorWilesSystems.Ov w P → ∀ g ∈ Ine P ⊓ Gal F, ρ g = 1 ∧ ρ₂ g = 1) ∧
      RepCongruentModPrimePow F (M - e) ρ R' ∧ RepCongruentModPrimePow F (M - e) ρ₂ R₂ ∧
      ∀ w ∈ ComparisonPlaces₃ p c E₀ S, ∀ (P : Ideal Zb) (φ : G), TameTaylorWilesSystems.Ov w P → IsFrob F P φ →
        ((ρ φ⁻¹).trace = truncationReduction₂ E' hK (xv x w true 1) ∧ (ρ₂ φ⁻¹).trace = truncationReduction₂ E' hK (xv x (cP w) false 1)) ∧
        ((∀ k : ℕ, 0 < k → k ≤ m → ¬ p ^ (c + m + 1) ∣ Ideal.absNorm w.asIdeal ^ (2 * k) - 1) →
          (ρ φ⁻¹).charpoly = (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x w true)).map (truncationReduction₂ E' hK) ∧
          (ρ₂ φ⁻¹).charpoly = (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x (cP w) false)).map (truncationReduction₂ E' hK))
def LocalGlobalPointOfInputs : Prop := FrobAp → FinOne → SepLim → DefMat → NewtonPowerSumsCharpolyWithLoss → LGp
def LiftingTheExponentResidueCard : Prop := ∀ (F : Fld) [NumberField F] (p c m k : ℕ) (w : Pl F), p.Prime → (∀ z : Qb, z ^ p = 1 → z ∈ F) →
  (p : 𝓞 F) ∉ w.asIdeal → ¬ p ^ (c + 1) ∣ Ideal.absNorm w.asIdeal ^ 2 - 1 → 0 < k → k ≤ m →
  ¬ p ^ (c + m + 1) ∣ Ideal.absNorm w.asIdeal ^ (2 * k) - 1
def LGb : Prop := ∀ (m : ℕ) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld)
  (C : FramedDeformation.LocalRepCondition p (2 * m)) (χ : G →* ℤ_[p]ˣ) (χ' : G → (Ol p)ˣ) (a : ℕ) (S : Finset (Pl F)) (K : ℕ) (E E' : Cf p) (hE : E ≤ E')
  (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (J : Type) [Fintype J] (Y : J → GPt p ι E₀ (2 * m) S) (j : ℤ)
  (ρ ρ₂ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (κ : G → (FramedDeformation.Trc E' K)ˣ) (P : Ideal Zb),
  0 < m → UnitarySimilitudeShimura.Base F E₀ → FiniteDimensional ℚ_[p] E → IsCyc F χ → (∀ g, ((χ' g : Ol p) : Ql p) = sQ χ g) → OkS p S → IsIntegersAlgebraMap hE x →
  (∀ i, C F P (Y i).r) → KillP (SpV E₀) x ((galoisPointVanishingIdeal p ι Y).map (siegelSatake p m S j)) → Trip F χ ρ ρ₂ κ →
  TrId E₀ S (fun w => xv x w true 1) (fun w => xv x (cP w) false 1) ρ ρ₂ κ j → TwistedPairSpanContainsPrimePow F a ρ ρ₂ κ j →
  twistedTorsionCondition C χ' (-((m : ℤ) + j)) F P E' (K - a) (fun g => (ρ g).map (truncationReduction₂ E' (Nat.sub_le K a)))
def LocalGlobalConditionOfInputs : Prop := FrobAp → FinOne → LGb
def PairSep : Prop := ∀ (m : ℕ) (F : Fld) (p : ℕ) [Fact p.Prime] (χ : G →* ℤ_[p]ˣ) (a K : ℕ) (E E' : Cf p) (R' R₂ : Rep m (Ol p))
  (ρ ρ₂ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (κ : G → (FramedDeformation.Trc E' K)ˣ) (j : ℤ), E ≤ E' → Trip F χ ρ ρ₂ κ →
  (∀ X Y : Matrix (Fin m) (Fin m) (OE E), ∃ y : G →₀ OE E, (∀ h ∈ y.support, h ∈ Gal F) ∧
    (y.sum fun h b => ((b : Ql p) * sQ χ h ^ ((m : ℤ) + j)) • (AutomorphyLiftingStatement.gen R' h).val) = ((p : Ql p) ^ a) • X.map ((↑) : OE E → Ql p) ∧
    (y.sum fun h b => ((b : Ql p) * sQ χ h ^ (-j)) • (AutomorphyLiftingStatement.gen R₂ h).val) = ((p : Ql p) ^ a) • Y.map ((↑) : OE E → Ql p)) →
  RepCongruentModPrimePow F (a + 1) ρ R' → RepCongruentModPrimePow F (a + 1) ρ₂ R₂ → TwistedPairSpanContainsPrimePow F a ρ ρ₂ κ j
def PairRes : Prop := ∀ (m : ℕ) (F : Fld) (p : ℕ) [Fact p.Prime] (χ : G →* ℤ_[p]ˣ) (a₀ a₂ K : ℕ) (E' : Cf p) (R' R₂ : Rep m (Ol p))
  (g₁ g₂ : Fin m × Fin m → G) (ρ ρ₂ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (κ : G → (FramedDeformation.Trc E' K)ˣ) (j : ℤ) (g : G),
  Trip F χ ρ ρ₂ κ → RepGramDetValuationLe F R' a₀ g₁ → RepGramDetValuationLe F R₂ a₀ g₂ → RepCongruentModPrimePow F (a₀ + 1) ρ R' → RepCongruentModPrimePow F (a₀ + 1) ρ₂ R₂ → g ∈ Gal F →
  (∃ A B : Polynomial (FramedDeformation.Trc E' K), A * (((κ g ^ ((m : ℤ) + j) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) • ρ g).charpoly +
    B * (((κ g ^ (-j) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) • ρ₂ g).charpoly = Polynomial.C ((p : FramedDeformation.Trc E' K) ^ a₂)) →
  TwistedPairSpanContainsPrimePow F (a₀ + a₂) ρ ρ₂ κ j
def TrEq : Prop := ∀ (m : ℕ) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (E₀ : Fld) (a₀ c K : ℕ)
  (S : Finset (Pl F)) (E' : Cf p) (R' : Rep m (Ol p)) (g₁ : Fin m × Fin m → G) (ρ ρ' : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)),
  UnitarySimilitudeShimura.Base F E₀ → IsLargePrimeExponent F p c 2 → IsRep (Gal F) R' → RepGramDetValuationLe F R' a₀ g₁ → IsHom (Gal F) ρ → ρ 1 = 1 → LocalLiftingRing.Sm (Gal F) ρ →
  IsHom (Gal F) ρ' → ρ' 1 = 1 → LocalLiftingRing.Sm (Gal F) ρ' → RepCongruentModPrimePow F (a₀ + 1) ρ R' →
  (∀ w ∈ ComparisonPlaces₃ p c E₀ S, ∀ (P : Ideal Zb) (φ : G), TameTaylorWilesSystems.Ov w P → IsFrob F P φ → (ρ φ⁻¹).trace = (ρ' φ⁻¹).trace) →
  ∀ g ∈ Gal F, truncationReduction₂ E' (Nat.sub_le K a₀) (ρ g).trace = truncationReduction₂ E' (Nat.sub_le K a₀) (ρ' g).trace
def TrEqOf : Prop := FrobAp → CycEx → TrEq
def LeviLim : Prop := ∀ (a b : ℕ) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld)
  (c : ℕ) (j₀ : ℤ) (S : ℕ → Finset (Pl F)) (U : Ultrafilter ℕ) [(ultrafilterNullIdeal p U).IsPrime] (E : Cf p) (E' : ℕ → Cf p) (hE : ∀ n, E ≤ E' n)
  (Kn k : ℕ → ℕ) (x : ∀ n, MvPolynomial (IxG (a + b) (S n)) (OE E) →+* FramedDeformation.Trc (E' n) (Kn n)) (J₁ J₂ : ℕ → ℤ → Type)
  (_ : ∀ n j, Fintype (J₁ n j)) (_ : ∀ n j, Fintype (J₂ n j)) (X₁ : ∀ n j, J₁ n j → GPt p ι E₀ (2 * a) (S n))
  (X₂ : ∀ n j, J₂ n j → GPt p ι E₀ (2 * b) (S n)), 0 < a → 0 < b → UnitarySimilitudeShimura.Base F E₀ → IsLargePrimeExponent F p c 1 → FiniteDimensional ℚ_[p] E →
  (∀ n, OkS p (S n)) → (U : Filter ℕ) ≤ Filter.cofinite → Filter.Tendsto Kn (U : Filter ℕ) Filter.atTop → (∀ n, IsIntegersAlgebraMap (hE n) (x n)) →
  (∀ᶠ n in (U : Filter ℕ), KillP (SpV E₀) (x n) (bdI j₀ (k n) (X₁ n) (X₂ n))) →
  ∃ (a' b' : ℕ) (A₁ : (ℕ → Gal F) →* Matrix (Fin a') (Fin a') (UltraproductAlgebraicClosure p U)) (A₂ : (ℕ → Gal F) →* Matrix (Fin b') (Fin b') (UltraproductAlgebraicClosure p U))
    (N : ℕ → Fld), a' ≤ a ∧ b' ≤ b ∧ AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep A₁ ∧ AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep A₂ ∧ (∀ n, FiniteDimensional ℚ (N n)) ∧
    (∀ δ : ℕ → Gal F, (∀ n, (δ n : G) ∈ Gal (N n)) → A₁ δ = 1 ∧ A₂ δ = 1) ∧
    ∀ (w : ℕ → Pl F) (P : ℕ → Ideal Zb) (φ : ℕ → Gal F) (o : ∀ n, OE (E' n)), (∀ n, w n ∈ ComparisonPlaces₃ p c E₀ (S n) ∧ TameTaylorWilesSystems.Ov (w n) (P n) ∧
      IsFrob F (P n) (φ n) ∧ NormFunctor.mkT (E' n) (Kn n) (o n) = xv (x n) (w n) true 1) →
      (A₁ φ⁻¹).trace + (A₂ φ⁻¹).trace = ultraproductClass U fun n => integersInclusion (E' n) (o n)
def LeviLimOf : Prop := FrobAp → CycEx → TaylorZ → UltraO → Div → MultisetEqOfPowerSumsEq → LeviLim
def BdF : Prop := ∀ (a b : ℕ) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld)
  (E : Cf p) (R' : Rep (a + b) (Ol p)) (g₁ : Fin (a + b) × Fin (a + b) → G) (a₀ c : ℕ) (j₀ : ℤ), 0 < a → 0 < b → UnitarySimilitudeShimura.Base F E₀ →
  IsLargePrimeExponent F p c 2 → FiniteDimensional ℚ_[p] E → IsRep (Gal F) R' → RepGramDetValuationLe F R' a₀ g₁ →
  ∃ K₀ : ℕ, ∀ (S : Finset (Pl F)) (K k : ℕ) (E' : Cf p) (hE : E ≤ E') (x : MvPolynomial (IxG (a + b) S) (OE E) →+* FramedDeformation.Trc E' K)
    (J₁ J₂ : ℤ → Type) (_ : ∀ j, Fintype (J₁ j)) (_ : ∀ j, Fintype (J₂ j)) (X₁ : ∀ j, J₁ j → GPt p ι E₀ (2 * a) S)
    (X₂ : ∀ j, J₂ j → GPt p ι E₀ (2 * b) S), K₀ ≤ K → OkS p S → IsIntegersAlgebraMap hE x → HeckeValuesNearTrace E₀ c (a₀ + 1) x true R' →
    ¬ KillP (SpV E₀) x (bdI j₀ k X₁ X₂)
def BdFOf : Prop := FrobAp → CycEx → UltraO → LeviLim → BdF
def FaceLevi : Prop := ∀ a b d B : ℕ, 0 < a → 0 < b → ∃ N : ℕ, ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
  (ι : Ql p ≃+* ℂ) (E₀ : Fld) (S : Finset (Pl F)) (m₀ : Pl F → ℕ), Fintype.card (AutomorphicRepresentationsGL.CP F) = d → UnitarySimilitudeShimura.Base F E₀ →
  UnitaryTraceFormula.IsLargeCMField F (2 * (a + b)) → OkS p S → (∀ v, m₀ (cP v) = m₀ v) → ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → MiddleDegreeVanishing.SplitsCompletelyIn F ℓ →
  ∀ (E E' : Cf p) (hE : E ≤ E') (K K' k q cg : ℕ) (hK : K' ≤ K) (j₀ : ℤ) (m' : Pl F → ℕ) (σ : Finset ℕ)
    (A : (hyperspecialAwayLevel p (a + b) S).Act (HeckeRingGLAwayS p (a + b) S)) (x : MvPolynomial (IxG (a + b) S) (OE E) →+* FramedDeformation.Trc E' K),
  (∀ w ∉ UnitaryTraceFormula.ovP F p, m' w = m₀ w) → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m' w) → IsSphG p A → q ≤ B →
  N * (K' + cg + 1) ≤ K → IsIntegersAlgebraMap hE x → GenericElementValuationLe x ℓ j₀ cg →
  KillP (SpV E₀) x (Module.annihilator (HeckeRingGLAwayS p (a + b) S)
    (HeckeCohomologyGL p A (cong (a + b) S m' ⊓ AutomorphicCohomology.standardParabolic F (a + b) (insert a (σ.image (a + ·)))) k q)) →
  ∃ (J₁ J₂ : ℤ → Type) (_ : ∀ j, Fintype (J₁ j)) (_ : ∀ j, Fintype (J₂ j)) (X₁ : ∀ j, J₁ j → GPt p ι E₀ (2 * a) S)
    (X₂ : ∀ j, J₂ j → GPt p ι E₀ (2 * b) S), KillP (SpV E₀) ((truncationReduction₂ E' hK).comp x) (bdI j₀ k X₁ X₂)
def FaceLeviOf : Prop := (∀ n, 0 < n → TGn n) → ParKillG → TwK → SphericalOperatorsAct → FaceLevi
def BdEx : Prop := ∀ (m : ℕ) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (E₀ : Fld) (E : Cf p)
  (R' : Rep m (Ol p)) (g₁ : Fin m × Fin m → G) (a₀ c cg B : ℕ) (j₀ : ℤ), UnitarySimilitudeShimura.Base F E₀ → UnitaryTraceFormula.IsLargeCMField F (2 * m) → IsLargePrimeExponent F p c 2 →
  FiniteDimensional ℚ_[p] E → IsRep (Gal F) R' → RepGramDetValuationLe F R' a₀ g₁ →
  ∃ K₁ : ℕ, ∀ (S : Finset (Pl F)) (m₀ : Pl F → ℕ), OkS p S → (∀ v, m₀ (cP v) = m₀ v) →
  ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → MiddleDegreeVanishing.SplitsCompletelyIn F ℓ → ∀ (K k q : ℕ) (E' : Cf p) (hE : E ≤ E') (m' : Pl F → ℕ)
    (σ : Finset ℕ) (A : (hyperspecialAwayLevel p m S).Act (HeckeRingGLAwayS p m S)) (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K), K₁ ≤ K →
    (∀ w ∉ UnitaryTraceFormula.ovP F p, m' w = m₀ w) → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m' w) → IsSphG p A → σ.Nonempty →
    (∀ j ∈ σ, 0 < j ∧ j < m) → q ≤ B → IsIntegersAlgebraMap hE x → GenericElementValuationLe x ℓ j₀ cg → HeckeValuesNearTrace E₀ c (a₀ + 1) x true R' →
    ¬ KillP (SpV E₀) x (Module.annihilator (HeckeRingGLAwayS p m S) (HeckeCohomologyGL p A (cong m S m' ⊓ AutomorphicCohomology.standardParabolic F m σ) k q))
def BdExOf : Prop := FaceLevi → BdF → BdEx
end WeightedShifting
end
end
section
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
namespace BlockTraceLimitStatements
def IdZ {K Γ : Type} [Field K] [Group Γ] (N : ℕ) (T : Γ → K) : Prop :=
  ∀ Q : MvPolynomial Γ ℤ, (∀ (L : Type) [Field L] [CharZero L] (ρ : Γ →* Matrix (Fin N) (Fin N) L),
    MvPolynomial.eval (fun g => (ρ g).trace) (Q.map (Int.castRingHom L)) = 0) →
    MvPolynomial.eval T (Q.map (Int.castRingHom K)) = 0
def IsTwistedTraceBlockData {K Γ : Type} [Field K] [Group Γ] (m : ℕ) (s : Γ →* Kˣ) (t : ℕ → Γ → K) (D Φ : Set Γ) (Yp : Γ → K) : Prop :=
  (∀ i ≤ 2 * m + 1, IdZ (2 * m) (t i)) ∧
  (∀ i ≤ 2 * m + 1, ∀ g, (1 - (s g : K)) * (t 0 g - t i g) = (1 - (s g : K) ^ i) * (t 0 g - t 1 g)) ∧
  (∀ i ≤ 2 * m + 1, ∀ g, ∀ δ ∈ D, t i (g * δ) = t i g) ∧
  (∀ g ∈ Φ, (s g : K) ≠ 1 ∧ ∃ Ym : K, ∀ i ≤ 1, t i g = Ym + (s g : K) ^ i * Yp g) ∧
  ∃ (g₀ : Γ) (u v : Multiset K), u.card = m ∧ v.card = m ∧ 0 ∉ u ∧ 0 ∉ v ∧ (∀ k : ℕ, 0 < k → (s g₀ : K) ^ k ≠ 1) ∧
    ∀ k : ℕ, 0 < k → ∀ i ≤ 1, t i (g₀ ^ k) = (v.map (· ^ k)).sum + (s g₀ : K) ^ (i * k) * (u.map (· ^ k)).sum
def TrTriv : Prop := ∀ (K Γ : Type) [Field K] [IsAlgClosed K] [CharZero K] [Group Γ] (N : ℕ)
  (ρ : Γ →* Matrix (Fin N) (Fin N) K) (δ : Γ), AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep ρ → (∀ g, (ρ (g * δ)).trace = (ρ g).trace) → ρ δ = 1
def TrPow : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (n : ℕ) (M : Matrix (Fin n) (Fin n) K), ∃ u : Multiset K,
  u.card = n ∧ (IsUnit M → 0 ∉ u) ∧ ∀ k : ℕ, 0 < k → (M ^ k).trace = (u.map (· ^ k)).sum
def BlkAlg : Prop := TaylorZ → Div → MultisetEqOfPowerSumsEq → TrTriv → TrPow → ∀ (K Γ : Type) [Field K] [IsAlgClosed K] [CharZero K] [Group Γ]
  (m : ℕ) (s : Γ →* Kˣ) (t : ℕ → Γ → K) (D Φ : Set Γ) (Yp : Γ → K), IsTwistedTraceBlockData m s t D Φ Yp →
  ∃ (m' : ℕ) (A : Γ →* Matrix (Fin m') (Fin m') K), m' ≤ m ∧ AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep A ∧ (∀ δ ∈ D, A δ = 1) ∧ ∀ g ∈ Φ, (A g).trace = Yp g
def GaloisSequences {F : Fld} (N : ℕ → Fld) : Set (ℕ → Gal F) := {δ | ∀ n, ((δ n : Gal F) : G) ∈ Gal (N n)}
def InverseFrobeniusSequences {F : Fld} [NumberField F] [IsCMField F] (p c : ℕ) (E₀ : Fld) (S : ℕ → Finset (Pl F)) : Set (ℕ → Gal F) :=
  {g | ∃ (w : ℕ → Pl F) (P : ℕ → Ideal Zb) (φ : ℕ → Gal F),
    (∀ n, w n ∈ ComparisonPlaces₃ p c E₀ (S n) ∧ TameTaylorWilesSystems.Ov (w n) (P n) ∧ IsFrob F (P n) (φ n)) ∧ g = φ⁻¹}
def LimTr : Prop := FrobAp → CycEx → UltraO → ∀ (a b : ℕ) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
  (ι : Ql p ≃+* ℂ) (E₀ : Fld) (c : ℕ) (j₀ : ℤ) (S : ℕ → Finset (Pl F)) (U : Ultrafilter ℕ) [(ultrafilterNullIdeal p U).IsPrime] (E : Cf p)
  (E' : ℕ → Cf p) (hE : ∀ n, E ≤ E' n) (Kn k : ℕ → ℕ) (x : ∀ n, MvPolynomial (IxG (a + b) (S n)) (OE E) →+* FramedDeformation.Trc (E' n) (Kn n))
  (J₁ J₂ : ℕ → ℤ → Type) (_ : ∀ n j, Fintype (J₁ n j)) (_ : ∀ n j, Fintype (J₂ n j)) (X₁ : ∀ n j, J₁ n j → GPt p ι E₀ (2 * a) (S n))
  (X₂ : ∀ n j, J₂ n j → GPt p ι E₀ (2 * b) (S n)), 0 < a → 0 < b → UnitarySimilitudeShimura.Base F E₀ → IsLargePrimeExponent F p c 1 → FiniteDimensional ℚ_[p] E →
  (∀ n, OkS p (S n)) → (U : Filter ℕ) ≤ Filter.cofinite → Filter.Tendsto Kn (U : Filter ℕ) Filter.atTop → (∀ n, IsIntegersAlgebraMap (hE n) (x n)) →
  (∀ᶠ n in (U : Filter ℕ), KillP (SpV E₀) (x n) (bdI j₀ (k n) (X₁ n) (X₂ n))) →
  CharZero (UltraproductAlgebraicClosure p U) ∧ ∃ (s : (ℕ → Gal F) →* (UltraproductAlgebraicClosure p U)ˣ) (N : ℕ → Fld) (t₁ t₂ : ℕ → (ℕ → Gal F) → UltraproductAlgebraicClosure p U)
    (Yp₁ Yp₂ : (ℕ → Gal F) → UltraproductAlgebraicClosure p U), (∀ n, FiniteDimensional ℚ (N n)) ∧
    IsTwistedTraceBlockData a s t₁ (GaloisSequences N) (InverseFrobeniusSequences p c E₀ S) Yp₁ ∧ IsTwistedTraceBlockData b s t₂ (GaloisSequences N) (InverseFrobeniusSequences p c E₀ S) Yp₂ ∧
    ∀ (w : ℕ → Pl F) (P : ℕ → Ideal Zb) (φ : ℕ → Gal F) (o : ∀ n, OE (E' n)), (∀ n, w n ∈ ComparisonPlaces₃ p c E₀ (S n) ∧ TameTaylorWilesSystems.Ov (w n) (P n) ∧
      IsFrob F (P n) (φ n) ∧ NormFunctor.mkT (E' n) (Kn n) (o n) = xv (x n) (w n) true 1) →
      Yp₁ φ⁻¹ + Yp₂ φ⁻¹ = ultraproductClass U fun n => integersInclusion (E' n) (o n)
end BlockTraceLimitStatements
end WeightedShifting
end
end
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
def LosUniformVanishing : Prop := ∀ (p : ℕ) [Fact p.Prime] (U : Ultrafilter ℕ) [(ultrafilterNullIdeal p U).IsPrime], (U : Filter ℕ) ≤ Filter.cofinite →
  (∃ ψ : (ℕ → Ol p) →+* UltraproductAlgebraicClosure p U, ∀ f, ψ f = ultraproductClass U f) ∧ (∀ f : ℕ → Ol p, ultraproductClass U f = 0 ↔ f ∈ ultrafilterNullSequences p U) ∧ CharZero (UltraproductAlgebraicClosure p U) ∧
  ∀ (X : ℕ → Type) (f : ∀ n, X n → Ol p), (∀ n, Nonempty (X n)) → (∀ γ : ∀ n, X n, ultraproductClass U (fun n => f n (γ n)) = 0) →
    ∀ K : ℕ, ∀ᶠ n in (U : Filter ℕ), ∀ x, ‖((f n x : Ol p) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ K
def GramDim : Prop := ∀ (K Γ : Type) [Field K] [Group Γ] (m : ℕ) (u v : Fin m × Fin m → Γ),
  (∀ (a b : ℕ) (A : Γ →* Matrix (Fin a) (Fin a) K) (B : Γ →* Matrix (Fin b) (Fin b) K),
    (Matrix.of fun l k => (A (v l * u k)).trace + (B (v l * u k)).trace).det ≠ 0 → m ^ 2 ≤ a ^ 2 + b ^ 2) ∧
  (∀ (a : ℕ) (A : Γ →* Matrix (Fin a) (Fin a) K), (Matrix.of fun l k => (A (v l * u k)).trace).det ≠ 0 → m ≤ a) ∧
  (∀ (A : Γ →* Matrix (Fin m) (Fin m) K), (Matrix.of fun l k => (A (v l * u k)).trace).det ≠ 0 → ∀ x,
    (A x).trace = ∑ k, ∑ l, (A (x * u k)).trace * (Matrix.of fun l k => (A (v l * u k)).trace)⁻¹ k l * (A (v l)).trace) ∧
  ∀ (A : Γ →* Matrix (Fin m) (Fin m) K) (x y : Fin (m ^ 2 + 1) → Γ), (Matrix.of fun i j => (A (x i * y j)).trace).det = 0
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open WeightedShifting.BlockTraceLimitStatements
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
structure SeqPt {p : ℕ} [Fact p.Prime] (U : Ultrafilter ℕ) [(ultrafilterNullIdeal p U).IsPrime] {E : Cf p} {ι : ℕ → Type} (P : ∀ n, ι n → Prop)
    (I : ∀ n, Ideal (MvPolynomial (ι n) (Ol p))) (B : Subring (∀ n, MvPolynomial (ι n) (OE E))) (y : B →+* UltraproductAlgebraicClosure p U) : Prop where
  con : ∀ o : ℕ → OE E, ∃ h : (fun n => C (o n)) ∈ B, y ⟨_, h⟩ = ultraproductClass U fun n => integersInclusion E (o n)
  var : ∀ v : ∀ n, ι n, (∀ n, P n (v n)) → (fun n => X (v n)) ∈ B
  eqZeroOfEventuallyMem : ∀ f : B, (∀ᶠ n in (U : Filter ℕ), (f.1 n).map (integersInclusion E) ∈ I n) → y f = 0
def LeviSatakeLyingOver₂ : Prop := ∀ (a b : ℕ) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (E₀ : Fld) (S : ℕ → Finset (Pl F))
  (U : Ultrafilter ℕ) [(ultrafilterNullIdeal p U).IsPrime] (E : Cf p) (E' : ℕ → Cf p) (hE : ∀ n, E ≤ E' n) (Kn : ℕ → ℕ)
  (x : ∀ n, MvPolynomial (IxG (a + b) (S n)) (OE E) →+* FramedDeformation.Trc (E' n) (Kn n)) (I : ∀ n, Ideal (LeviHeckeRing p a b (S n))),
  (∀ n, OkS p (S n)) → (U : Filter ℕ) ≤ Filter.cofinite → Filter.Tendsto Kn (U : Filter ℕ) Filter.atTop → (∀ n, IsIntegersAlgebraMap (hE n) (x n)) →
  (∀ᶠ n in (U : Filter ℕ), KillP (SpV E₀) (x n) ((I n).comap (parabolicSatake p a b (S n)))) →
  ∃ (B : Subring (∀ n, MvPolynomial (IxG a (S n) ⊕ IxG b (S n)) (OE E))) (y : B →+* UltraproductAlgebraicClosure p U),
    SeqPt U (fun n => Sum.elim (fun v => SpV E₀ v ∧ (v.2.1 : ℕ) ≠ 0) (fun v => SpV E₀ v ∧ (v.2.1 : ℕ) ≠ 0)) I B y ∧
    ∀ (g : ∀ n, MvPolynomial (IxG (a + b) (S n)) (OE E)) (f : B) (o : ∀ n, OE (E' n)), (∀ n, ∀ v ∈ (g n).vars, SpV E₀ v) →
      (∀ n, (f.1 n).map (integersInclusion E) = parabolicSatake p a b (S n) ((g n).map (integersInclusion E))) → (∀ n, NormFunctor.mkT (E' n) (Kn n) (o n) = x n (g n)) →
      y f = ultraproductClass U fun n => integersInclusion (E' n) (o n)
def GaloisValueApproximation : Prop := ∀ (N : ℕ) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld)
  (S : Finset (Pl F)) (J : Type) [Fintype J] (Y : J → GPt p ι E₀ N S) (k : ℕ), 0 < N → ∃ M : Fld, FiniteDimensional ℚ M ∧
  ∀ (I : Type) (g : I → G) (w : I → Pl F) (P : I → Ideal Zb) (φ : I → G) (Q : MvPolynomial I ℤ),
    (∀ i, g i ∈ Gal F ∧ w i ∉ S ∧ cP (w i) ≠ w i ∧ UnitarySimilitudeShimura.SplitE E₀ (w i) ∧ TameTaylorWilesSystems.Ov (w i) (P i) ∧ IsFrob F (P i) (φ i) ∧ φ i * g i ∈ Gal M) →
    (∀ j, aeval (fun i => (AutomorphyLiftingStatement.gen (Y j).r (g i)).val.trace) Q = 0) →
    aeval (fun i => tu p N S (w i) 1) Q ∈ galoisPointVanishingIdeal p ι Y ⊔ Ideal.span {(p : HeckeRingUnitaryAwayS p N S) ^ k}
def BlkOf : Prop := ∀ (a W e : ℕ) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld)
  (χ : G →* ℤ_[p]ˣ) (c : ℕ) (j₀ : ℤ) (S : ℕ → Finset (Pl F)) (U : Ultrafilter ℕ) [(ultrafilterNullIdeal p U).IsPrime] (E : Cf p) (k : ℕ → ℕ)
  (J : ℕ → ℤ → Type) (_ : ∀ n j, Fintype (J n j)) (Xf : ∀ n j, J n j → GPt p ι E₀ (2 * a) (S n))
  (B : Subring (∀ n, MvPolynomial (IxG a (S n)) (OE E))) (y : B →+* UltraproductAlgebraicClosure p U) (s : (ℕ → Gal F) →* (UltraproductAlgebraicClosure p U)ˣ),
  0 < a → a ≤ W → UnitarySimilitudeShimura.Base F E₀ → IsLargePrimeExponent F p c 1 → IsCyc F χ → (∀ n, OkS p (S n)) → (U : Filter ℕ) ≤ Filter.cofinite →
  (∀ (γ : ℕ → Gal F) (o : ℕ → Ol p), (∀ n, (o n : Ql p) = sQ χ (γ n) ^ 2) → (s γ : UltraproductAlgebraicClosure p U) = ultraproductClass U o) →
  SeqPt U (fun n v => SpV E₀ v ∧ (v.2.1 : ℕ) ≠ 0) (fun n => (⨆ j ∈ Finset.Icc j₀ (j₀ + 2 * (W : ℤ) + 1), (galoisPointVanishingIdeal p ι (Xf n j)).map (siegelSatake p a (S n) j)) ⊔
    Ideal.span {(p : HeckeRingGLAwayS p a (S n)) ^ k n}) B y →
  ∃ (N : ℕ → Fld) (t : ℕ → (ℕ → Gal F) → UltraproductAlgebraicClosure p U) (Yp : (ℕ → Gal F) → UltraproductAlgebraicClosure p U), (∀ n, FiniteDimensional ℚ (N n)) ∧
    IsTwistedTraceBlockData a s t (GaloisSequences N) (InverseFrobeniusSequences p c E₀ S) Yp ∧
    ∀ (w : ℕ → Pl F) (P : ℕ → Ideal Zb) (φ : ℕ → Gal F) (f : B), (∀ n, w n ∈ ComparisonPlaces₃ p c E₀ (S n) ∧ TameTaylorWilesSystems.Ov (w n) (P n) ∧
      IsFrob F (P n) (φ n) ∧ (f.1 n).map (integersInclusion E) = (Ideal.absNorm (w n).asIdeal : HeckeRingGLAwayS p a (S n)) ^ e * tv p a (S n) (w n) 1 true) →
      Yp φ⁻¹ = y f
def BlkOfOf : Prop := FrobAp → LosUniformVanishing → GaloisValueApproximation → BlkOf
def LimTrOf : Prop := LeviSatakeLyingOver₂ → BlkOf → LimTr
end WeightedShifting
end
end
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace MatricesFromTraceStatements
def MinorRep : Prop := ∀ (p : ℕ) [Fact p.Prime] (H : Type) [Group H] (E' : Cf p) (K n : ℕ) (a : H → OE E') (ι : Type) [Fintype ι] [DecidableEq ι],
  Fintype.card ι = n → (∀ x y : Fin (n + 1) → H, Cg p K (Matrix.of fun i j => (a (x i * y j) : Ql p)).det 0) →
  ∀ (u : ι → H) (x y : H),
    Cg p K (((Matrix.of fun k l => a (u k * u l)).det * a (x * y) : OE E') : Ql p)
      ((∑ k, ∑ l, a (x * u l) * (Matrix.of fun k l => a (u k * u l)).adjugate l k * a (u k * y) : OE E') : Ql p)
def UnitsA : Prop := ∀ (p : ℕ) [Fact p.Prime] (H : Type) [Group H] (m a₀ : ℕ) (E : Cf p) (R' : H →* Matrix (Fin m) (Fin m) (OE E))
  (g₀ : Fin m × Fin m → H), GramDetValuationLe R' a₀ g₀ →
  ∃ c : Fin m → Fin m → Fin m × Fin m → OE E, ∀ i j, ∑ k, c i j k • R' (g₀ k) = Matrix.single i j ((p : OE E) ^ a₀)
def IdemLift : Prop := ∀ (S : Type) [Ring S] (q : S) (n : ℕ), (q * q - q) ^ n = 0 →
  ∃ P Q : Polynomial ℤ, Polynomial.aeval q P * Polynomial.aeval q P = Polynomial.aeval q P ∧
    Polynomial.aeval q P - q = (q * q - q) * Polynomial.aeval q Q
def DefMatU : Prop := ∀ (p : ℕ) [Fact p.Prime] (m a₀ : ℕ), 0 < m → ∃ e : ℕ, ∀ (H : Type) [Group H] (E : Cf p)
  (R' : H →* Matrix (Fin m) (Fin m) (OE E)) (g₀ : Fin m × Fin m → H), GramDetValuationLe R' a₀ g₀ →
  ∀ c : Fin m → Fin m → Fin m × Fin m → OE E, (∀ i j, ∑ k, c i j k • R' (g₀ k) = Matrix.single i j ((p : OE E) ^ a₀)) →
  ∀ (E' : Cf p), E ≤ E' → ∀ (K M : ℕ) (a : H → OE E'), e ≤ M → M ≤ K → TrM R' K M a →
    (∀ x y : H, Cg p K (((Matrix.of fun k l => a (g₀ k * g₀ l)).det * a (x * y) : OE E') : Ql p)
      ((∑ k, ∑ l, a (x * g₀ l) * (Matrix.of fun k l => a (g₀ k * g₀ l)).adjugate l k * a (g₀ k * y) : OE E') : Ql p)) →
    ∃ ρ : H →* Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' (K - e)), (∀ g, (ρ g).trace = NormFunctor.mkT E' (K - e) (a g)) ∧
      (∀ g i i', ∃ o : OE E', NormFunctor.mkT E' (K - e) o = ρ g i i' ∧ Cg p (M - e) o ((R' g i i' : OE E) : Ql p)) ∧
      ∀ g g', (∀ h, Cg p K (a (g * h)) (a (g' * h))) → ρ g = ρ g'
end MatricesFromTraceStatements
end WeightedShifting
end
end
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
def MCg {A : Type} [CommRing A] {m : ℕ} (π : A) (X Y : Matrix (Fin m) (Fin m) A) : Prop := ∀ i j, π ∣ X i j - Y i j
structure DeformedRegularRepresentation {A H : Type} [CommRing A] [Group H] {m : ℕ} (i₀ : Fin m) (π d : A) (a : H → A) (co : H → Matrix (Fin m) (Fin m) A)
    (Λ : Matrix (Fin m) (Fin m) A →ₗ[A] Module.End A (Matrix (Fin m) (Fin m) A)) (Q : Module.End A (Matrix (Fin m) (Fin m) A))
    (lam : Matrix (Fin m) (Fin m) A →ₗ[A] A) : Prop where
  mul : ∀ x y, Λ (co (x * y)) = Λ (co x) * Λ (co y)
  one : Λ (co 1) = 1
  lft : ∀ X Y, MCg π (Λ X Y) (X * Y)
  mulCommRegular : ∀ x, Q * Λ (co x) = Λ (co x) * Q
  rgt : ∀ Y, MCg π (Q Y) (Y * Matrix.single i₀ i₀ 1)
  val : ∀ x, lam (co x) = a x
  spn : ∀ X, ∃ y : H →₀ A, (y.sum fun h b => b • co h) = d • X
def RegLift : Prop := ∀ (A H : Type) [CommRing A] [Group H] (m : ℕ) (i₀ : Fin m) (π d : A) (a : H → A) co Λ Q lam,
  IsNilpotent π → DeformedRegularRepresentation i₀ π d a co Λ Q lam → (∀ x y, a (x * y) = a (y * x)) → a 1 = m →
  ∃ (Φ : Matrix (Fin m) (Fin m) A →ₗ[A] Matrix (Fin m) (Fin m) A) (ρ : H →* Matrix (Fin m) (Fin m) A), (∀ x, ρ x = Φ (co x)) ∧
    (∀ X, MCg π (Φ X) X) ∧ ∀ x, (m : A) * d ^ 2 * ((ρ x).trace - a x) = 0
def RegularDataOfReproducingFormula : Prop := ∀ (p : ℕ) [Fact p.Prime] (m a₀ : ℕ) (i₀ : Fin m) (H : Type) [Group H] (E : Cf p)
  (R' : H →* Matrix (Fin m) (Fin m) (OE E)) (g₀ : Fin m × Fin m → H), GramDetValuationLe R' a₀ g₀ →
  ∀ c : Fin m → Fin m → Fin m × Fin m → OE E, (∀ i j, ∑ k, c i j k • R' (g₀ k) = Matrix.single i j ((p : OE E) ^ a₀)) →
  ∀ (E' : Cf p) (hE : E ≤ E') (K M : ℕ) (a : H → OE E'), 6 * a₀ + 1 ≤ M → M ≤ K → TrM R' K M a →
    (∀ x y : H, Cg p K (((Matrix.of fun k l => a (g₀ k * g₀ l)).det * a (x * y) : OE E') : Ql p)
      ((∑ k, ∑ l, a (x * g₀ l) * (Matrix.of fun k l => a (g₀ k * g₀ l)).adjugate l k * a (g₀ k * y) : OE E') : Ql p)) →
    ∃ co Λ Q lam, DeformedRegularRepresentation i₀ ((p : FramedDeformation.Trc E' (K - 6 * a₀)) ^ (M - 6 * a₀)) ((p : FramedDeformation.Trc E' (K - 6 * a₀)) ^ a₀)
        (fun g => NormFunctor.mkT E' (K - 6 * a₀) (a g)) co Λ Q lam ∧
      (∀ g, MCg ((p : FramedDeformation.Trc E' (K - 6 * a₀)) ^ (M - 6 * a₀)) (co g) ((R' g).map fun o => NormFunctor.mkT E' (K - 6 * a₀) (NormFunctor.incO hE o))) ∧
      ∀ g g', (∀ h, Cg p K (a (g * h)) (a (g' * h))) → co g = co g'
def DefMatUOf : Prop := RegLift → RegularDataOfReproducingFormula → MatricesFromTraceStatements.DefMatU
end WeightedShifting
end
end
section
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
def SymmetricBoundaryPoint : Prop := ∀ (m B : ℕ) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld)
  (c cg : ℕ) (j₀ : ℤ) (S : ℕ → Finset (Pl F)) (U : Ultrafilter ℕ) (E E' : Cf p) (hE : E ≤ E') (Kn k : ℕ → ℕ) (mm : ℕ → Pl F → ℕ)
  (A : ∀ n, (hyperspecialAwayLevel p m (S n)).Act (HeckeRingGLAwayS p m (S n))) (x : ∀ n, MvPolynomial (IxG m (S n)) (OE E) →+* FramedDeformation.Trc E' (Kn n))
  (ρ : (ℕ → G) → Matrix (Fin m) (Fin m) (Ql p)),
  1 < m → UnitarySimilitudeShimura.Base F E₀ → IsLargePrimeExponent F p c ((2 * m) ^ 2) → FiniteDimensional ℚ_[p] E → UnitaryTraceFormula.IsLargeCMField F (2 * m) → (∀ n, ∀ w ∈ S n, cP w ≠ w ∧ cP w ∈ S n) → (∀ n, UnitaryTraceFormula.ovP F p ⊆ S n) →
  (∀ n, ∀ w ∈ UnitaryTraceFormula.ovP F p, k n * Module.finrank ℚ F ≤ mm n w) → (∀ n, ∀ v ∉ UnitaryTraceFormula.ovP F p, mm n (cP v) = mm n v) → (∀ n, IsSphG p (A n)) →
  (U : Filter ℕ) ≤ Filter.cofinite → Filter.Tendsto Kn (U : Filter ℕ) Filter.atTop → Filter.Tendsto k (U : Filter ℕ) Filter.atTop →
  (∀ n o, x n (MvPolynomial.C o) = NormFunctor.mkT E' (Kn n) (NormFunctor.incO hE o)) →
  (∀ᶠ n in (U : Filter ℕ), ∃ σ : Finset ℕ, σ.Nonempty ∧ (∀ j ∈ σ, 0 < j ∧ j < m) ∧ ∃ q ≤ B,
    KillsContractedIdeal (m := m) (S := S n) (x n) (Module.annihilator (HeckeRingGLAwayS p m (S n)) (HeckeCohomologyGL p (A n) (cong m (S n) (mm n) ⊓ AutomorphicCohomology.standardParabolic F m σ) (k n) q))) →
  (∀ᶠ n in (U : Filter ℕ), ∀ bad : Finset ℕ, ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∉ bad ∧ MiddleDegreeVanishing.SplitsCompletelyIn F ℓ ∧ ∀ j : ℤ, j₀ - m ≤ j → j ≤ j₀ + 2 * m + 1 →
    ∃ g : MvPolynomial (IxG m (S n)) (OE E), g.map (integersInclusion E) = siegelSatake p m (S n) j (gen p (2 * m) (S n) ℓ) ∧
      ∃ o : OE E', Ideal.Quotient.mk _ o = x n g ∧ ‖(p : Ql p)‖ ^ cg ≤ ‖(o : Ql p)‖) →
  (∀ γ γ' : ℕ → G, (∀ n, γ n ∈ Gal F) → (∀ n, γ' n ∈ Gal F) → ρ (γ * γ') = ρ γ * ρ γ') →
  Submodule.span (Ql p) (ρ '' {γ | ∀ n, γ n ∈ Gal F}) = ⊤ →
  (∀ K : ℕ, ∃ (ρn : ℕ → G → Matrix (Fin (m)) (Fin (m)) (Ol p)) (M : ℕ → Fld), (∀ n, FiniteDimensional ℚ (M n)) ∧
    (∀ᶠ n in (U : Filter ℕ), ∀ g ∈ Gal F, ∀ g' ∈ Gal F, g⁻¹ * g' ∈ Gal (M n) →
      ∀ i i', ‖(((ρn n g i i' : Ol p) : Ql p) - ((ρn n g' i i' : Ol p) : Ql p))‖ ≤ ‖(p : Ql p)‖ ^ K) ∧
    ∀ γ : ℕ → G, (∀ n, γ n ∈ Gal F) → ∀ᶠ n in (U : Filter ℕ), ∀ i i',
      ‖((ρn n (γ n) i i' : Ol p) : Ql p) - ρ γ i i'‖ ≤ ‖(p : Ql p)‖ ^ K) →
  (∀ (w : ℕ → Pl F) (hw : ∀ n, w n ∈ ComparisonPlaces₃ p c E₀ (S n)) (P : ℕ → Ideal Zb) (φ : ℕ → G), (∀ n, TameTaylorWilesSystems.Ov (w n) (P n) ∧ IsFrob F (P n) (φ n)) →
    ∀ (i : Fin (m + 1)), 0 < (i : ℕ) → ∀ K : ℕ, ∀ᶠ n in (U : Filter ℕ), ∃ o : OE E',
      Ideal.Quotient.mk _ o = x n (MvPolynomial.X (⟨w n, (hw n).1, (hw n).2.1⟩, i, true)) ∧
      ‖((Ideal.absNorm (w n).asIdeal : ℕ) : Ql p) ^ ((i : ℕ) * ((i : ℕ) - 1) / 2) * (o : Ql p) -
        (-1) ^ (i : ℕ) * (ρ fun n => (φ n)⁻¹).charpoly.coeff (m - i)‖ ≤ ‖(p : Ql p)‖ ^ K) → False
def BdPtSOf : Prop := FrobAp → CycEx → LosUniformVanishing → TraceEqOfEqOffCharacterKernel → LeviLim → FaceLevi → SymmetricBoundaryPoint
end WeightedShifting
end
end
section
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
namespace BoundaryFaceLevel
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]

theorem heckeValue_comp {m K K' : ℕ} {S : Finset (Pl F)} {E E' : Cf p} (f : FramedDeformation.Trc E' K →+* FramedDeformation.Trc E' K')
    (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (w : Pl F) (b : Bool) (i : ℕ) (hi : i ≠ 0) :
    xv (f.comp x) w b i = f (xv x w b i) := by
  simp only [xv, if_neg hi]
  split_ifs <;> simp

theorem isIntegersAlgebraMap_truncationReduction_comp {m K K' : ℕ} {S : Finset (Pl F)} {E E' : Cf p} (hE : E ≤ E') (hK : K' ≤ K)
    (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (h : IsIntegersAlgebraMap hE x) : IsIntegersAlgebraMap hE ((truncationReduction₂ E' hK).comp x) := by
  intro o
  rw [RingHom.comp_apply, h o]
  rfl

theorem heckeValuesNearTrace_truncationReduction_comp {m K K' : ℕ} {S : Finset (Pl F)} {E E' : Cf p} (E₀ : Fld) (c M : ℕ) (hK : K' ≤ K)
    (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (b : Bool) (R : Rep m (Ol p)) (h : HeckeValuesNearTrace E₀ c M x b R) :
    HeckeValuesNearTrace E₀ c M ((truncationReduction₂ E' hK).comp x) b R := by
  intro w hw P φ hP hφ
  obtain ⟨o, ho, hc⟩ := h w hw P φ hP hφ
  refine ⟨o, ?_, hc⟩
  rw [heckeValue_comp _ _ _ _ _ one_ne_zero, ← ho]
  rfl

theorem face_eq (σ : Finset ℕ) (hσ : σ.Nonempty) :
    σ = insert (σ.min' hσ) ((((σ.erase (σ.min' hσ)).image fun j => j - σ.min' hσ)).image (σ.min' hσ + ·)) := by
  ext j
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
  constructor
  · intro hj
    by_cases h : j = σ.min' hσ
    · exact Or.inl h
    · right
      have := σ.min'_le j hj
      exact ⟨j - σ.min' hσ, ⟨j, ⟨h, hj⟩, rfl⟩, by omega⟩
  · rintro (h | ⟨i, ⟨j', ⟨_, hj'⟩, rfl⟩, rfl⟩)
    · rw [h]; exact σ.min'_mem hσ
    · have := σ.min'_le j' hj'
      rwa [show σ.min' hσ + (j' - σ.min' hσ) = j' by omega]

theorem lev (hFL : FaceLevi) (hBF : BdF) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (F : Fld) [NumberField F] [IsCMField F]
    (p : ℕ) [Fact p.Prime] (E₀ : Fld) (E : Cf p) (R' : Rep (a + b) (Ol p)) (g₁ : Fin (a + b) × Fin (a + b) → G)
    (a₀ c cg B : ℕ) (j₀ : ℤ) (hbase : UnitarySimilitudeShimura.Base F E₀) (hBs : UnitaryTraceFormula.IsLargeCMField F (2 * (a + b))) (norms_le_uniformBound : IsLargePrimeExponent F p c 2)
    (hfd : FiniteDimensional ℚ_[p] E) (hrep : IsRep (Gal F) R') (hgram : RepGramDetValuationLe F R' a₀ g₁) :
    ∃ K₁ : ℕ, ∀ (S : Finset (Pl F)) (m₀ : Pl F → ℕ), OkS p S → (∀ v, m₀ (cP v) = m₀ v) →
    ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → MiddleDegreeVanishing.SplitsCompletelyIn F ℓ → ∀ (K k q : ℕ) (E' : Cf p) (hE : E ≤ E')
      (m' : Pl F → ℕ) (σ : Finset ℕ) (A : (hyperspecialAwayLevel p (a + b) S).Act (HeckeRingGLAwayS p (a + b) S))
      (x : MvPolynomial (IxG (a + b) S) (OE E) →+* FramedDeformation.Trc E' K), K₁ ≤ K →
      (∀ w ∉ UnitaryTraceFormula.ovP F p, m' w = m₀ w) → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m' w) → IsSphG p A →
      ∀ hσ : σ.Nonempty, σ.min' hσ = a → q ≤ B → IsIntegersAlgebraMap hE x → GenericElementValuationLe x ℓ j₀ cg → HeckeValuesNearTrace E₀ c (a₀ + 1) x true R' →
      ¬ KillP (SpV E₀) x (Module.annihilator (HeckeRingGLAwayS p (a + b) S) (HeckeCohomologyGL p A (cong (a + b) S m' ⊓ AutomorphicCohomology.standardParabolic F (a + b) σ) k q)) := by
  obtain ⟨ι⟩ : Nonempty (Ql p ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota p
  obtain ⟨N, hN⟩ := hFL a b (Fintype.card (AutomorphicRepresentationsGL.CP F)) B ha hb
  obtain ⟨K₀, hK₀⟩ := hBF a b F p ι E₀ E R' g₁ a₀ c j₀ ha hb hbase norms_le_uniformBound hfd hrep hgram
  refine ⟨N * (K₀ + cg + 1) + K₀, fun S m₀ hS hsym => ?_⟩
  obtain ⟨bad, hbad⟩ := hN F p ι E₀ S m₀ rfl hbase hBs hS hsym
  refine ⟨bad, fun ℓ hℓ hℓb hsp K k q E' hE m' σ A x hK hm0 hm' hA hσ hmin hq hlin hgen hnear hkill => ?_⟩
  have hK' : K₀ ≤ K := by omega
  have hσeq : σ = insert a ((((σ.erase a).image fun j => j - a)).image (a + ·)) := by
    have := face_eq σ hσ
    rw [hmin] at this
    exact this
  rw [hσeq] at hkill
  obtain ⟨J₁, J₂, i1, i2, X₁, X₂, hk⟩ := hbad ℓ hℓ hℓb hsp E E' hE K K₀ k q cg hK' j₀ m'
    ((σ.erase a).image fun j => j - a) A x hm0 hm' hA hq (by omega) hlin hgen hkill
  exact hK₀ S K₀ k E' hE ((truncationReduction₂ E' hK').comp x) J₁ J₂ i1 i2 X₁ X₂ le_rfl hS (isIntegersAlgebraMap_truncationReduction_comp hE hK' x hlin)
    (heckeValuesNearTrace_truncationReduction_comp E₀ c (a₀ + 1) hK' x true R' hnear) hk

end BoundaryFaceLevel
end WeightedShifting
end
end
section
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
namespace SatakeDivisibilityStatements
def PkK : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Finset (Pl F))
  (A : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (k q : ℕ), IsSphG p A →
  Kills (Ideal.span {(p : HeckeRingGLAwayS p n S) ^ k}) (HeckeCohomologyGL p A Γ k q)
def DivSat : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (a b : ℕ) (S : Finset (Pl F)) (ℓ : ℕ)
  (j : ℤ), 0 < a → 0 < b → OkS p S → ℓ.Prime → MiddleDegreeVanishing.SplitsCompletelyIn F ℓ →
  (∃ c : LeviHeckeRing p a b S, parabolicSatake p a b S (siegelSatake p (a + b) S (j - (b : ℤ)) (gen p (2 * (a + b)) S ℓ)) =
    c * rename Sum.inl (siegelSatake p a S j (gen p (2 * a) S ℓ))) ∧
  (∃ c : LeviHeckeRing p a b S, parabolicSatake p a b S (siegelSatake p (a + b) S j (gen p (2 * (a + b)) S ℓ)) =
    c * rename Sum.inr (siegelSatake p b S j (gen p (2 * b) S ℓ)))
def GenericLiftInvolvesSplitPlaces : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (E₀ : Fld) (n : ℕ) (S : Finset (Pl F))
  (E : Cf p) (ℓ : ℕ) (j : ℤ) (g : MvPolynomial (IxG n S) (OE E)), UnitarySimilitudeShimura.Base F E₀ → ℓ.Prime → MiddleDegreeVanishing.SplitsCompletelyIn F ℓ →
  g.map (integersInclusion E) = siegelSatake p n S j (gen p (2 * n) S ℓ) → ∀ v ∈ g.vars, SpV E₀ v
def NilpotentProductValuationBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (E' : Cf p) (W : Finset ℤ) (u₁ u₂ : ℤ → OE E') (o : OE E') (cg K K' M : ℕ),
  (∀ j ∈ W, ‖(p : Ql p)‖ ^ cg ≤ ‖((u₁ j : OE E') : Ql p)‖ ∧ ‖(p : Ql p)‖ ^ cg ≤ ‖((u₂ j : OE E') : Ql p)‖) → 0 < M →
  NormFunctor.mkT E' K (((∏ j ∈ W, ((p : OE E') * u₁ j) * ((p : OE E') * u₂ j)) * o) ^ M) = 0 →
  M * (K' + 2 * W.card * (cg + 1)) ≤ K → NormFunctor.mkT E' K' o = 0
end SatakeDivisibilityStatements
end WeightedShifting
end
end
section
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
namespace FaceAnnihilationBlock

theorem kills_iff {T M : Type} [CommRing T] [AddCommGroup M] [Module T M] (I : Ideal T) :
    Kills I M ↔ I ≤ Module.annihilator T M :=
  ⟨fun h t ht => Module.mem_annihilator.2 (h t ht), fun h t ht x => Module.mem_annihilator.1 (h ht) x⟩

variable {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]

theorem congruence_inf_parabolic_empty (n : ℕ) (S : Finset (Pl F)) (m : Pl F → ℕ) : cong n S m ⊓ AutomorphicCohomology.standardParabolic F n ∅ = cong n S m := by
  simp [AutomorphicCohomology.standardParabolic]

theorem tw_zero (n : ℕ) (S : Finset (Pl F)) : tw p n S 0 = AlgHom.id _ _ := by
  apply MvPolynomial.algHom_ext; intro i; simp [tw]

theorem twist_unitarySatake_apply (n : ℕ) (S : Finset (Pl F)) (j : ℤ) (t : HeckeRingUnitaryAwayS p (2 * n) S) :
    tw p n S j (siegelSatake p n S 0 t) = siegelSatake p n S j t := by
  simp only [siegelSatake, AlgHom.comp_apply, tw_zero, AlgHom.id_apply]

theorem map_unitarySatake_le_map_twist (n : ℕ) (S : Finset (Pl F)) (j : ℤ) (I : Ideal (HeckeRingUnitaryAwayS p (2 * n) S)) :
    I.map (siegelSatake p n S j) ≤ (I.map (siegelSatake p n S 0)).map (tw p n S j) := by
  rw [Ideal.map_le_iff_le_comap]
  intro t ht
  rw [Ideal.mem_comap, ← twist_unitarySatake_apply]
  exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ht)

theorem blk {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (g : R) (V : Ideal R) (N : ℕ) :
    Ideal.span {(φ g) ^ N} * (V.map φ) ^ N = ((Ideal.span {g} * V) ^ N).map φ := by
  rw [mul_pow, Ideal.map_mul, Ideal.map_pow, Ideal.map_pow, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_pow]

theorem map_map_alg {R₁ R₂ R₃ : Type} [CommRing R₁] [CommRing R₂] [CommRing R₃] [Algebra (Ol p) R₁] [Algebra (Ol p) R₂]
    [Algebra (Ol p) R₃] (f : R₁ →ₐ[Ol p] R₂) (g : R₂ →ₐ[Ol p] R₃) (I : Ideal R₁) :
    (I.map f).map g = I.map (g.toRingHom.comp f.toRingHom) :=
  Ideal.map_map f.toRingHom g.toRingHom

end FaceAnnihilationBlock
end WeightedShifting
end
end
section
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
namespace LeviSatakeGenericElements
open SatakeDivisibilityStatements FaceAnnihilationBlock

theorem map_biSup_le {R R' P : Type} [CommRing R] [CommRing R'] (f : R →+* R') (V : P → Ideal R) (W : Finset P) :
    (⨆ j ∈ W, V j).map f ≤ ⨆ j ∈ W, (V j).map f := by
  rw [Ideal.map_le_iff_le_comap]
  exact iSup₂_le fun j hj => Ideal.map_le_iff_le_comap.1 (le_biSup (fun j => (V j).map f) hj)

variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]

def windowGenericProduct (a b : ℕ) (S : Finset (Pl F)) (ℓ : ℕ) (W : Finset ℤ) : HeckeRingGLAwayS p (a + b) S :=
  ∏ j ∈ W, ((p : HeckeRingGLAwayS p (a + b) S) * siegelSatake p (a + b) S (j - (b : ℤ)) (gen p (2 * (a + b)) S ℓ)) *
    ((p : HeckeRingGLAwayS p (a + b) S) * siegelSatake p (a + b) S j (gen p (2 * (a + b)) S ℓ))

def hL (a b : ℕ) (S : Finset (Pl F)) (ℓ : ℕ) (W : Finset ℤ) : LeviHeckeRing p a b S :=
  ∏ j ∈ W, rename Sum.inl (siegelSatake p a S j ((p : HeckeRingUnitaryAwayS p (2 * a) S) * gen p (2 * a) S ℓ)) *
    rename Sum.inr (siegelSatake p b S j ((p : HeckeRingUnitaryAwayS p (2 * b) S) * gen p (2 * b) S ℓ))

theorem parabolicSatake_windowGenericProduct (hDiv : DivSat) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (S : Finset (Pl F)) (hS : OkS p S) (ℓ : ℕ)
    (hℓ : ℓ.Prime) (hsp : MiddleDegreeVanishing.SplitsCompletelyIn F ℓ) (W : Finset ℤ) :
    ∃ c : LeviHeckeRing p a b S, parabolicSatake p a b S (windowGenericProduct (p := p) a b S ℓ W) = c * hL a b S ℓ W := by
  have hD : ∀ j : ℤ, (∃ c : LeviHeckeRing p a b S, parabolicSatake p a b S (siegelSatake p (a + b) S (j - (b : ℤ)) (gen p (2 * (a + b)) S ℓ)) =
      c * rename Sum.inl (siegelSatake p a S j (gen p (2 * a) S ℓ))) ∧
      (∃ c : LeviHeckeRing p a b S, parabolicSatake p a b S (siegelSatake p (a + b) S j (gen p (2 * (a + b)) S ℓ)) =
      c * rename Sum.inr (siegelSatake p b S j (gen p (2 * b) S ℓ))) := fun j => hDiv F p a b S ℓ j ha hb hS hℓ hsp
  have hD1 := fun j => (hD j).1
  have hD2 := fun j => (hD j).2
  choose c₁ hc₁ using hD1
  choose c₂ hc₂ using hD2
  refine ⟨∏ j ∈ W, c₁ j * c₂ j, ?_⟩
  rw [windowGenericProduct, hL, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [map_mul, map_natCast, hc₁, hc₂]
  ring

end LeviSatakeGenericElements
end WeightedShifting
end
end
section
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
namespace FaceAnnihilatorMembership
open SatakeDivisibilityStatements FaceAnnihilationBlock LeviSatakeGenericElements

variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]

theorem ann_mem (hPk : PkK) (hDiv : DivSat) (hPar : ParKillG) (hTw : TwK) (ι : Ql p ≃+* ℂ) (E₀ : Fld) (a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) (S : Finset (Pl F)) (hS : OkS p S) (ℓ : ℕ) (hℓ : ℓ.Prime) (hsp : MiddleDegreeVanishing.SplitsCompletelyIn F ℓ)
    (k q B Nn : ℕ) (hq : q ≤ B) (j₀ : ℤ) (m' : Pl F → ℕ) (hm' : ∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m' w)
    (σ : Finset ℕ) (A : (hyperspecialAwayLevel p (a + b) S).Act (HeckeRingGLAwayS p (a + b) S)) (A₁ : (hyperspecialAwayLevel p a S).Act (HeckeRingGLAwayS p a S))
    (A₂ : (hyperspecialAwayLevel p b S).Act (HeckeRingGLAwayS p b S)) (hA : IsSphG p A) (hA₁ : IsSphG p A₁) (hA₂ : IsSphG p A₂)
    (J₁ J₂ : Type) (x₁ : J₁ → GPt p ι E₀ (2 * a) S) (x₂ : J₂ → GPt p ι E₀ (2 * b) S)
    (h1 : ∀ q' ≤ B, Kills (((gI p ℓ (galoisPointVanishingIdeal p ι x₁)) ^ Nn).map (siegelSatake p a S 0)) (HeckeCohomologyGL p A₁ (cong a S m') k q'))
    (h2 : ∀ q' ≤ B, Kills (((gI p ℓ (galoisPointVanishingIdeal p ι x₂)) ^ Nn).map (siegelSatake p b S 0))
      (HeckeCohomologyGL p A₂ (cong b S m' ⊓ AutomorphicCohomology.standardParabolic F b σ) k q')) :
    ∀ t ∈ bdI (ι := ι) (E₀ := E₀) (J₁ := fun _ => J₁) (J₂ := fun _ => J₂) j₀ k (fun _ => x₁) (fun _ => x₂),
      (windowGenericProduct (p := p) a b S ℓ (Finset.Icc j₀ (j₀ + 2 * ((a + b : ℕ) : ℤ) + 1)) * t) ^
        ((2 * ((Finset.Icc j₀ (j₀ + 2 * ((a + b : ℕ) : ℤ) + 1)).card * (Nn - 1)) + 1 + Nn) * ((2 * B + 2) * (B + 1))) ∈
      Module.annihilator (HeckeRingGLAwayS p (a + b) S)
        (HeckeCohomologyGL p A (cong (a + b) S m' ⊓ AutomorphicCohomology.standardParabolic F (a + b) (insert a (σ.image (a + ·)))) k q) := by
  intro t ht
  set W := Finset.Icc j₀ (j₀ + 2 * ((a + b : ℕ) : ℤ) + 1) with hW
  set I₁ : Ideal (HeckeRingGLAwayS p a S) := (⨆ j ∈ W, ((gI p ℓ (galoisPointVanishingIdeal p ι x₁)) ^ Nn).map (siegelSatake p a S j)) ⊔
    Ideal.span {(p : HeckeRingGLAwayS p a S) ^ k} with hI₁
  set I₂ : Ideal (HeckeRingGLAwayS p b S) := (⨆ j ∈ W, ((gI p ℓ (galoisPointVanishingIdeal p ι x₂)) ^ Nn).map (siegelSatake p b S j)) ⊔
    Ideal.span {(p : HeckeRingGLAwayS p b S) ^ k} with hI₂
  have hk1 : ∀ j' ≤ q, Kills I₁ (HeckeCohomologyGL p A₁ (cong a S m') k j') := by
    intro j' hj'
    rw [kills_iff]
    refine sup_le (iSup₂_le fun j _ => le_trans (map_unitarySatake_le_map_twist p a S j _) ?_) ((kills_iff _).1 (hPk F p a S A₁ _ k j' hA₁))
    exact (kills_iff _).1 (hTw F p a S m' (cong a S m') A₁ k j' j _ hS.2 hm' le_rfl hA₁ (h1 j' (by omega)))
  have hk2 : ∀ j' ≤ q, Kills I₂ (HeckeCohomologyGL p A₂ (cong b S m' ⊓ AutomorphicCohomology.standardParabolic F b σ) k j') := by
    intro j' hj'
    rw [kills_iff]
    refine sup_le (iSup₂_le fun j _ => le_trans (map_unitarySatake_le_map_twist p b S j _) ?_) ((kills_iff _).1 (hPk F p b S A₂ _ k j' hA₂))
    exact (kills_iff _).1 (hTw F p b S m' _ A₂ k j' j _ hS.2 hm' inf_le_left hA₂ (h2 j' (by omega)))
  have hP := hPar F p a b S m' σ A A₁ A₂ k q I₁ I₂ ha hb hS.1 hS.2 hm' hA hA₁ hA₂ hk1 hk2
  set Z : Ideal (LeviHeckeRing p a b S) := I₁.map (rename Sum.inl) ⊔ I₂.map (rename Sum.inr) with hZ
  have hblk : ∀ (c : ℕ) (J : Type) (y : J → GPt p ι E₀ (2 * c) S) (I : Ideal (HeckeRingGLAwayS p c S)) (ρ : HeckeRingGLAwayS p c S →ₐ[Ol p] LeviHeckeRing p a b S)
      (j : ℤ), ((gI p ℓ (galoisPointVanishingIdeal p ι y)) ^ Nn).map (siegelSatake p c S j) ≤ I →
      Ideal.span {(ρ (siegelSatake p c S j ((p : HeckeRingUnitaryAwayS p (2 * c) S) * gen p (2 * c) S ℓ))) ^ Nn} *
        (((galoisPointVanishingIdeal p ι y).map (siegelSatake p c S j)).map ρ) ^ Nn ≤ I.map ρ := by
    intro c J y I ρ j hI
    rw [map_map_alg, show ρ (siegelSatake p c S j ((p : HeckeRingUnitaryAwayS p (2 * c) S) * gen p (2 * c) S ℓ)) =
      (ρ.toRingHom.comp (siegelSatake p c S j).toRingHom) ((p : HeckeRingUnitaryAwayS p (2 * c) S) * gen p (2 * c) S ℓ) from rfl, blk,
      ← map_map_alg]
    exact Ideal.map_mono hI
  have hdvd1 : ∀ j ∈ W, rename Sum.inl (siegelSatake p a S j ((p : HeckeRingUnitaryAwayS p (2 * a) S) * gen p (2 * a) S ℓ)) ∣
      hL (p := p) a b S ℓ W := fun j hj => dvd_trans (dvd_mul_right _ _) (Finset.dvd_prod_of_mem _ hj)
  have hdvd2 : ∀ j ∈ W, rename Sum.inr (siegelSatake p b S j ((p : HeckeRingUnitaryAwayS p (2 * b) S) * gen p (2 * b) S ℓ)) ∣
      hL (p := p) a b S ℓ W := fun j hj => dvd_trans (dvd_mul_left _ _) (Finset.dvd_prod_of_mem _ hj)
  have hkey := IdealSupPowers.key (hL (p := p) a b S ℓ W) Z Nn
    (fun j => ((galoisPointVanishingIdeal p ι x₁).map (siegelSatake p a S j)).map (rename Sum.inl))
    (fun j => ((galoisPointVanishingIdeal p ι x₂).map (siegelSatake p b S j)).map (rename Sum.inr)) W (Ideal.span {(p : LeviHeckeRing p a b S) ^ k})
    (fun j hj => le_trans (Ideal.mul_mono_left (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow_of_dvd (hdvd1 j hj) Nn)))
      (le_trans (hblk a J₁ x₁ I₁ (rename Sum.inl) j (le_sup_of_le_left (le_biSup (fun j => ((gI p ℓ (galoisPointVanishingIdeal p ι x₁)) ^ Nn).map (siegelSatake p a S j)) hj))) le_sup_left))
    (fun j hj => le_trans (Ideal.mul_mono_left (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow_of_dvd (hdvd2 j hj) Nn)))
      (le_trans (hblk b J₂ x₂ I₂ (rename Sum.inr) j (le_sup_of_le_left (le_biSup (fun j => ((gI p ℓ (galoisPointVanishingIdeal p ι x₂)) ^ Nn).map (siegelSatake p b S j)) hj))) le_sup_right))
    (by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      have : (p : LeviHeckeRing p a b S) ^ k = rename Sum.inl ((p : HeckeRingGLAwayS p a S) ^ k) := by simp
      rw [this]
      exact le_sup_left (a := I₁.map (rename Sum.inl)) (Ideal.mem_map_of_mem _ (le_sup_right (a := ⨆ j ∈ W, ((gI p ℓ (galoisPointVanishingIdeal p ι x₁)) ^ Nn).map (siegelSatake p a S j)) (Ideal.mem_span_singleton_self _))))
  have hsat : parabolicSatake p a b S t ∈ (⨆ j ∈ W, ((galoisPointVanishingIdeal p ι x₁).map (siegelSatake p a S j)).map (rename Sum.inl)) ⊔
      (⨆ j ∈ W, ((galoisPointVanishingIdeal p ι x₂).map (siegelSatake p b S j)).map (rename Sum.inr)) ⊔ Ideal.span {(p : LeviHeckeRing p a b S) ^ k} := by
    have ht' := Ideal.mem_comap.1 ht
    exact SetLike.le_def.1 (sup_le_sup (sup_le_sup
      (map_biSup_le (rename Sum.inl : HeckeRingGLAwayS p a S →ₐ[Ol p] LeviHeckeRing p a b S).toRingHom _ W)
      (map_biSup_le (rename Sum.inr : HeckeRingGLAwayS p b S →ₐ[Ol p] LeviHeckeRing p a b S).toRingHom _ W)) le_rfl) ht'
  have hZ1 := hkey _ hsat
  obtain ⟨c, hc⟩ := parabolicSatake_windowGenericProduct hDiv a b ha hb S hS ℓ hℓ hsp W
  set M := 2 * (W.card * (Nn - 1)) + 1 + Nn with hM
  have hQ : (windowGenericProduct (p := p) a b S ℓ W * t) ^ M ∈ Z.comap (parabolicSatake p a b S) := by
    rw [Ideal.mem_comap, map_pow, map_mul, hc, mul_assoc, mul_pow]
    exact Z.mul_mem_left _ hZ1
  have hE : (2 * q + 2) * (q + 1) ≤ (2 * B + 2) * (B + 1) := Nat.mul_le_mul (by omega) (by omega)
  rw [pow_mul]
  exact (kills_iff _).1 hP (Ideal.pow_le_pow_right hE (Ideal.pow_mem_pow hQ _))

end FaceAnnihilatorMembership
end WeightedShifting
end
end
section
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
namespace FaceVariableSupport
open SatakeDivisibilityStatements FaceAnnihilationBlock LeviSatakeGenericElements FaceAnnihilatorMembership

theorem vars_mul_forall {ι R : Type} [CommRing R] (P : ι → Prop) (f g : MvPolynomial ι R) (hf : ∀ v ∈ f.vars, P v)
    (hg : ∀ v ∈ g.vars, P v) : ∀ v ∈ (f * g).vars, P v := fun v hv =>
  (Finset.mem_union.1 (vars_mul f g hv)).elim (hf v) (hg v)

theorem vars_natCast_forall {ι R : Type} [CommRing R] (P : ι → Prop) (c : ℕ) : ∀ v ∈ (c : MvPolynomial ι R).vars, P v := by
  intro v hv
  rw [← map_natCast (C : R →+* MvPolynomial ι R), vars_C] at hv
  exact absurd hv (Finset.notMem_empty v)

theorem vars_prod_forall {ι R P' : Type} [CommRing R] (P : ι → Prop) (s : Finset P') (f : P' → MvPolynomial ι R)
    (hf : ∀ i ∈ s, ∀ v ∈ (f i).vars, P v) : ∀ v ∈ (∏ i ∈ s, f i).vars, P v :=
  Finset.prod_induction f (fun g => ∀ v ∈ g.vars, P v) (fun g h hg hh => vars_mul_forall P g h hg hh)
    (fun v hv => by rw [vars_one] at hv; exact absurd hv (Finset.notMem_empty v)) hf

theorem face (hPk : PkK) (hDiv : DivSat) (hVar : GenericLiftInvolvesSplitPlaces) (hVal : NilpotentProductValuationBound) : FaceLeviOf := by
  intro hTG hPar hTw hAct a b d B ha hb
  obtain ⟨Na, hNa⟩ := hTG a ha d B
  obtain ⟨Nb, hNb⟩ := hTG b hb d B
  refine ⟨(2 * ((2 * (a + b) + 2) * (Na + Nb + 1 - 1)) + 1 + (Na + Nb + 1)) * ((2 * B + 2) * (B + 1)) *
    (2 * (2 * (a + b) + 2)), ?_⟩
  intro F _ _ p _ ι E₀ S m₀ hd hbase hBs hS hsym
  obtain ⟨bada, hbada⟩ := hNa F p ι E₀ S hd hbase (UnitaryTraceFormula.DefiniteSpectralSide.isLargeCMField_mono (by omega) hBs) hS.1 hS.2 m₀ hsym
  obtain ⟨badb, hbadb⟩ := hNb F p ι E₀ S hd hbase (UnitaryTraceFormula.DefiniteSpectralSide.isLargeCMField_mono (by omega) hBs) hS.1 hS.2 m₀ hsym
  refine ⟨bada ∪ badb, ?_⟩
  intro ℓ hℓ hbad hsp E E' hE K K' k q cg hK j₀ m' σ A x hm0 hm' hA hq hNK hlin hgen hkill
  obtain ⟨A₁, hA₁⟩ := hAct F p a S
  obtain ⟨A₂, hA₂⟩ := hAct F p b S
  obtain ⟨J₁, i₁, x₁, hx₁⟩ := hbada ℓ hℓ (fun h => hbad (Finset.mem_union_left _ h)) hsp k m' hm0 hm' ∅ A₁ hA₁
  obtain ⟨J₂, i₂, x₂, hx₂⟩ := hbadb ℓ hℓ (fun h => hbad (Finset.mem_union_right _ h)) hsp k m' hm0 hm' σ A₂ hA₂
  refine ⟨fun _ => J₁, fun _ => J₂, fun _ => i₁, fun _ => i₂, fun _ => x₁, fun _ => x₂, ?_⟩
  have hann := ann_mem hPk hDiv hPar hTw ι E₀ a b ha hb S hS ℓ hℓ hsp k q B (Na + Nb + 1) hq j₀ m' hm' σ A A₁ A₂ hA hA₁ hA₂
    J₁ J₂ x₁ x₂
    (fun q' hq' => by
      have h := hx₁ q' hq'
      rw [congruence_inf_parabolic_empty] at h
      rw [kills_iff] at h ⊢
      exact le_trans (Ideal.map_mono (Ideal.pow_le_pow_right (by omega))) h)
    (fun q' hq' => by
      have h := hx₂ q' hq'
      rw [kills_iff] at h ⊢
      exact le_trans (Ideal.map_mono (Ideal.pow_le_pow_right (by omega))) h)
  set W := Finset.Icc j₀ (j₀ + 2 * ((a + b : ℕ) : ℤ) + 1) with hW
  have hWc : W.card = 2 * (a + b) + 2 := by
    rw [hW, Int.card_Icc]; omega
  have hg' : ∀ j : ℤ, ∃ g : MvPolynomial (IxG (a + b) S) (OE E), ∃ o : OE E',
      (j₀ - ((a + b : ℕ) : ℤ) ≤ j ∧ j ≤ j₀ + 2 * ((a + b : ℕ) : ℤ) + 1) →
      g.map (integersInclusion E) = siegelSatake p (a + b) S j (gen p (2 * (a + b)) S ℓ) ∧ NormFunctor.mkT E' K o = x g ∧
        ‖(p : Ql p)‖ ^ cg ≤ ‖(o : Ql p)‖ := by
    intro j
    by_cases h : j₀ - ((a + b : ℕ) : ℤ) ≤ j ∧ j ≤ j₀ + 2 * ((a + b : ℕ) : ℤ) + 1
    · obtain ⟨g, hg, o, ho, hbd⟩ := hgen j h.1 h.2
      exact ⟨g, o, fun _ => ⟨hg, ho, hbd⟩⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose gg og hgo using hg'
  have hr1 : ∀ j ∈ W, j₀ - ((a + b : ℕ) : ℤ) ≤ j - (b : ℤ) ∧ j - (b : ℤ) ≤ j₀ + 2 * ((a + b : ℕ) : ℤ) + 1 := by
    intro j hj; rw [hW, Finset.mem_Icc] at hj; push_cast at hj ⊢; omega
  have hr2 : ∀ j ∈ W, j₀ - ((a + b : ℕ) : ℤ) ≤ j ∧ j ≤ j₀ + 2 * ((a + b : ℕ) : ℤ) + 1 := by
    intro j hj; rw [hW, Finset.mem_Icc] at hj; push_cast at hj ⊢; omega
  set G' : MvPolynomial (IxG (a + b) S) (OE E) := ∏ j ∈ W, ((p : MvPolynomial (IxG (a + b) S) (OE E)) * gg (j - (b : ℤ))) *
    ((p : MvPolynomial (IxG (a + b) S) (OE E)) * gg j) with hG'
  have hGmap : G'.map (integersInclusion E) = windowGenericProduct (p := p) a b S ℓ W := by
    rw [hG', map_prod, windowGenericProduct]
    refine Finset.prod_congr rfl fun j hj => ?_
    simp only [map_mul, map_natCast, (hgo _ (hr1 j hj)).1, (hgo _ (hr2 j hj)).1]
  set ω : OE E' := ∏ j ∈ W, ((p : OE E') * og (j - (b : ℤ))) * ((p : OE E') * og j) with hω
  have hxG : x G' = NormFunctor.mkT E' K ω := by
    rw [hG', hω, map_prod, map_prod]
    refine Finset.prod_congr rfl fun j hj => ?_
    simp only [map_mul, map_natCast, (hgo _ (hr1 j hj)).2.1, (hgo _ (hr2 j hj)).2.1]
  intro t hvt ht
  obtain ⟨ot, hot⟩ := Ideal.Quotient.mk_surjective (x t)
  set M' := (2 * (W.card * (Na + Nb + 1 - 1)) + 1 + (Na + Nb + 1)) * ((2 * B + 2) * (B + 1)) with hM'
  have hvars : ∀ v ∈ ((G' * t) ^ M').vars, SpV E₀ v := by
    intro v hv
    refine vars_mul_forall _ _ _ ?_ hvt v (vars_pow _ _ hv)
    refine vars_prod_forall _ W _ fun j hj => ?_
    refine vars_mul_forall _ _ _ (vars_mul_forall _ _ _ (vars_natCast_forall _ _) ?_) (vars_mul_forall _ _ _ (vars_natCast_forall _ _) ?_)
    · exact hVar F p E₀ (a + b) S E ℓ _ _ hbase hℓ hsp (hgo _ (hr1 j hj)).1
    · exact hVar F p E₀ (a + b) S E ℓ _ _ hbase hℓ hsp (hgo _ (hr2 j hj)).1
  have hmem : ((G' * t) ^ M').map (integersInclusion E) ∈ Module.annihilator (HeckeRingGLAwayS p (a + b) S)
      (HeckeCohomologyGL p A (cong (a + b) S m' ⊓ AutomorphicCohomology.standardParabolic F (a + b) (insert a (σ.image (a + ·)))) k q) := by
    rw [map_pow, map_mul, hGmap]
    exact hann _ ht
  have hx0 := hkill _ hvars hmem
  rw [map_pow, map_mul, hxG, ← hot] at hx0
  have hz : NormFunctor.mkT E' K ((ω * ot) ^ M') = 0 := by rw [map_pow, map_mul]; exact hx0
  have hMpos : 0 < M' := by rw [hM']; positivity
  have hle : M' * (K' + 2 * W.card * (cg + 1)) ≤ K := by
    rw [hWc] at hM' ⊢
    refine le_trans ?_ hNK
    rw [hM', mul_assoc _ (2 * (2 * (a + b) + 2)) _]
    apply Nat.mul_le_mul_left
    nlinarith
  have hv := hVal p E' W (fun j => og (j - (b : ℤ))) og ot cg K K' M'
    (fun j hj => ⟨(hgo _ (hr1 j hj)).2.2, (hgo _ (hr2 j hj)).2.2⟩) hMpos hz hle
  show truncationReduction₂ E' hK (x t) = 0
  rw [← hot]
  exact hv

end FaceVariableSupport
end WeightedShifting
end
end
section
open NumberField MvPolynomial CategoryTheory groupCohomology
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace PrimePowerAnnihilation

theorem fn_kill {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Finset (Pl F)}
    (A : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) (k : ℕ) (f : ArithmeticGroupCohomology.Fn A (Ok p k)) : (p ^ k) • f = 0 :=
  ArithmeticGroupCohomology.Fn.ext (a := A) (N := Ok p k) fun g => by
    show (p ^ k) • ArithmeticGroupCohomology.Fn.val (a := A) (N := Ok p k) f g = 0
    obtain ⟨o, ho⟩ := Ideal.Quotient.mk_surjective (ArithmeticGroupCohomology.Fn.val (a := A) (N := Ok p k) f g)
    rw [← ho, ← map_nsmul, Ideal.Quotient.eq_zero_iff_mem, nsmul_eq_mul, Nat.cast_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem pkK : SatakeDivisibilityStatements.PkK := by
  intro F _ _ p _ n S A Γ k q hA t ht x
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ht
  rw [mul_smul]
  suffices h : ((p : HeckeRingGLAwayS p n S) ^ k) • x = 0 by rw [h, smul_zero]
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  induction x using groupCohomology_induction_on with
  | h z =>
    have hz : (p ^ k) • z = 0 := by
      apply (ModuleCat.mono_iff_injective (iCocycles (AutomorphicCohomology.coefficientModule A 1 ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype)) q)).1 inferInstance
      rw [map_nsmul, map_zero]
      funext g
      exact fn_kill A k _
    rw [← map_nsmul, hz, map_zero]

end PrimePowerAnnihilation
end WeightedShifting
end
end
section
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TruncationZeroCriterion
variable {p : ℕ} [Fact p.Prime]

theorem mkT_zero_iff {E' : Cf p} {K : ℕ} (o : OE E') : NormFunctor.mkT E' K o = 0 ↔ ‖(o : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ K := by
  show Ideal.Quotient.mk _ o = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · intro h
    have := LocalLiftingRing.norm_of_dvd h
    push_cast at this
    rwa [norm_pow] at this
  · intro h
    apply LocalLiftingRing.dvd_of_norm
    · push_cast; exact pow_ne_zero _ LocalLiftingRing.l_ne
    · push_cast; rwa [norm_pow]

theorem nilpotentProductValuationBound_holds : SatakeDivisibilityStatements.NilpotentProductValuationBound := by
  intro p _ E' W u₁ u₂ o cg K K' M hu hM hz hle
  rw [mkT_zero_iff] at hz ⊢
  by_contra hlt
  rw [not_le] at hlt
  set P := ‖(p : Ql p)‖ with hP
  have hP0 : 0 < P := norm_pos_iff.2 LocalLiftingRing.l_ne
  have hP1 : P ≤ 1 := LocalLiftingRing.norm_l.le
  have hω : P ^ (2 * W.card * (cg + 1)) ≤ ‖(((∏ j ∈ W, ((p : OE E') * u₁ j) * ((p : OE E') * u₂ j)) : OE E') : Ql p)‖ := by
    push_cast
    rw [norm_prod]
    calc P ^ (2 * W.card * (cg + 1)) = ∏ j ∈ W, (P * P ^ cg) * (P * P ^ cg) := by
          rw [Finset.prod_const, ← pow_succ', ← pow_two, ← pow_mul, ← pow_mul]; ring_nf
      _ ≤ ∏ j ∈ W, ‖((p : Ql p) * (u₁ j : Ql p)) * ((p : Ql p) * (u₂ j : Ql p))‖ := by
          apply Finset.prod_le_prod₀ (fun j _ => by positivity)
          intro j hj
          rw [norm_mul, norm_mul, norm_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hu j hj).1 hP0.le) (mul_le_mul_of_nonneg_left (hu j hj).2 hP0.le)
            (by positivity) (by positivity)
  push_cast at hz
  rw [norm_pow, norm_mul] at hz
  push_cast at hω
  have hωp : 0 < ‖∏ j ∈ W, (p : Ql p) * (u₁ j : Ql p) * ((p : Ql p) * (u₂ j : Ql p))‖ :=
    lt_of_lt_of_le (pow_pos hP0 _) hω
  have h1 : (P ^ (2 * W.card * (cg + 1)) * P ^ K') ^ M <
      (‖∏ j ∈ W, (p : Ql p) * (u₁ j : Ql p) * ((p : Ql p) * (u₂ j : Ql p))‖ * ‖(o : Ql p)‖) ^ M :=
    pow_lt_pow_left₀ (mul_lt_mul' hω hlt (by positivity) hωp) (by positivity) hM.ne'
  have h2 : P ^ K ≤ (P ^ (2 * W.card * (cg + 1)) * P ^ K') ^ M := by
    rw [← pow_add, ← pow_mul]
    exact pow_le_pow_of_le_one hP0.le hP1 (by
      calc (2 * W.card * (cg + 1) + K') * M = M * (K' + 2 * W.card * (cg + 1)) := by ring
        _ ≤ K := hle)
  linarith

end TruncationZeroCriterion
end WeightedShifting
end
end
section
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
namespace GaloisTraceStatements
def sH (F : Fld) {p : ℕ} [Fact p.Prime] (χ : G →* ℤ_[p]ˣ) : ↥(Gal F) →* ℤ_[p]ˣ := (χ.comp (Gal F).subtype) ^ 2
def TwistedGaloisTraceFunctions : Prop := ∀ (m : ℕ) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld)
  (E : Cf p) (R' R₂ : Rep m (Ol p)) (χ : G →* ℤ_[p]ˣ) (c : ℕ) (j₀ : ℤ) (M K : ℕ) (S : Finset (Pl F)) (E' : Cf p) (hE : E ≤ E')
  (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (J : ℤ → Type) (_ : ∀ j, Fintype (J j))
  (Xf : ∀ j, J j → GPt p ι E₀ (2 * m) S), 0 < m → UnitarySimilitudeShimura.Base F E₀ → FiniteDimensional ℚ_[p] E → IsCyc F χ →
  IsRep (Gal F) R' → IsRep (Gal F) R₂ →
  (∀ g ∈ Gal F, ∀ i i', (AutomorphyLiftingStatement.gen R' g).val i i' ∈ OE E ∧ (AutomorphyLiftingStatement.gen R₂ g).val i i' ∈ OE E) →
  OkS p S → IsIntegersAlgebraMap hE x → (∀ j i, UnrOff S (Xf j i).r) →
  (∀ j, j₀ ≤ j → j ≤ j₀ + 2 * m + 1 → KillP (SpV E₀) x ((galoisPointVanishingIdeal p ι (Xf j)).map (siegelSatake p m S j))) →
  HeckeValuesNearTrace E₀ c M x true R' → HeckeValuesNearTrace E₀ c M x false R₂ →
  ∃ t : ℕ → ↥(Gal F) → OE E', (∀ i ≤ 2 * m + 1, IdN (2 * m) K (t i)) ∧
    (∀ i ≤ 2 * m + 1, ∀ g, Cg p K ((1 - sQ (sH F χ) g) * ((t 0 g : Ql p) - t i g))
      ((1 - sQ (sH F χ) g ^ i) * ((t 0 g : Ql p) - t 1 g))) ∧
    (∀ g, ¬ Cg p (c + 1) (sQ (sH F χ) g) 1 → ∃ α β : Ql p,
      Cg p M α (sQ χ (g : G) ^ ((m : ℤ) + 2 * j₀) * (AutomorphyLiftingStatement.gen R' (g : G)).val.trace) ∧
      Cg p M β (AutomorphyLiftingStatement.gen R₂ (g : G)).val.trace ∧ ∀ i ≤ 1, Cg p K (t i g) (β + sQ (sH F χ) g ^ i * α)) ∧
    (∀ (w : Pl F) (P : Ideal Zb), w ∉ S → TameTaylorWilesSystems.Ov w P → ∀ g h : ↥(Gal F), (g : G) ∈ Ine P → ∀ i ≤ 1,
      Cg p K (t i (g * h)) (t i h)) ∧
    (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g h : ↥(Gal F), (g : G) ∈ Gal N → ∀ i ≤ 1, Cg p K (t i (g * h)) (t i h)) ∧
    ∀ (w : Pl F) (P : Ideal Zb) (φ : G) (hφ : IsFrob F P φ) (u : (FramedDeformation.Trc E' K)ˣ) (k i : ℕ), w ∉ S → UnitarySimilitudeShimura.SplitE E₀ w →
      TameTaylorWilesSystems.Ov w P → (u : FramedDeformation.Trc E' K) = (Ideal.absNorm w.asIdeal : ℕ) → i ≤ 2 * m + 1 →
      NormFunctor.mkT E' K (t i ⟨φ⁻¹ ^ k, pow_mem (inv_mem hφ.1) k⟩) =
        (u ^ ((k : ℤ) * ((m : ℤ) + 2 * j₀ + 2 * i)) : (FramedDeformation.Trc E' K)ˣ) *
          (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x w true)) ^ k).trace +
        (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x (cP w) false)) ^ k).trace
def GalTOf : Prop := FrobAp → FinOne → TwistedGaloisTraceFunctions
def RepresentationsFromTwistedTraces : Prop := ∀ (p : ℕ) [Fact p.Prime] (m a₀ : ℕ), 0 < m → ∃ e : ℕ, ∀ (H : Type) [Group H] (c : ℕ) (E : Cf p)
  (s : H →* ℤ_[p]ˣ) (σ : H) (R' R₂ : H →* Matrix (Fin m) (Fin m) (OE E)) (g₁ g₂ : Fin m × Fin m → H),
  (∀ e : ℕ, 0 < e → s σ ^ e ≠ 1) → ¬ Cg p (c + 1) (sQ s σ) 1 → ¬ Cg p (c + 1) (sQ s (σ * σ)) 1 →
  (∀ k, s (g₁ k) = 1 ∧ s (g₂ k) = 1) → GramDetValuationLe R' a₀ g₁ → GramDetValuationLe R₂ a₀ g₂ →
  ∀ M K' : ℕ, e ≤ M → ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ (E' : Cf p), E ≤ E' → ∀ t : ℕ → H → OE E',
    (∀ i ≤ 2 * m + 1, IdN (2 * m) K (t i)) →
    (∀ i ≤ 2 * m + 1, ∀ g, Cg p K ((1 - sQ s g) * ((t 0 g : Ql p) - t i g)) ((1 - sQ s g ^ i) * ((t 0 g : Ql p) - t 1 g))) →
    (∀ g, ¬ Cg p (c + 1) (sQ s g) 1 → ∃ α β : Ql p, Cg p M α (((R' g).trace : OE E) : Ql p) ∧
      Cg p M β (((R₂ g).trace : OE E) : Ql p) ∧ ∀ i ≤ 1, Cg p K (t i g) (β + sQ s g ^ i * α)) →
    ∃ ρ ρ₂ : H →* Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K'),
      (∀ i ≤ 2 * m + 1, ∀ g, ∃ o : OE E', (o : Ql p) = sQ s g ∧
        NormFunctor.mkT E' K' (t i g) = (ρ₂ g).trace + NormFunctor.mkT E' K' o ^ i * (ρ g).trace) ∧
      (∀ g i i', ∃ o : OE E', NormFunctor.mkT E' K' o = ρ g i i' ∧ Cg p (M - e) o ((R' g i i' : OE E) : Ql p)) ∧
      (∀ g i i', ∃ o : OE E', NormFunctor.mkT E' K' o = ρ₂ g i i' ∧ Cg p (M - e) o ((R₂ g i i' : OE E) : Ql p)) ∧
      ∀ g g', Cg p K (sQ s g) (sQ s g') → (∀ i ≤ 1, ∀ h, Cg p K (t i (g * h)) (t i (g' * h))) → ρ g = ρ g' ∧ ρ₂ g = ρ₂ g'
def RecAOf : Prop := SepLim → DefMat → RepresentationsFromTwistedTraces
def CharpolyFromTracesWithLoss : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ), ∃ f : ℕ, ∀ (L K K' : ℕ) (hK : K' ≤ K) (E' : Cf p)
  (Y : Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (P : Polynomial (FramedDeformation.Trc E' K)) (d : ℕ → OE E'), K' + L + f ≤ K →
  P.Monic → P.natDegree = m → (∀ k, 1 ≤ k → k ≤ m → ‖(p : Ql p)‖ ^ L ≤ ‖(d k : Ql p)‖) →
  (∀ k, 1 ≤ k → k ≤ m → NormFunctor.mkT E' K (d k) * ((Y ^ k).trace - (companionMatrix₂ m P ^ k).trace) = 0) →
  Y.charpoly.map (truncationReduction₂ E' hK) = P.map (truncationReduction₂ E' hK)
def CharpolyFromTracesOfNewton : Prop := NewtonPowerSumsCharpolyWithLoss → CharpolyFromTracesWithLoss
def CmpTr : Prop := ∀ (A : Type) [CommRing A] (m q : ℕ) (t : ℕ → A), 0 < m → (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m q t)).trace = t 1
def Glue : Prop := TwistedGaloisTraceFunctions → RepresentationsFromTwistedTraces → CharpolyFromTracesWithLoss → CmpTr → LGp
theorem lGp_of_sub (hg : Glue) (ht : GalTOf) (hr : RecAOf) (hc : CharpolyFromTracesOfNewton) (hm : CmpTr) : LocalGlobalPointOfInputs :=
  fun hA hO hS hD hN => hg (ht hA hO) (hr hS hD) (hc hN) hm
end GaloisTraceStatements
end WeightedShifting
end
end
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace WeightedShifting
namespace CompanionMatrixTrace
theorem hpoly_coeff_pred {A : Type} [CommRing A] (m q : ℕ) (t : ℕ → A) (hm : 0 < m) :
    (UnitarySimilitudeShimura.hpoly m q t).coeff (m - 1) = -t 1 := by
  unfold UnitarySimilitudeShimura.hpoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro j hj hj1
    rw [if_neg]
    intro h
    apply hj1
    have := Finset.mem_range.1 hj
    omega
  · intro h
    exfalso
    apply h
    simp only [Finset.mem_range]
    omega
theorem trace_companionMatrix {A : Type} [CommRing A] (m : ℕ) (P : Polynomial A) (hm : 0 < m) :
    (companionMatrix₂ m P).trace = -P.coeff (m - 1) := by
  unfold Matrix.trace companionMatrix₂
  rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
  · simp only [Matrix.diag, Matrix.of_apply]
    rw [if_pos (by show m - 1 + 1 = m; omega)]
  · intro i _ hi
    simp only [Matrix.diag, Matrix.of_apply]
    rw [if_neg, if_neg]
    · omega
    · intro h
      apply hi
      ext
      show (i : ℕ) = m - 1
      omega
  · intro h
    exact absurd (Finset.mem_univ _) h
end CompanionMatrixTrace
theorem cmpTr_holds : GaloisTraceStatements.CmpTr := by
  intro A _ m q t hm
  rw [CompanionMatrixTrace.trace_companionMatrix m _ hm, CompanionMatrixTrace.hpoly_coeff_pred m q t hm, neg_neg]
end WeightedShifting
end
end
section
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace CongruenceTwistCharacter
variable {p : ℕ} [Fact p.Prime]
theorem cg_mono {K K' : ℕ} {x y : Ql p} (h : Cg p K x y) (hK : K' ≤ K) : Cg p K' x y :=
  h.trans (pow_le_pow_of_le_one (norm_nonneg _) LocalLiftingRing.norm_l.le hK)
theorem cg_trans {K : ℕ} {x y z : Ql p} (h1 : Cg p K x y) (h2 : Cg p K y z) : Cg p K x z := by
  unfold Cg at *
  have : x - z = (x - y) + (y - z) := by ring
  rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
theorem cg_symm {K : ℕ} {x y : Ql p} (h : Cg p K x y) : Cg p K y x := by
  unfold Cg at *; rwa [norm_sub_rev]
theorem cg_refl (K : ℕ) (x : Ql p) : Cg p K x x := by
  unfold Cg; rw [sub_self, norm_zero]; positivity
theorem cg_mul_left {K : ℕ} {x y u : Ql p} (h : Cg p K x y) (hu : ‖u‖ ≤ 1) : Cg p K (u * x) (u * y) := by
  unfold Cg at *
  rw [← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans h
theorem mkT_eq {E' : Cf p} {K : ℕ} (o o' : OE E') (h : Cg p K o o') : NormFunctor.mkT E' K o = NormFunctor.mkT E' K o' := by
  show Ideal.Quotient.mk _ o = Ideal.Quotient.mk _ o'
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  apply LocalLiftingRing.dvd_of_norm
  · push_cast; exact pow_ne_zero _ LocalLiftingRing.l_ne
  · push_cast; rw [norm_pow]; exact h
theorem sQ_norm {H : Type} [Group H] (s : H →* ℤ_[p]ˣ) (g : H) : ‖sQ s g‖ ≤ 1 := by
  unfold sQ; rw [PadicAlgCl.norm_extends]; exact PadicInt.norm_le_one _
theorem sQ_mem {H : Type} [Group H] (E' : Cf p) (s : H →* ℤ_[p]ˣ) (g : H) : ∃ o : OE E', (o : Ql p) = sQ s g :=
  ⟨⟨sQ s g, LocalLiftingRing.mem_coefficientRing_iff.2 ⟨IntermediateField.algebraMap_mem E' _, sQ_norm s g⟩⟩, rfl⟩
theorem sQ_mul {H : Type} [Group H] (s : H →* ℤ_[p]ˣ) (g h : H) : sQ s (g * h) = sQ s g * sQ s h := by
  unfold sQ; rw [map_mul, Units.val_mul, PadicInt.coe_mul, map_mul]
end CongruenceTwistCharacter
end WeightedShifting
end
end
section
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace MatrixReductionTrace
open CongruenceTwistCharacter
variable {p : ℕ} [Fact p.Prime]
def truncationReductionMatrix {E' : Cf p} {m K' K : ℕ} (h : K' ≤ K) :
    Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K) →* Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K') :=
  (truncationReduction₂ E' h).mapMatrix.toMonoidHom
theorem truncationReduction_mk₃ {E' : Cf p} {K' K : ℕ} (h : K' ≤ K) (o : OE E') : truncationReduction₂ E' h (NormFunctor.mkT E' K o) = NormFunctor.mkT E' K' o := rfl
theorem trace_truncationReductionMatrix {E' : Cf p} {m K' K : ℕ} (h : K' ≤ K) (A : Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) :
    (truncationReductionMatrix h A).trace = truncationReduction₂ E' h A.trace := by
  simp [Matrix.trace, truncationReductionMatrix, map_sum]
end MatrixReductionTrace
open CongruenceTwistCharacter MatrixReductionTrace in
theorem recAOf_holds : GaloisTraceStatements.RecAOf := by
  intro hS hD p _ m a₀ hm
  obtain ⟨eS, hS'⟩ := hS p m a₀ hm
  obtain ⟨eD, hD'⟩ := hD p m a₀ hm
  refine ⟨eS + eD, ?_⟩
  intro H _ c E s σ R' R₂ g₁ g₂ hσ1 hσ2 hσ3 hg hG1 hG2 M K' hM
  obtain ⟨K₀, hK₀⟩ := hS' H c E s σ R' R₂ g₁ g₂ hσ1 hσ2 hσ3 hg hG1 hG2 M (K' + M + eD) (by omega)
  refine ⟨K₀, fun K hK E' hE t h1 h2 h3 => ?_⟩
  obtain ⟨a, b, ha, hb, hab, hinv⟩ := hK₀ K hK E' hE t h1 h2 h3
  obtain ⟨ρa, hρa1, hρa2, hρa3⟩ := hD' H E R' g₁ hG1 E' hE (K' + M + eD) (M - eS) a (by omega) (by omega) ha
  obtain ⟨ρb, hρb1, hρb2, hρb3⟩ := hD' H E R₂ g₂ hG2 E' hE (K' + M + eD) (M - eS) b (by omega) (by omega) hb
  have hKK : K' ≤ K' + M + eD - eD := by omega
  have hMe : M - eS - eD = M - (eS + eD) := by omega
  refine ⟨(truncationReductionMatrix hKK).comp ρa, (truncationReductionMatrix hKK).comp ρb, ?_, ?_, ?_, ?_⟩
  · intro i hi g
    obtain ⟨o, ho⟩ := sQ_mem E' s g
    refine ⟨o, ho, ?_⟩
    simp only [MonoidHom.comp_apply, trace_truncationReductionMatrix, hρa1, hρb1, truncationReduction_mk₃]
    rw [← map_pow, ← map_mul, ← map_add]
    apply mkT_eq
    have := hab i hi g
    push_cast
    rw [ho]
    exact cg_mono this (by omega)
  · intro g i i'
    obtain ⟨o, ho1, ho2⟩ := hρa2 g i i'
    refine ⟨o, ?_, hMe ▸ ho2⟩
    show _ = truncationReduction₂ E' hKK (ρa g i i')
    rw [← ho1, truncationReduction_mk₃]
  · intro g i i'
    obtain ⟨o, ho1, ho2⟩ := hρb2 g i i'
    refine ⟨o, ?_, hMe ▸ ho2⟩
    show _ = truncationReduction₂ E' hKK (ρb g i i')
    rw [← ho1, truncationReduction_mk₃]
  · intro g g' hs ht
    have key : ∀ h, Cg p K (sQ s (g * h)) (sQ s (g' * h)) ∧
        ∀ i ≤ 1, ∀ h', Cg p K (t i (g * h * h')) (t i (g' * h * h')) := by
      intro h
      refine ⟨?_, fun i hi h' => ?_⟩
      · rw [sQ_mul, sQ_mul, mul_comm (sQ s g), mul_comm (sQ s g')]
        exact cg_mul_left hs (sQ_norm s h)
      · rw [mul_assoc, mul_assoc]
        exact ht i hi (h * h')
    have hA : ρa g = ρa g' := hρa3 g g' fun h => (hinv (g * h) (g' * h) (key h).1 (key h).2).1
    have hB : ρb g = ρb g' := hρb3 g g' fun h => (hinv (g * h) (g' * h) (key h).1 (key h).2).2
    simp only [MonoidHom.comp_apply, hA, hB]
    exact ⟨trivial, trivial⟩
end WeightedShifting
end
end
section
open Polynomial
noncomputable section
namespace WeightedShifting
namespace CompanionCharpolyMonic
theorem root_pow_eq {A : Type} [CommRing A] (P : A[X]) (hP : P.Monic) :
    AdjoinRoot.root P ^ P.natDegree =
      -∑ i ∈ Finset.range P.natDegree, P.coeff i • AdjoinRoot.root P ^ i := by
  have h0 : aeval (AdjoinRoot.root P)
      (X ^ P.natDegree + ∑ i ∈ Finset.range P.natDegree, C (P.coeff i) * X ^ i) = 0 := by
    rw [← hP.as_sum, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simp only [map_add, map_sum, map_mul, map_pow, aeval_X, aeval_C] at h0
  rw [eq_neg_iff_add_eq_zero]
  convert h0 using 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def]
theorem charpoly_companionMatrix {A : Type} [CommRing A] (m : ℕ) (P : A[X]) (hP : P.Monic) (hd : P.natDegree = m) :
    (companionMatrix₂ m P).charpoly = P := by
  nontriviality A
  subst hd
  have hdim : (AdjoinRoot.powerBasis' hP).dim = P.natDegree := AdjoinRoot.powerBasis'_dim hP
  let b := (AdjoinRoot.powerBasis' hP).basis.reindex (finCongr hdim)
  have hb : ∀ j : Fin P.natDegree, b j = AdjoinRoot.root P ^ (j : ℕ) := by
    intro j
    simp [b, Module.Basis.reindex_apply, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
  have hC : companionMatrix₂ P.natDegree P = Algebra.leftMulMatrix b (AdjoinRoot.root P) := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, hb, ← pow_succ']
    unfold companionMatrix₂
    simp only [Matrix.of_apply]
    split_ifs with h1 h2
    · have e : AdjoinRoot.root P ^ ((j : ℕ) + 1) = ∑ k : Fin P.natDegree, (-P.coeff k) • b k := by
        rw [h1, root_pow_eq P hP, ← Finset.sum_neg_distrib]
        rw [← Fin.sum_univ_eq_sum_range (fun k => -(P.coeff k • AdjoinRoot.root P ^ k))]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hb, neg_smul]
      rw [e, b.repr_sum_self]
    · have e : AdjoinRoot.root P ^ ((j : ℕ) + 1) = b ⟨(j : ℕ) + 1, by omega⟩ := (hb ⟨(j : ℕ) + 1, by omega⟩).symm
      rw [e, b.repr_self, Finsupp.single_apply, if_pos]
      exact Fin.ext h2.symm
    · have e : AdjoinRoot.root P ^ ((j : ℕ) + 1) = b ⟨(j : ℕ) + 1, by omega⟩ := (hb ⟨(j : ℕ) + 1, by omega⟩).symm
      rw [e, b.repr_self, Finsupp.single_apply, if_neg]
      intro h
      exact h2 (congrArg Fin.val h).symm
  rw [hC]
  set M := Algebra.leftMulMatrix b (AdjoinRoot.root P) with hM
  have h0 : aeval M M.charpoly = 0 := Matrix.aeval_self_charpoly M
  have h1 : Algebra.leftMulMatrix b (aeval (AdjoinRoot.root P) M.charpoly) = 0 := by
    rw [← aeval_algHom_apply]; exact h0
  have h2 : aeval (AdjoinRoot.root P) M.charpoly = 0 :=
    Algebra.leftMulMatrix_injective b (by simpa using h1)
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at h2
  exact eq_of_monic_of_dvd_of_natDegree_le hP (Matrix.charpoly_monic M) h2 (by simp)
end CompanionCharpolyMonic
end WeightedShifting
end
end
section
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ReductionTraceMap
variable {p : ℕ} [Fact p.Prime]
theorem mkT_zero_iff {E' : Cf p} {K : ℕ} (o : OE E') : NormFunctor.mkT E' K o = 0 ↔ ‖(o : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ K := by
  show Ideal.Quotient.mk _ o = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · intro h
    have := LocalLiftingRing.norm_of_dvd h
    push_cast at this
    rwa [norm_pow] at this
  · intro h
    apply LocalLiftingRing.dvd_of_norm
    · push_cast; exact pow_ne_zero _ LocalLiftingRing.l_ne
    · push_cast; rwa [norm_pow]
theorem truncationReduction_truncationReduction₃ {E' : Cf p} {K₂ K₁ K : ℕ} (h1 : K₁ ≤ K) (h2 : K₂ ≤ K₁) (h3 : K₂ ≤ K) (z : FramedDeformation.Trc E' K) :
    truncationReduction₂ E' h2 (truncationReduction₂ E' h1 z) = truncationReduction₂ E' h3 z := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl
theorem kill {E' : Cf p} {K₁ L K : ℕ} (hK : K₁ + L ≤ K) (h1 : K₁ ≤ K) (d : OE E') (hd : ‖(p : Ql p)‖ ^ L ≤ ‖(d : Ql p)‖)
    (z : FramedDeformation.Trc E' K) (h : NormFunctor.mkT E' K d * z = 0) : truncationReduction₂ E' h1 z = 0 := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  show NormFunctor.mkT E' K₁ y = 0
  have h' : NormFunctor.mkT E' K (d * y) = 0 := by rw [map_mul]; exact h
  rw [mkT_zero_iff] at h' ⊢
  push_cast at h'
  rw [norm_mul] at h'
  have hp0 : 0 < ‖(p : Ql p)‖ := norm_pos_iff.2 LocalLiftingRing.l_ne
  have hdp : 0 < ‖(d : Ql p)‖ := lt_of_lt_of_le (pow_pos hp0 L) hd
  have hK' : ‖(p : Ql p)‖ ^ K ≤ ‖(p : Ql p)‖ ^ (K₁ + L) := pow_le_pow_of_le_one (norm_nonneg _) LocalLiftingRing.norm_l.le hK
  rw [pow_add] at hK'
  have : ‖(d : Ql p)‖ * ‖(y : Ql p)‖ ≤ ‖(d : Ql p)‖ * ‖(p : Ql p)‖ ^ K₁ := by
    calc _ ≤ _ := h'
      _ ≤ _ := hK'
      _ ≤ ‖(p : Ql p)‖ ^ K₁ * ‖(d : Ql p)‖ := mul_le_mul_of_nonneg_left hd (pow_nonneg (norm_nonneg _) _)
      _ = _ := mul_comm _ _
  exact le_of_mul_le_mul_left this hdp
theorem norm_nat_ge (n : ℕ) (hn : 0 < n) : ‖(p : Ql p)‖ ^ n ≤ ‖(n : Ql p)‖ := by
  obtain ⟨e, n', hn', he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p (Fact.out : p.Prime).ne_one
  have hpe : p ^ e ≤ n := Nat.le_of_dvd hn ⟨n', he⟩
  have hlt : e < p ^ e := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have hn1 : 1 ≤ ‖(n' : Ql p)‖ := by
    have : (n' : Ql p) = ((n' : ℚ_[p]) : Ql p) := by simp
    rw [this, PadicAlgCl.norm_extends]
    exact not_lt.1 fun h => hn' (Padic.norm_natCast_lt_one_iff.1 h)
  have hcast : (n : Ql p) = (p : Ql p) ^ e * (n' : Ql p) := by rw [he]; push_cast; ring
  rw [hcast, norm_mul, norm_pow]
  calc ‖(p : Ql p)‖ ^ n ≤ ‖(p : Ql p)‖ ^ e := pow_le_pow_of_le_one (norm_nonneg _) LocalLiftingRing.norm_l.le (by omega)
    _ ≤ _ := le_mul_of_one_le_right (pow_nonneg (norm_nonneg _) _) hn1
theorem tr_map {A B : Type} [CommRing A] [CommRing B] {m : ℕ} (f : A →+* B) (M : Matrix (Fin m) (Fin m) A) :
    (M.map f).trace = f M.trace := by
  simp [Matrix.trace, map_sum]
end ReductionTraceMap
end WeightedShifting
end
end
section
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
open ReductionTraceMap in
theorem charpolyFromTracesOfNewton_holds : GaloisTraceStatements.CharpolyFromTracesOfNewton := by
  intro hN p _ m
  refine ⟨m * m.factorial, ?_⟩
  intro L K K' hK E' Y P d hKL hP hd hdn hY
  have h1 : K' + m * m.factorial ≤ K := by omega
  have e : ∀ (A : Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (k : ℕ),
      A.map (truncationReduction₂ E' h1) ^ k = (A ^ k).map (truncationReduction₂ E' h1) := fun A k => (map_pow (truncationReduction₂ E' h1).mapMatrix A k).symm
  have htr : ∀ k, 1 ≤ k → k ≤ m →
      ((Y.map (truncationReduction₂ E' h1)) ^ k).trace = (((companionMatrix₂ m P).map (truncationReduction₂ E' h1)) ^ k).trace := by
    intro k hk1 hk2
    have h := kill (K₁ := K' + m * m.factorial) (L := L) (by omega) h1 (d k) (hdn k hk1 hk2) _ (hY k hk1 hk2)
    rw [map_sub, sub_eq_zero] at h
    rw [e, e, tr_map, tr_map, h]
  have hc := hN (FramedDeformation.Trc E' (K' + m * m.factorial)) m _ _ htr
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_map]
  have hci := hc i
  rw [Matrix.charpoly_map, Matrix.charpoly_map, CompanionCharpolyMonic.charpoly_companionMatrix m P hP hd, Polynomial.coeff_map,
    Polynomial.coeff_map, ← map_sub] at hci
  have hd' : NormFunctor.mkT E' (K' + m * m.factorial) ((m.factorial : OE E') ^ m) *
      truncationReduction₂ E' h1 (Y.charpoly.coeff i - P.coeff i) = 0 := by
    rw [map_pow, map_natCast]; exact hci
  have hnorm : ‖(p : Ql p)‖ ^ (m * m.factorial) ≤ ‖(((m.factorial : OE E') ^ m : OE E') : Ql p)‖ := by
    push_cast
    rw [norm_pow, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) (norm_nat_ge _ (Nat.factorial_pos m)) m
  have h := kill (K₁ := K') (L := m * m.factorial) le_rfl (by omega) _ hnorm _ hd'
  rw [truncationReduction_truncationReduction₃ _ _ hK, map_sub, sub_eq_zero] at h
  exact h
end WeightedShifting
end
end
section
namespace WeightedShifting
theorem lGp_of (hg : GaloisTraceStatements.Glue) (ht : GaloisTraceStatements.GalTOf) : LocalGlobalPointOfInputs :=
  GaloisTraceStatements.lGp_of_sub hg ht recAOf_holds charpolyFromTracesOfNewton_holds cmpTr_holds
end WeightedShifting
end
