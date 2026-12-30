import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GlobalReciprocity
section
open scoped NumberField Polynomial Matrix Pointwise Kronecker
open Polynomial NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace RegularReciprocity
open St
def GalP (F : Fld) : Subgroup AbsGaloisRat := Gal F ⊔ Subgroup.closure {c | IsComplexConjugationElement c}
def Stable (H : Subgroup AbsGaloisRat) (L : Fld) : Prop := ∀ s ∈ H, ∀ x ∈ L, s x ∈ L
def GalChain (F L : Fld) : Prop := Relation.ReflTransGen (fun E E' : Fld => E ≤ E' ∧ Stable (Gal E) E') F L
def IsPrimeGaloisStep (E E' : Fld) : Prop := E ≤ E' ∧ Stable (Gal E) E' ∧ ((Gal E').relIndex (Gal E)).Prime
abbrev IsFiniteOverRat (k : Fld) : Prop := FiniteDimensional ℚ k
def Nice (k : Fld) : Prop := ∃ _ : NumberField k, IsTotallyRealOrCM k
def IsCMNumberField₂ (k : Fld) : Prop := ∃ _ : NumberField k, IsCMField k
def IsTotallyRealNumberField (k : Fld) : Prop := ∃ _ : NumberField k, IsTotallyReal k
def AEv (q : Ideal Zb → Prop) : Prop := ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → q P
def resDeg (k : Fld) (P : Ideal Zb) : ℕ := Nat.log (qN ⊥ P) (qN k P)
def Reps (k K : Fld) {I : Type} (x : I → AbsGaloisRat) : Prop := (∀ i, x i ∈ Gal k) ∧ ∀ g ∈ Gal k, ∃! i, (x i)⁻¹ * g ∈ Gal K
def Moves (s : AbsGaloisRat) (k k' : Fld) : Prop := ∀ g, g ∈ Gal k' ↔ s⁻¹ * g * s ∈ Gal k
def ImSplit (q : ℕ) (E : Fld) : Prop := IsCMNumberField₂ E ∧ Module.finrank ℚ E = 2 ∧
  ∀ P : Ideal Zb, P.IsMaximal → (q : Zb) ∈ P → DecompositionGroupAt P ≤ Gal E
def IsConstantSignCharacter (k : Fld) (η : AbsGaloisRat → ℂˣ) : Prop := (∀ a ∈ GalP k, ∀ b ∈ GalP k, η (a * b) = η a * η b) ∧
  (∃ N : Fld, IsFiniteOverRat N ∧ k ≤ N ∧ ∀ g ∈ Gal N, η g = 1) ∧ ∀ c c', IsComplexConjugationElement c → IsComplexConjugationElement c' → η c = η c'
variable {p n m : ℕ} [Fact p.Prime]
abbrev HTw (p : ℕ) [Fact p.Prime] : Type := (Qb →+* Ql p) → Multiset ℤ
def trc (ρ : Rep p n) (g : AbsGaloisRat) : Ql p := (ρ g).val.trace
def StrIrr (F : Fld) (ρ : Rep p n) : Prop := ∀ L : Fld, F ≤ L → IsFiniteOverRat L → Irr L ρ
def IsSymmetricPairingPolarised (F : Fld) (ρ : Rep p n) : Prop := ∀ c, IsComplexConjugationElement c → ∃ X : GL (Fin n) (Ql p), X.valᵀ = X.val ∧
  ∀ g ∈ Gal F, (ρ g).valᵀ * X.val * (ρ (c * g * c)).val = (eps p g)⁻¹ ^ (n - 1) • X.val
def chRep (χ : AbsGaloisRat → (Ql p)ˣ) : Rep p 1 := fun g => Matrix.GeneralLinearGroup.scalar (Fin 1) (χ g)
def twRep (χ : AbsGaloisRat → (Ql p)ˣ) (ρ : Rep p n) : Rep p n := fun g => Matrix.GeneralLinearGroup.scalar (Fin n) (χ g) * ρ g
def IsTens (H : Subgroup AbsGaloisRat) (ρ : Rep p n) (σ : Rep p m) (τ : Rep p (n * m)) : Prop :=
  ∀ g ∈ H, (τ g).val = Matrix.reindex finProdFinEquiv finProdFinEquiv ((ρ g).val ⊗ₖ (σ g).val)
def IsDual (H : Subgroup AbsGaloisRat) (ρ τ : Rep p n) : Prop := ∀ g ∈ H, (τ g).val = (ρ g)⁻¹.valᵀ
def conjugateRep (s : AbsGaloisRat) (ρ : Rep p n) : Rep p n := fun g => ρ (s⁻¹ * g * s)
def IsSum {I : Type} (H : Subgroup AbsGaloisRat) (ρ : Rep p n) {d : I → ℕ} (σ : ∀ i, Rep p (d i)) : Prop :=
  ∃ e : (Fin n → Ql p) ≃ₗ[Ql p] ∀ i, Fin (d i) → Ql p, ∀ g ∈ H, ∀ v i, e ((ρ g).val *ᵥ v) i = (σ i g).val *ᵥ e v i
def IsInd (k K : Fld) {I : Type} (x : I → AbsGaloisRat) (σ : Rep p m) (r : Rep p n) : Prop := Reps k K x ∧
  ∃ e : (Fin n → Ql p) ≃ₗ[Ql p] I → Fin m → Ql p, ∀ g ∈ Gal k, ∀ v i i', (x i)⁻¹ * g * x i' ∈ Gal K →
    e ((r g).val *ᵥ v) i = (σ ((x i)⁻¹ * g * x i')).val *ᵥ e v i'
structure Geo (k : Kind) (F : Fld) (μ : HTw p) (ρ : Rep p n) : Prop where
  rep : IsRep F ρ
  unr : IsUnramifiedAlmostEverywhere F ρ
  loc : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → LocAt k F P ρ ∧
    ∀ j, Ind j P → IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) ∧ HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) 1 (μ j)
  card : ∀ j, (μ j).card = n
theorem regGeom_iff {k : Kind} {F : Fld} {μ : HTw p} {ρ : Rep p n} : RegGeom k F μ ρ ↔ Geo k F μ ρ ∧ ∀ j, (μ j).Nodup :=
  ⟨fun h => ⟨⟨h.rep, h.unr, h.loc, fun j => (h.reg j).2⟩, fun j => (h.reg j).1⟩,
    fun h => ⟨h.1.rep, h.1.unr, h.1.loc, fun j => ⟨h.2 j, h.1.card j⟩⟩⟩
def pairwiseSums {A : Type} [Add A] (s t : Multiset A) : Multiset A := s.bind fun a => t.map (a + ·)
def PolTr (k : Fld) (ι : Ql p ≃+* ℂ) (w : ℤ) (η : AbsGaloisRat → ℂˣ) (ρ : Rep p n) : Prop :=
  ∀ c, IsComplexConjugationElement c → ∀ g ∈ Gal k, trc ρ (c * g * c) = eps p g ^ (-w) * ι.symm (η g) * trc ρ g⁻¹
def PolIf (b : Prop) (k : Fld) (ι : Ql p ≃+* ℂ) (ρ : Rep p n) : Prop := b → ∃ w η, IsConstantSignCharacter k η ∧ PolTr k ι w η ρ

def ForAllPrimes (Q : ∀ (p : ℕ) [Fact p.Prime], Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime], Q p
def GeometricRestriction : Prop := ForAllPrimes fun p _ => ∀ n k (F L : Fld) (μ : HTw p) (ρ : Rep p n), IsFiniteOverRat L → F ≤ L → Geo k F μ ρ → Geo k L μ ρ
def GeometricIsoInvariance : Prop := ForAllPrimes fun p _ => ∀ n k (F : Fld) (μ : HTw p) (ρ ρ' : Rep p n), IsFiniteOverRat F → Iso F ρ ρ' → Geo k F μ ρ → Geo k F μ ρ'
def GeometricDescent : Prop := ForAllPrimes fun p _ => ∀ n k (F L : Fld) (μ : HTw p) (ρ : Rep p n), IsFiniteOverRat L → F ≤ L → IsRep F ρ → Geo k L μ ρ → Geo k F μ ρ
def GeometricConjugation : Prop := ForAllPrimes fun p _ => ∀ n k (F F' : Fld) (s : AbsGaloisRat) (μ : HTw p) (ρ : Rep p n), IsFiniteOverRat F → IsFiniteOverRat F' → Moves s F F' → Geo k F μ ρ →
  Geo k F' (fun j => μ (j.comp (s : Qb →+* Qb))) (conjugateRep s ρ)
def HodgeTateWeightsUnique₂ : Prop := ForAllPrimes fun p _ => ∀ n k k' (F : Fld) (μ μ' : HTw p) (ρ : Rep p n), IsFiniteOverRat F → Geo k F μ ρ → Geo k' F μ' ρ → μ = μ' ∧
  ∀ j j' : Qb →+* Ql p, (∀ x ∈ F, j x = j' x) → μ j = μ j'
def GeometricDirectSum : Prop := ForAllPrimes fun p _ => ∀ n k (F : Fld) (I : Type) [Fintype I] (d : I → ℕ) (ν : I → HTw p) (ρ : Rep p n) (σ : ∀ i, Rep p (d i)),
  IsFiniteOverRat F → IsSum (Gal F) ρ σ → (∀ i, Geo k F (ν i) (σ i)) → Geo k F (fun j => ∑ i, ν i j) ρ
def GeometricSummands (k : Kind) : Prop := ForAllPrimes fun p _ => ∀ n (F : Fld) (I : Type) [Fintype I] (d : I → ℕ) (μ : HTw p) (ρ : Rep p n)
  (σ : ∀ i, Rep p (d i)), IsFiniteOverRat F → IsSum (Gal F) ρ σ → Geo k F μ ρ → ∃ ν : I → HTw p, ∀ i, Geo k F (ν i) (σ i)
def GeometricTensorProduct : Prop := ForAllPrimes fun p _ => ∀ n m k (F : Fld) (μ ν : HTw p) (ρ : Rep p n) (σ : Rep p m) (τ : Rep p (n * m)), IsFiniteOverRat F →
  IsTens (Gal F) ρ σ τ → Geo k F μ ρ → Geo k F ν σ → Geo k F (fun j => pairwiseSums (μ j) (ν j)) τ
def GeometricDual : Prop := ForAllPrimes fun p _ => ∀ n k (F : Fld) (μ : HTw p) (ρ τ : Rep p n), IsFiniteOverRat F → IsDual (Gal F) ρ τ → Geo k F μ ρ →
  Geo k F (fun j => (μ j).map (- ·)) τ
def GeometricKindImplications : Prop := ForAllPrimes fun p _ => ∀ n k (F : Fld) (μ : HTw p) (ρ : Rep p n), IsFiniteOverRat F →
  (Geo .pcr F μ ρ → Geo k F μ ρ) ∧ (Geo k F μ ρ → Geo .dR F μ ρ)
def HTwist : Prop := ForAllPrimes fun p _ => (∀ n k (F : Fld) (μ : HTw p) (a : (Qb →+* Ql p) → ℤ) (χ : AbsGaloisRat → (Ql p)ˣ) (ρ : Rep p n), IsFiniteOverRat F →
    Geo .pcr F (fun j => {a j}) (chRep χ) → Geo k F μ ρ → Geo k F (fun j => (μ j).map (· + a j)) (twRep χ ρ)) ∧
  ∀ (F N : Fld) (a : ℤ) (χ : AbsGaloisRat → (Ql p)ˣ), IsFiniteOverRat N → F ≤ N → (∀ g ∈ Gal F, ∀ h ∈ Gal F, χ (g * h) = χ g * χ h) →
    (∀ g ∈ Gal N, (χ g : Ql p) = eps p g ^ a) → Geo .pcr F (fun _ => {-a}) (chRep χ)
def DeRhamCharacterPotCrystalline : Prop := ForAllPrimes fun p _ => ∀ (F : Fld) (μ : HTw p) (ρ : Rep p 1), IsFiniteOverRat F → Geo .dR F μ ρ → Geo .pcr F μ ρ
def HCharR : Prop := ForAllPrimes fun p _ => ∀ (F : Fld) (μ : HTw p) (χ : AbsGaloisRat → (Ql p)ˣ), IsTotallyRealNumberField F → Geo .dR F μ (chRep χ) →
  ∃ (a : ℤ) (N : Fld), IsFiniteOverRat N ∧ F ≤ N ∧ ∀ g ∈ Gal N, (χ g : Ql p) = eps p g ^ a
def ThetaP : Prop := ForAllPrimes fun p _ => ∀ (F E : Fld) (μ : HTw p) (χ : AbsGaloisRat → (Ql p)ˣ), IsCMNumberField₂ F → ImSplit p E → E ≤ F →
  (∀ a ∈ GalP F, ∀ b ∈ GalP F, χ (a * b) = χ a * χ b) → (∀ c c', IsComplexConjugationElement c → IsComplexConjugationElement c' → χ c = χ c') → Geo .dR F μ (chRep χ) →
  ∃ (θ : AbsGaloisRat → (Ql p)ˣ) (a : (Qb →+* Ql p) → ℤ), Geo .pcr F (fun j => {a j}) (chRep θ) ∧
    ∀ c, IsComplexConjugationElement c → ∀ g ∈ Gal F, θ g * θ (c * g * c) = χ g
def ThetaW : Prop := ForAllPrimes fun p _ => ∀ (E : Fld) (A : ℤ), ImSplit p E → ∃ (θ : AbsGaloisRat → (Ql p)ˣ) (a : (Qb →+* Ql p) → ℤ),
  Geo .pcr E (fun j => {a j}) (chRep θ) ∧ (∀ j, a j = A ∨ a j = -A) ∧
    ∀ c, IsComplexConjugationElement c → (∀ j : Qb →+* Ql p, a (j.comp (c : Qb →+* Qb)) = -a j) ∧ ∀ g ∈ Gal E, θ g * θ (c * g * c) = 1
def BergerDeRhamPotSemistable : Prop := ∀ (p n : ℕ) [Fact p.Prime] (H : Subgroup (Γ p)) (ρ : LocalGaloisMatrixFunction p n), IsDeRhamLocalRep H ρ → ∃ H' ≤ H, IsSemistableRep H' ρ
def GlobalPotSemistableOfBerger : Prop := BergerDeRhamPotSemistable → ForAllPrimes fun p _ => ∀ n (F : Fld) (μ : HTw p) (ρ : Rep p n), IsFiniteOverRat F → Geo .dR F μ ρ → Geo .pst F μ ρ
structure Hodge : Prop where
  res : GeometricRestriction
  iso : GeometricIsoInvariance
  desc : GeometricDescent
  conj : GeometricConjugation
  uniq : HodgeTateWeightsUnique₂
  sum : GeometricDirectSum
  subD : GeometricSummands .dR
  tens : GeometricTensorProduct
  dual : GeometricDual
  kind : GeometricKindImplications
  twist : HTwist
  char : DeRhamCharacterPotCrystalline
  charR : HCharR
  thP : ThetaP
  thW : ThetaW
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace RegularReciprocity
open St
def FCm : Prop := (∃ c, IsComplexConjugationElement c) ∧ (∀ c, IsComplexConjugationElement c → c * c = 1 ∧ ∀ g : AbsGaloisRat, IsComplexConjugationElement (g * c * g⁻¹)) ∧
  (∀ j : Qb →+* ℂ, ∃ c, IsComplexConjugationElement c ∧ ∀ x, j (c x) = star (j x)) ∧
  (∀ (q : ℕ) [Fact q.Prime] c, IsComplexConjugationElement c → eps q c = -1) ∧ ∀ k : Fld, IsFiniteOverRat k →
  (Nice k ↔ ∀ c c', IsComplexConjugationElement c → IsComplexConjugationElement c' → c * c' ∈ Gal k) ∧ (IsTotallyRealNumberField k ↔ ∀ c, IsComplexConjugationElement c → c ∈ Gal k) ∧
  (IsCMNumberField₂ k ↔ Nice k ∧ ∀ c, IsComplexConjugationElement c → c ∉ Gal k) ∧
  (Nice k → (∃ k₀, IsTotallyRealNumberField k₀ ∧ k₀ ≤ k ∧ Gal k₀ = GalP k) ∧ ∀ c, IsComplexConjugationElement c → Moves c k k ∧ ∀ g ∈ GalP k, g ∈ Gal k ∨ c * g ∈ Gal k)
def GaloisCorrespondenceLaws : Prop := (∀ k K : Fld, (Gal K ≤ Gal k ↔ k ≤ K) ∧ Gal (k ⊔ K) = Gal k ⊓ Gal K ∧ (IsFiniteOverRat k → IsFiniteOverRat K → IsFiniteOverRat (k ⊔ K)) ∧
    (IsFiniteOverRat K → k ≤ K → IsFiniteOverRat k ∧ (∃ (r : ℕ) (x : Fin r → AbsGaloisRat), Reps k K x) ∧
      (Stable (Gal k) K ↔ ∀ s ∈ Gal k, Moves s K K) ∧ ∃ M, IsFiniteOverRat M ∧ K ≤ M ∧ Stable (Gal k) M)) ∧
  (∀ k : Fld, IsFiniteOverRat k → IsOpen (Gal k : Set AbsGaloisRat) ∧ ∀ s : AbsGaloisRat, ∃ k', IsFiniteOverRat k' ∧ Moves s k k' ∧ (Nice k → Nice k') ∧ (IsCMNumberField₂ k → IsCMNumberField₂ k')) ∧
  (∀ U : Subgroup AbsGaloisRat, IsOpen (U : Set AbsGaloisRat) → ∃ k, IsFiniteOverRat k ∧ Gal k = U) ∧
  (∀ k M L : Fld, IsFiniteOverRat M → IsFiniteOverRat L → k ≤ M → k ≤ L → Stable (Gal k) M →
    (L ⊓ M = k ↔ ∀ g ∈ Gal k, ∃ h ∈ Gal L, h⁻¹ * g ∈ Gal M))
def FAb : Prop := (∀ k K : Fld, IsFiniteOverRat K → k ≤ K → (∀ a ∈ Gal k, ∀ b ∈ Gal k, a * b * a⁻¹ * b⁻¹ ∈ Gal K) →
    Relation.ReflTransGen IsPrimeGaloisStep k K) ∧
  ∀ (q : ℕ) [Fact q.Prime], IsCMNumberField₂ (cyc (2 * q)) ∧ (∀ z : Qb, z ^ (2 * q) = 1 → z ∈ cyc (2 * q)) ∧
    (∀ g, eps q g = 1 → g ∈ Gal (cyc (2 * q))) ∧ (∀ a b : AbsGaloisRat, eps q (a * b) = eps q a * eps q b ∧ eps q a ≠ 0) ∧
    Continuous (eps q) ∧ ∀ k : Fld, IsFiniteOverRat k → (∀ g, eps q g = 1 → g ∈ Gal k) → Nice k
def SplitImaginaryQuadraticExists : Prop := ∀ (q : ℕ) (X : Fld), q.Prime → IsFiniteOverRat X → ∃ E, ImSplit q E ∧ (∀ a b : AbsGaloisRat, a ∉ Gal E → b ∉ Gal E → a * b ∈ Gal E) ∧
  ∃ g ∈ Gal X, g ∉ Gal E
def ResidueDegreeFrobeniusLaws : Prop := ∀ k : Fld, IsFiniteOverRat k → (∀ P : Ideal Zb, P.IsMaximal → 1 < qN ⊥ P ∧ qN k P = qN ⊥ P ^ resDeg k P ∧ 0 < resDeg k P ∧
    (∃ f, IsFrob k P f) ∧ (∀ K : Fld, IsFiniteOverRat K → k ≤ K → resDeg k P ∣ resDeg K P ∧
      ∀ f f', IsFrob k P f → IsFrob K P f' → f'⁻¹ * f ^ (resDeg K P / resDeg k P) ∈ Ine P) ∧
    (∀ (s : AbsGaloisRat) (k' : Fld), Moves s k k' → (s • P).IsMaximal ∧ qN k' (s • P) = qN k P ∧ qN ⊥ (s • P) = qN ⊥ P ∧
      (∀ f, IsFrob k P f → IsFrob k' (s • P) (s * f * s⁻¹)) ∧ ∀ g, g ∈ Ine (s • P) ↔ s⁻¹ * g * s ∈ Ine P) ∧
    ∀ (q : ℕ) [Fact q.Prime], (q : Zb) ∉ P → (∀ f, IsFrob k P f → eps q f = qN k P) ∧ ∀ g ∈ Ine P, eps q g = 1) ∧
  AEv (fun P => Ine P ≤ Gal k ∧ ∀ f, IsFrob ⊥ P f → IsFrob k P (f ^ resDeg k P) ∧ ∀ N : ℕ, f ^ N ∈ Gal k ↔ resDeg k P ∣ N) ∧
  ∀ (q : Ideal Zb → Prop), AEv q → (∃ P, P.IsMaximal ∧ q P) ∧ AEv fun P => ∀ s : AbsGaloisRat, q (s • P)
def FDense : Prop := ForAllPrimes fun p _ => ∀ (k : Fld) (u u' : AbsGaloisRat → Ql p), IsFiniteOverRat k → ContinuousOn u (Gal k) → ContinuousOn u' (Gal k) →
  AEv (fun P => ∀ f, IsFrob k P f → u f⁻¹ = u' f⁻¹) → ∀ g ∈ Gal k, u g = u' g
def FrattiniAvoidField : Prop := ∀ (p n : ℕ) [Fact p.Prime] (F : Fld), IsFiniteOverRat F → ∀ ρ : Rep p n, IsRep F ρ →
  ∃ Fav : Fld, IsFiniteOverRat Fav ∧ F ≤ Fav ∧ Stable (Gal F) Fav ∧ ∀ L : Fld, IsFiniteOverRat L → F ≤ L →
    L ⊓ Fav = F → ∀ g ∈ Gal F, ∃ h ∈ Gal L, ρ h = ρ g ∧ eps p h = eps p g
def ABn : Prop := ForAllPrimes fun p _ => ∀ (n : ℕ) (k : Fld) (ρ : Rep p n), IsFiniteOverRat k → IsRep k ρ →
  (∀ ρ' : Rep p n, IsRep k ρ' → IsSemisimpleOver k ρ → IsSemisimpleOver k ρ' → (∀ g ∈ Gal k, trc ρ g = trc ρ' g) → Iso k ρ ρ') ∧
  (∀ ρ' : Rep p n, IsRep k ρ' → Irr k ρ → (∀ g ∈ Gal k, trc ρ g = trc ρ' g) → Iso k ρ ρ') ∧
  (∀ K : Fld, IsFiniteOverRat K → k ≤ K → IsSemisimpleOver k ρ → IsSemisimpleOver K ρ) ∧
  (IsSemisimpleOver k ρ → ∃ (r : ℕ) (d : Fin r → ℕ) (σ : ∀ i, Rep p (d i)), IsSum (Gal k) ρ σ ∧ ∀ i, 0 < d i ∧ IsRep k (σ i) ∧ Irr k (σ i)) ∧
  ∀ (I : Type) [Fintype I] (d : I → ℕ) (σ : ∀ i, Rep p (d i)), IsSum (Gal k) ρ σ →
    (∀ i, IsRep k (σ i)) ∧ n = ∑ i, d i ∧ (∀ g ∈ Gal k, trc ρ g = ∑ i, trc (σ i) g ∧
      (ρ g).val.charpoly = ∏ i, (σ i g).val.charpoly) ∧ ((∀ i, IsSemisimpleOver k (σ i)) → IsSemisimpleOver k ρ) ∧
    (0 < n → Irr k ρ → (∀ i, 0 < d i) → Fintype.card I = 1)
def AJh : Prop := ForAllPrimes fun p _ => ∀ (k : Fld) (I X : Type) [Fintype I] [Fintype X] (d : I → ℕ) (e : X → ℕ) (r : ∀ i, Rep p (d i))
  (σ : ∀ x, Rep p (e x)), IsFiniteOverRat k → (∀ i, 0 < d i ∧ IsRep k (r i)) → (∀ x, 0 < e x ∧ IsRep k (σ x) ∧ Irr k (σ x)) →
  (∀ g ∈ Gal k, ∑ i, trc (r i) g = ∑ x, trc (σ x) g) → Fintype.card I ≤ Fintype.card X ∧
    (Fintype.card X ≤ Fintype.card I → ∀ x, ∃ i, d i = e x ∧ ∀ g ∈ Gal k, trc (r i) g = trc (σ x) g)
def ATw : Prop := ForAllPrimes fun p _ => ∀ (n : ℕ) (k : Fld) (ρ ρ' : Rep p n), IsFiniteOverRat k → IsRep k ρ → IsRep k ρ' →
  (∀ L : Fld, IsFiniteOverRat L → k ≤ L → Stable (Gal k) L → Irr L ρ → (∀ g ∈ Gal L, trc ρ g = trc ρ' g) →
    ∃ η : AbsGaloisRat → (Ql p)ˣ, (∀ a ∈ Gal k, ∀ b ∈ Gal k, η (a * b) = η a * η b) ∧ (∀ g ∈ Gal L, η g = 1) ∧ Iso k ρ (twRep η ρ')) ∧
  ∀ (a : ℕ) (A : Rep p a), 0 < a → IsRep k A → StrIrr k A → (∀ g ∈ Gal k, trc ρ g * trc A g = trc ρ' g * trc A g) →
    ∀ g ∈ Gal k, trc ρ g = trc ρ' g
def RepresentationOperations : Prop := ForAllPrimes fun p _ => ∀ (n : ℕ) (k : Fld) (ρ : Rep p n), IsFiniteOverRat k → IsRep k ρ →
  (∀ (m : ℕ) (σ : Rep p m), IsRep k σ → (∃ τ, IsTens (Gal k) ρ σ τ) ∧ ∀ τ, IsTens (Gal k) ρ σ τ →
    IsRep k τ ∧ (∀ g ∈ Gal k, trc τ g = trc ρ g * trc σ g) ∧ (IsUnramifiedAlmostEverywhere k ρ → IsUnramifiedAlmostEverywhere k σ → IsUnramifiedAlmostEverywhere k τ)) ∧
  ((∃ τ, IsDual (Gal k) ρ τ) ∧ ∀ τ, IsDual (Gal k) ρ τ → IsRep k τ ∧ (∀ g ∈ Gal k, trc τ g = trc ρ g⁻¹) ∧
    (Irr k ρ → Irr k τ) ∧ (IsUnramifiedAlmostEverywhere k ρ → IsUnramifiedAlmostEverywhere k τ)) ∧
  (∀ χ : AbsGaloisRat → (Ql p)ˣ, IsRep k (chRep χ) → IsRep k (twRep χ ρ) ∧ IsRep k (chRep χ⁻¹) ∧ (∀ g, trc (twRep χ ρ) g = χ g * trc ρ g) ∧
    (Irr k ρ → Irr k (twRep χ ρ)) ∧ (IrrInf k ρ → IrrInf k (twRep χ ρ)) ∧ (IsSemisimpleOver k ρ → IsSemisimpleOver k (twRep χ ρ)) ∧
    (IsUnramifiedAlmostEverywhere k ρ → IsUnramifiedAlmostEverywhere k (chRep χ) → IsUnramifiedAlmostEverywhere k (twRep χ ρ))) ∧
  (∀ (s : AbsGaloisRat) (k' : Fld), Moves s k k' → IsRep k' (conjugateRep s ρ) ∧ (Irr k ρ → Irr k' (conjugateRep s ρ)) ∧
    (IrrInf k ρ → IrrInf k' (conjugateRep s ρ)) ∧ (IsSemisimpleOver k ρ → IsSemisimpleOver k' (conjugateRep s ρ)) ∧ (IsUnramifiedAlmostEverywhere k ρ → IsUnramifiedAlmostEverywhere k' (conjugateRep s ρ))) ∧
  (∀ ρ', Iso k ρ ρ' → IsRep k ρ' ∧ Iso k ρ' ρ ∧ (Irr k ρ → Irr k ρ') ∧ (IrrInf k ρ → IrrInf k ρ') ∧ (IsSemisimpleOver k ρ → IsSemisimpleOver k ρ') ∧
    (IsUnramifiedAlmostEverywhere k ρ → IsUnramifiedAlmostEverywhere k ρ') ∧ ∀ g ∈ Gal k, trc ρ' g = trc ρ g ∧ (ρ' g).val.charpoly = (ρ g).val.charpoly) ∧
  ∀ K : Fld, IsFiniteOverRat K → k ≤ K → IsRep K ρ ∧ (Irr K ρ → Irr k ρ) ∧ (IrrInf K ρ → IrrInf k ρ) ∧ (IsUnramifiedAlmostEverywhere k ρ ↔ IsUnramifiedAlmostEverywhere K ρ)
def RepresentationInduction : Prop := ForAllPrimes fun p _ => ∀ (m : ℕ) (k K : Fld) (I : Type) [Fintype I] (x : I → AbsGaloisRat) (σ : Rep p m), IsFiniteOverRat K → k ≤ K → IsRep K σ →
  (Reps k K x → ∃ r : Rep p (Fintype.card I * m), IsRep k r ∧ IsInd k K x σ r) ∧
  ∀ (n : ℕ) (r : Rep p n), IsRep k r → IsInd k K x σ r → n = Fintype.card I * m ∧
    (∀ g ∈ Gal k, trc r g = ∑ i, if (x i)⁻¹ * g * x i ∈ Gal K then trc σ ((x i)⁻¹ * g * x i) else 0) ∧
    (∀ H : Subgroup AbsGaloisRat, (∀ i, ∀ g ∈ H, g ∈ Gal k ∧ (x i)⁻¹ * g * x i ∈ Gal K) → IsSum H r fun i => conjugateRep (x i) σ) ∧
    (IsUnramifiedAlmostEverywhere K σ ↔ IsUnramifiedAlmostEverywhere k r) ∧ (Irr k r → Irr K σ) ∧
    (0 < m → Stable (Gal k) K → Irr K σ → (Irr k r ↔ ∀ i i', (∀ g ∈ Gal K, trc (conjugateRep (x i) σ) g = trc (conjugateRep (x i') σ) g) → i = i')) ∧
    ∀ (L : Fld) (y : I → AbsGaloisRat), k ≤ L → (∀ i, y i ∈ Gal L ∧ (x i)⁻¹ * y i ∈ Gal K) → IsInd L (L ⊔ K) y σ r
def ACliff : Prop := ForAllPrimes fun p _ => ∀ (n : ℕ) (F : Fld) (r : Rep p n), IsFiniteOverRat F → 0 < n → IsRep F r → Irr F r →
  ∃ (K : Fld) (m d : ℕ) (x : Fin d → AbsGaloisRat) (σ : Rep p m), IsFiniteOverRat K ∧ F ≤ K ∧ (∀ g ∈ Gal F, eps p g = 1 → g ∈ Gal K) ∧ 0 < m ∧
    IsRep K σ ∧ IrrInf K σ ∧ IsInd F K x σ r
def PolarisationMultiplierLaw : Prop := ForAllPrimes fun p _ => ∀ (n : ℕ) (F : Fld) (ρ : Rep p n), Nice F → 0 < n → IsRep F ρ → Irr F ρ →
  (Pol F ρ → ∃ χ : AbsGaloisRat → (Ql p)ˣ, (∀ a ∈ GalP F, ∀ b ∈ GalP F, χ (a * b) = χ a * χ b) ∧ (∀ c c', IsComplexConjugationElement c → IsComplexConjugationElement c' → χ c = χ c') ∧
    IsRep F (chRep χ) ∧ ∀ c, IsComplexConjugationElement c → (∃ X : GL (Fin n) (Ql p), X.valᵀ = X.val ∧
      ∀ g ∈ Gal F, (ρ g).valᵀ * X.val * (ρ (c * g * c)).val = (χ g : Ql p) • X.val) ∧
      ∀ τ, IsTens (Gal F) ρ (conjugateRep c ρ) τ → ∃ (τ' : Rep p (n * n - 1)), IsSum (I := Bool) (d := fun b => cond b 1 (n * n - 1))
        (Gal F) τ fun b => match b with | true => chRep χ | false => τ') ∧
  (Odd n → PolAny F ρ → Pol F ρ) ∧
  (Odd n → PolAny F ρ → ∀ (K : Fld) (m d : ℕ) (x : Fin d → AbsGaloisRat) (σ : Rep p m), Nice K → F ≤ K →
    (∀ g ∈ Gal F, eps p g = 1 → g ∈ Gal K) → IsRep K σ → IsInd F K x σ ρ → Odd m ∧ PolAny K σ)
def AMs : Prop := (∀ s t : Multiset ℂ, 0 ∉ s → 0 ∉ t → (∀ N : ℕ, 0 < N → (s.map (· ^ N)).sum = (t.map (· ^ N)).sum) → s = t) ∧
  (∀ s s' t : Multiset ℂ, t ≠ 0 → pairwiseSums s t = pairwiseSums s' t → s = s') ∧
  ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : GL (Fin n) (Ql p)) (s : Multiset ℂ), 0 ∉ s →
    (M.val.charpoly = ((s.map fun z => X - C z).prod).map ι.symm.toRingHom ↔
      ∀ N : ℕ, 0 < N → ι (M ^ N).val.trace = (s.map (· ^ N)).sum) ∧
    (M.val.charpoly = ((s.map fun z => X - C z).prod).map ι.symm.toRingHom →
      s.card = n ∧ ∀ N : ℤ, ι (M ^ N).val.trace = (s.map (· ^ N)).sum)
structure Basic : Prop where
  cm : FCm
  gal : GaloisCorrespondenceLaws
  ab : FAb
  quad : SplitImaginaryQuadraticExists
  frob : ResidueDegreeFrobeniusLaws
  dense : FDense
  frattiniAvoid : FrattiniAvoidField
  bn : ABn
  jh : AJh
  tw : ATw
  ops : RepresentationOperations
  ind : RepresentationInduction
  cliff : ACliff
  pol : PolarisationMultiplierLaw
  ms : AMs
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
structure World where
  C : Fld → Type
  rk : ∀ {k}, C k → ℕ
  sph : ∀ {k}, C k → Ideal Zb → Prop
  sat : ∀ {k}, C k → Ideal Zb → Multiset ℂ
  inf : ∀ {k}, C k → (Qb →+* ℂ) → Multiset ℂ
def mulM (s t : Multiset ℂ) : Multiset ℂ := s.bind fun a => t.map (a * ·)
def conjugateEmbedding₂ (j : Qb →+* ℂ) : Qb →+* ℂ := (starRingEnd ℂ).comp j
namespace World
variable (W : World)
abbrev I (k : Fld) : Type := Multiset (W.C k)
variable {W} {k K : Fld}
def rank (A : W.I k) : ℕ := (A.map W.rk).sum
def isobaricSpherical (A : W.I k) (P : Ideal Zb) : Prop := ∀ π ∈ A, W.sph π P
def satI (A : W.I k) (P : Ideal Zb) : Multiset ℂ := A.bind fun π => W.sat π P
def isobaricInfinityType (A : W.I k) (j : Qb →+* ℂ) : Multiset ℂ := A.bind fun π => W.inf π j
def ip (A B : W.I k) : ℕ := (A.map fun a => B.count a).sum
def pw (A : W.I k) (P : Ideal Zb) (N : ℕ) : ℂ :=
  if resDeg k P ∣ N then ((satI A P).map (· ^ (N / resDeg k P))).sum else 0
def IsBC (A : W.I k) (A' : W.I K) : Prop := AEv fun P => satI A' P = (satI A P).map (· ^ (resDeg K P / resDeg k P))
def IsAutomorphicInduction (B : W.I K) (A : W.I k) : Prop := ∀ (J : Type) [Fintype J] (x : J → AbsGaloisRat), Reps k K x →
  AEv fun P => ∀ N : ℕ, 0 < N → pw A P N = ∑ i, pw B ((x i)⁻¹ • P) N
def IsSatakeTensor₂ (A B T : W.I k) : Prop := AEv fun P => satI T P = mulM (satI A P) (satI B P)
def IsSatakeDual (A B : W.I k) : Prop := AEv fun P => satI B P = (satI A P).map (·⁻¹)
def IsGaloisConjugate₂ (s : AbsGaloisRat) (A : W.I k) (B : W.I K) : Prop := AEv fun P => satI B (s • P) = satI A P
def Alg (A : W.I k) (w : ℤ) : Prop := ∀ j, ∀ z ∈ isobaricInfinityType A j, ∃ m : ℤ, z = (w : ℂ) / 2 - m
def Reg (A : W.I k) : Prop := ∀ j, (isobaricInfinityType A j).Nodup
def IsTemperedAlmostEverywhere₂ (A : W.I k) : Prop := AEv fun P => ∀ z ∈ satI A P, ‖z‖ = 1
def IsConjugateSelfDualTwist (A : W.I k) (η : AbsGaloisRat → ℂˣ) : Prop := ∀ c, IsComplexConjugationElement c → AEv fun P => ∀ f, IsFrob k P f →
  satI A (c • P) = (satI A P).map fun z => (η f⁻¹ : ℂ) * z⁻¹
def IsPolarisedIf (b : Prop) (A : W.I k) : Prop := b → ∃ η, IsConstantSignCharacter k η ∧ IsConjugateSelfDualTwist A η
variable {p n : ℕ} [Fact p.Prime]
def FrobeniusSatakeMatch (ι : Ql p ≃+* ℂ) (A : W.I k) (w : ℤ) (ρ : Rep p n) : Prop := AEv fun P => ∀ f, IsFrob k P f →
  (ρ f⁻¹).val.charpoly = (((satI A P).map fun z => X - Polynomial.C ((Real.sqrt (qN k P) : ℂ) ^ w * z)).prod).map ι.symm.toRingHom
def WtI (ι : Ql p ≃+* ℂ) (A : W.I k) (w : ℤ) (μ : HTw p) : Prop :=
  ∀ j : Qb →+* Ql p, isobaricInfinityType A (ι.toRingHom.comp j) = (μ j).map fun m : ℤ => (w : ℂ) / 2 - m
variable (W) in
def Aut (k : Fld) (ι : Ql p ≃+* ℂ) (μ : HTw p) (ρ : Rep p n) : Prop :=
  ∃ (π : W.C k) (w : ℤ), FrobeniusSatakeMatch ι {π} w ρ ∧ WtI ι {π} w μ
variable (W)
def AllN (Q : ∀ k : Fld, Prop) : Prop := ∀ k, Nice k → Q k
def ForAllFieldPairs (Q : ∀ k K : Fld, Prop) : Prop := ∀ k K, Nice k → Nice K → k ≤ K → Q k K
def CuspFormBasicLaws : Prop := AllN fun k => ∀ π : W.C k, 0 < W.rk π ∧ AEv (W.sph π) ∧
  (∀ P, P.IsMaximal → W.sph π P → (W.sat π P).card = W.rk π ∧ 0 ∉ W.sat π P ∧ ‖(W.sat π P).prod‖ = 1) ∧
  (∀ P, P.IsMaximal → ∀ g ∈ Gal k, (W.sph π (g • P) ↔ W.sph π P) ∧ W.sat π (g • P) = W.sat π P) ∧
  ∀ j, (W.inf π j).card = W.rk π ∧ ∀ j' : Qb →+* ℂ, (∀ x ∈ k, j x = j' x) → W.inf π j = W.inf π j'
def StrongMultiplicityOneLaw : Prop := AllN fun k => ∀ A B : W.I k, AEv (fun P => satI A P = satI B P) → A = B
def BaseChangeExists₂ : Prop := ForAllFieldPairs fun k K => ∀ A : W.I k, ∃ A' : W.I K, IsBC A A'
def BaseChangeInfinityType : Prop := ForAllFieldPairs fun k K => ∀ (A : W.I k) (A' : W.I K), IsBC A A' → ∀ j, isobaricInfinityType A' j = isobaricInfinityType A j
def BaseChangeExactSpherical : Prop := ForAllFieldPairs fun k K => ∀ (A : W.I k) (A' : W.I K), IsBC A A' → ∀ P, P.IsMaximal → isobaricSpherical A P →
  isobaricSpherical A' P ∧ satI A' P = (satI A P).map (· ^ (resDeg K P / resDeg k P))
def AutomorphicInductionExists : Prop := ForAllFieldPairs fun k K => ∀ B : W.I K, ∃ A : W.I k, IsAutomorphicInduction B A
def InductionInfinityTypeLaw : Prop := ForAllFieldPairs fun k K => ∀ (B : W.I K) (A : W.I k), IsAutomorphicInduction B A → ∀ (J : Type) [Fintype J] (x : J → AbsGaloisRat), Reps k K x →
  ∀ j : Qb →+* ℂ, isobaricInfinityType A j = ∑ i, isobaricInfinityType B (j.comp (x i : Qb →+* Qb))
def InductionExactSpherical : Prop := ForAllFieldPairs fun k K => ∀ (B : W.I K) (A : W.I k), IsAutomorphicInduction B A → ∀ P, P.IsMaximal →
  (∀ g ∈ Gal k, Ine (g • P) ⊓ Gal k ≤ Gal K ∧ isobaricSpherical B (g • P)) → isobaricSpherical A P
def TensorProductExists : Prop := AllN fun k => ∀ A B : W.I k, IsTemperedAlmostEverywhere₂ A → ∃ T, IsSatakeTensor₂ A B T
def TensorInfinityType : Prop := AllN fun k => ∀ A B T : W.I k, IsSatakeTensor₂ A B T → ∀ j, isobaricInfinityType T j = pairwiseSums (isobaricInfinityType A j) (isobaricInfinityType B j)
def TensorExactSpherical : Prop := AllN fun k => ∀ A B T : W.I k, IsTemperedAlmostEverywhere₂ A → IsSatakeTensor₂ A B T → ∀ P, P.IsMaximal → isobaricSpherical A P → isobaricSpherical B P →
  isobaricSpherical T P ∧ satI T P = mulM (satI A P) (satI B P)
def PoleCountCongruence : Prop := AllN fun k => ∀ A B A' B' : W.I k,
  AEv (fun P => mulM (satI A P) ((satI B P).map (·⁻¹)) = mulM (satI A' P) ((satI B' P).map (·⁻¹))) → ip A B = ip A' B'
def PoleCountFrobeniusReciprocity : Prop := ForAllFieldPairs fun k K => ∀ (A B' : W.I k) (A' B : W.I K), IsBC A A' → IsAutomorphicInduction B B' → ip A' B = ip A B'
def LDu : Prop := AllN fun k => ∀ π : W.C k, ∃ π' : W.C k, W.rk π' = W.rk π ∧
  (∀ P, P.IsMaximal → (W.sph π' P ↔ W.sph π P) ∧ (W.sph π P → W.sat π' P = (W.sat π P).map (·⁻¹))) ∧
  ∀ j, W.inf π' j = (W.inf π j).map (- ·)
def LCj : Prop := ∀ (k K : Fld) (s : AbsGaloisRat), Nice k → Nice K → Moves s k K → ∀ π : W.C k, ∃ π' : W.C K, W.rk π' = W.rk π ∧
  (∀ P, P.IsMaximal → (W.sph π' (s • P) ↔ W.sph π P) ∧ (W.sph π P → W.sat π' (s • P) = W.sat π P)) ∧
  ∀ j : Qb →+* ℂ, W.inf π' j = W.inf π (j.comp (s : Qb →+* Qb))
def RamanujanPurityLaw : Prop := AllN fun k => ∀ (π : W.C k) (w : ℤ), Alg {π} w →
  (∀ P, P.IsMaximal → W.sph π P → ∀ z ∈ W.sat π P, ‖z‖ = 1) ∧ ∀ j, W.inf π (conjugateEmbedding₂ j) = (W.inf π j).map (- ·)
def CyclicDescentLaw : Prop := ForAllFieldPairs fun k K => IsPrimeGaloisStep k K → ∀ π' : W.C K, (∀ g ∈ Gal k, IsGaloisConjugate₂ (W := W) g {π'} {π'}) → ∃ π : W.C k, IsBC (W := W) {π} {π'} ∧
  ∀ π₂ : W.C k, IsBC (W := W) {π₂} {π'} → ∃ η : AbsGaloisRat → ℂˣ, (∀ a ∈ Gal k, ∀ b ∈ Gal k, η (a * b) = η a * η b) ∧ (∀ g ∈ Gal K, η g = 1) ∧
    AEv fun P => ∀ f, IsFrob k P f → W.sat π₂ P = (W.sat π P).map ((η f⁻¹ : ℂ) * ·)
def ClassFieldCharactersLaw : Prop := AllN fun k => ∀ (η : AbsGaloisRat → ℂˣ) (N : Fld), IsFiniteOverRat N → k ≤ N → (∀ a ∈ Gal k, ∀ b ∈ Gal k, η (a * b) = η a * η b) →
  (∀ g ∈ Gal N, η g = 1) → ∃ χ : W.C k, W.rk χ = 1 ∧ (∀ j, W.inf χ j = {0}) ∧ ∀ P, P.IsMaximal → (∀ g ∈ Ine P ⊓ Gal k, η g = 1) →
    W.sph χ P ∧ ∀ f, IsFrob k P f → W.sat χ P = {(η f⁻¹ : ℂ)}
def LChar : Prop := AllN fun k => ForAllPrimes fun p _ => ∀ (ι : Ql p ≃+* ℂ) (μ : HTw p) (ρ : Rep p 1), Geo .dR k μ ρ → W.Aut k ι μ ρ
def GaloisRepOfForms (b : Prop) : Prop := AllN fun k => ForAllPrimes fun p _ => ∀ (ι : Ql p ≃+* ℂ) (π : W.C k) (w : ℤ) (n : ℕ), W.rk π = n →
  Alg {π} w → Reg {π} → IsPolarisedIf b {π} → ∃ ρ : Rep p n, IsRep k ρ ∧ IsSemisimpleOver k ρ ∧ IsUnramifiedAlmostEverywhere k ρ ∧ FrobeniusSatakeMatch ι {π} w ρ
def LDown : Prop := ∀ (F : Fld) [NumberField F] (n : ℕ) (φ : RamanujanSelberg.G F n → ℂ), IsTotallyRealOrCM F → 0 < n → RamanujanSelberg.IsCuspForm φ → ∃ π : W.C F, W.rk π = n ∧
  (∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl F) a, P.IsMaximal → v.asIdeal = P.under (𝓞 F) → RamanujanSelberg.Sat v φ a → W.sph π P ∧ W.sat π P = a) ∧
  ∀ (j : Qb →+* ℂ) l, RamanujanSelberg.HasInfinitesimalCharacter (j.comp (algebraMap F Qb)) φ l → W.inf π j = l
def LUp : Prop := ∀ (F : Fld) [NumberField F] (n : ℕ) (π : W.C F), IsTotallyRealOrCM F → W.rk π = n → ∃ φ : RamanujanSelberg.G F n → ℂ, RamanujanSelberg.IsCuspForm φ ∧
  (∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl F), P.IsMaximal → v.asIdeal = P.under (𝓞 F) → W.sph π P → RamanujanSelberg.Sat v φ (W.sat π P)) ∧
  ∀ j : Qb →+* ℂ, RamanujanSelberg.HasInfinitesimalCharacter (j.comp (algebraMap F Qb)) φ (W.inf π j)
structure Laws : Prop where
  bas : W.CuspFormBasicLaws
  smo : W.StrongMultiplicityOneLaw
  bc : W.BaseChangeExists₂
  baseChangeInput : W.BaseChangeInfinityType
  bcx : W.BaseChangeExactSpherical
  ai : W.AutomorphicInductionExists
  inductionInfinityType₂ : W.InductionInfinityTypeLaw
  aix : W.InductionExactSpherical
  ten : W.TensorProductExists
  tensorInfinityType₂ : W.TensorInfinityType
  tensorExactSpherical₂ : W.TensorExactSpherical
  px1 : W.PoleCountCongruence
  px2 : W.PoleCountFrobeniusReciprocity
  du : W.LDu
  cj : W.LCj
  ram : W.RamanujanPurityLaw
  cyc : W.CyclicDescentLaw
  fin : W.ClassFieldCharactersLaw
  char : W.LChar
  gal : W.GaloisRepOfForms True
  down : W.LDown
  up : W.LUp
end World
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
abbrev Cls : Type := ∀ (p n : ℕ) [Fact p.Prime], (Ql p ≃+* ℂ) → HTw p → Fld → Rep p n → Prop
def Cls.Up (𝒞 : Cls) : Prop := ∀ (p n : ℕ) [Fact p.Prime] ι μ (F L : Fld) ρ, Nice F → Nice L → F ≤ L → 𝒞 p n ι μ F ρ → 𝒞 p n ι μ L ρ
def Cls.Pol (𝒞 : Cls) (b : Prop) : Prop := ∀ (p n : ℕ) [Fact p.Prime] ι μ (F : Fld) ρ, IsCMNumberField₂ F → IsRep F ρ → 𝒞 p n ι μ F ρ → PolIf b F ι ρ
def clsPol : Cls := fun _ _ _ _ _ F ρ => IsSymmetricPairingPolarised F ρ
def clsAll : Cls := fun _ _ _ _ _ _ _ => True
def clsExt : Cls := fun _ _ _ ι μ F ρ => IsPureWeight ι μ ∧ (∀ a ∈ GalP F, ∀ b ∈ GalP F, ρ (a * b) = ρ a * ρ b)
def clsSym : Cls := fun _ _ _ ι μ F ρ => IsPureWeight ι μ ∧ SymMon F ρ
namespace World
variable (W : World)
def PotentialAutomorphyAvoiding (k : Kind) (𝒞 : Cls) : Prop := ∀ (p n : ℕ) [Fact p.Prime] (F : Fld) (ι : Ql p ≃+* ℂ) (μ : HTw p) (ρ : Rep p n) (Fav : Fld),
  IsCMNumberField₂ F → (∀ z : Qb, z ^ (2 * p) = 1 → z ∈ F) → 2 ≤ n → RegGeom k F μ ρ → IrrInf F ρ → 𝒞 p n ι μ F ρ →
  IsFiniteOverRat Fav → F ≤ Fav → Stable (Gal F) Fav → ∃ L : Fld, IsCMNumberField₂ L ∧ GalChain F L ∧ L ⊓ Fav = F ∧
    ∃ (π : W.C L) (w : ℤ), FrobeniusSatakeMatch ι {π} w ρ ∧ WtI ι {π} w μ ∧ (k = .pcr → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → W.sph π P)
def PotentialAutomorphyPolarised (k : Kind) : Prop := W.PotentialAutomorphyAvoiding k clsPol
def PotentialAutomorphyAll (k : Kind) : Prop := W.PotentialAutomorphyAvoiding k clsAll
def PAe (k : Kind) : Prop := W.PotentialAutomorphyAvoiding k clsExt
def PAs : Prop := W.PotentialAutomorphyAvoiding .pcr clsSym
def GeoC (k : Kind) (s : Prop) : Prop := ForAllPrimes fun p _ => ∀ (F : Fld) (ι : Ql p ≃+* ℂ) (π : W.C F) (w : ℤ) (n : ℕ) (ρ : Rep p n), IsCMNumberField₂ F →
  W.rk π = n → Alg {π} w → Reg {π} → (s → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → W.sph π P) → IsRep F ρ → IsSemisimpleOver F ρ → IsUnramifiedAlmostEverywhere F ρ →
  FrobeniusSatakeMatch ι {π} w ρ → ∃ μ, RegGeom k F μ ρ ∧ (s → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ j, Ind j P → IsCrystallineRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ))
def FontaineMazur₂ (k : Kind) (B : Fld → Prop) (𝒞 : Cls) : Prop := ∀ (p n : ℕ) [Fact p.Prime] (F : Fld) (ι : Ql p ≃+* ℂ) (μ : HTw p) (ρ : Rep p n),
  B F → 0 < n → RegGeom k F μ ρ → 𝒞 p n ι μ F ρ → W.Aut F ι μ ρ
def RankFunctorialityLaw : Prop := AllN fun k => (∀ A : W.I k, AEv (fun P => isobaricSpherical A P ∧ (satI A P).card = rank A ∧ 0 ∉ satI A P) ∧
    (∀ j, (isobaricInfinityType A j).card = rank A) ∧ (A ≠ 0 → ip A A = 1 → ∃ π, A = {π}) ∧ (Reg A → A.Nodup ∧ ip A A = A.card) ∧
    (∃ B, IsSatakeDual A B ∧ ∀ j, isobaricInfinityType B j = (isobaricInfinityType A j).map (- ·)) ∧ (∀ w, Alg A w → IsTemperedAlmostEverywhere₂ A ∧ ∀ j, isobaricInfinityType A (conjugateEmbedding₂ j) = (isobaricInfinityType A j).map (- ·)) ∧
    (∀ B : W.I k, AEv (fun P => ∀ N : ℕ, 0 < N → pw A P N = pw B P N) → A = B) ∧
    (∀ B : W.I k, ip A B = ip B A ∧ (ip A B = 1 → ∃ s, A.count s = 1 ∧ B.count s = 1 ∧ ∀ t ∈ A, t ∈ B → t = s)) ∧
    ∀ (K : Fld) (s : AbsGaloisRat), Nice K → Moves s k K → ∃ B : W.I K, IsGaloisConjugate₂ s A B ∧ B.card = A.card ∧
      (∀ P, P.IsMaximal → (isobaricSpherical B (s • P) ↔ isobaricSpherical A P)) ∧ ∀ j : Qb →+* ℂ, isobaricInfinityType B j = isobaricInfinityType A (j.comp (s : Qb →+* Qb))) ∧
  (∀ A B T A' : W.I k, IsSatakeTensor₂ A B T → rank T = rank A * rank B ∧ IsSatakeTensor₂ B A T ∧
    ∀ B' T' : W.I k, IsSatakeDual B B' → IsSatakeTensor₂ A' B' T' → ip T A' = ip A T') ∧
  ∀ K : Fld, Nice K → k ≤ K → (∀ (A : W.I k) (A' : W.I K), IsBC A A' → rank A' = rank A ∧ A.card ≤ A'.card ∧
      (∀ (L : Fld) (A'' : W.I L), Nice L → K ≤ L → (IsBC A' A'' ↔ IsBC A A''))) ∧
    ∀ (B : W.I K) (A : W.I k), IsAutomorphicInduction B A → rank A = rank B * (Gal K).relIndex (Gal k)
def MatchingUnderOperations : Prop := AllN fun k => ForAllPrimes fun p _ => ∀ (ι : Ql p ≃+* ℂ) (n : ℕ) (A : W.I k) (w : ℤ) (ρ : Rep p n), IsRep k ρ → IsUnramifiedAlmostEverywhere k ρ →
  (AEv (fun P => ∀ f, IsFrob k P f → ∀ N : ℕ, 0 < N → ι (trc ρ (f⁻¹ ^ N)) =
    ((satI A P).map fun z => ((Real.sqrt (qN k P) : ℂ) ^ w * z) ^ N).sum) ↔ FrobeniusSatakeMatch ι A w ρ) ∧ (FrobeniusSatakeMatch ι A w ρ → rank A = n ∧
  (∀ (m : ℕ) (ρ' : Rep p m), IsRep k ρ' → IsUnramifiedAlmostEverywhere k ρ' → (FrobeniusSatakeMatch ι A w ρ' ↔ ∀ g ∈ Gal k, trc ρ' g = trc ρ g)) ∧
  (∀ (A' : W.I k) (w' : ℤ), FrobeniusSatakeMatch ι A' w' ρ → (w = w' → A = A') ∧ (0 < n → IsTemperedAlmostEverywhere₂ A → IsTemperedAlmostEverywhere₂ A' → w = w')) ∧
  (∀ (K : Fld) (A' : W.I K), Nice K → k ≤ K → (IsBC A A' ↔ FrobeniusSatakeMatch ι A' w ρ)) ∧
  (∀ (m : ℕ) (B T : W.I k) (w' : ℤ) (σ : Rep p m) (τ : Rep p (n * m)), IsRep k σ → IsUnramifiedAlmostEverywhere k σ → FrobeniusSatakeMatch ι B w' σ → IsTens (Gal k) ρ σ τ →
    (IsSatakeTensor₂ A B T ↔ FrobeniusSatakeMatch ι T (w + w') τ)) ∧
  (∀ (B T : W.I k) (w' : ℤ) (χ : AbsGaloisRat → (Ql p)ˣ), IsRep k (chRep χ) → IsUnramifiedAlmostEverywhere k (chRep χ) → FrobeniusSatakeMatch ι B w' (chRep χ) →
    (IsSatakeTensor₂ A B T ↔ FrobeniusSatakeMatch ι T (w + w') (twRep χ ρ))) ∧
  (∀ (B : W.I k) (τ : Rep p n), IsDual (Gal k) ρ τ → (IsSatakeDual A B ↔ FrobeniusSatakeMatch ι B (-w) τ)) ∧
  (∀ (K : Fld) (s : AbsGaloisRat) (B : W.I K), Nice K → Moves s k K → (IsGaloisConjugate₂ s A B ↔ FrobeniusSatakeMatch ι B w (conjugateRep s ρ))) ∧
  (∀ (F : Fld) (J : Type) [Fintype J] (x : J → AbsGaloisRat) (m : ℕ) (r : Rep p m) (B : W.I F), Nice F → F ≤ k → IsRep F r → IsInd F k x ρ r →
    (IsAutomorphicInduction A B ↔ FrobeniusSatakeMatch ι B w r)) ∧
  ∀ w' η, IsConstantSignCharacter k η → 0 < n → IsTemperedAlmostEverywhere₂ A → PolTr k ι w' η ρ → w' = w ∧ IsConjugateSelfDualTwist A η)
def MatchingOfSums : Prop := AllN fun k => ForAllPrimes fun p _ => ∀ (ι : Ql p ≃+* ℂ) (n : ℕ) (w : ℤ) (ρ : Rep p n) (J : Type) [Fintype J] (d : J → ℕ)
  (σ : ∀ i, Rep p (d i)) (A : J → W.I k), IsRep k ρ → IsUnramifiedAlmostEverywhere k ρ → (∀ i, IsRep k (σ i) ∧ IsUnramifiedAlmostEverywhere k (σ i) ∧ FrobeniusSatakeMatch ι (A i) w (σ i)) →
  (FrobeniusSatakeMatch ι (∑ i, A i) w ρ ↔ ∀ g ∈ Gal k, trc ρ g = ∑ i, trc (σ i) g)
def MackeyLaw : Prop := ForAllFieldPairs fun k K => ∀ (B : W.I K) (A : W.I k), IsAutomorphicInduction B A →
  (∀ (L : Fld) (B' : W.I (L ⊔ K)) (A' : W.I L), Nice L → k ≤ L → (∀ g ∈ Gal k, ∃ h ∈ Gal L, h⁻¹ * g ∈ Gal K) →
    IsBC B B' → IsBC A A' → IsAutomorphicInduction B' A') ∧
  ∀ (J : Type) [Fintype J] (x : J → AbsGaloisRat) (D : J → W.I K) (A' : W.I K), Stable (Gal k) K → Reps k K x → (∀ i, IsGaloisConjugate₂ (x i) B (D i)) →
    IsBC A A' → A' = ∑ i, D i
def TwistPreservesAutomorphy : Prop := AllN fun k => (ForAllPrimes fun p _ => ∀ (ι : Ql p ≃+* ℂ) (n : ℕ) (μ : HTw p) (a : (Qb →+* Ql p) → ℤ) (ρ : Rep p n)
    (χ : AbsGaloisRat → (Ql p)ˣ), IsRep k ρ → IsUnramifiedAlmostEverywhere k ρ → Geo .dR k (fun j => {a j}) (chRep χ) → W.Aut k ι μ ρ →
    W.Aut k ι (fun j => (μ j).map (· + a j)) (twRep χ ρ)) ∧
  ∀ (A : W.I k) (w : ℤ) η, Alg A w → Reg A → IsConstantSignCharacter k η → IsConjugateSelfDualTwist A η → ∀ π ∈ A, IsConjugateSelfDualTwist (W := W) {π} η
structure Calc : Prop where
  a : W.RankFunctorialityLaw
  m : W.MatchingUnderOperations
  s : W.MatchingOfSums
  k : W.MackeyLaw
  t : W.TwistPreservesAutomorphy
end World
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
def IrrFil : Prop := ForAllPrimes fun p _ => ∀ (n c : ℕ) (L M : Fld) (x : Fin c → AbsGaloisRat) (ρ : Rep p n) (θ : Rep p 1) (V : Rep p c) (τ : Rep p (n * c))
  (μ ν : HTw p), IsFiniteOverRat M → L ≤ M → Stable (Gal L) M → (∀ i, eps p (x i) = 1) → 0 < n → Geo .dR L μ ρ → IrrInf M ρ → Geo .dR M ν θ →
  IsRep L V → IsInd L M x θ V → IsTens (Gal L) ρ V τ →
  (∃ j : Qb →+* Ql p, (pairwiseSums (μ j) (∑ i, ν (j.comp (x i : Qb →+* Qb)))).Nodup) → IrrInf L τ
namespace World
variable (W : World)
def Ctx (Q : ∀ (p : ℕ) [Fact p.Prime], (Ql p ≃+* ℂ) → Prop → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (b : Prop), W.GaloisRepOfForms b → Q p ι b
def Cusp : Prop := W.Ctx fun p _ ι b => ∀ (k : Fld) (A : W.I k) (w : ℤ), Nice k → Alg A w → Reg A → IsPolarisedIf b A →
  (∃ (r : ℕ) (s : Fin r → W.C k) (σ : ∀ i, Rep p (W.rk (s i))), A = ∑ i, {s i} ∧ Function.Injective s ∧
    ∀ i, IsPolarisedIf (W := W) b {s i} ∧ IsRep k (σ i) ∧ IsSemisimpleOver k (σ i) ∧ IsUnramifiedAlmostEverywhere k (σ i) ∧ FrobeniusSatakeMatch (W := W) ι {s i} w (σ i)) ∧
  ∀ (n : ℕ) (ρ : Rep p n), 0 < n → IsRep k ρ → IsUnramifiedAlmostEverywhere k ρ → Irr k ρ → FrobeniusSatakeMatch ι A w ρ → ∃ π, A = {π}
def Pin : Prop := W.Ctx fun p _ ι b => ∀ (k K : Fld) (n : ℕ) (μ : HTw p) (ρ : Rep p n) (s : W.C k) (π : W.C K) (w : ℤ), Nice k → Nice K →
  k ≤ K → Stable (Gal k) K → IsRep k ρ → IsUnramifiedAlmostEverywhere k ρ → Irr K ρ → (∀ j, (μ j).Nodup) → FrobeniusSatakeMatch ι {π} w ρ → WtI ι {π} w μ →
  IsBC (W := W) {s} {π} → IsPolarisedIf (W := W) b {s} → W.Aut k ι μ ρ
def CycStep : Prop := W.Ctx fun p _ ι b => ∀ (k K : Fld) (n : ℕ) (μ : HTw p) (ρ : Rep p n), Nice k → Nice K → IsPrimeGaloisStep k K →
  IsRep k ρ → IsUnramifiedAlmostEverywhere k ρ → Irr K ρ → (∀ j, (μ j).Nodup) → PolIf b k ι ρ → W.Aut K ι μ ρ → W.Aut k ι μ ρ
def AbDesc : Prop := W.Ctx fun p _ ι b => ∀ (k K : Fld) (n : ℕ) (μ : HTw p) (ρ : Rep p n), Nice k → Nice K → k ≤ K →
  (∀ a ∈ Gal k, ∀ a' ∈ Gal k, a * a' * a⁻¹ * a'⁻¹ ∈ Gal K) →
  IsRep k ρ → IsUnramifiedAlmostEverywhere k ρ → Irr K ρ → (∀ j, (μ j).Nodup) → PolIf b k ι ρ → W.Aut K ι μ ρ → W.Aut k ι μ ρ
def TwoStep : Prop := W.Ctx fun p _ ι b => ∀ (k K L : Fld) (n : ℕ) (μ : HTw p) (ρ : Rep p n), Nice k → Nice K → Nice L → k ≤ K → k ≤ L →
  Stable (Gal k) K → L ⊓ K = k → IsRep k ρ → IsUnramifiedAlmostEverywhere k ρ → Irr (L ⊔ K) ρ → (∀ j, (μ j).Nodup) → PolIf b k ι ρ →
  W.Aut K ι μ ρ → W.Aut L ι μ ρ → W.Aut k ι μ ρ
def Desc : Prop := ∀ (k : Kind) (b : Prop) (𝒞 : Cls), W.GaloisRepOfForms b → 𝒞.Up → 𝒞.Pol b → W.PotentialAutomorphyAvoiding k 𝒞 →
  ∀ (p n : ℕ) [Fact p.Prime] (F : Fld) (ι : Ql p ≃+* ℂ) (μ : HTw p) (ρ : Rep p n), IsCMNumberField₂ F → (∀ z : Qb, z ^ (2 * p) = 1 → z ∈ F) →
  0 < n → RegGeom k F μ ρ → IrrInf F ρ → 𝒞 p n ι μ F ρ → W.Aut F ι μ ρ
def IndUp : Prop := ForAllPrimes fun p _ => ∀ (ι : Ql p ≃+* ℂ) (F K : Fld) (n m d : ℕ) (x : Fin d → AbsGaloisRat) (σ : Rep p m) (r : Rep p n) (ν : HTw p),
  Nice F → Nice K → F ≤ K → Stable (Gal F) K → 0 < n → IsRep K σ → IsRep F r → IsUnramifiedAlmostEverywhere F r → Irr F r → IsInd F K x σ r → W.Aut K ι ν σ →
  W.Aut F ι (fun j => ∑ i, ν (j.comp (x i : Qb →+* Qb))) r
def UninducingProperty : Prop := W.Ctx fun p _ ι b => ∀ (L M : Fld) (n m d : ℕ) (x : Fin d → AbsGaloisRat) (σ : Rep p m) (r : Rep p n) (π : W.C L) (w : ℤ),
  Nice L → Nice M → L ≤ M → Stable (Gal L) M → IsRep M σ → Irr M σ → IsRep L r → IsUnramifiedAlmostEverywhere L r → IsInd L M x σ r → FrobeniusSatakeMatch ι {π} w r →
  Alg {π} w → Reg {π} → IsPolarisedIf (W := W) b {π} → ∃ s : W.C M, FrobeniusSatakeMatch ι {s} w σ ∧ IsPolarisedIf (W := W) b {s} ∧
    (∀ j : Qb →+* ℂ, ∑ i, W.inf s (j.comp (x i : Qb →+* Qb)) = W.inf π j) ∧ ∀ P, P.IsMaximal → W.sph π P → W.sph s P
def Untensoring : Prop := W.Ctx fun p _ ι b => ∀ (L : Fld) (n N : ℕ) (a : Fin (N + 1) → ℕ) (ρ : Rep p n) (A : ∀ j, Rep p (a j))
  (R : ∀ j, Rep p (n * a j)) (α β : Fin (N + 1) → W.C L) (w : ℤ) (u : Fin (N + 1) → ℤ), Nice L → 0 < n → (a 0) ^ 2 * (n * (a 0) ^ 2) ^ 2 < N →
  IsRep L ρ → IsUnramifiedAlmostEverywhere L ρ → PolIf b L ι ρ →
  (∀ j, IsRep L (A j) ∧ IsUnramifiedAlmostEverywhere L (A j) ∧ StrIrr L (A j) ∧ IsTens (Gal L) ρ (A j) (R j) ∧ FrobeniusSatakeMatch ι {α j} (u j) (A j) ∧ Alg {α j} (u j) ∧
    IsPolarisedIf (W := W) b {α j} ∧ FrobeniusSatakeMatch ι {β j} (w + u j) (R j) ∧ Alg {β j} (w + u j) ∧ Reg {β j}) →
  (∀ j, j ≠ 0 → (∀ τ, IsTens (Gal L) (R 0) (A j) τ → Irr L τ) ∧ ∀ e, (pairwiseSums (W.inf (β 0) e) (W.inf (α j) e)).Nodup) →
  (∀ i j, i ≠ j → (∀ τ, IsTens (Gal L) (A i) (A j) τ → Irr L τ) ∧ ∀ e, (pairwiseSums (W.inf (α i) e) (W.inf (α j) e)).Nodup) →
  ∃ s : W.C L, FrobeniusSatakeMatch ι {s} w ρ ∧ Alg {s} w ∧ Reg {s} ∧ IsPolarisedIf (W := W) b {s} ∧
    ∀ j, IsSatakeTensor₂ (W := W) {s} {α j} {β j} ∧ ∀ e, pairwiseSums (W.inf s e) (W.inf (α j) e) = W.inf (β j) e
def RedInf (k : Kind) : Prop := W.PotentialAutomorphyPolarised k → W.FontaineMazur₂ k Nice fun _ _ _ _ _ F ρ => IrrInf F ρ ∧ Pol F ρ
def RedOdd (k : Kind) : Prop := GeometricSummands k → (W.FontaineMazur₂ k Nice fun _ _ _ _ _ F ρ => IrrInf F ρ ∧ Pol F ρ) →
  (W.FontaineMazur₂ k Nice fun _ n _ _ _ F ρ => Odd n ∧ Irr F ρ ∧ PolAny F ρ) ∧ W.FontaineMazur₂ k Nice fun _ n _ _ _ F ρ => n = 2 ∧ Irr F ρ ∧ Pol F ρ
def RedCls (k : Kind) : Prop := ∀ 𝒞 : Cls, W.GaloisRepOfForms False → 𝒞.Up → W.PotentialAutomorphyAvoiding k 𝒞 →
  W.FontaineMazur₂ k Nice fun p n _ ι μ F ρ => IrrInf F ρ ∧ 𝒞 p n ι μ F ρ
def RedAll (k : Kind) : Prop := GeometricSummands k → (W.FontaineMazur₂ k Nice fun _ _ _ _ _ F ρ => IrrInf F ρ) → W.FontaineMazur₂ k Nice fun _ _ _ _ _ F ρ => Irr F ρ
def ClsUp : Prop := clsPol.Up ∧ clsPol.Pol True ∧ clsAll.Up ∧ clsExt.Up ∧ clsSym.Up
def RedInd (k : Kind) : Prop := W.GaloisRepOfForms False → (W.FontaineMazur₂ k Nice fun p n _ ι μ F ρ => IrrInf F ρ ∧ clsExt p n ι μ F ρ) →
  W.FontaineMazur₂ k Nice fun p _ _ ι μ F ρ => IrrInf F ρ ∧ IsPureWeight ι μ ∧ RealCyc p F
def IrrOf (k : Kind) : Prop := GeometricSummands k → (W.FontaineMazur₂ k Nice fun _ _ _ _ _ F ρ => Irr F ρ) → ForAllPrimes fun p _ => ∀ (F : Fld) (ι : Ql p ≃+* ℂ)
  (π : W.C F) (w : ℤ) (n : ℕ) (μ : HTw p) (ρ : Rep p n), Nice F → Alg {π} w → IsSemisimpleOver F ρ → RegGeom k F μ ρ → FrobeniusSatakeMatch ι {π} w ρ →
  Irr F ρ ∧ WtI ι {π} w μ
def GeoAll (k : Kind) : Prop := W.GaloisRepOfForms False → W.GeoC k False → ForAllPrimes fun p _ => ∀ (F : Fld) (ι : Ql p ≃+* ℂ) (π : W.C F) (w : ℤ) (n : ℕ)
  (ρ : Rep p n), Nice F → Alg {π} w → Reg {π} → IsRep F ρ → IsSemisimpleOver F ρ → FrobeniusSatakeMatch ι {π} w ρ → ∃ μ, RegGeom k F μ ρ
def AutomorphyComparison : Prop := ∀ (p n : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ) (μ : HTw p) (ρ : Rep p n), IsTotallyRealOrCM F → 0 < n →
  (W.Aut F ι μ ρ ↔ St.Aut F ι μ ρ)
def RegularAlgebraicComparison : Prop := ∀ (F : Fld) [NumberField F], IsTotallyRealOrCM F → (∀ (f : RamanujanSelberg.Form F) (e : ℤ), UnitaryTraceFormula.RegAlgTw f e → HasSatakeAlmostEverywhere f.φ → ∃ π : W.C F, W.rk π = f.n ∧
    Alg {π} ((f.n : ℤ) - 1 - e) ∧ Reg {π} ∧ ForAllPrimes fun p _ => ∀ (ι : Ql p ≃+* ℂ),
      (∀ ρ : Rep p f.n, AttachedAlmostEverywhere ι f.φ e ρ ↔ FrobeniusSatakeMatch ι {π} ((f.n : ℤ) - 1 - e) ρ) ∧ ∀ μ, Wt ι f.φ e μ ↔ WtI ι {π} ((f.n : ℤ) - 1 - e) μ) ∧
  (GaloisRepExistsAlmostEverywhere ↔ W.GaloisRepOfForms False)
def Uniq : Prop := GaloisRepresentationUnique ∧ StrongMultiplicityOneForAttached
structure Red : Prop where
  cusp : W.Cusp
  pin : W.Pin
  cyc : W.CycStep
  ab : W.AbDesc
  two : W.TwoStep
  desc : W.Desc
  ind : W.IndUp
  unind : W.UninducingProperty
  unten : W.Untensoring
end World
end RegularReciprocity
end
end
section
open scoped NumberField Matrix
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace World
variable {W : World}
structure Skel (W : World) : Prop where
  inf : ∀ k, W.RedInf k
  odd : ∀ k, W.RedOdd k
  cls : ∀ k, W.RedCls k
  all : ∀ k, W.RedAll k
  ind : ∀ k, W.RedInd k
  irr : ∀ k, W.IrrOf k
  geo : ∀ k, W.GeoAll k
  up : ClsUp
  aut : W.AutomorphyComparison
  ra : W.RegularAlgebraicComparison
  uniq : Uniq
namespace Skel
variable (S : W.Skel)
include S
theorem fmon {k : Kind} {𝒞 : ∀ (p n : ℕ) [Fact p.Prime], Fld → Rep p n → Prop}
    (h : W.FontaineMazur₂ k Nice fun p n _ _ _ F ρ => 𝒞 p n F ρ) : FontaineMazurLanglandsOn k (fun F _ => IsTotallyRealOrCM F) 𝒞 :=
  fun p n _ F _ ι μ ρ a b c d => (S.aut p n F ι μ ρ a b).1 (h p n F ι μ ρ ⟨_, a⟩ b c d)
theorem l12 {k : Kind} (hp : GeometricSummands k) (pa : W.PotentialAutomorphyPolarised k) : FontaineMazurCyclotomicIrred k ∧ FontaineMazurOddRank k ∧ FontaineMazurRankTwo k :=
  have h := S.inf k pa
  ⟨S.fmon h, S.fmon (S.odd k hp h).1, S.fmon (S.odd k hp h).2⟩
theorem galoisRepOfForms_false_of_exists (l3 : GaloisRepExistsAlmostEverywhere) : W.GaloisRepOfForms False := by
  haveI : NumberField (⊥ : Fld) := NumberField.of_ringEquiv ℚ _ (IntermediateField.botEquiv ℚ Qb).symm.toRingEquiv
  have : IsTotallyRealOrCM (⊥ : Fld) := Or.inl (IsTotallyReal.ofRingEquiv (IntermediateField.botEquiv ℚ Qb).symm.toRingEquiv)
  exact (S.ra ⊥ this).2.1 l3
theorem l4pure {k : Kind} (l3 : GaloisRepExistsAlmostEverywhere) (pa : W.PAe k) : FontaineMazurPureWeights k := fun p n _ F _ ι μ ρ a b c d e f =>
  (S.aut p n F ι μ ρ a b).1 (S.ind k (S.galoisRepOfForms_false_of_exists l3) (S.cls k _ (S.galoisRepOfForms_false_of_exists l3) S.up.2.2.2.1 pa) p n F ι μ ρ ⟨_, a⟩ b c ⟨d, e, f⟩)
theorem l4sym (l3 : GaloisRepExistsAlmostEverywhere) (pa : W.PAs) : FontaineMazurSymmetricMonodromy := fun p n _ F _ ι μ ρ a b c d e f =>
  (S.aut p n F ι μ ρ a b).1 (S.cls _ _ (S.galoisRepOfForms_false_of_exists l3) S.up.2.2.2.2 pa p n F ι μ ρ ⟨_, a⟩ b c ⟨d, e, f⟩)
theorem fontaineMazur_irreducible_of_potentialAutomorphy {k : Kind} (hp : GeometricSummands k) (l3 : GaloisRepExistsAlmostEverywhere) (pa : W.PotentialAutomorphyAll k) : W.FontaineMazur₂ k Nice fun _ _ _ _ _ F ρ => Irr F ρ :=
  S.all k hp fun p n _ F ι μ ρ a b c d => S.cls k _ (S.galoisRepOfForms_false_of_exists l3) S.up.2.2.1 pa p n F ι μ ρ a b c ⟨d, trivial⟩
theorem l4 {k : Kind} (hp : GeometricSummands k) (l3 : GaloisRepExistsAlmostEverywhere) (pa : W.PotentialAutomorphyAll k) : FontaineMazurIrreducible k := S.fmon (S.fontaineMazur_irreducible_of_potentialAutomorphy hp l3 pa)
theorem key {k : Kind} (hp : GeometricSummands k) (l3 : GaloisRepExistsAlmostEverywhere) (pa : W.PotentialAutomorphyAll k) (g : W.GeoC k False) :
    ForAllRegularAlgebraic fun p _ F _ ι f e => ∀ ρ : Rep p f.n, IsRep F ρ → IsSemisimpleOver F ρ → AttachedAlmostEverywhere ι f.φ e ρ →
      Irr F ρ ∧ ∃ μ, RegGeom k F μ ρ ∧ Wt ι f.φ e μ := by
  intro p _ F _ ι f e a b c ρ r s t
  obtain ⟨π, -, al, rg, br⟩ := (S.ra F a).1 f e b c
  have m := ((br p ι).1 ρ).1 t
  obtain ⟨μ, hμ⟩ := S.geo k (S.galoisRepOfForms_false_of_exists l3) g p F ι π _ _ ρ ⟨_, a⟩ al rg r s m
  have := S.irr k hp (S.fontaineMazur_irreducible_of_potentialAutomorphy hp l3 pa) p F ι π _ _ μ ρ ⟨_, a⟩ al s hμ m
  exact ⟨this.1, μ, hμ, ((br p ι).2 μ).2 this.2⟩
theorem galoisRep_irreducible_and_geometric_of_summands {k : Kind} (hp : GeometricSummands k) (l3 : GaloisRepExistsAlmostEverywhere) (pa : W.PotentialAutomorphyAll k) (g : W.GeoC k False) : GaloisRepresentationIrreducible ∧ GaloisRepresentationGeometric k :=
  ⟨fun p _ F _ ι f e a b c ρ r s t => (S.key hp l3 pa g p F ι f e a b c ρ r s t).1,
    fun p _ F _ ι f e a b c ρ r s t => (S.key hp l3 pa g p F ι f e a b c ρ r s t).2⟩
theorem main_theorem_of_geometric_summands {k : Kind} (hp : GeometricSummands k) (l3 : GaloisRepExistsAlmostEverywhere) (pa : W.PotentialAutomorphyAll k) (g : W.GeoC k False) : RegularGlobalReciprocity k :=
  ⟨S.l4 hp l3 pa, fun p _ F _ ι f e a b c =>
    let ⟨ρ, x, y, u, z⟩ := l3 p F ι f e a b c
    ⟨ρ, x, (S.key hp l3 pa g p F ι f e a b c ρ x y z).1, u, z⟩⟩
theorem bij {k : Kind} (hp : GeometricSummands k) (l3 : GaloisRepExistsAlmostEverywhere) (pa : W.PotentialAutomorphyAll k) (g : W.GeoC k False) : ReciprocityBijection k :=
  ⟨S.l4 hp l3 pa, fun p _ F _ ι f e a b c =>
    let ⟨ρ, x, y, _, z⟩ := l3 p F ι f e a b c
    let ⟨i, μ, s, t⟩ := S.key hp l3 pa g p F ι f e a b c ρ x y z
    ⟨ρ, μ, s, i, t, z⟩, S.uniq.1, S.uniq.2⟩
end Skel
theorem potentialAutomorphyAvoiding_deRham_of_pst (u : GlobalPotSemistableOfBerger) (b : BergerDeRhamPotSemistable) {𝒞 : Cls} (h : W.PotentialAutomorphyAvoiding .pst 𝒞) : W.PotentialAutomorphyAvoiding .dR 𝒞 := by
  intro p n _ F ι μ ρ Fav a c d e f g i j k
  obtain ⟨nf, cm⟩ := a
  obtain ⟨L, x, y, z, π, w, s, t, -⟩ := h p n F ι μ ρ Fav ⟨nf, cm⟩ c d
    (regGeom_iff.2 ⟨u b p n F μ ρ inferInstance (regGeom_iff.1 e).1, (regGeom_iff.1 e).2⟩) f g i j k
  exact ⟨L, x, y, z, π, w, s, t, nofun⟩
theorem potentialAutomorphyAvoiding_pst {𝒞 : Cls} (h : W.PotentialAutomorphyAvoiding .dR 𝒞) : W.PotentialAutomorphyAvoiding .pst 𝒞 := by
  intro p n _ F ι μ ρ Fav a c d e f g i j k
  obtain ⟨L, x, y, z, π, w, s, t, -⟩ := h p n F ι μ ρ Fav a c d ⟨e.rep, e.unr, fun P a b => ⟨trivial, (e.loc P a b).2⟩, e.reg⟩ f g i j k
  exact ⟨L, x, y, z, π, w, s, t, nofun⟩
theorem geometric_potSemistable_of_deRham (u : GlobalPotSemistableOfBerger) (b : BergerDeRhamPotSemistable) {s : Prop} (h : W.GeoC .dR s) : W.GeoC .pst s := by
  intro p _ F ι π w n ρ a c d e f g i j k
  obtain ⟨μ, x, y⟩ := h p F ι π w n ρ a c d e f g i j k
  obtain ⟨_, cm⟩ := a
  exact ⟨μ, regGeom_iff.2 ⟨u b p n F μ ρ inferInstance (regGeom_iff.1 x).1, (regGeom_iff.1 x).2⟩, y⟩
end World
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.AlmostEverywhereDual
open St

theorem almostEvery_true : AEv fun _ => True := ⟨∅, fun _ _ _ => trivial⟩
theorem almostAll_mono {q r : Ideal Zb → Prop} (h : AEv q) (f : ∀ P, P.IsMaximal → q P → r P) : AEv r := by
  obtain ⟨B, hB⟩ := h
  exact ⟨B, fun P hP ho => f P hP (hB P hP ho)⟩
theorem almostEvery_and₂ {q r : Ideal Zb → Prop} (h : AEv q) (h' : AEv r) : AEv fun P => q P ∧ r P := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨B', hB'⟩ := h'
  exact ⟨B ∪ B', fun P hP ho => ⟨hB P hP fun p hp => ho p (Finset.mem_union_left _ hp),
    hB' P hP fun p hp => ho p (Finset.mem_union_right _ hp)⟩⟩
theorem aev_forall_mem_multiset {α : Type*} (A : Multiset α) {q : α → Ideal Zb → Prop} (h : ∀ a ∈ A, AEv (q a)) :
    AEv fun P => ∀ a ∈ A, q a P := by
  induction A using Multiset.induction_on with
  | empty => exact almostAll_mono almostEvery_true fun _ _ _ a ha => by simp at ha
  | cons a A ih =>
    refine almostAll_mono (almostEvery_and₂ (h a (Multiset.mem_cons_self a A))
      (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))) fun P _ hP b hb => ?_
    rcases Multiset.mem_cons.1 hb with rfl | hb
    · exact hP.1
    · exact hP.2 b hb
theorem almostEvery_forall_finset {α : Type*} (A : Finset α) {q : α → Ideal Zb → Prop} (h : ∀ a ∈ A, AEv (q a)) :
    AEv fun P => ∀ a ∈ A, q a P := aev_forall_mem_multiset A.val h
theorem almostEvery_forall_fintype {α : Type*} [Fintype α] {q : α → Ideal Zb → Prop} (h : ∀ a, AEv (q a)) :
    AEv fun P => ∀ a, q a P :=
  almostAll_mono (almostEvery_forall_finset Finset.univ fun a _ => h a) fun _ _ hP a => hP a (Finset.mem_univ a)
theorem isFiniteOverRat_of_nice {k : Fld} (h : Nice k) : IsFiniteOverRat k := by
  obtain ⟨_, _⟩ := h
  infer_instance
theorem exists_maximal_of_almostEvery (B : Basic) {k : Fld} (hk : IsFiniteOverRat k) {q : Ideal Zb → Prop} (h : AEv q) :
    ∃ P, P.IsMaximal ∧ q P := ((B.frob k hk).2.2 q h).1
theorem almostEvery_forall_smul (B : Basic) {k : Fld} (hk : IsFiniteOverRat k) {q : Ideal Zb → Prop} (h : AEv q) :
    AEv fun P => ∀ s : AbsGaloisRat, q (s • P) := ((B.frob k hk).2.2 q h).2
theorem exists_emb : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom⟩
end RegularReciprocity.AlmostEverywhereDual
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.AlmostEverywhereDual
open St
open World
theorem bindMap {α β γ : Type*} (A : Multiset α) (f : α → β) (g : β → Multiset γ) :
    (A.map f).bind g = A.bind fun a => g (f a) := by
  simp [Multiset.bind, Multiset.map_map, Function.comp_def]
section ip
variable {W : World} {k : Fld}
theorem isobaricSatake_singleton (π : W.C k) (P : Ideal Zb) : satI ({π} : W.I k) P = W.sat π P := by simp [satI]
theorem isobaricInfinityType_singleton (π : W.C k) (j : Qb →+* ℂ) : isobaricInfinityType ({π} : W.I k) j = W.inf π j := by simp [isobaricInfinityType]
theorem rank_single (π : W.C k) : rank ({π} : W.I k) = W.rk π := by simp [rank]
theorem isobaricInfinityType_cons (a : W.C k) (A : W.I k) (j : Qb →+* ℂ) : isobaricInfinityType (a ::ₘ A) j = W.inf a j + isobaricInfinityType A j := by
  simp [isobaricInfinityType]
theorem ip_cons_eq_count_add (a : W.C k) (A B : W.I k) : ip (a ::ₘ A) B = B.count a + ip A B := by simp [ip]
theorem sum_ite_count (a : W.C k) (B : W.I k) : (B.map fun b => if b = a then 1 else 0).sum = B.count a := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons b B ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases h : b = a
    · subst h; simp [add_comm]
    · have h' : ¬ a = b := fun e => h e.symm
      simp [h, h']
theorem multiplicityInner_comm (A B : W.I k) : ip A B = ip B A := by
  induction A using Multiset.induction_on with
  | empty => simp [ip]
  | cons a A ih =>
    rw [ip_cons_eq_count_add, ih]
    have : ip B (a ::ₘ A) = ip B A + (B.map fun b => if b = a then 1 else 0).sum := by
      simp only [ip, Multiset.count_cons, Multiset.sum_map_add]
    rw [this, sum_ite_count, add_comm]
theorem multiplicityInner_eq_sum (A B : W.I k) : ip A B = ∑ m ∈ A.toFinset, A.count m * B.count m := by
  rw [ip, Finset.sum_multiset_map_count]
  simp
theorem exists_common_of_multiplicityInner_eq_one {A B : W.I k} (h : ip A B = 1) :
    ∃ s, A.count s = 1 ∧ B.count s = 1 ∧ ∀ t ∈ A, t ∈ B → t = s := by
  rw [multiplicityInner_eq_sum] at h
  obtain ⟨s, hs, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := A.toFinset)
    (f := fun m => A.count m * B.count m) (by rw [h]; exact one_ne_zero)
  have hle : A.count s * B.count s ≤ 1 := h ▸ Finset.single_le_sum (f := fun m => A.count m * B.count m)
    (fun _ _ => Nat.zero_le _) hs
  have h1 : A.count s * B.count s = 1 := by
    have : 0 < A.count s * B.count s := Nat.pos_of_ne_zero hne
    omega
  have ha : A.count s = 1 := Nat.dvd_one.1 ⟨_, h1.symm⟩
  have hb : B.count s = 1 := Nat.dvd_one.1 ⟨A.count s, by rw [mul_comm]; exact h1.symm⟩
  refine ⟨s, ha, hb, fun t ht ht' => ?_⟩
  by_contra hts
  have hsplit := Finset.add_sum_erase A.toFinset (fun m => A.count m * B.count m) hs
  have ht2 : t ∈ A.toFinset.erase s := Finset.mem_erase.2 ⟨hts, Multiset.mem_toFinset.2 ht⟩
  have hle2 := Finset.single_le_sum (f := fun m => A.count m * B.count m) (fun _ _ => Nat.zero_le _) ht2
  have hpos : 0 < A.count t * B.count t :=
    Nat.mul_pos (Multiset.count_pos.2 ht) (Multiset.count_pos.2 ht')
  omega
theorem eq_singleton_of_multiplicityInner_eq_one {A : W.I k} (h0 : A ≠ 0) (h : ip A A = 1) : ∃ π, A = {π} := by
  obtain ⟨s, hs, -, hall⟩ := exists_common_of_multiplicityInner_eq_one h
  refine ⟨s, ?_⟩
  have hc : Multiset.card A = 1 := by
    rw [← hs]
    exact (Multiset.count_eq_card.2 fun x hx => (hall x hx hx).symm).symm
  obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 hc
  have : a = s := hall a (by simp) (by simp)
  rw [this]
end ip
section mul
theorem card_mulM (s t : Multiset ℂ) : Multiset.card (mulM s t) = Multiset.card s * Multiset.card t := by
  simp [mulM, Multiset.card_bind, Function.comp_def]
theorem mulM_cons (a : ℂ) (s t : Multiset ℂ) : mulM (a ::ₘ s) t = t.map (a * ·) + mulM s t := by
  simp [mulM]
theorem mulM_zero' (t : Multiset ℂ) : mulM 0 t = 0 := by simp [mulM]
theorem mulM_add (s s' t : Multiset ℂ) : mulM (s + s') t = mulM s t + mulM s' t := by
  simp [mulM]
theorem mulM_map (a : ℂ) (s t : Multiset ℂ) : mulM (s.map (a * ·)) t = (mulM s t).map (a * ·) := by
  induction s using Multiset.induction_on with
  | empty => simp [mulM]
  | cons b s ih =>
    simp only [Multiset.map_cons, mulM_cons, ih, Multiset.map_add, Multiset.map_map, Function.comp_def, mul_assoc]
theorem mulM_comm (s t : Multiset ℂ) : mulM s t = mulM t s := by
  induction s using Multiset.induction_on with
  | empty => simp [mulM]
  | cons a s ih =>
    rw [mulM_cons, ih]
    simp only [mulM, Multiset.map_cons, Multiset.bind_cons, mul_comm]
theorem mulM_assoc (a b c : Multiset ℂ) : mulM (mulM a b) c = mulM a (mulM b c) := by
  induction a using Multiset.induction_on with
  | empty => simp [mulM]
  | cons x a ih => rw [mulM_cons, mulM_add, mulM_map, ih, mulM_cons]
theorem mulM_inv (s t : Multiset ℂ) : (mulM s t).map (·⁻¹) = mulM (s.map (·⁻¹)) (t.map (·⁻¹)) := by
  induction s using Multiset.induction_on with
  | empty => simp [mulM]
  | cons a s ih =>
    simp only [Multiset.map_cons, mulM_cons, Multiset.map_add, ih, Multiset.map_map, Function.comp_def, mul_inv]
theorem mulM_single (u : ℂ) (t : Multiset ℂ) : mulM {u} t = t.map (u * ·) := by simp [mulM]
theorem multiset_map_inv_map_inv (s : Multiset ℂ) : (s.map (·⁻¹)).map (·⁻¹) = s := by
  simp [Multiset.map_map, Function.comp_def]
theorem tensor_swap (a b a' : Multiset ℂ) :
    mulM (mulM a b) (a'.map (·⁻¹)) = mulM a ((mulM a' (b.map (·⁻¹))).map (·⁻¹)) := by
  rw [mulM_inv, multiset_map_inv_map_inv, mulM_assoc, mulM_comm b]
end mul
end RegularReciprocity.AlmostEverywhereDual
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.AlmostEverywhereDual
open St
open World
variable {W : World} {k K : Fld}
theorem good (L : W.Laws) (hk : Nice k) (A : W.I k) :
    AEv fun P => isobaricSpherical A P ∧ Multiset.card (satI A P) = rank A ∧ 0 ∉ satI A P := by
  refine almostAll_mono (aev_forall_mem_multiset A fun π _ => (L.bas k hk π).2.1) fun P hP h => ⟨h, ?_, ?_⟩
  · simp only [satI, rank, Multiset.card_bind]
    exact congrArg _ (Multiset.map_congr rfl fun π hπ => ((L.bas k hk π).2.2.1 P hP (h π hπ)).1)
  · intro h0
    obtain ⟨π, hπ, h1⟩ := Multiset.mem_bind.1 h0
    exact ((L.bas k hk π).2.2.1 P hP (h π hπ)).2.1 h1
theorem card_isobaricInfinityType (L : W.Laws) (hk : Nice k) (A : W.I k) (j : Qb →+* ℂ) :
    Multiset.card (isobaricInfinityType A j) = rank A := by
  simp only [isobaricInfinityType, rank, Multiset.card_bind]
  exact congrArg _ (Multiset.map_congr rfl fun π _ => ((L.bas k hk π).2.2.2.2 j).1)
theorem rank_eq_of_sat (B : Basic) (L : W.Laws) (hk : Nice k) {A : W.I k} (hk' : Nice K) {A₂ : W.I K}
    (h : AEv fun P => Multiset.card (satI A₂ P) = Multiset.card (satI A P)) : rank A₂ = rank A := by
  obtain ⟨P, -, h1, h2, h3⟩ := exists_maximal_of_almostEvery B (isFiniteOverRat_of_nice hk)
    (almostEvery_and₂ h (almostEvery_and₂ (good L hk A) (good L hk' A₂)))
  rw [← h2.2.1, ← h3.2.1, h1]
theorem reg_false (L : W.Laws) (hk : Nice k) {a b : W.C k} {C : W.I k} (h : Reg (a ::ₘ b ::ₘ C))
    {j : Qb →+* ℂ} (e : W.inf a j = W.inf b j) : False := by
  have h1 := h j
  rw [isobaricInfinityType_cons, isobaricInfinityType_cons] at h1
  obtain ⟨z, hz⟩ : ∃ z, z ∈ W.inf a j := by
    apply Multiset.card_pos_iff_exists_mem.1
    rw [((L.bas k hk a).2.2.2.2 j).1]
    exact (L.bas k hk a).1
  exact Multiset.disjoint_left.1 (Multiset.nodup_add.1 h1).2.2 hz (Multiset.mem_add.2 (Or.inl (e ▸ hz)))
theorem reg_eq (L : W.Laws) (hk : Nice k) {A : W.I k} (h : Reg A) {a b : W.C k} (ha : a ∈ A) (hb : b ∈ A)
    {j : Qb →+* ℂ} (e : W.inf a j = W.inf b j) : a = b := by
  by_contra hab
  have hb' : b ∈ A.erase a := (Multiset.mem_erase_of_ne (fun x => hab x.symm)).2 hb
  have : A = a ::ₘ b ::ₘ (A.erase a).erase b := by
    rw [Multiset.cons_erase hb', Multiset.cons_erase ha]
  rw [this] at h
  exact reg_false L hk h e
theorem reg_nodup (L : W.Laws) (hk : Nice k) {A : W.I k} (h : Reg A) : A.Nodup ∧ ip A A = Multiset.card A := by
  obtain ⟨j⟩ := exists_emb
  have hn : A.Nodup := by
    rw [Multiset.nodup_iff_le]
    intro a hle
    obtain ⟨C, rfl⟩ := Multiset.le_iff_exists_add.1 hle
    have h' : Reg (a ::ₘ a ::ₘ C) := by simpa using h
    exact reg_false L hk h' (j := j) rfl
  refine ⟨hn, ?_⟩
  have : A.map (fun a => A.count a) = A.map fun _ => 1 :=
    Multiset.map_congr rfl fun a ha => Multiset.count_eq_one_of_mem hn ha
  rw [ip, this]
  simp
theorem dual_ex (L : W.Laws) (hk : Nice k) (A : W.I k) :
    ∃ B, IsSatakeDual A B ∧ ∀ j, isobaricInfinityType B j = (isobaricInfinityType A j).map (- ·) := by
  choose f hf using L.du k hk
  refine ⟨A.map f, almostAll_mono (good L hk A) fun P hP h => ?_, fun j => ?_⟩
  · simp only [satI, bindMap, Multiset.map_bind]
    exact Multiset.bind_congr fun π hπ => ((hf π).2.1 P hP).2 (h.1 π hπ)
  · simp only [isobaricInfinityType, bindMap, Multiset.map_bind]
    exact Multiset.bind_congr fun π _ => (hf π).2.2 j
theorem alg_mem {A : W.I k} {w : ℤ} (h : Alg A w) {π : W.C k} (hπ : π ∈ A) : Alg ({π} : W.I k) w := by
  intro j z hz
  rw [isobaricInfinityType_singleton] at hz
  exact h j z (Multiset.mem_bind.2 ⟨π, hπ, hz⟩)
theorem tempered_and_infinity_type_conj_of_algebraic (L : W.Laws) (hk : Nice k) {A : W.I k} {w : ℤ} (h : Alg A w) :
    IsTemperedAlmostEverywhere₂ A ∧ ∀ j, isobaricInfinityType A (conjugateEmbedding₂ j) = (isobaricInfinityType A j).map (- ·) := by
  refine ⟨almostAll_mono (good L hk A) fun P hP hg z hz => ?_, fun j => ?_⟩
  · obtain ⟨π, hπ, h1⟩ := Multiset.mem_bind.1 hz
    exact (L.ram k hk π w (alg_mem h hπ)).1 P hP (hg.1 π hπ) z h1
  · simp only [isobaricInfinityType, Multiset.map_bind]
    exact Multiset.bind_congr fun π hπ => (L.ram k hk π w (alg_mem h hπ)).2 j
theorem isobaric_ext_of_powerSums (B : Basic) (L : W.Laws) (hk : Nice k) {A A' : W.I k}
    (h : AEv fun P => ∀ N : ℕ, 0 < N → pw A P N = pw A' P N) : A = A' := by
  refine L.smo k hk A A' (almostAll_mono (almostEvery_and₂ h (almostEvery_and₂ (good L hk A) (good L hk A'))) fun P hP hg => ?_)
  obtain ⟨h1, h2, h3⟩ := hg
  have hd : 0 < resDeg k P := ((B.frob k (isFiniteOverRat_of_nice hk)).1 P hP).2.2.1
  refine B.ms.1 _ _ h2.2.2 h3.2.2 fun N hN => ?_
  have := h1 (resDeg k P * N) (Nat.mul_pos hd hN)
  simpa [pw, hd] using this
theorem conj_ex (L : W.Laws) (hk : Nice k) (hK : Nice K) {s : AbsGaloisRat} (hs : Moves s k K) (A : W.I k) :
    ∃ B : W.I K, IsGaloisConjugate₂ s A B ∧ Multiset.card B = Multiset.card A ∧
      (∀ P, P.IsMaximal → (isobaricSpherical B (s • P) ↔ isobaricSpherical A P)) ∧ ∀ j : Qb →+* ℂ, isobaricInfinityType B j = isobaricInfinityType A (j.comp (s : Qb →+* Qb)) := by
  choose f hf using L.cj k K s hk hK hs
  refine ⟨A.map f, almostAll_mono (good L hk A) fun P hP h => ?_, by simp, fun P hP => ?_, fun j => ?_⟩
  · simp only [satI, bindMap]
    exact Multiset.bind_congr fun π hπ => ((hf π).2.1 P hP).2 (h.1 π hπ)
  · constructor
    · intro h π hπ
      exact ((hf π).2.1 P hP).1.1 (h (f π) (Multiset.mem_map_of_mem f hπ))
    · intro h π hπ
      obtain ⟨τ, hτ, rfl⟩ := Multiset.mem_map.1 hπ
      exact ((hf τ).2.1 P hP).1.2 (h τ hτ)
  · simp only [isobaricInfinityType, bindMap]
    exact Multiset.bind_congr fun π _ => (hf π).2.2 j
theorem rank_tensor₂ (B : Basic) (L : W.Laws) (hk : Nice k) {A C T : W.I k} (h : IsSatakeTensor₂ A C T) :
    rank T = rank A * rank C := by
  obtain ⟨P, -, h1, h2, h3, h4⟩ := exists_maximal_of_almostEvery B (isFiniteOverRat_of_nice hk)
    (almostEvery_and₂ h (almostEvery_and₂ (good L hk A) (almostEvery_and₂ (good L hk C) (good L hk T))))
  rw [← h2.2.1, ← h3.2.1, ← h4.2.1, h1, card_mulM]
theorem isSatakeTensor_comm {A C T : W.I k} (h : IsSatakeTensor₂ A C T) : IsSatakeTensor₂ C A T :=
  almostAll_mono h fun P _ e => by rw [e, mulM_comm]
theorem multiplicityInner_tensor_adjoint (L : W.Laws) (hk : Nice k) {A C T A' C' T' : W.I k} (h : IsSatakeTensor₂ A C T) (hd : IsSatakeDual C C')
    (h' : IsSatakeTensor₂ A' C' T') : ip T A' = ip A T' := by
  refine L.px1 k hk T A' A T' (almostAll_mono (almostEvery_and₂ h (almostEvery_and₂ hd h')) fun P _ hg => ?_)
  obtain ⟨h1, h2, h3⟩ := hg
  rw [h1, h3, h2, tensor_swap]
end RegularReciprocity.AlmostEverywhereDual
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.AlmostEverywhereDual
open St
open World
variable {W : World} {k K M : Fld}
theorem isobaricSatake_add₂ (A C : W.I k) (P : Ideal Zb) : satI (A + C) P = satI A P + satI C P := by simp [satI]
theorem isobaricSatake_sum {α : Type*} (A : Multiset α) (g : α → W.I k) (P : Ideal Zb) :
    satI (A.map g).sum P = A.bind fun a => satI (g a) P := by
  induction A using Multiset.induction_on with
  | empty => simp [satI]
  | cons a A ih => simp [isobaricSatake_add₂, ih]
theorem card_le_sum {α β : Type*} (A : Multiset α) (g : α → Multiset β) (h : ∀ a, 1 ≤ Multiset.card (g a)) :
    Multiset.card A ≤ Multiset.card (A.map g).sum := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    have := h a
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_add, Multiset.card_cons]
    omega
theorem rank_baseChange₂ (B : Basic) (L : W.Laws) (hk : Nice k) (hK : Nice K) {A : W.I k} {A' : W.I K} (h : IsBC A A') :
    rank A' = rank A :=
  rank_eq_of_sat B L hk hK (almostAll_mono h fun P _ e => by rw [e, Multiset.card_map])
theorem card_le_card_baseChange (B : Basic) (L : W.Laws) (hk : Nice k) (hK : Nice K) (hkK : k ≤ K) {A : W.I k} {A' : W.I K}
    (h : IsBC A A') : Multiset.card A ≤ Multiset.card A' := by
  choose g hg using fun π : W.C k => L.bc k K hk hK hkK ({π} : W.I k)
  have hS : A' = (A.map g).sum := by
    refine L.smo K hK _ _ (almostAll_mono (almostEvery_and₂ h (aev_forall_mem_multiset A fun π _ => hg π)) fun P _ hP => ?_)
    rw [hP.1, isobaricSatake_sum]
    simp only [satI, Multiset.map_bind] at hP ⊢
    refine Multiset.bind_congr fun π hπ => ?_
    have := hP.2 π hπ
    simpa using this.symm
  rw [hS]
  refine card_le_sum A g fun π => ?_
  by_contra hc
  have h0 : g π = 0 := Multiset.card_eq_zero.1 (by omega)
  have h1 := rank_baseChange₂ B L hk hK (hg π)
  rw [h0, rank_single] at h1
  have := (L.bas k hk π).1
  simp [rank] at h1
  omega
theorem pow_chain (s : Multiset ℂ) {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (d1 : x ∣ y) (d2 : y ∣ z) :
    (s.map (· ^ (y / x))).map (· ^ (z / y)) = s.map (· ^ (z / x)) := by
  obtain ⟨a, rfl⟩ := d1
  obtain ⟨b, rfl⟩ := d2
  have e1 : x * a / x = a := Nat.mul_div_cancel_left a hx
  have e2 : x * a * b / (x * a) = b := Nat.mul_div_cancel_left b hy
  have e3 : x * a * b / x = a * b := by rw [mul_assoc]; exact Nat.mul_div_cancel_left _ hx
  rw [e1, e2, e3, Multiset.map_map]
  exact Multiset.map_congr rfl fun z _ => by simp [pow_mul]
theorem baseChange_trans_iff (B : Basic) (hk : Nice k) (hK : Nice K) (hM : Nice M) (hkK : k ≤ K) (hKM : K ≤ M)
    {A : W.I k} {A' : W.I K} {A'' : W.I M} (h : IsBC A A') : IsBC A' A'' ↔ IsBC A A'' := by
  have key : AEv fun P => resDeg k P ∣ resDeg K P ∧ resDeg K P ∣ resDeg M P ∧ 0 < resDeg k P ∧ 0 < resDeg K P := by
    refine almostAll_mono almostEvery_true fun P hP _ => ?_
    have a1 := (B.frob k (isFiniteOverRat_of_nice hk)).1 P hP
    have a2 := (B.frob K (isFiniteOverRat_of_nice hK)).1 P hP
    exact ⟨(a1.2.2.2.2.1 K (isFiniteOverRat_of_nice hK) hkK).1, (a2.2.2.2.2.1 M (isFiniteOverRat_of_nice hM) hKM).1, a1.2.2.1, a2.2.2.1⟩
  constructor
  · intro h2
    refine almostAll_mono (almostEvery_and₂ key (almostEvery_and₂ h h2)) fun P _ hP => ?_
    obtain ⟨⟨d1, d2, p1, p2⟩, e1, e2⟩ := hP
    rw [e2, e1, pow_chain _ p1 p2 d1 d2]
  · intro h2
    refine almostAll_mono (almostEvery_and₂ key (almostEvery_and₂ h h2)) fun P _ hP => ?_
    obtain ⟨⟨d1, d2, p1, p2⟩, e1, e2⟩ := hP
    rw [e2, e1, pow_chain _ p1 p2 d1 d2]
theorem reps_index {r : ℕ} {x : Fin r → AbsGaloisRat} (hx : Reps k K x) : (Gal K).relIndex (Gal k) = r := by
  let φ : Fin r → (Gal k) ⧸ (Gal K).subgroupOf (Gal k) := fun i => QuotientGroup.mk ⟨x i, hx.1 i⟩
  have hφ : Function.Bijective φ := by
    constructor
    · intro i i' e
      have h1 : (x i)⁻¹ * x i' ∈ Gal K := by
        have := QuotientGroup.eq.1 e
        simpa [Subgroup.mem_subgroupOf] using this
      have h2 : (x i')⁻¹ * x i' ∈ Gal K := by simp
      exact (hx.2 _ (hx.1 i')).unique h1 h2
    · intro q
      induction q using QuotientGroup.induction_on with
      | H g =>
        obtain ⟨i, hi, -⟩ := hx.2 g g.2
        refine ⟨i, QuotientGroup.eq.2 ?_⟩
        simpa [Subgroup.mem_subgroupOf] using hi
  have := Nat.card_congr (Equiv.ofBijective φ hφ)
  rw [Subgroup.relIndex, Subgroup.index, ← this]
  simp
theorem map_sum_card {ι α : Type*} [Fintype ι] (f : ι → Multiset α) :
    Multiset.card (∑ i, f i) = ∑ i, Multiset.card (f i) := map_sum Multiset.cardHom f Finset.univ
theorem rank_automorphicInduction (B : Basic) (L : W.Laws) (hk : Nice k) (hK : Nice K) (hkK : k ≤ K) {C : W.I K} {A : W.I k}
    (h : IsAutomorphicInduction C A) : rank A = rank C * (Gal K).relIndex (Gal k) := by
  obtain ⟨r, x, hx⟩ := ((B.gal.1 k K).2.2.2 (isFiniteOverRat_of_nice hK) hkK).2.1
  obtain ⟨j⟩ := exists_emb
  have h1 := L.inductionInfinityType₂ k K hk hK hkK C A h (Fin r) x hx j
  rw [reps_index hx, ← card_isobaricInfinityType L hk A j, h1, map_sum_card]
  simp [card_isobaricInfinityType L hK, mul_comm]
end RegularReciprocity.AlmostEverywhereDual
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.AlmostEverywhereDual
open St
open World
variable {W : World} {k : Fld}
theorem sat_one (L : W.Laws) (hk : Nice k) {χ : W.C k} (hr : W.rk χ = 1) :
    AEv fun P => ∃ u : ℂ, u ≠ 0 ∧ W.sat χ P = {u} := by
  refine almostAll_mono (good L hk {χ}) fun P _ hg => ?_
  obtain ⟨-, h1, h2⟩ := hg
  rw [isobaricSatake_singleton] at h1 h2
  rw [rank_single, hr] at h1
  obtain ⟨u, hu⟩ := Multiset.card_eq_one.1 h1
  refine ⟨u, fun e => h2 ?_, hu⟩
  rw [hu, e]
  simp
theorem twist_single (B : Basic) (L : W.Laws) (hk : Nice k) {χ π : W.C k} (hT : IsTemperedAlmostEverywhere₂ ({χ} : W.I k))
    (h1 : AEv fun P => ∃ u : ℂ, u ≠ 0 ∧ W.sat χ P = {u}) {T : W.I k} (hTen : IsSatakeTensor₂ {χ} {π} T) : ∃ π', T = {π'} := by
  obtain ⟨C', hd, -⟩ := dual_ex L hk ({χ} : W.I k)
  have hTC : IsTemperedAlmostEverywhere₂ C' := by
    refine almostAll_mono (almostEvery_and₂ hT hd) fun P _ hP z hz => ?_
    rw [hP.2] at hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_inv, hP.1 y hy, inv_one]
  obtain ⟨T', hT'⟩ := L.ten k hk C' T hTC
  have hip := multiplicityInner_tensor_adjoint L hk (isSatakeTensor_comm hTen) hd (isSatakeTensor_comm hT')
  have hs : T' = {π} := by
    refine L.smo k hk _ _ (almostAll_mono (almostEvery_and₂ h1 (almostEvery_and₂ hd (almostEvery_and₂ hTen hT'))) fun P _ hP => ?_)
    obtain ⟨⟨u, hu0, hu⟩, e1, e2, e3⟩ := hP
    rw [e3, e1, e2]
    simp only [isobaricSatake_singleton, hu, Multiset.map_singleton, mulM_single, Multiset.map_map, Function.comp_def,
      inv_mul_cancel_left₀ hu0, Multiset.map_id']
  have hone : ip T T = 1 := by
    rw [hip, hs]
    simp [ip]
  have h0 : T ≠ 0 := by
    intro e
    have := rank_tensor₂ B L hk hTen
    rw [e, rank_single, rank_single] at this
    have p1 := (L.bas k hk χ).1
    have p2 := (L.bas k hk π).1
    have p3 : 0 < W.rk χ * W.rk π := Nat.mul_pos p1 p2
    simp [rank] at this
    omega
  exact eq_singleton_of_multiplicityInner_eq_one h0 hone
theorem twist_ex (B : Basic) (L : W.Laws) (hk : Nice k) {χ : W.C k} (π : W.C k) (hT : IsTemperedAlmostEverywhere₂ ({χ} : W.I k))
    (h1 : AEv fun P => ∃ u : ℂ, u ≠ 0 ∧ W.sat χ P = {u}) : ∃ π', IsSatakeTensor₂ {χ} {π} ({π'} : W.I k) := by
  obtain ⟨T, hTen⟩ := L.ten k hk {χ} {π} hT
  obtain ⟨π', rfl⟩ := twist_single B L hk hT h1 hTen
  exact ⟨π', hTen⟩
theorem pairwiseSums_singleton (s : Multiset ℂ) (y : ℂ) : pairwiseSums s {y} = s.map (· + y) := by simp [pairwiseSums]
theorem automorphic_twist_deRham_character (B : Basic) (L : W.Laws) (m : W.MatchingUnderOperations) (hk : Nice k) (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (n : ℕ)
    (μ : HTw p) (a : (Qb →+* Ql p) → ℤ) (ρ : Rep p n) (χ : AbsGaloisRat → (Ql p)ˣ) (hρ : IsRep k ρ) (hu : IsUnramifiedAlmostEverywhere k ρ)
    (hg : Geo .dR k (fun j => {a j}) (chRep χ)) (hA : W.Aut k ι μ ρ) :
    W.Aut k ι (fun j => (μ j).map (· + a j)) (twRep χ ρ) := by
  obtain ⟨π, w, hM, hW⟩ := hA
  obtain ⟨χ0, w0, hM0, hW0⟩ := L.char k hk p ι (fun j => {a j}) (chRep χ) hg
  have hAlg : Alg ({χ0} : W.I k) w0 := by
    intro e z hz
    have h1 := hW0 (ι.symm.toRingHom.comp e)
    have h2 : ι.toRingHom.comp (ι.symm.toRingHom.comp e) = e := by
      ext x
      simp
    rw [h2] at h1
    rw [h1] at hz
    simp only [Multiset.map_singleton, Multiset.mem_singleton] at hz
    exact ⟨_, hz⟩
  have hT := (tempered_and_infinity_type_conj_of_algebraic L hk hAlg).1
  have hr : W.rk χ0 = 1 := by
    have := ((m k hk p ι 1 {χ0} w0 (chRep χ) hg.rep hg.unr).2 hM0).1
    rwa [rank_single] at this
  obtain ⟨π', hTen⟩ := twist_ex B L hk π hT (sat_one L hk hr)
  have hTen' := isSatakeTensor_comm hTen
  have hMt := (((m k hk p ι n {π} w ρ hρ hu).2 hM).2.2.2.2.2.1 {χ0} {π'} w0 χ hg.rep hg.unr hM0).1 hTen'
  refine ⟨π', w + w0, hMt, fun j => ?_⟩
  rw [L.tensorInfinityType₂ k hk _ _ _ hTen' _, hW j, hW0 j, Multiset.map_singleton, pairwiseSums_singleton, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp_apply]
  push_cast
  ring
end RegularReciprocity.AlmostEverywhereDual
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.AlmostEverywhereDual
open St
open World
variable {W : World} {k : Fld}
theorem pol_invol (u : ℂ) (hu : u ≠ 0) (s : Multiset ℂ) :
    (s.map fun z => u * z⁻¹).map (fun z => u * z⁻¹) = s := by
  rw [Multiset.map_map]
  refine (Multiset.map_congr rfl fun z _ => ?_).trans (Multiset.map_id' s)
  simp only [Function.comp_apply, mul_inv, inv_inv]
  exact mul_inv_cancel_left₀ hu z
theorem conj_agree (B : Basic) (hk : Nice k) {c : AbsGaloisRat} (hc : IsComplexConjugationElement c) (j : Qb →+* ℂ) (x : Qb) (hx : x ∈ k) :
    (j.comp (c : Qb →+* Qb)) x = conjugateEmbedding₂ j x := by
  obtain ⟨c0, hc0, hj⟩ := B.cm.2.2.1 j
  have hmul : c * c0 ∈ Gal k := ((B.cm.2.2.2.2 k (isFiniteOverRat_of_nice hk)).1.1 hk) c c0 hc hc0
  have hcc : c * c = 1 := (B.cm.2.1 c hc).1
  have h1 : c (c0 x) = x := (IntermediateField.mem_fixingSubgroup_iff k (c * c0)).1 hmul x hx
  have h2 : c x = c0 x := by
    have h3 : (c * c) (c0 x) = c x := by
      show c (c (c0 x)) = c x
      rw [h1]
    rw [hcc] at h3
    exact h3.symm
  show j (c x) = star (j x)
  rw [h2, hj]
theorem polarized_of_mem_regular_sum (B : Basic) (L : W.Laws) (hk : Nice k) {A : W.I k} {w : ℤ} {η : AbsGaloisRat → ℂˣ} (hAlg : Alg A w) (hReg : Reg A)
    (hS : IsConstantSignCharacter k η) (hPol : IsConjugateSelfDualTwist A η) {π : W.C k} (hπ : π ∈ A) : IsConjugateSelfDualTwist (W := W) {π} η := by
  intro c hc
  have fk := isFiniteOverRat_of_nice hk
  have hcc : c * c = 1 := (B.cm.2.1 c hc).1
  have mov : Moves c k k := (((B.cm.2.2.2.2 k fk).2.2.2 hk).2 c hc).1
  obtain ⟨hm, ⟨N, fN, hkN, hN⟩, -⟩ := hS
  have hle : Gal k ≤ GalP k := le_sup_left
  obtain ⟨χ, hr1, hinf, hχ⟩ := L.fin k hk η N fN hkN (fun a ha b hb => hm a (hle ha) b (hle hb)) hN
  have hsat : AEv fun P => W.sph χ P ∧ ∀ f, IsFrob k P f → W.sat χ P = {(η f⁻¹ : ℂ)} :=
    almostAll_mono (B.frob N fN).2.1 fun P hP h => hχ P hP fun g hg => hN g (h.1 (Subgroup.mem_inf.1 hg).1)
  have hAχ : Alg ({χ} : W.I k) 0 := by
    intro j z hz
    rw [isobaricInfinityType_singleton, hinf] at hz
    exact ⟨0, by simpa using hz⟩
  have hT := (tempered_and_infinity_type_conj_of_algebraic L hk hAχ).1
  choose cj hcj using L.cj k k c hk hk mov
  choose du hdu using L.du k hk
  choose tw htw using fun τ : W.C k => twist_ex B L hk τ hT (sat_one L hk hr1)
  have hkey : ∀ τ, AEv fun P => ∀ f, IsFrob k P f →
      W.sat (tw (du (cj τ))) P = (W.sat τ (c • P)).map fun z => (η f⁻¹ : ℂ) * z⁻¹ := by
    intro τ
    refine almostAll_mono (almostEvery_and₂ hsat (almostEvery_and₂ (htw (du (cj τ))) (almostEvery_and₂ (L.bas k hk (cj τ)).2.1
      (almostEvery_forall_smul B fk (L.bas k hk τ).2.1)))) fun P hP hg f hf => ?_
    obtain ⟨⟨-, h1⟩, e3, hs1, hs2⟩ := hg
    have hcP : (c • P).IsMaximal := (((B.frob k fk).1 P hP).2.2.2.2.2.1 c k mov).1
    have e1 := ((hdu (cj τ)).2.1 P hP).2 hs1
    have e2 : W.sat (cj τ) P = W.sat τ (c • P) := by
      have := ((hcj τ).2.1 (c • P) hcP).2 (hs2 c)
      rwa [smul_smul, hcc, one_smul] at this
    simp only [isobaricSatake_singleton] at e3
    rw [e3, e1, e2, h1 f hf, mulM_single, Multiset.map_map]
    rfl
  have hinfΦ : ∀ τ ∈ A, ∀ j, W.inf (tw (du (cj τ))) j = W.inf τ j := by
    intro τ hτ j
    have h1 := L.tensorInfinityType₂ k hk _ _ _ (htw (du (cj τ))) j
    simp only [isobaricInfinityType_singleton, hinf] at h1
    have h2 : W.inf τ (j.comp (c : Qb →+* Qb)) = W.inf τ (conjugateEmbedding₂ j) :=
      ((L.bas k hk τ).2.2.2.2 _).2 _ fun x hx => conj_agree B hk hc j x hx
    rw [h1, (hdu (cj τ)).2.2 j, (hcj τ).2.2 j, h2, (L.ram k hk τ w (alg_mem hAlg hτ)).2 j]
    simp [pairwiseSums, Multiset.map_map, Function.comp_def]
  have hA : A.map (fun τ => tw (du (cj τ))) = A := by
    refine L.smo k hk _ _ (almostAll_mono (almostEvery_and₂ (aev_forall_mem_multiset A fun τ _ => hkey τ) (hPol c hc)) fun P hP hg => ?_)
    obtain ⟨h1, h2⟩ := hg
    obtain ⟨f, hf⟩ := ((B.frob k fk).1 P hP).2.2.2.1
    have h3 := h2 f hf
    have h4 : satI (A.map fun τ => tw (du (cj τ))) P =
        (satI A (c • P)).map fun z => (η f⁻¹ : ℂ) * z⁻¹ := by
      simp only [satI, bindMap, Multiset.map_bind]
      exact Multiset.bind_congr fun τ hτ => h1 τ hτ f hf
    rw [h4, h3, pol_invol _ (Units.ne_zero _)]
  have hmem : tw (du (cj π)) ∈ A := by
    have := Multiset.mem_map_of_mem (fun τ => tw (du (cj τ))) hπ
    rwa [hA] at this
  obtain ⟨j⟩ := exists_emb
  have hfix : tw (du (cj π)) = π := reg_eq L hk hReg hmem hπ (hinfΦ π hπ j)
  refine almostAll_mono (hkey π) fun P _ hg f hf => ?_
  have h1 := hg f hf
  rw [hfix] at h1
  simp only [isobaricSatake_singleton]
  rw [h1, pol_invol _ (Units.ne_zero _)]
end RegularReciprocity.AlmostEverywhereDual
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St AlmostEverywhereDual
theorem World.rankFunctorialityLaw_of_laws (W : World) (B : Basic) (L : W.Laws) : W.RankFunctorialityLaw := by
  intro k hk
  refine ⟨fun A => ⟨good L hk A, card_isobaricInfinityType L hk A, fun h0 h => eq_singleton_of_multiplicityInner_eq_one h0 h, reg_nodup L hk,
    dual_ex L hk A, fun w h => tempered_and_infinity_type_conj_of_algebraic L hk h, fun C h => isobaric_ext_of_powerSums B L hk h,
    fun C => ⟨multiplicityInner_comm A C, exists_common_of_multiplicityInner_eq_one⟩, fun K s hK hs => conj_ex L hk hK hs A⟩,
    fun A C T A' h => ⟨rank_tensor₂ B L hk h, isSatakeTensor_comm h, fun C' T' hd h' => multiplicityInner_tensor_adjoint L hk h hd h'⟩,
    fun K hK hkK => ⟨fun A A' h => ⟨rank_baseChange₂ B L hk hK h, card_le_card_baseChange B L hk hK hkK h,
      fun M A'' hM hKM => baseChange_trans_iff B hk hK hM hkK hKM h⟩, fun C A h => rank_automorphicInduction B L hk hK hkK h⟩⟩
theorem World.twistPreservesAutomorphy_of (W : World) (B : Basic) (L : W.Laws) (a : W.RankFunctorialityLaw) (m : W.MatchingUnderOperations) : W.TwistPreservesAutomorphy := by
  intro k hk
  exact ⟨fun p _ ι n μ a' ρ χ hρ hu hg hA => automorphic_twist_deRham_character B L m hk p ι n μ a' ρ χ hρ hu hg hA,
    fun A w η hAlg hReg hS hPol π hπ => polarized_of_mem_regular_sum B L hk hAlg hReg hS hPol hπ⟩
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St World
namespace AlmostEverywherePowerSumMatching

variable {W : World} {k K : Fld} {p n m : ℕ} [Fact p.Prime]

theorem almostEvery_inter {q r : Ideal Zb → Prop} (h : AEv q) (h' : AEv r) : AEv fun P => q P ∧ r P := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨c, hc⟩ := h'
  exact ⟨b ∪ c, fun P hP ho => ⟨hb P hP fun x hx => ho x (Finset.mem_union_left _ hx),
    hc P hP fun x hx => ho x (Finset.mem_union_right _ hx)⟩⟩

theorem almostAll_mono {q r : Ideal Zb → Prop} (h : AEv q) (H : ∀ P, P.IsMaximal → q P → r P) : AEv r := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, fun P hP ho => H P hP (hb P hP ho)⟩

theorem almostAll_forall {J : Type} [Fintype J] {q : J → Ideal Zb → Prop} (h : ∀ i, AEv (q i)) :
    AEv fun P => ∀ i, q i P := by
  choose b hb using h
  exact ⟨Finset.univ.biUnion b, fun P hP ho i => hb i P hP fun x hx =>
    ho x (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hx⟩)⟩

theorem almostEvery_prime_notMem (p : ℕ) [hp : Fact p.Prime] : AEv fun P => (p : Zb) ∉ P :=
  ⟨{p}, fun P _ ho => ho p (Finset.mem_singleton_self _) hp.out⟩

theorem fin_of_nice (h : Nice k) : IsFiniteOverRat k := by
  obtain ⟨i, _⟩ := h
  infer_instance

theorem fin_bot : IsFiniteOverRat (⊥ : Fld) := inferInstance

theorem mem_gal_bot (g : AbsGaloisRat) : g ∈ Gal (⊥ : Fld) := by
  intro x
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 x.2
  have : (x : Qb) = algebraMap ℚ Qb y := hy.symm
  change g (x : Qb) = x
  rw [this]
  exact g.commutes y

theorem moves_mem {h : AbsGaloisRat} (hh : h ∈ Gal k) : Moves h k k := by
  intro g
  constructor
  · intro hg
    exact (Gal k).mul_mem ((Gal k).mul_mem ((Gal k).inv_mem hh) hg) hh
  · intro hg
    have := (Gal k).mul_mem ((Gal k).mul_mem hh hg) ((Gal k).inv_mem hh)
    simpa [mul_assoc] using this

theorem moves_bot (s : AbsGaloisRat) : Moves s ⊥ ⊥ := fun g => ⟨fun _ => mem_gal_bot _, fun _ => mem_gal_bot _⟩

theorem moves_inv {s : AbsGaloisRat} (h : Moves s k K) : Moves s⁻¹ K k := by
  intro g
  have := h (s * g * s⁻¹)
  simp only [inv_inv]
  have e : s⁻¹ * (s * g * s⁻¹) * s = g := by group
  rw [e] at this
  exact this.symm

theorem almostEvery_galois_translate (B : Basic) {q : Ideal Zb → Prop} (h : AEv q) : AEv fun P => ∀ s : AbsGaloisRat, q (s • P) :=
  ((B.frob ⊥ fin_bot).2.2 q h).2

theorem almostEvery_exists_maximal (B : Basic) {q : Ideal Zb → Prop} (h : AEv q) : ∃ P, P.IsMaximal ∧ q P :=
  ((B.frob ⊥ fin_bot).2.2 q h).1

theorem max_move (B : Basic) {P : Ideal Zb} (hP : P.IsMaximal) (s : AbsGaloisRat) : (s • P).IsMaximal :=
  ((((B.frob ⊥ fin_bot).1 P hP).2.2.2.2.2.1 s ⊥ (moves_bot s))).1

theorem q_bot (B : Basic) {P : Ideal Zb} (hP : P.IsMaximal) : 1 < qN ⊥ P :=
  ((B.frob ⊥ fin_bot).1 P hP).1

theorem q_eq (B : Basic) (hk : IsFiniteOverRat k) {P : Ideal Zb} (hP : P.IsMaximal) : qN k P = qN ⊥ P ^ resDeg k P :=
  ((B.frob k hk).1 P hP).2.1

theorem deg_pos (B : Basic) (hk : IsFiniteOverRat k) {P : Ideal Zb} (hP : P.IsMaximal) : 0 < resDeg k P :=
  ((B.frob k hk).1 P hP).2.2.1

theorem q_gt (B : Basic) (hk : IsFiniteOverRat k) {P : Ideal Zb} (hP : P.IsMaximal) : 1 < qN k P := by
  rw [q_eq B hk hP]
  exact one_lt_pow₀ (q_bot B hP) (deg_pos B hk hP).ne'

theorem exists_frob (B : Basic) (hk : IsFiniteOverRat k) {P : Ideal Zb} (hP : P.IsMaximal) : ∃ f, IsFrob k P f :=
  ((B.frob k hk).1 P hP).2.2.2.1

theorem deg_dvd (B : Basic) (hk : IsFiniteOverRat k) (hK : IsFiniteOverRat K) (h : k ≤ K) {P : Ideal Zb} (hP : P.IsMaximal) :
    resDeg k P ∣ resDeg K P :=
  (((B.frob k hk).1 P hP).2.2.2.2.1 K hK h).1

theorem frobenius_inv_mul_pow_mem_inertia₂ (B : Basic) (hk : IsFiniteOverRat k) (hK : IsFiniteOverRat K) (h : k ≤ K) {P : Ideal Zb} (hP : P.IsMaximal)
    {f f' : AbsGaloisRat} (hf : IsFrob k P f) (hf' : IsFrob K P f') : f'⁻¹ * f ^ (resDeg K P / resDeg k P) ∈ Ine P :=
  (((B.frob k hk).1 P hP).2.2.2.2.1 K hK h).2 f f' hf hf'

theorem q_move (B : Basic) (hk : IsFiniteOverRat k) {P : Ideal Zb} (hP : P.IsMaximal) {s : AbsGaloisRat} {k' : Fld} (h : Moves s k k') :
    qN k' (s • P) = qN k P := (((B.frob k hk).1 P hP).2.2.2.2.2.1 s k' h).2.1

theorem q_move_bot (B : Basic) {P : Ideal Zb} (hP : P.IsMaximal) (s : AbsGaloisRat) : qN ⊥ (s • P) = qN ⊥ P :=
  q_move B fin_bot hP (moves_bot s)

theorem deg_move (B : Basic) (hk : IsFiniteOverRat k) {P : Ideal Zb} (hP : P.IsMaximal) {s : AbsGaloisRat} {k' : Fld} (h : Moves s k k') :
    resDeg k' (s • P) = resDeg k P := by
  unfold resDeg
  rw [q_move B hk hP h, q_move_bot B hP]

theorem frob_move (B : Basic) (hk : IsFiniteOverRat k) {P : Ideal Zb} (hP : P.IsMaximal) {s : AbsGaloisRat} {k' : Fld} (h : Moves s k k')
    {f : AbsGaloisRat} (hf : IsFrob k P f) : IsFrob k' (s • P) (s * f * s⁻¹) :=
  (((B.frob k hk).1 P hP).2.2.2.2.2.1 s k' h).2.2.2.1 f hf

theorem eps_frob (B : Basic) (hk : IsFiniteOverRat k) {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∉ P) {f : AbsGaloisRat}
    (hf : IsFrob k P f) : eps p f = qN k P :=
  (((B.frob k hk).1 P hP).2.2.2.2.2.2 p hp).1 f hf

def FrobeniusGenericAt (k : Fld) (P : Ideal Zb) : Prop :=
  Ine P ≤ Gal k ∧ ∀ f, IsFrob ⊥ P f → IsFrob k P (f ^ resDeg k P) ∧ ∀ N : ℕ, f ^ N ∈ Gal k ↔ resDeg k P ∣ N

theorem almostEvery_frobeniusGenericAt (B : Basic) (hk : IsFiniteOverRat k) : AEv (FrobeniusGenericAt k) := (B.frob k hk).2.1

theorem rep_one {ρ : Rep p n} (h : IsRep k ρ) : ρ 1 = 1 := by
  have := h.1 1 (Gal k).one_mem 1 (Gal k).one_mem
  rw [mul_one] at this
  exact (left_eq_mul.1 this)

theorem rep_pow {ρ : Rep p n} (h : IsRep k ρ) {g : AbsGaloisRat} (hg : g ∈ Gal k) (N : ℕ) : ρ (g ^ N) = ρ g ^ N := by
  induction N with
  | zero => simpa using rep_one h
  | succ N ih => rw [pow_succ, h.1 _ ((Gal k).pow_mem hg N) _ hg, ih, pow_succ]

theorem rep_inv {ρ : Rep p n} (h : IsRep k ρ) {g : AbsGaloisRat} (hg : g ∈ Gal k) : ρ g⁻¹ = (ρ g)⁻¹ := by
  have := h.1 g hg g⁻¹ ((Gal k).inv_mem hg)
  rw [mul_inv_cancel, rep_one h] at this
  exact (inv_eq_of_mul_eq_one_right this.symm).symm

theorem rep_eq_of_inv_mul_mem_inertia {ρ : Rep p n} (h : IsRep k ρ) {P : Ideal Zb} (hu : UnrAt k P ρ) {a b : AbsGaloisRat} (ha : a ∈ Gal k)
    (hb : b ∈ Gal k) (hab : a⁻¹ * b ∈ Ine P) : ρ a = ρ b := by
  have h1 : a⁻¹ * b ∈ Gal k := (Gal k).mul_mem ((Gal k).inv_mem ha) hb
  have h2 := h.1 a ha _ h1
  rw [hu _ ⟨hab, h1⟩, mul_one, mul_inv_cancel_left] at h2
  exact h2.symm

def PS (ι : Ql p ≃+* ℂ) (A : W.I k) (w : ℤ) (ρ : Rep p n) (P : Ideal Zb) : Prop :=
  ∀ f, IsFrob k P f → ∀ N : ℕ, 0 < N → ι (trc ρ (f⁻¹ ^ N)) =
    ((satI A P).map fun z => ((Real.sqrt (qN k P) : ℂ) ^ w * z) ^ N).sum

theorem sq_ne {a : ℕ} (h : 1 < a) : (Real.sqrt a : ℂ) ≠ 0 := by
  have : 0 < Real.sqrt a := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < a))
  exact_mod_cast this.ne'

theorem zero_not_scale {c : ℂ} (hc : c ≠ 0) {s : Multiset ℂ} (h : 0 ∉ s) : 0 ∉ s.map (c * ·) := by
  intro h'
  obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 h'
  rcases mul_eq_zero.1 e with e | e
  · exact hc e
  · exact h (e ▸ hz)

theorem sum_scale (c : ℂ) (s : Multiset ℂ) (N : ℕ) :
    ((s.map (c * ·)).map (· ^ N)).sum = (s.map fun z => (c * z) ^ N).sum := by
  rw [Multiset.map_map]; rfl

theorem charpoly_eq_satake_polynomial_iff (B : Basic) (ι : Ql p ≃+* ℂ) {A : W.I k} (w : ℤ) {ρ : Rep p n} (hρ : IsRep k ρ) {P : Ideal Zb}
    (hq : 1 < qN k P) (h0 : 0 ∉ satI A P) :
    (∀ f, IsFrob k P f → (ρ f⁻¹).val.charpoly =
      (((satI A P).map fun z => X - Polynomial.C ((Real.sqrt (qN k P) : ℂ) ^ w * z)).prod).map ι.symm.toRingHom) ↔
    PS ι A w ρ P := by
  have hc : (Real.sqrt (qN k P) : ℂ) ^ w ≠ 0 := zpow_ne_zero _ (sq_ne hq)
  refine forall_congr' fun f => imp_congr_right fun hf => ?_
  have hfi : f⁻¹ ∈ Gal k := (Gal k).inv_mem hf.1
  have key := (B.ms.2.2 p n ι (ρ f⁻¹) ((satI A P).map (((Real.sqrt (qN k P) : ℂ) ^ w) * ·)) (zero_not_scale hc h0)).1
  rw [Multiset.map_map] at key
  refine key.trans (forall_congr' fun N => imp_congr_right fun _ => ?_)
  rw [sum_scale]
  unfold trc
  rw [rep_pow hρ hfi]

theorem almostEvery_spherical_card_satake (a : W.RankFunctorialityLaw) (hk : Nice k) (A : W.I k) :
    AEv fun P => isobaricSpherical A P ∧ (satI A P).card = rank A ∧ 0 ∉ satI A P := ((a k hk).1 A).1

theorem ps_iff (B : Basic) (a : W.RankFunctorialityLaw) (hk : Nice k) (ι : Ql p ≃+* ℂ) (A : W.I k) (w : ℤ) {ρ : Rep p n}
    (hρ : IsRep k ρ) : AEv (PS ι A w ρ) ↔ FrobeniusSatakeMatch ι A w ρ := by
  constructor
  · intro h
    exact almostAll_mono (almostEvery_inter h (almostEvery_spherical_card_satake a hk A)) fun P hP H =>
      (charpoly_eq_satake_polynomial_iff B ι w hρ (q_gt B (fin_of_nice hk) hP) H.2.2.2).2 H.1
  · intro h
    exact almostAll_mono (almostEvery_inter h (almostEvery_spherical_card_satake a hk A)) fun P hP H =>
      (charpoly_eq_satake_polynomial_iff B ι w hρ (q_gt B (fin_of_nice hk) hP) H.2.2.2).1 H.1

end AlmostEverywherePowerSumMatching
end RegularReciprocity
end
end
section
open scoped NumberField Matrix
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
def CcAe : Prop := (GaloisRepresentationExists → GaloisRepExistsConjUnramified) ∧ (GaloisRepExistsConjUnramified → GaloisRepExistsAlmostEverywhere) ∧ ∀ k, FontaineMazurIrreducible k → GaloisRepresentationExists → GaloisRepresentationIrreducible → ReciprocityAtAllUnramified k
def clsExt0 : Cls := fun _ _ _ _ _ F ρ => ∀ a ∈ GalP F, ∀ b ∈ GalP F, ρ (a * b) = ρ a * ρ b
namespace World
variable (W : World)
def PotentialAutomorphyExtendable (k : Kind) : Prop := W.PotentialAutomorphyAvoiding k clsExt0
def RedInd0 (k : Kind) : Prop := W.GaloisRepOfForms False → (W.FontaineMazur₂ k Nice fun p n _ ι μ F ρ => IrrInf F ρ ∧ clsExt0 p n ι μ F ρ) →
  W.FontaineMazur₂ k Nice fun p _ _ _ _ F ρ => IrrInf F ρ ∧ RealCyc p F
def HeckeCharBecomesSpherical : Prop := AllN fun k => ∀ (χ : W.C k) (q : ℕ), W.rk χ = 1 → q.Prime → ∃ (L : Fld) (χ' : W.C L), IsCMNumberField₂ L ∧ k ≤ L ∧
  IsBC (W := W) {χ} {χ'} ∧ ∀ P : Ideal Zb, P.IsMaximal → (q : Zb) ∈ P → W.sph χ' P
def QuadBC : Prop := AllN fun k => ∀ (π : W.C k) (w : ℤ) (q : ℕ) (X : Fld), Alg {π} w → q.Prime → IsFiniteOverRat X →
  ∃ (E : Fld) (π' : W.C (k ⊔ E)), ImSplit q E ∧ (∃ g ∈ Gal X, g ∉ Gal E) ∧ IsCMNumberField₂ (k ⊔ E) ∧ IsBC (W := W) {π} {π'}
def PotCrystallineAutomorphyReduction : Prop := W.HeckeCharBecomesSpherical → GeometricSummands .pcr → GaloisRepExistsAlmostEverywhere → W.PotentialAutomorphyAll .pcr → AutomorphyPotCrystalline
def PotCrystallineBijectionReduction : Prop := W.HeckeCharBecomesSpherical → GeometricSummands .pcr → GaloisRepExistsAlmostEverywhere → W.PotentialAutomorphyAll .pcr → W.GeoC .pcr True → PotCrystallineBijection
def RedCris : Prop := GaloisRepExistsAlmostEverywhere → W.GeoC .pcr True → GaloisRepresentationCrystalline
def RedPure : Prop := ∀ k, FontaineMazurIrreducible k → PureHodgeTateWeights k
end World
end RegularReciprocity
end
end
section
open scoped NumberField
open DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.World
variable (W : World)
def CrisC : Prop := ForAllPrimes fun p _ => ∀ (F : Fld) (ι : Ql p ≃+* ℂ) (π : W.C F) (w : ℤ) (n : ℕ) (ρ : Rep p n), IsCMNumberField₂ F →
  W.rk π = n → Alg {π} w → Reg {π} → (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → W.sph π P) → IsRep F ρ → St.IsSemisimpleOver F ρ → St.IsUnramifiedAlmostEverywhere F ρ →
  FrobeniusSatakeMatch ι {π} w ρ → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ j, Ind j P → IsCrystallineRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ)
def RedCris2 : Prop := St.GaloisRepExistsAlmostEverywhere → W.CrisC → St.GaloisRepresentationCrystalline
end RegularReciprocity.World
end
end
