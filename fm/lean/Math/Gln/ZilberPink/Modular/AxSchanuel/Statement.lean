import Mathlib
import Gln.AbelianVarieties.IsogenyEstimate.Multiplicity.Statements
import Gln.AbelianVarieties.IsogenyEstimate.GeneralLemmas.Statements
import Gln.ZilberPink.ModularCurves.AxSchanuel.Statements
import Gln.ZilberPink.Modular.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.S

noncomputable section

def br {R : Type} [CommRing R] (p q : Fin 3 → R) : Fin 3 → R :=
  ![p 0 * q 1 - p 1 * q 0, 2 * (p 0 * q 2 - p 2 * q 0), p 1 * q 2 - p 2 * q 1]

def brT {R ι : Type} [CommRing R] (u v : ι → Fin 3 → R) : ι → Fin 3 → R :=
  fun i => br (u i) (v i)

def adMat {R : Type} [CommRing R] (p : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun j m => br p (Pi.single m 1) j

def omega {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K)
    (δ : Derivation C K K) : Fin 3 → K :=
  ![(δ t - IsogenyEstimate.a l * s * δ l) - (δ s + 2 * IsogenyEstimate.a l * r * s * δ l) / s * t +
      (-(δ r + (1 / 2 + IsogenyEstimate.a l * r ^ 2) * δ l) / s) * t ^ 2,
    (δ s + 2 * IsogenyEstimate.a l * r * s * δ l) / s - 2 * (-(δ r + (1 / 2 + IsogenyEstimate.a l * r ^ 2) * δ l) / s) * t,
    -(δ r + (1 / 2 + IsogenyEstimate.a l * r ^ 2) * δ l) / s]

def omegaT {C K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : ι → K)
    (δ : Derivation C K K) : ι → Fin 3 → K :=
  fun i => omega (t i) (l i) (s i) (r i) δ

def DerivationFormSpan (C : Type) {K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]
    (t l s r : ι → K) : Submodule K (ι → Fin 3 → K) :=
  Submodule.span K (Set.range (omegaT (C := C) t l s r))

def emb (C K ι : Type) [Field C] [Field K] [Algebra C K] : (ι → Fin 3 → C) →ₗ[C] (ι → Fin 3 → K) :=
  ((Algebra.linearMap C K).compLeft (Fin 3)).compLeft ι

def hC (C : Type) {K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]
    (t l s r : ι → K) : Submodule C (ι → Fin 3 → C) :=
  ((DerivationFormSpan C t l s r).restrictScalars C).comap (emb C K ι)

def SchwarzianVectorFieldMatrix {K : Type} [Field K] (t s r : K) : Matrix (Fin 3) (Fin 3) K :=
  !![1 / s, t / s, t ^ 2 / s;
     r / s, r * t / s + 1 / 2, r * t ^ 2 / s + t;
     r ^ 2 / s, r ^ 2 * t / s + r, r ^ 2 * t ^ 2 / s + 2 * r * t + s]

def schwarzianMulVec {K : Type} [Field K] (t s r : K) (q : Fin 3 → K) : Fin 3 → K := (SchwarzianVectorFieldMatrix t s r).mulVec q

def sOf {F : Type} [Field F] (e0 e1 : F) : F := 1 / (e1 - e0)

def lOf {F : Type} [Field F] (e0 e1 e2 : F) : F := sOf e0 e1 * (e2 - e0)

def rOf {F : Type} [Field F] (P e0 e1 e2 : F) : F := sOf e0 e1 * P - (2 * lOf e0 e1 e2 - 1) / 3

def jl {F : Type} [Field F] (l : F) : F := 256 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2)

def FunctionalCompRestrictedDerivation {C F : Type} [Field C] [Field F] [Algebra C F] (D : Derivation C F F)
    (L : IntermediateField C F) (lam : F →ₗ[L] L) : Derivation C L L :=
  lam.compDer (D.compAlgebraMap L)

structure Std (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (ι : Type)
    (t l s r : ι → K) (Ds : Set (Derivation C K K)) : Prop where
  s_ne : ∀ i, s i ≠ 0
  l_ne_zero : ∀ i, l i ≠ 0
  l_ne_one : ∀ i, l i ≠ 1
  t_tr : ∀ i, Transcendental C (t i)
  l_tr : ∀ i, Transcendental C (l i)
  fg : (⊤ : IntermediateField C K).FG
  eqs : ∀ D ∈ Ds, ∀ i, D (t i) = IsogenyEstimate.a (l i) * s i * D (l i) ∧
    D (s i) = -2 * IsogenyEstimate.a (l i) * r i * s i * D (l i) ∧
    D (r i) = -(1 / 2 + IsogenyEstimate.a (l i) * r i ^ 2) * D (l i)
  ne : ∃ D ∈ Ds, D ≠ 0
  ker : ∀ f : K, (∀ D ∈ Ds, D f = 0) → ∃ c : C, algebraMap C K c = f

def R1a : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (A B : Set F), rk C (A ∪ B) ≤ rk C A + rk C B

def R1b : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (A B : Set F),
    (∀ a ∈ A, IsAlgebraic (IntermediateField.adjoin C B) a) → rk C (A ∪ B) = rk C B

def R1c : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (A B : Set F),
    rk C (A ∪ B) = rk C B + rk (IntermediateField.adjoin C B) A

def R1d : Prop :=
  ∀ (C C' F : Type) [Field C] [Field C'] [Field F] [Algebra C C'] [Algebra C' F] [Algebra C F]
    [IsScalarTower C C' F] (A : Set F), rk C' A ≤ rk C A

def R1e : Prop :=
  ∀ (C F F' : Type) [Field C] [Field F] [Field F'] [Algebra C F] [Algebra C F'] (ι : Type)
    (x : ι → F) (y : ι → F'),
    (∀ p : MvPolynomial ι C, MvPolynomial.aeval x p = 0 ↔ MvPolynomial.aeval y p = 0) →
      ∀ S : Set ι, rk C (x '' S) = rk C (y '' S)

def R1f : Prop :=
  ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)) [q.IsPrime],
    ((transcendenceDimension q : ℕ) : ℕ∞) = rk ℂ (Set.range fun i : Fin n =>
      algebraMap (MvPolynomial (Fin n) ℂ ⧸ q) (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q))
        (Ideal.Quotient.mk q (MvPolynomial.X i)))

def S1a : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [CharZero K] [Algebra K F], (⊤ : IntermediateField K F).FG →
    ∀ y : F, Transcendental K y → ∃ δ : Derivation K F F, δ y = 1

def DerivationVanishesOnAlgebraic : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [CharZero K] [Algebra K F] (δ : Derivation K F F) (y : F),
    IsAlgebraic K y → δ y = 0

def DerivationsFinrankLeTrdeg : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [CharZero K] [Algebra K F], (⊤ : IntermediateField K F).FG →
    Module.Finite F (Derivation K F F) ∧
      (Module.finrank F (Derivation K F F) : ℕ∞) ≤ rk K (Set.univ : Set F)

def DerivationRestrictsToAdjoin : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (δ : Derivation C F F) (S : Set F),
    (∀ y ∈ S, δ y ∈ IntermediateField.adjoin C S) →
      ∃ δ' : Derivation C (IntermediateField.adjoin C S) (IntermediateField.adjoin C S),
        ∀ f : IntermediateField.adjoin C S, (δ' f : F) = δ f

def DerivationOfAlgebraicMemAdjoin : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [CharZero F] [Algebra C F] (δ : Derivation C F F)
    (L : IntermediateField C F), (∀ f ∈ L, δ f ∈ L) →
      ∀ y : F, IsAlgebraic L y → δ y ∈ IntermediateField.adjoin L {y}

def S1d : Prop :=
  ∀ (C F F' : Type) [Field C] [Field F] [Field F'] [IsAlgClosed C] [CharZero C] [Algebra C F]
    [Algebra C F'] [Algebra F F'] [IsScalarTower C F F'] [FiniteDimensional F F']
    (D : Derivation C F F), (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
      ∃ D' : Derivation C F' F', (∀ f : F, D' (algebraMap F F' f) = algebraMap F F' (D f)) ∧
        ∀ f' : F', D' f' = 0 → ∃ c : C, algebraMap C F' c = f'

def S2a : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [CharZero F] [Algebra C F] (D : Derivation C F F)
    (t P Q R e : F), Q ^ 3 ≠ R ^ 2 → D P = D t * (P ^ 2 - Q) → D Q = D t * (4 * (P * Q - R)) →
      D R = D t * (6 * (P * R - Q ^ 2)) → e ^ 3 - 3 * Q * e + 2 * R = 0 →
        D e = D t * (2 * P * e + 2 * e ^ 2 - 4 * Q)

def S2b : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [CharZero F] [Algebra C F] (D : Derivation C F F)
    (t P Q R e0 e1 e2 : F), Q ^ 3 ≠ R ^ 2 → D P = D t * (P ^ 2 - Q) →
      D Q = D t * (4 * (P * Q - R)) → D R = D t * (6 * (P * R - Q ^ 2)) →
      e0 ^ 3 - 3 * Q * e0 + 2 * R = 0 → e1 ^ 3 - 3 * Q * e1 + 2 * R = 0 →
      e2 ^ 3 - 3 * Q * e2 + 2 * R = 0 → e0 ≠ e1 → e0 ≠ e2 → e1 ≠ e2 →
        sOf e0 e1 ≠ 0 ∧ lOf e0 e1 e2 ≠ 0 ∧ lOf e0 e1 e2 ≠ 1 ∧
        D t = IsogenyEstimate.a (lOf e0 e1 e2) * sOf e0 e1 * D (lOf e0 e1 e2) ∧
        D (sOf e0 e1) =
          -2 * IsogenyEstimate.a (lOf e0 e1 e2) * rOf P e0 e1 e2 * sOf e0 e1 * D (lOf e0 e1 e2) ∧
        D (rOf P e0 e1 e2) =
          -(1 / 2 + IsogenyEstimate.a (lOf e0 e1 e2) * rOf P e0 e1 e2 ^ 2) * D (lOf e0 e1 e2) ∧
        1728 * Q ^ 3 / (Q ^ 3 - R ^ 2) = jl (lOf e0 e1 e2)

def S2c : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [CharZero F] [Algebra C F] (ι : Type) [Fintype ι]
    (t l s r x : ι → F), (∀ i, l i ≠ 0) → (∀ i, l i ≠ 1) → (∀ i, x i = jl (l i)) →
      rk C (Set.range t ∪ Set.range l ∪ Set.range s ∪ Set.range r) ≤
        rk C (Set.range t) + rk C (Set.range x) + 2 * (Fintype.card ι : ℕ∞)

def S2d : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (D : Derivation C F F),
    (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) → ∀ L : IntermediateField C F,
      (∃ f ∈ L, D f ≠ 0) →
        (∃ lam : F →ₗ[L] L, FunctionalCompRestrictedDerivation D L lam ≠ 0) ∧
          ∀ f : L, (∀ lam : F →ₗ[L] L, FunctionalCompRestrictedDerivation D L lam f = 0) → ∃ c : C, algebraMap C L c = f

def S2e : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] [IsAlgClosed C] [CharZero C]
    (D : Derivation C F F), (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (t P Q R : ι → F),
      (∀ i, D (t i) ≠ 0) → (∀ i, Q i ^ 3 ≠ R i ^ 2) →
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) →
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Algebra C K) (t' l s r : ι → K)
        (Ds : Set (Derivation C K K)),
        Std C K ι t' l s r Ds ∧
        rk C (Set.univ : Set K) ≤
          rk C (Set.range t) + rk C (Set.range (jInvariantOfEisenstein Q R)) + 2 * (Fintype.card ι : ℕ∞) ∧
        (∀ i k : ι, rk C ({t' i, t' k} : Set K) = rk C ({t i, t k} : Set F)) ∧
        (∀ i k : ι, rk C ({jInvariantOfEisenstein Q R i, jInvariantOfEisenstein Q R k} : Set F) ≤ rk C ({l i, l k} : Set K))

def S3a : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K)
    (δ : Derivation C K K), s ≠ 0 → δ t = IsogenyEstimate.a l * s * δ l →
      δ s = -2 * IsogenyEstimate.a l * r * s * δ l → δ r = -(1 / 2 + IsogenyEstimate.a l * r ^ 2) * δ l →
        omega t l s r δ = 0

def S3b : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K)
    (δ δ' : Derivation C K K), s ≠ 0 → l ≠ 0 → l ≠ 1 →
      omega t l s r ⁅δ, δ'⁆ = (fun j => δ (omega t l s r δ' j)) - (fun j => δ' (omega t l s r δ j)) +
        br (omega t l s r δ) (omega t l s r δ')

def S3c : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (t s r : K), s ≠ 0 → (SchwarzianVectorFieldMatrix t s r).det = 1 / 2

def S3d : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (t s r : K), s ≠ 0 → schwarzianMulVec t s r ![t ^ 2, -2 * t, 1] = ![0, 0, s]

def S3e : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K)
    (δ : Derivation C K K), s ≠ 0 → l ≠ 0 → l ≠ 1 →
      (SchwarzianVectorFieldMatrix t s r).map δ = δ l • (IsogenyEstimate.M.BracketMatrixAtPoint l * SchwarzianVectorFieldMatrix t s r) + SchwarzianVectorFieldMatrix t s r * adMat (omega t l s r δ)

def S3f : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K) (f : K)
    (δ δ' : Derivation C K K), omega t l s r (f • δ + δ') = f • omega t l s r δ + omega t l s r δ'

def S4a : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (Ds : Set (Derivation C K K)),
    Std C K ι t l s r Ds → rk C (Set.univ : Set K) ≤ 3 * (Fintype.card ι : ℕ∞) →
      DerivationFormSpan C t l s r ≠ ⊤

def S4b : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (Ds : Set (Derivation C K K)),
    Std C K ι t l s r Ds →
      DerivationFormSpan C t l s r = Submodule.span K (emb C K ι '' (hC C t l s r : Set (ι → Fin 3 → C)))

def S4c : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (Ds : Set (Derivation C K K)),
    Std C K ι t l s r Ds → ∀ u ∈ hC C t l s r, ∀ v ∈ hC C t l s r, brT u v ∈ hC C t l s r

def S4d : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (Ds : Set (Derivation C K K)),
    Std C K ι t l s r Ds → rk C (Set.univ : Set K) ≤ 3 * (Fintype.card ι : ℕ∞) →
      hC C t l s r ≠ ⊤

def S5 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (Ds : Set (Derivation C K K)),
    Std C K ι t l s r Ds →
    DerivationFormSpan C t l s r = Submodule.span K (emb C K ι '' (hC C t l s r : Set (ι → Fin 3 → C))) →
      ∀ (i : ι) (q : Fin 3 → C), ∃ h ∈ hC C t l s r, h i = q

def S6 : Prop :=
  ∀ (C : Type) [Field C] [CharZero C] (ι : Type) [Fintype ι] (h : Submodule C (ι → Fin 3 → C)),
    (∀ u ∈ h, ∀ v ∈ h, brT u v ∈ h) → h ≠ ⊤ → (∀ (i : ι) (q : Fin 3 → C), ∃ u ∈ h, u i = q) →
      ∃ i k : ι, i ≠ k ∧ ∃ θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C),
        (∀ p q, θ (br p q) = br (θ p) (θ q)) ∧ ∀ u ∈ h, u k = θ (u i)

def S7 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (Ds : Set (Derivation C K K)),
    Std C K ι t l s r Ds →
    DerivationFormSpan C t l s r = Submodule.span K (emb C K ι '' (hC C t l s r : Set (ι → Fin 3 → C))) →
      ∀ i k : ι, i ≠ k → ∀ θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C),
        (∀ p q, θ (br p q) = br (θ p) (θ q)) → (∀ u ∈ hC C t l s r, u k = θ (u i)) →
          rk C ({t i, t k} : Set K) ≤ 1 ∧ rk C ({l i, l k} : Set K) ≤ 1

def AxSchanuelJOfLemmas : Prop :=
  R1a → R1b → R1c → R1d → R1e → R1f → S1a → DerivationVanishesOnAlgebraic → DerivationsFinrankLeTrdeg → DerivationRestrictsToAdjoin → DerivationOfAlgebraicMemAdjoin → S1d →
    S2a → S2b → S2c → S2d → S2e → S3a → S3b → S3c → S3d → S3e → S3f →
      S4a → S4b → S4c → S4d → S5 → S6 → S7 → ZilberPinkModular.AxSchanuelModularJ

theorem bracket_eq_modularCurves_bracket (p q : Fin 3 → ℚ) : br p q = ZilberPinkModularCurves.I.br p q := rfl

theorem bracket_basis_relations : br (![1, 0, 0] : Fin 3 → ℚ) ![0, 1, 0] = ![1, 0, 0] ∧
    br (![1, 0, 0] : Fin 3 → ℚ) ![0, 0, 1] = ![0, 2, 0] ∧
    br (![0, 1, 0] : Fin 3 → ℚ) ![0, 0, 1] = ![0, 0, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext j <;> fin_cases j <;> simp [br]

example : Prop := IsogenyEstimate.M.M2 ∧ IsogenyEstimate.M.M3 ∧ IsogenyEstimate.G.G1i ∧ IsogenyEstimate.G.DerivationExtendsUniquely

end

end ZilberPinkModular.S
