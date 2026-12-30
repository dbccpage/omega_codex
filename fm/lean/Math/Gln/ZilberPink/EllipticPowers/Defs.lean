import Mathlib
import Gln.ZilberPink.ModularTori.Defs
import Gln.ZilberPink.EllipticPowers.Statement
import Gln.AbelianVarieties.IsogenyEstimate.Defs
import Gln.AbelianVarieties.IsogenyEstimate.Assembly.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticPowers

open Filter NumberField IsDedekindDomain ZilberPinkModularCurves IsogenyEstimate
open ZilberPinkModular.Z (hyp)
open ZilberPinkTori (td st tdS dg hS)

noncomputable section

variable (E : LegendreCurveWithLattice)

def LatticeEndRing : Subring ℂ where
  carrier := {α | ∀ w ∈ E.L.lattice, α * w ∈ E.L.lattice}
  mul_mem' := fun {a b} ha hb w hw => by rw [mul_assoc]; exact ha _ (hb w hw)
  one_mem' := fun w hw => by rwa [one_mul]
  add_mem' := fun {a b} ha hb w hw => by rw [add_mul]; exact add_mem (ha w hw) (hb w hw)
  zero_mem' := fun w _ => by rw [zero_mul]; exact zero_mem _
  neg_mem' := fun {a} ha w hw => by rw [neg_mul]; exact neg_mem (ha w hw)

def periodLatticeSubmodule : Submodule (LatticeEndRing E) ℂ where
  carrier := E.L.lattice
  add_mem' := fun ha hb => add_mem ha hb
  zero_mem' := zero_mem E.L.lattice
  smul_mem' := fun c _ hx => c.2 _ hx

abbrev TT : Type := ℂ ⧸ periodLatticeSubmodule E

variable {E}

open Classical in
def torusXCoord (P : TT E) : ℂ := if P = 0 then 0 else legendreX E (Quotient.out P)
open Classical in
def yT (P : TT E) : ℂ := if P = 0 then 0 else legendreY E (Quotient.out P)
def co {ι : Type} (P : ι → TT E) : ι ⊕ ι → ℂ := Sum.elim (fun i => torusXCoord (P i)) fun i => yT (P i)
def dot {ι : Type} [Fintype ι] (a : ι → LatticeEndRing E) (P : ι → TT E) : TT E := ∑ i, a i • P i
def dots {ι κ : Type} [Fintype ι] (b : κ → ι → LatticeEndRing E) (P : ι → TT E) : κ → TT E := fun l => dot (b l) P
def HasCoordsIn (F : Set ℂ) (Q : TT E) : Prop := torusXCoord Q ∈ F ∧ yT Q ∈ F
def Alg (Q : TT E) : Prop := IsAlgebraic ℚ (torusXCoord Q) ∧ IsAlgebraic ℚ (yT Q)
def Lam {ι : Type} [Fintype ι] (P : ι → TT E) : Submodule (LatticeEndRing E) (ι → LatticeEndRing E) :=
  Submodule.span (LatticeEndRing E) {a | dot a P = 0}
def EllipticRelationsModField (F : Set ℂ) {ι : Type} [Fintype ι] (P : ι → TT E) : Submodule (LatticeEndRing E) (ι → LatticeEndRing E) :=
  Submodule.span (LatticeEndRing E) {a | HasCoordsIn F (dot a P)}
def EllipticRelationsModAlgebraic {ι : Type} [Fintype ι] (P : ι → TT E) : Submodule (LatticeEndRing E) (ι → LatticeEndRing E) :=
  Submodule.span (LatticeEndRing E) {a | Alg (dot a P)}
def EventualEllipticRelations {ι : Type} [Fintype ι] (P : ℕ → ι → TT E) : Submodule (LatticeEndRing E) (ι → LatticeEndRing E) :=
  Submodule.span (LatticeEndRing E) {a | ∀ᶠ m in hyp, dot a (P m) = 0}
def EventualEllipticRelationsModAlgebraic {ι : Type} [Fintype ι] (P : ℕ → ι → TT E) : Submodule (LatticeEndRing E) (ι → LatticeEndRing E) :=
  Submodule.span (LatticeEndRing E) {a | ∀ᶠ m in hyp, Alg (dot a (P m))}
abbrev rkR {ι : Type} (L : Submodule (LatticeEndRing E) (ι → LatticeEndRing E)) : ℕ := Module.finrank (LatticeEndRing E) L
def complexLatticeSpan (C : IntermediateField Qb ℂ) {ι : Type} (L : Submodule (LatticeEndRing E) (ι → LatticeEndRing E)) :
    Submodule C (ι → ℂ) :=
  Submodule.span C ((fun (a : ι → LatticeEndRing E) (i : ι) => (a i : ℂ)) '' (L : Set (ι → LatticeEndRing E)))
def EntriesBoundedBy {ι : Type} (a : ι → LatticeEndRing E) (S : ℝ) : Prop := ∀ i, ‖(a i : ℂ)‖ ≤ S
def NoSmallOrthogonalEndVector {ι : Type} [Fintype ι] (P : ι → TT E) (S : ℝ) : Prop :=
  ∀ e : ι → LatticeEndRing E, EntriesBoundedBy e S → (∀ a ∈ Lam P, a ⬝ᵥ e = 0) → e = 0
def trdegPointSequence {ι : Type} (P : ℕ → ι → TT E) : ℕ := td ℚ (st fun m => co (P m))
def om (δ : ℂ → ℂ) (P : TT E) : ℂ := δ (torusXCoord P) / yT P
def nrm (P : TT E) : ℝ := Real.sqrt (limUnder atTop fun k : ℕ => hgt (torusXCoord ((2 ^ k : ℕ) • P)) / 4 ^ k)
def hN {ι : Type} [Fintype ι] (P : ι → TT E) : ℝ := ∑ i, nrm (P i)

def Kap (E : LegendreCurveWithLattice) {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  (∀ i, IsAlgebraic ℚ (κ i)) ∧ E.l ∈ Set.range κ ∧ ∃ (ρ : LatticeEndRing E) (A B : Polynomial ℂ), ρ ≠ 0 ∧ IsCoprime A B ∧
    (ρ : ℂ) ∈ Set.range κ ∧ (∀ i, A.coeff i ∈ Set.range κ ∧ B.coeff i ∈ Set.range κ) ∧
    (∀ α : LatticeEndRing E, ∃ u v : ℤ, α = u + v * ρ ∧ ((ρ : ℂ).im = 0 → v = 0)) ∧ ∀ P : TT E, P ≠ 0 →
      (ρ • P = 0 ↔ B.eval (torusXCoord P) = 0) ∧ (ρ • P ≠ 0 → torusXCoord (ρ • P) * B.eval (torusXCoord P) = A.eval (torusXCoord P) ∧
        ρ * yT (ρ • P) * B.eval (torusXCoord P) ^ 2 =
          yT P * (Polynomial.derivative A * B - A * Polynomial.derivative B).eval (torusXCoord P))

abbrev G0 {s : ℕ} (κ : Fin s → ℂ) : Type := ℂ ≃ₐ[IntermediateField.adjoin ℚ (Set.range κ)] ℂ

open Classical in
def act (σ : ℂ → ℂ) (P : TT E) : TT E :=
  if h : ∃ Q : TT E, (Q = 0 ↔ P = 0) ∧ torusXCoord Q = σ (torusXCoord P) ∧ yT Q = σ (yT P) then h.choose else 0
def acts {ι : Type} (σ : ℂ → ℂ) (P : ι → TT E) : ι → TT E := fun i => act σ (P i)
def dgP {s : ℕ} (κ : Fin s → ℂ) {ι : Type} (P : ι → TT E) : ℕ := dg (Sum.elim κ (co P))

variable (E)

open Classical in
def Q0 : Prop :=
  (∀ z : ℂ, z ∉ E.L.lattice → torusXCoord (Submodule.Quotient.mk z : TT E) = legendreX E z ∧
    yT (Submodule.Quotient.mk z : TT E) = legendreY E z) ∧
  (∀ P : TT E, yT P ^ 2 = torusXCoord P * (torusXCoord P - 1) * (torusXCoord P - E.l) ∧ (yT P = 0 ↔ (2 : ℕ) • P = 0) ∧
    torusXCoord (-P) = torusXCoord P ∧ yT (-P) = -yT P) ∧
  (∀ P Q : TT E, P ≠ 0 → Q ≠ 0 → torusXCoord P = torusXCoord Q → yT P = yT Q → P = Q) ∧
  (∀ x y : ℂ, y ^ 2 = x * (x - 1) * (x - E.l) → ∃ P : TT E, P ≠ 0 ∧ torusXCoord P = x ∧ yT P = y) ∧
  (∃ e : TT E ≃+ (Leg E.l).toAffine.Point, ∀ P, xc (e P) = torusXCoord P ∧ IsogenyEstimate.F.yc (e P) = yT P) ∧
  (∀ r : ℕ, 0 < r → {P : TT E | r • P = 0}.Finite ∧ {P : TT E | r • P = 0}.ncard = r ^ 2 ∧
    ∀ P : TT E, r • P = 0 → Alg P)

def Q1 : Prop :=
  Module.Finite ℤ (LatticeEndRing E) ∧ IsNoetherianRing (LatticeEndRing E) ∧
  (∀ α : LatticeEndRing E, IsAlgebraic ℚ (α : ℂ) ∧ (α ≠ 0 → 1 ≤ ‖(α : ℂ)‖) ∧ ∃ (β : LatticeEndRing E) (N : ℕ),
    (β : ℂ) = starRingEnd ℂ α ∧ β * α = N) ∧ (∀ S : ℝ, {α : LatticeEndRing E | ‖(α : ℂ)‖ ≤ S}.Finite) ∧
  (∃ c : ℝ, ∀ u v : ℤ, |(u : ℝ)| ≤ c * ‖u * E.L.ω₁ + v * E.L.ω₂‖ ∧ |(v : ℝ)| ≤ c * ‖u * E.L.ω₁ + v * E.L.ω₂‖) ∧
  ∃ c : ℝ, ∀ (n Q : ℕ) (a : Fin n → LatticeEndRing E) (j0 : Fin n), 1 ≤ Q → a j0 ≠ 0 → EntriesBoundedBy a ‖(a j0 : ℂ)‖ →
    ∃ (u : ℕ) (b : Fin n → LatticeEndRing E), b j0 ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ EntriesBoundedBy b (c * (Q : ℝ) ^ (2 * n)) ∧
      EntriesBoundedBy (a j0 • b - (u : LatticeEndRing E) • a) (c * ‖(a j0 : ℂ)‖ / Q)

def DefiningConstantsExistence : Prop := ∃ (s : ℕ) (κ : Fin s → ℂ), Kap E κ

def ComplexAutomorphismExtension₃ : Prop :=
  (∀ (ι : Type) [Fintype ι] (u v : ι → ℂ), (∀ G : MvPolynomial ι ℤ,
    MvPolynomial.aeval u G = 0 ↔ MvPolynomial.aeval v G = 0) → ∃ σ : ℂ ≃+* ℂ, ∀ i, σ (u i) = v i) ∧
  (∀ (C A F : Type) [Field C] [CommRing A] [Field F] [CharZero C] [Algebra C A] [Algebra C F]
    [Algebra A F] [IsScalarTower C A F], Function.Injective (algebraMap A F) → ∀ D : Derivation C A F,
      ∃ D' : Derivation C F F, ∀ a, D' (algebraMap A F a) = D a) ∧
  ∃ θ : ZilberPinkModular.Z.Star ℂ ≃+* ℂ, ∀ c : ℂ, IsAlgebraic ℚ c → θ (ZilberPinkModular.Z.constC c) = c

def GaloisActionOnPoints₂ {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  (∀ σ : ℂ →+* ℂ, (∀ i, σ (κ i) = κ i) → ∀ (P Q : TT E) (α : LatticeEndRing E), (act σ P = 0 ↔ P = 0) ∧
    torusXCoord (act σ P) = σ (torusXCoord P) ∧ yT (act σ P) = σ (yT P) ∧ act σ (P + Q) = act σ P + act σ Q ∧
    act σ (α • P) = α • act σ P) ∧
  (∀ (σ τ : G0 κ) (P : TT E), act (σ * τ : G0 κ) P = act σ (act τ P) ∧ act (1 : G0 κ) P = P) ∧
  (∀ F : Subfield ℂ, (∀ i, κ i ∈ F) → ∀ (P Q : TT E) (α : LatticeEndRing E), HasCoordsIn F (0 : TT E) ∧ (HasCoordsIn F P →
    HasCoordsIn F (α • P) ∧ (HasCoordsIn F Q → HasCoordsIn F (P + Q))) ∧ (α ≠ 0 → HasCoordsIn F (α • P) →
      IsAlgebraic F (torusXCoord P) ∧ IsAlgebraic F (yT P))) ∧
  (∀ (ι : Type) [Fintype ι], (∀ (P : ι → TT E) (a : ι → LatticeEndRing E), (a ∈ Lam P ↔ dot a P = 0) ∧
      (a ∈ EllipticRelationsModAlgebraic P ↔ Alg (dot a P)) ∧ ∀ C : IntermediateField Qb ℂ, a ∈ EllipticRelationsModField C P ↔ HasCoordsIn C (dot a P)) ∧
    ∀ P : ℕ → ι → TT E, (∀ a, a ∈ EventualEllipticRelations P ↔ ∀ᶠ m in hyp, dot a (P m) = 0) ∧
      (∀ a, a ∈ EventualEllipticRelationsModAlgebraic P ↔ ∀ᶠ m in hyp, Alg (dot a (P m))) ∧ (∀ᶠ m in hyp, EventualEllipticRelations P ≤ Lam (P m)) ∧
      ∀ᶠ m in hyp, EventualEllipticRelationsModAlgebraic P ≤ EllipticRelationsModAlgebraic (P m)) ∧
  ∀ (ι : Type) [Fintype ι] (P : ι → TT E), (∀ i, Alg (P i)) →
    (Set.range fun σ : G0 κ => acts σ P).Finite ∧ 1 ≤ dgP κ P ∧
    (Set.range fun σ : G0 κ => acts σ P).ncard * dg κ = dgP κ P ∧
    ∀ σ : G0 κ, Lam (acts σ P) = Lam P ∧ dgP κ (acts σ P) = dgP κ P ∧ ∀ i, Alg (acts σ P i)

def ConjugateRelationBound {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (ι : Type) [Fintype ι], ∃ c : ℕ, ∀ (S : ℕ) (a : ι → LatticeEndRing E) (P P' : ι → TT E), 2 ≤ S → EntriesBoundedBy a S →
    (∀ i, P i = 0 ↔ P' i = 0) → (∀ G : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ, IsogenyEstimate.G.HasDegreeAndNormLe G (S ^ c) →
      (MvPolynomial.aeval (Sum.elim κ (co P)) G = 0 ↔ MvPolynomial.aeval (Sum.elim κ (co P')) G = 0)) →
    (dot a P = 0 ↔ dot a P' = 0) ∧ ∃ X Y Z : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ,
      IsogenyEstimate.G.HasDegreeAndNormLe X (S ^ c) ∧ IsogenyEstimate.G.HasDegreeAndNormLe Y (S ^ c) ∧ IsogenyEstimate.G.HasDegreeAndNormLe Z (S ^ c) ∧ ∀ U ∈ ({P, P'} : Set (ι → TT E)),
        MvPolynomial.aeval (Sum.elim κ (co U)) Z ≠ 0 ∧
        torusXCoord (dot a U) * MvPolynomial.aeval (Sum.elim κ (co U)) Z = MvPolynomial.aeval (Sum.elim κ (co U)) X ∧
        yT (dot a U) * MvPolynomial.aeval (Sum.elim κ (co U)) Z = MvPolynomial.aeval (Sum.elim κ (co U)) Y

def UltrapowerTorusEmbedding : Prop :=
  ∃ (θ : ZilberPinkModular.Z.Star ℂ ≃+* ℂ) (hat : (ℕ → TT E) →ₗ[LatticeEndRing E] TT E),
    (∀ c : ℂ, IsAlgebraic ℚ c → θ (ZilberPinkModular.Z.constC c) = c) ∧ ∀ Q : ℕ → TT E,
      (hat Q = 0 ↔ ∀ᶠ m in hyp, Q m = 0) ∧ torusXCoord (hat Q) = θ (Germ.ofFun fun m => torusXCoord (Q m)) ∧
        yT (hat Q) = θ (Germ.ofFun fun m => yT (Q m))

def LogDerivativeLinearity : Prop :=
  ∀ (C : IntermediateField Qb ℂ) (δ δ' : Derivation C ℂ ℂ) (P Q : TT E) (α : LatticeEndRing E),
    om δ (P + Q) = om δ P + om δ Q ∧ om δ (α • P) = α * om δ P ∧ δ (torusXCoord P) = om δ P * yT P ∧
      om (⁅δ, δ'⁆ : Derivation C ℂ ℂ) P = δ (om δ' P) - δ' (om δ P)

def DerivationPointProperty : Prop :=
  ∀ (C : IntermediateField Qb ℂ) (δ : Derivation C ℂ ℂ) (P : TT E), δ (torusXCoord P) ≠ 0 →
    (∀ Q : TT E, HasCoordsIn (IntermediateField.adjoin C {torusXCoord P, yT P}) Q → ∃ α : LatticeEndRing E, om δ Q = α * om δ P) ∧
    ∀ w ∈ IntermediateField.adjoin C {torusXCoord P, yT P}, ∀ c ∈ C, δ w = c * om δ P → c = 0

def HeightNormProperties {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ (∀ P Q : TT E, Alg P → Alg Q → nrm (P + Q) ≤ nrm P + nrm Q ∧
    (∀ k : ℤ, nrm (k • P) = |(k : ℝ)| * nrm P) ∧ (∀ α : LatticeEndRing E, nrm (α • P) ≤ c * ‖(α : ℂ)‖ * nrm P) ∧
    |nrm P ^ 2 - hgt (torusXCoord P)| ≤ c ∧ hgt (yT P) ≤ 2 * hgt (torusXCoord P) + c ∧ ∀ σ : G0 κ, nrm (act σ P) = nrm P) ∧
    ∀ (n Q : ℕ) (y : Fin n → TT E) (a : Fin n → LatticeEndRing E), (∀ i, Alg (y i)) → 1 ≤ Q → a ≠ 0 → dot a y = 0 →
      ∃ b : Fin n → LatticeEndRing E, b ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ EntriesBoundedBy b (c * (Q : ℝ) ^ (2 * n)) ∧
        nrm (dot b y) ≤ c * hN y / Q

def MasserHeightLowerBound {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ c : ℕ, ∀ (P : TT E) (d : ℕ), Alg P → dgP κ ![P] ≤ d → nrm P * ((d : ℝ) + 1) ^ c ≤ 1 →
    ∃ k : ℕ, 0 < k ∧ k ≤ (d + 1) ^ c ∧ k • P = 0

def EllipticPointReduction₂ : Prop :=
  ∀ (F Γ : Type) [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (φ : F →+* ℂ)
    (l x y x' y' t : F) (Q Q' : TT E), φ l = E.l → v 2 = 1 → v l = 1 → v (1 - l) = 1 → Q ≠ 0 → Q' ≠ 0 →
    Q ≠ Q' → φ x = torusXCoord Q → φ y = yT Q → φ x' = torusXCoord Q' → φ y' = yT Q' → φ t = torusXCoord (Q' - Q) →
    ((v x ≤ 1 ∧ v (x' - x) < 1 ∧ v (y' - y) < 1) ∨ (1 < v x ∧ 1 < v x')) → 1 < v t

def B2 : Prop :=
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (B L : Submodule (LatticeEndRing E) (ι → LatticeEndRing E)),
    rkR (B ⊔ L) + rkR (B ⊓ L) = rkR B + rkR L ∧
    (∃ b : Fin (rkR B) → ι → LatticeEndRing E, LinearIndependent (LatticeEndRing E) b ∧ (∀ l, b l ∈ B) ∧
      ∃ r : ℕ, 0 < r ∧ ∀ a ∈ B, r • a ∈ Submodule.span (LatticeEndRing E) (Set.range b)) ∧
    (∃ J : Finset ι, J.card + rkR B = Fintype.card ι ∧ ∀ a ∈ B, (∀ i, i ∉ J → a i = 0) → a = 0) ∧
    (Fintype.card ι ≤ rkR B → ∃ r : ℕ, 0 < r ∧ ∀ a : ι → LatticeEndRing E, r • a ∈ B) ∧
    ((∀ a ∈ L, ∃ q : LatticeEndRing E, q ≠ 0 ∧ q • a ∈ B) → rkR L ≤ rkR B) ∧
    (∀ C : IntermediateField Qb ℂ, Module.finrank C (complexLatticeSpan C B) = rkR B) ∧
    ∀ (τ : Type) [Fintype τ] (a : τ → ι → LatticeEndRing E),
      (∀ v ∈ L, ∃ q : LatticeEndRing E, q ≠ 0 ∧ q • v ∈ Submodule.span (LatticeEndRing E) (Set.range a)) →
      ∃ T : Finset τ, rkR (B ⊔ L) ≤ T.card + rkR B ∧ ∀ (C : IntermediateField Qb ℂ) (lam : τ → C),
        (∑ l ∈ T, lam l • fun i => (a l i : ℂ)) ∈ complexLatticeSpan C B → ∀ l ∈ T, lam l = 0) ∧
  (∀ (k n : ℕ) (L : Submodule (LatticeEndRing E) (Fin k × Fin n → LatticeEndRing E)), ∃ bl : Fin k → Submodule (LatticeEndRing E) (Fin n → LatticeEndRing E),
    rkR L = ∑ i, rkR (bl i) ∧ ∀ i a, a ∈ bl i ↔
      ∃ v ∈ L, (∀ p : Fin k × Fin n, i < p.1 → v p = 0) ∧ a = fun l => v (i, l)) ∧
  ∀ (n : ℕ) (L : Submodule (LatticeEndRing E) (Fin n → LatticeEndRing E)) (S : ℝ), 1 ≤ S →
    (∀ a ∈ L, a ≠ 0 → ∃ b ∈ L, b ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ EntriesBoundedBy b S) →
    (∃ b : Fin n → Fin n → LatticeEndRing E, (∀ l, b l ∈ L ∧ EntriesBoundedBy (b l) S) ∧
      ∀ v ∈ L, ∃ q : LatticeEndRing E, q ≠ 0 ∧ q • v ∈ Submodule.span (LatticeEndRing E) (Set.range b)) ∧
    (rkR L < n → ∃ e : Fin n → LatticeEndRing E, e ≠ 0 ∧ EntriesBoundedBy e (S ^ n) ∧ ∀ a ∈ L, a ⬝ᵥ e = 0)

structure Base {s : ℕ} (κ : Fin s → ℂ) : Prop where
  kap : Kap E κ
  q0 : Q0 E
  q1 : Q1 E
  aut : ComplexAutomorphismExtension₃
  act : GaloisActionOnPoints₂ E κ
  con : ConjugateRelationBound E κ
  hat : UltrapowerTorusEmbedding E
  om : LogDerivativeLinearity E
  ht : HeightNormProperties E κ
  b2 : B2 E

def EllipticResidue : Prop :=
  ∀ (C : IntermediateField Qb ℂ) [IsAlgClosed C] (ι : Type) [Fintype ι] (P : ι → TT E) (γ : ι → C) (w : ℂ),
    (∀ δ : Derivation C ℂ ℂ, δ w = ∑ i, (γ i : ℂ) * om δ (P i)) → (fun i => (γ i : ℂ)) ∈ complexLatticeSpan C (EllipticRelationsModField C P)

def EllipticAxTheorem : Prop :=
  ∀ (C : IntermediateField Qb ℂ) [IsAlgClosed C] (ι L Z : Type) [Fintype ι] [Fintype L] [Fintype Z]
    (Δ : Set (Derivation C ℂ ℂ)) (P : ι → TT E) (c : L → ι → C) (w : L → ℂ) (D : Z → Derivation C ℂ ℂ)
    (ix : Z → ι), (∀ f : ℂ, (∀ δ ∈ Δ, δ f = 0) → f ∈ C) →
    (∀ lam : L → C, (∑ l, lam l • fun i => (c l i : ℂ)) ∈ complexLatticeSpan C (EllipticRelationsModField C P) → lam = 0) →
    (∀ δ ∈ Δ, ∀ l, δ (w l) = ∑ i, (c l i : ℂ) * om δ (P i)) →
    (∀ k, D k ∈ Δ) → (∀ k k', D k (torusXCoord (P (ix k'))) = 0 ↔ k ≠ k') →
      Fintype.card L + Fintype.card Z ≤ td C (Sum.elim (co P) w)

def EllipticWeakZilberPink : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : ℕ → ι → TT E),
    ∀ᶠ m in hyp, rkR (EllipticRelationsModAlgebraic (P m)) + td Qb (co (P m)) ≤ rkR (EventualEllipticRelationsModAlgebraic P) + tdS Qb fun m => co (P m)

def CoreAt (n : ℕ) : Prop :=
  ∀ P : ℕ → Fin n → TT E, (∀ m i, Alg (P m i)) → EventualEllipticRelations P = ⊥ → ∀ᶠ m in hyp, rkR (Lam (P m)) ≤ trdegPointSequence P

variable {E}

def Bad {n : ℕ} (P : ℕ → Fin n → TT E) : Prop :=
  0 < n ∧ (∀ m i, Alg (P m i)) ∧ EventualEllipticRelations P = ⊥ ∧ ∀ (k : ℕ) (b : Fin k → Fin n → LatticeEndRing E), k < n →
    LinearIndependent (LatticeEndRing E) b → ∀ᶠ m in hyp, trdegPointSequence P + k <
      trdegPointSequence (fun m => dots b (P m)) + rkR (Submodule.span (LatticeEndRing E) (Set.range b) ⊔ Lam (P m))

def EllipticDegreeScale {s n : ℕ} (κ : Fin s → ℂ) (P : ℕ → Fin n → TT E) (m : ℕ) : ℕ := dgP κ (P m) + 2

def GenOut {n : ℕ} (P η : Fin n → TT E) : Prop :=
  rkR (EllipticRelationsModAlgebraic η) < n ∧ rkR (EllipticRelationsModAlgebraic η ⊔ Lam P) ≤ rkR (EllipticRelationsModAlgebraic η) + td Qb (co η) ∧ ∀ b ∈ EllipticRelationsModAlgebraic η, dot b η = dot b P

def Arcs {s n : ℕ} (κ : Fin s → ℂ) (P : ℕ → Fin n → TT E) : Prop :=
  ∃ (σ : ℕ → G0 κ) (η : ℕ → Fin n → TT E),
    (∀ G : MvPolynomial (Fin n ⊕ Fin n) ℚ, (∀ᶠ m in hyp, MvPolynomial.aeval (co (P m)) G = 0) →
      ∀ᶠ m in hyp, MvPolynomial.aeval (co (η m)) G = 0) ∧ ∀ᶠ m in hyp, GenOut (acts (σ m) (P m)) (η m)

def HasRelatedArc {k c e : ℕ} (Z : Set (Fin k → ℂ)) (β : Fin e → ℂ) (a : Fin c → Fin k → ℂ) (p : Fin k → ℂ) : Prop :=
  ∃ (d : ℂ → Fin c × Fin e → ℂ) (ζ : ℂ → Fin k → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧ ζ 0 = p ∧
    ¬ (∀ᶠ t in nhds (0 : ℂ), ζ t = p) ∧
    (∀ᶠ t in nhds (0 : ℂ), ζ t ∈ Z ∧ ∀ l, ∑ j, a l j * ζ t j = ∑ r, β r * d t (l, r)) ∧
    ∀ u u' : Fin c × Fin e, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ᶠ t in nhds (0 : ℂ), MvPolynomial.eval ![d t u, d t u'] H = 0

def IsLocallyAnalyticSet {k : ℕ} (Z : Set (Fin k → ℂ)) : Prop :=
  ∀ p : Fin k → ℂ, ∃ (N : ℕ) (F : Fin N → (Fin k → ℂ) → ℂ), (∀ i, AnalyticAt ℂ (F i) p) ∧
    ∀ᶠ ζ in nhds p, ζ ∈ Z → (∀ i, F i ζ = 0) ∧ ∀ᶠ ζ' in nhds ζ, (∀ i, F i ζ' = 0) → ζ' ∈ Z

def PWa : Prop :=
  ∀ (k c e : ℕ) (Z : Set (Fin k → ℂ)) (β : Fin e → ℂ) (ρ ε : ℝ), IsLocallyAnalyticSet Z → 0 < ε → ∃ c0 : ℝ, ∀ T : ℝ,
    1 ≤ T → ∀ (a : Fin c → Fin k → ℂ) (Sg : Finset (Fin k → ℂ)),
      (∀ ζ ∈ Sg, ζ ∈ Z ∧ ‖ζ‖ ≤ ρ ∧ ∃ d : Fin c × Fin e → ℤ, (∀ u, |(d u : ℝ)| ≤ T) ∧
        ∀ l, ∑ j, a l j * ζ j = ∑ r, β r * (d (l, r) : ℂ)) →
      c0 * T ^ ε < (Sg.card : ℝ) → ∃ p ∈ Sg, HasRelatedArc Z β a p

variable (E)

def LiftedZeroLocus {n : ℕ} (Gs : Finset (MvPolynomial (Fin n ⊕ Fin n) ℚ)) : Set (Fin n → ℂ) :=
  {ζ | (∀ i, ζ i ∉ E.L.lattice) ∧ ∀ G ∈ Gs,
    MvPolynomial.aeval (Sum.elim (fun i => legendreX E (ζ i)) fun i => legendreY E (ζ i)) G = 0}

def M1 : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → TT E), (∀ k < n, CoreAt E k) → (∀ m i, Alg (P m i)) → EventualEllipticRelations P = ⊥ →
    (∀ᶠ m in hyp, trdegPointSequence P < rkR (Lam (P m))) → Bad P

def M2 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  (∀ (n : ℕ) (P : ℕ → Fin n → TT E), Bad P → (∀ σ : ℕ → G0 κ, Bad fun m => acts (σ m) (P m)) ∧
    ∀ S : ℝ, ∀ᶠ m in hyp, NoSmallOrthogonalEndVector (P m) S) ∧
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P P' : ℕ → ι → TT E) (b : τ → ι → LatticeEndRing E),
    (∀ᶠ m in hyp, ∀ i, P m i = 0 ↔ P' m i = 0) → (∀ G : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ, ∀ᶠ m in hyp,
      MvPolynomial.aeval (Sum.elim κ (co (P m))) G = 0 ↔ MvPolynomial.aeval (Sum.elim κ (co (P' m))) G = 0) →
      trdegPointSequence (fun m => dots b (P m)) = trdegPointSequence (fun m => dots b (P' m)) ∧ trdegPointSequence P = trdegPointSequence P' ∧
        trdegPointSequence (fun m => dots b (P m)) ≤ trdegPointSequence P

def C1 : Prop := ∀ (n : ℕ) (Gs : Finset (MvPolynomial (Fin n ⊕ Fin n) ℚ)), IsLocallyAnalyticSet (LiftedZeroLocus E Gs)

def C2 : Prop :=
  ∀ (n c : ℕ) (Gs : Finset (MvPolynomial (Fin n ⊕ Fin n) ℚ)) (a : Fin c → Fin n → LatticeEndRing E) (p : Fin n → ℂ),
    HasRelatedArc (LiftedZeroLocus E Gs) ![E.L.ω₁, E.L.ω₂] (fun l j => (a l j : ℂ)) p →
    (∀ i, Alg (Submodule.Quotient.mk (p i) : TT E)) →
    (∀ v ∈ Lam fun i => (Submodule.Quotient.mk (p i) : TT E),
      ∃ q : LatticeEndRing E, q ≠ 0 ∧ q • v ∈ Submodule.span (LatticeEndRing E) (Set.range a)) →
      ∃ η : Fin n → TT E, (∀ G ∈ Gs, MvPolynomial.aeval (co η) G = 0) ∧
        GenOut (fun i => (Submodule.Quotient.mk (p i) : TT E)) η

def C3 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → TT E), Bad P → (∃ j : ℕ, ∀ᶠ m in hyp, hN (P m) ≤ (EllipticDegreeScale κ P m : ℝ) ^ j) → Arcs κ P
def C4 {s : ℕ} (κ : Fin s → ℂ) : Prop := ∀ (n : ℕ) (P : ℕ → Fin n → TT E), Bad P → Arcs κ P → False

variable {E}

def Tame {s n : ℕ} (κ : Fin s → ℂ) (u : Fin n → TT E) (θ : ℝ) : Prop :=
  ∀ σ : G0 κ, acts σ u ≠ u → ∃ b : Fin n → LatticeEndRing E, dot b (acts σ u - u) ≠ 0 ∧ nrm (dot b (acts σ u - u)) ≤ θ

def Fix {s n : ℕ} (κ : Fin s → ℂ) (P u : Fin n → TT E) (Y : ℝ) : Set (G0 κ) :=
  {σ | (∀ τ : G0 κ, acts σ (acts τ u) = acts τ u) ∧ ∀ τ τ' : G0 κ,
    (∀ k, nrm (act τ (P k) - act τ' (P k)) ≤ Y) → acts σ (acts τ P - acts τ' P) = acts τ P - acts τ' P}

def Orb {s n : ℕ} (κ : Fin s → ℂ) (P u : Fin n → TT E) (Y : ℝ) : Set (Fin n → TT E) :=
  (fun σ : G0 κ => acts σ P) '' Fix κ P u Y

def Fld {s n : ℕ} (κ : Fin s → ℂ) (P : Fin n → TT E) (B : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : K →+* ℂ), (∀ i, Sum.elim κ (co P) i ∈ Set.range φ) ∧
    Module.finrank ℚ K = dgP κ P ∧ logRootDiscriminant K ≤ B

def Proj {n : ℕ} (P : ℕ → Fin n → TT E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → LatticeEndRing E) : Prop :=
  ∃ j0 : ℕ, ∀ᶠ m in hyp, (∀ l, EntriesBoundedBy (A m l) ((X m : ℝ) ^ j0)) ∧
    ∃ q : LatticeEndRing E, q ≠ 0 ∧ ∀ a ∈ Lam (P m), ∑ l, a l • A m l = q • a

variable (E)

def P1 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ (n Q : ℕ) (u : Fin n → TT E), (∀ i, Alg (u i)) → 1 ≤ Q →
    NoSmallOrthogonalEndVector u ((c * (Q : ℝ) ^ (2 * n)) ^ n) → Tame κ u (c * hN u / Q)

def P3 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ (c : ℝ) (N0 : ℕ), 0 < N0 ∧ ∀ (Om : Type) [Field Om] [NumberField Om] [IsGalois ℚ Om] (φ : Om →+* ℂ)
    (F : IntermediateField ℚ Om) (n μ : ℕ) (u : Fin n → TT E) (θ : ℝ) (H : Subgroup (Om ≃ₐ[ℚ] Om))
    (k : Fin s → F) (z : Fin n ⊕ Fin n → F), (∀ i, φ (k i) = κ i) → (∀ i, φ (z i) = co u i) → Tame κ u θ →
    F.fixingSubgroup ≤ H → (∀ σ ∈ H, ∀ i, σ (k i : Om) = k i) →
    ((fun (σ : Om ≃ₐ[ℚ] Om) i => σ (z i : Om)) '' (H : Set (Om ≃ₐ[ℚ] Om))).ncard ≤ μ →
    ∀ T : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∈ T, (N0 : 𝓞 F) ∉ v.asIdeal ∧ ∃ w : HeightOneSpectrum (𝓞 Om), w.asIdeal.LiesOver v.asIdeal ∧
        ∃ σ ∈ H, σ ∈ Ideal.inertia (Om ≃ₐ[ℚ] Om) w.asIdeal ∧ ∃ i, σ (z i : Om) ≠ z i) →
      ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
        (Module.finrank ℚ F : ℝ) * (μ : ℝ) ^ 2 * (θ ^ 2 + c)

def P6 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ n μ : ℕ, ∃ c : ℕ, ∀ (P : Fin n → TT E) (A : Fin n → Fin n → LatticeEndRing E) (Y θ1 θ2 : ℝ), (∀ i, Alg (P i)) →
    0 ≤ Y → Tame κ P θ1 → (∀ τ : G0 κ, Tame κ (acts τ (dots A P)) θ2) → (Orb κ P (dots A P) Y).ncard ≤ μ →
      Fld κ P (((dgP κ P : ℝ) + 2) ^ c * (Y ^ 2 + θ2 ^ 2 + 1) + c * θ1 ^ 2)

def P7 : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → TT E) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) → ∃ A : ℕ → Fin n → Fin n → LatticeEndRing E,
    Proj P X A ∧ ∀ j : ℕ, ∀ᶠ m in hyp, NoSmallOrthogonalEndVector (dots (A m) (P m)) ((X m : ℝ) ^ j)

def R4q : Prop :=
  ∀ (ι : Type) [Fintype ι] (y : ℕ → ι → ℂ) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) →
    ∃ η : ℕ → ι → ℂ, ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ G G' : MvPolynomial ι ℤ, IsogenyEstimate.G.HasDegreeAndNormLe G (X m ^ j) →
      IsogenyEstimate.G.HasDegreeAndNormLe G' (X m ^ j) → (MvPolynomial.aeval (η m) G = 0 ↔ MvPolynomial.aeval (y m) G = 0) ∧
      (IsAlgebraic ℚ (MvPolynomial.aeval (η m) G / MvPolynomial.aeval (η m) G') →
        hgt (MvPolynomial.aeval (y m) G / MvPolynomial.aeval (y m) G') ≤ (X m : ℝ) ^ j')

def R4m {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : ℕ → ι → TT E) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) → (∀ m i, Alg (P m i)) →
    ∃ η : ℕ → ι → TT E, (∀ᶠ m in hyp, ∀ i, P m i = 0 ↔ η m i = 0) ∧
      (∀ G : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ, ∀ᶠ m in hyp, MvPolynomial.aeval (Sum.elim κ (co (P m))) G = 0 ↔
        MvPolynomial.aeval (Sum.elim κ (co (η m))) G = 0) ∧
      ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ a : ι → LatticeEndRing E, EntriesBoundedBy a ((X m : ℝ) ^ j) →
        (dot a (P m) = 0 → dot a (η m) = 0) ∧ (Alg (dot a (η m)) → nrm (dot a (P m)) ≤ (X m : ℝ) ^ j')

def R6 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → TT E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → LatticeEndRing E) (σ : ℕ → ℕ → G0 κ), Bad P →
    (∀ m, 2 ≤ X m) → Proj P X A → (∀ k m, dots (A m) (acts (σ k m) (P m)) = dots (A m) (P m)) →
      ∃ i, 1 ≤ i ∧ i ≤ n + 1 ∧ ∃ (r j : ℕ) (φ : Fin n → Fin i → Fin n → LatticeEndRing E), 0 < r ∧ ∀ᶠ m in hyp, ∀ l,
        nrm (r • act (σ i m) (P m l) - ∑ k : Fin i, dot (φ l k) (acts (σ k m) (P m))) ≤ (X m : ℝ) ^ j

def R7 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → TT E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → LatticeEndRing E), Bad P → (∀ m, 2 ≤ X m) →
    Proj P X A → ∃ t0 j : ℕ, ∀ᶠ m in hyp, ∃ cl : G0 κ → Fin (t0 + 1), ∀ σ τ : G0 κ,
      dots (A m) (acts σ (P m)) = dots (A m) (P m) → dots (A m) (acts τ (P m)) = dots (A m) (P m) →
        cl σ = cl τ → ∀ l, nrm (act σ (P m l) - act τ (P m l)) ≤ (X m : ℝ) ^ j

def TranslationGroupFiniteness {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → TT E) (H : ℕ → Subgroup (G0 κ)), Bad P →
    (∀ m, ∀ σ ∈ H m, ∀ τ ∈ H m, acts τ (acts σ (P m) - P m) = acts σ (P m) - P m) →
      ∃ r : ℕ, 0 < r ∧ ∀ᶠ m in hyp, ∀ σ ∈ H m, r • (acts σ (P m) - P m) = 0

def R8 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → TT E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → LatticeEndRing E), Bad P → (∀ m, 2 ≤ X m) →
    Proj P X A → ∃ μ j : ℕ, ∀ᶠ m in hyp, (Orb κ (P m) (dots (A m) (P m)) ((X m : ℝ) ^ j)).ncard ≤ μ

variable {E}

def Large {s n : ℕ} (κ : Fin s → ℂ) (P : ℕ → Fin n → TT E) : Prop :=
  ∀ j : ℕ, ∀ᶠ m in hyp, (EllipticDegreeScale κ P m : ℝ) ^ j < hN (P m)

def Bd {n : ℕ} (P : ℕ → Fin n → TT E) (Er : ℕ → ℝ) (a : Fin n → LatticeEndRing E) : Prop :=
  ∃ C : ℝ, ∀ᶠ m in hyp, nrm (dot a (P m)) ^ 2 ≤ C * Er m

def HeightBoundAlongSequence {n : ℕ} (P : ℕ → Fin n → TT E) (Er : ℕ → ℝ) : Prop :=
  ∀ (σ : Type) [Fintype σ] (b : Option σ → Fin n → LatticeEndRing E) (F : MvPolynomial (Option σ) ℤ) (ε : ℝ), 0 < ε →
    AlgebraicIndependent ℚ (st fun m (i : σ) => torusXCoord (dot (b (some i)) (P m))) →
    (∀ᶠ m in hyp, MvPolynomial.aeval (fun i => torusXCoord (dot (b i) (P m))) F = 0 ∧ yT (dot (b none) (P m)) *
      MvPolynomial.aeval (fun i => torusXCoord (dot (b i) (P m))) (MvPolynomial.pderiv none F) ≠ 0) →
      ∃ C : ℝ, ∀ᶠ m in hyp, ∀ i, hgt (ellipticGaussMap F (fun i => torusXCoord (dot (b i) (P m))) (fun i => yT (dot (b i) (P m))) i) ≤
        ε * hS (fun i => torusXCoord (dot (b i) (P m))) + C * Er m

variable (E)

def E1 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → TT E), Bad P → Large κ P →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, Fld κ (P m) (ε * hN (P m) ^ 2)

def W1 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  LegendreCurveHypothesis → ∀ (n : ℕ) (P : ℕ → Fin n → TT E), Large κ P →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, Fld κ (P m) (ε * hN (P m) ^ 2)) → ∃ Er : ℕ → ℝ, (∀ m, 1 ≤ Er m) ∧
      HeightBoundAlongSequence P Er ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, Er m ≤ ε * hN (P m) ^ 2

def W0 : Prop :=
  ∀ (ι : Type) [Fintype ι] (g : ℕ → ι → ℂ) (u : ℕ → ℂ), (∀ m i, IsAlgebraic ℚ (g m i)) →
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (st g))) (Germ.ofFun u : ZilberPinkModular.Z.Star ℂ) →
      ∃ C : ℝ, ∀ᶠ m in hyp, hgt (u m) ≤ C * (1 + hS (g m))

def ComplexCharacterIndependence : Prop :=
  ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (F : MvPolynomial (Option σ) ℤ) (U : Option σ → TT E)
    (b : τ → Option σ → LatticeEndRing E), MvPolynomial.aeval (fun i => torusXCoord (U i)) F = 0 →
    yT (U none) * MvPolynomial.aeval (fun i => torusXCoord (U i)) (MvPolynomial.pderiv none F) ≠ 0 →
    (∀ a : Option σ → LatticeEndRing E, IsAlgebraic (IntermediateField.adjoin ℚ
        (Set.range (ellipticGaussMap F (fun i => torusXCoord (U i)) fun i => yT (U i)))) (torusXCoord (dot a U)) →
      ∃ q : LatticeEndRing E, q ≠ 0 ∧ q • a ∈ Submodule.span (LatticeEndRing E) (Set.range b)) →
      ¬ AlgebraicIndependent ℚ fun k => torusXCoord (dot (b k) U)

def W2 : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → TT E) (Er : ℕ → ℝ), (∀ m i, Alg (P m i)) → (∀ m, 1 ≤ Er m) → HeightBoundAlongSequence P Er →
    ∀ (τ : Type) [Fintype τ] (c : τ → Fin n → LatticeEndRing E), (∀ k, Bd P Er (c k)) →
      AlgebraicIndependent ℚ (st fun m k => torusXCoord (dot (c k) (P m))) → ∀ (r : ℕ) (z : Fin r → Fin n → LatticeEndRing E),
        (∀ lam : Fin r → LatticeEndRing E, Bd P Er (∑ l, lam l • z l) → lam = 0) →
          AlgebraicIndependent ℚ (st fun m k => torusXCoord (dot (Sum.elim c z k) (P m)))

def E2 : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → TT E) (Er : ℕ → ℝ), Bad P → (∀ m, 1 ≤ Er m) → HeightBoundAlongSequence P Er →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, Er m ≤ ε * hN (P m) ^ 2) → False

theorem core_of {s : ℕ} {κ : Fin s → ℂ} (m1 : M1 E) (c3 : C3 E κ) (c4 : C4 E κ) (e1 : E1 E κ)
    (w1 : W1 E κ) (e2 : E2 E) (h : LegendreCurveHypothesis) (n : ℕ) : CoreAt E n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hP h0
    by_contra hc
    have hb : Bad P := m1 n P ih hP h0
      ((Ultrafilter.eventually_not.2 hc).mono fun m hm => Nat.lt_of_not_le hm)
    by_cases hs : ∃ j : ℕ, ∀ᶠ m in hyp, hN (P m) ≤ (EllipticDegreeScale κ P m : ℝ) ^ j
    · exact c4 n P hb (c3 n P hb hs)
    · have hl : Large κ P := fun j =>
        (Ultrafilter.eventually_not.2 fun hj => hs ⟨j, hj⟩).mono fun m hm => lt_of_not_ge hm
      obtain ⟨Er, h1, h2, h3⟩ := w1 h n P hl (e1 n P hb hl)
      exact e2 n P Er hb h1 h2 h3

def AlgebraicEllipticRankBound : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : ℕ → ι → TT E), (∀ m i, Alg (P m i)) →
    ∀ᶠ m in hyp, rkR (Lam (P m)) ≤ rkR (EventualEllipticRelations P) + trdegPointSequence P

def T2 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P : ι → TT E) (U : τ → TT E) (S : ℝ),
    AlgebraicIndependent ℚ (fun k => torusXCoord (U k)) → ∃ (P' : ι ⊕ τ → TT E) (r : ℕ), 0 < r ∧ (∀ i, Alg (P' i)) ∧
      (∀ k, r • P' (Sum.inr k) = 0) ∧
      (∀ a : ι ⊕ τ → LatticeEndRing E, EntriesBoundedBy a S → (dot a (Sum.elim P U) = 0 ↔ dot a P' = 0)) ∧
      (∀ i, P' i = 0 ↔ Sum.elim P U i = 0) ∧ ∀ G : MvPolynomial (Fin s ⊕ ((ι ⊕ τ) ⊕ (ι ⊕ τ))) ℤ,
        MvPolynomial.aeval (Sum.elim κ (co (Sum.elim P U))) G = 0 → MvPolynomial.aeval (Sum.elim κ (co P')) G = 0

def T3 : Prop :=
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P : ι → TT E) (t : τ → ℂ), AlgebraicIndependent ℚ t →
    ∃ k : ℕ, ∀ U : τ → TT E, (∀ i, torusXCoord (U i) = t i + k) → ∀ (a : ι → LatticeEndRing E) (c : τ → LatticeEndRing E),
      dot a P + dot c U = 0 → c = 0

def ComplexEllipticRankBound : Prop :=
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P : ℕ → ι → TT E) (t : ℕ → τ → ℂ),
    (∀ᶠ m in hyp, AlgebraicIndependent ℚ (t m)) → ∀ᶠ m in hyp,
      rkR (Lam (P m)) + Fintype.card τ ≤ rkR (EventualEllipticRelations P) + td ℚ (Sum.elim (st fun m => co (P m)) (st t))

def G1 : Prop :=
  ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n q → ∀ P : Fin n → TT E, (∀ i, P i ≠ 0) →
    Fin.append (fun i => torusXCoord (P i)) (fun i => yT (P i)) ∈ ComplexZeroSet q →
    (∀ F : MvPolynomial (Fin (n + n)) Qb,
      MvPolynomial.aeval (Fin.append (fun i => torusXCoord (P i)) fun i => yT (P i)) F = 0 →
        MvPolynomial.map (algebraMap Qb ℂ) F ∈ q) → relRank E (ComplexZeroSet q) = rkR (Lam P)

def O1 : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n p →
    ∃ S : Finset (MvPolynomial (Fin (n + n)) ℂ), (∀ F ∈ S, F ∉ p) ∧
      ∀ q, Sub E n q → p ≤ q → defect E n q < defect E n p → ∃ F ∈ S, F ∈ q

structure Leaves : Prop where
  q0 : ∀ E, Q0 E
  q1 : ∀ E, Q1 E
  aut : ComplexAutomorphismExtension₃
  ex : LegendreLatticeExists
  rho : ∀ E, Q0 E → Q1 E → DefiningConstantsExistence E
  act : ∀ E {s} (κ : Fin s → ℂ), Kap E κ → Q0 E → Q1 E → ComplexAutomorphismExtension₃ → GaloisActionOnPoints₂ E κ
  con : ∀ E {s} (κ : Fin s → ℂ), Kap E κ → Q0 E → Q1 E → ConjugateRelationBound E κ
  hat : ∀ E {s} (κ : Fin s → ℂ), Kap E κ → Q0 E → ComplexAutomorphismExtension₃ → ConjugateRelationBound E κ → UltrapowerTorusEmbedding E
  om : ∀ E {s} (κ : Fin s → ℂ), Kap E κ → Q0 E → LogDerivativeLinearity E
  ht : ∀ E {s} (κ : Fin s → ℂ), Kap E κ → Q0 E → Q1 E → GaloisActionOnPoints₂ E κ → HeightNormProperties E κ
  b2 : ∀ E, Q1 E → B2 E
  end0 : ∀ E, Q0 E → DerivationPointProperty E
  red : ∀ E, Q0 E → EllipticPointReduction₂ E
  pilaWilkie : PWa
  r4q : R4q
  w0 : W0
  c1 : ∀ E, C1 E
  masserHeightLowerBound₂ : ∀ E {s} (κ : Fin s → ℂ), Base E κ → MasserHeightLowerBound E κ
  res : ∀ E {s} (κ : Fin s → ℂ), Base E κ → DerivationPointProperty E → EllipticResidue E
  ax : ∀ E {s} (κ : Fin s → ℂ), Base E κ → EllipticResidue E → EllipticAxTheorem E
  wz : ∀ E {s} (κ : Fin s → ℂ), Base E κ → EllipticAxTheorem E → EllipticWeakZilberPink E
  m1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → M1 E
  m2 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → M2 E κ
  c2 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → EllipticAxTheorem E → C2 E
  c3 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → MasserHeightLowerBound E κ → PWa → C1 E → C2 E → C3 E κ
  c4 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → M2 E κ → EllipticWeakZilberPink E → C4 E κ
  p1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → P1 E κ
  p3 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → EllipticPointReduction₂ E → P3 E κ
  p6 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → ModularTori.P5a → P3 E κ → P6 E κ
  p5a : ModularTori.P5a
  p7 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → P7 E
  r4m : ∀ E {s} (κ : Fin s → ℂ), Base E κ → R4q → R4m E κ
  r6 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → M2 E κ → EllipticWeakZilberPink E → R4m E κ → R6 E κ
  r7 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → R6 E κ → R7 E κ
  fin : ∀ E {s} (κ : Fin s → ℂ), Base E κ → EllipticResidue E → TranslationGroupFiniteness E κ
  r8 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → R7 E κ → TranslationGroupFiniteness E κ → R8 E κ
  e1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → M2 E κ → P1 E κ → P6 E κ → P7 E → R8 E κ → E1 E κ
  w1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → W1 E κ
  w2a : ∀ E {s} (κ : Fin s → ℂ), Base E κ → EllipticResidue E → ComplexCharacterIndependence E
  w2 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → W0 → ComplexCharacterIndependence E → W2 E
  e2 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → W2 E → E2 E
  k0 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → (∀ n, CoreAt E n) → AlgebraicEllipticRankBound E
  t2 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → T2 E κ
  t3 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → T3 E
  kc : ∀ E {s} (κ : Fin s → ℂ), Base E κ → T2 E κ → T3 E → AlgebraicEllipticRankBound E → ComplexEllipticRankBound E
  g1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → EllipticPointReduction₂ E → T2 E κ → G1 E
  o1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → G1 E → ComplexEllipticRankBound E → O1 E
  zpa : (LegendreCurveHypothesis → ∀ E, O1 E) → ZilberPinkAtypicalInEllipticPowers
  opt : ZilberPinkAtypicalInEllipticPowers → FiniteOptimalInEllipticPowers

theorem zilberPink_ellipticPowers_of_leaves (l : Leaves) : ZilberPinkAtypicalInEllipticPowers ∧ FiniteOptimalInEllipticPowers ∧ LegendreLatticeExists := by
  have hO : LegendreCurveHypothesis → ∀ E, O1 E := fun h E => by
    obtain ⟨s, κ, hk⟩ := l.rho E (l.q0 E) (l.q1 E)
    have ha := l.act E κ hk (l.q0 E) (l.q1 E) l.aut
    have hc := l.con E κ hk (l.q0 E) (l.q1 E)
    have b : Base E κ := ⟨hk, l.q0 E, l.q1 E, l.aut, ha, hc, l.hat E κ hk (l.q0 E) l.aut hc,
      l.om E κ hk (l.q0 E), l.ht E κ hk (l.q0 E) (l.q1 E) ha, l.b2 E (l.q1 E)⟩
    have hres := l.res E κ b (l.end0 E (l.q0 E))
    have hax := l.ax E κ b hres
    have hwz := l.wz E κ b hax
    have hm2 := l.m2 E κ b
    have hred := l.red E (l.q0 E)
    have hr8 := l.r8 E κ b (l.r7 E κ b (l.r6 E κ b hm2 hwz (l.r4m E κ b l.r4q))) (l.fin E κ b hres)
    exact l.o1 E κ b (l.g1 E κ b hred (l.t2 E κ b)) (l.kc E κ b (l.t2 E κ b) (l.t3 E κ b) (l.k0 E κ b
      (core_of E (l.m1 E κ b) (l.c3 E κ b (l.masserHeightLowerBound₂ E κ b) l.pilaWilkie (l.c1 E) (l.c2 E κ b hax))
        (l.c4 E κ b hm2 hwz) (l.e1 E κ b hm2 (l.p1 E κ b) (l.p6 E κ b l.p5a (l.p3 E κ b hred))
          (l.p7 E κ b) hr8) (l.w1 E κ b) (l.e2 E κ b (l.w2 E κ b l.w0 (l.w2a E κ b hres))) h)))
  exact ⟨l.zpa hO, l.opt (l.zpa hO), l.ex⟩

end

end EllipticPowers
