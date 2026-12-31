import Gln.GaussianModel.RankTwo.Square.Defs

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs Lin.Sub Filter Topology MeasureTheory Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {Θ : Integers.Theta L} (Q : Square Θ)

structure IsFn (P : SubField L) (A : Posn → L.Sub ι) : Prop where
  sites : ∃ S : Set Site, S.Countable ∧ ∀ t, On S (A t)
  near : ∀ ε > 0, ∃ (F : Q.Factor) (φ : _) (U : L.Sub ι), P U ∧ Profile φ ∧ 0 < mass φ ∧ mass φ ≤ F.width ∧ (∀ t, On F.sitesᶜ (A t)) ∧
    ∀ᶠ t in cocompact Posn, F.jets (shift t φ) U (A t) + F.jets (shift t φ) (A t) U ≤ ε

def grk (A : Posn → L.Sub ι) : ℝ := limUnder Posn.atTop fun t => rk (A t)
def genericExcess (A B : Posn → L.Sub ι) : ℝ := limUnder Posn.atTop fun t => exc (A t) (B t)

variable {Q} in
def Factor.Follows (F : Q.Factor) (ε : ℝ) (U : L.Sub ι) (A : Posn → L.Sub ι) : Prop :=
  ∀ᶠ φ in thin, ∀ᶠ t in cocompact Posn, F.jets (shift t φ) U (A t) ≤ ε

class Functions : Prop where
  tendsto_rk {ι : Type} [Finite ι] {P} {A : Posn → L.Sub ι} : Q.IsFn P A → Tendsto (fun t => rk (A t)) (cocompact Posn) (𝓝 (grk A))
  fills {ι : Type} [Finite ι] (F : Q.Factor) (U : L.Sub ι) : ∀ ε > 0, ∀ᶠ φ in thin, ∀ᶠ t in cocompact Posn, rk U - ε ≤ F.jets (shift t φ) U ⊥
  sections {ι : Type} [Finite ι] {P} {A : Posn → L.Sub ι} : Θ.field ≤ P → Q.IsFn P A → ∀ ε > 0, ∃ w, ∀ F : Q.Factor, w ≤ F.width →
    (∀ t, On F.sitesᶜ (A t)) → ∃ U : L.Sub ι, P U ∧ grk A - ε ≤ rk U ∧ F.Follows ε U A

def Low (P : SubField L) (η h : ℝ) (X : L.Sub ι) : Prop := ∃ B, P B ∧ Bdl B ∧ dist B X ≤ η ∧ ht B ≤ h

def BoundedAtBothEndsCost (P : SubField L) (H₁ H₂ : ℝ) (A : Posn → L.Sub ι) : Prop :=
  ∀ η > 0, (∀ᶠ t in Posn.atBot, Low P η (H₁ + η) (A t)) ∧ ∀ᶠ t in Posn.atTop, Low P η ((H₂ + η) * exp t.1) (A t)

class Interpolation : Prop where
  out : ∃ C : ℕ, ∀ (ι : Type) [Finite ι] (P) (A : Posn → L.Sub ι) (H₁ H₂ ε : ℝ) (F : Q.Factor), Θ.field ≤ P → Q.IsFn P A → BoundedAtBothEndsCost P H₁ H₂ A →
    0 < H₁ → 0 < ε → ε * (Nat.card ι + 2) ≤ 1 → H₂ ≤ ε ^ C * F.width → (∀ t, On F.sitesᶜ (A t)) →
    ∃ U : L.Sub ι, P U ∧ Bdl U ∧ ε ^ C * ht U ≤ H₁ ∧ grk A - ε ≤ rk U ∧ F.Uniform (ε ^ C * F.width) ε (grk A) U ∧ F.Follows ε U A

variable [Q.Crossings]

def taylor (θ : ℝ) (ξ : Posn) (A B : Posn → L.Sub ι) : ℝ := limUnder Q.huge fun x => Q.reductionRankModulo x θ (A (ξ + x.1.frob)) (B (ξ + x.1.frob))

def value (A : Posn → L.Sub ι) (ξ : Posn) : L.Sub ι :=
  Classical.epsilon fun X : L.Sub ι => rk X = grk A ∧ Tendsto (fun θ => Q.taylor θ ξ A fun _ => X) (𝓝[>] 0) (𝓝 0)

def drift (h : ℝ) (A : Posn → L.Sub ι) (t : Posn) : ℝ := Q.taylor (h * exp t.1) t A (fun _ => A t) + Q.taylor (h * exp t.1) t (fun _ => A t) A

class FarImages : Prop where
  out : ∃ C : ℕ, ∀ (ι : Type) [Finite ι] (F : Q.Factor) (U : L.Sub ι) (ξ : Posn) (ℓ h θ ε H : ℝ), Bdl U → 0 < ε → ε * (Nat.card ι + 2) ≤ 1 → 0 < ℓ → ℓ ≤ ε ^ C →
    0 < h → h ≤ ε ^ C * θ → ℓ * (θ + h) ≤ F.width → ht U + F.width + θ + h⁻¹ + ℓ⁻¹ + exp |ξ.1| ≤ H →
    ∃ loss : L.Place → ℝ, 0 ≤ loss ∧ Integrable loss ∧ ∫ v, loss v ≤ H ^ C ∧ ∀ᵐ v, ∀ p : RayPrime, 0 < Q.unit (p, v) →
      F.jets (strip ξ ℓ θ) U ⊥ - ε - loss v / Q.unit (p, v) ≤
        F.width * Q.reductionRankModulo (p, v) (θ * exp ξ.1) U ((F.K (strip (ξ + p.frob) ℓ h)).pow ι) / (ℓ * h)

class Taylor : Prop where
  most {s} : s ∈ Q.huge → Most Θ.primes (· ∈ s)
  large_le {P} : IsGaloisExt Θ.field P → Q.large ≤ Q.hugeFor P
  tendsto {ι : Type} [Finite ι] {P} {A B : Posn → L.Sub ι} : Θ.field ≤ P → Q.IsFn P A → Q.IsFn P B →
    TendstoLocallyUniformlyOn (fun (x : PrimePlace L) (y : ℝ × Posn) => Q.reductionRankModulo x y.1 (A (y.2 + x.1.frob)) (B (y.2 + x.1.frob)))
      (fun y => Q.taylor y.1 y.2 A B) (Q.hugeFor P) (Ioi 0 ×ˢ univ)
  continuous {ι : Type} [Finite ι] {A B : Posn → L.Sub ι} : Q.IsFn ⊤ A → Q.IsFn ⊤ B → ContinuousOn (fun y : ℝ × Posn => Q.taylor y.1 y.2 A B) (Ioi 0 ×ˢ univ)
  deep {ι : Type} [Finite ι] {A B : Posn → L.Sub ι} (ξ) : Q.IsFn ⊤ A → Q.IsFn ⊤ B → Tendsto (Q.taylor · ξ A B) atTop (𝓝 (genericExcess A B))
  value {ι : Type} [Finite ι] {P} {A : Posn → L.Sub ι} (ξ) : Θ.field ≤ P → Q.IsFn P A →
    P (Q.value A ξ) ∧ rk (Q.value A ξ) = grk A ∧ Tendsto (fun θ => Q.taylor θ ξ A fun _ => Q.value A ξ) (𝓝[>] 0) (𝓝 0)

variable (Θ) in
def scale (a b : Posn) (A : Posn → L.Sub ι) (t : Posn) : L.Sub ι := Θ.tr a (A (t + b - a))

variable (Θ) in
def mirror (A : Posn → L.Sub ι) (t : Posn) : L.Sub ι := Θ.tr t (A (-t))

structure IsFn₂ (A : Posn → L.Sub ι) : Prop extends Q.IsFn Θ.field A where
  mem (t) : Θ.field (A t)

class Reciprocity : Prop where
  isFn_scale {ι : Type} [Finite ι] {A : Posn → L.Sub ι} (a b) : Q.IsFn₂ A → Q.IsFn₂ (scale Θ a b A)
  isFn_mirror {ι : Type} [Finite ι] {A : Posn → L.Sub ι} : Q.IsFn₂ A → Q.IsFn₂ (mirror Θ A)
  taylor_scale {ι : Type} [Finite ι] {A B : Posn → L.Sub ι} (a b ξ : Posn) {θ} : Q.IsFn₂ A → Q.IsFn₂ B → 0 < θ →
    Q.taylor (exp a.1 * θ) ξ (scale Θ a b A) (scale Θ a b B) = Q.taylor θ (ξ + b - a) A B
  taylor_mirror {ι : Type} [Finite ι] {A B : Posn → L.Sub ι} (ξ : Posn) {θ} : Q.IsFn₂ A → Q.IsFn₂ B → 0 < θ →
    Q.taylor (exp ξ.1 * θ) ξ (mirror Θ A) (mirror Θ B) = Q.taylor θ (-ξ) A B

class Moderate : Prop where
  generic : ∃ C : ℕ, ∀ (ι : Type) [Finite ι] (A B : Posn → L.Sub ι) (H ε ℓ : ℝ) (t : Posn), Q.IsFn ⊤ A → Q.IsFn ⊤ B → BoundedAtBothEndsCost ⊤ H H A → BoundedAtBothEndsCost ⊤ H H B → Continuous A →
    Continuous B → 0 < ε → ε * (Nat.card ι + 2) ≤ 1 → 0 < ℓ → sideOf ℓ ≤ 2⁻¹ → ℓ⁻¹ ≤ H → (H / ε) ^ C ≤ exp t.1 →
    ∫ σ in boxAt t ℓ, |exc (A σ) (B σ) - genericExcess A B| ≤ ℓ * ε + C * ∫ σ in boxAt t ℓ, Q.drift H⁻¹ A σ + Q.drift H⁻¹ B σ
  reduced : ∃ C : ℕ, ∀ (ι : Type) [Finite ι] (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ (A B : Posn → L.Sub ι) (H : ℝ) (ξ : Posn) (ℓ θ t : ℝ), Q.IsFn ⊤ A → Q.IsFn ⊤ B →
    BoundedAtBothEndsCost ⊤ H H A → BoundedAtBothEndsCost ⊤ H H B → Continuous A → Continuous B → 0 < ℓ → sideOf ℓ ≤ 2⁻¹ → 0 < θ → θ + θ⁻¹ + ℓ⁻¹ + exp |ξ.1| ≤ H → H ^ N ≤ exp t →
    window Θ.primes 1 t {x | ¬|∫ σ in boxAt ξ ℓ, Q.reductionRankModulo x θ (A (σ + x.1.frob)) (B (σ + x.1.frob)) - Q.taylor θ σ A B| ≤
      ℓ * ε + C * ∫ σ in boxAt ξ ℓ, Q.drift H⁻¹ A (σ + x.1.frob) + Q.drift H⁻¹ B (σ + x.1.frob)} ≤ .ofReal ε

end RankTwoForms.Square
