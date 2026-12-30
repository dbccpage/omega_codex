import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
open ShtukaTheory.Abelian Matrix MvPolynomial
open AppellHumbert₂ (E Period lat Theta Principal)
open SiegelFamily (Frame Frames Pts Equations)
open scoped Real

variable {g n d : ℕ}

def HasProjectiveHeightLe {ι : Type} (x : ι → ℂ) (b : ℝ) : Prop := ∃ (k : IntermediateField ℚ ℂ) (_ : NumberField k) (c : ℂ) (y : ι → k),
  (∀ i, x i = c * y i) ∧ Height.logHeight y ≤ Module.finrank ℚ k * b

def rat (Ω : Period g) (a : HomologyBasisIndex g → ℚ) : E g := Ω fun i => a i

def val (Ω : Period g) (k : ℕ) (φ : E g → ℂ) (a : HomologyBasisIndex g → ℚ) : ℂ := φ (rat Ω a) * (Real.exp (-(π * k * ‖rat Ω a‖ ^ 2 / 2)) : ℝ)

def HasThetaValuesHeightLe {ι : Type} (Ω : Period g) (k : ℕ) (φ : ι → E g → ℂ) (b : ℝ) : Prop :=
  ∀ (m : ℕ) (i : Fin m → ι) (a : Fin m → HomologyBasisIndex g → ℚ), HasProjectiveHeightLe (fun j => val Ω k (φ (i j)) (a j)) b

def Tors (χ : (HomologyBasisIndex g → ℤ) → ℂ) : Prop := ∃ r : ℕ, 0 < r ∧ ∀ a, χ a ^ r = 1

def CanonicalThetaHeightLE (Ω : Period g) (b : ℝ) : Prop :=
  ∃ (χ : (HomologyBasisIndex g → ℤ) → ℂ) (φ : E g → ℂ), Tors χ ∧ φ ≠ 0 ∧ Theta Ω 1 χ φ ∧ HasThetaValuesHeightLe Ω 1 (fun _ : Unit => φ) b

def shift (k : ℕ) (w : E g) (φ : E g → ℂ) (z : E g) : ℂ := (AppellHumbert₂.fac ((k : ℂ) • 1) w z)⁻¹ * φ (z + w)

def Root {K : Type} [Field K] (ζ : K) : Prop := ζ = 0 ∨ ∃ r : ℕ, 0 < r ∧ ζ ^ r = 1

def LHt : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ι → ℂ) (b : ℝ), HasProjectiveHeightLe x b → 0 ≤ b ∧ (∀ b', b ≤ b' → HasProjectiveHeightLe x b') ∧
  (∀ (c : ℂ) (y : κ → ℂ), (∀ j, ∃ ζ i, Root ζ ∧ y j = c * ζ * x i) → HasProjectiveHeightLe y b) ∧
  (∀ (y : κ → ℂ) (b' : ℝ), HasProjectiveHeightLe y b' → HasProjectiveHeightLe (fun p : ι × κ => x p.1 * y p.2) (b + b')) ∧
  (∀ k : ℕ, HasProjectiveHeightLe (fun s : Fin k → ι => ∏ j, x (s j)) (k * b)) ∧
  (∀ (α : Type) [Fintype α] (s : κ × α → ι), HasProjectiveHeightLe (fun j => ∑ a, x (s (j, a))) (b + Real.log (Fintype.card α))) ∧
  ∀ i j, IsIntegral ℚ (x i / x j) ∧ NumberField.absLogHeight₁ (x i / x j) ≤ b

def TateTelescoping : Prop := ∀ (ι κ α : Type) [Fintype ι] [Fintype κ] [Fintype α] (x : ι → ℂ) (c : κ → ℂ) (M r : ℕ) (b : ℝ), 0 < r → HasProjectiveHeightLe c b →
  (∀ i, ∃ (ζ : α → ℂ) (k : α → κ) (s : α → Fin M → ι), (∀ a, Root (ζ a)) ∧ x i ^ (M + r) = ∑ a, ζ a * c (k a) * ∏ j, x (s a j)) →
  HasProjectiveHeightLe x ((b + Real.log (Fintype.card α)) / r)

def LMachine : Prop := ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (I : Ideal (MvPolynomial (σ ⊕ τ) ℚ)),
  (∀ x : σ → Qbar, {y : τ → Qbar | ∀ f ∈ I, aeval (Sum.elim x y) f = 0}.Finite) →
  ∃ C : ℝ, ∀ (x : σ → Qbar) (y : τ → Qbar), (∀ f ∈ I, aeval (Sum.elim x y) f = 0) → height y ≤ C * height x

def ComplexAutomorphismExtension : Prop := (∀ e e' : Qbar →+* ℂ, ∃ τ : ℂ ≃+* ℂ, ∀ a, τ (e a) = e' a) ∧ (∀ (e : Qbar →+* ℂ) (c : ℂ), IsIntegral ℚ c ↔ ∃ a, e a = c) ∧
  ∀ (e : Qbar →+* ℂ) (c : ℂ), {c' | ∃ τ : ℂ ≃+* ℂ, (∀ a, τ (e a) = e a) ∧ τ c = c'}.Finite → ∃ a, e a = c

def LShift : Prop := ∀ (g k : ℕ) (Ω : Period g), Principal Ω →
  (∀ (v w : E g) φ, shift k v (shift k w φ) = Complex.exp (π * Complex.I * k * (inner ℂ v w).im) • shift k (v + w) φ) ∧
  (∀ φ (a b : HomologyBasisIndex g → ℚ), ∃ ζ, ζ ≠ 0 ∧ Root ζ ∧ val Ω k (shift k (rat Ω a) φ) b = ζ * val Ω k φ (a + b)) ∧
  (∀ χ φ (w : E g), Theta Ω ((k : ℂ) • 1) χ φ → Theta Ω ((k : ℂ) • 1)
    (fun a => χ a * Complex.exp (2 * π * Complex.I * k * (inner ℂ (lat Ω a) w).im)) (shift k w φ)) ∧
  (∀ χ χ' φ φ', 0 < k → Tors χ → Tors χ' → φ ≠ 0 → φ' ≠ 0 → Theta Ω ((k : ℂ) • 1) χ φ → Theta Ω ((k : ℂ) • 1) χ' φ' →
    ∃ a, Theta Ω ((k : ℂ) • 1) χ' (shift k (rat Ω a) φ)) ∧
  DenseRange (rat Ω)

def HeisenbergRepresentationIrreducible : Prop := ∀ (g k : ℕ) (Ω : Period g) χ φ ψ, Principal Ω → 0 < k → (∀ a, χ a ≠ 0) → φ ≠ 0 → Theta Ω ((k : ℂ) • 1) χ φ →
  Theta Ω ((k : ℂ) • 1) χ ψ → ψ ∈ Submodule.span ℂ (Set.range fun a : HomologyBasisIndex g → Fin k => shift k (rat Ω fun i => (a i : ℕ) / k) φ)

def LatticeQuotientAveraging : Prop := ∀ (g N : ℕ) (Ω : Period g) (η : (HomologyBasisIndex g → ℤ) → ℂ) (ψ : E g → ℂ), Principal Ω → 0 < N → Tors η → Differentiable ℂ ψ →
  (∀ a, shift 1 (lat Ω (N • a)) ψ = η a • ψ) → ∃ (χ : (HomologyBasisIndex g → Fin N) → (HomologyBasisIndex g → ℤ) → ℂ) (ζ : (HomologyBasisIndex g → Fin N) → (HomologyBasisIndex g → Fin N) → ℂ),
    (∀ m, Tors (χ m) ∧ (∀ a, Root (ζ m a)) ∧ Theta Ω 1 (χ m) (∑ a, ζ m a • shift 1 (lat Ω fun i => (a i : ℕ)) ψ)) ∧
    ∑ m, ∑ a, ζ m a • shift 1 (lat Ω fun i => (a i : ℕ)) ψ = ((N : ℂ) ^ (2 * g)) • ψ

def ThetaHeightWellDefinedNonneg : Prop := ∀ (g : ℕ) (Ω : Period g) (b : ℝ), Principal Ω → CanonicalThetaHeightLE Ω b →
  0 ≤ b ∧ ∀ χ φ, Tors χ → Theta Ω 1 χ φ → HasThetaValuesHeightLe Ω 1 (fun _ : Unit => φ) b

def OrderFourThetaNullHeightBound : Prop := ∀ (g : ℕ) (Ω : Period g) χ φ (b : ℝ), Principal Ω → (∀ a, χ a ^ 2 = 1) → φ ≠ 0 → Theta Ω 1 χ φ →
  HasProjectiveHeightLe (fun a : HomologyBasisIndex g → Fin 4 => val Ω 1 φ fun i => (a i : ℕ) / 4) b → CanonicalThetaHeightLE Ω (2 * b + 2 * g)

def cst (τ : SiegelFamily.sym g) (a : HomologyBasisIndex g → ℚ) : ℂ := ∑' ν : Fin g → ℤ,
  Complex.exp (π * Complex.I * ∑ i, ∑ j, ((ν i : ℂ) + a (.inl i)) * τ.1 i j * ((ν j : ℂ) + a (.inl j)) +
    2 * π * Complex.I * ∑ i, ((ν i : ℂ) + a (.inl i)) * a (.inr i))

def LSeries : Prop := ∀ (g : ℕ) (Ω : Period g) (T : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ) (τ : SiegelFamily.sym g) (b : ℝ), Principal Ω → IsUnit T →
  SiegelFamily.HasPeriod (SiegelFamily.chg Ω T) τ → HasProjectiveHeightLe (fun a : HomologyBasisIndex g → Fin 4 => cst τ fun i => (a i : ℕ) / 4) b → CanonicalThetaHeightLE Ω (2 * b + 2 * g)

def Sym (F : Frame g n d) (y : E g) : Prop := ∃ γ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, ∀ w, Same (F.θ (y - w)) (γ *ᵥ F.θ (y + w))

def chi (F : Frame g n d) (y : E g) (a : HomologyBasisIndex g → ℤ) : ℂ := F.χ a * Complex.exp (2 * π * Complex.I * d * (inner ℂ (lat F.Ω a) y).im)

def SymmetricTranslateExistence : Prop := ∀ (g n d : ℕ) (F : Frame g n d), 0 < d → n + 1 = d ^ g → (∃ y, Sym F y) ∧ ∀ y, Sym F y →
  (∀ y', Sym F y' → ∃ a, (2 * d) • (y - y') = lat F.Ω a) ∧ ∀ a, Tors (chi F (y + rat F.Ω a))

def Moved (F F' : Frame g n d) (y : E g) (γ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Prop :=
  (∀ w, ∃ w', Same (γ *ᵥ F.θ w) (F'.θ w')) ∧ Same (γ *ᵥ F.θ y) (F'.θ 0)

def LMoved : Prop := ∀ (g n d : ℕ) (F F' : Frame g n d) y γ, 0 < d → IsUnit γ → Moved F F' y γ →
  ∃ (L : E g ≃ₗᵢ[ℂ] E g) (f : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ), IsUnit f ∧ (∀ a, L (F.Ω a) = F'.Ω (intMat ℝ f *ᵥ a)) ∧
    ∀ w, Same (γ *ᵥ F.θ (y + w)) (F'.θ (L w))

def IsHeis (F : Frame g n d) (a : HomologyBasisIndex g → ℤ) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Prop :=
  U ^ d = 1 ∧ ∀ w, Same (F.θ (w + rat F.Ω fun i => a i / d)) (U *ᵥ F.θ w)

def LTrace : Prop := ∀ (g n d : ℕ) (F : Frame g n d), 0 < d → n + 1 = d ^ g →
  (∀ (a : HomologyBasisIndex g → ℤ) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ), (∀ w, Same (F.θ (w + rat F.Ω fun i => a i / d)) (U *ᵥ F.θ w)) → ∃ c : ℂ, U ^ d = c • 1) ∧
  ∀ a a' U U', IsHeis F a U → IsHeis F a' U' → ((∃ s, a - a' = d • s) → ∃ ζ : ℂ, ζ ^ d = 1 ∧ U' = ζ • U) ∧
    ((¬ ∃ s, a - a' = d • s) → (U ^ (d - 1) * U').trace = 0)

def LSmall : Prop := ∀ g d M : ℕ, ∃ C : ℝ, ∀ (n : ℕ) (F : Frame g n d) (y : E g) (P : Fin (n + 1) → ℂ)
  (Γ γ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (b : ℝ), 0 < d → n + 1 = d ^ g → Tors (chi F y) → Same P (F.θ y) → CanonicalThetaHeightLE F.Ω b → γ * Γ = 1 →
  (∀ j, ∃ (ζ : Fin M → ℂ) (a : Fin M → HomologyBasisIndex g → ℤ) (U : Fin M → _), (∀ k, Root (ζ k) ∧ IsHeis F (a k) (U k)) ∧
    Γᵀ j = ∑ k, ζ k • U k *ᵥ P) → ∀ a, HasProjectiveHeightLe (γ *ᵥ F.θ (y + rat F.Ω a)) (C * (b + 1))

def LBasis : Prop := ∀ r s : ℕ, ∃ M : ℕ, ∀ (p : ℕ) v (S : Finset (Fin r → Qbar)) (Γ₀ : Matrix (Fin r) (Fin r) Qbar), IsPrimeOver p v → S.card ≤ s →
  (∀ P ∈ S, ∀ i, v (P i) ≤ 1) → (∀ σ σ', IsFrob v p σ → IsFrob v p σ' → ∀ P ∈ S, σ ∘ P ∈ S ∧ σ ∘ P = σ' ∘ P) →
  (∀ j, Γ₀ᵀ j ∈ S) → v Γ₀.det = 1 → ∃ Γ : Matrix (Fin r) (Fin r) Qbar, v Γ.det = 1 ∧ (∀ σ, IsFrob v p σ → Γ.map σ = Γ) ∧
    ∀ j, ∃ (ζ : Fin M → Qbar) (P : Fin M → Fin r → Qbar), (∀ k, Root (ζ k) ∧ P k ∈ S) ∧ Γᵀ j = ∑ k, ζ k • P k

section
variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Family ℓ g} (Φ : Frames X d)

def Conj : Prop := ∀ (τ : ℂ ≃+* ℂ), ∀ p ∈ SiegelFamily.graph Φ, (τ ∘ p.1, fun i => τ ∘ p.2 i) ∈ SiegelFamily.graph Φ

def Sep : Prop := ∀ p v (x : Fin X.m → Qbar) (e : Qbar →+* ℂ) (z : Pts X) w P P' (N : ℕ) (a : HomologyBasisIndex g → ℤ), IsPrimeOver p v → z.1 = e ∘ x →
  (∀ i, v (x i) ≤ 1) → ¬ p ∣ N → Same (e ∘ P) ((Φ.fr z).θ w) → Same (e ∘ P') ((Φ.fr z).θ (w + rat (Φ.fr z).Ω fun i => a i / N)) →
  HaveSameReduction v P P' → ∃ s, a = N • s

def Lin : Prop := ∀ (O : ValuationSubring Qbar) (x : Fin X.m → Qbar) (e : Qbar →+* ℂ) (z : Pts X) (a : HomologyBasisIndex g → ℤ), z.1 = e ∘ x → (∀ i, x i ∈ O) →
  ∃ U : Matrix (Fin (X.n + 1)) (Fin (X.n + 1)) O, IsUnit U ∧
    ∀ w, Same ((Φ.fr z).θ (w + rat (Φ.fr z).Ω fun i => a i / d)) (U.map (e.comp O.subtype) *ᵥ (Φ.fr z).θ w)

structure Slices where
  s : ℕ
  J : Fin s → Ideal (MvPolynomial (Fin X.m) ℚ)
  unique (k) (z z' : Pts X) : (∀ f ∈ J k, aeval z.1 f = 0) → (∀ f ∈ J k, aeval z'.1 f = 0) → (Φ.fr z).Equal (Φ.fr z') → z = z'
  move (S : Type) [CommRing S] [IsDomain S] [ValuationRing S] (h : S →+* ℂ) (x : Fin X.m → S) (z : Pts X) (y) (P : Fin (X.n + 1) → S)
    (γ : Matrix (Fin (X.n + 1)) (Fin (X.n + 1)) S) : Function.Injective h → z.1 = h ∘ x → (∃ i, IsUnit (P i)) → Same (h ∘ P) ((Φ.fr z).θ y) → IsUnit γ →
    ∃ (x' : Fin X.m → S) (z' : Pts X) (k : _), z'.1 = h ∘ x' ∧ (∀ f ∈ J k, aeval z'.1 f = 0) ∧ Moved (Φ.fr z) (Φ.fr z') y (γ.map h)

def Act : Prop := (∀ (τ : ℂ ≃+* ℂ) (z z' : Pts X), z'.1 = τ ∘ z.1 → ∃ t : E g → E g, (∀ w, Same (τ ∘ (Φ.fr z).θ w) ((Φ.fr z').θ (t w))) ∧
    (∀ v w, ∃ a, t (v + w) = t v + t w + lat (Φ.fr z').Ω a) ∧ (∀ w', ∃ w a, t w = w' + lat (Φ.fr z').Ω a) ∧ ∀ y, Sym (Φ.fr z) y → Sym (Φ.fr z') (t y)) ∧
  ∀ (x : Fin X.m → Qbar) (e : Qbar →+* ℂ) (z : Pts X) y a, z.1 = e ∘ x → (y = 0 ∨ Sym (Φ.fr z) y) →
    ∃ P : Fin (X.n + 1) → Qbar, Same (e ∘ P) ((Φ.fr z).θ (y + rat (Φ.fr z).Ω a))

structure At (p : ℕ) (v : AbsoluteValue Qbar ℝ) (x : Fin X.m → Qbar) (e : Qbar →+* ℂ) (z : Pts X) : Prop where
  prime : IsPrimeOver p v
  coprime : ¬ p ∣ 2 * d
  eq : z.1 = e ∘ x
  integral (i) : v (x i) ≤ 1
  fixed (σ) : IsFrob v p σ → σ ∘ x = x

def Fix : Prop := ∀ p v x e z, At (d := d) p v x e z → ∃ (y : E g) (P : Fin (X.n + 1) → Qbar), Tors (chi (Φ.fr z) y) ∧ Same (e ∘ P) ((Φ.fr z).θ y) ∧
  (∃ i, P i = 1) ∧ (∀ i, v (P i) ≤ 1) ∧ ∀ σ, IsFrob v p σ → σ ∘ P = P

def Rigid : Prop := ∃ M : ℕ, ∀ p v x e z (P : Fin (X.n + 1) → Qbar), At (d := d) p v x e z → (∃ i, P i = 1) → (∀ i, v (P i) ≤ 1) →
  (∀ σ, IsFrob v p σ → σ ∘ P = P) → ∃ Γ : Matrix (Fin (X.n + 1)) (Fin (X.n + 1)) Qbar, (∀ i j, v (Γ i j) ≤ 1) ∧ v Γ.det = 1 ∧
    (∀ σ, IsFrob v p σ → Γ.map σ = Γ) ∧ ∀ j, ∃ (ζ : Fin M → ℂ) (a : Fin M → HomologyBasisIndex g → ℤ) (U : Fin M → _),
      (∀ k, Root (ζ k) ∧ IsHeis (Φ.fr z) (a k) (U k)) ∧ (Γ.map e)ᵀ j = ∑ k, ζ k • U k *ᵥ (e ∘ P)

def Base (T : Slices Φ) : Prop := ∃ C : ℝ, ∀ (x : Fin X.m → Qbar) (e : Qbar →+* ℂ) (z : Pts X) k (b : ℝ), z.1 = e ∘ x →
  (∀ f ∈ T.J k, aeval z.1 f = 0) → (∀ a, HasProjectiveHeightLe ((Φ.fr z).θ (rat (Φ.fr z).Ω a)) b) → height x ≤ C * (b + 1)

variable (X) in
def IsIso (x x' : Fin X.m → Qbar) (e : Qbar →+* ℂ) (u : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) : Prop :=
  ∃ u', u' * u = 1 ∧ X.IsHomAt X x x' e 1 u ∧ X.IsHomAt X x' x e 1 u'

def FrameChangeEquivariance : Prop := ∀ (x x' : Fin X.m → Qbar) (e : Qbar →+* ℂ) (z z' : Pts X) y (P : Fin (X.n + 1) → Qbar)
  (γ : Matrix (Fin (X.n + 1)) (Fin (X.n + 1)) Qbar), z.1 = e ∘ x → z'.1 = e ∘ x' → Same (e ∘ P) ((Φ.fr z).θ y) → IsUnit γ →
  Moved (Φ.fr z) (Φ.fr z') y (γ.map e) → ∃ u, IsIso X x x' e u ∧
    ∀ σ : GalQ, σ ∘ x = x → σ ∘ x' = x' → σ ∘ P = P → γ.map σ = γ → X.gal σ x' * u = u * X.gal σ x

variable (X d) in
def Improve : Prop := ∃ C : ℝ, ∀ p v (x : Fin X.m → Qbar) (e : Qbar →+* ℂ) (b : ℝ), IsPrimeOver p v → ¬ p ∣ 2 * d → X.IsPointOfBase x → (∀ i, v (x i) ≤ 1) →
  (∀ σ, IsFrob v p σ → σ ∘ x = x) → CanonicalThetaHeightLE (X.period (e ∘ x)) b → ∃ x' u, X.IsPointOfBase x' ∧ (∀ i, v (x' i) ≤ 1) ∧ IsIso X x x' e u ∧
    (∀ σ, IsFrob v p σ → σ ∘ x' = x' ∧ X.gal σ x' * u = u * X.gal σ x) ∧ height x' ≤ C * (b + 1)

end

def AllF (p : ∀ {ℓ : ℕ} [Fact ℓ.Prime] {g d : ℕ} {X : Family ℓ g}, Frames X d → Prop) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (g d : ℕ) (X : Family ℓ g) (Φ : Frames X d), p Φ

def ActionOfConjugation : Prop := AllF fun Φ => Conj Φ → Act Φ
def FixOfActionOfSeparation : Prop := AllF fun Φ => Act Φ → Sep Φ → Fix Φ
def LRigid : Prop := AllF fun Φ => Act Φ → Lin Φ → Rigid Φ
def MotiveRealizingExtensionOfEquations : Prop := AllF fun Φ => Equations Φ → ∀ T : Slices Φ, Base Φ T
def EquivarianceOfAction : Prop := AllF fun {_ _ _ _ X} Φ => Basic' X → Act Φ → FrameChangeEquivariance Φ
def LImprove : Prop := AllF fun {_ _ _ d X} Φ => ∀ T : Slices Φ, Base Φ T → Fix Φ → Rigid Φ → FrameChangeEquivariance Φ → Improve d X

def LLiftMove : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (g p : ℕ) (P : Polynomial ℤ) (j : Polynomial ℝ) (X : Family ℓ g) (D : DeligneModule g p P j) v e x f x' u,
  Basic' X → (∀ y y' c w e e', X.IsPointOfBase y → X.IsPointOfBase y' → X.IsHomAt X y y' e c w → X.IsHomAt X y y' e' c w) → X.IsLift D v e x f → X.IsPointOfBase x' →
  (∀ i, v (x' i) ≤ 1) → IsIso X x x' e u → (∀ σ, IsFrob v p σ → σ ∘ x' = x' ∧ X.gal σ x' * u = u * X.gal σ x) → ∃ f', X.IsLift D v e x' f'

def SiegelFamilyConjugation : Prop := SiegelFamily.AllL fun Φ => Conj Φ
def SiegelFamilySeparation : Prop := SiegelFamily.AllL fun Φ => Sep Φ
def SiegelFamilyLinearity : Prop := SiegelFamily.AllL fun Φ => Lin Φ
def SSlices : Prop := SiegelFamily.AllL fun Φ => Nonempty (Slices Φ)

def HImprove : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ) (W : VersalFamily.Witness ℓ d) (g : ℕ), 2 ≤ d → Basic' (W.family g) →
  Improve d (W.family g)

theorem improve_of (f : SiegelFamily.SFrames) (q : SiegelFamily.SEquations) (s₁ : SiegelFamilyConjugation) (s₂ : SiegelFamilySeparation) (s₃ : SiegelFamilyLinearity) (s₄ : SSlices) (l₁ : ActionOfConjugation) (l₂ : FixOfActionOfSeparation)
    (l₃ : LRigid) (l₄ : MotiveRealizingExtensionOfEquations) (l₅ : EquivarianceOfAction) (l₆ : LImprove) : HImprove := by
  intro ℓ _ d W g hd B
  obtain ⟨Φ, ⟨L⟩⟩ := f ℓ g d _ _ _ (W.D g) hd W.sign
  have V := W.versal g
  obtain ⟨T⟩ := s₄ ℓ g d _ _ _ _ Φ V L
  have a := l₁ _ _ _ _ Φ (s₁ ℓ g d _ _ _ _ Φ V L)
  have b := l₄ _ _ _ _ Φ (q ℓ g d _ _ _ _ Φ V L).some T
  have n := s₃ ℓ g d _ _ _ _ Φ V L
  have e := l₅ _ _ _ _ Φ B a
  exact l₆ _ _ _ _ Φ T b (l₂ _ _ _ _ Φ a (s₂ ℓ g d _ _ _ _ Φ V L)) (l₃ _ _ _ _ Φ a n) e

def SmallHeightCanonicalLiftOfTheta : Prop := ∀ (W : VersalFamily.Witness 2 3) (g : ℕ), Basic' (W.family g) →
  (∀ y y' c w e e', (W.family g).IsPointOfBase y → (W.family g).IsPointOfBase y' → (W.family g).IsHomAt (W.family g) y y' e c w →
    (W.family g).IsHomAt (W.family g) y y' e' c w) →
  ∃ C : ℝ, ∀ (p : ℕ) (P : Polynomial ℤ) (j : Polynomial ℝ) (D : DeligneModule g p P j) v e x f T τ (b : ℝ), IsPrimeOver p v →
    (W.family g).p₀ ≤ p → (W.family g).IsLift D v e x f → IsUnit T → SiegelFamily.HasPeriod (SiegelFamily.chg ((W.family g).period (e ∘ x)) T) τ →
    HasProjectiveHeightLe (fun a : HomologyBasisIndex g → Fin 4 => cst τ fun i => (a i : ℕ) / 4) b → ∃ x' f', (W.family g).IsLift D v e x' f' ∧ height x' ≤ C * (2 * b + 2 * g + 1)

theorem lift_of (i : HImprove) (s : LSeries) (m : LLiftMove) : SmallHeightCanonicalLiftOfTheta := by
  intro W g B R
  obtain ⟨C, h⟩ := i 2 3 W g (by norm_num) B
  refine ⟨C, fun p P j D v e x f T τ b hv hp hx hT hτ hb => ?_⟩
  have on : (W.family g).IsPointOfBase (e ∘ x) := fun f hf => by
    have := congrArg e (hx.on f hf)
    rw [map_zero] at this
    rw [← this]
    exact (DFunLike.congr_fun (MvPolynomial.comp_aeval x e.toRatAlgHom) f).symm
  have hp' : ¬ p ∣ 2 * 3 := fun h => by
    have : p = 6 := le_antisymm (Nat.le_of_dvd (by norm_num) h) hp
    exact absurd (this ▸ hv.prime) (by norm_num)
  obtain ⟨x', u, h₁, h₂, h₃, h₄, h₅⟩ := h p v x e _ hv hp' hx.on hx.integral (fun σ => hx.fixed) (s g _ T τ b (B.principal on) hT hτ hb)
  obtain ⟨f', hf⟩ := m 2 g p P j _ D v e x f x' u B R hx h₁ h₂ h₃ h₄
  exact ⟨x', f', hf, h₅⟩

end AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
