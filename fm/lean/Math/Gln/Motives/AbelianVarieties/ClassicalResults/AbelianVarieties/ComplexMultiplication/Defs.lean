import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.ComplexMultiplication
open CategoryTheory AlgebraicGeometry MonObj Matrix Polynomial
open ShtukaTheory.Abelian (Same HaveSameReduction Ordinary HomologyBasisIndex Qbar GalQ intMat Family IsPrimeOver IsFrob DeligneModule)
open MainClauses.AbelianCuspForms (AbelianScheme IsBaseChange LieData)
open VersalFamily (AV Fibre Unif Univ Witness sp toAbelianScheme E)

abbrev Mx (g : ℕ) (R : Type) := Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) R

abbrev Sep (P : ℤ[X]) : Prop := (P.map (Int.castRingHom ℚ)).Separable

def AKernel : Prop := ∀ (g r N : ℕ) (c c' : Fin r → Mx g ℤ), 0 < N → ∃ M : ℕ, 0 < M ∧ N ∣ M ∧ ∀ G : Mx g ℤ,
  (∀ i, ∃ w, G * c i - c' i * G = M • w) → ∃ u w : Mx g ℤ, u = G + N • w ∧ ∀ i, u * c i = c' i * u

def ACentre : Prop := ∀ (g : ℕ) (F : Mx g ℤ) (P : ℤ[X]), Sep P → aeval F P = 0 → ∃ (r : ℕ) (c : Fin r → Mx g ℤ), (∀ i, c i * F = F * c i) ∧
  ∀ (k : Type) [Field k] [CharZero k] (t : Mx g k), (∀ i, t * intMat k (c i) = intMat k (c i) * t) → t ∈ Algebra.adjoin k {intMat k F}

def ATrace : Prop := ∀ (g : ℕ) (F : Mx g ℤ) (P : ℤ[X]) (k : Type) [Field k] [CharZero k] (t : Mx g k), Sep P → aeval F P = 0 →
  t ∈ Algebra.adjoin k {intMat k F} → (∀ i : ℕ, ∃ q : ℚ, (intMat k F ^ i * t).trace = q) →
  ∃ a ∈ Algebra.adjoin ℚ {intMat ℚ F}, t = a.map ((↑) : ℚ → k)

def AIdeal : Prop := ∀ (g p N : ℕ) (F V u : Mx g ℤ) (θ : Mx g ℚ), 0 < p → 0 < N → F * V = p • (1 : Mx g ℤ) → IsUnit θ →
  (∃ w, N • θ = intMat ℚ w) → (∃ w, N • θ⁻¹ = intMat ℚ w) → u.det ≠ 0 → IsCoprime u.det N → θ⁻¹ * intMat ℚ u ∈ Algebra.adjoin ℚ {intMat ℚ F} →
  ∃ I I' : Submodule ℤ (Mx g ℚ), (∀ a ∈ I, a ∈ Algebra.adjoin ℚ {intMat ℚ F} ∧ ∃ w, θ * a = intMat ℚ w) ∧
    (∀ a ∈ I', a ∈ Algebra.adjoin ℚ {intMat ℚ F} ∧ ∃ w, a * θ⁻¹ = intMat ℚ w) ∧
    I * I' = (Algebra.adjoin ℤ {intMat ℚ F, p • (intMat ℚ F)⁻¹}).toSubmodule

def CMTypeOfTangentCharpoly : Prop := ∀ (g : ℕ) (P : ℤ[X]) (j : ℝ[X]) (L L' : E g →ₗ[ℂ] E g) (τ : ℂ →+* ℂ), Sep P → aeval L P = 0 → aeval L' P = 0 →
  L'.charpoly = L.charpoly.map τ → (∀ z : ℂ, aeval z P = 0 → aeval z j = Complex.I → aeval (τ z) j = Complex.I) →
  aeval L (j.map (algebraMap ℝ ℂ)) = Complex.I • 1 → aeval L' (j.map (algebraMap ℝ ℂ)) = Complex.I • 1

abbrev Tor (g : ℕ) := HomologyBasisIndex g → AddCircle (1 : ℚ)

def cls {g : ℕ} (a : HomologyBasisIndex g → ℚ) : Tor g := fun i => (a i : AddCircle (1 : ℚ))

def act {g : ℕ} (c : Mx g ℤ) (t : Tor g) : Tor g := fun i => ∑ k, c i k • t k

def AUnimodular : Prop := ∀ (g p n : ℕ) (F V F' V' ψ ψ' U : Mx g ℤ) (κ : Tor g ≃+ Tor g), p.Prime → 0 < n → F * V = p • (1 : Mx g ℤ) →
  IsCoprime (F + V).det p → ψᵀ = -ψ → IsUnit ψ → IsUnit ψ' → Fᵀ * ψ = ψ * V → Uᵀ * ψ' * U = (n ^ 2 * p) • ψ → U * F = F' * U → U * V = V' * U →
  (∀ t, κ (act V t) = act V' (κ t)) → (∀ (t) (m k : ℕ), ¬ p ∣ m → m • act (V ^ k) t = 0 → act U t = n • κ t) →
  ∃ f : Mx g ℤ, IsUnit f ∧ U = n • (f * F) ∧ ∀ (t) (m k : ℕ), ¬ p ∣ m → m • act (V ^ k) t = 0 → κ t = act (f * F) t

def ADense : Prop := ∀ (H : Subgroup GalQ) (σ : GalQ) (n : ℕ), IsOpen (H : Set GalQ) →
  ∃ r w τ, IsPrimeOver r w ∧ n ≤ r ∧ IsFrob w r τ ∧ σ⁻¹ * τ ∈ H

section
variable {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} (X : Family ℓ g)

def Induces (z z' : Fin X.m → ℂ) (c : Mx g ℤ) (L : E g →ₗ[ℂ] E g) : Prop := ∀ a, L (X.period z a) = X.period z' (intMat ℝ c *ᵥ a)

def IsMove (x : Fin X.m → Qbar) (e : Qbar →+* ℂ) (σ : GalQ) (S : Mx g ℤ_[ℓ]) : Prop := X.gal σ x * X.betti x e = X.betti (σ ∘ x) e * S

def Transport : Prop := ∀ (x) (e : Qbar →+* ℂ) (σ : GalQ) (S) (M : ℕ), X.IsPointOfBase x → IsMove X x e σ S → 0 < M →
  ∃ (G : Mx g ℤ) (τ : ℂ →+* ℂ), IsCoprime G.det M ∧ (∀ a, τ (e a) = e (σ a)) ∧ ∀ c L, Induces X (e ∘ x) (e ∘ x) c L →
    ∃ c' L', Induces X (e ∘ σ ∘ x) (e ∘ σ ∘ x) c' L' ∧ S * intMat ℤ_[ℓ] c = intMat ℤ_[ℓ] c' * S ∧ (∃ w, G * c - c' * G = M • w) ∧
      L'.charpoly = L.charpoly.map τ

def FrobTrace : Prop := ∀ (r k : ℕ) (w) (τ : GalQ) (x) (e : Qbar →+* ℂ) (S) (u : Mx g ℤ) (L), IsPrimeOver r w → r ≠ ℓ → X.IsPointOfBase x → (∀ i, w (x i) ≤ 1) →
  IsFrob w (r ^ k) τ → IsMove X x e τ S → Induces X (e ∘ τ ∘ x) (e ∘ x) u L → ∃ t : ℤ, (intMat ℤ_[ℓ] u * S).trace = t

def point (z : Fin X.m → ℂ) (a : HomologyBasisIndex g → ℚ) : Fin (X.n + 1) → ℂ := X.theta z (X.period z fun i => a i)

def Carries (τ : ℂ →+* ℂ) (z : Fin X.m → ℂ) (κ : Tor g ≃+ Tor g) : Prop :=
  ∀ a b, κ (cls a) = cls b → Same (τ ∘ point X z a) (point X (τ ∘ z) b)

def Conj : Prop := ∀ (z) (τ : ℂ →+* ℂ), X.IsPointOfBase z → ∃ κ, Carries X τ z κ ∧ ∀ c L, Induces X z z c L →
  ∃ c' L', Induces X (τ ∘ z) (τ ∘ z) c' L' ∧ (∀ t, κ (act c t) = act c' (κ t)) ∧ L'.charpoly = L.charpoly.map τ

def Vanishes (e : Qbar →+* ℂ) (w : AbsoluteValue Qbar ℝ) (y : Fin X.m → Qbar) (a : HomologyBasisIndex g → ℚ) : Prop :=
  ∃ P Q : Fin (X.n + 1) → Qbar, Same (e ∘ P) (point X (e ∘ y) a) ∧ Same (e ∘ Q) (point X (e ∘ y) 0) ∧ HaveSameReduction w P Q

def FrobRed : Prop := ∀ (r k : ℕ) (w) (σ : GalQ) (x) (e : Qbar →+* ℂ) (S) (τ : ℂ →+* ℂ) (κ) (u : Mx g ℤ) (L) (n : ℕ), IsPrimeOver r w → r ≠ ℓ → X.IsPointOfBase x →
  (∀ i, w (x i) ≤ 1) → IsFrob w (r ^ k) σ → IsMove X x e σ S → (∀ a, τ (e a) = e (σ a)) → Carries X τ (e ∘ x) κ → Induces X (e ∘ x) (e ∘ σ ∘ x) u L →
  intMat ℤ_[ℓ] u = n • S → ∀ a b, κ (cls a) = cls b → Vanishes X e w (σ ∘ x) (intMat ℚ u *ᵥ a - n • b)

def EtaleKernel : Prop := ∀ (r w y) (e : Qbar →+* ℂ) (V : Mx g ℤ) (L) (δ : Qbar) (a), IsPrimeOver r w → X.IsPointOfBase y → (∀ i, w (y i) ≤ 1) →
  Induces X (e ∘ y) (e ∘ y) V L → LinearMap.det L = e δ → w δ = 1 → act V (cls a) = 0 → Vanishes X e w y a → cls a = 0

variable {p : ℕ} {P : ℤ[X]} {j : ℝ[X]}

structure IsCM (D : DeligneModule g p P j) (e : Qbar →+* ℂ) (x : Fin X.m → Qbar) (f : Mx g ℤ) : Prop where
  on : X.IsPointOfBase x
  unit : IsUnit f
  similar : X.IsSimilar D x e 1 (intMat ℝ f)

def Conjugate (D : DeligneModule g p P j) (e : Qbar →+* ℂ) (x : Fin X.m → Qbar) (f : Mx g ℤ) : Prop :=
  ∀ σ : GalQ, (∀ a : Qbar, aeval a P = 0 → σ a = a) →
    ∃ (θ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℚ) (c : ℝ) (I I' : Submodule ℤ (Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℚ)) (s : ℚ_[ℓ][X]),
      IsUnit θ ∧ X.IsSimilar D (σ ∘ x) e c (θ.map (↑)) ∧
      (∀ a ∈ I, a ∈ Algebra.adjoin ℚ {intMat ℚ D.F} ∧ ∃ u, θ * a = intMat ℚ u) ∧
      (∀ a ∈ I', a ∈ Algebra.adjoin ℚ {intMat ℚ D.F} ∧ ∃ u, a * θ⁻¹ = intMat ℚ u) ∧
      I * I' = (Algebra.adjoin ℤ {intMat ℚ D.F, p • (intMat ℚ D.F)⁻¹}).toSubmodule ∧
      (X.gal σ x * X.betti x e * intMat ℤ_[ℓ] f).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) =
        (X.betti (σ ∘ x) e).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) * θ.map ((↑) : ℚ → ℚ_[ℓ]) * aeval (intMat ℚ_[ℓ] D.F) s

variable {X} in
theorem isLift_of {D : DeligneModule g p P j} {v e x f} (h : IsCM X D e x f) (c : Conjugate X D e x f) (int : ∀ i, v (x i) ≤ 1)
    (fr : ∀ σ : GalQ, IsFrob v p σ → σ ∘ x = x ∧ X.gal σ x * X.betti x e * intMat ℤ_[ℓ] f = X.betti x e * intMat ℤ_[ℓ] (f * D.F)) :
    X.IsLift D v e x f := ⟨h.on, h.unit, h.similar, int, fun k => (fr _ k).1, fun k => (fr _ k).2, c⟩
end

def Keeps (P : ℤ[X]) (j : ℝ[X]) (e : Qbar →+* ℂ) (σ : GalQ) : Prop :=
  ∀ a : Qbar, aeval a P = 0 → aeval (e a) j = Complex.I → aeval (e (σ a)) j = Complex.I

variable (ℓ : ℕ) [Fact ℓ.Prime]

def FIsogeny : Prop := ∀ (g p : ℕ) (X : Family ℓ g) P j (D : DeligneModule g p P j) e x f σ S (N : ℕ), Basic' X → Transport X → Sep P →
  IsCM X D e x f → Keeps P j e σ → IsMove X x e σ S → 0 < N → ∃ (u : Mx g ℤ) (s : ℚ_[ℓ][X]), u.det ≠ 0 ∧ IsCoprime u.det N ∧
    (∀ a, X.period (e ∘ σ ∘ x) (intMat ℝ u *ᵥ aeval (intMat ℝ D.F) j *ᵥ a) = Complex.I • X.period (e ∘ σ ∘ x) (intMat ℝ u *ᵥ a)) ∧
    (S * intMat ℤ_[ℓ] f).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) = intMat ℚ_[ℓ] u * aeval (intMat ℚ_[ℓ] D.F) s

def FFrobenius : Prop := ∀ (X : ∀ g, Family ℓ g) (g p : ℕ) P j (D : DeligneModule g p P j) e x f (r k : ℕ) w τ S, 0 < g → Basic' (X g) → Pairing' X →
  Transport (X g) → FrobTrace (X g) → Sep P → IsCM (X g) D e x f → Keeps P j e τ → IsMove (X g) x e τ S → IsPrimeOver r w → r ≠ ℓ →
  (∀ i, w (x i) ≤ 1) → IsFrob w (r ^ k) τ → ∃ θ : Mx g ℚ, IsUnit θ ∧ (X g).IsSimilar D (τ ∘ x) e (r ^ k) (θ.map (↑)) ∧
    (S * intMat ℤ_[ℓ] f).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) = θ.map ((↑) : ℚ → ℚ_[ℓ])

def OpenSubgroupActsThroughFrobeniusLift : Prop := ∀ (g p : ℕ) (X : Family ℓ g) P j (D : DeligneModule g p P j) e x f, Basic' X → Transport X → Sep P → IsCM X D e x f →
  ∃ H : Subgroup GalQ, IsOpen (H : Set GalQ) ∧ ∀ ρ ∈ H, ρ ∘ x = x ∧ (∀ a : Qbar, aeval a P = 0 → ρ a = a) ∧ ∃ s : ℚ_[ℓ][X],
    (X.gal ρ x * X.betti x e * intMat ℤ_[ℓ] f).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) =
      (X.betti x e * intMat ℤ_[ℓ] f).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) * aeval (intMat ℚ_[ℓ] D.F) s

def FConjugate : Prop := ∀ (X : ∀ g, Family ℓ g) (g p : ℕ) P j (D : DeligneModule g p P j) e x f, 0 < g → 0 < p → Basic' (X g) → Pairing' X →
  Transport (X g) → FrobTrace (X g) → Sep P → IsCM (X g) D e x f → Conjugate (X g) D e x f

def FTransport : Prop := ∀ (g : ℕ) (X : Family ℓ g), Basic' X →
  (∀ (x) (e : Qbar →+* ℂ) (σ : GalQ) (S) (τ : ℂ →+* ℂ) (κ) (c c' : Mx g ℤ), X.IsPointOfBase x → IsMove X x e σ S → (∀ a, τ (e a) = e (σ a)) →
    Carries X τ (e ∘ x) κ → (∀ t, κ (act c t) = act c' (κ t)) → S * intMat ℤ_[ℓ] c = intMat ℤ_[ℓ] c' * S) ∧
  (∀ z τ κ κ', X.IsPointOfBase z → Carries X τ z κ → Carries X τ z κ' → κ = κ') ∧ (Conj X → Transport X)

def FrobLift {g : ℕ} (X : Family ℓ g) : Prop := ∀ (p : ℕ) P j (D : DeligneModule g p P j) v e x f (σ : GalQ) (τ : ℂ →+* ℂ) κ, IsPrimeOver p v → p ≠ ℓ →
  Ordinary p P → (∀ a : Qbar, aeval a P = 0 → (aeval (e a) j = Complex.I ↔ v a < 1)) → IsCM X D e x f → (∀ i, v (x i) ≤ 1) → IsFrob v p σ →
  (∀ a, τ (e a) = e (σ a)) → Carries X τ (e ∘ x) κ → ∃ f', IsCM X D e (σ ∘ x) f' ∧
    X.gal σ x * X.betti x e * intMat ℤ_[ℓ] f = X.betti (σ ∘ x) e * intMat ℤ_[ℓ] (f' * D.F) ∧
    ∀ (t) (m : ℕ), ¬ p ∣ m → m • t = 0 → κ (act f t) = act (f' * D.F) t

def OrdinaryFrobeniusFactorisation : Prop := ∀ (X : ∀ g, Family ℓ g) (g : ℕ), 0 < g → Basic' (X g) → Pairing' X → Conj (X g) → FrobTrace (X g) → FrobRed (X g) →
  EtaleKernel (X g) → FrobLift ℓ (X g)

def LieAnalyticAlgebraicTangentSpace : Prop := ∀ (g : ℕ) (B : AV ℂ) (u : Unif B g) (Φ : B.X ⟶ B.X) (L : E g →ₗ[ℂ] E g) (𝔇 : LieData B.X (Fin g → ℂ)) (D : Matrix (Fin g) (Fin g) ℂ),
  SmoothOfRelativeDimension g B.X.hom → IsMonHom Φ → (∀ w, u.e (.ofAdd (L w)) = u.e (.ofAdd w) ≫ Φ) → 𝔇.Induces Φ (toLin' D) → D.charpoly = L.charpoly

def LConjHom : Prop := ∀ (g : ℕ) (R k k' : Type) [CommRing R] [Field k] [Field k'] (𝒳 : AbelianScheme R) (φ : R →+* k) (φ' : R →+* k') (τ : k →+* k')
  (F : Fibre 𝒳 φ) (F' : Fibre 𝒳 φ'), φ' = τ.comp φ → SmoothOfRelativeDimension g F.B.X.hom →
  ∃ (m : F.B.Pt →* F'.B.Pt) (𝔇 : LieData F.B.X (Fin g → k)) (𝔇' : LieData F'.B.X (Fin g → k')), Function.Injective m ∧
    (∀ y, F'.pt (m y) = sp τ ≫ F.pt y) ∧ ∀ Φ : F.B.X ⟶ F.B.X, IsMonHom Φ → ∃ (Φ' : F'.B.X ⟶ F'.B.X) (D : Matrix (Fin g) (Fin g) k),
      IsMonHom Φ' ∧ (∀ y, m (y ≫ Φ) = m y ≫ Φ') ∧ 𝔇.Induces Φ (toLin' D) ∧ 𝔇'.Induces Φ' (toLin' (D.map τ))

def RelativeFrobeniusMorphism : Prop := ∀ (p n : ℕ) [Fact p.Prime] (R k : Type) [CommRing R] [Field k] [CharP k p] (𝒳 : AbelianScheme R) (ψ ψ' : R →+* k)
  (F : Fibre 𝒳 ψ) (F' : Fibre 𝒳 ψ'), ψ' = (iterateFrobenius k p n).comp ψ →
  ∃ π : F.B.X ⟶ F'.B.X, IsMonHom π ∧ ∀ y : F.B.Pt, F'.pt (y ≫ π) = sp (iterateFrobenius k p n) ≫ F.pt y

structure Model {R O : Type} [CommRing R] [CommRing O] (𝒳 : AbelianScheme R) (φ : R →+* O) where
  A : AbelianScheme O
  pr : A.X.left ⟶ 𝒳.X.left
  isBase : IsBaseChange φ 𝒳.X A.X pr

section
variable {R O k : Type} [CommRing R] [CommRing O] [Field k] {𝒳 : AbelianScheme R} {φ φ' : R →+* O} {ψ ψ' : R →+* k}

def Model.IsProj (M : Model 𝒳 φ) (h : O →+* k) (F : Fibre 𝒳 ψ) (q : F.B.X.left ⟶ M.A.X.left) : Prop :=
  q ≫ M.pr = F.pr ∧ q ≫ M.A.X.hom = F.B.X.hom ≫ sp h

def Lifts {M : Model 𝒳 φ} {M' : Model 𝒳 φ'} (Ψ : M.A.X ⟶ M'.A.X) (h : O →+* k) {F : Fibre 𝒳 ψ} {F' : Fibre 𝒳 ψ'} (Φ : F.B.X ⟶ F'.B.X) : Prop :=
  ∃ q q', M.IsProj h F q ∧ M'.IsProj h F' q' ∧ Φ.left ≫ q' = q ≫ Ψ.left
end

def LModel : Prop := ∀ (R O : Type) [CommRing R] [CommRing O] (𝒳 : AbelianScheme R) (φ φ' : R →+* O), Nonempty (Model 𝒳 φ) ∧
  ∀ (M : Model 𝒳 φ) (M' : Model 𝒳 φ'),
    (∀ (k : Type) [Field k] (h : O →+* k) (ψ : R →+* k) (F : Fibre 𝒳 ψ), ψ = h.comp φ →
      (∃! q, M.IsProj h F q) ∧ ∀ q, M.IsProj h F q → IsBaseChange h M.A.X F.B.X q) ∧
    ∀ Ψ : M.A.X ⟶ M'.A.X, IsMonHom Ψ →
      (∀ (k : Type) [Field k] (h : O →+* k) (ψ ψ' : R →+* k) (F : Fibre 𝒳 ψ) (F' : Fibre 𝒳 ψ'), ψ = h.comp φ → ψ' = h.comp φ' →
        ∃ Φ : F.B.X ⟶ F'.B.X, IsMonHom Φ ∧ Lifts Ψ h Φ) ∧
      (∀ y : Spec (.of O) ⟶ 𝒳.X.left, y ≫ 𝒳.X.hom = sp φ → ∃ y' : Spec (.of O) ⟶ 𝒳.X.left, y' ≫ 𝒳.X.hom = sp φ' ∧
        ∀ (k : Type) [Field k] (h : O →+* k) (ψ ψ' : R →+* k) (F : Fibre 𝒳 ψ) (F' : Fibre 𝒳 ψ') (Φ : F.B.X ⟶ F'.B.X) (z : F.B.Pt),
          Lifts Ψ h Φ → F.pt z = sp h ≫ y → F'.pt (z ≫ Φ) = sp h ≫ y') ∧
      ∀ (O₁ : Type) [CommRing O₁] (i : O →+* O₁) (χ χ' : R →+* O₁) (N : Model 𝒳 χ) (N' : Model 𝒳 χ'), χ = i.comp φ → χ' = i.comp φ' →
        ∃ Ψ₁ : N.A.X ⟶ N'.A.X, IsMonHom Ψ₁ ∧ ∀ (k : Type) [Field k] (h : O₁ →+* k) (ψ ψ' : R →+* k) (F : Fibre 𝒳 ψ) (F' : Fibre 𝒳 ψ')
          (Φ : F.B.X ⟶ F'.B.X), Lifts Ψ (h.comp i) Φ → Lifts Ψ₁ h Φ

def LDescend : Prop := ∀ (g d : ℕ) (U : Univ g d) (χ χ' : U.R →+* Qbar) (e : Qbar →+* ℂ) (F : Fibre (toAbelianScheme U.𝒜) (e.comp χ)) (F' : Fibre (toAbelianScheme U.𝒜) (e.comp χ'))
  (Φ : F.B.X ⟶ F'.B.X), IsMonHom Φ → ∃ (K : IntermediateField ℚ Qbar) (φ φ' : U.R →+* K) (M : Model (toAbelianScheme U.𝒜) φ) (M' : Model (toAbelianScheme U.𝒜) φ')
    (Ψ : M.A.X ⟶ M'.A.X), FiniteDimensional ℚ K ∧ χ = (algebraMap K Qbar).comp φ ∧ χ' = (algebraMap K Qbar).comp φ' ∧ IsMonHom Ψ ∧
      Lifts Ψ (e.comp (algebraMap K Qbar)) Φ

def LReduce : Prop := ∀ (g d : ℕ) (U : Univ g d) (O : ValuationSubring Qbar) (φ φ' : U.R →+* O) (χ χ' : U.R →+* Qbar) (e : Qbar →+* ℂ)
  (F : Fibre (toAbelianScheme U.𝒜) (e.comp χ)) (F' : Fibre (toAbelianScheme U.𝒜) (e.comp χ')) (Φ : F.B.X ⟶ F'.B.X) (M : Model (toAbelianScheme U.𝒜) φ) (M' : Model (toAbelianScheme U.𝒜) φ'),
  χ = O.subtype.comp φ → χ' = O.subtype.comp φ' → IsMonHom Φ → ∃ Ψ : M.A.X ⟶ M'.A.X, IsMonHom Ψ ∧ Lifts Ψ (e.comp O.subtype) Φ

def VersalFamilyInputs : Prop := VersalFamily.LCoords ∧ VersalFamily.AbelianSchemeFibreProperties ∧ VersalFamily.LOn ∧ VersalFamily.HomomorphismMatrix ℓ ∧ VersalFamily.LSpecial ℓ ∧ VersalFamily.LVal ∧ VersalFamily.MeetIffSameReduction ∧ VersalFamily.LLinear ∧ VersalFamily.ChowLatticeMapIsHomomorphism ∧ VersalFamily.EmbeddingsDifferByEndomorphism

def ComplexMultiplicationConjugate : Prop := ∀ (d : ℕ) (W : Witness ℓ d) (g : ℕ), Conj (W.family g)

def HFrobRed : Prop := ∀ (d : ℕ) (W : Witness ℓ d) (g : ℕ), Basic' (W.family g) → FrobRed (W.family g)

def HEtale : Prop := ∀ (d : ℕ) (W : Witness ℓ d) (g : ℕ), EtaleKernel (W.family g)

def HTrace : Prop := ∀ (d : ℕ) (W : Witness ℓ d) (g : ℕ), Basic' (W.family g) → FrobTrace (W.family g)

def HConjugate : Prop := ∀ (d : ℕ) (W : Witness ℓ d) (g p : ℕ) P j (D : DeligneModule g p P j) e x f, 0 < g → 0 < p → Basic' (W.family g) →
  Sep P → IsCM (W.family g) D e x f → Conjugate (W.family g) D e x f

def HFrobLift : Prop := ∀ (d : ℕ) (W : Witness ℓ d) (g : ℕ), 0 < g → Basic' (W.family g) → FrobLift ℓ (W.family g)

theorem hConjugate_of (h₀ : FTransport ℓ) (h₁ : FConjugate ℓ) (h₂ : ComplexMultiplicationConjugate ℓ) (h₃ : HTrace ℓ) (h₄ : VersalFamily.HPairing ℓ) : HConjugate ℓ :=
  fun d W g p P j D e x f hg hp B => h₁ W.family g p P j D e x f hg hp B (h₄ d W) ((h₀ g _ B).2.2 (h₂ d W g)) (h₃ d W g B)

theorem hFrobLift_of (h₁ : OrdinaryFrobeniusFactorisation ℓ) (h₂ : ComplexMultiplicationConjugate ℓ) (h₃ : HTrace ℓ) (h₄ : VersalFamily.HPairing ℓ) (h₅ : HFrobRed ℓ) (h₆ : HEtale ℓ) : HFrobLift ℓ :=
  fun d W g hg B => h₁ W.family g hg B (h₄ d W) (h₂ d W g) (h₃ d W g B) (h₅ d W g B) (h₆ d W g)

end AbelianMotives.ClassicalResults₂.ComplexMultiplication
