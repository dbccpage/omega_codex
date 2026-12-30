import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMapsAndIsogenies
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
section

open ChangeOfWeight Filter CategoryTheory MvPolynomial Matrix
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace UnipotentCohomologyStatements
abbrev Subs (ρ b : ℕ) : Type := {I : Finset (Fin ρ) // I.card = b}
section loc
variable {p : ℕ} [Fact p.Prime] {G T X : Type} [Group G] [CommRing T] [AddCommGroup X] [Module T X] {ρ b : ℕ}
def columnMinor₂ (z : Fin b → Fin ρ → ℤ_[p]) (I : Subs ρ b) : ℤ_[p] := (Matrix.of fun j i => z j (I.1.orderEmbOfFin I.2 i)).det
def alternatingFormOfCoeffs (a : ℤ_[p] →+* T) (f : Subs ρ b → X) (z : Fin b → Fin ρ → ℤ_[p]) : X := ∑ I, a (columnMinor₂ z I) • f I
def prefixProduct {b : ℕ} (γ : Fin b → G) (i : Fin (b + 1)) : G := ((List.ofFn γ).take i).prod
def antisymmetrise (w : (Fin (b + 1) → G) → X) (γ : Fin b → G) : X :=
  ∑ τ : Equiv.Perm (Fin b), ((Equiv.Perm.sign τ : ℤˣ) : ℤ) • w (prefixProduct fun j => γ (τ j))
def IsRationalLattice (Y : G → Fin ρ → ℚ_[p]) : Prop := ∃ (e : Multiplicative (Fin ρ → ℚ) ≃* G) (B : Matrix (Fin ρ) (Fin ρ) ℚ_[p]),
  IsUnit B.det ∧ ∀ x, Y (e (Multiplicative.ofAdd x)) = B *ᵥ fun i => (x i : ℚ_[p])
def HasIntegralCoordinates (x : Fin ρ → ℚ_[p]) : Prop := ∀ i, ‖x i‖ ≤ 1
def Invt (Y : G → Fin ρ → ℚ_[p]) {n : ℕ} (w : (Fin n → G) → X) : Prop := ∀ u, HasIntegralCoordinates (Y u) → ∀ g, w (fun i => u * g i) = w g
def Cobd (Y : G → Fin ρ → ℚ_[p]) : ∀ b : ℕ, ((Fin (b + 1) → G) → X) → Prop
  | 0, w => w = 0
  | b + 1, w => ∃ g : (Fin (b + 1) → G) → X, Invt Y g ∧ IntegralDuality.alternatingFaceSum (b + 1) g = w
def Char (a : ℤ_[p] →+* T) (Y : G → Fin ρ → ℚ_[p]) (w : (Fin (b + 1) → G) → X) (f : Subs ρ b → X) : Prop :=
  ∀ (γ : Fin b → G) (z : Fin b → Fin ρ → ℤ_[p]), (∀ j i, Y (γ j) i = z j i) → antisymmetrise w γ = alternatingFormOfCoeffs a f z
end loc
def AllL (Φ : ∀ (p : ℕ) [Fact p.Prime] (G T X : Type) [Group G] [CommRing T] [AddCommGroup X] [Module T X] (ρ : ℕ),
    (ℤ_[p] →+* T) → (G → Fin ρ → ℚ_[p]) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G T X : Type) [Group G] [CommRing T] [AddCommGroup X] [Module T X] (ρ : ℕ) (a : ℤ_[p] →+* T)
    (Y : G → Fin ρ → ℚ_[p]) (k : ℕ), IsRationalLattice Y → (∀ v : X, (p : T) ^ k • v = 0) → Φ p G T X ρ a Y

structure UnipotentGroupData (p : ℕ) [Fact p.Prime] (Γ Γ' 𝔓 𝒢 σ σ' : Type) [Group Γ] [Group Γ'] [Group 𝔓] [Group 𝒢] (ρ : ℕ) : Type where
  π : Γ →* Γ'
  s : Γ' →* Γ
  Q : HeckeMonoidDatum Γ 𝔓 σ
  P : HeckeMonoidDatum Γ' 𝒢 σ'
  pr : 𝔓 →* 𝒢
  sc : 𝒢 →* 𝔓
  y : Multiplicative (Fin ρ → ℚ_[p]) →* 𝔓
  Ad : 𝒢 →* Matrix (Fin ρ) (Fin ρ) ℚ_[p]
  un : UnipotentRadicalData p π s Q P pr sc y Ad
  sec : ∀ g, π (s g) = g
structure LevelFunctorData (A R Γ' : Type) [CommRing A] [CommRing R] [Group Γ'] : Type 1 where
  F : ModuleCat.{0} A ⥤ Rep.{0} R Γ'
  add : F.Additive
  sR : A →+* R
  smul : ∀ (M : Type) [AddCommGroup M] [Module A M] (a : A) v, fm F (a • LinearMap.id : M →ₗ[A] M) v = sR a • v
def functorDataAtLevel {A Γ' : Type} [CommRing A] [Group Γ'] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ' U R) (n : ℕ) :
    LevelFunctorData A (R n) Γ' := ⟨𝒳.F n, 𝒳.add n, 𝒳.s n, 𝒳.smul n⟩
section glob
variable {p : ℕ} [Fact p.Prime] {A R Γ Γ' 𝔓 𝒢 σ σ' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing R] [Group Γ] [Group Γ'] [Group 𝔓]
  [Group 𝒢] {ρ : ℕ} (d : UnipotentGroupData p Γ Γ' 𝔓 𝒢 σ σ' ρ) (𝓕 : LevelFunctorData A R Γ')
def UnipotentGroupData.AdjointCoordinates₂ (h : 𝒢) (γ : d.π.ker) : Fin ρ → ℚ_[p] := d.Ad h⁻¹ *ᵥ Multiplicative.toAdd (Function.invFun d.y (d.Q.ι γ))
theorem UnipotentGroupData.scK {k : 𝒢} (hk : k ∈ d.P.K) : d.sc k ∈ d.Q.K := by
  have := (d.un.lev 0 k).2 ⟨fun i => by simp, hk⟩
  simpa using this
variable (p) in
def LevelFunctorData.az : ℤ_[p] →+* R := 𝓕.sR.comp (algebraMap ℤ_[p] A)
abbrev LevelFunctorData.V (M : Type) [AddCommGroup M] [Module A M] : Type := (𝓕.F.obj (ModuleCat.of A M)).V
variable (N : FiniteCoefficientModule A d.Q.Δ)
abbrev inflatedInducedRep : Rep.{0} (MvPolynomial σ R) Γ := indRep d.Q (𝓕.F ⋙ Rep.resFunctor d.π) N
abbrev kernelCohomologyInduced (b : ℕ) : Rep.{0} (MvPolynomial σ R) Γ' := uH d.π d.s (inflatedInducedRep d 𝓕 N) b
def evalAtSection {b : ℕ} (c : (uC d.π (inflatedInducedRep d 𝓕 N)).X b) (h : 𝒢) (g : Fin (b + 1) → d.π.ker) : 𝓕.V N.X := (c.1 g).1 (d.sc h)
def coef (b : ℕ) (h : 𝒢) (x : (kernelCohomologyInduced d 𝓕 N b).V) : Subs ρ b → 𝓕.V N.X := Classical.epsilon fun f =>
  ∃ c : LinearMap.ker ((uC d.π (inflatedInducedRep d 𝓕 N)).d b), Submodule.Quotient.mk c = x ∧ Char (𝓕.az p) (d.AdjointCoordinates₂ h) (evalAtSection d 𝓕 N c.1 h) f
def IsLevelEquivariant {b : ℕ} (f : 𝒢 → Subs ρ b → 𝓕.V N.X) : Prop := ∀ h k (hk : k ∈ d.P.K) (z z' : Fin b → Fin ρ → ℤ_[p]),
  (∀ j, (fun i => (z j i : ℚ_[p])) = d.Ad k *ᵥ fun i => (z' j i : ℚ_[p])) →
  alternatingFormOfCoeffs (𝓕.az p) (f h) z = fm 𝓕.F (N.act ⟨d.sc k, d.Q.le _ (d.scK hk)⟩) (alternatingFormOfCoeffs (𝓕.az p) (f (h * k)) z')
def Good (k : ℕ) : Prop := (∀ x (hx : x ∈ d.Q.K), d.pr x = 1 → ∀ v, N.act ⟨x, d.Q.le x hx⟩ v = v) ∧ ∀ v : N.X, (p : A) ^ k • v = 0
end glob
def ForallUnipotentModuleDegree (Φ : ∀ (p : ℕ) [Fact p.Prime] (A Γ Γ' 𝔓 𝒢 σ σ' : Type) [CommRing A] [Algebra ℤ_[p] A] [Group Γ] [Group Γ'] [Group 𝔓]
    [Group 𝒢] (ρ : ℕ) (d : UnipotentGroupData p Γ Γ' 𝔓 𝒢 σ σ' ρ), FiniteCoefficientModule A d.Q.Δ → ℕ → ℕ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A Γ Γ' 𝔓 𝒢 σ σ' : Type) [CommRing A] [Algebra ℤ_[p] A] [Group Γ] [Group Γ'] [Group 𝔓]
    [Group 𝒢] (ρ : ℕ) (d : UnipotentGroupData p Γ Γ' 𝔓 𝒢 σ σ' ρ) (N : FiniteCoefficientModule A d.Q.Δ) (k b : ℕ), Good d N k → Φ p A Γ Γ' 𝔓 𝒢 σ σ' ρ d N k b
def ForallUnipotentFunctorAction (Φ : ∀ (p : ℕ) [Fact p.Prime] (A R Γ Γ' 𝔓 𝒢 σ : Type) [CommRing A] [Algebra ℤ_[p] A] [CommRing R] [Group Γ] [Group Γ']
    [Group 𝔓] [Group 𝒢] (ρ : ℕ) (d : UnipotentGroupData p Γ Γ' 𝔓 𝒢 σ σ ρ), LevelFunctorData A R Γ' → Finset (Fin ρ) → (d.P.Δ →* ℤ_[p]ˣ) →
    ∀ N : FiniteCoefficientModule A d.Q.Δ, (d.P.Δ →* Module.End A N.X) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A R Γ Γ' 𝔓 𝒢 σ : Type) [CommRing A] [Algebra ℤ_[p] A] [CommRing R] [Group Γ] [Group Γ'] [Group 𝔓]
    [Group 𝒢] (ρ : ℕ) (d : UnipotentGroupData p Γ Γ' 𝔓 𝒢 σ σ ρ) (𝓕 : LevelFunctorData A R Γ') (I₀ : Finset (Fin ρ)) (φ : d.Q.Δ →* d.P.Δ)
    (χ : d.P.Δ →* ℤ_[p]ˣ) (N : FiniteCoefficientModule A d.Q.Δ) (act : d.P.Δ →* Module.End A N.X) (k : ℕ), Unip p d.Q d.P d.pr d.sc d.Ad I₀ φ χ →
    Good d N k → (∀ δ, N.act δ = act (φ δ)) → Φ p A R Γ Γ' 𝔓 𝒢 σ ρ d 𝓕 I₀ χ N act

namespace T
def AntisymmetrizationKillsCoboundaries : Prop := AllL fun p _ G T X _ _ _ _ ρ a Y => ∀ (b : ℕ) (w : (Fin (b + 1) → G) → X), Cobd Y b w → Char a Y w 0
def AlternatingCoefficientsUnique : Prop := AllL fun p _ G T X _ _ _ _ ρ a Y => ∀ (b : ℕ), (∀ (f : Subs ρ b → X), (∀ z, alternatingFormOfCoeffs a f z = 0) → f = 0) ∧
  ∀ (z : Fin b → Fin ρ → ℤ_[p]) (m : ℕ), ∃ (γ : Fin b → G) (z' : Fin b → Fin ρ → ℤ_[p]), (∀ j i, Y (γ j) i = z' j i) ∧
    (∀ j i, (p : ℤ_[p]) ^ m ∣ z' j i - z j i) ∧ ∀ f : Subs ρ b → X, alternatingFormOfCoeffs a f z' = alternatingFormOfCoeffs a f z
def ShapiroLatticeCohomology : Prop := AllL fun p _ G T X _ _ _ _ ρ a Y => ∀ (b : ℕ),
  (∀ w : (Fin (b + 1) → G) → X, Invt Y w → IntegralDuality.alternatingFaceSum (b + 1) w = 0 → (∃ f, Char a Y w f) ∧ (Char a Y w 0 → Cobd Y b w)) ∧
  ∀ f : Subs ρ b → X, ∃ w : (Fin (b + 1) → G) → X, Invt Y w ∧ IntegralDuality.alternatingFaceSum (b + 1) w = 0 ∧ Char a Y w f
def LatticeIndexFormula : Prop := ∀ (p : ℕ) [Fact p.Prime] (J : Type) [Fintype J] [DecidableEq J] (D : Matrix J J ℤ_[p]) (χ : ℤ_[p]ˣ) (v : ℕ),
  (χ : ℤ_[p]) * D.det = (p : ℤ_[p]) ^ v → Nat.card ((J → ℤ_[p]) ⧸ LinearMap.range D.mulVecLin) = p ^ v
def CoresL : Prop := AllL fun p _ G T X _ _ _ _ ρ a Y => ∀ (I₀ : Finset (Fin ρ)) (D D' : Matrix (Fin ρ) (Fin ρ) ℚ_[p]) (χ : ℤ_[p]ˣ)
  (v : ℕ) (S : Finset G) (w : (Fin (I₀.card + 1) → G) → X) (f g : Subs ρ I₀.card → X), D * D' = 1 →
  (∀ i k, ¬ (i ∈ I₀ ↔ k ∈ I₀) → D i k = 0) → (∀ i ∈ I₀, ∀ k, ‖D i k‖ ≤ 1) → (∀ i ∉ I₀, ∀ k, ‖D' i k‖ ≤ 1) →
  ((χ : ℤ_[p]) : ℚ_[p]) * (D.submatrix ((↑) : I₀ → Fin ρ) (↑)).det = (p : ℚ_[p]) ^ v → (∀ u ∈ S, HasIntegralCoordinates (Y u)) →
  (∀ x, HasIntegralCoordinates (Y x) → ∃! u, u ∈ S ∧ HasIntegralCoordinates (D' *ᵥ Y (u⁻¹ * x))) → Invt (fun x => D' *ᵥ Y x) w → IntegralDuality.alternatingFaceSum _ w = 0 →
  Char a (fun x => D' *ᵥ Y x) w f → Char a Y (fun x => ∑ u ∈ S, w fun i => u⁻¹ * x i) g → g ⟨I₀, rfl⟩ = a χ • f ⟨I₀, rfl⟩
def CoSpec : Prop := ForallUnipotentModuleDegree fun p _ A Γ Γ' 𝔓 𝒢 σ σ' _ _ _ _ _ _ ρ d N k b => ∀ (R : Type) [CommRing R] (𝓕 : LevelFunctorData A R Γ'),
  (∀ h, IsRationalLattice (d.AdjointCoordinates₂ h)) ∧ (∀ v : 𝓕.V N.X, (p : R) ^ k • v = 0) ∧
  (∀ (c : (uC d.π (inflatedInducedRep d 𝓕 N)).X b) h, Invt (d.AdjointCoordinates₂ h) (evalAtSection d 𝓕 N c h)) ∧
  (∀ (c : LinearMap.ker ((uC d.π (inflatedInducedRep d 𝓕 N)).d b)) h f,
    Char (𝓕.az p) (d.AdjointCoordinates₂ h) (evalAtSection d 𝓕 N c.1 h) f ↔ coef d 𝓕 N b h (Submodule.Quotient.mk c) = f) ∧
  (∀ h x x', coef d 𝓕 N b h (x + x') = coef d 𝓕 N b h x + coef d 𝓕 N b h x') ∧
  (∀ h (r : R) x, coef d 𝓕 N b h ((C r : MvPolynomial σ R) • x) = r • coef d 𝓕 N b h x) ∧
  ∀ x, IsLevelEquivariant d 𝓕 N fun h => coef d 𝓕 N b h x
def CoBij : Prop := ForallUnipotentModuleDegree fun p _ A Γ Γ' 𝔓 𝒢 σ σ' _ _ _ _ _ _ ρ d N k b => ∀ (R : Type) [CommRing R] (𝓕 : LevelFunctorData A R Γ'),
  (∀ x, (∀ h, coef d 𝓕 N b h x = 0) → x = 0) ∧ ∀ f, IsLevelEquivariant d 𝓕 N f → ∃ x, ∀ h, coef d 𝓕 N b h x = f h
def CoNat : Prop := ForallUnipotentModuleDegree fun p _ A Γ Γ' 𝔓 𝒢 σ σ' _ _ _ _ _ _ ρ d N k b => ∀ (R : Type) [CommRing R] (𝓕 : LevelFunctorData A R Γ'),
  (∀ g h x I, coef d 𝓕 N b h ((kernelCohomologyInduced d 𝓕 N b).ρ g x) I = (𝓕.F.obj (ModuleCat.of A N.X)).ρ g (coef d 𝓕 N b (d.P.ι g⁻¹ * h) x I)) ∧
  ∀ (N' : FiniteCoefficientModule A d.Q.Δ) (k' : ℕ) (u : FiniteCoefficientModule.Hom N N'), Good d N' k' → ∀ h x I,
    coef d 𝓕 N' b h ((kernelCohomologyMap d.π d.s (indMap d.Q (𝓕.F ⋙ Rep.resFunctor d.π) u) b).hom x) I = fm 𝓕.F u.1 (coef d 𝓕 N b h x I)
def HeckeOnMainCoefficient : Prop := ForallUnipotentFunctorAction fun p _ A R Γ Γ' 𝔓 𝒢 σ _ _ _ _ _ _ _ ρ d 𝓕 I₀ χ N act => ∀ (a : σ) h x,
    coef d 𝓕 N I₀.card h ((X a : MvPolynomial σ R) • x) ⟨I₀, rfl⟩ =
      ∑ δ ∈ d.P.rep a, 𝓕.az p (χ δ) • fm 𝓕.F (act δ) (coef d 𝓕 N I₀.card (h * δ) x ⟨I₀, rfl⟩)
def CoEig : Prop := ForallUnipotentModuleDegree fun p _ A Γ Γ' 𝔓 𝒢 σ σ' _ _ _ _ _ _ ρ d N k b => ∀ (R : Type) [CommRing R] (𝓕 : LevelFunctorData A R Γ')
  (g : Γ') (c : R) (e : A) (ζ : Fin ρ → ℤ_[p]ˣ) (hg : d.P.ι g ∈ d.P.K), (∀ x, Commute (d.P.ι g) x) →
  (∀ v : 𝓕.V N.X, c • (𝓕.F.obj (ModuleCat.of A N.X)).ρ g v = v) → (∀ v, N.act ⟨_, d.Q.le _ (d.scK hg)⟩ v = e • v) →
  (∀ i l, ‖(d.Ad (d.P.ι g) - Matrix.diagonal fun i => ((ζ i : ℤ_[p]) : ℚ_[p])) i l‖ ≤ ‖(p : ℚ_[p])‖ ^ k) → ∀ h x I,
    c • coef d 𝓕 N b h ((kernelCohomologyInduced d 𝓕 N b).ρ g x) I =
      𝓕.sR (e * algebraMap ℤ_[p] A ((∏ i ∈ I.1, ζ i)⁻¹ : ℤ_[p]ˣ)) • coef d 𝓕 N b h x I
def UnipotentCohomologyInduced₂ : Prop := ForallUnipotentModuleDegree fun p _ A Γ Γ' 𝔓 𝒢 σ σ' _ _ _ _ _ _ ρ d N k b => ∃ N' : FiniteCoefficientModule A d.P.bare.Δ,
  (∀ a : A, (∀ v : N.X, a • v = 0) → ∀ v : N'.X, a • v = 0) ∧ ∀ (R : Type) [CommRing R] (𝓕 : LevelFunctorData A R Γ'),
    ∃ β : (kernelCohomologyInduced d 𝓕 N b).V ≃+ (indRep d.P.bare 𝓕.F N').V, ∀ g x, β ((kernelCohomologyInduced d 𝓕 N b).ρ g x) = (indRep d.P.bare 𝓕.F N').ρ g (β x)
def MainCoefficientSurjection : Prop := ForallUnipotentFunctorAction fun p _ A R Γ Γ' 𝔓 𝒢 σ _ _ _ _ _ _ _ ρ d 𝓕 I₀ χ N act =>
  ∀ act' : d.P.Δ →* Module.End A N.X, (∀ δ, act' δ = characterToAlgebra A χ δ • act δ) →
  ∃ u : kernelCohomologyInduced d 𝓕 N I₀.card ⟶ indRep d.P 𝓕.F { X := N.X, fin := N.fin, act := act' }, Function.Surjective u.hom ∧
    ∀ x h, (u.hom x).1 h = coef d 𝓕 N I₀.card h x ⟨I₀, rfl⟩
def Trans : Prop := ∀ (T T' Γ Y : Type) [CommRing T] [CommRing T'] [Group Γ] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (N : Rep.{0} T Γ)
  (N' : Rep.{0} T' Γ) (β : N.V ≃+ N'.V), (∀ g x, β (N.ρ g x) = N'.ρ g (β x)) → ∀ j, Nonempty (ComplexCohomology (cyC 𝒜 ℬ N) j ≃ ComplexCohomology (cyC 𝒜 ℬ N') j)
def FiniteModuleFiniteness : Prop := Classicality.T.ForallTowerSetting fun A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ => ∀ D, FinAll 𝒳 P 𝒜 ℬ D → ∀ (N : FiniteCoefficientModule A P.bare.Δ) (m : ℕ),
  (∀ a ∈ 𝒳.I ^ m, ∀ v : N.X, a • v = 0) → ∀ j, (∃ c : ℕ, ∀ᶠ n in (U : Filter ℕ),
    Finite (ComplexCohomology (cyC 𝒜 ℬ (indRep P.bare (𝒳.F n) N)) j) ∧ Nat.card (ComplexCohomology (cyC 𝒜 ℬ (indRep P.bare (𝒳.F n) N)) j) ≤ c) ∧
    (D < j → ∀ᶠ n in (U : Filter ℕ), Subsingleton (ComplexCohomology (cyC 𝒜 ℬ (indRep P.bare (𝒳.F n) N)) j))
def CentralElementActsTrivially : Prop := ∀ (T Γ Y : Type) [CommRing T] [Group Γ] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (N : Rep.{0} T Γ) (γ : Γ) (c : T)
  (Φ : Polynomial T), (∀ g, Commute γ g) → (∀ z : Y, γ • z = z) → Polynomial.aeval (c • N.ρ γ : Module.End T N.V) Φ = 0 →
  ∀ j (x : ComplexCohomology (cyC 𝒜 ℬ N) j), Φ.eval c • x = 0
def TowerSurjectionKernel : Prop := ForallRingSeqUltrafilter fun R _ U => ∀ (Γ Y : Type) [Group Γ] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (𝒩 𝒩' : RepTower R Γ)
  (u : ∀ n i, 𝒩.N n i ⟶ 𝒩'.N n i), (∀ n i, Function.Surjective (u n i).hom) →
  (∀ n i i' (h : i ≤ i') v, (u n i).hom ((𝒩.tr n h).hom v) = (𝒩'.tr n h).hom ((u n i').hom v)) →
  ∃ (𝒦 : RepTower R Γ) (ι : ∀ n i, 𝒦.N n i ⟶ 𝒩.N n i), (∀ n i, Function.Injective (ι n i).hom) ∧
    (∀ n i v, (u n i).hom ((ι n i).hom v) = 0) ∧ HasStrictShortExact U (𝒦.cy 𝒜 ℬ) (𝒩.cy 𝒜 ℬ) (𝒩'.cy 𝒜 ℬ)
end T
end UnipotentCohomologyStatements
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory MvPolynomial Matrix
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace UnipotentCohomologyBoundedAcyclic
open UnipotentCohomologyStatements
variable {p : ℕ} [Fact p.Prime] {A Γ Γ' 𝔓 𝒢 σ σ' : Type} [CommRing A] [Algebra ℤ_[p] A] [Group Γ] [Group Γ'] [Group 𝔓]
  [Group 𝒢] {ρ : ℕ} (d : UnipotentGroupData p Γ Γ' 𝔓 𝒢 σ σ' ρ)

theorem kill_lvl (h1 : T.CoSpec) (h2 : T.CoBij) (h3 : T.CoEig) (h4 : T.CentralElementActsTrivially) {R Y : Type} [CommRing R] [MulAction Γ' Y]
    (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y) (𝓕 : LevelFunctorData A R Γ') (N : FiniteCoefficientModule A d.Q.Δ) (k b : ℕ) (hN : Good d N k)
    (g : Γ') (c : R) (e : A) (ζ : Fin ρ → ℤ_[p]ˣ) (hg : d.P.ι g ∈ d.P.K) (c1 : ∀ x, Commute g x) (c2 : ∀ x, Commute (d.P.ι g) x)
    (c3 : ∀ z : Y, g • z = z) (c4 : ∀ v : 𝓕.V N.X, c • (𝓕.F.obj (ModuleCat.of A N.X)).ρ g v = v)
    (c5 : ∀ v, N.act ⟨_, d.Q.le _ (d.scK hg)⟩ v = e • v)
    (c6 : ∀ i l, ‖(d.Ad (d.P.ι g) - Matrix.diagonal fun i => ((ζ i : ℤ_[p]) : ℚ_[p])) i l‖ ≤ ‖(p : ℚ_[p])‖ ^ k)
    (K : Rep.{0} (MvPolynomial σ R) Γ') (ι : K ⟶ kernelCohomologyInduced d 𝓕 N b) (hι : Function.Injective ι.hom) (𝒮 : Finset (Finset (Fin ρ)))
    (h𝒮 : ∀ v h (I : Subs ρ b), I.1 ∉ 𝒮 → coef d 𝓕 N b h (ι.hom v) I = 0) (j : ℕ) (x : ComplexCohomology (cyC 𝒜 ℬ K) j) :
    (∏ I ∈ 𝒮, (C c - C (𝓕.sR (e * algebraMap ℤ_[p] A ((∏ i ∈ I, ζ i)⁻¹ : ℤ_[p]ˣ))) : MvPolynomial σ R)) • x = 0 := by
  set E : Finset (Fin ρ) → R := fun I => 𝓕.sR (e * algebraMap ℤ_[p] A ((∏ i ∈ I, ζ i)⁻¹ : ℤ_[p]ˣ)) with hE
  obtain ⟨-, -, -, -, ad, sm, -⟩ := h1 p A Γ Γ' 𝔓 𝒢 σ σ' ρ d N k b hN R 𝓕
  have inj := (h2 p A Γ Γ' 𝔓 𝒢 σ σ' ρ d N k b hN R 𝓕).1
  have eig := h3 p A Γ Γ' 𝔓 𝒢 σ σ' ρ d N k b hN R 𝓕 g c e ζ hg c2 c4 c5 c6
  have key : ∀ (S : Finset (Finset (Fin ρ))) v h (I : Subs ρ b), coef d 𝓕 N b h (ι.hom (Polynomial.aeval
      ((C c : MvPolynomial σ R) • K.ρ g : Module.End _ K.V) (∏ J ∈ S, (Polynomial.X - Polynomial.C (C (E J) : MvPolynomial σ R))) v)) I =
      (∏ J ∈ S, (E I.1 - E J)) • coef d 𝓕 N b h (ι.hom v) I := by
    intro S v h I
    induction S using Finset.induction_on with
    | empty => simp
    | insert J S hJ ih =>
      rw [Finset.prod_insert hJ, Finset.prod_insert hJ, map_mul, Module.End.mul_apply, mul_smul, ← ih]
      generalize Polynomial.aeval ((C c : MvPolynomial σ R) • K.ρ g : Module.End _ K.V)
        (∏ J ∈ S, (Polynomial.X - Polynomial.C (C (E J) : MvPolynomial σ R))) v = w
      have : Polynomial.aeval ((C c : MvPolynomial σ R) • K.ρ g : Module.End _ K.V)
          (Polynomial.X - Polynomial.C (C (E J) : MvPolynomial σ R)) w =
          (C c : MvPolynomial σ R) • K.ρ g w + (C (-E J) : MvPolynomial σ R) • w := by
        simp [sub_eq_add_neg]
      rw [this, map_add, map_smul, map_smul, ad, sm, sm, Rep.hom_comm_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, eig,
        sub_eq_add_neg, add_smul]
  have := h4 _ Γ' Y 𝒜 ℬ K g (C c) (∏ J ∈ 𝒮, (Polynomial.X - Polynomial.C (C (E J) : MvPolynomial σ R))) c1 c3
    (LinearMap.ext fun v => hι (by
      rw [LinearMap.zero_apply, map_zero]
      refine inj _ fun h => funext fun I => ?_
      rw [key]
      by_cases hI : I.1 ∈ 𝒮
      · rw [Finset.prod_eq_zero hI (sub_self _), zero_smul]; rfl
      · rw [h𝒮 v h I hI, smul_zero]; rfl)) j x
  rw [Polynomial.eval_prod] at this
  simpa only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using this

variable {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ' U R)
theorem good_q (M : ProfiniteCoefficientModule A d.Q.Δ) (hs : 𝒳.Sees M) (ht : Triv d.Q d.pr M) (hp : (p : A) ∈ 𝒳.I) (i : ℕ) :
    ∃ k, Good d (M.q i) k ∧ ∀ a ∈ 𝒳.I ^ k, ∀ v : (M.q i).X, a • v = 0 := by
  obtain ⟨k, hk⟩ := hs i
  have h : ∀ a ∈ 𝒳.I ^ k, ∀ v : (M.q i).X, a • v = 0 := fun a ha v => by
    induction v using Submodule.Quotient.induction_on with
    | H v => exact (Submodule.Quotient.mk_eq_zero _).2 (hk a ha v)
  refine ⟨k, ⟨fun x hx e v => ?_, h _ (Ideal.pow_mem_pow hp k)⟩, h⟩
  induction v using Submodule.Quotient.induction_on with
  | H v => exact congrArg Submodule.Quotient.mk (ht x hx e v)

theorem bdd_top (h1 : T.UnipotentCohomologyInduced₂) (h2 : T.Trans) (h3 : T.FiniteModuleFiniteness) {Y : Type} [MulAction Γ' Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y) (D : ℕ)
    (hF : FinAll 𝒳 d.P 𝒜 ℬ D) (M : ProfiniteCoefficientModule A d.Q.Δ) (hs : 𝒳.Sees M) (ht : Triv d.Q d.pr M) (hp : (p : A) ∈ 𝒳.I) (b : ℕ) :
    ((((𝒳.inf d.π).tw d.Q M).uH d.π d.s b).cy 𝒜 ℬ).Bdd U ∧ ((((𝒳.inf d.π).tw d.Q M).uH d.π d.s b).cy 𝒜 ℬ).Top U D := by
  have key : ∀ i, ∃ (N' : FiniteCoefficientModule A d.P.bare.Δ) (m : ℕ), (∀ a ∈ 𝒳.I ^ m, ∀ v : N'.X, a • v = 0) ∧ ∀ n j,
      Nonempty (ComplexCohomology ((((((𝒳.inf d.π).tw d.Q M).uH d.π d.s b).cy 𝒜 ℬ)).X n i) j ≃ ComplexCohomology (cyC 𝒜 ℬ (indRep d.P.bare (𝒳.F n) N')) j) := by
    intro i
    obtain ⟨k, hk, hk'⟩ := good_q d 𝒳 M hs ht hp i
    obtain ⟨N', a1, a2⟩ := h1 p A Γ Γ' 𝔓 𝒢 σ σ' ρ d (M.q i) k b hk
    refine ⟨N', k, fun a ha => a1 a (hk' a ha), fun n j => ?_⟩
    obtain ⟨β, hβ⟩ := a2 (R n) (functorDataAtLevel 𝒳 n)
    exact h2 _ _ Γ' Y 𝒜 ℬ _ _ β hβ j
  refine ⟨fun i j => ?_, fun i j hj => ?_⟩
  · obtain ⟨N', m, a1, a2⟩ := key i
    obtain ⟨c, hc⟩ := (h3 A Γ' 𝒢 σ' Y U R 𝒳 d.P 𝒜 ℬ D hF N' m a1 j).1
    refine ⟨c, hc.mono fun n hn => ?_⟩
    obtain ⟨ε⟩ := a2 n j
    have := hn.1
    exact ⟨Finite.of_equiv _ ε.symm, (Nat.card_congr ε).trans_le hn.2⟩
  · obtain ⟨N', m, a1, a2⟩ := key i
    refine ((h3 A Γ' 𝒢 σ' Y U R 𝒳 d.P 𝒜 ℬ D hF N' m a1 j).2 hj).mono fun n hn => ?_
    obtain ⟨ε⟩ := a2 n j
    exact ε.subsingleton

theorem acyc (h2 : T.CoBij) {Y : Type} [MulAction Γ' Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y)
    (M : ProfiniteCoefficientModule A d.Q.Δ) (hs : 𝒳.Sees M) (ht : Triv d.Q d.pr M) (hp : (p : A) ∈ 𝒳.I) (b : ℕ) (hb : ρ < b) :
    Acyc U ((((𝒳.inf d.π).tw d.Q M).uH d.π d.s b).cy 𝒜 ℬ) := fun i j => Eventually.of_forall fun n => by
  obtain ⟨k, hk, -⟩ := good_q d 𝒳 M hs ht hp i
  have z : ∀ x : (kernelCohomologyInduced d (functorDataAtLevel 𝒳 n) (M.q i) b).V, x = 0 := fun x =>
    (h2 p A Γ Γ' 𝔓 𝒢 σ σ' ρ d (M.q i) k b hk (R n) (functorDataAtLevel 𝒳 n)).1 x fun h => funext fun I => by
      have := Finset.card_le_univ I.1
      rw [I.2, Fintype.card_fin] at this
      omega
  refine ⟨fun x y => ?_⟩
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    induction y using Submodule.Quotient.induction_on with
    | H w => exact congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext (funext fun y => (z _).trans (z _).symm)))
end UnipotentCohomologyBoundedAcyclic
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory MvPolynomial Matrix
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace UnipotentGroupKilling
open UnipotentCohomologyStatements

theorem central_annihilates_tower_cohomology (h1 : T.CoSpec) (h2 : T.CoBij) (h3 : T.CoEig) (h4 : T.CentralElementActsTrivially) {p : ℕ} [Fact p.Prime] {A Γ Γ' 𝔓 𝒢 σ σ' : Type}
    [CommRing A] [Algebra ℤ_[p] A] [Group Γ] [Group Γ'] [Group 𝔓] [Group 𝒢] {ρ : ℕ} (d : UnipotentGroupData p Γ Γ' 𝔓 𝒢 σ σ' ρ)
    {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ' U R) {Y : Type} [MulAction Γ' Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y)
    (M : ProfiniteCoefficientModule A d.Q.Δ) (hs : 𝒳.Sees M) (ht : Triv d.Q d.pr M) (hp : (p : A) ∈ 𝒳.I) (b : ℕ) (γ : ℕ → Γ') c ζ e
    (hC : CentralElementData (Y := Y) p 𝒳 d.P γ c d.Ad ζ) (hS : Scal d.Q U (fun n => d.Q.ι (d.s (γ n))) e M) (j : ℕ) :
    ((((𝒳.inf d.π).tw d.Q M).uH d.π d.s b).cy 𝒜 ℬ).KillsCohomology₂ U j (centralAnnihilatorProduct 𝒳 σ c ζ e (Finset.univ.powersetCard b)) := by
  intro i
  obtain ⟨k, hk, -⟩ := UnipotentCohomologyBoundedAcyclic.good_q d 𝒳 M hs ht hp i
  filter_upwards [hC.lim k, hS i] with n hn hn' x
  have hg := hC.mem n
  have c5 : ∀ v, (M.q i).act ⟨_, d.Q.le _ (d.scK hg)⟩ v = e • v := fun v => by
    induction v using Submodule.Quotient.induction_on with
    | H w =>
      refine (Submodule.Quotient.eq _).2 ?_
      have e1 : d.Q.ι (d.s (γ n)) = d.sc (d.P.ι (γ n)) := d.un.iota_section _
      have h0 : d.Q.ι (d.s (γ n)) ∈ d.Q.Δ := e1 ▸ d.Q.le _ (d.scK hg)
      have e3 : (⟨_, d.Q.le _ (d.scK hg)⟩ : d.Q.Δ) = ⟨d.Q.ι (d.s (γ n)), h0⟩ := Subtype.ext e1.symm
      show M.act _ w - e • w ∈ M.F i
      rw [e3]
      exact hn' h0 w
  have := UnipotentCohomologyBoundedAcyclic.kill_lvl d h1 h2 h3 h4 𝒜 ℬ (functorDataAtLevel 𝒳 n) (M.q i) k b hk (γ n) (c n) e ζ hg (hC.cen n) (hC.commute_inclusion n) (hC.fix n)
    (hC.op n _) c5 hn _ (𝟙 _) (fun _ _ h => h) (Finset.univ.powersetCard b)
    (fun v h I hI => absurd (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, I.2⟩) hI) j x
  simp only [centralAnnihilatorProduct, Finset.prod_apply, cR, PrimeToPFunctor.cA, functorDataAtLevel, Pi.sub_apply, map_mul] at this ⊢
  exact this

theorem uGrp_of (h1 : T.CoSpec) (h2 : T.CoBij) (h3 : T.CoEig) (h4 : T.CentralElementActsTrivially) (h5 : T.UnipotentCohomologyInduced₂) (h6 : T.Trans) (h7 : T.FiniteModuleFiniteness) :
    Classicality.T.UnipotentCohomologyGroups := by
  intro p _ A Γ Γ' 𝔓 𝒢 σ σ' Y Y' _ _ _ _ _ _ _ _ U R _ 𝒳 π s Q P pr sc ρ y Ad 𝒜' ℬ' 𝒜 ℬ D hU hI hF hp M b hs ht
  let d : UnipotentGroupData p Γ Γ' 𝔓 𝒢 σ' σ ρ := ⟨π, s, Q, P, pr, sc, y, Ad, hU, hI.sec⟩
  refine ⟨⟨(UnipotentCohomologyBoundedAcyclic.bdd_top d 𝒳 h5 h6 h7 𝒜 ℬ D hF M hs ht hp b).1, (UnipotentCohomologyBoundedAcyclic.bdd_top d 𝒳 h5 h6 h7 𝒜 ℬ D hF M hs ht hp b).2,
    UnipotentCohomologyBoundedAcyclic.acyc d 𝒳 h2 𝒜 ℬ M hs ht hp b⟩, fun γ c ζ e hC hS j => central_annihilates_tower_cohomology h1 h2 h3 h4 d 𝒳 𝒜 ℬ M hs ht hp b γ c ζ e hC hS j⟩
end UnipotentGroupKilling
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory MvPolynomial Matrix
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace UnipotentTopDegree
open UnipotentCohomologyStatements

theorem twist_quotient_act {p : ℕ} [Fact p.Prime] {A Δ : Type} [CommRing A] [Algebra ℤ_[p] A] [Monoid Δ] (χ : Δ →* ℤ_[p]ˣ) (M : ProfiniteCoefficientModule A Δ)
    (i : ℕ) (δ : Δ) : ((twP (characterToAlgebra A χ) M).q i).act δ = characterToAlgebra A χ δ • (M.q i).act δ := by
  refine LinearMap.ext fun v => ?_
  induction v using Submodule.Quotient.induction_on with
  | H w => rfl

theorem uTop_of (h1 : T.CoSpec) (h2 : T.CoBij) (h3 : T.CoEig) (h4 : T.CentralElementActsTrivially) (h5 : T.UnipotentCohomologyInduced₂) (h6 : T.Trans) (h7 : T.FiniteModuleFiniteness)
    (h8 : T.CoNat) (h9 : T.MainCoefficientSurjection) (h10 : T.TowerSurjectionKernel) (hc : Classicality.T.Calc) (hf : Classicality.T.Coef) : Classicality.T.UnipotentTopCohomology := by
  intro p _ A Γ Γ' 𝔓 𝒢 σ Y _ _ _ _ _ _ _ U R _ 𝒳 π s Q P pr sc ρ y Ad 𝒜 ℬ D I₀ φ χ hU0 hU hsec hF hp M γ c ζ e hs hC hS
  let d : UnipotentGroupData p Γ Γ' 𝔓 𝒢 σ σ ρ := ⟨π, s, Q, P, pr, sc, y, Ad, hU0, hsec⟩
  have ht : Triv Q pr (resP φ M) := fun x hx e1 v => by
    show M.act (φ ⟨x, Q.le x hx⟩) v = v
    have : φ ⟨x, Q.le x hx⟩ = 1 := Subtype.ext ((hU.phi _).trans e1)
    rw [this, map_one]; rfl
  have hs' : 𝒳.Sees (resP φ M) := hs
  have G : ∀ i, ∃ k, Good d ((resP φ M).q i) k := fun i =>
    (UnipotentCohomologyBoundedAcyclic.good_q d 𝒳 (resP φ M) hs' ht hp i).imp fun k h => h.1
  choose kk hkk using G
  have hu : ∀ n i, ∃ u : kernelCohomologyInduced d (functorDataAtLevel 𝒳 n) ((resP φ M).q i) I₀.card ⟶ indRep P (𝒳.F n) ((twP (characterToAlgebra A χ) M).q i),
      Function.Surjective u.hom ∧ ∀ x h, (u.hom x).1 h = coef d (functorDataAtLevel 𝒳 n) ((resP φ M).q i) I₀.card h x ⟨I₀, rfl⟩ :=
    fun n i => h9 p A (R n) Γ Γ' 𝔓 𝒢 σ ρ d (functorDataAtLevel 𝒳 n) I₀ φ χ ((resP φ M).q i) ((M.q i).act) (kk i) hU (hkk i)
      (fun δ => LinearMap.ext fun v => by induction v using Submodule.Quotient.induction_on with | H w => rfl)
      ((twP (characterToAlgebra A χ) M).q i).act (twist_quotient_act χ M i)
  choose u hu1 hu2 using hu
  obtain ⟨𝒦, ι, hι, hz, hses⟩ := h10 (fun n => MvPolynomial σ (R n)) U Γ' Y 𝒜 ℬ (((𝒳.inf π).tw Q (resP φ M)).uH π s I₀.card)
    (𝒳.tw P (twP (characterToAlgebra A χ) M)) u hu1 (fun n i i' hii v => Subtype.ext (funext fun h => by
      exact (hu2 n i _ h).trans (((h8 p A Γ Γ' 𝔓 𝒢 σ σ ρ d ((resP φ M).q i') (kk i') I₀.card (hkk i') (R n) (functorDataAtLevel 𝒳 n)).2
        ((resP φ M).q i) (kk i) (quotientTransition (resP φ M) hii) (hkk i) h v ⟨I₀, rfl⟩).trans
        (congrArg (fm (𝒳.F n) (quotientTransition (twP (characterToAlgebra A χ) M) hii).1) (hu2 n i' v h).symm))))
  have b2 := UnipotentCohomologyBoundedAcyclic.bdd_top d 𝒳 h5 h6 h7 𝒜 ℬ D hF (resP φ M) hs' ht hp I₀.card
  have b3 := (hf A Γ' 𝒢 σ Y U R 𝒳 P 𝒜 ℬ).2.2.2 D hF (twP (characterToAlgebra A χ) M) hs
  refine ⟨𝒦.cy 𝒜 ℬ, ((hc _ U 0 0).1 _ _ _ hses).2.2.1 b2.1 b3.1, fun j i => ?_, hses⟩
  filter_upwards [hC.lim (kk i), hS i] with n hn hn' x
  have hg := hC.mem n
  have c5 : ∀ v, ((resP φ M).q i).act ⟨_, d.Q.le _ (d.scK hg)⟩ v = e • v := fun v => by
    induction v using Submodule.Quotient.induction_on with
    | H w =>
      refine (Submodule.Quotient.eq _).2 ?_
      have e1 : φ ⟨_, d.Q.le _ (d.scK hg)⟩ = ⟨P.ι (γ n), P.le _ hg⟩ := Subtype.ext ((hU.phi _).trans (hU0.sec _))
      have := hn' (P.le _ hg) w
      rw [← e1] at this
      exact this
  have := UnipotentCohomologyBoundedAcyclic.kill_lvl d h1 h2 h3 h4 𝒜 ℬ (functorDataAtLevel 𝒳 n) ((resP φ M).q i) (kk i) I₀.card (hkk i) (γ n) (c n) e ζ hg (hC.cen n)
    (hC.commute_inclusion n) (hC.fix n) (hC.op n _) c5 hn (𝒦.N n i) (ι n i) (hι n i) ((Finset.univ.powersetCard I₀.card).erase I₀)
    (fun v h I hI => by
      have e2 : I = ⟨I₀, rfl⟩ := Subtype.ext (by
        by_contra hne
        exact hI (Finset.mem_erase.2 ⟨hne, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, I.2⟩⟩))
      subst e2
      rw [← hu2]
      exact (congrArg (fun f : IndS P (𝒳.F n) ((twP (characterToAlgebra A χ) M).q i) => f.1 h) (hz n i v)).trans rfl) j x
  simp only [centralAnnihilatorProduct, Finset.prod_apply, cR, PrimeToPFunctor.cA, functorDataAtLevel, Pi.sub_apply, map_mul] at this ⊢
  exact this
end UnipotentTopDegree
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CoefficientChangeCochainExactness
variable {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) {N₁ N₂ N₃ : Rep.{0} T Γ}

theorem coefficientChangeMap_apply_eq_ite (u : N₁ ⟶ N₂) (j : ℕ) (v) (y : Fin (j + 1) → Γ × Y) :
    ((coefficientChangeMap 𝒜 ℬ u).f j v).1 y = if 𝒜.fr.mem (Set.range y) then u.hom (v.1 y) else 0 := rfl

theorem injective_coefficientChangeMap (u : N₁ ⟶ N₂) (hu : ∀ x x', u.hom x = u.hom x' → x = x') (j : ℕ) :
    Function.Injective ((coefficientChangeMap 𝒜 ℬ u).f j) := fun v v' h => Subtype.ext (funext fun y => by
  have e := congrArg (fun c => c.1 y) h
  simp only [coefficientChangeMap_apply_eq_ite] at e
  by_cases hy : 𝒜.fr.mem (Set.range y)
  · rw [if_pos hy, if_pos hy] at e
    exact hu _ _ e
  · rw [v.2.2 y (Or.inl hy), v'.2.2 y (Or.inl hy)])

theorem exact_coefficientChangeMap (u : N₁ ⟶ N₂) (w : N₂ ⟶ N₃) (hu : ∀ x x', u.hom x = u.hom x' → x = x')
    (hx : ∀ x, w.hom x = 0 ↔ ∃ z, u.hom z = x) (j : ℕ) :
    Function.Exact ((coefficientChangeMap 𝒜 ℬ u).f j) ((coefficientChangeMap 𝒜 ℬ w).f j) := by
  intro v
  constructor
  · intro h
    have key : ∀ y, ∃ z, u.hom z = v.1 y := fun y => by
      by_cases hy : 𝒜.fr.mem (Set.range y)
      · refine (hx _).1 ?_
        have e := congrArg (fun c => c.1 y) h
        simp only [coefficientChangeMap_apply_eq_ite] at e
        rw [if_pos hy] at e
        exact e
      · exact ⟨0, by rw [map_zero, v.2.2 y (Or.inl hy)]⟩
    choose c hc using key
    refine ⟨⟨c, fun γ y => hu _ _ ?_, fun y hy => hu _ _ ?_⟩, Subtype.ext (funext fun y => ?_)⟩
    · rw [hc, v.2.1, ← hc y, Rep.hom_comm_apply]
    · rw [hc, v.2.2 y hy, map_zero]
    · show (if 𝒜.fr.mem (Set.range y) then u.hom (c y) else 0) = v.1 y
      split_ifs with hy
      · exact hc y
      · exact (v.2.2 y (Or.inl hy)).symm
  · rintro ⟨c, rfl⟩
    refine Subtype.ext (funext fun y => ?_)
    show (if 𝒜.fr.mem (Set.range y) then w.hom (if 𝒜.fr.mem (Set.range y) then u.hom (c.1 y) else 0) else 0) = 0
    split_ifs with hy
    · exact (hx _).2 ⟨_, rfl⟩
    · rfl

theorem surjective_coefficientChangeMap (w : N₂ ⟶ N₃) (hw : ∀ z, ∃ x, w.hom x = z) (j : ℕ) : Function.Surjective ((coefficientChangeMap 𝒜 ℬ w).f j) := by
  intro v
  choose L hL using hw
  let L0 : N₃ → N₂ := fun z => if z = 0 then 0 else L z
  have hL0 : ∀ z, w.hom (L0 z) = z := fun z => by
    by_cases hz : z = 0
    · subst hz
      show w.hom (if (0 : N₃) = 0 then 0 else L 0) = 0
      rw [if_pos rfl, map_zero]
    · simp only [L0, if_neg hz, hL]
  have hL00 : L0 0 = 0 := if_pos rfl
  let c : (Fin (j + 1) → Γ × Y) → N₂ := fun y => N₂.ρ (y 0).1 (L0 (v.1 ((y 0).1⁻¹ • y)))
  have eqv : ∀ (γ : Γ) y, c (γ • y) = N₂.ρ γ (c y) := by
    intro γ y
    have h1 : ((γ • y) 0).1 = γ * (y 0).1 := rfl
    have h2 : ((γ • y) 0).1⁻¹ • (γ • y) = (y 0).1⁻¹ • y := by rw [h1, smul_smul, mul_inv_rev, inv_mul_cancel_right]
    show N₂.ρ ((γ • y) 0).1 (L0 (v.1 (((γ • y) 0).1⁻¹ • (γ • y)))) = N₂.ρ γ (N₂.ρ (y 0).1 (L0 (v.1 ((y 0).1⁻¹ • y))))
    rw [h2, h1, map_mul, Module.End.mul_apply]
  have supp : ∀ y, ¬ 𝒜.fr.mem (Set.range y) ∨ ℬ.fr.mem (Set.range y) → c y = 0 := by
    intro y hy
    have : v.1 ((y 0).1⁻¹ • y) = 0 := v.2.2 _ (by rwa [𝒜.fr.smul_iff, ℬ.fr.smul_iff])
    show N₂.ρ _ (L0 _) = 0
    rw [this, hL00, map_zero]
  refine ⟨⟨c, eqv, supp⟩, Subtype.ext (funext fun y => ?_)⟩
  show (if 𝒜.fr.mem (Set.range y) then w.hom (c y) else 0) = v.1 y
  split_ifs with hy
  · show w.hom (N₂.ρ (y 0).1 (L0 (v.1 ((y 0).1⁻¹ • y)))) = v.1 y
    rw [Rep.hom_comm_apply, hL0, ← v.2.1, smul_smul, mul_inv_cancel, one_smul]
  · exact (v.2.2 y (Or.inl hy)).symm
end CoefficientChangeCochainExactness
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace KernelRepresentationCoboundary
open IntegralDuality

section ker
variable {T Γ : Type} [CommRing T] [Group Γ]
def kernelRepresentation₂ {N N' : Rep.{0} T Γ} (u : N ⟶ N') : Rep.{0} T Γ := Rep.of (X := LinearMap.ker u.hom.toLinearMap)
  { toFun := fun g => (N.ρ g).restrict fun v hv => by
      simp only [LinearMap.mem_ker] at hv ⊢
      show u.hom (N.ρ g v) = 0
      rw [Rep.hom_comm_apply]
      exact (congrArg (N'.ρ g) hv).trans (map_zero _)
    map_one' := LinearMap.ext fun v => Subtype.ext (by simp)
    map_mul' := fun a b => LinearMap.ext fun v => Subtype.ext (by simp) }
def kernelRepresentationIncl {N N' : Rep.{0} T Γ} (u : N ⟶ N') : kernelRepresentation₂ u ⟶ N := Rep.ofHom ⟨(LinearMap.ker u.hom.toLinearMap).subtype,
  fun g => LinearMap.ext fun v => rfl⟩
def kernelRepresentationMap {N₁ N₁' N₂ N₂' : Rep.{0} T Γ} (u₁ : N₁ ⟶ N₁') (u₂ : N₂ ⟶ N₂') (a : N₂ ⟶ N₁) (a' : N₂' ⟶ N₁')
    (h : ∀ v, u₁.hom (a.hom v) = a'.hom (u₂.hom v)) : kernelRepresentation₂ u₂ ⟶ kernelRepresentation₂ u₁ := Rep.ofHom ⟨a.hom.toLinearMap.restrict fun v hv => by
      simp only [LinearMap.mem_ker] at hv ⊢
      show u₁.hom (a.hom v) = 0
      rw [h]
      exact (congrArg a'.hom hv).trans (map_zero _),
  fun g => LinearMap.ext fun v => Subtype.ext (Rep.hom_comm_apply a g v.1)⟩
end ker

theorem coefficientChangeMap_comm_square {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) {N₁ N₂ N₃ N₄ : Rep.{0} T Γ}
    (a : N₁ ⟶ N₂) (b : N₂ ⟶ N₄) (c : N₁ ⟶ N₃) (d : N₃ ⟶ N₄) (h : ∀ v, b.hom (a.hom v) = d.hom (c.hom v)) (j : ℕ) (v) :
    (coefficientChangeMap 𝒜 ℬ b).f j ((coefficientChangeMap 𝒜 ℬ a).f j v) = (coefficientChangeMap 𝒜 ℬ d).f j ((coefficientChangeMap 𝒜 ℬ c).f j v) := Subtype.ext (funext fun y => by
  simp only [CoefficientChangeCochainExactness.coefficientChangeMap_apply_eq_ite]
  split_ifs
  · exact h _
  · rfl)

theorem towerSurjectionKernel_holds : UnipotentCohomologyStatements.T.TowerSurjectionKernel := by
  intro R _ U Γ Y _ _ 𝒜 ℬ 𝒩 𝒩' u hs hc
  let 𝒦 : RepTower R Γ :=
    { N := fun n i => kernelRepresentation₂ (u n i)
      tr := fun n _ _ h => kernelRepresentationMap (u n _) (u n _) (𝒩.tr n h) (𝒩'.tr n h) fun v => hc n _ _ h v
      tr_id := fun n i v => Subtype.ext (𝒩.tr_id n i v.1)
      tr_tr := fun n _ _ _ h h' v => Subtype.ext (𝒩.tr_tr n h h' v.1) }
  refine ⟨𝒦, fun n i => kernelRepresentationIncl (u n i), fun n i v w e => Subtype.ext e, fun n i v => v.2, ?_⟩
  refine ⟨⟨fun n i => coefficientChangeMap 𝒜 ℬ (kernelRepresentationIncl (u n i)), fun n _ _ h j v => coefficientChangeMap_comm_square 𝒜 ℬ (𝒦.tr n h) (kernelRepresentationIncl (u n _)) (kernelRepresentationIncl (u n _)) (𝒩.tr n h) (fun w => rfl) j v⟩,
    ⟨fun n i => coefficientChangeMap 𝒜 ℬ (u n i), fun n _ _ h j v => coefficientChangeMap_comm_square 𝒜 ℬ (𝒩.tr n h) (u n _) (u n _) (𝒩'.tr n h) (hc n _ _ h) j v⟩,
    fun i => Eventually.of_forall fun n j => ⟨?_, ?_, ?_⟩⟩
  · exact CoefficientChangeCochainExactness.injective_coefficientChangeMap 𝒜 ℬ _ (fun x x' e => Subtype.ext e) j
  · exact CoefficientChangeCochainExactness.surjective_coefficientChangeMap 𝒜 ℬ _ (hs n i) j
  · have := CoefficientChangeCochainExactness.exact_coefficientChangeMap 𝒜 ℬ (kernelRepresentationIncl (u n i)) (u n i) (fun x x' e => Subtype.ext e)
      (fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact z.2⟩) j
    exact (LinearMap.exact_iff.1 this).symm

section trans
variable {T T' Γ Y : Type} [CommRing T] [CommRing T'] [Group Γ] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) {N : Rep.{0} T Γ}
  {N' : Rep.{0} T' Γ}
def cm (β : N.V →+ N'.V) (hβ : ∀ g x, β (N.ρ g x) = N'.ρ g (β x)) (j : ℕ) (f : coch 𝒜.fr ℬ.fr N j) : coch 𝒜.fr ℬ.fr N' j :=
  ⟨fun y => β (f.1 y), fun g y => by show β (f.1 (g • y)) = _; rw [f.2.1, hβ], fun y h => by
    show β (f.1 y) = 0; rw [f.2.2 y h, map_zero]⟩
theorem cm_d (β : N.V →+ N'.V) (hβ : ∀ g x, β (N.ρ g x) = N'.ρ g (β x)) (j : ℕ) (f : coch 𝒜.fr ℬ.fr N j) :
    dCo 𝒜.fr ℬ.fr N' j (cm 𝒜 ℬ β hβ j f) = cm 𝒜 ℬ β hβ (j + 1) (dCo 𝒜.fr ℬ.fr N j f) := Subtype.ext (funext fun y => by
  show (if _ then _ else _) = β (if _ then _ else _)
  split_ifs
  · simp only [alternatingFaceSum, map_sum, map_zsmul]; rfl
  · exact (map_zero β).symm)
theorem cm_sub (β : N.V →+ N'.V) (hβ : ∀ g x, β (N.ρ g x) = N'.ρ g (β x)) (j : ℕ) (f f' : coch 𝒜.fr ℬ.fr N j) :
    cm 𝒜 ℬ β hβ j (f - f') = cm 𝒜 ℬ β hβ j f - cm 𝒜 ℬ β hβ j f' := Subtype.ext (funext fun y => map_sub β _ _)
theorem cm_B (β : N.V →+ N'.V) (hβ : ∀ g x, β (N.ρ g x) = N'.ρ g (β x)) (j : ℕ) (f : coch 𝒜.fr ℬ.fr N j)
    (hf : f ∈ (cyC 𝒜 ℬ N).B j) : cm 𝒜 ℬ β hβ j f ∈ (cyC 𝒜 ℬ N').B j := by
  cases j with
  | zero =>
    have e : f = 0 := hf
    have e' : cm 𝒜 ℬ β hβ 0 f = 0 := Subtype.ext (funext fun y => by rw [e]; exact map_zero β)
    rw [e']; exact Submodule.zero_mem _
  | succ k =>
    obtain ⟨g, rfl⟩ := hf
    exact ⟨cm 𝒜 ℬ β hβ k g, cm_d 𝒜 ℬ β hβ k g⟩
end trans

theorem trans : UnipotentCohomologyStatements.T.Trans := by
  intro T T' Γ Y _ _ _ _ 𝒜 ℬ N N' β hβ j
  have hβ' : ∀ g x, β.symm (N'.ρ g x) = N.ρ g (β.symm x) := fun g x => by
    apply β.injective; rw [hβ]; simp
  let f₁ := cm 𝒜 ℬ β.toAddMonoidHom hβ j
  let f₂ := cm 𝒜 ℬ β.symm.toAddMonoidHom hβ' j
  have l₁ : ∀ x, f₂ (f₁ x) = x := fun x => Subtype.ext (funext fun y => β.symm_apply_apply _)
  have l₂ : ∀ x, f₁ (f₂ x) = x := fun x => Subtype.ext (funext fun y => β.apply_symm_apply _)
  let e : LinearMap.ker ((cyC 𝒜 ℬ N).d j) ≃ LinearMap.ker ((cyC 𝒜 ℬ N').d j) :=
    { toFun := fun x => ⟨f₁ x.1, by
        refine (cm_d 𝒜 ℬ _ hβ j (x.1 : coch 𝒜.fr ℬ.fr N j)).trans ?_
        rw [show dCo 𝒜.fr ℬ.fr N j x.1 = 0 from x.2]
        exact Subtype.ext (funext fun y => map_zero β)⟩
      invFun := fun x => ⟨f₂ x.1, by
        refine (cm_d 𝒜 ℬ _ hβ' j (x.1 : coch 𝒜.fr ℬ.fr N' j)).trans ?_
        rw [show dCo 𝒜.fr ℬ.fr N' j x.1 = 0 from x.2]
        exact Subtype.ext (funext fun y => map_zero β.symm)⟩
      left_inv := fun x => Subtype.ext (l₁ x.1)
      right_inv := fun x => Subtype.ext (l₂ x.1) }
  refine ⟨Quotient.congr e fun a b => ?_⟩
  rw [Submodule.quotientRel_def, Submodule.quotientRel_def]
  simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub]
  constructor
  · intro h
    have := cm_B 𝒜 ℬ β.toAddMonoidHom hβ j _ h
    have e1 : ((e a).1 - (e b).1 : (cyC 𝒜 ℬ N').X j) = cm 𝒜 ℬ β.toAddMonoidHom hβ j (a.1 - b.1 : coch 𝒜.fr ℬ.fr N j) :=
      (cm_sub 𝒜 ℬ β.toAddMonoidHom hβ j (a.1 : coch 𝒜.fr ℬ.fr N j) b.1).symm
    rw [e1]; exact this
  · intro h
    have := cm_B 𝒜 ℬ β.symm.toAddMonoidHom hβ' j _ h
    have e1 : (a.1 - b.1 : (cyC 𝒜 ℬ N).X j) = cm 𝒜 ℬ β.symm.toAddMonoidHom hβ' j ((e a).1 - (e b).1 : coch 𝒜.fr ℬ.fr N' j) := by
      refine Eq.trans ?_ (cm_sub 𝒜 ℬ β.symm.toAddMonoidHom hβ' j ((e a).1 : coch 𝒜.fr ℬ.fr N' j) (e b).1).symm
      exact congrArg₂ (· - ·) (l₁ (a.1 : coch 𝒜.fr ℬ.fr N j)).symm (l₁ (b.1 : coch 𝒜.fr ℬ.fr N j)).symm
    rw [e1]; exact this
end KernelRepresentationCoboundary
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace ConstantCoefficientFiniteness

def cst {A Δ : Type} [CommRing A] [Monoid Δ] (N : FiniteCoefficientModule A Δ) : ProfiniteCoefficientModule A Δ where
  X := N.X
  act := N.act
  F _ := ⊥
  anti _ _ _ := le_rfl
  stab i δ v hv := by rw [Submodule.mem_bot] at hv ⊢; rw [hv, map_zero]
  fin i := by have := N.fin; exact Finite.of_equiv _ (Submodule.quotEquivOfEqBot ⊥ rfl).symm.toEquiv

theorem functorMap_id₂ {A R Γ : Type} [CommRing A] [CommRing R] [Group Γ] (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (M : Type)
    [AddCommGroup M] [Module A M] (v) : fm F (LinearMap.id : M →ₗ[A] M) v = v := by
  unfold fm; rw [ModuleCat.ofHom_id, CategoryTheory.Functor.map_id]; rfl

theorem iso_q {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
    (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (N : FiniteCoefficientModule A P.Δ) :
    ∃ β : (indRep P F ((cst N).q 0)).V ≃+ (indRep P F N).V, ∀ g x, β ((indRep P F ((cst N).q 0)).ρ g x) = (indRep P F N).ρ g (β x) := by
  let e := Submodule.quotEquivOfEqBot (⊥ : Submodule A N.X) rfl
  let φ₁ : FiniteCoefficientModule.Hom N ((cst N).q 0) := ⟨e.symm.toLinearMap, fun δ v => rfl⟩
  let φ₂ : FiniteCoefficientModule.Hom ((cst N).q 0) N := ⟨e.toLinearMap, fun δ v => by
    induction v using Submodule.Quotient.induction_on with
    | H w => rfl⟩
  have h12 : ∀ f : Ind P F N, (indMap P F φ₂).hom ((indMap P F φ₁).hom f) = f := fun f => Subtype.ext (funext fun g => by
    show fm F φ₂.1 (fm F φ₁.1 (f.1 g)) = f.1 g
    rw [functorMap_comp₂]
    have : φ₂.1 ∘ₗ φ₁.1 = LinearMap.id := LinearMap.ext fun v => e.apply_symm_apply v
    rw [this, functorMap_id₂])
  have h21 : ∀ f : Ind P F ((cst N).q 0), (indMap P F φ₁).hom ((indMap P F φ₂).hom f) = f := fun f => Subtype.ext (funext fun g => by
    show fm F φ₁.1 (fm F φ₂.1 (f.1 g)) = f.1 g
    rw [functorMap_comp₂]
    have : φ₁.1 ∘ₗ φ₂.1 = LinearMap.id := LinearMap.ext fun v => e.symm_apply_apply v
    rw [this, functorMap_id₂])
  exact ⟨⟨⟨(indMap P F φ₂).hom, (indMap P F φ₁).hom, h21, h12⟩, fun a b => map_add _ a b⟩,
    fun g x => Rep.hom_comm_apply (indMap P F φ₂) g x⟩

theorem finiteModuleFiniteness_holds : UnipotentCohomologyStatements.T.FiniteModuleFiniteness := by
  intro A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ D hF N m hN j
  have hs : 𝒳.Sees (cst N) := fun i => ⟨m, fun x hx v => by
    exact (Submodule.mem_bot A (x := (x • (v : N.X) : N.X))).2 (hN x hx v)⟩
  obtain ⟨hb, ht⟩ := hF (cst N) hs
  have key : ∀ n, Nonempty (ComplexCohomology (cyC 𝒜 ℬ (indRep P.bare (𝒳.F n) ((cst N).q 0))) j ≃ ComplexCohomology (cyC 𝒜 ℬ (indRep P.bare (𝒳.F n) N)) j) :=
    fun n => by
      obtain ⟨β, hβ⟩ := iso_q P.bare (𝒳.F n) N
      exact KernelRepresentationCoboundary.trans _ _ Γ Y 𝒜 ℬ _ _ β hβ j
  refine ⟨?_, fun hj => ?_⟩
  · obtain ⟨c, hc⟩ := hb 0 j
    refine ⟨c, hc.mono fun n hn => ?_⟩
    obtain ⟨ε⟩ := key n
    have : Finite (ComplexCohomology (cyC 𝒜 ℬ (indRep P.bare (𝒳.F n) ((cst N).q 0))) j) := hn.1
    exact ⟨Finite.of_equiv _ ε, (Nat.card_congr ε.symm).trans_le hn.2⟩
  · refine (ht 0 j hj).mono fun n hn => ?_
    obtain ⟨ε⟩ := key n
    have : Subsingleton (ComplexCohomology (cyC 𝒜 ℬ (indRep P.bare (𝒳.F n) ((cst N).q 0))) j) := hn
    exact ε.symm.subsingleton
end ConstantCoefficientFiniteness
end Classicality
end
end
section

open ChangeOfWeight Filter
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace UnipotentFixedVector

section
variable {p : ℕ} [Fact p.Prime] {Γ Γ' 𝔓 𝒢 σ σ' : Type} [Group Γ] [Group Γ'] [Group 𝔓] [Group 𝒢]
  {π : Γ →* Γ'} {s : Γ' →* Γ} {Q : HeckeMonoidDatum Γ 𝔓 σ'} {P : HeckeMonoidDatum Γ' 𝒢 σ} {pr : 𝔓 →* 𝒢} {sc : 𝒢 →* 𝔓} {ρ : ℕ}
  {y : Multiplicative (Fin ρ → ℚ_[p]) →* 𝔓} {Ad : 𝒢 →* Matrix (Fin ρ) (Fin ρ) ℚ_[p]}

theorem prK (h : UnipotentRadicalData p π s Q P pr sc y Ad) (k : 𝔓) (hk : k ∈ Q.K) : pr k ∈ P.K := by
  have h1 : k * (sc (pr k))⁻¹ ∈ pr.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h.sec, mul_inv_cancel]
  rw [← h.ker] at h1
  obtain ⟨x, hx⟩ := h1
  have h2 : y (Multiplicative.ofAdd (Multiplicative.toAdd x)) * sc (pr k) ∈ Q.K := by
    rw [ofAdd_toAdd, hx, inv_mul_cancel_right]; exact hk
  exact ((h.lev _ _).1 h2).2

theorem unip0Bare (h : UnipotentRadicalData p π s Q P pr sc y Ad) : UnipotentRadicalData p π s Q.bare P.bare pr sc y Ad where
  sec := h.sec
  y_injective := h.y_injective
  ker := h.ker
  ad := h.ad
  iot := h.iot
  iota_section := h.iota_section
  injU := h.injU
  dense := h.dense
  lat := h.lat
  lev := h.lev

theorem finAllBare {A Y : Type} [CommRing A] [MulAction Γ' Y] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
    {𝒳 : PrimeToPFunctor A Γ' U R} {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y} {D : ℕ} (h : FinAll 𝒳 P 𝒜 ℬ D) : FinAll 𝒳 P.bare 𝒜 ℬ D := h

end

section
theorem hcSub {S : Type} [CommRing S] (C : NonnegCochainComplex S) (h : ∀ j, Subsingleton (C.X j)) (j : ℕ) : Subsingleton (ComplexCohomology C j) := by
  have := h j
  constructor
  intro a b
  induction a using Submodule.Quotient.induction_on with
  | H a => induction b using Submodule.Quotient.induction_on with
    | H b => exact congrArg _ (Subsingleton.elim a b)

variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)

theorem subsingleton_fx_of_subsingleton (n : ℕ) (M : FiniteCoefficientModule A P.Δ) (h : Subsingleton M.X) : Subsingleton (FX P (𝒳.F n) M) := by
  constructor
  have key : ∀ v : FX P (𝒳.F n) M, v = 0 := fun v => by
    have e : ((1 : A) • LinearMap.id : M.X →ₗ[A] M.X) = (0 : A) • LinearMap.id :=
      LinearMap.ext fun _ => Subsingleton.elim _ _
    have h1 := 𝒳.smul n M.X 1 v
    have h0 := 𝒳.smul n M.X 0 v
    rw [e, h0, map_one, one_smul, map_zero, zero_smul] at h1
    exact h1.symm
  intro a b; rw [key a, key b]

theorem cohSub (M : ProfiniteCoefficientModule A P.Δ) (hF : ∀ i, M.F i = ⊤) (n i j : ℕ) :
    Subsingleton (ComplexCohomology (((𝒳.tw P M).cy 𝒜 ℬ).X n i) j) := by
  refine hcSub _ (fun j' => ?_) j
  have hq : Subsingleton (M.q i).X := by
    show Subsingleton (M.X ⧸ M.F i)
    rw [hF i]; infer_instance
  have := subsingleton_fx_of_subsingleton 𝒳 P n (M.q i) hq
  have : Subsingleton (Ind P (𝒳.F n) (M.q i)) := by
    constructor; intro a b; exact Subtype.ext (funext fun g => Subsingleton.elim _ _)
  constructor; intro a b
  exact Subtype.ext (funext fun g => Subsingleton.elim (α := Ind P (𝒳.F n) (M.q i)) _ _)

theorem topBdd (M : ProfiniteCoefficientModule A P.Δ) (hF : ∀ i, M.F i = ⊤) (D : ℕ) :
    ((𝒳.tw P M).cy 𝒜 ℬ).Bdd U ∧ ((𝒳.tw P M).cy 𝒜 ℬ).Top U D := by
  refine ⟨fun i j => ⟨1, Eventually.of_forall fun n => ?_⟩, fun i j _ => Eventually.of_forall fun n => cohSub 𝒳 P 𝒜 ℬ M hF n i j⟩
  have := cohSub 𝒳 P 𝒜 ℬ M hF n i j
  exact ⟨Finite.of_subsingleton, Finite.card_le_one_iff_subsingleton.2 inferInstance⟩

end

section
theorem pGrp {H : Type} [Group H] [Finite H] (p : ℕ) [hp : Fact p.Prime]
    (hs : ∀ m, p.Coprime m → ∀ g : H, ∃ x, x ^ m = g) : IsPGroup p H := by
  rw [IsPGroup.iff_card]
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {d} hd hdv => ?_⟩
  by_contra hne
  have : Fact d.Prime := ⟨hd⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' d hdv
  have hcop : p.Coprime d := (Nat.coprime_primes hp.out hd).2 (Ne.symm hne)
  have surj : Function.Surjective (fun x : H => x ^ d) := fun g => hs d hcop g
  have inj := Finite.injective_iff_surjective.2 surj
  have h1 : g = 1 := inj (by simp only [one_pow]; rw [← hg]; exact pow_orderOf_eq_one g)
  rw [h1, orderOf_one] at hg
  exact hd.one_lt.ne hg

theorem fixNe {G X : Type} [Group G] [AddCommGroup X] [Finite X] [Nontrivial X] (p k : ℕ) [hp : Fact p.Prime]
    (f : G →* Equiv.Perm X) (h0 : ∀ g, f g 0 = 0) (hk : ∀ v : X, p ^ k • v = 0)
    (hs : ∀ m, p.Coprime m → ∀ g : G, ∃ x, x ^ m = g) : ∃ v : X, v ≠ 0 ∧ ∀ g, f g v = v := by
  have hH : IsPGroup p f.range := pGrp p fun m hm g => by
    obtain ⟨_, g, rfl⟩ := g
    obtain ⟨x, hx⟩ := hs m hm g
    exact ⟨⟨f x, x, rfl⟩, Subtype.ext (by simp [← hx])⟩
  have hc := hH.card_modEq_card_fixedPoints X
  have hXp : IsPGroup p (Multiplicative X) := fun v => ⟨k, by
    rw [← ofAdd_toAdd v, ← ofAdd_nsmul, hk]; rfl⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hXp
  have hn' : Nat.card X = p ^ n := hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    have := Finite.one_lt_card (α := X)
    rw [hn', pow_zero] at this; exact lt_irrefl _ this
  have hdvd : p ∣ Nat.card (MulAction.fixedPoints f.range X) := by
    have h1 : p ∣ Nat.card X := by rw [hn']; exact dvd_pow_self p hn0
    exact (Nat.modEq_zero_iff_dvd.1 (hc.symm.trans (Nat.modEq_zero_iff_dvd.2 h1)))
  have z0 : (0 : X) ∈ MulAction.fixedPoints f.range X := fun g => by
    obtain ⟨_, g, rfl⟩ := g
    exact h0 g
  have hpos : 0 < Nat.card (MulAction.fixedPoints f.range X) := Nat.card_pos_iff.2 ⟨⟨⟨0, z0⟩⟩, inferInstance⟩
  have hlt : 1 < Nat.card (MulAction.fixedPoints f.range X) :=
    lt_of_lt_of_le hp.out.one_lt (Nat.le_of_dvd hpos hdvd)
  have := Finite.one_lt_card_iff_nontrivial.1 hlt
  obtain ⟨w, hw⟩ := exists_ne (⟨0, z0⟩ : MulAction.fixedPoints f.range X)
  refine ⟨w.1, fun e => hw (Subtype.ext e), fun g => w.2 ⟨f g, g, rfl⟩⟩

end

section
variable {p : ℕ} [hp : Fact p.Prime] {Γ Γ' 𝔓 𝒢 σ σ' : Type} [Group Γ] [Group Γ'] [Group 𝔓] [Group 𝒢]
  {π : Γ →* Γ'} {s : Γ' →* Γ} {Q : HeckeMonoidDatum Γ 𝔓 σ'} {P : HeckeMonoidDatum Γ' 𝒢 σ} {pr : 𝔓 →* 𝒢} {sc : 𝒢 →* 𝔓} {ρ : ℕ}
  {y : Multiplicative (Fin ρ → ℚ_[p]) →* 𝔓} {Ad : 𝒢 →* Matrix (Fin ρ) (Fin ρ) ℚ_[p]}

theorem exists_unipotent_root_of_coprime (h : UnipotentRadicalData p π s Q P pr sc y Ad) (m : ℕ) (hm : p.Coprime m) (g : 𝔓) (hg : g ∈ Q.K)
    (hg1 : pr g = 1) : ∃ x : 𝔓, x ∈ Q.K ∧ pr x = 1 ∧ x ^ m = g := by
  have hr : g ∈ y.range := by rw [h.ker]; exact hg1
  obtain ⟨x, rfl⟩ := hr
  have hx := ((h.lev (Multiplicative.toAdd x) 1).1 (by rw [map_one, mul_one, ofAdd_toAdd]; exact hg)).1
  have hc : ‖((m : ℚ_[p]))‖ = 1 := Padic.norm_natCast_eq_one_iff.2 hm
  have hm0 : (m : ℚ_[p]) ≠ 0 := fun e => by rw [e, norm_zero] at hc; exact zero_ne_one hc
  refine ⟨y (Multiplicative.ofAdd ((m : ℚ_[p])⁻¹ • Multiplicative.toAdd x)), ?_, ?_, ?_⟩
  · have := (h.lev ((m : ℚ_[p])⁻¹ • Multiplicative.toAdd x) 1).2 ⟨fun i => by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, hc, inv_one, one_mul]; exact hx i, P.K.one_mem⟩
    rwa [map_one, mul_one] at this
  · have : y (Multiplicative.ofAdd ((m : ℚ_[p])⁻¹ • Multiplicative.toAdd x)) ∈ pr.ker := by
      rw [← h.ker]; exact ⟨_, rfl⟩
    exact this
  · rw [← map_pow, ← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[p], smul_smul, mul_inv_cancel₀ hm0, one_smul, ofAdd_toAdd]

def uK (Q : HeckeMonoidDatum Γ 𝔓 σ) (pr : 𝔓 →* 𝒢) : Subgroup 𝔓 := Q.K ⊓ pr.ker

def unipotentPermAction {A : Type} [CommRing A] (M : ProfiniteCoefficientModule A Q.bare.Δ) : uK Q pr →* Equiv.Perm M.X where
  toFun g :=
    { toFun := M.act ⟨g.1, g.2.1⟩
      invFun := M.act ⟨g.1⁻¹, Q.K.inv_mem g.2.1⟩
      left_inv := fun v => by
        rw [← Module.End.mul_apply, ← map_mul]
        have : (⟨g.1⁻¹, Q.K.inv_mem g.2.1⟩ * ⟨g.1, g.2.1⟩ : Q.bare.Δ) = 1 := Subtype.ext (inv_mul_cancel _)
        rw [this, map_one]; rfl
      right_inv := fun v => by
        rw [← Module.End.mul_apply, ← map_mul]
        have : (⟨g.1, g.2.1⟩ * ⟨g.1⁻¹, Q.K.inv_mem g.2.1⟩ : Q.bare.Δ) = 1 := Subtype.ext (mul_inv_cancel _)
        rw [this, map_one]; rfl }
  map_one' := Equiv.ext fun v => by
    show M.act ⟨1, _⟩ v = v
    have : (⟨1, Q.K.one_mem⟩ : Q.bare.Δ) = 1 := rfl
    rw [this, map_one]; rfl
  map_mul' a b := Equiv.ext fun v => by
    show M.act ⟨a.1 * b.1, _⟩ v = M.act ⟨a.1, _⟩ (M.act ⟨b.1, _⟩ v)
    rw [← Module.End.mul_apply, ← map_mul]; rfl

theorem exists_ne_zero_unipotent_fixed (h : UnipotentRadicalData p π s Q P pr sc y Ad) {A : Type} [CommRing A] (M : ProfiniteCoefficientModule A Q.bare.Δ) [Finite M.X]
    [Nontrivial M.X] (k : ℕ) (hk : ∀ v : M.X, p ^ k • v = 0) :
    ∃ v : M.X, v ≠ 0 ∧ ∀ x (hx : x ∈ Q.K), pr x = 1 → M.act ⟨x, hx⟩ v = v := by
  obtain ⟨v, hv, hfix⟩ := UnipotentFixedVector.fixNe p k (unipotentPermAction (pr := pr) M) (fun g => map_zero (M.act ⟨g.1, g.2.1⟩)) hk
    fun m hm g => by
      obtain ⟨x, hx, hx1, hxm⟩ := exists_unipotent_root_of_coprime h m hm g.1 g.2.1 g.2.2
      exact ⟨⟨x, hx, hx1⟩, Subtype.ext (by simp [hxm])⟩
  exact ⟨v, hv, fun x hx hx1 => hfix ⟨x, hx, hx1⟩⟩

end

end UnipotentFixedVector
end Classicality
end
end
section

open ChangeOfWeight Filter
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace FixedSubmoduleBoundedness

section
variable {p : ℕ} [Fact p.Prime] {A Γ Γ' 𝔓 𝒢 σ σ' Y Y' : Type} [CommRing A] [Algebra ℤ_[p] A] [Group Γ] [Group Γ']
  [Group 𝔓] [Group 𝒢] [MulAction Γ Y'] [MulAction Γ' Y] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
  {𝒳 : PrimeToPFunctor A Γ' U R} {π : Γ →* Γ'} {s : Γ' →* Γ} {Q : HeckeMonoidDatum Γ 𝔓 σ'} {P : HeckeMonoidDatum Γ' 𝒢 σ} {pr : 𝔓 →* 𝒢} {sc : 𝒢 →* 𝔓}
  {ρ : ℕ} {y : Multiplicative (Fin ρ → ℚ_[p]) →* 𝔓} {Ad : 𝒢 →* Matrix (Fin ρ) (Fin ρ) ℚ_[p]}
  {𝒜' ℬ' : IntegralDuality.InvariantDownwardFamily Γ Y'} {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y} {D : ℕ}

variable (𝒳 π Q 𝒜' ℬ') in
def Good (E : ℕ) (M : ProfiniteCoefficientModule A Q.bare.Δ) : Prop :=
  (((𝒳.inf π).tw Q.bare M).cy 𝒜' ℬ').Bdd U ∧ (((𝒳.inf π).tw Q.bare M).cy 𝒜' ℬ').Top U E

theorem goodTriv (hHS : T.HS) (hUG : T.UnipotentCohomologyGroups) (h0 : UnipotentRadicalData p π s Q P pr sc y Ad) (hI : Infl π s 𝒜' ℬ' 𝒜 ℬ)
    (hF : FinAll 𝒳 P 𝒜 ℬ D) (hp : (p : A) ∈ 𝒳.I) (M : ProfiniteCoefficientModule A Q.bare.Δ) (hS : 𝒳.Sees M) (hT : Triv Q.bare pr M) :
    Good 𝒳 π Q 𝒜' ℬ' (D + ρ) M := by
  have u := fun b => (hUG p A Γ Γ' 𝔓 𝒢 PEmpty PEmpty Y Y' U R 𝒳 π s Q.bare P.bare pr sc ρ y Ad 𝒜' ℬ' 𝒜 ℬ D
    (UnipotentFixedVector.unip0Bare h0) hI (UnipotentFixedVector.finAllBare hF) hp M b hS hT).1
  obtain ⟨hb, ht, -⟩ := hHS (fun n => MvPolynomial PEmpty (R n)) U Γ Γ' Y Y' π s 𝒜' ℬ' 𝒜 ℬ ((𝒳.inf π).tw Q.bare M) hI
    fun b => (u b).1
  exact ⟨hb, ht D ρ (fun b => (u b).2.1) fun b hb => (u b).2.2 hb⟩

theorem goodExt (hCalc : T.Calc) (hCoef : T.Coef) {M₁ M₂ M₃ : ProfiniteCoefficientModule A Q.bare.Δ} (hs : FilteredShortExact M₁ M₂ M₃)
    (hS : (𝒳.inf π).Sees M₂) (h₁ : Good 𝒳 π Q 𝒜' ℬ' (D + ρ) M₁) (h₃ : Good 𝒳 π Q 𝒜' ℬ' (D + ρ) M₃) :
    Good 𝒳 π Q 𝒜' ℬ' (D + ρ) M₂ := by
  have e := ((hCoef A Γ 𝔓 PEmpty Y' U R (𝒳.inf π) Q.bare 𝒜' ℬ').1 M₁ M₂ M₃ hS hs).2.2
  have c := (hCalc (fun n => MvPolynomial PEmpty (R n)) U 0 0).1 _ _ _ e
  exact ⟨c.1 h₁.1 h₃.1, c.2.2.2.1 _ h₁.2 h₃.2⟩

theorem seesExt (𝒜' ℬ' : IntegralDuality.InvariantDownwardFamily Γ Y') (hCoef : T.Coef) {M₁ M₂ M₃ : ProfiniteCoefficientModule A Q.bare.Δ} (hs : FilteredShortExact M₁ M₂ M₃)
    (hS : (𝒳.inf π).Sees M₂) : (𝒳.inf π).Sees M₁ ∧ (𝒳.inf π).Sees M₃ := by
  have e := (hCoef A Γ 𝔓 PEmpty Y' U R (𝒳.inf π) Q.bare 𝒜' ℬ').1 M₁ M₂ M₃ hS hs
  exact ⟨e.1, e.2.1⟩

end

section
variable {A Δ : Type} [CommRing A] [Monoid Δ] (M : ProfiniteCoefficientModule A Δ) (W : Submodule A M.X)
  (hW : ∀ δ, ∀ w ∈ W, M.act δ w ∈ W)

def filteredSubmodule : ProfiniteCoefficientModule A Δ where
  X := W
  act := { toFun := fun δ => (M.act δ).restrict (hW δ)
           map_one' := LinearMap.ext fun w => Subtype.ext (by simp)
           map_mul' := fun a b => LinearMap.ext fun w => Subtype.ext (by simp) }
  F i := (M.F i).comap W.subtype
  anti _ _ h := Submodule.comap_mono (M.anti h)
  stab i δ v hv := M.stab i δ _ hv
  fin i := by
    have := M.fin i
    refine Finite.of_injective (Submodule.mapQ ((M.F i).comap W.subtype) (M.F i) W.subtype le_rfl) ?_
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    induction x using Submodule.Quotient.induction_on with
    | H w =>
      rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
      exact (Submodule.Quotient.mk_eq_zero _).2 hx

def filteredQuotient : ProfiniteCoefficientModule A Δ where
  X := M.X ⧸ W
  act := { toFun := fun δ => W.mapQ W (M.act δ) (hW δ)
           map_one' := LinearMap.ext fun v => by
             induction v using Submodule.Quotient.induction_on; simp
           map_mul' := fun a b => LinearMap.ext fun v => by
             induction v using Submodule.Quotient.induction_on; simp }
  F i := (M.F i).map W.mkQ
  anti _ _ h := Submodule.map_mono (M.anti h)
  stab i δ v hv := by
    obtain ⟨u, hu, rfl⟩ := hv
    exact ⟨M.act δ u, M.stab i δ u hu, rfl⟩
  fin i := by
    have := M.fin i
    refine Finite.of_surjective (Submodule.mapQ (M.F i) ((M.F i).map W.mkQ) W.mkQ (Submodule.le_comap_map _ _)) ?_
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      induction v using Submodule.Quotient.induction_on with
      | H u => exact ⟨Submodule.Quotient.mk u, rfl⟩

theorem sub_quotient_shortExact : FilteredShortExact (filteredSubmodule M W hW) M (filteredQuotient M W hW) :=
  ⟨W.subtype, W.mkQ, fun _ _ => rfl, fun _ _ => rfl, Subtype.val_injective, W.mkQ_surjective,
    LinearMap.exact_subtype_mkQ W, fun _ => ⟨rfl, rfl⟩⟩

end

section
variable {p : ℕ} [Fact p.Prime] {A Γ Γ' 𝔓 𝒢 σ σ' Y Y' : Type} [CommRing A] [Algebra ℤ_[p] A] [Group Γ] [Group Γ']
  [Group 𝔓] [Group 𝒢] [MulAction Γ Y'] [MulAction Γ' Y] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
  {𝒳 : PrimeToPFunctor A Γ' U R} {π : Γ →* Γ'} {s : Γ' →* Γ} {Q : HeckeMonoidDatum Γ 𝔓 σ'} {P : HeckeMonoidDatum Γ' 𝒢 σ} {pr : 𝔓 →* 𝒢} {sc : 𝒢 →* 𝔓}
  {ρ : ℕ} {y : Multiplicative (Fin ρ → ℚ_[p]) →* 𝔓} {Ad : 𝒢 →* Matrix (Fin ρ) (Fin ρ) ℚ_[p]}
  {𝒜' ℬ' : IntegralDuality.InvariantDownwardFamily Γ Y'} {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y} {D : ℕ}

def unipotentFixedSubmodule (pr : 𝔓 →* 𝒢) (M : ProfiniteCoefficientModule A Q.bare.Δ) : Submodule A M.X where
  carrier := {v | ∀ x (hx : x ∈ Q.K), pr x = 1 → M.act ⟨x, hx⟩ v = v}
  add_mem' ha hb x hx h1 := by rw [map_add, ha x hx h1, hb x hx h1]
  zero_mem' x hx h1 := map_zero _
  smul_mem' c v hv x hx h1 := by rw [map_smul, hv x hx h1]

theorem fixStab (M : ProfiniteCoefficientModule A Q.bare.Δ) (δ : Q.bare.Δ) (w : M.X) (hw : w ∈ unipotentFixedSubmodule pr M) : M.act δ w ∈ unipotentFixedSubmodule pr M := by
  intro x hx h1
  have hd : δ.1 ∈ Q.K := δ.2
  have hc : δ.1⁻¹ * x * δ.1 ∈ Q.K := Q.K.mul_mem (Q.K.mul_mem (Q.K.inv_mem hd) hx) hd
  have hc1 : pr (δ.1⁻¹ * x * δ.1) = 1 := by simp [h1]
  have e : (⟨x, hx⟩ : Q.bare.Δ) * δ = δ * ⟨_, hc⟩ := Subtype.ext (by
    show x * δ.1 = δ.1 * (δ.1⁻¹ * x * δ.1); group)
  rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, hw _ hc hc1]

theorem goodFlat (hCalc : T.Calc) (hCoef : T.Coef) (hHS : T.HS) (hUG : T.UnipotentCohomologyGroups) (h0 : UnipotentRadicalData p π s Q P pr sc y Ad)
    (hI : Infl π s 𝒜' ℬ' 𝒜 ℬ) (hF : FinAll 𝒳 P 𝒜 ℬ D) (hp : (p : A) ∈ 𝒳.I) (n : ℕ) :
    ∀ M : ProfiniteCoefficientModule A Q.bare.Δ, (∀ i, M.F i = ⊥) → Nat.card M.X = n → (𝒳.inf π).Sees M →
      FixedSubmoduleBoundedness.Good 𝒳 π Q 𝒜' ℬ' (D + ρ) M := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M hB hn hS
  by_cases hT : Triv Q.bare pr M
  · exact FixedSubmoduleBoundedness.goodTriv hHS hUG h0 hI hF hp M hS hT
  have : Finite M.X := by
    have h := M.fin 0
    rw [hB 0] at h
    exact Finite.of_equiv _ (Submodule.quotEquivOfEqBot (⊥ : Submodule A M.X) rfl).toEquiv
  have : Nontrivial M.X := by
    by_contra hn'
    rw [not_nontrivial_iff_subsingleton] at hn'
    exact hT fun _ _ _ _ => Subsingleton.elim _ _
  obtain ⟨k, hk⟩ := hS 0
  have hk' : ∀ v : M.X, p ^ k • v = 0 := fun v => by
    have h := hk _ (Ideal.pow_mem_pow hp k) v
    rw [hB 0, Submodule.mem_bot] at h
    rw [← Nat.cast_smul_eq_nsmul A, Nat.cast_pow]; exact h
  obtain ⟨v, hv0, hv⟩ := UnipotentFixedVector.exists_ne_zero_unipotent_fixed h0 M k hk'
  have hvW : v ∈ unipotentFixedSubmodule pr M := fun x hx h1 => hv x hx h1
  have hs := FixedSubmoduleBoundedness.sub_quotient_shortExact M (unipotentFixedSubmodule pr M) (fixStab M)
  obtain ⟨hS₁, hS₃⟩ := FixedSubmoduleBoundedness.seesExt 𝒜' ℬ' hCoef hs hS
  refine FixedSubmoduleBoundedness.goodExt hCalc hCoef hs hS ?_ ?_
  · exact FixedSubmoduleBoundedness.goodTriv hHS hUG h0 hI hF hp _ hS₁ fun x hx h1 w => Subtype.ext (w.2 x hx h1)
  · have : Finite (M.X ⧸ unipotentFixedSubmodule pr M) := Finite.of_surjective _ (Submodule.mkQ_surjective _)
    have hc := Submodule.card_eq_card_quotient_mul_card (unipotentFixedSubmodule pr M)
    have h2 : 1 < Nat.card (unipotentFixedSubmodule pr M) := by
      have : Nontrivial (unipotentFixedSubmodule pr M) := ⟨⟨⟨v, hvW⟩, 0, fun e => hv0 (congrArg Subtype.val e)⟩⟩
      exact Finite.one_lt_card
    have h3 : 0 < Nat.card (M.X ⧸ unipotentFixedSubmodule pr M) := Nat.card_pos
    have hlt : Nat.card (M.X ⧸ unipotentFixedSubmodule pr M) < n := by
      rw [← hn, hc]; exact lt_mul_of_one_lt_left h3 h2
    exact ih _ hlt _ (fun i => by
      show Submodule.map _ (M.F i) = ⊥
      rw [hB i, Submodule.map_bot]) rfl hS₃

end

end FixedSubmoduleBoundedness
end Classicality
end
end
section

open ChangeOfWeight
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ConstantFiltrationModule

def constantFiltrationModule₂ {A Δ : Type} [CommRing A] [Monoid Δ] (M : ProfiniteCoefficientModule A Δ) (i : ℕ) : ProfiniteCoefficientModule A Δ where
  X := M.X
  act := M.act
  F _ := M.F i
  anti _ _ _ := le_rfl
  stab _ := M.stab i
  fin _ := M.fin i

end ConstantFiltrationModule

theorem uFin_holds (hCalc : T.Calc) (hHS : T.HS) (hCoef : T.Coef) (hUG : T.UnipotentCohomologyGroups) : T.UnipotentBoundedCohomology := by
  intro p _ A Γ Γ' 𝔓 𝒢 σ σ' Y Y' _ _ _ _ _ _ _ _ U R _ 𝒳 π s Q P pr sc ρ y Ad 𝒜' ℬ' 𝒜 ℬ D h0 hI hF hp M hS
  have key : ∀ i, FixedSubmoduleBoundedness.Good 𝒳 π Q 𝒜' ℬ' (D + ρ) (ConstantFiltrationModule.constantFiltrationModule₂ M i) := fun i => by
    have hS' : (𝒳.inf π).Sees (ConstantFiltrationModule.constantFiltrationModule₂ M i) := fun _ => hS i
    have hs := FixedSubmoduleBoundedness.sub_quotient_shortExact (ConstantFiltrationModule.constantFiltrationModule₂ M i) (M.F i) (M.stab i)
    obtain ⟨-, hS₃⟩ := FixedSubmoduleBoundedness.seesExt 𝒜' ℬ' hCoef hs hS'
    refine FixedSubmoduleBoundedness.goodExt hCalc hCoef hs hS' ?_ ?_
    · exact UnipotentFixedVector.topBdd (𝒳.inf π) Q.bare 𝒜' ℬ' _ (fun j => Submodule.comap_subtype_self _) _
    · exact FixedSubmoduleBoundedness.goodFlat hCalc hCoef hHS hUG h0 hI hF hp _ _ (fun j => Submodule.mkQ_map_self _) rfl hS₃
  exact ⟨fun i j => (key i).1 i j, fun i j hj => (key i).2 i j hj⟩

end Classicality

end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace KernelRepresentationMaps
section gen
variable {S G : Type} [CommRing S] [Group G]
def repKernel {M M' : Rep.{0} S G} (u : M ⟶ M') : Rep.{0} S G := Rep.of (X := LinearMap.ker u.hom.toLinearMap)
  { toFun := fun g => (M.ρ g).restrict (fun x hx => by
      have hx' : u.hom x = 0 := hx
      show u.hom (M.ρ g x) = 0
      rw [Rep.hom_comm_apply, hx', map_zero])
    map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
    map_mul' := fun g h => LinearMap.ext fun x => Subtype.ext (by simp) }
def repKernelIncl {M M' : Rep.{0} S G} (u : M ⟶ M') : repKernel u ⟶ M := Rep.ofHom
  ⟨(LinearMap.ker u.hom.toLinearMap).subtype, fun g => LinearMap.ext fun x => rfl⟩
def repRange {M M' : Rep.{0} S G} (u : M ⟶ M') : Rep.{0} S G := Rep.of (X := LinearMap.range u.hom.toLinearMap)
  { toFun := fun g => (M'.ρ g).restrict (fun x hx => by
      obtain ⟨y, rfl⟩ := hx
      exact ⟨M.ρ g y, Rep.hom_comm_apply u g y⟩)
    map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
    map_mul' := fun g h => LinearMap.ext fun x => Subtype.ext (by simp) }
def repRangeRestrict {M M' : Rep.{0} S G} (u : M ⟶ M') : M ⟶ repRange u := Rep.ofHom
  ⟨u.hom.toLinearMap.rangeRestrict, fun g => LinearMap.ext fun x => Subtype.ext (Rep.hom_comm_apply u g x)⟩
def repRangeToKernel {M M' M'' : Rep.{0} S G} (u : M ⟶ M') (v : M' ⟶ M'') (h : ∀ x, v.hom (u.hom x) = 0) : repRange u ⟶ repKernel v :=
  Rep.ofHom ⟨LinearMap.codRestrict _ (LinearMap.range u.hom.toLinearMap).subtype (fun x => by
      obtain ⟨y, hy⟩ := x.2
      show v.hom x.1 = 0
      rw [← hy]; exact h y), fun g => LinearMap.ext fun x => rfl⟩
end gen
section gen2
variable {S G : Type} [CommRing S] [Group G]
def repKernelLift {M M' M'' : Rep.{0} S G} (u : M ⟶ M') (v : M' ⟶ M'') (h : ∀ x, v.hom (u.hom x) = 0) : M ⟶ repKernel v :=
  Rep.ofHom ⟨LinearMap.codRestrict _ u.hom.toLinearMap h, fun g => LinearMap.ext fun x => Subtype.ext (Rep.hom_comm_apply u g x)⟩
def repKernelMap {M₁ M₂ N₁ N₂ : Rep.{0} S G} (u : M₁ ⟶ M₂) (v : N₁ ⟶ N₂) (a : M₁ ⟶ N₁) (c : M₂ ⟶ N₂)
    (h : ∀ x, c.hom (u.hom x) = v.hom (a.hom x)) : repKernel u ⟶ repKernel v :=
  Rep.ofHom ⟨LinearMap.codRestrict _ (a.hom.toLinearMap ∘ₗ (LinearMap.ker u.hom.toLinearMap).subtype) (fun x => by
      show v.hom (a.hom x.1) = 0
      rw [← h]; exact (congrArg c.hom (x.2 : u.hom x.1 = 0)).trans (map_zero _)),
    fun g => LinearMap.ext fun x => Subtype.ext (Rep.hom_comm_apply a g x.1)⟩
def repRangeMap {M₁ M₂ N₁ N₂ : Rep.{0} S G} (u : M₁ ⟶ M₂) (v : N₁ ⟶ N₂) (a : M₁ ⟶ N₁) (c : M₂ ⟶ N₂)
    (h : ∀ x, c.hom (u.hom x) = v.hom (a.hom x)) : repRange u ⟶ repRange v :=
  Rep.ofHom ⟨LinearMap.codRestrict _ (c.hom.toLinearMap ∘ₗ (LinearMap.range u.hom.toLinearMap).subtype) (fun x => by
      obtain ⟨y, hy⟩ := x.2
      exact ⟨a.hom y, by show v.hom (a.hom y) = c.hom x.1; rw [← hy, ← h]; rfl⟩),
    fun g => LinearMap.ext fun x => Subtype.ext (Rep.hom_comm_apply c g x.1)⟩
end gen2
section toDualNumberHom
variable {S Γ Γ' : Type} [CommRing S] [Group Γ] [Group Γ'] {π : Γ →* Γ'} {s : Γ' →* Γ} (hs : ∀ g, π (s g) = g)
def kAct (p : Γ) (u : π.ker) : π.ker := ⟨p * u * (s (π p))⁻¹, by
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hs, MonoidHom.mem_ker.1 u.2, mul_one, mul_inv_cancel]⟩
theorem kAct_val (p : Γ) (u : π.ker) : (kAct hs p u : Γ) = p * u * (s (π p))⁻¹ := rfl
theorem kAct_one (u : π.ker) : kAct hs 1 u = u := Subtype.ext (by simp [kAct_val])
theorem kAct_mul (p q : Γ) (u : π.ker) : kAct hs (p * q) u = kAct hs p (kAct hs q u) :=
  Subtype.ext (by simp [kAct_val, mul_assoc])
variable (N : Rep.{0} S Γ)
def jRep (b : ℕ) : Rep.{0} S Γ := Rep.of (X := (Fin (b + 1) → π.ker) → N.V)
  { toFun := fun p =>
      { toFun := fun f x => N.ρ p (f fun i => kAct hs p⁻¹ (x i))
        map_add' := fun f g => funext fun x => map_add _ _ _
        map_smul' := fun c f => funext fun x => map_smul _ _ _ }
    map_one' := LinearMap.ext fun f => funext fun x => by
      show N.ρ 1 (f fun i => kAct hs 1⁻¹ (x i)) = f x
      simp [kAct_one]
    map_mul' := fun p q => LinearMap.ext fun f => funext fun x => by
      show N.ρ (p * q) (f fun i => kAct hs (p * q)⁻¹ (x i)) =
        N.ρ p (N.ρ q (f fun i => kAct hs q⁻¹ (kAct hs p⁻¹ (x i))))
      simp only [mul_inv_rev, kAct_mul, map_mul, Module.End.mul_apply] }
theorem jRep_ρ (b : ℕ) (p : Γ) (f : (Fin (b + 1) → π.ker) → N.V) (x) :
    (jRep hs N b).ρ p f x = N.ρ p (f fun i => kAct hs p⁻¹ (x i)) := rfl
def alternatingSumLinear (b : ℕ) : ((Fin (b + 1) → π.ker) → N.V) →ₗ[S] ((Fin (b + 2) → π.ker) → N.V) where
  toFun f := IntegralDuality.alternatingFaceSum (b + 1) f
  map_add' f g := funext fun x => by simp [IntegralDuality.alternatingFaceSum, Finset.sum_add_distrib]
  map_smul' c f := funext fun x => by simp [IntegralDuality.alternatingFaceSum, Finset.smul_sum, smul_comm c]
def jD (b : ℕ) : jRep hs N b ⟶ jRep hs N (b + 1) := Rep.ofHom ⟨alternatingSumLinear N b, fun p => LinearMap.ext fun f => funext fun x => by
  show IntegralDuality.alternatingFaceSum (b + 1) (fun y => N.ρ p (f fun i => kAct hs p⁻¹ (y i))) x =
    N.ρ p (IntegralDuality.alternatingFaceSum (b + 1) f fun i => kAct hs p⁻¹ (x i))
  simp only [IntegralDuality.alternatingFaceSum, map_sum, map_zsmul]⟩
theorem jD_hom_eq_altS (b : ℕ) (f : (Fin (b + 1) → π.ker) → N.V) : (jD hs N b).hom f = IntegralDuality.alternatingFaceSum (b + 1) f := rfl
theorem jD_comp_jD_eq_zero (b : ℕ) (f) : (jD hs N (b + 1)).hom ((jD hs N b).hom f) = 0 := IntegralDuality.alternatingFaceSum_alternatingFaceSum (b + 1) f
def zRep (b : ℕ) : Rep.{0} S Γ := repKernel (jD hs N b)
end toDualNumberHom
section cres
variable {S Γ Γ' : Type} [CommRing S] [Group Γ] [Group Γ'] (π : Γ →* Γ') (s : Γ' →* Γ) (N : Rep.{0} S Γ)
def cRep (b : ℕ) : Rep.{0} S Γ' := Rep.of (X := (uC π N).X b)
  { toFun := fun g => (uM π (𝟙 N) (s g)).f b
    map_one' := LinearMap.ext fun v => Subtype.ext (funext fun y => by
      refine (conjugationCochainMap_val π (𝟙 N) (s 1) b v y).trans ?_
      simp [cjK])
    map_mul' := fun g h => LinearMap.ext fun v => Subtype.ext (funext fun y => by
      refine (conjugationCochainMap_val π (𝟙 N) _ b v y).trans (Eq.trans ?_ (conjugationCochainMap_val π (𝟙 N) (s g) b _ y).symm)
      rw [conjugationCochainMap_val]
      simp [cjK]) }
def cD (b : ℕ) : cRep π s N b ⟶ cRep π s N (b + 1) :=
  Rep.ofHom ⟨(uC π N).d b, fun g => LinearMap.ext fun v => ((uM π (𝟙 N) (s g)).comm b v).symm⟩
theorem cD_comp_cD_eq_zero (b : ℕ) (v) : (cD π s N (b + 1)).hom ((cD π s N b).hom v) = 0 := (uC π N).dd b v
def aRep (b : ℕ) : Rep.{0} S Γ' := repKernel (cD π s N b)
def bRep (b : ℕ) : Rep.{0} S Γ' := repRange (cD π s N b)
def cocycleInclusion (b : ℕ) : aRep π s N b ⟶ cRep π s N b := repKernelIncl (cD π s N b)
def cbM (b : ℕ) : cRep π s N b ⟶ bRep π s N b := repRangeRestrict (cD π s N b)
def baM (b : ℕ) : bRep π s N b ⟶ aRep π s N (b + 1) := repRangeToKernel (cD π s N b) (cD π s N (b + 1)) (cD_comp_cD_eq_zero π s N b)
def ahM (b : ℕ) : aRep π s N (b + 1) ⟶ uH π s N (b + 1) :=
  Rep.ofHom ⟨Submodule.mkQ (((uC π N).B (b + 1)).submoduleOf (LinearMap.ker ((uC π N).d (b + 1)))),
    fun g => LinearMap.ext fun v => rfl⟩
end cres
section infl
variable {S Γ Γ' : Type} [CommRing S] [Group Γ] [Group Γ'] {π : Γ →* Γ'} {s : Γ' →* Γ} (hs : ∀ g, π (s g) = g)
  (N : Rep.{0} S Γ)
def icC (b : ℕ) : Rep.res π (cRep π s N b) ⟶ jRep hs N b := Rep.ofHom
  ⟨Submodule.subtype _, fun γ => LinearMap.ext fun v => funext fun x => by
    show ((uM π (𝟙 N) (s (π γ))).f b v).1 x = N.ρ γ (v.1 fun i => kAct hs γ⁻¹ (x i))
    have k0 : γ⁻¹ * s (π γ) ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hs, inv_mul_cancel]
    have e : (fun i => kAct hs γ⁻¹ (x i)) = (⟨_, k0⟩ : π.ker) • fun i => cjK π (s (π γ)) (x i) :=
      funext fun i => Subtype.ext (by simp [kAct_val, cjK, mul_assoc])
    refine (conjugationCochainMap_val π (𝟙 N) (s (π γ)) b v x).trans ?_
    rw [e, v.2.1]
    show N.ρ (s (π γ)) _ = N.ρ γ (N.ρ (γ⁻¹ * s (π γ)) _)
    conv_rhs => rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
    rfl⟩
theorem cochainInflation_val (b : ℕ) (v : (uC π N).X b) : (icC hs N b).hom v = v.1 := rfl
end infl
section fnc
variable {S Γ Γ' : Type} [CommRing S] [Group Γ] [Group Γ'] {π : Γ →* Γ'} {s : Γ' →* Γ} (hs : ∀ g, π (s g) = g)
  {N N' : Rep.{0} S Γ} (u : N ⟶ N')
def jMap (b : ℕ) : jRep hs N b ⟶ jRep hs N' b := Rep.ofHom
  ⟨{ toFun := fun f x => u.hom (f x), map_add' := fun f g => funext fun x => map_add _ _ _,
      map_smul' := fun c f => funext fun x => map_smul _ _ _ },
    fun p => LinearMap.ext fun f => funext fun x => Rep.hom_comm_apply u p _⟩
theorem jMap_val (b : ℕ) (f : (Fin (b + 1) → π.ker) → N.V) (x) : (jMap hs u b).hom f x = u.hom (f x) := rfl
theorem jMap_comm_differential (b : ℕ) (f) : (jMap hs u (b + 1)).hom ((jD hs N b).hom f) = (jD hs N' b).hom ((jMap hs u b).hom f) :=
  funext fun x => by
    show u.hom (IntegralDuality.alternatingFaceSum (b + 1) f x) = IntegralDuality.alternatingFaceSum (b + 1) (fun y => u.hom (f y)) x
    simp only [IntegralDuality.alternatingFaceSum, map_sum, map_zsmul]
def zMap (b : ℕ) : zRep hs N b ⟶ zRep hs N' b := repKernelMap _ _ (jMap hs u b) (jMap hs u (b + 1)) (jMap_comm_differential hs u b)
variable (π s) in
def unipotentCochainLinearMap (b : ℕ) : (uC π N).X b →ₗ[S] (uC π N').X b where
  toFun v := ⟨fun y => u.hom (v.1 y), fun k y => by
      show u.hom (v.1 (k • y)) = N'.ρ k (u.hom (v.1 y))
      rw [v.2.1]; exact Rep.hom_comm_apply u _ _,
    fun y h => absurd h (by simp [IntegralDuality.InvariantDownwardFamily.all, IntegralDuality.InvariantDownwardFamily.emp])⟩
  map_add' v w := Subtype.ext (funext fun y => map_add _ _ _)
  map_smul' c v := Subtype.ext (funext fun y => map_smul _ _ _)
variable (π s) in
def cMap (b : ℕ) : cRep π s N b ⟶ cRep π s N' b := Rep.ofHom ⟨unipotentCochainLinearMap π u b, fun g => LinearMap.ext fun v =>
  Subtype.ext (funext fun y => by
    refine (congrArg u.hom (conjugationCochainMap_val π (𝟙 N) (s g) b v y)).trans ((Rep.hom_comm_apply u _ _).trans ?_)
    exact (conjugationCochainMap_val π (𝟙 N') (s g) b (unipotentCochainLinearMap π u b v) y).symm)⟩
theorem cMap_val (b : ℕ) (v : (uC π N).X b) (y) : ((cMap π s u b).hom v).1 y = u.hom (v.1 y) := rfl
theorem cMap_comm_differential (b : ℕ) (v : (uC π N).X b) : (cMap π s u (b + 1)).hom ((cD π s N b).hom v) = (cD π s N' b).hom ((cMap π s u b).hom v) :=
  Subtype.ext (funext fun y => by
    show u.hom ((IntegralDuality.dCo _ _ _ b v).1 y) = (IntegralDuality.dCo _ _ _ b (unipotentCochainLinearMap π u b v)).1 y
    refine (congrArg u.hom (IntegralDuality.dCo_val _ _ _ b v y)).trans (Eq.trans ?_ (IntegralDuality.dCo_val _ _ _ b (unipotentCochainLinearMap π u b v) y).symm)
    split_ifs
    · simp only [IntegralDuality.alternatingFaceSum, map_sum, map_zsmul]
      rfl
    · exact map_zero _)
def aMap (b : ℕ) : aRep π s N b ⟶ aRep π s N' b := repKernelMap _ _ (cMap π s u b) (cMap π s u (b + 1)) (cMap_comm_differential u b)
def bMap (b : ℕ) : bRep π s N b ⟶ bRep π s N' b := repRangeMap _ _ (cMap π s u b) (cMap π s u (b + 1)) (cMap_comm_differential u b)
end fnc
section tow
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {Γ Γ' : Type} [Group Γ] [Group Γ'] {π : Γ →* Γ'} {s : Γ' →* Γ}
  (hs : ∀ g, π (s g) = g) (𝒩 : RepTower R Γ)
def jRepTower (b : ℕ) : RepTower R Γ where
  N n i := jRep hs (𝒩.N n i) b
  tr n _ _ h := jMap hs (𝒩.tr n h) b
  tr_id n i v := funext fun (x : Fin (b + 1) → π.ker) => 𝒩.tr_id n i _
  tr_tr n _ _ _ h h' v := funext fun (x : Fin (b + 1) → π.ker) => 𝒩.tr_tr n h h' _
def zTw (b : ℕ) : RepTower R Γ where
  N n i := zRep hs (𝒩.N n i) b
  tr n _ _ h := zMap hs (𝒩.tr n h) b
  tr_id n i v := Subtype.ext (funext fun (x : Fin (b + 1) → π.ker) => 𝒩.tr_id n i _)
  tr_tr n _ _ _ h h' v := Subtype.ext (funext fun (x : Fin (b + 1) → π.ker) => 𝒩.tr_tr n h h' _)
variable (π s)
def cTw (b : ℕ) : RepTower R Γ' where
  N n i := cRep π s (𝒩.N n i) b
  tr n _ _ h := cMap π s (𝒩.tr n h) b
  tr_id n i v := Subtype.ext (funext fun (x : Fin (b + 1) → π.ker) => 𝒩.tr_id n i _)
  tr_tr n _ _ _ h h' v := Subtype.ext (funext fun (x : Fin (b + 1) → π.ker) => 𝒩.tr_tr n h h' _)
def aTw (b : ℕ) : RepTower R Γ' where
  N n i := aRep π s (𝒩.N n i) b
  tr n _ _ h := aMap (𝒩.tr n h) b
  tr_id n i v := Subtype.ext (Subtype.ext (funext fun (x : Fin (b + 1) → π.ker) => 𝒩.tr_id n i _))
  tr_tr n _ _ _ h h' v := Subtype.ext (Subtype.ext (funext fun (x : Fin (b + 1) → π.ker) => 𝒩.tr_tr n h h' _))
def bTw (b : ℕ) : RepTower R Γ' where
  N n i := bRep π s (𝒩.N n i) b
  tr n _ _ h := bMap (𝒩.tr n h) b
  tr_id n i v := Subtype.ext (Subtype.ext (funext fun (x : Fin (b + 2) → π.ker) => 𝒩.tr_id n i _))
  tr_tr n _ _ _ h h' v := Subtype.ext (Subtype.ext (funext fun (x : Fin (b + 2) → π.ker) => 𝒩.tr_tr n h h' _))
end tow
end KernelRepresentationMaps
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ConstantCochainBijection
open KernelRepresentationMaps
section
variable {S Γ Γ' : Type} [CommRing S] [Group Γ] [Group Γ'] {π : Γ →* Γ'} {s : Γ' →* Γ} (hs : ∀ g, π (s g) = g)
  (N : Rep.{0} S Γ)
theorem alternatingSum_one {V : Type} [AddCommGroup V] (f : (Fin 1 → π.ker) → V) (a b : π.ker) :
    IntegralDuality.alternatingFaceSum 1 f ![a, b] = f (fun _ => b) - f (fun _ => a) := by
  have e0 : (fun j : Fin 1 => (![a, b] : Fin 2 → π.ker) ((0 : Fin 2).succAbove j)) = fun _ => b :=
    funext fun j => by rw [Subsingleton.elim j 0]; rfl
  have e1 : (fun j : Fin 1 => (![a, b] : Fin 2 → π.ker) ((1 : Fin 2).succAbove j)) = fun _ => a :=
    funext fun j => by rw [Subsingleton.elim j 0]; rfl
  show ∑ i : Fin 2, ((-1 : ℤ) ^ (i : ℕ)) • f (fun j => ![a, b] (i.succAbove j)) = _
  simp only [Fin.sum_univ_two, e0, e1]
  simp [sub_eq_add_neg]
variable {N} in
theorem cst (f : (Fin 1 → π.ker) → N.V) (hf : IntegralDuality.alternatingFaceSum 1 f = 0) (x y : Fin 1 → π.ker) : f x = f y := by
  have h : IntegralDuality.alternatingFaceSum 1 f ![y 0, x 0] = 0 := congrFun hf _
  rw [alternatingSum_one] at h
  have ex : x = fun _ => x 0 := funext fun j => by rw [Subsingleton.elim j 0]
  have ey : y = fun _ => y 0 := funext fun j => by rw [Subsingleton.elim j 0]
  rw [ex, ey]
  exact sub_eq_zero.1 h
def constantCocycle : N ⟶ zRep hs N 0 := Rep.ofHom
  ⟨{ toFun := fun v => ⟨fun _ => v, by
        show IntegralDuality.alternatingFaceSum 1 (fun _ => v) = 0
        funext x
        simp [IntegralDuality.alternatingFaceSum, Fin.sum_univ_two]⟩
     map_add' := fun v w => rfl
     map_smul' := fun c v => rfl }, fun p => LinearMap.ext fun v => rfl⟩
def evC : zRep hs N 0 ⟶ N := Rep.ofHom
  ⟨{ toFun := fun x => x.1 fun _ => 1
     map_add' := fun v w => rfl
     map_smul' := fun c v => rfl }, fun p => LinearMap.ext fun x =>
    congrArg (N.ρ p) (cst x.1 x.2 _ _)⟩
theorem eval_constantCocycle (v : N.V) : (evC hs N).hom ((constantCocycle hs N).hom v) = v := rfl
theorem constantCocycle_eval (x : zRep hs N 0) : (constantCocycle hs N).hom ((evC hs N).hom x) = x :=
  Subtype.ext (funext fun y => cst x.1 x.2 _ _)
def cocycleInflation (b : ℕ) : Rep.res π (aRep π s N b) ⟶ zRep hs N b := Rep.ofHom
  ⟨LinearMap.codRestrict _ ((icC hs N b).hom.toLinearMap ∘ₗ (cocycleInclusion π s N b).hom.toLinearMap) (fun x => by
      show IntegralDuality.alternatingFaceSum (b + 1) x.1.1 = 0
      funext y
      have h : (IntegralDuality.dCo (Γ := π.ker) (Y := π.ker) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (Rep.res π.ker.subtype N) b x.1).1 y = 0 :=
        congrArg (fun v => v.1 y) (x.2 : (cD π s N b).hom x.1 = 0)
      have e := (IntegralDuality.dCo_val IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (Rep.res π.ker.subtype N) b x.1 y).trans (if_pos trivial)
      exact e.symm.trans h),
    fun γ => LinearMap.ext fun x => Subtype.ext (Rep.hom_comm_apply (icC hs N b) γ x.1)⟩
theorem cocycleInflation_val (b : ℕ) (x : aRep π s N b) : ((cocycleInflation hs N b).hom x).1 = x.1.1 := rfl
theorem cocycleInflation_injective (b : ℕ) : Function.Injective (cocycleInflation hs N b).hom := fun x y h => by
  have h' : ((cocycleInflation hs N b).hom x).1 = ((cocycleInflation hs N b).hom y).1 := congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext h')
variable (π s) in
def zerothCohomologyToCocycles : uH π s N 0 ⟶ aRep π s N 0 := Rep.ofHom
  ⟨Submodule.liftQ _ (LinearMap.id : LinearMap.ker ((uC π N).d 0) →ₗ[S] LinearMap.ker ((uC π N).d 0)) (fun x hx => by
      have : (x : (uC π N).X 0) ∈ (⊥ : Submodule S ((uC π N).X 0)) := hx
      exact Subtype.ext ((Submodule.mem_bot S).1 this)),
    fun g => LinearMap.ext fun q => by
      induction q using Submodule.Quotient.induction_on with
      | H v => rfl⟩
theorem zerothCohomologyToCocycles_bijective : Function.Bijective (zerothCohomologyToCocycles π s N).hom := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun q hq => ?_, fun x => ⟨Submodule.Quotient.mk x, rfl⟩⟩
  induction q using Submodule.Quotient.induction_on with
  | H v =>
    have : v = 0 := hq
    rw [this]
    rfl
end
end ConstantCochainBijection
end Classicality
end
end
section

open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace UnipotentCohomologyStatements
namespace LatticeAntisymmetrisation

theorem hp_zero {G : Type} [Group G] {n : ℕ} (f : Fin n → G) : prefixProduct f 0 = 1 := by simp [prefixProduct]

theorem hp_succ {G : Type} [Group G] {n : ℕ} (f : Fin n → G) (j : Fin n) :
    prefixProduct f j.succ = prefixProduct f (Fin.castSucc j) * f j := by
  simp [prefixProduct, List.take_add_one]

theorem hp_succ' {G : Type} [Group G] {n : ℕ} (f : Fin (n + 1) → G) (j : Fin (n + 1)) :
    prefixProduct f j.succ = f 0 * prefixProduct (Fin.tail f) j := by
  simp [prefixProduct]
  rfl

theorem hp_init {G : Type} [Group G] {n : ℕ} {f : Fin (n + 1) → G} (i : Fin (n + 1)) :
    prefixProduct (Fin.init f) i = prefixProduct f i.castSucc :=
  i.inductionOn (by simp [hp_zero]) fun i hi => by simp_all [Fin.init, hp_succ]

theorem prefixProduct_eq_prod_filter {G : Type} [CommGroup G] {n : ℕ} (f : Fin n → G) (j : Fin (n + 1)) :
    prefixProduct f j = ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < j.val), f i := by
  induction j using Fin.induction with
  | zero => simp [hp_zero]
  | succ j ih =>
    rw [hp_succ, ih]
    have hs : Finset.univ.filter (fun i : Fin n => i.val < j.succ.val) =
        insert j (Finset.univ.filter (fun i : Fin n => i.val < (Fin.castSucc j).val)) := by
      ext i; simp [Fin.ext_iff]; omega
    rw [hs, Finset.prod_insert (by simp), mul_comm]

theorem prefixProduct_swap {G : Type} [Group G] (hc : ∀ x y : G, x * y = y * x) {n : ℕ} (f : Fin n → G) (a c : Fin n)
    (j : Fin (n + 1)) (h : a.val < j.val ↔ c.val < j.val) :
    prefixProduct (fun i => f (Equiv.swap a c i)) j = prefixProduct f j := by
  letI : CommGroup G := { ‹Group G› with mul_comm := hc }
  have key : ∀ i, ((Equiv.swap a c) i).val < j.val ↔ i.val < j.val := by
    intro i
    by_cases ha : i = a
    · subst ha; rw [Equiv.swap_apply_left]; exact h.symm
    · by_cases hc' : i = c
      · subst hc'; rw [Equiv.swap_apply_right]; exact h
      · rw [Equiv.swap_apply_of_ne_of_ne ha hc']
  rw [prefixProduct_eq_prod_filter, prefixProduct_eq_prod_filter]
  refine Finset.prod_nbij' (Equiv.swap a c) (Equiv.swap a c) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (key i).2 hi
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (key i).2 hi
  · intro i _; simp
  · intro i _; simp
  · intro i _; rfl

theorem face_mid {G X : Type} [Group G] [AddCommGroup X] (hc : ∀ x y : G, x * y = y * x) {b : ℕ}
    (g : (Fin (b + 1) → G) → X) (γ : Fin (b + 1) → G) (k : Fin b) :
    ∑ τ : Equiv.Perm (Fin (b + 1)), ((Equiv.Perm.sign τ : ℤˣ) : ℤ) • (-1 : ℤ) ^ ((k.castSucc.succ : Fin (b + 2)) : ℕ) •
      g (fun j => prefixProduct (fun j => γ (τ j)) (k.castSucc.succ.succAbove j)) = 0 := by
  have hne : (k.castSucc : Fin (b + 1)) ≠ k.succ := by simp [Fin.ext_iff]
  refine Finset.sum_involution (fun τ _ => τ * Equiv.swap (k.castSucc : Fin (b + 1)) k.succ) ?_ ?_
    (fun _ _ => Finset.mem_univ _) ?_
  · intro τ _
    have hv : (fun j => prefixProduct (fun j => γ ((τ * Equiv.swap (k.castSucc : Fin (b + 1)) k.succ) j))
        (k.castSucc.succ.succAbove j)) =
        (fun j => prefixProduct (fun j => γ (τ j)) (k.castSucc.succ.succAbove j)) := by
      funext j
      refine prefixProduct_swap hc (fun j => γ (τ j)) _ _ _ ?_
      have h1 := Fin.succAbove_ne k.castSucc.succ j
      have h2 : ((k.castSucc.succ.succAbove j : Fin (b + 2)) : ℕ) ≠ (k : ℕ) + 1 := by
        intro h; apply h1; ext; simp [h]
      simp only [Fin.val_castSucc, Fin.val_succ]; omega
    rw [hv, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne]
    simp
  · intro τ _ _ h
    exact hne (Equiv.swap_eq_one_iff.mp (mul_eq_left.mp h))
  · intro τ _
    simp [mul_assoc]

theorem face_ends {G X : Type} [Group G] [AddCommGroup X] {b : ℕ} (S : G → Prop)
    (g : (Fin (b + 1) → G) → X) (hg : ∀ u, S u → ∀ x : Fin (b + 1) → G, g (fun i => u * x i) = g x)
    (γ : Fin (b + 1) → G) (hγ : ∀ j, S (γ j)) :
    ∑ τ : Equiv.Perm (Fin (b + 1)), ((Equiv.Perm.sign τ : ℤˣ) : ℤ) • (-1 : ℤ) ^ ((0 : Fin (b + 2)) : ℕ) •
      g (fun j => prefixProduct (fun j => γ (τ j)) ((0 : Fin (b + 2)).succAbove j)) +
    ∑ τ : Equiv.Perm (Fin (b + 1)), ((Equiv.Perm.sign τ : ℤˣ) : ℤ) • (-1 : ℤ) ^ (((Fin.last b).succ : Fin (b + 2)) : ℕ) •
      g (fun j => prefixProduct (fun j => γ (τ j)) ((Fin.last b).succ.succAbove j)) = 0 := by
  have h0 : ∀ τ : Equiv.Perm (Fin (b + 1)),
      g (fun j => prefixProduct (fun j => γ (τ j)) ((0 : Fin (b + 2)).succAbove j)) =
      g (fun j => prefixProduct (fun j => γ (τ (Fin.succ j))) j) := by
    intro τ
    refine Eq.trans ?_ (hg _ (hγ (τ 0)) _)
    congr 1; funext j
    rw [Fin.succAbove_zero, hp_succ']; rfl
  have hL : ∀ τ : Equiv.Perm (Fin (b + 1)),
      g (fun j => prefixProduct (fun j => γ (τ j)) ((Fin.last b).succ.succAbove j)) =
      g (fun j => prefixProduct (fun j => γ (τ (Fin.castSucc j))) j) := by
    intro τ
    congr 1; funext j
    rw [Fin.succ_last, Fin.succAbove_last, ← hp_init]; rfl
  have hrot : ∀ j : Fin b, finRotate (b + 1) (Fin.castSucc j) = Fin.succ j := by
    intro j; ext
    rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last j).ne]; simp
  have hB : ∑ τ : Equiv.Perm (Fin (b + 1)), ((Equiv.Perm.sign τ : ℤˣ) : ℤ) •
      g (fun j => prefixProduct (fun j => γ (τ (Fin.castSucc j))) j) = (-1 : ℤ) ^ b •
      ∑ τ : Equiv.Perm (Fin (b + 1)), ((Equiv.Perm.sign τ : ℤˣ) : ℤ) •
      g (fun j => prefixProduct (fun j => γ (τ (Fin.succ j))) j) := by
    rw [← Equiv.sum_comp (Equiv.mulRight (finRotate (b + 1))), Finset.smul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Equiv.coe_mulRight, Equiv.Perm.sign_mul, sign_finRotate, Equiv.Perm.mul_apply, hrot,
      Nat.add_sub_cancel]
    rw [Units.val_mul, mul_comm, mul_smul]
    simp
  simp only [h0, hL]
  have e2 : ∑ τ : Equiv.Perm (Fin (b + 1)), ((Equiv.Perm.sign τ : ℤˣ) : ℤ) • (-1 : ℤ) ^ (((Fin.last b).succ : Fin (b + 2)) : ℕ) •
      g (fun j => prefixProduct (fun j => γ (τ (Fin.castSucc j))) j) = (-1 : ℤ) ^ (b + 1) •
      ∑ τ : Equiv.Perm (Fin (b + 1)), ((Equiv.Perm.sign τ : ℤˣ) : ℤ) •
      g (fun j => prefixProduct (fun j => γ (τ (Fin.castSucc j))) j) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [smul_comm]; simp
  rw [e2, hB, smul_smul, ← pow_add, Odd.neg_one_pow (⟨b, by ring⟩ : Odd (b + 1 + b))]
  simp

theorem alt_cobd {G X : Type} [Group G] [AddCommGroup X] (hc : ∀ x y : G, x * y = y * x) {b : ℕ} (S : G → Prop)
    (g : (Fin (b + 1) → G) → X) (hg : ∀ u, S u → ∀ x : Fin (b + 1) → G, g (fun i => u * x i) = g x)
    (γ : Fin (b + 1) → G) (hγ : ∀ j, S (γ j)) : antisymmetrise (IntegralDuality.alternatingFaceSum (b + 1) g) γ = 0 := by
  unfold antisymmetrise IntegralDuality.alternatingFaceSum
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm, Fin.sum_univ_succ, Fin.sum_univ_castSucc,
    Finset.sum_eq_zero (fun k _ => face_mid hc g γ k), zero_add]
  exact face_ends S g hg γ hγ

theorem mul_comm_of_isRationalLattice {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {ρ : ℕ} {Y : G → Fin ρ → ℚ_[p]} (hQ : IsRationalLattice Y) :
    ∀ x y : G, x * y = y * x := by
  obtain ⟨e, -, -, -⟩ := hQ
  intro x y
  have := congrArg e (mul_comm (e.symm x) (e.symm y))
  simpa using this

theorem alt_z : T.AntisymmetrizationKillsCoboundaries := by
  intro p _ G T X _ _ _ _ ρ a Y k hQ hk b w hw γ z hz
  have hd : alternatingFormOfCoeffs a (0 : Subs ρ b → X) z = 0 := by simp [alternatingFormOfCoeffs]
  rw [hd]
  cases b with
  | zero =>
    have hw' : w = 0 := hw
    subst hw'
    simp [antisymmetrise]
  | succ b =>
    obtain ⟨g, hg, rfl⟩ := hw
    refine alt_cobd (mul_comm_of_isRationalLattice hQ) (fun u => HasIntegralCoordinates (Y u)) g (fun u hu x => hg u hu x) γ ?_
    intro j i
    rw [hz j i]
    exact PadicInt.norm_le_one (z j i)

end LatticeAntisymmetrisation
end UnipotentCohomologyStatements
end Classicality
end
end
section

open Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace UnipotentCohomologyStatements
namespace IndicatorMinorDensity

def ind (p : ℕ) [Fact p.Prime] {ρ b : ℕ} (I : Subs ρ b) : Fin b → Fin ρ → ℤ_[p] :=
  fun j i => if i = I.1.orderEmbOfFin I.2 j then 1 else 0

theorem minor_ind_eq_ite {p : ℕ} [Fact p.Prime] {ρ b : ℕ} (I J : Subs ρ b) :
    columnMinor₂ (ind p I) J = if J = I then 1 else 0 := by
  unfold columnMinor₂ ind
  split_ifs with h
  · subst h
    have h1 : (Matrix.of fun j i => if J.1.orderEmbOfFin J.2 i = J.1.orderEmbOfFin J.2 j then (1 : ℤ_[p]) else 0)
        = 1 := by
      ext j i; simp [Matrix.one_apply, eq_comm]
    rw [h1, Matrix.det_one]
  · have hx : ∃ x ∈ I.1, x ∉ J.1 := by
      by_contra hn
      push Not at hn
      exact h (Subtype.ext (Finset.eq_of_subset_of_card_le hn (by rw [I.2, J.2])).symm)
    obtain ⟨x, hxI, hxJ⟩ := hx
    have hr : x ∈ Set.range (I.1.orderEmbOfFin I.2) := by rw [Finset.range_orderEmbOfFin]; exact hxI
    obtain ⟨j, rfl⟩ := hr
    refine Matrix.det_eq_zero_of_row_eq_zero j fun i => ?_
    simp only [Matrix.of_apply]
    rw [if_neg]
    intro h'
    exact hxJ (h' ▸ Finset.orderEmbOfFin_mem J.1 J.2 i)

theorem dsum_ind_eq_apply {p : ℕ} [Fact p.Prime] {T X : Type} [CommRing T] [AddCommGroup X] [Module T X] {ρ b : ℕ}
    (a : ℤ_[p] →+* T) (f : Subs ρ b → X) (I : Subs ρ b) : alternatingFormOfCoeffs a f (ind p I) = f I := by
  simp [alternatingFormOfCoeffs, minor_ind_eq_ite]

theorem det_cong {p : ℕ} [Fact p.Prime] {b : ℕ} (A B : Matrix (Fin b) (Fin b) ℤ_[p]) (q : ℤ_[p])
    (h : ∀ i j, q ∣ A i j - B i j) : q ∣ A.det - B.det := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (h i j))

theorem alternatingFormOfCoeffs_congr_of_dvd {p : ℕ} [Fact p.Prime] {T X : Type} [CommRing T] [AddCommGroup X] [Module T X] {ρ b k : ℕ}
    (a : ℤ_[p] →+* T) (hk : ∀ v : X, (p : T) ^ k • v = 0) (z z' : Fin b → Fin ρ → ℤ_[p])
    (h : ∀ j i, (p : ℤ_[p]) ^ k ∣ z' j i - z j i) (f : Subs ρ b → X) : alternatingFormOfCoeffs a f z' = alternatingFormOfCoeffs a f z := by
  unfold alternatingFormOfCoeffs
  refine Finset.sum_congr rfl fun I _ => ?_
  obtain ⟨c, hc⟩ := det_cong (Matrix.of fun j i => z' j (I.1.orderEmbOfFin I.2 i))
    (Matrix.of fun j i => z j (I.1.orderEmbOfFin I.2 i)) _ fun j i => h j (I.1.orderEmbOfFin I.2 i)
  have e : columnMinor₂ z' I = columnMinor₂ z I + (p : ℤ_[p]) ^ k * c := by
    unfold columnMinor₂; rw [← hc]; ring
  rw [e, map_add, add_smul, map_mul, map_pow, map_natCast, mul_smul, hk, add_zero]

theorem dense_pt {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {ρ : ℕ} {Y : G → Fin ρ → ℚ_[p]} (hQ : IsRationalLattice Y)
    (zt : Fin ρ → ℤ_[p]) (M : ℕ) :
    ∃ (g : G) (z' : Fin ρ → ℤ_[p]), (∀ i, Y g i = z' i) ∧ ∀ i, (p : ℤ_[p]) ^ M ∣ z' i - zt i := by
  obtain ⟨e, B, hB, hY⟩ := hQ
  set w : Fin ρ → ℚ_[p] := B⁻¹ *ᵥ (fun i => (zt i : ℚ_[p])) with hw
  have hBw : B *ᵥ w = fun i => (zt i : ℚ_[p]) := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB, Matrix.one_mulVec]
  set δ : ℝ := (p : ℝ) ^ (-(M : ℤ)) with hδdef
  have hδ1 : δ ≤ 1 := by rw [hδdef, ← PadicInt.norm_p_pow]; exact PadicInt.norm_le_one _
  have hδ : 0 < δ := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  set C : ℝ := ∑ i, ∑ l, ‖B i l‖ with hCdef
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => norm_nonneg _
  have hε : 0 < δ / (C + 1) := by positivity
  choose x hx using fun l => Padic.rat_dense p (w l) hε
  set xq : Fin ρ → ℚ_[p] := fun l => ((x l : ℚ) : ℚ_[p]) with hxq
  have key : ∀ i, ‖(B *ᵥ xq) i - (B *ᵥ w) i‖ ≤ δ := by
    intro i
    rw [← Pi.sub_apply, ← Matrix.mulVec_sub]
    simp only [Matrix.mulVec, dotProduct]
    calc ‖∑ l, B i l * (xq - w) l‖ ≤ ∑ l, ‖B i l * (xq - w) l‖ := norm_sum_le _ _
      _ ≤ ∑ l, ‖B i l‖ * (δ / (C + 1)) := Finset.sum_le_sum fun l _ => by
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [Pi.sub_apply, norm_sub_rev]; exact (hx l).le
      _ = (∑ l, ‖B i l‖) * (δ / (C + 1)) := by rw [Finset.sum_mul]
      _ ≤ C * (δ / (C + 1)) := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun i => ∑ l, ‖B i l‖)
            (fun i _ => Finset.sum_nonneg fun l _ => norm_nonneg _) (Finset.mem_univ i)) hε.le
      _ ≤ δ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  rw [hBw] at key
  have hint : ∀ i, ‖(B *ᵥ xq) i‖ ≤ 1 := by
    intro i
    have := Padic.nonarchimedean ((B *ᵥ xq) i - (zt i : ℚ_[p])) (zt i : ℚ_[p])
    rw [sub_add_cancel] at this
    refine this.trans (max_le ((key i).trans hδ1) ?_)
    exact PadicInt.norm_le_one (zt i)
  refine ⟨e (Multiplicative.ofAdd x), fun i => ⟨(B *ᵥ xq) i, hint i⟩, fun i => ?_, fun i => ?_⟩
  · rw [hY]
  · rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
    exact key i

theorem alt_u : T.AlternatingCoefficientsUnique := by
  intro p _ G T X _ _ _ _ ρ a Y k hQ hk b
  refine ⟨fun f hf => ?_, fun z m => ?_⟩
  · funext I
    have h1 := hf (ind p I)
    rw [dsum_ind_eq_apply] at h1
    exact h1
  · choose g z' hg hz' using fun j => dense_pt hQ (z j) (max m k)
    refine ⟨g, z', hg, fun j i => (pow_dvd_pow _ (le_max_left m k)).trans (hz' j i), fun f => ?_⟩
    exact alternatingFormOfCoeffs_congr_of_dvd a hk z z' (fun j i => (pow_dvd_pow _ (le_max_right m k)).trans (hz' j i)) f

end IndicatorMinorDensity
end UnipotentCohomologyStatements
end Classicality
end
end
section

open ChangeOfWeight
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace GluingSeparationStatements
open UnipotentCohomologyStatements
namespace T
def Glue : Prop := ForallUnipotentModuleDegree fun p _ A Γ Γ' 𝔓 𝒢 σ σ' _ _ _ _ _ _ ρ d N k b => ∀ (R : Type) [CommRing R] (𝓕 : LevelFunctorData A R Γ')
  (w : 𝒢 → (Fin (b + 1) → d.π.ker) → 𝓕.V N.X), (∀ h, Invt (d.AdjointCoordinates₂ h) (w h)) →
  (∀ h k (hk : k ∈ d.P.K) x, fm 𝓕.F (N.act ⟨d.sc k, d.Q.le _ (d.scK hk)⟩) (w (h * k) x) = w h x) →
  ∃ c : (uC d.π (inflatedInducedRep d 𝓕 N)).X b, ∀ h, evalAtSection d 𝓕 N c h = w h
def Sep : Prop := ForallUnipotentModuleDegree fun p _ A Γ Γ' 𝔓 𝒢 σ σ' _ _ _ _ _ _ ρ d N k b => ∀ (R : Type) [CommRing R] (𝓕 : LevelFunctorData A R Γ')
  (c : (uC d.π (inflatedInducedRep d 𝓕 N)).X b), (∀ h, evalAtSection d 𝓕 N c h = 0) → c = 0
end T
end GluingSeparationStatements
end Classicality
end
end
section

open ChangeOfWeight Matrix CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace UnipotentCohomologyStatements
namespace CochainEvaluationAtElement
section
variable {p : ℕ} [Fact p.Prime] {A R Γ Γ' 𝔓 𝒢 σ σ' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing R] [Group Γ]
  [Group Γ'] [Group 𝔓] [Group 𝒢] {ρ : ℕ} (d : UnipotentGroupData p Γ Γ' 𝔓 𝒢 σ σ' ρ) (𝓕 : LevelFunctorData A R Γ') (N : FiniteCoefficientModule A d.Q.Δ)

def ak (k : 𝒢) : Module.End A N.X := if hk : k ∈ d.P.K then N.act ⟨d.sc k, d.Q.le _ (d.scK hk)⟩ else 1

theorem sectionAction_of_mem {k : 𝒢} (hk : k ∈ d.P.K) : ak d N k = N.act ⟨d.sc k, d.Q.le _ (d.scK hk)⟩ := dif_pos hk

theorem sectionAction_mul {k k' : 𝒢} (hk : k ∈ d.P.K) (hk' : k' ∈ d.P.K) : ak d N (k * k') = ak d N k * ak d N k' := by
  rw [sectionAction_of_mem d N hk, sectionAction_of_mem d N hk', sectionAction_of_mem d N (mul_mem hk hk'), ← map_mul]
  congr 1; exact Subtype.ext (map_mul _ _ _)

theorem ak_map_one : ak d N 1 = 1 := by
  rw [sectionAction_of_mem d N (one_mem _)]
  have : (⟨d.sc 1, d.Q.le _ (d.scK (one_mem _))⟩ : d.Q.Δ) = 1 := Subtype.ext (map_one _)
  rw [this, map_one]

theorem fm_ak_fm_ak_eq_mul {k k' : 𝒢} (hk : k ∈ d.P.K) (hk' : k' ∈ d.P.K) (v : 𝓕.V N.X) :
    fm 𝓕.F (ak d N k) (fm 𝓕.F (ak d N k') v) = fm 𝓕.F (ak d N (k * k')) v := by
  rw [functorMap_comp₂, ← Module.End.mul_eq_comp, sectionAction_mul d N hk hk']

theorem fm_ak_one_eq_self (v : 𝓕.V N.X) : fm 𝓕.F (ak d N 1) v = v := by
  rw [ak_map_one]
  show (𝓕.F.map (ModuleCat.ofHom LinearMap.id)).hom v = v
  rw [show ModuleCat.ofHom (LinearMap.id : N.X →ₗ[A] N.X) = 𝟙 _ from rfl, CategoryTheory.Functor.map_id]
  rfl

theorem fm_ak_inv_cancel_left {k : 𝒢} (hk : k ∈ d.P.K) (v : 𝓕.V N.X) : fm 𝓕.F (ak d N k⁻¹) (fm 𝓕.F (ak d N k) v) = v := by
  rw [fm_ak_fm_ak_eq_mul d 𝓕 N (inv_mem hk) hk, inv_mul_cancel, fm_ak_one_eq_self]

theorem fm_ak_cancel_inv_left {k : 𝒢} (hk : k ∈ d.P.K) (v : 𝓕.V N.X) : fm 𝓕.F (ak d N k) (fm 𝓕.F (ak d N k⁻¹) v) = v := by
  rw [fm_ak_fm_ak_eq_mul d 𝓕 N hk (inv_mem hk), mul_inv_cancel, fm_ak_one_eq_self]

theorem evalCochain_mul_mem_level {b : ℕ} (c : (uC d.π (inflatedInducedRep d 𝓕 N)).X b) (h k : 𝒢) (hk : k ∈ d.P.K) (x : Fin (b + 1) → d.π.ker) :
    fm 𝓕.F (ak d N k) (evalAtSection d 𝓕 N c (h * k) x) = evalAtSection d 𝓕 N c h x := by
  rw [sectionAction_of_mem d N hk]
  unfold evalAtSection
  rw [map_mul]
  exact (c.1 x).2 (d.sc k) (d.scK hk) (d.sc h)

theorem evalCochain_differential {b : ℕ} (c : (uC d.π (inflatedInducedRep d 𝓕 N)).X b) (h : 𝒢) :
    evalAtSection d 𝓕 N ((uC d.π (inflatedInducedRep d 𝓕 N)).d b c) h = IntegralDuality.alternatingFaceSum (b + 1) (evalAtSection d 𝓕 N c h) := by
  funext x
  have key : ∀ v : Fin (b + 2) → Ind d.Q (𝓕.F ⋙ Rep.resFunctor d.π) N,
      (∑ i : Fin (b + 2), (-1 : ℤ) ^ (i : ℕ) • v i).1 (d.sc h) =
        ∑ i : Fin (b + 2), (-1 : ℤ) ^ (i : ℕ) • (v i).1 (d.sc h) := by
    intro v
    let E := (Pi.evalAddMonoidHom (fun _ : 𝔓 => FX d.Q (𝓕.F ⋙ Rep.resFunctor d.π) N) (d.sc h)).comp
      (IndS d.Q (𝓕.F ⋙ Rep.resFunctor d.π) N).subtype.toAddMonoidHom
    exact (map_sum E (fun i : Fin (b + 2) => (-1 : ℤ) ^ (i : ℕ) • v i) Finset.univ).trans
      (Finset.sum_congr rfl fun i _ => map_zsmul E _ _)
  have e0 : ((uC d.π (inflatedInducedRep d 𝓕 N)).d b c).1 x = IntegralDuality.alternatingFaceSum (b + 1) c.1 x := by
    rw [show ((uC d.π (inflatedInducedRep d 𝓕 N)).d b c).1 x =
      if IntegralDuality.InvariantDownwardFamily.all.mem (Set.range x) then IntegralDuality.alternatingFaceSum (b + 1) c.1 x else 0 from rfl]
    exact if_pos trivial
  show (((uC d.π (inflatedInducedRep d 𝓕 N)).d b c).1 x).1 (d.sc h) = _
  rw [e0]
  exact key (fun i => c.1 fun j => x (i.succAbove j))

theorem evalCochain_sub {b : ℕ} (c c' : (uC d.π (inflatedInducedRep d 𝓕 N)).X b) (h : 𝒢) :
    evalAtSection d 𝓕 N (c - c') h = evalAtSection d 𝓕 N c h - evalAtSection d 𝓕 N c' h := by
  funext x
  rfl

end
end CochainEvaluationAtElement
end UnipotentCohomologyStatements
end Classicality
end
end
section

open ChangeOfWeight Matrix CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace UnipotentCohomologyStatements
namespace TwistedAntisymmetrisation
open CochainEvaluationAtElement
section
variable {p : ℕ} [Fact p.Prime] {A R Γ Γ' 𝔓 𝒢 σ σ' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing R] [Group Γ]
  [Group Γ'] [Group 𝔓] [Group 𝒢] {ρ : ℕ} (d : UnipotentGroupData p Γ Γ' 𝔓 𝒢 σ σ' ρ) (𝓕 : LevelFunctorData A R Γ') (N : FiniteCoefficientModule A d.Q.Δ)

theorem intg_Ad_mulVec {k : 𝒢} (hk : k ∈ d.P.K) (x : Fin ρ → ℚ_[p]) (hx : HasIntegralCoordinates x) : HasIntegralCoordinates (d.Ad k *ᵥ x) := by
  have h1 : d.y (Multiplicative.ofAdd x) * d.sc 1 ∈ d.Q.K := (d.un.lev x 1).2 ⟨hx, one_mem _⟩
  rw [map_one, mul_one] at h1
  have h2 : d.sc k * d.y (Multiplicative.ofAdd x) * (d.sc k)⁻¹ ∈ d.Q.K :=
    mul_mem (mul_mem (d.scK hk) h1) (inv_mem (d.scK hk))
  rw [d.un.ad] at h2
  exact ((d.un.lev (d.Ad k *ᵥ x) 1).1 (by rw [map_one, mul_one]; exact h2)).1

theorem conjugateCoord_mul (h k : 𝒢) (γ : d.π.ker) : d.AdjointCoordinates₂ (h * k) γ = d.Ad k⁻¹ *ᵥ d.AdjointCoordinates₂ h γ := by
  unfold UnipotentGroupData.AdjointCoordinates₂; rw [_root_.mul_inv_rev, map_mul, Matrix.mulVec_mulVec]

def rp (h : 𝒢) : 𝒢 := (QuotientGroup.mk h : 𝒢 ⧸ d.P.K).out
def kk (h : 𝒢) : 𝒢 := (rp d h)⁻¹ * h

theorem levelPart_mem₂ (h : 𝒢) : kk d h ∈ d.P.K :=
  QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk h : 𝒢 ⧸ d.P.K))

theorem cosetRep_mul (h k : 𝒢) (hk : k ∈ d.P.K) : rp d (h * k) = rp d h := by
  unfold rp; congr 1
  exact QuotientGroup.eq.mpr (by rw [_root_.mul_inv_rev, inv_mul_cancel_right]; exact inv_mem hk)

theorem rp_mul_kk (h : 𝒢) : rp d h * kk d h = h := mul_inv_cancel_left _ _

theorem cosetRep_eq_mul_inv (h : 𝒢) : rp d h = h * (kk d h)⁻¹ := by unfold kk; group

def tw {n : ℕ} (g : 𝒢 → (Fin n → d.π.ker) → 𝓕.V N.X) (h : 𝒢) (x : Fin n → d.π.ker) : 𝓕.V N.X :=
  fm 𝓕.F (ak d N (kk d h)⁻¹) (g (rp d h) x)

theorem tw_invt {n : ℕ} (g : 𝒢 → (Fin n → d.π.ker) → 𝓕.V N.X) (hg : ∀ h, Invt (d.AdjointCoordinates₂ h) (g h)) (h : 𝒢) :
    Invt (d.AdjointCoordinates₂ h) (tw d 𝓕 N g h) := by
  intro u hu x
  unfold tw
  rw [hg (rp d h) u ?_ x]
  rw [cosetRep_eq_mul_inv, conjugateCoord_mul, inv_inv]
  exact intg_Ad_mulVec d (levelPart_mem₂ d h) _ hu

theorem tw_K {n : ℕ} (g : 𝒢 → (Fin n → d.π.ker) → 𝓕.V N.X) (h k : 𝒢) (hk : k ∈ d.P.K) (x : Fin n → d.π.ker) :
    fm 𝓕.F (ak d N k) (tw d 𝓕 N g (h * k) x) = tw d 𝓕 N g h x := by
  unfold tw
  have e : kk d (h * k) = kk d h * k := by unfold kk; rw [cosetRep_mul d h k hk]; group
  rw [cosetRep_mul d h k hk, e, fm_ak_fm_ak_eq_mul d 𝓕 N hk (inv_mem (mul_mem (levelPart_mem₂ d h) hk)), _root_.mul_inv_rev, ← mul_assoc,
    mul_inv_cancel, one_mul]

theorem alternatingSum_twist {n : ℕ} (g : 𝒢 → (Fin n → d.π.ker) → 𝓕.V N.X) (h : 𝒢) (x : Fin (n + 1) → d.π.ker) :
    IntegralDuality.alternatingFaceSum n (tw d 𝓕 N g h) x = fm 𝓕.F (ak d N (kk d h)⁻¹) (IntegralDuality.alternatingFaceSum n (g (rp d h)) x) := by
  simp only [IntegralDuality.alternatingFaceSum, tw, map_sum, map_zsmul]

theorem complexTower₂_antisymmetrise {n : ℕ} (g : 𝒢 → (Fin (n + 1) → d.π.ker) → 𝓕.V N.X) (h : 𝒢) (γ : Fin n → d.π.ker) :
    antisymmetrise (tw d 𝓕 N g h) γ = fm 𝓕.F (ak d N (kk d h)⁻¹) (antisymmetrise (g (rp d h)) γ) := by
  simp only [antisymmetrise, tw, map_sum, map_zsmul]

theorem tw_char {b : ℕ} (g : 𝒢 → (Fin (b + 1) → d.π.ker) → 𝓕.V N.X) (f : 𝒢 → Subs ρ b → 𝓕.V N.X)
    (hf : IsLevelEquivariant d 𝓕 N f) (h : 𝒢) (hc : Char (𝓕.az p) (d.AdjointCoordinates₂ (rp d h)) (g (rp d h)) (f (rp d h))) :
    Char (𝓕.az p) (d.AdjointCoordinates₂ h) (tw d 𝓕 N g h) (f h) := by
  intro γ z hz
  rw [complexTower₂_antisymmetrise]
  let z'' : Fin b → Fin ρ → ℤ_[p] := fun j i => ⟨(d.Ad (kk d h) *ᵥ fun i => (z j i : ℚ_[p])) i,
    intg_Ad_mulVec d (levelPart_mem₂ d h) _ (fun i => PadicInt.norm_le_one (z j i)) i⟩
  have hz'' : ∀ j i, d.AdjointCoordinates₂ (rp d h) (γ j) i = z'' j i := by
    intro j i
    rw [cosetRep_eq_mul_inv, conjugateCoord_mul, inv_inv]
    show (d.Ad (kk d h) *ᵥ d.AdjointCoordinates₂ h (γ j)) i = (d.Ad (kk d h) *ᵥ fun i => (z j i : ℚ_[p])) i
    congr 2; funext l; exact hz j l
  rw [hc γ z'' hz'']
  have hK := hf (rp d h) (kk d h) (levelPart_mem₂ d h) z'' z (fun j => by funext i; rfl)
  rw [rp_mul_kk] at hK
  rw [hK, ← sectionAction_of_mem d N (levelPart_mem₂ d h), fm_ak_inv_cancel_left d 𝓕 N (levelPart_mem₂ d h)]

end
end TwistedAntisymmetrisation
end UnipotentCohomologyStatements
end Classicality
end
end
section

open ChangeOfWeight
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace UnipotentCohomologyStatements
namespace CoefficientBijection
open CochainEvaluationAtElement TwistedAntisymmetrisation

theorem coefficient_bijective_of_glue_sep (hL : T.ShapiroLatticeCohomology) (hS : T.CoSpec) (hG : GluingSeparationStatements.T.Glue) (hP : GluingSeparationStatements.T.Sep) : T.CoBij := by
  intro p _ A Γ Γ' 𝔓 𝒢 σ σ' _ _ _ _ _ _ ρ d N k b hgood R _ 𝓕
  obtain ⟨hQ, hkill, hinv, hchar, -, -, -⟩ := hS p A Γ Γ' 𝔓 𝒢 σ σ' ρ d N k b hgood R 𝓕
  have hL' := fun h => hL p d.π.ker R (𝓕.V N.X) ρ (𝓕.az p) (d.AdjointCoordinates₂ h) k (hQ h) hkill b
  refine ⟨fun x hx => ?_, fun f hf => ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective
      (((uC d.π (inflatedInducedRep d 𝓕 N)).B b).submoduleOf (LinearMap.ker ((uC d.π (inflatedInducedRep d 𝓕 N)).d b))) x
    have hcy : ∀ h, IntegralDuality.alternatingFaceSum (b + 1) (evalAtSection d 𝓕 N c.1 h) = 0 := fun h => by
      rw [← evalCochain_differential, LinearMap.mem_ker.mp c.2]; rfl
    have hcb : ∀ h, Cobd (d.AdjointCoordinates₂ h) b (evalAtSection d 𝓕 N c.1 h) := fun h =>
      ((hL' h).1 _ (hinv c.1 h) (hcy h)).2 ((hchar c h 0).2 (hx h))
    suffices hm : c.1 ∈ (uC d.π (inflatedInducedRep d 𝓕 N)).B b from (Submodule.Quotient.mk_eq_zero _).2 hm
    cases b with
    | zero =>
      have h0 : c.1 = 0 := hP p A Γ Γ' 𝔓 𝒢 σ σ' ρ d N k 0 hgood R 𝓕 c.1 hcb
      exact (Submodule.mem_bot _).2 h0
    | succ b =>
      have hcb' : ∀ h, ∃ g : (Fin (b + 1) → d.π.ker) → 𝓕.V N.X, Invt (d.AdjointCoordinates₂ h) g ∧
          IntegralDuality.alternatingFaceSum (b + 1) g = evalAtSection d 𝓕 N c.1 h := hcb
      choose g hg hgS using hcb'
      obtain ⟨e, he⟩ := hG p A Γ Γ' 𝔓 𝒢 σ σ' ρ d N k b hgood R 𝓕 (tw d 𝓕 N g) (tw_invt d 𝓕 N g hg)
        (fun h k' hk' x => by rw [← sectionAction_of_mem d N hk']; exact tw_K d 𝓕 N g h k' hk' x)
      have h0 : c.1 - (uC d.π (inflatedInducedRep d 𝓕 N)).d b e = 0 :=
        hP p A Γ Γ' 𝔓 𝒢 σ σ' ρ d N k (b + 1) hgood R 𝓕 _ (fun h => by
          rw [evalCochain_sub, evalCochain_differential, he]
          funext x
          rw [Pi.sub_apply, alternatingSum_twist, hgS (rp d h),
            ← evalCochain_mul_mem_level d 𝓕 N c.1 (rp d h) (kk d h) (levelPart_mem₂ d h) x, rp_mul_kk, fm_ak_inv_cancel_left d 𝓕 N (levelPart_mem₂ d h), sub_self]
          rfl)
      exact ⟨e, (sub_eq_zero.mp h0).symm⟩
  · have hw := fun h => (hL' h).2 (f h)
    choose w hwI hwS hwC using hw
    obtain ⟨c, hc⟩ := hG p A Γ Γ' 𝔓 𝒢 σ σ' ρ d N k b hgood R 𝓕 (tw d 𝓕 N w) (tw_invt d 𝓕 N w hwI)
      (fun h k' hk' x => by rw [← sectionAction_of_mem d N hk']; exact tw_K d 𝓕 N w h k' hk' x)
    have hcy : (uC d.π (inflatedInducedRep d 𝓕 N)).d b c = 0 :=
      hP p A Γ Γ' 𝔓 𝒢 σ σ' ρ d N k (b + 1) hgood R 𝓕 _ (fun h => by
        rw [evalCochain_differential, hc]
        funext x
        rw [alternatingSum_twist, hwS (rp d h)]
        simp)
    refine ⟨Submodule.Quotient.mk ⟨c, LinearMap.mem_ker.mpr hcy⟩, fun h => ?_⟩
    refine (hchar ⟨c, LinearMap.mem_ker.mpr hcy⟩ h (f h)).1 ?_
    show Char (𝓕.az p) (d.AdjointCoordinates₂ h) (evalAtSection d 𝓕 N c h) (f h)
    rw [hc h]
    exact tw_char d 𝓕 N w f hf h (hwC (rp d h))

end CoefficientBijection
end UnipotentCohomologyStatements
end Classicality
end
end
section

open ChangeOfWeight Matrix
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace UnipotentCohomologyStatements
namespace CoordinateDecomposition
section
variable {p : ℕ} [Fact p.Prime] {Γ Γ' 𝔓 𝒢 σ σ' : Type} [Group Γ] [Group Γ'] [Group 𝔓] [Group 𝒢] {ρ : ℕ}
  (d : UnipotentGroupData p Γ Γ' 𝔓 𝒢 σ σ' ρ)

theorem exists_unipotent_eq_mul_section_inv (g : 𝔓) : ∃ x : Fin ρ → ℚ_[p], d.y (Multiplicative.ofAdd x) = g * (d.sc (d.pr g))⁻¹ := by
  have hm : g * (d.sc (d.pr g))⁻¹ ∈ d.pr.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, d.un.sec, mul_inv_cancel]
  rw [← d.un.ker] at hm
  obtain ⟨x, hx⟩ := hm
  exact ⟨Multiplicative.toAdd x, hx⟩

theorem prK {q : 𝔓} (hq : q ∈ d.Q.K) : d.pr q ∈ d.P.K := by
  obtain ⟨x, hx⟩ := exists_unipotent_eq_mul_section_inv d q
  have e : q = d.y (Multiplicative.ofAdd x) * d.sc (d.pr q) := by rw [hx]; group
  rw [e] at hq
  exact ((d.un.lev x _).1 hq).2

theorem exists_integralCoordinates_of_mem_ker {r : 𝔓} (hr : r ∈ d.Q.K) (h1 : d.pr r = 1) : ∃ t : Fin ρ → ℚ_[p], HasIntegralCoordinates t ∧ r = d.y (Multiplicative.ofAdd t) := by
  obtain ⟨x, hx⟩ := exists_unipotent_eq_mul_section_inv d r
  rw [h1, map_one, inv_one, mul_one] at hx
  refine ⟨x, ?_, hx.symm⟩
  have : d.y (Multiplicative.ofAdd x) * d.sc 1 ∈ d.Q.K := by rw [map_one, mul_one, hx]; exact hr
  exact ((d.un.lev x 1).1 this).1

theorem pr_iota_eq_one (u : d.π.ker) : d.pr (d.Q.ι u) = 1 := by
  rw [d.un.iot, (MonoidHom.mem_ker).1 u.2, map_one]

theorem latticeCoordinates_of_eq_conj (h : 𝒢) (v : d.π.ker) (t : Fin ρ → ℚ_[p])
    (hv : d.Q.ι v = d.sc h * d.y (Multiplicative.ofAdd t) * (d.sc h)⁻¹) : d.AdjointCoordinates₂ h v = t := by
  unfold UnipotentGroupData.AdjointCoordinates₂
  rw [hv, d.un.ad, Function.leftInverse_invFun d.un.y_injective]
  show d.Ad h⁻¹ *ᵥ (d.Ad h *ᵥ t) = t
  rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]

theorem dec (g : 𝔓) : ∃ (u : d.π.ker) (q : 𝔓), q ∈ d.Q.K ∧ g = d.Q.ι u * d.sc (d.pr g) * q := by
  obtain ⟨x, hx⟩ := exists_unipotent_eq_mul_section_inv d g
  set h := d.pr g
  set C : ℝ := ∑ i, ∑ l, ‖d.Ad h⁻¹ i l‖ with hC
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt C hp1
  obtain ⟨γ, hγ, z, hz⟩ := d.un.dense x M
  set w : Fin ρ → ℚ_[p] := (p : ℚ_[p]) ^ M • fun i => (z i : ℚ_[p]) with hw
  set t : Fin ρ → ℚ_[p] := d.Ad h⁻¹ *ᵥ (-w) with ht
  have hwl : ∀ l, ‖(-w) l‖ ≤ ‖(p : ℚ_[p])‖ ^ M := by
    intro l
    rw [Pi.neg_apply, norm_neg, hw, Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one (z l))
  have hpp : (p : ℝ) ^ M * ‖(p : ℚ_[p])‖ ^ M = 1 := by
    rw [Padic.norm_p, inv_pow, mul_inv_cancel₀ (by positivity)]
  have hti : HasIntegralCoordinates t := by
    intro i
    rw [ht]
    simp only [Matrix.mulVec, dotProduct]
    calc ‖∑ l, d.Ad h⁻¹ i l * (-w) l‖ ≤ ∑ l, ‖d.Ad h⁻¹ i l * (-w) l‖ := norm_sum_le _ _
      _ ≤ ∑ l, ‖d.Ad h⁻¹ i l‖ * ‖(p : ℚ_[p])‖ ^ M := Finset.sum_le_sum fun l _ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hwl l) (norm_nonneg _)
      _ = (∑ l, ‖d.Ad h⁻¹ i l‖) * ‖(p : ℚ_[p])‖ ^ M := by rw [Finset.sum_mul]
      _ ≤ C * ‖(p : ℚ_[p])‖ ^ M := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun i => ∑ l, ‖d.Ad h⁻¹ i l‖)
            (fun i _ => Finset.sum_nonneg fun l _ => norm_nonneg _) (Finset.mem_univ i)) (by positivity)
      _ ≤ (p : ℝ) ^ M * ‖(p : ℚ_[p])‖ ^ M := mul_le_mul_of_nonneg_right hM.le (by positivity)
      _ = 1 := hpp
  have hq : d.y (Multiplicative.ofAdd t) ∈ d.Q.K := by
    have := (d.un.lev t 1).2 ⟨hti, one_mem _⟩
    rwa [map_one, mul_one] at this
  refine ⟨⟨γ, hγ⟩, d.y (Multiplicative.ofAdd t), hq, ?_⟩
  have e1 : d.sc h * d.y (Multiplicative.ofAdd t) * (d.sc h)⁻¹ = d.y (Multiplicative.ofAdd (-w)) := by
    rw [d.un.ad, ht, Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec]
  have e1' : d.y (Multiplicative.ofAdd t) = (d.sc h)⁻¹ * d.y (Multiplicative.ofAdd (-w)) * d.sc h := by
    rw [← e1]; group
  have e2 : d.Q.ι γ = d.y (Multiplicative.ofAdd x) * d.y (Multiplicative.ofAdd w) := by
    rw [hz, ← map_mul]; rfl
  have e3 : d.y (Multiplicative.ofAdd w) * d.y (Multiplicative.ofAdd (-w)) = 1 := by
    rw [← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one]
  show g = d.Q.ι γ * d.sc h * d.y (Multiplicative.ofAdd t)
  rw [e1', e2]
  calc g = d.y (Multiplicative.ofAdd x) * d.sc h := by rw [hx]; group
    _ = d.y (Multiplicative.ofAdd x) * (d.y (Multiplicative.ofAdd w) * d.y (Multiplicative.ofAdd (-w))) * d.sc h := by
        rw [e3, mul_one]
    _ = _ := by group

end
end CoordinateDecomposition
end UnipotentCohomologyStatements
end Classicality
end
end
section

open ChangeOfWeight Matrix CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace UnipotentCohomologyStatements
namespace CoefficientEquivariance
open CochainEvaluationAtElement CoordinateDecomposition
section
variable {p : ℕ} [Fact p.Prime] {A R Γ Γ' 𝔓 𝒢 σ σ' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing R] [Group Γ]
  [Group Γ'] [Group 𝔓] [Group 𝒢] {ρ : ℕ} (d : UnipotentGroupData p Γ Γ' 𝔓 𝒢 σ σ' ρ) (𝓕 : LevelFunctorData A R Γ') (N : FiniteCoefficientModule A d.Q.Δ)

def aq (q : 𝔓) : Module.End A N.X := if hq : q ∈ d.Q.K then N.act ⟨q, d.Q.le q hq⟩ else 1

theorem parabolicLevelAction_of_mem {q : 𝔓} (hq : q ∈ d.Q.K) : aq d N q = N.act ⟨q, d.Q.le q hq⟩ := dif_pos hq

theorem aq_map_mul {q q' : 𝔓} (hq : q ∈ d.Q.K) (hq' : q' ∈ d.Q.K) : aq d N (q * q') = aq d N q * aq d N q' := by
  rw [parabolicLevelAction_of_mem d N hq, parabolicLevelAction_of_mem d N hq', parabolicLevelAction_of_mem d N (mul_mem hq hq'), ← map_mul]; rfl

theorem aq_map_one : aq d N 1 = 1 := by
  rw [parabolicLevelAction_of_mem d N (one_mem _)]
  exact map_one _

theorem fm_aq_fm_aq_eq_mul {q q' : 𝔓} (hq : q ∈ d.Q.K) (hq' : q' ∈ d.Q.K) (v : 𝓕.V N.X) :
    fm 𝓕.F (aq d N q) (fm 𝓕.F (aq d N q') v) = fm 𝓕.F (aq d N (q * q')) v := by
  rw [functorMap_comp₂, ← Module.End.mul_eq_comp, aq_map_mul d N hq hq']

theorem fm_aq_one_eq_self (v : 𝓕.V N.X) : fm 𝓕.F (aq d N 1) v = v := by
  rw [aq_map_one]
  show (𝓕.F.map (ModuleCat.ofHom LinearMap.id)).hom v = v
  rw [show ModuleCat.ofHom (LinearMap.id : N.X →ₗ[A] N.X) = 𝟙 _ from rfl, CategoryTheory.Functor.map_id]
  rfl

theorem ak_eq_aq_sc {k : 𝒢} (hk : k ∈ d.P.K) : ak d N k = aq d N (d.sc k) := by
  rw [sectionAction_of_mem d N hk, parabolicLevelAction_of_mem d N (d.scK hk)]

theorem fm_aq_eq_self_of_pr_eq_one {k0 : ℕ} (hgood : Good d N k0) {r : 𝔓} (hr : r ∈ d.Q.K) (h1 : d.pr r = 1) (v : 𝓕.V N.X) :
    fm 𝓕.F (aq d N r) v = v := by
  have e : aq d N r = aq d N 1 := by
    rw [aq_map_one, parabolicLevelAction_of_mem d N hr]
    exact LinearMap.ext fun v => hgood.1 r hr h1 v
  rw [e, fm_aq_one_eq_self]

theorem ind_mul (f : Ind d.Q (𝓕.F ⋙ Rep.resFunctor d.π) N) {q : 𝔓} (hq : q ∈ d.Q.K) (g : 𝔓) :
    f.1 (g * q) = fm 𝓕.F (aq d N q⁻¹) (f.1 g) := by
  rw [parabolicLevelAction_of_mem d N (inv_mem hq)]
  have := f.2 q⁻¹ (inv_mem hq) (g * q)
  rw [mul_inv_cancel_right] at this
  exact this.symm

theorem eqv {b : ℕ} (c : (uC d.π (inflatedInducedRep d 𝓕 N)).X b) (u : d.π.ker) (x : Fin (b + 1) → d.π.ker) (g : 𝔓) :
    (c.1 (fun i => u * x i)).1 g = (c.1 x).1 (d.Q.ι ((u : Γ)⁻¹) * g) := by
  have h2 := congrArg (fun f : Ind d.Q (𝓕.F ⋙ Rep.resFunctor d.π) N => f.1 g) (c.2.1 u x)
  refine h2.trans ?_
  show ((𝓕.F.obj (ModuleCat.of A N.X)).ρ (d.π u.1)) ((c.1 x).1 (d.Q.ι ((u : Γ)⁻¹) * g)) = _
  rw [(MonoidHom.mem_ker).1 u.2, map_one]
  rfl

end
end CoefficientEquivariance
end UnipotentCohomologyStatements
end Classicality
end
end
section

open ChangeOfWeight Matrix CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace UnipotentCohomologyStatements
namespace CoefficientSeparation
open CochainEvaluationAtElement CoordinateDecomposition CoefficientEquivariance
section
variable {p : ℕ} [Fact p.Prime] {A R Γ Γ' 𝔓 𝒢 σ σ' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing R] [Group Γ]
  [Group Γ'] [Group 𝔓] [Group 𝒢] {ρ : ℕ} (d : UnipotentGroupData p Γ Γ' 𝔓 𝒢 σ σ' ρ) (𝓕 : LevelFunctorData A R Γ') (N : FiniteCoefficientModule A d.Q.Δ)

theorem wd {b k0 : ℕ} (hgood : Good d N k0) (w : 𝒢 → (Fin (b + 1) → d.π.ker) → 𝓕.V N.X)
    (hI : ∀ h, Invt (d.AdjointCoordinates₂ h) (w h)) (hK : ∀ h k (hk : k ∈ d.P.K) x, fm 𝓕.F (ak d N k) (w (h * k) x) = w h x)
    (u u' : d.π.ker) (h h' : 𝒢) (q q' : 𝔓) (hq : q ∈ d.Q.K) (hq' : q' ∈ d.Q.K)
    (he : d.Q.ι u * d.sc h * q = d.Q.ι u' * d.sc h' * q') (x : Fin (b + 1) → d.π.ker) :
    fm 𝓕.F (aq d N q⁻¹) (w h (fun i => u⁻¹ * x i)) = fm 𝓕.F (aq d N q'⁻¹) (w h' (fun i => u'⁻¹ * x i)) := by
  have hpr : h * d.pr q = h' * d.pr q' := by
    have := congrArg d.pr he
    rwa [map_mul, map_mul, map_mul, map_mul, pr_iota_eq_one, pr_iota_eq_one, d.un.sec, d.un.sec, one_mul, one_mul] at this
  set k := h⁻¹ * h' with hkdef
  have hk : k ∈ d.P.K := by
    have e : k = d.pr q * (d.pr q')⁻¹ := by
      have e1 : h' = h * d.pr q * (d.pr q')⁻¹ := by rw [hpr]; group
      rw [hkdef, e1]; group
    rw [e]; exact mul_mem (prK d hq) (inv_mem (prK d hq'))
  have hh' : h' = h * k := by rw [hkdef]; group
  set r := d.sc k * q' * q⁻¹ with hrdef
  have hr : r ∈ d.Q.K := mul_mem (mul_mem (d.scK hk) hq') (inv_mem hq)
  have hr1 : d.pr r = 1 := by
    rw [hrdef, map_mul, map_mul, map_inv, d.un.sec, hkdef]
    calc h⁻¹ * h' * d.pr q' * (d.pr q)⁻¹ = h⁻¹ * (h' * d.pr q') * (d.pr q)⁻¹ := by group
      _ = 1 := by rw [← hpr]; group
  obtain ⟨t, ht, hrt⟩ := exists_integralCoordinates_of_mem_ker d hr hr1
  have he' : d.Q.ι u = d.Q.ι u' * d.sc h * r * (d.sc h)⁻¹ := by
    rw [hh', map_mul] at he
    rw [hrdef]
    calc d.Q.ι u = (d.Q.ι u * d.sc h * q) * q⁻¹ * (d.sc h)⁻¹ := by group
      _ = (d.Q.ι u' * (d.sc h * d.sc k) * q') * q⁻¹ * (d.sc h)⁻¹ := by rw [he]
      _ = _ := by group
  have hv : d.Q.ι ((u'⁻¹ * u : d.π.ker) : Γ) = d.sc h * d.y (Multiplicative.ofAdd t) * (d.sc h)⁻¹ := by
    show d.Q.ι ((u' : Γ)⁻¹ * u) = _
    rw [map_mul, map_inv, he', ← hrt]; group
  have hYv : HasIntegralCoordinates (d.AdjointCoordinates₂ h (u'⁻¹ * u)) := by rw [latticeCoordinates_of_eq_conj d h _ t hv]; exact ht
  have hinv := hI h (u'⁻¹ * u) hYv (fun i => u⁻¹ * x i)
  have hx' : (fun i => (u'⁻¹ * u) * (u⁻¹ * x i)) = fun i => u'⁻¹ * x i := by funext i; group
  rw [hx'] at hinv
  have hw' : w h' (fun i => u'⁻¹ * x i) = fm 𝓕.F (ak d N k⁻¹) (w h (fun i => u'⁻¹ * x i)) := by
    rw [hh', ← hK h k hk, fm_ak_inv_cancel_left d 𝓕 N hk]
  rw [hw', hinv, ak_eq_aq_sc d N (inv_mem hk), fm_aq_fm_aq_eq_mul d 𝓕 N (inv_mem hq') (d.scK (inv_mem hk))]
  have e2 : q'⁻¹ * d.sc k⁻¹ = q⁻¹ * r⁻¹ := by rw [hrdef, map_inv]; group
  rw [e2, ← fm_aq_fm_aq_eq_mul d 𝓕 N (inv_mem hq) (inv_mem hr), fm_aq_eq_self_of_pr_eq_one d 𝓕 N hgood (inv_mem hr) (by rw [map_inv, hr1, inv_one])]

theorem sep : GluingSeparationStatements.T.Sep := by
  intro p _ A Γ Γ' 𝔓 𝒢 σ σ' _ _ _ _ _ _ ρ d N k0 b hgood R _ 𝓕 c hc
  apply Subtype.ext; funext x; apply Subtype.ext; funext g
  show (c.1 x).1 g = 0
  obtain ⟨u, q, hq, hg⟩ := dec d g
  rw [hg, ind_mul d 𝓕 N (c.1 x) hq]
  have e : (c.1 x).1 (d.Q.ι u * d.sc (d.pr g)) = evalAtSection d 𝓕 N c (d.pr g) (fun i => u⁻¹ * x i) := by
    unfold evalAtSection
    rw [eqv d 𝓕 N c u⁻¹ x (d.sc (d.pr g)), show ((u⁻¹ : d.π.ker) : Γ)⁻¹ = u by simp]
  rw [e, hc]
  exact map_zero _

end
end CoefficientSeparation
end UnipotentCohomologyStatements
end Classicality
end
end
section

open ChangeOfWeight Matrix CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace UnipotentCohomologyStatements
namespace CoefficientGluing
open CochainEvaluationAtElement CoordinateDecomposition CoefficientEquivariance CoefficientSeparation

theorem glue : GluingSeparationStatements.T.Glue := by
  intro p _ A Γ Γ' 𝔓 𝒢 σ σ' _ _ _ _ _ _ ρ d N k0 b hgood R _ 𝓕 w hI hK0
  have hK : ∀ h k (hk : k ∈ d.P.K) x, fm 𝓕.F (ak d N k) (w (h * k) x) = w h x := fun h k hk x => by
    rw [sectionAction_of_mem d N hk]; exact hK0 h k hk x
  choose du dq hdq hdg using dec d
  let V : (Fin (b + 1) → d.π.ker) → 𝔓 → 𝓕.V N.X := fun x g =>
    fm 𝓕.F (aq d N (dq g)⁻¹) (w (d.pr g) (fun i => (du g)⁻¹ * x i))
  have hval : ∀ x g (u : d.π.ker) h q, q ∈ d.Q.K → g = d.Q.ι u * d.sc h * q →
      V x g = fm 𝓕.F (aq d N q⁻¹) (w h (fun i => u⁻¹ * x i)) := by
    intro x g u h q hq hg
    exact wd d 𝓕 N hgood w hI hK (du g) u (d.pr g) h (dq g) q (hdq g) hq ((hdg g).symm.trans hg) x
  have hmem : ∀ x, V x ∈ IndS d.Q (𝓕.F ⋙ Rep.resFunctor d.π) N := by
    refine fun x k hk g => ?_
    have e := hval x (g * k) (du g) (d.pr g) (dq g * k) (mul_mem (hdq g) hk)
      (by rw [← mul_assoc, ← hdg g])
    show fm 𝓕.F (N.act ⟨k, d.Q.le k hk⟩) (V x (g * k)) = V x g
    rw [e, ← parabolicLevelAction_of_mem d N hk, fm_aq_fm_aq_eq_mul d 𝓕 N hk (inv_mem (mul_mem (hdq g) hk)),
      show k * (dq g * k)⁻¹ = (dq g)⁻¹ by group]
  let c0 : (Fin (b + 1) → d.π.ker) → Ind d.Q (𝓕.F ⋙ Rep.resFunctor d.π) N := fun x => ⟨V x, hmem x⟩
  have hc0 : c0 ∈ IntegralDuality.coch IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (Rep.res d.π.ker.subtype (inflatedInducedRep d 𝓕 N)) b := by
    refine ⟨fun γ y => ?_, fun y hy => ?_⟩
    · apply Subtype.ext; funext g
      show V (γ • y) g = (𝓕.F.obj (ModuleCat.of A N.X)).ρ (d.π γ.1) (V y (d.Q.ι ((γ : Γ)⁻¹) * g))
      rw [(MonoidHom.mem_ker).1 γ.2, map_one]
      show V (γ • y) g = V y (d.Q.ι ((γ : Γ)⁻¹) * g)
      have eg : d.Q.ι ((γ : Γ)⁻¹) * g = d.Q.ι ((γ⁻¹ * du g : d.π.ker) : Γ) * d.sc (d.pr g) * dq g := by
        calc d.Q.ι ((γ : Γ)⁻¹) * g = d.Q.ι ((γ : Γ)⁻¹) * (d.Q.ι (du g) * d.sc (d.pr g) * dq g) := by
              rw [← hdg g]
          _ = _ := by
              rw [show ((γ⁻¹ * du g : d.π.ker) : Γ) = (γ : Γ)⁻¹ * du g from rfl, map_mul]; group
      rw [hval y _ _ (d.pr g) (dq g) (hdq g) eg]
      show fm 𝓕.F (aq d N (dq g)⁻¹) (w (d.pr g) (fun i => (du g)⁻¹ * (γ * y i))) = _
      congr 2; funext i; group
    · rcases hy with hy | hy
      · exact absurd trivial hy
      · exact hy.elim
  refine ⟨⟨c0, hc0⟩, fun h => ?_⟩
  funext x
  show V x (d.sc h) = w h x
  rw [hval x (d.sc h) 1 h 1 (one_mem _) (by simp)]
  simp only [inv_one, one_mul]
  exact fm_aq_one_eq_self d 𝓕 N _

end CoefficientGluing
end UnipotentCohomologyStatements
end Classicality
end
end
section

namespace Classicality
namespace UnipotentCohomologyStatements

theorem antisymmetrizationKillsCoboundaries_holds : T.AntisymmetrizationKillsCoboundaries := LatticeAntisymmetrisation.alt_z

theorem alternatingCoefficientsUnique_holds : T.AlternatingCoefficientsUnique := IndicatorMinorDensity.alt_u

theorem coBij_holds (hL : T.ShapiroLatticeCohomology) (hS : T.CoSpec) : T.CoBij :=
  CoefficientBijection.coefficient_bijective_of_glue_sep hL hS CoefficientGluing.glue CoefficientSeparation.sep

end UnipotentCohomologyStatements

namespace GluingSeparationStatements

theorem glue_holds : T.Glue := UnipotentCohomologyStatements.CoefficientGluing.glue

theorem sep_holds : T.Sep := UnipotentCohomologyStatements.CoefficientSeparation.sep

end GluingSeparationStatements
end Classicality

end
section

open ChangeOfWeight CategoryTheory Matrix
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace UnipotentCohomologyStatements
namespace AntisymmetrisationCocycle

section loc
variable {p : ℕ} [Fact p.Prime] {G T X X' : Type} [Group G] [CommRing T] [AddCommGroup X] [Module T X]
  [AddCommGroup X'] [Module T X'] {ρ b : ℕ}

theorem map_hprd {n : ℕ} (ψ : G →* G) (g : Fin n → G) (i : Fin (n + 1)) :
    ψ (prefixProduct g i) = prefixProduct (fun j => ψ (g j)) i := by
  unfold prefixProduct
  rw [map_list_prod, List.map_take, List.map_ofFn]
  rfl

theorem antisymmetrise_add (w w' : (Fin (b + 1) → G) → X) (γ : Fin b → G) :
    antisymmetrise (w + w') γ = antisymmetrise w γ + antisymmetrise w' γ := by
  simp [antisymmetrise, smul_add, Finset.sum_add_distrib]

theorem antisymmetrise_sub (w w' : (Fin (b + 1) → G) → X) (γ : Fin b → G) :
    antisymmetrise (w - w') γ = antisymmetrise w γ - antisymmetrise w' γ := by
  simp [antisymmetrise, smul_sub, Finset.sum_sub_distrib]

theorem antisymmetrise_map (φ : X →+ X') (ψ : G →* G) (w : (Fin (b + 1) → G) → X) (γ : Fin b → G) :
    antisymmetrise (fun g => φ (w fun i => ψ (g i))) γ = φ (antisymmetrise w fun j => ψ (γ j)) := by
  simp only [antisymmetrise, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  congr 2
  exact congrArg w (funext fun i => map_hprd ψ _ i)

theorem dsum_add_left (a : ℤ_[p] →+* T) (f f' : Subs ρ b → X) (z : Fin b → Fin ρ → ℤ_[p]) :
    alternatingFormOfCoeffs a (f + f') z = alternatingFormOfCoeffs a f z + alternatingFormOfCoeffs a f' z := by
  simp [alternatingFormOfCoeffs, smul_add, Finset.sum_add_distrib]

theorem alternatingFormOfCoeffs_sub (a : ℤ_[p] →+* T) (f f' : Subs ρ b → X) (z : Fin b → Fin ρ → ℤ_[p]) :
    alternatingFormOfCoeffs a (f - f') z = alternatingFormOfCoeffs a f z - alternatingFormOfCoeffs a f' z := by
  simp [alternatingFormOfCoeffs, smul_sub, Finset.sum_sub_distrib]

theorem alternatingFormOfCoeffs_map (a : ℤ_[p] →+* T) (φ : X →ₗ[T] X') (f : Subs ρ b → X) (z : Fin b → Fin ρ → ℤ_[p]) :
    alternatingFormOfCoeffs a (fun I => φ (f I)) z = φ (alternatingFormOfCoeffs a f z) := by
  simp [alternatingFormOfCoeffs, map_sum]

theorem alternatingFormOfCoeffs_smul (a : ℤ_[p] →+* T) (r : T) (f : Subs ρ b → X) (z : Fin b → Fin ρ → ℤ_[p]) :
    alternatingFormOfCoeffs a (r • f) z = r • alternatingFormOfCoeffs a f z := by
  simp [alternatingFormOfCoeffs, Finset.smul_sum, smul_comm r]

theorem char_add {a : ℤ_[p] →+* T} {Y : G → Fin ρ → ℚ_[p]} {w w' : (Fin (b + 1) → G) → X} {f f' : Subs ρ b → X}
    (h : Char a Y w f) (h' : Char a Y w' f') : Char a Y (w + w') (f + f') := fun γ z hz => by
  rw [antisymmetrise_add, dsum_add_left, h γ z hz, h' γ z hz]

theorem char_sub {a : ℤ_[p] →+* T} {Y : G → Fin ρ → ℚ_[p]} {w w' : (Fin (b + 1) → G) → X} {f f' : Subs ρ b → X}
    (h : Char a Y w f) (h' : Char a Y w' f') : Char a Y (w - w') (f - f') := fun γ z hz => by
  rw [antisymmetrise_sub, alternatingFormOfCoeffs_sub, h γ z hz, h' γ z hz]

theorem char_map {a : ℤ_[p] →+* T} {Y : G → Fin ρ → ℚ_[p]} {w : (Fin (b + 1) → G) → X} {f : Subs ρ b → X}
    (φ : X →ₗ[T] X') (ψ : G →* G) (h : Char a Y w f) :
    Char a (fun x => Y (ψ x)) (fun g => φ (w fun i => ψ (g i))) (fun I => φ (f I)) := fun γ z hz => by
  show antisymmetrise (fun g => φ.toAddMonoidHom (w fun i => ψ (g i))) γ = _
  rw [antisymmetrise_map, alternatingFormOfCoeffs_map]
  exact congrArg φ (h _ z hz)

theorem antisymmetrise_smul (r : T) (w : (Fin (b + 1) → G) → X) (γ : Fin b → G) :
    antisymmetrise (r • w) γ = r • antisymmetrise w γ := by
  simp [antisymmetrise, Finset.smul_sum, smul_comm r]

theorem char_smul {a : ℤ_[p] →+* T} {Y : G → Fin ρ → ℚ_[p]} {w : (Fin (b + 1) → G) → X} {f : Subs ρ b → X}
    (r : T) (h : Char a Y w f) : Char a Y (r • w) (r • f) := fun γ z hz => by
  rw [antisymmetrise_smul, alternatingFormOfCoeffs_smul, h γ z hz]

theorem pow_dvd_minor_sub_minor (k : ℕ) (z z' : Fin b → Fin ρ → ℤ_[p]) (h : ∀ j i, (p : ℤ_[p]) ^ k ∣ z j i - z' j i) (I : Subs ρ b) :
    (p : ℤ_[p]) ^ k ∣ columnMinor₂ z I - columnMinor₂ z' I := by
  set q := Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ k})
  have e : ∀ j i, q (z j i) = q (z' j i) := fun j i =>
    Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (h j i))
  have : q (columnMinor₂ z I) = q (columnMinor₂ z' I) := by
    unfold columnMinor₂
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    ext j i
    simp [RingHom.mapMatrix_apply, e]
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 this)

theorem dsum_eq_of_pow_dvd_sub (a : ℤ_[p] →+* T) (k : ℕ) (hk : ∀ v : X, (p : T) ^ k • v = 0) (f : Subs ρ b → X)
    (z z' : Fin b → Fin ρ → ℤ_[p]) (h : ∀ j i, (p : ℤ_[p]) ^ k ∣ z j i - z' j i) : alternatingFormOfCoeffs a f z = alternatingFormOfCoeffs a f z' := by
  refine Finset.sum_congr rfl fun I _ => ?_
  obtain ⟨t, ht⟩ := pow_dvd_minor_sub_minor k z z' h I
  rw [show columnMinor₂ z I = columnMinor₂ z' I + (p : ℤ_[p]) ^ k * t by rw [← ht]; ring, map_add, add_smul, map_mul, map_pow,
    map_natCast, mul_comm, mul_smul, hk, smul_zero, add_zero]

end loc

section glob
variable {p : ℕ} [Fact p.Prime] {A R Γ Γ' 𝔓 𝒢 σ σ' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing R] [Group Γ]
  [Group Γ'] [Group 𝔓] [Group 𝒢] {ρ : ℕ} (d : UnipotentGroupData p Γ Γ' 𝔓 𝒢 σ σ' ρ) (𝓕 : LevelFunctorData A R Γ') (N : FiniteCoefficientModule A d.Q.Δ)

theorem ad_mul_inv (h : 𝒢) : d.Ad h * d.Ad h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
theorem ad_inv_mul (h : 𝒢) : d.Ad h⁻¹ * d.Ad h = 1 := by rw [← map_mul, inv_mul_cancel, map_one]

theorem y_inv (x : Multiplicative (Fin ρ → ℚ_[p])) : Function.invFun d.y (d.y x) = x :=
  Function.leftInverse_invFun d.un.y_injective x

theorem y_ker (γ : d.π.ker) : d.y (Function.invFun d.y (d.Q.ι γ)) = d.Q.ι γ := by
  refine Function.invFun_eq (f := d.y) ?_
  have : d.Q.ι γ ∈ d.pr.ker := by
    rw [MonoidHom.mem_ker, d.un.iot, MonoidHom.mem_ker.1 γ.2, map_one]
  rw [← d.un.ker] at this
  exact this

theorem rationalLattice_coordinate (h : 𝒢) : IsRationalLattice (d.AdjointCoordinates₂ h) := by
  obtain ⟨e, B, he, hB, hι⟩ := d.un.lat
  have mem : ∀ x, e x ∈ d.π.ker := fun x => he ▸ ⟨x, rfl⟩
  let e' : Multiplicative (Fin ρ → ℚ) →* d.π.ker := e.codRestrict _ mem
  have inj : Function.Injective e' := by
    intro x x' hxx
    have h1 : d.Q.ι (e x) = d.Q.ι (e x') := congrArg (fun u : d.π.ker => d.Q.ι u) hxx
    rw [← ofAdd_toAdd x, ← ofAdd_toAdd x', hι, hι] at h1
    have h3 := congrArg (fun v => B⁻¹ *ᵥ Multiplicative.toAdd v) (d.un.y_injective h1)
    simp only [toAdd_ofAdd, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB, Matrix.one_mulVec] at h3
    refine Multiplicative.toAdd.injective (funext fun i => ?_)
    exact_mod_cast congrFun h3 i
  have surj : Function.Surjective e' := by
    rintro ⟨u, hu⟩
    rw [← he] at hu
    obtain ⟨x, rfl⟩ := hu
    exact ⟨x, rfl⟩
  refine ⟨MulEquiv.ofBijective e' ⟨inj, surj⟩, d.Ad h⁻¹ * B, ?_, fun x => ?_⟩
  · rw [Matrix.det_mul]
    refine IsUnit.mul ?_ hB
    exact isUnit_iff_exists_inv.2 ⟨(d.Ad h).det, by rw [← Matrix.det_mul, ad_inv_mul, Matrix.det_one]⟩
  · show d.Ad h⁻¹ *ᵥ Multiplicative.toAdd (Function.invFun d.y (d.Q.ι (e (Multiplicative.ofAdd x)))) = _
    rw [hι, y_inv, toAdd_ofAdd, Matrix.mulVec_mulVec]

variable {d 𝓕 N}
omit [Algebra ℤ_[p] A] in
theorem functorMap_id_apply {M : Type} [AddCommGroup M] [Module A M] (v : 𝓕.V M) : fm 𝓕.F (LinearMap.id : M →ₗ[A] M) v = v := by
  have := 𝓕.smul M 1 v
  rw [one_smul, map_one, one_smul] at this
  exact this

omit [Algebra ℤ_[p] A] in
theorem prime_pow_smul_functor_eq_zero {k : ℕ} (hN : ∀ v : N.X, (p : A) ^ k • v = 0) (v : 𝓕.V N.X) : (p : R) ^ k • v = 0 := by
  have h1 := 𝓕.smul N.X ((p : A) ^ k) v
  have h2 : ((p : A) ^ k • LinearMap.id : N.X →ₗ[A] N.X) = (0 : A) • LinearMap.id :=
    LinearMap.ext fun u => by simp [hN u]
  rw [h2, 𝓕.smul N.X 0 v, map_zero, zero_smul, map_pow, map_natCast] at h1
  exact h1.symm

variable (d 𝓕 N)
def ev (h : 𝒢) : (inflatedInducedRep d 𝓕 N).V →+ 𝓕.V N.X where
  toFun f := (show Ind d.Q (𝓕.F ⋙ Rep.resFunctor d.π) N from f).1 (d.sc h)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ev_C (h : 𝒢) (r : R) (f : (inflatedInducedRep d 𝓕 N).V) :
    ev d 𝓕 N h ((MvPolynomial.C r : MvPolynomial σ R) • f) = r • ev d 𝓕 N h f := by
  show (indA d.Q (𝓕.F ⋙ Rep.resFunctor d.π) N (MvPolynomial.C r) f).1 (d.sc h) = _
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  rfl

theorem cochainEval_apply {b : ℕ} (c : (uC d.π (inflatedInducedRep d 𝓕 N)).X b) (h : 𝒢) (g) : evalAtSection d 𝓕 N c h g = ev d 𝓕 N h (c.1 g) := rfl

def val (f : (inflatedInducedRep d 𝓕 N).V) : 𝔓 → 𝓕.V N.X := (show Ind d.Q (𝓕.F ⋙ Rep.resFunctor d.π) N from f).1

theorem ev_val (h : 𝒢) (f : (inflatedInducedRep d 𝓕 N).V) : ev d 𝓕 N h f = val d 𝓕 N f (d.sc h) := rfl

theorem val_K (f : (inflatedInducedRep d 𝓕 N).V) (x : 𝔓) (hx : x ∈ d.Q.K) (g : 𝔓) :
    fm 𝓕.F (N.act ⟨x, d.Q.le x hx⟩) (val d 𝓕 N f (g * x)) = val d 𝓕 N f g :=
  (show Ind d.Q (𝓕.F ⋙ Rep.resFunctor d.π) N from f).2 x hx g

theorem y_conj (h : 𝒢) (x : Fin ρ → ℚ_[p]) :
    d.y (Multiplicative.ofAdd x) * d.sc h = d.sc h * d.y (Multiplicative.ofAdd (d.Ad h⁻¹ *ᵥ x)) := by
  rw [← d.un.ad h⁻¹ x, map_inv]; group

variable {d 𝓕 N}
theorem triv_K {k : ℕ} (hG : Good d N k) (x : Fin ρ → ℚ_[p]) (hx : HasIntegralCoordinates x) :
    ∃ hK : d.y (Multiplicative.ofAdd x) ∈ d.Q.K, ∀ v : 𝓕.V N.X, fm 𝓕.F (N.act ⟨_, d.Q.le _ hK⟩) v = v := by
  have hK : d.y (Multiplicative.ofAdd x) ∈ d.Q.K := by
    have := (d.un.lev x 1).2 ⟨hx, one_mem _⟩
    simpa using this
  refine ⟨hK, fun v => ?_⟩
  have hpr : d.pr (d.y (Multiplicative.ofAdd x)) = 1 := by
    have : d.y (Multiplicative.ofAdd x) ∈ d.pr.ker := d.un.ker ▸ ⟨_, rfl⟩
    exact this
  have e : N.act ⟨_, d.Q.le _ hK⟩ = LinearMap.id := LinearMap.ext (hG.1 _ hK hpr)
  rw [e, functorMap_id_apply]

theorem invt {k : ℕ} (hG : Good d N k) {b : ℕ} (c : (uC d.π (inflatedInducedRep d 𝓕 N)).X b) (h : 𝒢) :
    Invt (d.AdjointCoordinates₂ h) (evalAtSection d 𝓕 N c h) := by
  intro u hu g
  have e1 : c.1 (fun i => u * g i) = (inflatedInducedRep d 𝓕 N).ρ u (c.1 g) := c.2.1 u g
  rw [cochainEval_apply, cochainEval_apply, e1, ev_val, ev_val]
  show (𝓕.F.obj (ModuleCat.of A N.X)).ρ (d.π u) (val d 𝓕 N (c.1 g) (d.Q.ι (u : Γ)⁻¹ * d.sc h)) = _
  rw [MonoidHom.mem_ker.1 u.2, map_one, Module.End.one_apply]
  have hx : d.Q.ι u = d.y (Multiplicative.ofAdd (Multiplicative.toAdd (Function.invFun d.y (d.Q.ι u)))) :=
    (y_ker d u).symm
  have e2 : d.Q.ι (u : Γ)⁻¹ * d.sc h = d.sc h * d.y (Multiplicative.ofAdd (-(d.AdjointCoordinates₂ h u))) := by
    rw [map_inv, hx, ← map_inv, ← ofAdd_neg, y_conj, UnipotentGroupData.AdjointCoordinates₂, Matrix.mulVec_neg]
  have hI : HasIntegralCoordinates (-(d.AdjointCoordinates₂ h u)) := fun i => by simpa using hu i
  obtain ⟨hK, hT⟩ := triv_K (𝓕 := 𝓕) hG _ hI
  rw [e2, ← val_K d 𝓕 N (c.1 g) _ hK (d.sc h), hT]

theorem evalCochain_differential {b : ℕ} (c : (uC d.π (inflatedInducedRep d 𝓕 N)).X b) (h : 𝒢) :
    evalAtSection d 𝓕 N ((uC d.π (inflatedInducedRep d 𝓕 N)).d b c) h = IntegralDuality.alternatingFaceSum (b + 1) (evalAtSection d 𝓕 N c h) := by
  funext g
  have e : ((uC d.π (inflatedInducedRep d 𝓕 N)).d b c).1 g = IntegralDuality.alternatingFaceSum (b + 1) c.1 g := if_pos trivial
  rw [cochainEval_apply, e]
  simp only [IntegralDuality.alternatingFaceSum, map_sum, map_zsmul]
  rfl

theorem evalCochain_sub {b : ℕ} (c c' : (uC d.π (inflatedInducedRep d 𝓕 N)).X b) (h : 𝒢) :
    evalAtSection d 𝓕 N (c - c') h = evalAtSection d 𝓕 N c h - evalAtSection d 𝓕 N c' h := by
  funext g
  exact map_sub (ev d 𝓕 N h) _ _

theorem cochainEval_add {b : ℕ} (c c' : (uC d.π (inflatedInducedRep d 𝓕 N)).X b) (h : 𝒢) :
    evalAtSection d 𝓕 N (c + c') h = evalAtSection d 𝓕 N c h + evalAtSection d 𝓕 N c' h := by
  funext g
  exact map_add (ev d 𝓕 N h) _ _

theorem cochainEval_zero {b : ℕ} (h : 𝒢) : evalAtSection d 𝓕 N (0 : (uC d.π (inflatedInducedRep d 𝓕 N)).X b) h = 0 := by
  funext g
  exact map_zero (ev d 𝓕 N h)

theorem evalCochain_C_smul {b : ℕ} (r : R) (c : (uC d.π (inflatedInducedRep d 𝓕 N)).X b) (h : 𝒢) :
    evalAtSection d 𝓕 N ((MvPolynomial.C r : MvPolynomial σ R) • c) h = r • evalAtSection d 𝓕 N c h := by
  funext g
  exact ev_C d 𝓕 N h r _

theorem cocyc {b : ℕ} (c : LinearMap.ker ((uC d.π (inflatedInducedRep d 𝓕 N)).d b)) (h : 𝒢) :
    IntegralDuality.alternatingFaceSum (b + 1) (evalAtSection d 𝓕 N c.1 h) = 0 := by
  rw [← evalCochain_differential, LinearMap.mem_ker.1 c.2, cochainEval_zero]

theorem cobd {k : ℕ} (hG : Good d N k) {b : ℕ} (c c' : LinearMap.ker ((uC d.π (inflatedInducedRep d 𝓕 N)).d b))
    (hcc : (Submodule.Quotient.mk c : ComplexCohomology (uC d.π (inflatedInducedRep d 𝓕 N)) b) = Submodule.Quotient.mk c') (h : 𝒢) :
    Cobd (d.AdjointCoordinates₂ h) b (evalAtSection d 𝓕 N c.1 h - evalAtSection d 𝓕 N c'.1 h) := by
  have hm := Submodule.mem_comap.1 ((Submodule.Quotient.eq _).1 hcc)
  cases b with
  | zero =>
    have e : c.1 - c'.1 = 0 := hm
    show _ = 0
    rw [← evalCochain_sub, e, cochainEval_zero]
  | succ j =>
    obtain ⟨c'', hc''⟩ : c.1 - c'.1 ∈ LinearMap.range ((uC d.π (inflatedInducedRep d 𝓕 N)).d j) := hm
    exact ⟨evalAtSection d 𝓕 N c'' h, invt hG c'' h, by rw [← evalCochain_differential, hc'', evalCochain_sub]⟩

end glob
end AntisymmetrisationCocycle
end UnipotentCohomologyStatements
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory Matrix
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace UnipotentCohomologyStatements
namespace CoefficientNaturality

theorem dvd_transport {p : ℕ} [Fact p.Prime] {ρ : ℕ} (M : Matrix (Fin ρ) (Fin ρ) ℚ_[p]) (hM : ∀ x, HasIntegralCoordinates x → HasIntegralCoordinates (M *ᵥ x))
    (k : ℕ) (u u' v v' : Fin ρ → ℤ_[p])
    (hu : (fun i => (v i : ℚ_[p])) = M *ᵥ fun i => (u i : ℚ_[p]))
    (hu' : (fun i => (v' i : ℚ_[p])) = M *ᵥ fun i => (u' i : ℚ_[p]))
    (h : ∀ i, (p : ℤ_[p]) ^ k ∣ u i - u' i) (i : Fin ρ) : (p : ℤ_[p]) ^ k ∣ v i - v' i := by
  choose t ht using h
  have hI : HasIntegralCoordinates (M *ᵥ fun i => (t i : ℚ_[p])) := hM _ fun i => (t i).2
  refine ⟨⟨_, hI i⟩, ?_⟩
  have e : (fun i => (u i : ℚ_[p])) - (fun i => (u' i : ℚ_[p])) = (p : ℚ_[p]) ^ k • fun i => (t i : ℚ_[p]) :=
    funext fun i => by
      have := congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) (ht i)
      simpa using this
  have e2 : (fun i => (v i : ℚ_[p])) - (fun i => (v' i : ℚ_[p])) = (p : ℚ_[p]) ^ k • (M *ᵥ fun i => (t i : ℚ_[p])) := by
    rw [hu, hu', ← Matrix.mulVec_sub, e, Matrix.mulVec_smul]
  have e3 := congrFun e2 i
  apply Subtype.ext
  simp only [PadicInt.coe_sub]
  exact e3

section glob
variable {p : ℕ} [Fact p.Prime] {A R Γ Γ' 𝔓 𝒢 σ σ' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing R] [Group Γ]
  [Group Γ'] [Group 𝔓] [Group 𝒢] {ρ : ℕ} {d : UnipotentGroupData p Γ Γ' 𝔓 𝒢 σ σ' ρ} {𝓕 : LevelFunctorData A R Γ'} {N : FiniteCoefficientModule A d.Q.Δ}

theorem intg_Ad_mulVec_of_mem {k : 𝒢} (hk : k ∈ d.P.K) (x : Fin ρ → ℚ_[p]) (hx : HasIntegralCoordinates x) : HasIntegralCoordinates (d.Ad k *ᵥ x) := by
  have h1 : d.y (Multiplicative.ofAdd x) ∈ d.Q.K := by
    have := (d.un.lev x 1).2 ⟨hx, one_mem _⟩
    simpa using this
  have h2 := d.scK hk
  have h3 : d.sc k * d.y (Multiplicative.ofAdd x) * (d.sc k)⁻¹ ∈ d.Q.K := mul_mem (mul_mem h2 h1) (inv_mem h2)
  rw [d.un.ad] at h3
  exact ((d.un.lev (d.Ad k *ᵥ x) 1).1 (by simpa using h3)).1

theorem conjugateCoord_mul (h k : 𝒢) (γ : d.π.ker) : d.AdjointCoordinates₂ (h * k) γ = d.Ad k⁻¹ *ᵥ d.AdjointCoordinates₂ h γ := by
  simp only [UnipotentGroupData.AdjointCoordinates₂, _root_.mul_inv_rev, map_mul, Matrix.mulVec_mulVec]

theorem char_uniq (hZ : T.AntisymmetrizationKillsCoboundaries) (hU : T.AlternatingCoefficientsUnique) {k : ℕ} (hG : Good d N k) {b : ℕ} (h : 𝒢)
    {w w' : (Fin (b + 1) → d.π.ker) → 𝓕.V N.X} {f f' : Subs ρ b → 𝓕.V N.X}
    (hw : Char (𝓕.az p) (d.AdjointCoordinates₂ h) w f) (hw' : Char (𝓕.az p) (d.AdjointCoordinates₂ h) w' f') (hc : Cobd (d.AdjointCoordinates₂ h) b (w - w')) :
    f = f' := by
  have hk := AntisymmetrisationCocycle.prime_pow_smul_functor_eq_zero (𝓕 := 𝓕) hG.2
  have z0 := hZ p d.π.ker R (𝓕.V N.X) ρ (𝓕.az p) (d.AdjointCoordinates₂ h) k (AntisymmetrisationCocycle.rationalLattice_coordinate d h) hk b (w - w') hc
  have hs := AntisymmetrisationCocycle.char_sub hw hw'
  obtain ⟨hU1, hU2⟩ := hU p d.π.ker R (𝓕.V N.X) ρ (𝓕.az p) (d.AdjointCoordinates₂ h) k (AntisymmetrisationCocycle.rationalLattice_coordinate d h) hk b
  refine sub_eq_zero.1 (hU1 (f - f') fun z => ?_)
  obtain ⟨γ, z', hz', -, he⟩ := hU2 z 0
  rw [← he, ← hs γ z' hz', z0 γ z' hz']
  simp [alternatingFormOfCoeffs]

theorem char_coef (hZ : T.AntisymmetrizationKillsCoboundaries) (hU : T.AlternatingCoefficientsUnique) (hL : T.ShapiroLatticeCohomology) {k : ℕ} (hG : Good d N k) {b : ℕ}
    (c : LinearMap.ker ((uC d.π (inflatedInducedRep d 𝓕 N)).d b)) (h : 𝒢) (f : Subs ρ b → 𝓕.V N.X) :
    Char (𝓕.az p) (d.AdjointCoordinates₂ h) (evalAtSection d 𝓕 N c.1 h) f ↔ coef d 𝓕 N b h (Submodule.Quotient.mk c) = f := by
  have fwd : ∀ f, Char (𝓕.az p) (d.AdjointCoordinates₂ h) (evalAtSection d 𝓕 N c.1 h) f → coef d 𝓕 N b h (Submodule.Quotient.mk c) = f := by
    intro f hf
    have H : ∃ f', ∃ c' : LinearMap.ker ((uC d.π (inflatedInducedRep d 𝓕 N)).d b),
        Submodule.Quotient.mk c' = (Submodule.Quotient.mk c : (kernelCohomologyInduced d 𝓕 N b).V) ∧
          Char (𝓕.az p) (d.AdjointCoordinates₂ h) (evalAtSection d 𝓕 N c'.1 h) f' := ⟨f, c, rfl, hf⟩
    obtain ⟨c', hc', hch⟩ := Classical.epsilon_spec H
    exact char_uniq hZ hU hG h hch hf (AntisymmetrisationCocycle.cobd hG c' c hc' h)
  refine ⟨fwd f, fun e => ?_⟩
  have hk := AntisymmetrisationCocycle.prime_pow_smul_functor_eq_zero (𝓕 := 𝓕) hG.2
  obtain ⟨f₀, hf₀⟩ := ((hL p d.π.ker R (𝓕.V N.X) ρ (𝓕.az p) (d.AdjointCoordinates₂ h) k (AntisymmetrisationCocycle.rationalLattice_coordinate d h) hk b).1
    (evalAtSection d 𝓕 N c.1 h) (AntisymmetrisationCocycle.invt hG c.1 h) (AntisymmetrisationCocycle.cocyc c h)).1
  rw [← e, fwd f₀ hf₀]
  exact hf₀

theorem mk_surj {b : ℕ} (x : (kernelCohomologyInduced d 𝓕 N b).V) :
    ∃ c : LinearMap.ker ((uC d.π (inflatedInducedRep d 𝓕 N)).d b), (Submodule.Quotient.mk c : (kernelCohomologyInduced d 𝓕 N b).V) = x :=
  Submodule.Quotient.mk_surjective _ x

theorem char_ex (hZ : T.AntisymmetrizationKillsCoboundaries) (hU : T.AlternatingCoefficientsUnique) (hL : T.ShapiroLatticeCohomology) {k : ℕ} (hG : Good d N k) {b : ℕ}
    (c : LinearMap.ker ((uC d.π (inflatedInducedRep d 𝓕 N)).d b)) (h : 𝒢) :
    Char (𝓕.az p) (d.AdjointCoordinates₂ h) (evalAtSection d 𝓕 N c.1 h) (coef d 𝓕 N b h (Submodule.Quotient.mk c)) :=
  (char_coef hZ hU hL hG c h _).2 rfl

theorem coef_add (hZ : T.AntisymmetrizationKillsCoboundaries) (hU : T.AlternatingCoefficientsUnique) (hL : T.ShapiroLatticeCohomology) {k : ℕ} (hG : Good d N k) {b : ℕ} (h : 𝒢)
    (x x' : (kernelCohomologyInduced d 𝓕 N b).V) : coef d 𝓕 N b h (x + x') = coef d 𝓕 N b h x + coef d 𝓕 N b h x' := by
  obtain ⟨c, rfl⟩ := mk_surj x
  obtain ⟨c', rfl⟩ := mk_surj x'
  have := AntisymmetrisationCocycle.char_add (char_ex hZ hU hL hG c h) (char_ex hZ hU hL hG c' h)
  rw [← AntisymmetrisationCocycle.cochainEval_add] at this
  exact (char_coef hZ hU hL hG (c + c') h _).1 this

theorem coef_smul (hZ : T.AntisymmetrizationKillsCoboundaries) (hU : T.AlternatingCoefficientsUnique) (hL : T.ShapiroLatticeCohomology) {k : ℕ} (hG : Good d N k) {b : ℕ} (h : 𝒢) (r : R)
    (x : (kernelCohomologyInduced d 𝓕 N b).V) : coef d 𝓕 N b h ((MvPolynomial.C r : MvPolynomial σ R) • x) = r • coef d 𝓕 N b h x := by
  obtain ⟨c, rfl⟩ := mk_surj x
  have := AntisymmetrisationCocycle.char_smul r (char_ex hZ hU hL hG c h)
  rw [← AntisymmetrisationCocycle.evalCochain_C_smul] at this
  exact (char_coef hZ hU hL hG ((MvPolynomial.C r : MvPolynomial σ R) • c) h _).1 this

theorem coef_level_equivariant (hZ : T.AntisymmetrizationKillsCoboundaries) (hU : T.AlternatingCoefficientsUnique) (hL : T.ShapiroLatticeCohomology) {k : ℕ} (hG : Good d N k) {b : ℕ} (x : (kernelCohomologyInduced d 𝓕 N b).V) :
    IsLevelEquivariant d 𝓕 N fun h => coef d 𝓕 N b h x := by
  obtain ⟨c, rfl⟩ := mk_surj x
  intro h g hg z z' hzz
  beta_reduce
  have hkk := AntisymmetrisationCocycle.prime_pow_smul_functor_eq_zero (𝓕 := 𝓕) hG.2
  obtain ⟨-, hU2⟩ := hU p d.π.ker R (𝓕.V N.X) ρ (𝓕.az p) (d.AdjointCoordinates₂ h) k (AntisymmetrisationCocycle.rationalLattice_coordinate d h) hkk b
  obtain ⟨γ, z₁, hz₁, hd, he⟩ := hU2 z k
  have hI : ∀ j, HasIntegralCoordinates (d.Ad g⁻¹ *ᵥ fun i => (z₁ j i : ℚ_[p])) := fun j => intg_Ad_mulVec_of_mem (inv_mem hg) _ fun i => (z₁ j i).2
  let z₁' : Fin b → Fin ρ → ℤ_[p] := fun j i => ⟨_, hI j i⟩
  have hz₁' : ∀ j i, d.AdjointCoordinates₂ (h * g) (γ j) i = z₁' j i := fun j i => by
    rw [conjugateCoord_mul]
    have : d.AdjointCoordinates₂ h (γ j) = fun i => (z₁ j i : ℚ_[p]) := funext (hz₁ j)
    rw [this]
  have hw : evalAtSection d 𝓕 N c.1 h =
      fun g' => fm 𝓕.F (N.act ⟨d.sc g, d.Q.le _ (d.scK hg)⟩) (evalAtSection d 𝓕 N c.1 (h * g) g') := by
    funext g'
    rw [AntisymmetrisationCocycle.cochainEval_apply, AntisymmetrisationCocycle.cochainEval_apply, AntisymmetrisationCocycle.ev_val, AntisymmetrisationCocycle.ev_val, map_mul]
    exact (AntisymmetrisationCocycle.val_K d 𝓕 N _ _ (d.scK hg) (d.sc h)).symm
  refine (he _).symm.trans ((char_ex hZ hU hL hG c h γ z₁ hz₁).symm.trans ?_)
  rw [hw]
  refine (AntisymmetrisationCocycle.antisymmetrise_map (fm 𝓕.F (N.act ⟨d.sc g, d.Q.le _ (d.scK hg)⟩)).toAddMonoidHom (MonoidHom.id _)
    (evalAtSection d 𝓕 N c.1 (h * g)) γ).trans ?_
  show fm _ _ (antisymmetrise (evalAtSection d 𝓕 N c.1 (h * g)) γ) = _
  refine (congrArg _ (char_ex hZ hU hL hG c (h * g) γ z₁' hz₁')).trans
    (congrArg _ (AntisymmetrisationCocycle.dsum_eq_of_pow_dvd_sub _ k hkk _ _ _ fun j i => ?_))
  refine dvd_transport (d.Ad g⁻¹) (fun x hx => intg_Ad_mulVec_of_mem (inv_mem hg) x hx) k (z₁ j) (z j) (z₁' j) (z' j) rfl ?_
    (hd j) i
  rw [hzz j, Matrix.mulVec_mulVec, AntisymmetrisationCocycle.ad_inv_mul, Matrix.one_mulVec]

theorem kernelConj_val (x : Γ) (γ : d.π.ker) : ((cjK d.π x γ : d.π.ker) : Γ) = x⁻¹ * γ * x := by
  simp [cjK]

theorem latticeCoordinates_kernelConj (g : Γ') (h : 𝒢) (γ : d.π.ker) : d.AdjointCoordinates₂ (d.P.ι g⁻¹ * h) (cjK d.π (d.s g) γ) = d.AdjointCoordinates₂ h γ := by
  have e1 : d.Q.ι (cjK d.π (d.s g) γ : Γ) = d.sc (d.P.ι g⁻¹) * d.Q.ι γ * (d.sc (d.P.ι g⁻¹))⁻¹ := by
    rw [kernelConj_val]
    simp only [map_mul, map_inv, d.un.iota_section, inv_inv]
  have e2 : d.Q.ι (cjK d.π (d.s g) γ : Γ) = d.y (Multiplicative.ofAdd (d.Ad (d.P.ι g⁻¹) *ᵥ
      Multiplicative.toAdd (Function.invFun d.y (d.Q.ι γ)))) := by
    rw [e1, ← d.un.ad, ofAdd_toAdd, AntisymmetrisationCocycle.y_ker]
  simp only [UnipotentGroupData.AdjointCoordinates₂]
  rw [e2, AntisymmetrisationCocycle.y_inv, toAdd_ofAdd, Matrix.mulVec_mulVec, ← map_mul]
  congr 2
  group

theorem ev_rho (g : Γ') (h : 𝒢) (f : (inflatedInducedRep d 𝓕 N).V) :
    AntisymmetrisationCocycle.ev d 𝓕 N h ((inflatedInducedRep d 𝓕 N).ρ (d.s g) f) =
      (𝓕.F.obj (ModuleCat.of A N.X)).ρ g (AntisymmetrisationCocycle.ev d 𝓕 N (d.P.ι g⁻¹ * h) f) := by
  rw [AntisymmetrisationCocycle.ev_val, AntisymmetrisationCocycle.ev_val]
  show (𝓕.F.obj (ModuleCat.of A N.X)).ρ (d.π (d.s g)) (AntisymmetrisationCocycle.val d 𝓕 N f (d.Q.ι (d.s g)⁻¹ * d.sc h)) = _
  rw [d.sec, map_inv, d.un.iota_section, map_mul, map_inv, map_inv]

theorem coef_rho (hZ : T.AntisymmetrizationKillsCoboundaries) (hU : T.AlternatingCoefficientsUnique) (hL : T.ShapiroLatticeCohomology) {k : ℕ} (hG : Good d N k) {b : ℕ} (g : Γ') (h : 𝒢)
    (x : (kernelCohomologyInduced d 𝓕 N b).V) : coef d 𝓕 N b h ((kernelCohomologyInduced d 𝓕 N b).ρ g x) =
      fun I => (𝓕.F.obj (ModuleCat.of A N.X)).ρ g (coef d 𝓕 N b (d.P.ι g⁻¹ * h) x I) := by
  obtain ⟨c, rfl⟩ := CoefficientNaturality.mk_surj x
  have hc := CoefficientNaturality.char_ex hZ hU hL hG c (d.P.ι g⁻¹ * h)
  have hm := AntisymmetrisationCocycle.char_map ((𝓕.F.obj (ModuleCat.of A N.X)).ρ g) (cjK d.π (d.s g)) hc
  have eY : (fun x => d.AdjointCoordinates₂ (d.P.ι g⁻¹ * h) (cjK d.π (d.s g) x)) = d.AdjointCoordinates₂ h := funext fun γ => latticeCoordinates_kernelConj g h γ
  have ew : (fun γ' => (𝓕.F.obj (ModuleCat.of A N.X)).ρ g (evalAtSection d 𝓕 N c.1 (d.P.ι g⁻¹ * h) fun i => cjK d.π (d.s g) (γ' i))) =
      evalAtSection d 𝓕 N ((uM d.π (𝟙 (inflatedInducedRep d 𝓕 N)) (d.s g)).f b c.1) h := by
    funext γ'
    refine (ev_rho g h _).symm.trans ?_
    exact congrArg (AntisymmetrisationCocycle.ev d 𝓕 N h) (conjugationCochainMap_val d.π (𝟙 (inflatedInducedRep d 𝓕 N)) (d.s g) b c.1 γ').symm
  rw [eY, ew] at hm
  exact (CoefficientNaturality.char_coef hZ hU hL hG ((uM d.π (𝟙 (inflatedInducedRep d 𝓕 N)) (d.s g)).cocycleMap₃ b c) h _).1 hm

theorem coef_nat (hZ : T.AntisymmetrizationKillsCoboundaries) (hU : T.AlternatingCoefficientsUnique) (hL : T.ShapiroLatticeCohomology) {k : ℕ} (hG : Good d N k) {N' : FiniteCoefficientModule A d.Q.Δ} {k' : ℕ}
    (u : FiniteCoefficientModule.Hom N N') (hG' : Good d N' k') {b : ℕ} (h : 𝒢) (x : (kernelCohomologyInduced d 𝓕 N b).V) :
    coef d 𝓕 N' b h ((kernelCohomologyMap d.π d.s (indMap d.Q (𝓕.F ⋙ Rep.resFunctor d.π) u) b).hom x) =
      fun I => fm 𝓕.F u.1 (coef d 𝓕 N b h x I) := by
  obtain ⟨c, rfl⟩ := CoefficientNaturality.mk_surj x
  have hc := CoefficientNaturality.char_ex hZ hU hL hG c h
  have hm := AntisymmetrisationCocycle.char_map (fm 𝓕.F u.1) (cjK d.π 1) hc
  have eY : (fun x => d.AdjointCoordinates₂ h (cjK d.π 1 x)) = d.AdjointCoordinates₂ h := funext fun γ => by
    congr 1
    apply Subtype.ext
    rw [kernelConj_val]
    simp
  have ew : (fun γ' => fm 𝓕.F u.1 (evalAtSection d 𝓕 N c.1 h fun i => cjK d.π 1 (γ' i))) =
      evalAtSection d 𝓕 N' ((uM d.π (indMap d.Q (𝓕.F ⋙ Rep.resFunctor d.π) u) 1).f b c.1) h := by
    funext γ'
    refine Eq.trans ?_ (congrArg (AntisymmetrisationCocycle.ev d 𝓕 N' h) (conjugationCochainMap_val d.π _ 1 b c.1 γ').symm)
    rw [map_one, Module.End.one_apply]
    rfl
  rw [eY, ew] at hm
  exact (CoefficientNaturality.char_coef hZ hU hL hG' ((uM d.π (indMap d.Q (𝓕.F ⋙ Rep.resFunctor d.π) u) 1).cocycleMap₃ b c) h _).1 hm

end glob
end CoefficientNaturality
end UnipotentCohomologyStatements
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory Matrix
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace UnipotentCohomologyStatements
namespace MinorRowEigenvalue

section loc
variable {p : ℕ} [Fact p.Prime] {ρ b : ℕ}

def rows (I : Subs ρ b) (c : Fin b → ℤ_[p]) : Fin b → Fin ρ → ℤ_[p] :=
  fun j i => if i = I.1.orderEmbOfFin I.2 j then c j else 0

theorem columnMinor_rows (I J : Subs ρ b) (c : Fin b → ℤ_[p]) :
    columnMinor₂ (rows I c) J = if J = I then ∏ j, c j else 0 := by
  split_ifs with hJ
  · subst hJ
    unfold columnMinor₂
    rw [show (Matrix.of fun j i => rows J c j (J.1.orderEmbOfFin J.2 i)) = Matrix.diagonal c from ?_,
      Matrix.det_diagonal]
    ext j i
    by_cases hij : j = i
    · subst hij; simp [rows]
    · have : J.1.orderEmbOfFin J.2 i ≠ J.1.orderEmbOfFin J.2 j := fun e => hij ((J.1.orderEmbOfFin J.2).injective e).symm
      simp only [Matrix.of_apply, rows, Matrix.diagonal_apply, if_neg this, if_neg hij]
  · have : ∃ l, J.1.orderEmbOfFin J.2 l ∉ I.1 := by
      by_contra hc
      push Not at hc
      apply hJ
      apply Subtype.ext
      have hsub : J.1 ⊆ I.1 := fun i hi => by
        have hr : i ∈ Set.range (J.1.orderEmbOfFin J.2) := by
          rw [Finset.range_orderEmbOfFin]; exact hi
        obtain ⟨l, rfl⟩ := hr
        exact hc l
      exact Finset.eq_of_subset_of_card_le hsub (by rw [I.2, J.2])
    obtain ⟨l, hl⟩ := this
    unfold columnMinor₂
    refine Matrix.det_eq_zero_of_column_eq_zero l fun j => ?_
    simp only [Matrix.of_apply, rows]
    rw [if_neg]
    intro he
    exact hl (he ▸ Finset.orderEmbOfFin_mem _ _ _)

theorem dsum_rows_eq_prod_smul {T X : Type} [CommRing T] [AddCommGroup X] [Module T X] (a : ℤ_[p] →+* T) (f : Subs ρ b → X)
    (I : Subs ρ b) (c : Fin b → ℤ_[p]) : alternatingFormOfCoeffs a f (rows I c) = a (∏ j, c j) • f I := by
  unfold alternatingFormOfCoeffs
  simp only [columnMinor_rows]
  rw [Finset.sum_eq_single I]
  · simp
  · intro J _ hJ
    simp [hJ]
  · intro hI
    exact absurd (Finset.mem_univ I) hI

theorem rows_coe (I : Subs ρ b) (c : Fin b → ℤ_[p]) (j : Fin b) :
    (fun i => ((rows I c j i : ℤ_[p]) : ℚ_[p])) = Pi.single (I.1.orderEmbOfFin I.2 j) (c j : ℚ_[p]) := by
  funext i
  by_cases hi : i = I.1.orderEmbOfFin I.2 j <;> simp [rows, hi]

theorem dvd_of_norm (k : ℕ) (x : ℤ_[p]) (hx : ‖(x : ℚ_[p])‖ ≤ ‖(p : ℚ_[p])‖ ^ k) : (p : ℤ_[p]) ^ k ∣ x := by
  refine Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow x k).1 ?_)
  rw [Padic.norm_p, inv_pow] at hx
  rw [_root_.zpow_neg, zpow_natCast]
  exact hx

end loc

section glob
variable {p : ℕ} [Fact p.Prime] {A R Γ Γ' 𝔓 𝒢 σ σ' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing R] [Group Γ]
  [Group Γ'] [Group 𝔓] [Group 𝒢] {ρ : ℕ} {d : UnipotentGroupData p Γ Γ' 𝔓 𝒢 σ σ' ρ} {𝓕 : LevelFunctorData A R Γ'} {N : FiniteCoefficientModule A d.Q.Δ}

theorem unit_coe_mul_inv (u : ℤ_[p]ˣ) : ((u : ℤ_[p]) : ℚ_[p]) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
  rw [← PadicInt.coe_mul, Units.mul_inv, PadicInt.coe_one]

theorem cong_eig {k b : ℕ} (m : 𝒢) (hm : m ∈ d.P.K) (ζ : Fin ρ → ℤ_[p]ˣ)
    (hζ : ∀ i l, ‖(d.Ad m - Matrix.diagonal fun i => ((ζ i : ℤ_[p]) : ℚ_[p])) i l‖ ≤ ‖(p : ℚ_[p])‖ ^ k)
    (I : Subs ρ b) (z' : Fin b → Fin ρ → ℤ_[p])
    (hz' : ∀ j, (fun i => (z' j i : ℚ_[p])) = d.Ad m⁻¹ *ᵥ fun i => ((rows I (fun _ => 1) j i : ℤ_[p]) : ℚ_[p])) (j : Fin b)
    (i : Fin ρ) :
    (p : ℤ_[p]) ^ k ∣ z' j i - rows I (fun j => (((ζ (I.1.orderEmbOfFin I.2 j))⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) j i := by
  set w := rows I (fun j => (((ζ (I.1.orderEmbOfFin I.2 j))⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))
  have hw : HasIntegralCoordinates (d.Ad m *ᵥ fun i => (w j i : ℚ_[p])) := CoefficientNaturality.intg_Ad_mulVec_of_mem hm _ fun i => (w j i).2
  let u' : Fin ρ → ℤ_[p] := fun i => ⟨_, hw i⟩
  refine CoefficientNaturality.dvd_transport (d.Ad m⁻¹) (fun x hx => CoefficientNaturality.intg_Ad_mulVec_of_mem (inv_mem hm) x hx) k
    (rows I (fun _ => 1) j) u' (z' j) (w j) (hz' j) ?_ (fun i => dvd_of_norm k _ ?_) i
  · show _ = d.Ad m⁻¹ *ᵥ (d.Ad m *ᵥ _)
    rw [Matrix.mulVec_mulVec, AntisymmetrisationCocycle.ad_inv_mul, Matrix.one_mulVec]
  · set e := I.1.orderEmbOfFin I.2 j
    have e0 : ((rows I (fun _ => 1) j i : ℤ_[p]) : ℚ_[p]) = if i = e then 1 else 0 := by
      by_cases hi : i = e <;> simp [rows, hi, e]
    have e1 : ((u' i : ℤ_[p]) : ℚ_[p]) = d.Ad m i e * (((ζ e)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by
      show (d.Ad m *ᵥ fun i => (w j i : ℚ_[p])) i = _
      rw [rows_coe I _ j]
      simp [Matrix.mulVec, dotProduct_single, e]
    have e2 : ((rows I (fun _ => 1) j i - u' i : ℤ_[p]) : ℚ_[p]) =
        -((d.Ad m - Matrix.diagonal fun i => ((ζ i : ℤ_[p]) : ℚ_[p])) i e * (((ζ e)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) := by
      rw [PadicInt.coe_sub, e0, e1, Matrix.sub_apply, Matrix.diagonal_apply]
      by_cases hi : i = e
      · subst hi
        simp only [if_true]
        rw [sub_mul, unit_coe_mul_inv]
        ring
      · simp only [if_neg hi]
        ring
    rw [e2, norm_neg, norm_mul]
    have hu : ‖((((ζ e)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])‖ = 1 := PadicInt.isUnit_iff.1 (Units.isUnit _)
    rw [hu, mul_one]
    exact hζ i e

theorem prod_rows (I : Subs ρ b) (ζ : Fin ρ → ℤ_[p]ˣ) :
    ∏ j, (((ζ (I.1.orderEmbOfFin I.2 j))⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = (((∏ i ∈ I.1, ζ i)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by
  rw [← Finset.prod_inv_distrib, Units.coe_prod]
  refine (Finset.prod_image (f := fun i => (((ζ i)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))
    fun x _ y _ e => (I.1.orderEmbOfFin I.2).injective e).symm.trans ?_
  rw [Finset.image_orderEmbOfFin_univ]

theorem coef_eig (hZ : T.AntisymmetrizationKillsCoboundaries) (hU : T.AlternatingCoefficientsUnique) (hL : T.ShapiroLatticeCohomology) {k : ℕ} (hG : Good d N k) {b : ℕ} (g : Γ') (c : R) (e : A)
    (ζ : Fin ρ → ℤ_[p]ˣ) (hg : d.P.ι g ∈ d.P.K) (hcm : ∀ x, Commute (d.P.ι g) x)
    (hcv : ∀ v : 𝓕.V N.X, c • (𝓕.F.obj (ModuleCat.of A N.X)).ρ g v = v)
    (he : ∀ v, N.act ⟨_, d.Q.le _ (d.scK hg)⟩ v = e • v)
    (hζ : ∀ i l, ‖(d.Ad (d.P.ι g) - Matrix.diagonal fun i => ((ζ i : ℤ_[p]) : ℚ_[p])) i l‖ ≤ ‖(p : ℚ_[p])‖ ^ k)
    (h : 𝒢) (x : (kernelCohomologyInduced d 𝓕 N b).V) (I : Subs ρ b) :
    c • coef d 𝓕 N b h ((kernelCohomologyInduced d 𝓕 N b).ρ g x) I =
      𝓕.sR (e * algebraMap ℤ_[p] A ((∏ i ∈ I.1, ζ i)⁻¹ : ℤ_[p]ˣ)) • coef d 𝓕 N b h x I := by
  rw [CoefficientNaturality.coef_rho hZ hU hL hG g h x, hcv]
  have hh : d.P.ι g⁻¹ * h * d.P.ι g = h := by rw [map_inv, mul_assoc, ← (hcm h).eq]; group
  have hz' : ∀ j, HasIntegralCoordinates (d.Ad (d.P.ι g)⁻¹ *ᵥ fun i => ((rows I (fun _ => 1) j i : ℤ_[p]) : ℚ_[p])) :=
    fun j => CoefficientNaturality.intg_Ad_mulVec_of_mem (inv_mem hg) _ fun i => (rows I (fun _ => 1) j i).2
  let z' : Fin b → Fin ρ → ℤ_[p] := fun j i => ⟨_, hz' j i⟩
  have hzz : ∀ j, (fun i => ((rows I (fun _ => 1) j i : ℤ_[p]) : ℚ_[p])) =
      d.Ad (d.P.ι g) *ᵥ fun i => (z' j i : ℚ_[p]) := fun j => by
    show _ = d.Ad (d.P.ι g) *ᵥ (d.Ad (d.P.ι g)⁻¹ *ᵥ _)
    rw [Matrix.mulVec_mulVec, AntisymmetrisationCocycle.ad_mul_inv, Matrix.one_mulVec]
  have key := CoefficientNaturality.coef_level_equivariant hZ hU hL hG x (d.P.ι g⁻¹ * h) (d.P.ι g) hg _ z' hzz
  beta_reduce at key
  rw [hh] at key
  have hact : N.act ⟨_, d.Q.le _ (d.scK hg)⟩ = e • LinearMap.id := LinearMap.ext he
  rw [hact, 𝓕.smul, dsum_rows_eq_prod_smul,
    AntisymmetrisationCocycle.dsum_eq_of_pow_dvd_sub (𝓕.az p) k (AntisymmetrisationCocycle.prime_pow_smul_functor_eq_zero hG.2) _ z' _ (cong_eig (d.P.ι g) hg ζ hζ I z' fun j => rfl),
    dsum_rows_eq_prod_smul] at key
  simp only [Finset.prod_const_one, map_one, one_smul] at key
  rw [key, map_mul, mul_smul, prod_rows]
  rfl

end glob
end MinorRowEigenvalue
end UnipotentCohomologyStatements
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace UnipotentCohomologyStatements

theorem coSpec_holds (hZ : T.AntisymmetrizationKillsCoboundaries) (hU : T.AlternatingCoefficientsUnique) (hL : T.ShapiroLatticeCohomology) : T.CoSpec := by
  intro p _ A Γ Γ' 𝔓 𝒢 σ σ' _ _ _ _ _ _ ρ d N k b hG R _ 𝓕
  exact ⟨AntisymmetrisationCocycle.rationalLattice_coordinate d, AntisymmetrisationCocycle.prime_pow_smul_functor_eq_zero hG.2, fun c h => AntisymmetrisationCocycle.invt hG c h,
    fun c h f => CoefficientNaturality.char_coef hZ hU hL hG c h f, fun h x x' => CoefficientNaturality.coef_add hZ hU hL hG h x x',
    fun h r x => CoefficientNaturality.coef_smul hZ hU hL hG h r x, fun x => CoefficientNaturality.coef_level_equivariant hZ hU hL hG x⟩

theorem coNat_holds (hZ : T.AntisymmetrizationKillsCoboundaries) (hU : T.AlternatingCoefficientsUnique) (hL : T.ShapiroLatticeCohomology) : T.CoNat := by
  intro p _ A Γ Γ' 𝔓 𝒢 σ σ' _ _ _ _ _ _ ρ d N k b hG R _ 𝓕
  exact ⟨fun g h x I => congrFun (CoefficientNaturality.coef_rho hZ hU hL hG g h x) I,
    fun N' k' u hG' h x I => congrFun (CoefficientNaturality.coef_nat hZ hU hL hG u hG' h x) I⟩

theorem coEig_holds (hZ : T.AntisymmetrizationKillsCoboundaries) (hU : T.AlternatingCoefficientsUnique) (hL : T.ShapiroLatticeCohomology) : T.CoEig := by
  intro p _ A Γ Γ' 𝔓 𝒢 σ σ' _ _ _ _ _ _ ρ d N k b hG R _ 𝓕 g c e ζ hg hcm hcv he hζ h x I
  exact MinorRowEigenvalue.coef_eig hZ hU hL hG g c e ζ hg hcm hcv he hζ h x I

end UnipotentCohomologyStatements
end Classicality

end
end
section

open Matrix
open scoped Classical

noncomputable section
namespace Classicality
namespace MinorCongruence
open UnipotentCohomologyStatements
variable {p : ℕ} [Fact p.Prime] {ρ b : ℕ}

def eJ (J : Subs ρ b) : Fin b → Fin ρ → ℤ_[p] := fun j => Pi.single (J.1.orderEmbOfFin J.2 j) 1

def trM (M : Matrix (Fin ρ) (Fin ρ) ℤ_[p]) (z : Fin b → Fin ρ → ℤ_[p]) : Fin b → Fin ρ → ℤ_[p] := fun j => M *ᵥ z j

theorem minor_eJ_eq (J I : Subs ρ b) : columnMinor₂ (eJ (p := p) J) I = if J = I then 1 else 0 := by
  unfold columnMinor₂ eJ
  split_ifs with h
  · subst h
    convert Matrix.det_one (R := ℤ_[p]) (n := Fin b)
    ext j i
    simp only [Matrix.of_apply, Matrix.one_apply, Pi.single_apply, (J.1.orderEmbOfFin J.2).injective.eq_iff]
    by_cases hji : j = i
    · subst hji; simp
    · rw [if_neg (Ne.symm hji), if_neg hji]
  · have hs : ¬ I.1 ⊆ J.1 := fun hs => h (Subtype.ext (Finset.eq_of_subset_of_card_le hs (by rw [I.2, J.2])).symm)
    obtain ⟨x, hxI, hxJ⟩ := Finset.not_subset.1 hs
    have hx : x ∈ Set.range (I.1.orderEmbOfFin I.2) := by rw [Finset.range_orderEmbOfFin]; exact hxI
    obtain ⟨i, hi⟩ := hx
    refine Matrix.det_eq_zero_of_column_eq_zero i fun j => ?_
    simp only [Matrix.of_apply, hi, Pi.single_apply]
    rw [if_neg]
    rintro rfl
    exact hxJ (Finset.orderEmbOfFin_mem _ _ _)

def minorAlternatingMap (I : Subs ρ b) : (Fin ρ → ℤ_[p]) [⋀^Fin b]→ₗ[ℤ_[p]] ℤ_[p] :=
  (Matrix.detRowAlternating : (Fin b → ℤ_[p]) [⋀^Fin b]→ₗ[ℤ_[p]] ℤ_[p]).compLinearMap
    (LinearMap.funLeft ℤ_[p] ℤ_[p] (I.1.orderEmbOfFin I.2))

theorem minorAlternatingMap_apply (I : Subs ρ b) (z : Fin b → Fin ρ → ℤ_[p]) : minorAlternatingMap I z = columnMinor₂ z I := rfl

def lam (M : Matrix (Fin ρ) (Fin ρ) ℤ_[p]) : Matrix (Subs ρ b) (Subs ρ b) ℤ_[p] := Matrix.of fun J I => columnMinor₂ (trM M (eJ J)) I

theorem perm_of_inj (v : Fin b → Fin ρ) (hv : Function.Injective v) : ∃ (J : Subs ρ b) (τ : Equiv.Perm (Fin b)),
    ∀ j, J.1.orderEmbOfFin J.2 (τ j) = v j := by
  let J : Subs ρ b := ⟨Finset.univ.image v, by rw [Finset.card_image_of_injective _ hv]; simp⟩
  let f : Fin b → Fin b := fun j => (J.1.orderIsoOfFin J.2).symm ⟨v j, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hf : ∀ j, J.1.orderEmbOfFin J.2 (f j) = v j := fun j => by
    rw [← Finset.coe_orderIsoOfFin_apply]; simp [f]
  have inj : Function.Injective f := fun a c h => hv (by rw [← hf a, ← hf c, h])
  exact ⟨J, Equiv.ofBijective f (Finite.injective_iff_bijective.1 inj), hf⟩

theorem sum_ev {κ : Type} (s : Finset κ) (f : κ → (Fin ρ → ℤ_[p]) [⋀^Fin b]→ₗ[ℤ_[p]] ℤ_[p]) (v : Fin b → Fin ρ → ℤ_[p]) :
    (∑ J ∈ s, f J) v = ∑ J ∈ s, f J v := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert J s hJ ih => rw [Finset.sum_insert hJ, Finset.sum_insert hJ, AlternatingMap.add_apply, ih]

theorem cauchyBinet_minorAlternatingMap (M : Matrix (Fin ρ) (Fin ρ) ℤ_[p]) (I : Subs ρ b) :
    (minorAlternatingMap I).compLinearMap (Matrix.mulVecLin M) = ∑ J, lam M J I • minorAlternatingMap J := by
  refine (Pi.basisFun ℤ_[p] (Fin ρ)).ext_alternating fun v hv => ?_
  obtain ⟨J₀, τ, hτ⟩ := perm_of_inj v hv
  have e : (fun i => Pi.basisFun ℤ_[p] (Fin ρ) (v i)) = eJ J₀ ∘ τ := by
    funext i; simp [eJ, hτ]
  rw [e, AlternatingMap.map_perm, AlternatingMap.map_perm]
  congr 1
  rw [AlternatingMap.compLinearMap_apply, minorAlternatingMap_apply]
  simp only [sum_ev, AlternatingMap.smul_apply, minorAlternatingMap_apply, minor_eJ_eq, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

theorem cb (M : Matrix (Fin ρ) (Fin ρ) ℤ_[p]) (z : Fin b → Fin ρ → ℤ_[p]) (I : Subs ρ b) :
    columnMinor₂ (trM M z) I = ∑ J, columnMinor₂ z J * lam M J I := by
  have := congrArg (fun f => f z) (cauchyBinet_minorAlternatingMap M I)
  simp only [AlternatingMap.compLinearMap_apply, sum_ev, AlternatingMap.smul_apply,
    minorAlternatingMap_apply, smul_eq_mul] at this
  exact this.trans (Finset.sum_congr rfl fun J _ => mul_comm _ _)

theorem rowwiseMulVec_mul (M M' : Matrix (Fin ρ) (Fin ρ) ℤ_[p]) (z : Fin b → Fin ρ → ℤ_[p]) :
    trM (M * M') z = trM M (trM M' z) := funext fun _ => (Matrix.mulVec_mulVec _ _ _).symm

theorem lam_mul (M M' : Matrix (Fin ρ) (Fin ρ) ℤ_[p]) : lam (b := b) (M * M') = lam M' * lam M := by
  ext J I
  rw [Matrix.mul_apply]
  show columnMinor₂ (trM (M * M') (eJ J)) I = _
  rw [rowwiseMulVec_mul, cb]
  rfl

theorem lam_one : lam (b := b) (1 : Matrix (Fin ρ) (Fin ρ) ℤ_[p]) = 1 := by
  ext J I
  have : trM (1 : Matrix (Fin ρ) (Fin ρ) ℤ_[p]) (eJ J) = eJ J := funext fun _ => Matrix.one_mulVec _
  simp only [lam, Matrix.of_apply, this, minor_eJ_eq, Matrix.one_apply]

theorem lam_unit (M : Matrix (Fin ρ) (Fin ρ) ℤ_[p]) (hM : IsUnit M.det) : IsUnit (lam (b := b) M).det := by
  have h : lam (b := b) M * lam M⁻¹ = 1 := by rw [← lam_mul, Matrix.nonsing_inv_mul _ hM, lam_one]
  exact Matrix.isUnit_det_of_right_inverse h

def compoundCharpoly (M : Matrix (Fin ρ) (Fin ρ) ℤ_[p]) (b : ℕ) : Polynomial ℤ_[p] := (lam (b := b) M).charpoly

theorem compoundCharpoly_monic (M : Matrix (Fin ρ) (Fin ρ) ℤ_[p]) : (compoundCharpoly M b).Monic := Matrix.charpoly_monic _

theorem isUnit_compoundCharpoly_coeff_zero (M : Matrix (Fin ρ) (Fin ρ) ℤ_[p]) (hM : IsUnit M.det) : IsUnit ((compoundCharpoly M b).coeff 0) := by
  have h := Matrix.det_eq_sign_charpoly_coeff (lam (b := b) M)
  have h2 : IsUnit ((-1 : ℤ_[p]) ^ Fintype.card (Subs ρ b) * (compoundCharpoly M b).coeff 0) := h ▸ lam_unit M hM
  exact isUnit_of_mul_isUnit_right h2

theorem pow_dvd_minor_sub_of_entries (k : ℕ) (z z' : Fin b → Fin ρ → ℤ_[p]) (h : ∀ j i, (p : ℤ_[p]) ^ k ∣ z j i - z' j i) (I : Subs ρ b) :
    (p : ℤ_[p]) ^ k ∣ columnMinor₂ z I - columnMinor₂ z' I := by
  let q := Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ k})
  have e : (Matrix.of fun j i => z j (I.1.orderEmbOfFin I.2 i)).map q = (Matrix.of fun j i => z' j (I.1.orderEmbOfFin I.2 i)).map q := by
    ext j i
    exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (h j _))
  have := congrArg Matrix.det e
  have h1 : q (columnMinor₂ z I) = q (columnMinor₂ z' I) := (RingHom.map_det q _).trans (this.trans (RingHom.map_det q _).symm)
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h1)

end MinorCongruence
end Classicality
end
end
section

open Matrix
open scoped Classical

noncomputable section
namespace Classicality
namespace IntegralMatrixAction
open UnipotentCohomologyStatements MinorCongruence
variable {p : ℕ} [Fact p.Prime] {T X : Type} [CommRing T] [AddCommGroup X] [Module T X] {ρ b : ℕ}

def actF (a : ℤ_[p] →+* T) (L : Matrix (Subs ρ b) (Subs ρ b) ℤ_[p]) (u : Subs ρ b → X) : Subs ρ b → X :=
  fun J => ∑ I, a (L J I) • u I

theorem dsum_trM_eq_dsum_actF (a : ℤ_[p] →+* T) (M : Matrix (Fin ρ) (Fin ρ) ℤ_[p]) (u : Subs ρ b → X) (y : Fin b → Fin ρ → ℤ_[p]) :
    alternatingFormOfCoeffs a u (trM M y) = alternatingFormOfCoeffs a (actF a (lam M) u) y := by
  simp only [alternatingFormOfCoeffs, actF, cb, map_sum, map_mul, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem dsum_eJ_eq_apply (a : ℤ_[p] →+* T) (u : Subs ρ b → X) (J : Subs ρ b) : alternatingFormOfCoeffs a u (eJ J) = u J := by
  simp only [alternatingFormOfCoeffs, minor_eJ_eq]
  simp

theorem uniq (a : ℤ_[p] →+* T) (u u' : Subs ρ b → X) (h : ∀ y, alternatingFormOfCoeffs a u y = alternatingFormOfCoeffs a u' y) : u = u' :=
  funext fun J => by rw [← dsum_eJ_eq_apply a u J, ← dsum_eJ_eq_apply a u' J, h]

theorem minorSum_smul (a : ℤ_[p] →+* T) (r : T) (u : Subs ρ b → X) (y : Fin b → Fin ρ → ℤ_[p]) :
    alternatingFormOfCoeffs a (r • u) y = r • alternatingFormOfCoeffs a u y := by
  simp only [alternatingFormOfCoeffs, Finset.smul_sum, Pi.smul_apply]
  exact Finset.sum_congr rfl fun I _ => smul_comm _ _ _

theorem minorSum_congr_of_dvd (a : ℤ_[p] →+* T) (k : ℕ) (hk : ∀ v : X, (p : T) ^ k • v = 0) (u : Subs ρ b → X)
    (z z' : Fin b → Fin ρ → ℤ_[p]) (h : ∀ j i, (p : ℤ_[p]) ^ k ∣ z j i - z' j i) : alternatingFormOfCoeffs a u z = alternatingFormOfCoeffs a u z' := by
  refine Finset.sum_congr rfl fun I _ => ?_
  obtain ⟨t, ht⟩ := pow_dvd_minor_sub_of_entries k z z' h I
  rw [sub_eq_iff_eq_add'.1 ht, map_add, add_smul, map_mul, mul_smul, map_pow, map_natCast, hk, add_zero]

theorem subsetMatrixAction_mul (a : ℤ_[p] →+* T) (L L' : Matrix (Subs ρ b) (Subs ρ b) ℤ_[p]) (u : Subs ρ b → X) :
    actF a (L * L') u = actF a L (actF a L' u) := by
  funext J
  simp only [actF, Matrix.mul_apply, map_sum, map_mul, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem subsetMatrixAction_one (a : ℤ_[p] →+* T) (u : Subs ρ b → X) : actF a 1 u = u := by
  funext J
  simp [actF, Matrix.one_apply]

theorem subsetMatrixAction_pow_succ (a : ℤ_[p] →+* T) (L : Matrix (Subs ρ b) (Subs ρ b) ℤ_[p]) (u : Subs ρ b → X) (m : ℕ) :
    actF a (L ^ (m + 1)) u = actF a L (actF a (L ^ m) u) := by
  rw [pow_succ', subsetMatrixAction_mul]

theorem subsetMatrixAction_sum (a : ℤ_[p] →+* T) {κ : Type} (s : Finset κ) (L : κ → Matrix (Subs ρ b) (Subs ρ b) ℤ_[p]) (u : Subs ρ b → X) :
    actF a (∑ i ∈ s, L i) u = ∑ i ∈ s, actF a (L i) u := by
  funext J
  simp only [actF, Matrix.sum_apply, map_sum, Finset.sum_smul, Finset.sum_apply]
  exact Finset.sum_comm

theorem subsetMatrixAction_smul (a : ℤ_[p] →+* T) (r : ℤ_[p]) (L : Matrix (Subs ρ b) (Subs ρ b) ℤ_[p]) (u : Subs ρ b → X) :
    actF a (r • L) u = a r • actF a L u := by
  funext J
  simp only [actF, Matrix.smul_apply, smul_eq_mul, map_mul, mul_smul, Pi.smul_apply, Finset.smul_sum]

theorem subsetMatrixAction_aeval (a : ℤ_[p] →+* T) (L : Matrix (Subs ρ b) (Subs ρ b) ℤ_[p]) (Ψ : Polynomial ℤ_[p]) (u : Subs ρ b → X) :
    actF a (Polynomial.aeval L Ψ) u = ∑ i ∈ Finset.range (Ψ.natDegree + 1), a (Ψ.coeff i) • actF a (L ^ i) u := by
  rw [Polynomial.aeval_eq_sum_range, subsetMatrixAction_sum]
  exact Finset.sum_congr rfl fun i _ => subsetMatrixAction_smul a _ _ u

theorem subsetMatrixAction_zero (a : ℤ_[p] →+* T) (u : Subs ρ b → X) : actF a 0 u = 0 := by
  funext J
  simp [actF]

def integralMatrixOfClose (W : Matrix (Fin ρ) (Fin ρ) ℚ_[p]) (Z : Matrix (Fin ρ) (Fin ρ) ℤ_[p]) (k : ℕ)
    (h : ∀ i l, ‖W i l - (Z i l : ℚ_[p])‖ ≤ ‖(p : ℚ_[p])‖ ^ k) : Matrix (Fin ρ) (Fin ρ) ℤ_[p] :=
  Matrix.of fun i l => ⟨W i l, by
    have e : W i l = (W i l - Z i l) + Z i l := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((h i l).trans ?_) (Z i l).2)
    exact pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le⟩

theorem integralMatrixOfClose_map (W : Matrix (Fin ρ) (Fin ρ) ℚ_[p]) (Z : Matrix (Fin ρ) (Fin ρ) ℤ_[p]) (k : ℕ) h :
    (integralMatrixOfClose W Z k h).map (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) = W := by
  ext i l; rfl

theorem pow_dvd_integralMatrixOfClose_sub (W : Matrix (Fin ρ) (Fin ρ) ℚ_[p]) (Z : Matrix (Fin ρ) (Fin ρ) ℤ_[p]) (k : ℕ) h (i l : Fin ρ) :
    (p : ℤ_[p]) ^ k ∣ integralMatrixOfClose W Z k h i l - Z i l := by
  refine Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ k).1 ?_)
  have := h i l
  rw [← norm_pow, Padic.norm_p_pow] at this
  exact this

end IntegralMatrixAction
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory MvPolynomial Matrix
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace CompoundMatrixCoefficientAction
open UnipotentCohomologyStatements MinorCongruence IntegralMatrixAction
variable {p : ℕ} [Fact p.Prime] {A Γ Γ' 𝔓 𝒢 σ σ' : Type} [CommRing A] [Algebra ℤ_[p] A] [Group Γ] [Group Γ'] [Group 𝔓]
  [Group 𝒢] {ρ : ℕ} (d : UnipotentGroupData p Γ Γ' 𝔓 𝒢 σ σ' ρ)

theorem pow_dvd_rowwiseMulVec_sub (k : ℕ) (W Z : Matrix (Fin ρ) (Fin ρ) ℤ_[p]) (h : ∀ i l, (p : ℤ_[p]) ^ k ∣ W i l - Z i l) {b : ℕ}
    (z : Fin b → Fin ρ → ℤ_[p]) (j : Fin b) (i : Fin ρ) : (p : ℤ_[p]) ^ k ∣ trM W z j i - trM Z z j i := by
  simp only [trM, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
  exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_right (h i l) _

theorem coef_op (h1 : T.CoSpec) (h3 : T.CoNat) {R : Type} [CommRing R] (𝓕 : LevelFunctorData A R Γ') (N : FiniteCoefficientModule A d.Q.Δ) (k b : ℕ)
    (hN : Good d N k) (g : Γ') (c : R) (e : A) (hg : d.P.ι g ∈ d.P.K) (c2 : ∀ x, Commute (d.P.ι g) x)
    (c4 : ∀ v : 𝓕.V N.X, c • (𝓕.F.obj (ModuleCat.of A N.X)).ρ g v = v)
    (c5 : ∀ v, N.act ⟨_, d.Q.le _ (d.scK hg)⟩ v = e • v) (Z : Matrix (Fin ρ) (Fin ρ) ℤ_[p]) (hZ : IsUnit Z.det)
    (c6 : ∀ i l, ‖d.Ad (d.P.ι g) i l - (Z i l : ℚ_[p])‖ ≤ ‖(p : ℚ_[p])‖ ^ k) (h : 𝒢) (x : (kernelCohomologyInduced d 𝓕 N b).V) :
    coef d 𝓕 N b h ((C c : MvPolynomial σ R) • (kernelCohomologyInduced d 𝓕 N b).ρ g x) =
      𝓕.sR e • actF (𝓕.az p) (lam Z⁻¹) (coef d 𝓕 N b h x) := by
  obtain ⟨-, pk, -, -, -, sm, ke⟩ := h1 p A Γ Γ' 𝔓 𝒢 σ σ' ρ d N k b hN R 𝓕
  have nat := (h3 p A Γ Γ' 𝔓 𝒢 σ σ' ρ d N k b hN R 𝓕).1
  obtain ⟨W', hW1, hW2⟩ : ∃ W' : Matrix (Fin ρ) (Fin ρ) ℤ_[p], W'.map (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) =
      d.Ad (d.P.ι g) ∧ ∀ i l, (p : ℤ_[p]) ^ k ∣ W' i l - Z i l := ⟨_, integralMatrixOfClose_map _ Z k c6, pow_dvd_integralMatrixOfClose_sub _ Z k c6⟩
  have e1 : coef d 𝓕 N b h ((C c : MvPolynomial σ R) • (kernelCohomologyInduced d 𝓕 N b).ρ g x) = coef d 𝓕 N b (d.P.ι g⁻¹ * h) x := by
    rw [sm]; funext I; rw [Pi.smul_apply, nat, c4]
  have e2 : d.P.ι g⁻¹ * h * d.P.ι g = h := by
    rw [map_inv, mul_assoc, ← (c2 h).eq, inv_mul_cancel_left]
  have e3 : ∀ z' : Fin b → Fin ρ → ℤ_[p], alternatingFormOfCoeffs (𝓕.az p) (coef d 𝓕 N b (d.P.ι g⁻¹ * h) x) (trM W' z') =
      𝓕.sR e • alternatingFormOfCoeffs (𝓕.az p) (coef d 𝓕 N b h x) z' := by
    intro z'
    have := ke x (d.P.ι g⁻¹ * h) (d.P.ι g) hg (trM W' z') z' (fun j => by
      funext i
      have := RingHom.map_mulVec (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) W' (z' j) i
      rw [hW1] at this
      exact this)
    rw [this, e2]
    have e4 : N.act ⟨d.sc (d.P.ι g), d.Q.le _ (d.scK hg)⟩ = e • LinearMap.id := LinearMap.ext c5
    rw [e4]
    exact 𝓕.smul N.X e _
  rw [e1]
  refine uniq (𝓕.az p) _ _ fun y => ?_
  have hy : trM Z (trM Z⁻¹ y) = y := by
    rw [← rowwiseMulVec_mul, Matrix.mul_nonsing_inv _ hZ]; funext j; exact Matrix.one_mulVec _
  rw [minorSum_smul, ← dsum_trM_eq_dsum_actF, ← e3, minorSum_congr_of_dvd (𝓕.az p) k pk _ _ (trM Z (trM Z⁻¹ y)) (pow_dvd_rowwiseMulVec_sub k W' Z hW2 _), hy]

end CompoundMatrixCoefficientAction
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory MvPolynomial Matrix
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace CoefficientPolynomialKilling
open UnipotentCohomologyStatements MinorCongruence IntegralMatrixAction
section gen
variable {p : ℕ} [Fact p.Prime] {S R X V : Type} [CommRing S] [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup V]
  [Module S V] {ρ b : ℕ} (a : ℤ_[p] →+* R) (ι : R →+* S) (co : V → Subs ρ b → X)
  (hadd : ∀ w w', co (w + w') = co w + co w') (hsm : ∀ (r : R) w, co (ι r • w) = r • co w) (TT : Module.End S V) (q : R)
  (L : Matrix (Subs ρ b) (Subs ρ b) ℤ_[p]) (hT : ∀ w, co (TT w) = q • actF a L (co w))
include hT in
theorem co_pow (w : V) (m : ℕ) : co ((TT ^ m) w) = q ^ m • actF a (L ^ m) (co w) := by
  induction m with
  | zero => rw [pow_zero, pow_zero, pow_zero, Module.End.one_apply, one_smul, subsetMatrixAction_one]
  | succ m ih =>
    have hv : ∀ u : Subs ρ b → X, actF a L (q ^ m • u) = q ^ m • actF a L u := fun u => by
      funext J; simp only [actF, Pi.smul_apply, Finset.smul_sum]; exact Finset.sum_congr rfl fun I _ => smul_comm _ _ _
    rw [pow_succ' TT m, Module.End.mul_apply, hT, ih, hv, smul_smul, ← pow_succ' q m, subsetMatrixAction_pow_succ]

include hadd in
theorem co_sum {κ : Type} (s : Finset κ) (f : κ → V) : co (∑ i ∈ s, f i) = ∑ i ∈ s, co (f i) := by
  have z0 : co 0 = 0 := by simpa using hadd 0 0
  induction s using Finset.induction_on with
  | empty => simpa using z0
  | insert J s hJ ih => rw [Finset.sum_insert hJ, Finset.sum_insert hJ, hadd, ih]

theorem end_sum {κ : Type} (s : Finset κ) (f : κ → Module.End S V) (w : V) : (∑ i ∈ s, f i) w = ∑ i ∈ s, f i w := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert J s hJ ih => rw [Finset.sum_insert hJ, Finset.sum_insert hJ, LinearMap.add_apply, ih]

include hadd hsm hT in
theorem co_aeval {A : Type} [CommRing A] (f₀ : ℤ_[p] →+* A) (sR : A →+* R) (e : A) (ha : a = sR.comp f₀) (hq : q = sR e)
    (Ψ : Polynomial ℤ_[p]) (hΨ : Polynomial.aeval L Ψ = 0) (w : V) :
    co (Polynomial.aeval TT (((Ψ.map f₀).scaleRoots e).map (ι.comp sR)) w) = 0 := by
  have hdeg : (((Ψ.map f₀).scaleRoots e).map (ι.comp sR)).natDegree < Ψ.natDegree + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans ((Polynomial.natDegree_scaleRoots _ _).le.trans
      Polynomial.natDegree_map_le))
  rw [Polynomial.aeval_eq_sum_range' hdeg, end_sum, co_sum co hadd]
  have term : ∀ i ∈ Finset.range (Ψ.natDegree + 1),
      co (((((Ψ.map f₀).scaleRoots e).map (ι.comp sR)).coeff i • TT ^ i) w) =
        sR (e ^ (Ψ.map f₀).natDegree) • (a (Ψ.coeff i) • actF a (L ^ i) (co w)) := by
    intro i _
    rw [LinearMap.smul_apply, Polynomial.coeff_map, RingHom.comp_apply, hsm, co_pow a co TT q L hT, Polynomial.coeff_scaleRoots,
      Polynomial.coeff_map, smul_smul, smul_smul]
    by_cases hi : i ≤ (Ψ.map f₀).natDegree
    · congr 1
      rw [map_mul, map_pow, hq, ha, RingHom.comp_apply, mul_assoc, ← map_pow, ← map_pow, ← map_mul, pow_sub_mul_pow _ hi,
        map_pow, mul_comm]
    · have h0 : f₀ (Ψ.coeff i) = 0 := by
        rw [← Polynomial.coeff_map]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0, zero_mul, map_zero, zero_mul, zero_smul, ha, RingHom.comp_apply, h0, map_zero, mul_zero, zero_smul]
  rw [Finset.sum_congr rfl term, ← Finset.smul_sum, ← subsetMatrixAction_aeval, hΨ, subsetMatrixAction_zero, smul_zero]

end gen
section lvl
variable {p : ℕ} [Fact p.Prime] {A Γ Γ' 𝔓 𝒢 σ σ' : Type} [CommRing A] [Algebra ℤ_[p] A] [Group Γ] [Group Γ'] [Group 𝔓]
  [Group 𝒢] {ρ : ℕ} (d : UnipotentGroupData p Γ Γ' 𝔓 𝒢 σ σ' ρ)

theorem kill_lvl (h1 : T.CoSpec) (h2 : T.CoBij) (h3 : T.CoNat) (h4 : T.CentralElementActsTrivially) {R Y : Type} [CommRing R] [MulAction Γ' Y]
    (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y) (𝓕 : LevelFunctorData A R Γ') (N : FiniteCoefficientModule A d.Q.Δ) (k b : ℕ) (hN : Good d N k)
    (g : Γ') (c : R) (e : A) (hg : d.P.ι g ∈ d.P.K) (c1 : ∀ x, Commute g x) (c2 : ∀ x, Commute (d.P.ι g) x)
    (c3 : ∀ z : Y, g • z = z) (c4 : ∀ v : 𝓕.V N.X, c • (𝓕.F.obj (ModuleCat.of A N.X)).ρ g v = v)
    (c5 : ∀ v, N.act ⟨_, d.Q.le _ (d.scK hg)⟩ v = e • v) (Z : Matrix (Fin ρ) (Fin ρ) ℤ_[p]) (hZ : IsUnit Z.det)
    (c6 : ∀ i l, ‖d.Ad (d.P.ι g) i l - (Z i l : ℚ_[p])‖ ≤ ‖(p : ℚ_[p])‖ ^ k) (j : ℕ) (x : ComplexCohomology (cyC 𝒜 ℬ (kernelCohomologyInduced d 𝓕 N b)) j) :
    (C ((((compoundCharpoly Z⁻¹ b).map (algebraMap ℤ_[p] A)).scaleRoots e).eval₂ 𝓕.sR c) : MvPolynomial σ R) • x = 0 := by
  obtain ⟨-, -, -, -, ad, sm, -⟩ := h1 p A Γ Γ' 𝔓 𝒢 σ σ' ρ d N k b hN R 𝓕
  have inj := (h2 p A Γ Γ' 𝔓 𝒢 σ σ' ρ d N k b hN R 𝓕).1
  have := h4 _ Γ' Y 𝒜 ℬ (kernelCohomologyInduced d 𝓕 N b) g (C c)
    ((((compoundCharpoly Z⁻¹ b).map (algebraMap ℤ_[p] A)).scaleRoots e).map ((C : R →+* MvPolynomial σ R).comp 𝓕.sR)) c1 c3
    (LinearMap.ext fun v => (inj _ fun h => CoefficientPolynomialKilling.co_aeval (𝓕.az p) (C : R →+* MvPolynomial σ R) (coef d 𝓕 N b h) (ad h)
      (sm h) ((C c : MvPolynomial σ R) • (kernelCohomologyInduced d 𝓕 N b).ρ g) (𝓕.sR e) (lam Z⁻¹)
      (fun w => CompoundMatrixCoefficientAction.coef_op d h1 h3 𝓕 N k b hN g c e hg c2 c4 c5 Z hZ c6 h w) (algebraMap ℤ_[p] A) 𝓕.sR e rfl rfl
      (compoundCharpoly Z⁻¹ b) (Matrix.aeval_self_charpoly _) v).trans (LinearMap.zero_apply v).symm) j x
  rw [Polynomial.eval_map, ← Polynomial.hom_eval₂] at this
  exact this
end lvl
end CoefficientPolynomialKilling
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory MvPolynomial Matrix
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace QuotientLevelGoodness
open UnipotentCohomologyStatements MinorCongruence

theorem good_q {p : ℕ} [Fact p.Prime] {A Γ Γ' 𝔓 𝒢 σ σ' : Type} [CommRing A] [Algebra ℤ_[p] A] [Group Γ] [Group Γ']
    [Group 𝔓] [Group 𝒢] {ρ : ℕ} (d : UnipotentGroupData p Γ Γ' 𝔓 𝒢 σ σ' ρ) {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
    (𝒳 : PrimeToPFunctor A Γ' U R) (M : ProfiniteCoefficientModule A d.Q.Δ) (hs : 𝒳.Sees M) (ht : Triv d.Q d.pr M) (hp : (p : A) ∈ 𝒳.I) (i : ℕ) :
    ∃ k, Good d (M.q i) k := by
  obtain ⟨k, hk⟩ := hs i
  have h : ∀ a ∈ 𝒳.I ^ k, ∀ v : (M.q i).X, a • v = 0 := fun a ha v => by
    induction v using Submodule.Quotient.induction_on with
    | H v => exact (Submodule.Quotient.mk_eq_zero _).2 (hk a ha v)
  refine ⟨k, fun x hx e v => ?_, h _ (Ideal.pow_mem_pow hp k)⟩
  induction v using Submodule.Quotient.induction_on with
  | H v => exact congrArg Submodule.Quotient.mk (ht x hx e v)

end QuotientLevelGoodness

theorem unipotent_cohomology_annihilating_polynomial (h1 : UnipotentCohomologyStatements.T.CoSpec) (h2 : UnipotentCohomologyStatements.T.CoBij) (h3 : UnipotentCohomologyStatements.T.CoNat) (h4 : UnipotentCohomologyStatements.T.CentralElementActsTrivially) :
    Classicality.T.UnipotentCohomologyGeneralLimit := by
  intro p _ ρ b Z hZ
  refine ⟨MinorCongruence.compoundCharpoly Z⁻¹ b, MinorCongruence.compoundCharpoly_monic _, MinorCongruence.isUnit_compoundCharpoly_coeff_zero _ (Matrix.isUnit_nonsing_inv_det Z hZ), ?_⟩
  intro p' _ A Γ Γ' 𝔓 𝒢 σ σ' Y Y' _ _ _ _ _ _ _ _ U R _ 𝒳 π s Q P pr sc ρ' y Ad 𝒜' ℬ' 𝒜 ℬ D hU hI hF hpI hp hρ M γ c e
    hs ht hC hL hS j
  subst hp hρ
  let d : UnipotentCohomologyStatements.UnipotentGroupData p' Γ Γ' 𝔓 𝒢 σ' σ ρ' := ⟨π, s, Q, P, pr, sc, y, Ad, hU, hI.sec⟩
  intro i
  obtain ⟨k, hk⟩ := QuotientLevelGoodness.good_q d 𝒳 M hs ht hpI i
  filter_upwards [hL k, hS i] with n hn hn' x
  have hg := hC.mem n
  have c5 : ∀ v, (M.q i).act ⟨_, d.Q.le _ (d.scK hg)⟩ v = e • v := fun v => by
    induction v using Submodule.Quotient.induction_on with
    | H w =>
      refine (Submodule.Quotient.eq _).2 ?_
      have e1 : d.Q.ι (d.s (γ n)) = d.sc (d.P.ι (γ n)) := d.un.iota_section _
      have h0 : d.Q.ι (d.s (γ n)) ∈ d.Q.Δ := e1 ▸ d.Q.le _ (d.scK hg)
      have e3 : (⟨_, d.Q.le _ (d.scK hg)⟩ : d.Q.Δ) = ⟨d.Q.ι (d.s (γ n)), h0⟩ := Subtype.ext e1.symm
      show M.act _ w - e • w ∈ M.F i
      rw [e3]
      exact hn' h0 w
  exact CoefficientPolynomialKilling.kill_lvl d h1 h2 h3 h4 𝒜 ℬ (UnipotentCohomologyStatements.functorDataAtLevel 𝒳 n) (M.q i) k b hk (γ n) (c n) e hg (hC.cen n) (hC.commute_inclusion n)
    (hC.fix n) (hC.op n _) c5 Z hZ hn j x

end Classicality

end
end
