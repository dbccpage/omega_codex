import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NormalGeneration.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open ShtukaTheory.Abelian Matrix Filter Topology MvPolynomial
open AppellHumbert₂ (E Period Principal)
open Curves (Generic' Reduces' Analytic' RankLE HasCurves')
open scoped LaurentSeries PowerSeries Polynomial TensorProduct

abbrev V (n : ℕ) (S : Type) := Fin (n + 1) → S

variable {R S T K : Type} [CommRing R] [CommRing S] [CommRing T] [Field K] {g n : ℕ}

def lin (φ : R →+* S) (l : V n R) (p : V n S) : S := ∑ i, φ (l i) * p i

def linearFormPolynomial₂ (l : V n R) : MvPolynomial (Fin (n + 1)) R := ∑ i, C (l i) * X i

structure Pre (R : Type) [CommRing R] (n : ℕ) : Type 1 where
  Pt {S : Type} [CommRing S] (φ : R →+* S) : Type
  grp {S : Type} [CommRing S] (φ : R →+* S) : AddCommGroup (Pt φ)
  map {S T : Type} [CommRing S] [CommRing T] (ψ : S →+* T) {φ : R →+* S} {χ : R →+* T} (h : ψ.comp φ = χ) : Pt φ →+ Pt χ
  map_id {S : Type} [CommRing S] {φ : R →+* S} (h) (P : Pt φ) : map (RingHom.id S) h P = P
  map_comp {S T U : Type} [CommRing S] [CommRing T] [CommRing U] (ψ : S →+* T) (ψ' : T →+* U) {φ : R →+* S} {χ : R →+* T}
    {ω : R →+* U} (h : ψ.comp φ = χ) (h' : ψ'.comp χ = ω) (h'') (P : Pt φ) : map ψ' h' (map ψ h P) = map (ψ'.comp ψ) h'' P
  Has {S : Type} [CommRing S] {φ : R →+* S} (P : Pt φ) (p : V n S) : Prop
  k : ℕ
  G : Fin k → MvPolynomial (Fin (n + 1)) R

attribute [instance] Pre.grp

namespace Pre
variable (M : Pre R n)

def bc {R' : Type} [CommRing R'] (ι : R →+* R') : Pre R' n where
  Pt φ := M.Pt (φ.comp ι)
  grp _ := M.grp _
  map ψ _ _ h := M.map ψ (by rw [← h]; rfl)
  map_id _ P := M.map_id _ P
  map_comp ψ ψ' _ _ _ _ _ _ P := M.map_comp ψ ψ' _ _ _ P
  Has P p := M.Has P p
  k := M.k
  G a := MvPolynomial.map ι (M.G a)

def Maps (α : S →+* T) {φ : R →+* S} {χ : R →+* T} (P : M.Pt φ) (P' : M.Pt χ) : Prop := ∃ h : α.comp φ = χ, M.map α h P = P'

def IsOnCone (φ : R →+* S) (p : V n S) : Prop := ∀ a, eval₂ φ p (M.G a) = 0

def tangent (φ : R →+* S) (p : V n S) : Submodule S (V n S) :=
  LinearMap.ker (Matrix.of fun a i => eval₂ φ p (pderiv i (M.G a))).mulVecLin

def Fits {L : Type} (l : V n R) (μ : L → V n R) {φ : R →+* S} (P : M.Pt φ) (p : V n S) : Prop :=
  M.Has P p ∧ lin φ l p = 1 ∧ ∀ k, lin φ (μ k) p = 0

def Unram {L : Type} (φ : R →+* S) (a b : V n R) (υ : L → V n R) (p : V n S) : Prop :=
  ∀ v ∈ M.tangent φ p, lin φ a v = 0 → lin φ b v = 0 → (∀ k, lin φ (υ k) v = 0) → v = 0

def PencilAt (φ : R →+* K) (σ τ : V n R) (υ : Fin (g - 1) → V n R) : Prop :=
  ∀ p, p ≠ 0 → M.IsOnCone φ p → (∀ k, lin φ (υ k) p = 0) → (lin φ σ p ≠ 0 ∨ lin φ τ p ≠ 0) ∧
    (∃ i k, M.Unram φ (Pi.single i 1) (Pi.single k 1) υ p) ∧ (lin φ σ p * lin φ τ p = 0 → M.Unram φ σ τ υ p)

def Pencil (σ τ : V n R) (υ : Fin (g - 1) → V n R) : Prop := ∀ (K : Type) [Field K] (φ : R →+* K), M.PencilAt φ σ τ υ

def poles (φ : R →+* S) (σ τ : V n R) (υ : Fin (g - 1) → V n R) : Set (V n S) :=
  {p | M.IsOnCone φ p ∧ lin φ τ p = 1 ∧ lin φ σ p = 0 ∧ ∀ k, lin φ (υ k) p = 0}

structure IsModel (g : ℕ) : Prop where
  pos : 0 < g
  homog (a) : ∃ e, (M.G a).IsHomogeneous e
  has_on {S : Type} [CommRing S] {φ : R →+* S} {P : M.Pt φ} {p} : M.Has P p → Ideal.span (Set.range p) = ⊤ ∧ M.IsOnCone φ p
  exists_has {S : Type} [CommRing S] (φ : R →+* S) {p} : Ideal.span (Set.range p) = ⊤ → M.IsOnCone φ p → ∃ P : M.Pt φ, M.Has P p
  has_iff {S : Type} [CommRing S] {φ : R →+* S} {P P' : M.Pt φ} {p p'} : M.Has P p → M.Has P' p' →
    (P = P' ↔ ∃ c : Sˣ, p' = c • p)
  has_map {S T : Type} [CommRing S] [CommRing T] {α : S →+* T} {φ : R →+* S} {χ : R →+* T} {P : M.Pt φ} {P' : M.Pt χ} {p} :
    M.Maps α P P' → M.Has P p → M.Has P' (α ∘ p)
  cover {S : Type} [CommRing S] {φ : R →+* S} (P : M.Pt φ) (𝔭 : Ideal S) : 𝔭.IsPrime → ∃ h ∉ 𝔭, ∀ (T : Type) [CommRing T]
    (α : S →+* T) (χ : R →+* T) (P' : M.Pt χ), IsUnit (α h) → M.Maps α P P' → ∃ p, M.Has P' p
  smooth (i) : Algebra.Smooth R (MvPolynomial (Fin (n + 1)) R ⧸ Ideal.span (insert (X i - 1) (Set.range M.G)))
  dim {K : Type} [Field K] (φ : R →+* K) {p} : p ≠ 0 → M.IsOnCone φ p → Module.finrank K (M.tangent φ p) = g + 1
  div {S : Type} [CommRing S] {φ : R →+* S} (P : M.Pt φ) (N : ℕ) : IsUnit (N : S) →
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra S B) (Q : M.Pt ((algebraMap S B).comp φ)), Module.Finite S B ∧ Algebra.Etale S B ∧
      Module.FaithfullyFlat S B ∧ M.Maps (algebraMap S B) P (N • Q) ∧ ∀ (T : Type) [CommRing T] (ψ : S →+* T) (χ : R →+* T)
        (Q' : M.Pt χ), M.Maps ψ P (N • Q') → ∃! α : B →+* T, α.comp (algebraMap S B) = ψ ∧ M.Maps α Q Q'
  integral {K : Type} [Field K] [IsAlgClosed K] (φ : R →+* K) {B : Type} [CommRing B] (ι : K →+* B) (Q : M.Pt (ι.comp φ)) :
    (∀ (T : Type) [CommRing T] (α β : B →+* T) (χ : R →+* T) (P : M.Pt χ), α.comp ι = β.comp ι → M.Maps α Q P → M.Maps β Q P →
      α = β) →
    (∀ (T F : Type) [CommRing T] [IsLocalRing T] [Field F] (ψ : K →+* T) (ρ : T →+* F) [IsLocalHom ρ] (P : M.Pt (ψ.comp φ))
      (β : B →+* F) (χ : R →+* F) (P' : M.Pt χ), β.comp ι = ρ.comp ψ → M.Maps β Q P' → M.Maps ρ P P' →
      ∃ α : B →+* T, α.comp ι = ψ ∧ M.Maps α Q P) → NoZeroDivisors B

structure Rep {L : Type} (φ : R →+* S) (l : V n R) (μ : L → V n R) (N : ℕ) : Type 1 where
  B : Type
  [ring : CommRing B]
  [alg : Algebra S B]
  Q : M.Pt ((algebraMap S B).comp φ)
  p : V n B
  fits : M.Fits l μ (N • Q) p
  univ (T : Type) [CommRing T] (ψ : S →+* T) (χ : R →+* T) (Q' : M.Pt χ) (p' : V n T) : ψ.comp φ = χ → M.Fits l μ (N • Q') p' →
    ∃! α : B →+* T, α.comp (algebraMap S B) = ψ ∧ M.Maps α Q Q'

attribute [instance] Rep.ring Rep.alg

abbrev Rep₀ (φ : R →+* S) (l : V n R) (N : ℕ) := M.Rep φ l (Empty.elim : Empty → V n R) N

variable {M} in
def Rep.fn {L : Type} {φ : R →+* S} {l : V n R} {μ : L → V n R} {N : ℕ} (B : M.Rep φ l μ N) (a : V n R) : B.B :=
  lin ((algebraMap S B.B).comp φ) a B.p

variable {M} in
def Rep.tu {φ : R →+* S} {l : V n R} {N : ℕ} (A : M.Rep₀ φ l N) (τ : V n R) (υ : Fin (g - 1) → V n R)
    (k : Option (Fin (g - 1))) : A.B := A.fn (k.elim τ υ)

structure Setup (g : ℕ) where
  o : V n R
  σ : V n R
  τ : V n R
  υ : Fin (g - 1) → V n R
  origin : M.Fits σ υ (0 : M.Pt (RingHom.id R)) o
  zero : lin (RingHom.id R) τ o = 0
  pencil : M.Pencil σ τ υ

structure Unif (φ : R →+* ℂ) (Ω : Period g) where
  e : E g →+ M.Pt φ
  surj : Function.Surjective e
  θ : Fin (n + 1) → E g → ℂ
  has (z) : M.Has (e z) (θ · z)
  spans : Spans Ω θ
  principal : Principal Ω

variable {ℓ : ℕ} [Fact ℓ.Prime]

def IsTate {φ : R →+* Qbar} (tor : (HomologyBasisIndex g → ℚ_[ℓ]) →+ M.Pt φ) : Prop :=
  (∀ a, tor a = 0 ↔ ‖a‖ ≤ 1) ∧ ∀ (j : ℕ) (P : M.Pt φ), ℓ ^ j • P = 0 → ∃ a, tor a = P

def IsRed {v : AbsoluteValue Qbar ℝ} (φ φ' : R →+* integers v) {ω ω' : R →+* Qbar} (tor : (HomologyBasisIndex g → ℚ_[ℓ]) →+ M.Pt ω)
    (tor' : (HomologyBasisIndex g → ℚ_[ℓ]) →+ M.Pt ω') (F : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) : Prop :=
  ∀ (k : Type) [Field k] (ρ : integers v →+* k), (∀ a, ρ a = 0 ↔ v a < 1) → ρ.comp φ = ρ.comp φ' →
    ∀ a (P : M.Pt φ) (P' : M.Pt φ'), M.Maps (integers v).subtype P (tor a) →
      M.Maps (integers v).subtype P' (tor' (F.map (↑) *ᵥ a)) → ∃ P₀ : M.Pt (ρ.comp φ), M.Maps ρ P P₀ ∧ M.Maps ρ P' P₀

def IsBetti {φ : R →+* Qbar} (tor : (HomologyBasisIndex g → ℚ_[ℓ]) →+ M.Pt φ) (e : Qbar →+* ℂ) {Ω : Period g} (u : M.Unif (e.comp φ) Ω)
    (F : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) : Prop := ∀ (a : HomologyBasisIndex g → ℤ) (j : ℕ),
  M.Maps e (tor (F.map (↑) *ᵥ fun i => a i / ℓ ^ j)) (u.e (Ω fun i => a i / ℓ ^ j))

variable {M}
namespace Setup
variable (s : M.Setup g)

def Y (φ : R →+* S) (p : V n S) (i : Option (Fin (n + 1 + 1))) : S :=
  i.elim (lin φ s.σ p) (Fin.cons (lin φ s.τ p) fun k => p k - φ (s.o k) * lin φ s.σ p)

def IsOnAffineCurve (φ : R →+* S) (p : V n S) : Prop := M.IsOnCone φ p ∧ lin φ s.σ p = 1 ∧ ∀ k, lin φ (s.υ k) p = 0

def Count (φ : R →+* Qbar) (d : ℕ) : Prop := Nat.card (M.poles φ s.σ s.τ s.υ) = d

def Delta (δ : R[X]) : Prop := δ.Monic ∧ IsUnit (δ.coeff 0) ∧ ∀ i, ∃ F : MvPolynomial (Fin (n + 1)) R,
  ∀ (S : Type) [CommRing S] (φ : R →+* S) (p v : V n S), s.IsOnAffineCurve φ p → v ∈ M.tangent φ p → lin φ s.σ v = 0 →
    (∀ k, lin φ (s.υ k) v = 0) → δ.eval₂ φ (lin φ s.τ p) * v i = eval₂ φ p F * lin φ s.τ v

def Parameter : Prop := ∀ i, ∃ (G : MvPolynomial (Fin (n + 1 + 1)) R) (H : _ → _ → MvPolynomial (Fin (n + 1 + 1)) R),
  ∀ (S : Type) [CommRing S] (φ : R →+* S) (p : V n S), s.IsOnAffineCurve φ p → let y := fun k => s.Y φ p (some k)
    y i = y 0 * eval₂ φ y G + ∑ k, ∑ l, y k * y l * eval₂ φ y (H k l)

def Relations : Prop := ∃ m : ℕ, ∀ i, ∃ G H : MvPolynomial (Fin (n + 1 + 1)) R, G.totalDegree ≤ m ∧ H.totalDegree ≤ m ∧
  ∀ (S : Type) [CommRing S] (φ : R →+* S) (p : V n S), s.IsOnAffineCurve φ p → let y := fun k => s.Y φ p (some k)
    y i ^ (m + 1) = eval₂ φ y G + y 0 * eval₂ φ y H

def Norm {φ : R →+* ℂ} {Ω : Period g} (u : M.Unif φ Ω) : Prop := ∀ i, u.θ i 0 = φ (s.o i)

def Doubling {Ω : (R →+* ℂ) → Period g} (u : ∀ φ, M.Unif φ (Ω φ)) (f : R) : Prop :=
  ∃ (m : ℕ) (Q : _ → MvPolynomial (Option (Fin (n + 1 + 1))) R) (G : _ → _ → MvPolynomial (Option (Fin (n + 1 + 1))) R),
    (∀ i, (Q i).IsHomogeneous 4) ∧ (∀ i k, (G i k).IsHomogeneous m) ∧ ∀ φ : R →+* ℂ, φ f ≠ 0 → ∀ i z,
      let Θ := fun z => s.Y φ ((u φ).θ · z)
      φ f * Θ (2 • z) i = eval₂ φ (Θ z) (Q i) ∧ φ f * Θ z i ^ (m + 4) = ∑ k, eval₂ φ (Θ z) (G i k) * Θ (2 • z) k

variable (ℓ) in
structure IsLim (φ : R →+* Qbar) {A : Type} [CommRing A] [Algebra Qbar A] (Q : ℕ → M.Pt ((algebraMap Qbar A).comp φ))
    (p : V n A) : Prop where
  step (j) : ℓ • Q (j + 1) = Q j
  fits : M.Fits s.σ s.υ (Q 0) p
  univ (T : Type) [CommRing T] (ψ : Qbar →+* T) (χ : R →+* T) (Q' : ℕ → M.Pt χ) (p' : V n T) : ψ.comp φ = χ →
    (∀ j, ℓ • Q' (j + 1) = Q' j) → M.Fits s.σ s.υ (Q' 0) p' →
    ∃! α : A →+* T, α.comp (algebraMap Qbar A) = ψ ∧ ∀ j, M.Maps α (Q j) (Q' j)
  inj (j) (B : M.Rep φ s.σ s.υ (ℓ ^ j)) (α : B.B →ₐ[Qbar] A) : M.Maps α.toRingHom B.Q (Q j) → Function.Injective α
  exhaust (f : A) : ∃ j₀, ∀ j ≥ j₀, ∀ (B : M.Rep φ s.σ s.υ (ℓ ^ j)) (α : B.B →ₐ[Qbar] A),
    M.Maps α.toRingHom B.Q (Q j) → f ∈ α.range

structure Real {φ : R →+* Qbar} (tor : (HomologyBasisIndex g → ℚ_[ℓ]) →+ M.Pt φ) (C : Tower ℓ g (n + 1)) where
  Q : ℕ → M.Pt ((algebraMap Qbar C.A).comp φ)
  p : V n C.A
  lim : s.IsLim ℓ φ Q p
  tate : M.IsTate tor
  y (i) : C.y i = s.Y ((algebraMap Qbar C.A).comp φ) p (some i)
  taylor_t : C.taylor C.t = .X
  taylor_zero (j) : M.Maps (PowerSeries.constantCoeff.comp C.taylor.toRingHom) (Q j) (0 : M.Pt φ)
  deck (a j) : M.Maps (C.deck a).toAlgHom.toRingHom (Q j) (Q j + M.map (algebraMap Qbar C.A) rfl (tor fun i => a i / ℓ ^ j))

def curve {φ : R →+* ℂ} {Ω : Period g} (u : M.Unif φ Ω) : Set (E g) :=
  {z | lin φ s.σ (u.θ · z) ≠ 0 ∧ ∀ k, lin φ (s.υ k) (u.θ · z) = 0}

def IsInverse {φ : R →+* ℂ} {Ω : Period g} (u : M.Unif φ Ω) (γ : ℂ → E g) : Prop := γ 0 = 0 ∧ AnalyticAt ℂ γ 0 ∧
  ∀ᶠ t in 𝓝 0, γ t ∈ s.curve u ∧ lin φ s.τ (u.θ · (γ t)) = t * lin φ s.σ (u.θ · (γ t))

variable {s} in
def Real.IsPoint {φ : R →+* Qbar} {tor : (HomologyBasisIndex g → ℚ_[ℓ]) →+ M.Pt φ} {C : Tower ℓ g (n + 1)} (c : s.Real tor C) (e : Qbar →+* ℂ)
    {Ω : Period g} (u : M.Unif (e.comp φ) Ω) (point : E g → C.A →+* ℂ) : Prop := ∀ z ∈ s.curve u,
  (point z).comp (algebraMap Qbar C.A) = e ∧ ∀ j, M.Maps (point z) (c.Q j) (u.e (((ℓ : ℂ) ^ j)⁻¹ • z))

end Setup

def Unif.MulAt {φ : R →+* ℂ} {Ω : Period g} (u : M.Unif φ Ω) (e : Qbar →+* ℂ) : Prop := ∀ N : ℕ, 0 < N →
  ∃ Q : V n (MvPolynomial (Fin (n + 1)) Qbar), ∀ i, (Q i).IsHomogeneous (N ^ 2) ∧ ∀ z, u.θ i (N • z) = eval₂ e (u.θ · z) (Q i)

end Pre

variable {ℓ : ℕ} [Fact ℓ.Prime]

structure Link (X : Family ℓ g) : Type 1 where
  R : Type
  [ring : CommRing R]
  n : ℕ
  M : Pre R n
  model : M.IsModel g
  f : MvPolynomial (Fin X.m) ℤ
  co : Option (Fin X.m) → R
  surj : Function.Surjective (aeval (R := ℤ) co)
  inv : co none * aeval (co ∘ some) f = 1
  on (φ : R →+* Qbar) : X.IsPointOfBase (φ ∘ co ∘ some)
  lifts (x : Fin X.m → Qbar) : X.IsPointOfBase x → aeval x f ≠ 0 → ∃ φ : R →+* Qbar, φ ∘ co ∘ some = x
  tor (φ : R →+* Qbar) : (HomologyBasisIndex g → ℚ_[ℓ]) →+ M.Pt φ
  tate (φ) : M.IsTate (tor φ)
  red {p v} (φ φ' : R →+* integers v) (ω ω' : R →+* Qbar) : IsPrimeOver p v → p ≠ ℓ → (integers v).subtype.comp φ = ω →
    (integers v).subtype.comp φ' = ω' → M.IsRed φ φ' (tor ω) (tor ω') (X.red v (ω ∘ co ∘ some) (ω' ∘ co ∘ some))
  unif (φ : R →+* ℂ) : M.Unif φ (X.period (φ ∘ co ∘ some))
  betti (φ e) : M.IsBetti (tor φ) e (unif (e.comp φ)) (X.betti (φ ∘ co ∘ some) e)

attribute [instance] Link.ring

structure Ready (X : Family ℓ g) extends Link X where
  s : M.Setup g
  d : ℕ
  count (φ) : s.Count φ d
  norm (φ) : s.Norm (unif φ)
  doubling : s.Doubling unif 1

end AbelianMotives.ClassicalResults₂.Cv
