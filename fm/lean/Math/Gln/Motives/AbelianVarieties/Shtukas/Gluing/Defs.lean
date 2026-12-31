import Gln.Motives.AbelianVarieties.Shtukas.Gluing.PointsDefs
import Gln.Motives.AbelianVarieties.Shtukas.Theta.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AnchoredPlaces
import Gln.Motives.AbelianVarieties.Shtukas.Noise.Defs

noncomputable section
namespace ShtukaTheory.Gluing
open Filter TensorProduct Theta

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι ι' κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype κ] [DecidableEq κ] {M : Type} [AddCommGroup M] [Module ℤ_[ℓ] M]

structure Rational (X : Family ℓ ι) where
  m : ℕ
  ideal : Ideal (MvPolynomial (Fin m) ℚ)
  coord : X.Pt → Fin m → Qbar
  injective : coord.Injective
  range : Set.range coord = zeros ideal
  conj : GalQ → X.Pt → X.Pt
  coord_conj (σ : GalQ) (x) : coord (conj σ x) = σ ∘ coord x
  h_conj (σ x) : X.h (conj σ x) = X.h x
  h_le : ∃ C : ℝ, ∀ x, X.h x ≤ C * height (coord x)
  gal : GalQ → X.Pt → GL ι ℤ_[ℓ]
  gal_mul (σ τ x) : gal (σ * τ) x = gal σ (conj τ x) * gal τ x
  continuous (x n) : ∃ H : OpenSubgroup GalQ, ∀ σ ∈ H, padicMatrixToZModPow n (gal σ x).val = 1
  p₀ : ℕ
  cong {v : AlgebraicPrime} {e x x'} : v.p.Prime → p₀ ≤ v.p → 0 < e → Close v (e * Real.log v.p) (coord x) (coord x') →
    X.Cong v e x x'
  gal_carry {v e x x'} (σ) : 0 < e → X.Cong v e x x' →
    gal σ x' * X.carry v x x' = X.carry (σ • v) (conj σ x) (conj σ x') * gal σ x
  unramified {v : AlgebraicPrime} {σ x} : p₀ ≤ v.p → (∀ k, v.abs (coord x k) ≤ 1) → v.IsInertia σ → conj σ x = x → gal σ x = 1

variable (ℓ ι ι' M) in
abbrev TensorLinearMaps := (ι → ℤ_[ℓ]) ⊗[ℤ_[ℓ]] ℤ_[ℓ] →ₗ[ℤ_[ℓ]] (ι' → ℤ_[ℓ]) ⊗[ℤ_[ℓ]] M

def sandwich (g : Matrix κ' ι' ℤ_[ℓ]) (c : TensorLinearMaps ℓ ι ι' M) (f : Matrix ι κ ℤ_[ℓ]) : TensorLinearMaps ℓ κ κ' M :=
  onTate M g ∘ₗ c ∘ₗ onTate ℤ_[ℓ] f

def twist (g : GL ι ℤ_[ℓ]) (r : Module.End ℤ_[ℓ] M) (c : TensorLinearMaps ℓ ι ι M) : TensorLinearMaps ℓ ι ι M := r.lTensor _ ∘ₗ sandwich g.val c g⁻¹.val

def entry (c : TensorLinearMaps ℓ ι ι' M) (μ : M →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) : Matrix ι' ι ℤ_[ℓ] :=
  .of fun j k => μ (contract M (Pi.single j 1) (c (Pi.single k 1 ⊗ₜ 1)))

variable (κ M) in
structure Seed (X : Family ℓ ι) where
  v : Spot
  H : Subgroup GalQ
  x : X.Pt
  c : κ → TensorLinearMaps ℓ ι ι M

variable {X : Family ℓ ι} (D : Rational X) (W : HeightedPlaceSystem) {I : Index} {G : Subgroup GalQ}

structure Seed.Ok (G : Subgroup GalQ) (C : ℕ) (s : Seed κ M X) : Prop where
  isOpen : IsOpen (s.H : Set GalQ)
  le : s.H ≤ G
  index : s.H.index ≤ C
  large : D.p₀ ≤ s.v.p
  close : ∃ y : Fin D.m → ℤ, Close s.v.pri (C : ℝ)⁻¹ (D.coord s.x) fun k => y k

def FitsAt (Y : I → W.Boxes ℤ_[ℓ] M) (ρ : GalQ → Module.End ℤ_[ℓ] M) (v : I → Spot) (x : I → X.Pt) (ω : I → W.Place)
    (c : I → TensorLinearMaps ℓ ι ι M) (a : ℝ) : Prop :=
  (W.fibre I ω fun _ => 1).Bdd (X.tateBoxes W (fun i => D.conj (W.mover (v i) (ω i)) (x i)) fun _ => W.β ℤ_[ℓ])
    (X.tateBoxes W (fun i => D.conj (W.mover (v i) (ω i)) (x i)) Y)
    (fun i => twist (D.gal (W.mover (v i) (ω i)) (x i)) (ρ (W.mover (v i) (ω i))) (c i)) a

def Fits (Y : I → W.Boxes ℤ_[ℓ] M) (ρ : GalQ → Module.End ℤ_[ℓ] M) (s : I → Seed κ M X) : Prop :=
  ∀ k, ∀ᶠ ω in I.nearly fun i => W.anchored (s i).H (s i).v,
    FitsAt D W Y ρ (fun i => (s i).v) (fun i => (s i).x) ω (fun i => (s i).c k) 0

structure IsAction (G : Subgroup GalQ) (ρ : GalQ → Module.End ℤ_[ℓ] M) : Prop where
  isOpen : IsOpen (G : Set GalQ)
  one : ρ 1 = 1
  mul : ∀ σ ∈ G, ∀ τ ∈ G, ρ (σ * τ) = ρ σ * ρ τ
  continuous (n) : ∃ H : OpenSubgroup GalQ, ∀ σ ∈ G, σ ∈ H → ∀ y, ρ σ y - y ∈ mults ℤ_[ℓ] M n
  unramified : ∃ S : Finset ℕ, ∀ v : AlgebraicPrime, v.p ∉ S → ∀ σ, v.IsInertia σ → σ ∈ G ∧ ρ σ = 1

structure Glued (G : Subgroup GalQ) (ρ : GalQ → Module.End ℤ_[ℓ] M) (c : κ → TensorLinearMaps ℓ ι ι M) (n : ℕ) (ν : ℝ) where
  x : X.Pt
  u : GL ι ℤ_[ℓ]
  G₁ : Subgroup GalQ
  S : Finset ℕ
  isOpen : IsOpen (G₁ : Set GalQ)
  le : G₁ ≤ G
  index : G₁.index ≤ ν
  height : height (D.coord x) ≤ ν
  sum_log : ∑ p ∈ S, Real.log p ≤ ν
  fixed : ∀ σ ∈ G₁, D.conj σ x = x
  integral (v : AlgebraicPrime) : v.p.Prime → v.p ∉ S → D.p₀ ≤ v.p ∧ ∀ k, v.abs (D.coord x k) ≤ 1
  unramified (v : AlgebraicPrime) : v.p ∉ S → ∀ σ, v.IsInertia σ → σ ∈ G₁
  comm (σ k μ) : σ ∈ G₁ →
    padicMatrixToZModPow n ((u⁻¹ * D.gal σ x * u).val * entry (c k) (μ ∘ₗ ρ σ)) = padicMatrixToZModPow n (entry (c k) μ * (u⁻¹ * D.gal σ x * u).val)

class Theorem (W : HeightedPlaceSystem) : Prop where
  glue {ℓ : ℕ} [Fact ℓ.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {X : Family ℓ ι} [X.HasCurves] (D : Rational X)
    {I : Index} {M : Type} [AddCommGroup M] [Module ℤ_[ℓ] M] [Module.Free ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M]
    {Y : I → W.Boxes ℤ_[ℓ] M} {G : Subgroup GalQ} {ρ : GalQ → Module.End ℤ_[ℓ] M} {P : I → Finset ℕ} (C : ℕ)
    (Q : I → Seed κ M X → ℝ → Prop) : IsAction G ρ → W.LowLattice Y (fun _ => 1) → ManyPrimes I P → (∀ i, (P i).Nonempty) →
    (∀ p : I → ℕ, (∀ i, p i ∈ P i) → ∃ (s : I → Seed κ M X) (ν : I → ℝ), I.Negligible ν ∧ (X.Small fun i => (s i).x) ∧
      Fits D W Y ρ s ∧ ∀ᶠ i in I.𝒰, (s i).v.p = p i ∧ (s i).Ok D G C ∧ Q i (s i) (ν i)) →
    ∃ (ε : ℝ) (n : I → ℕ) (ν : I → ℝ), 0 < ε ∧ ε ≤ 1 ∧ I.HasSize (fun i => (ℓ : ℝ) ^ n i) ε ∧ I.Negligible ν ∧
      ∀ᶠ i in I.𝒰, ∃ s : Seed κ M X, s.v.p ∈ P i ∧ (∃ b ≤ ν i, Q i s b) ∧ Nonempty (Glued D G ρ s.c (n i) (ν i))

section
variable (X) (X' : Family ℓ ι') (κ)

structure Linked (x y : X.Pt) (x' y' : X'.Pt) (f : κ → Matrix ι' ι ℤ_[ℓ]) (g : κ → Matrix ι ι' ℤ_[ℓ])
    (Hf : Matrix ι' ι ℤ_[ℓ] → ℝ → Prop) (Hg : Matrix ι ι' ℤ_[ℓ] → ℝ → Prop) (C K : ℝ) : Prop where
  factor : ∃ (a a' : κ → Matrix ι ι ℤ_[ℓ]) (b b' : κ → Matrix ι' ι' ℤ_[ℓ]), ∑ k, a' k * a k = 1 ∧ ∑ k, b' k * b k = 1 ∧
    (∀ k, X.IsHom X x y (a k) K ∧ X.IsHom X y x (a' k) K ∧ X'.IsHom X' y' x' (b k) K ∧ X'.IsHom X' x' y' (b' k) K) ∧
    ∀ j k l, Hf (b' j * f k * a' l) K ∧ Hg (a l * g k * b j) K
  split : ∃ (m : ℕ) (f : κ → Matrix ι' ι ℤ_[ℓ]) (g : κ → Matrix ι ι' ℤ_[ℓ]), 0 < m ∧ m ≤ K ∧ ∑ k, f k * g k = m ∧
    ∀ k, X.IsHom X' y y' (f k) (C * √m) ∧ X'.IsHom X y' y (g k) (C * √m) ∧ Hf (f k) (C * √m) ∧ Hg (g k) (C * √m)

structure Covers (x : X.Pt) (x' : X'.Pt) (f : κ → Matrix ι' ι ℤ_[ℓ]) (g : κ → Matrix ι ι' ℤ_[ℓ]) (K : ℝ) : Prop where
  hom (k) : X.IsHom X' x x' (f k) K ∧ X'.IsHom X x' x (g k) K
  onto {v : AlgebraicPrime} {A : κ → _} : v.p = 0 → (∀ k, X.HasMatrix X' x x' v (f k) (A k)) →
    ∃ B : κ → Matrix ι ι' ℤ, ∑ k, A k * B k = 1
  into {v : AlgebraicPrime} {A : κ → _} : v.p = 0 → (∀ k, X'.HasMatrix X x' x v (g k) (A k)) →
    ∃ B : κ → Matrix ι' ι ℤ, ∑ k, B k * A k = 1

variable {X X'}

def Related (D' : Rational X') (v : AlgebraicPrime) (H : Subgroup GalQ) (x : X.Pt) (x' : X'.Pt)
    (Hf : Matrix ι' ι ℤ_[ℓ] → ℝ → Prop) (Hg : Matrix ι ι' ℤ_[ℓ] → ℝ → Prop) (C K : ℝ) : Prop :=
  ∃ f g, Covers κ X X' x x' f g K ∧ (∀ k, Hf (f k) K ∧ Hg (g k) K) ∧ ∀ σ ∈ H,
    X.Good (D.conj σ x) (σ • v) ∧ X'.Good (D'.conj σ x') (σ • v) ∧
    Linked κ X X' x (D.conj σ x) x' (D'.conj σ x') f g (fun f => Hf ((D'.gal σ x')⁻¹.val * f * (D.gal σ x).val))
      (fun g => Hg ((D.gal σ x)⁻¹.val * g * (D'.gal σ x').val)) C K

end

class Entries (W : HeightedPlaceSystem) : Prop where
  test {ℓ : ℕ} [Fact ℓ.Prime] {ι ι' κ : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype κ]
    {X : Family ℓ ι} {X' : Family ℓ ι'} [X.HasCurves] [X'.HasCurves] {D : Rational X} {D' : Rational X'} {I : Index}
    {M : Type} [AddCommGroup M] [Module ℤ_[ℓ] M] [Module.Free ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M]
    {Y : I → W.Boxes ℤ_[ℓ] M} {v : I → Spot} {H : I → Subgroup GalQ} {x : I → X.Pt} {x' : I → X'.Pt} {Hf : I → _} {Hg : I → _}
    {ρ : GalQ → Module.End ℤ_[ℓ] M} {C s : ℝ} {K : I → ℝ} {c : I → TensorLinearMaps ℓ ι' ι' M} {N : I → ℤ} :
    W.LowLattice Y (fun _ => 1) → X.Small x → X'.Small x' → I.Moderate K → I.IntSize N s → (∀ i, (v i).p.Prime) →
    (∃ B : ℕ, ∀ᶠ i in I.𝒰, IsOpen (H i : Set GalQ) ∧ (H i).index ≤ B) →
    (∀ᶠ i in I.𝒰, Related κ D D' (v i).pri (H i) (x i) (x' i) (Hf i) (Hg i) C (K i)) →
    (∀ᶠ ω in I.nearly fun i => W.anchored (H i) (v i), ∀ (f : I → _) (g : I → _) (r : I → ℝ) (a : ℝ), 0 ≤ a →
      I.SizeLE r a → (∀ᶠ i in I.𝒰, Hf i (f i) (r i) ∧ Hg i (g i) (r i)) → ∃ d e, I.IntSize d 0 ∧
      (I.Null ℤ_[ℓ] fun i => d i • sandwich (g i) (c i) (f i) - N i • e i) ∧ FitsAt D W Y ρ v x ω e (2 * a)) →
    ∃ d e, I.IntSize d 0 ∧ (I.Null ℤ_[ℓ] fun i => d i • c i - N i • e i) ∧
      ∀ᶠ ω in I.nearly fun i => W.anchored (H i) (v i), FitsAt D' W Y ρ v x' ω e 0

end ShtukaTheory.Gluing
