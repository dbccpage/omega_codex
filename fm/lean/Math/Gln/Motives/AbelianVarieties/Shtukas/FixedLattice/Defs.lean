import Gln.Motives.AbelianVarieties.Shtukas.LangTheorem.Defs
import Gln.Motives.AbelianVarieties.Shtukas.FixedLattice.OrdinaryFrobenius

noncomputable section
namespace ShtukaTheory.Speed
open Filter Shtuka TensorProduct

variable {I : Index} {R O O₁ O₂ Q κ : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [Ring O₁] [Algebra R O₁]
  [Ring O₂] [Algebra R O₂] [AddCommGroup Q] [Module R Q] [Fintype κ] (W : HeightedPlaceSystem)

structure HasWeight (V : I → GalRep R O) (tr : O →ₗ[R] R) (d : I → O →ₗ[R] O) (w : ℕ) : Prop where
  small : Shtuka.Small V tr
  adjoint : ∀ᶠ i in I.𝒰, ∀ x y, tr (d i x * y) = tr (x * d i y)
  frob : ∃ C : ℝ, ∀ᶠ i in I.𝒰, ∀ v : AlgebraicPrime, v.p.Prime → C ≤ v.p → v.p ∉ (V i).S → v.frob ∈ (V i).G →
    (V i).ρ v.frob * d i ((V i).ρ v.frob) = (v.p : O) ^ w ∧
    ∃ u : ℤ, tr ((V i).ρ v.frob) = u ∧ |(u : ℝ)| ≤ C * (v.p : ℝ) ^ (w / 2 : ℝ)

structure IsProduct (V : I → GalRep R (O₁ ⊗[R] O₂)) (V₁ : I → GalRep R O₁) (V₂ : I → GalRep R O₂) : Prop where
  weights : ∃ tr tr₁ tr₂ d₁ d₂, Shtuka.Small V tr ∧ HasWeight V₁ tr₁ d₁ 1 ∧ HasWeight V₂ tr₂ d₂ 1 ∧
    ∀ x y, tr (x ⊗ₜ y) = tr₁ x * tr₂ y
  tmul : ∀ᶠ i in I.𝒰, ∀ g ∈ (V i).G, g ∈ (V₁ i).G ∧ g ∈ (V₂ i).G ∧ (V i).ρ g = (V₁ i).ρ g ⊗ₜ (V₂ i).ρ g

structure OrdinaryAt (V : GalRep R O) (C : ℕ) (v : AlgebraicPrime) (t : ℕ) : Prop where
  notMem : v.p ∉ V.S
  ordinary : ∃ F', Ordinary R C v.p (V.ρ v.frob) F' t

def Limit (V : I → GalRep R (O₁ ⊗[R] O₂)) (V₁ : I → GalRep R O₁) (V₂ : I → GalRep R O₂) (t₁ t₂ : ℕ) : Prop :=
  ∀ b > 0, ∃ x C, I.HasSize x b ∧ ¬ I.Rare x fun i => {q | ∃ v : AlgebraicPrime, v.p = q ∧ q ∉ (V i).S ∧ v.frob ∈ (V i).G ∧
    (∃ t ≤ t₁, OrdinaryAt (V₁ i) C v t) ∧ ∃ t ≤ t₂, OrdinaryAt (V₂ i) C v t}

def Isometric [DecidableEq κ] (G G' : Matrix κ κ ℤ) : Prop :=
  ∃ P : Matrix κ κ ℚ, P.det ≠ 0 ∧ G.map (↑) = P * G'.map (↑) * P.transpose

structure IsGram [DecidableEq κ] (tr : O →ₗ[R] R) (d : I → O →ₗ[R] O) (y : κ → I → O) (G : I → Matrix κ κ ℤ) : Prop where
  moderate (j k) : I.Moderate fun i => G i j k
  det : ∀ᶠ i in I.𝒰, (G i).det ≠ 0
  null (j k) : I.Null R fun i => tr (d i (y j i) * y k i) - G i j k

variable [NoisesExist] (V : I → GalRep R O)

def Still (ω : I → W.Place) : Prop := ∀ᶠ T in atTop, ∀ᶠ ν in atTop, ∀ n t, I.PowSize R n ν → t ≤ n → I.PowSize R t T →
  ∀ s : I → ℝ, (∀ i, 1 ≤ s i) → (∀ᶠ i in I.𝒰, s i ≤ W.char (ω i)) →
  ∀ y, (W.fibre I ω 0).hom (fun i => Res.map (n i) ((V i).conj (W.frob (ω i)))) y = y →
    (y ∈ (W.fibre I ω 0).N (fun i => Z W V s i (n i) (t i)) ↔ y ∈ (W.fibre I ω 0).N fun i => Z W V 1 i (n i) (t i))

structure Fixed (v : I → AlgebraicPrime) (g : I → O →ₗ[R] Q) (x : κ → I → O) (τ : κ → ℝ) : Prop where
  mem (j i) : g i (x j i) = 0
  nonneg (j) : 0 ≤ τ j
  basis {σ ω Δ} : Anchored W V v σ ω → I.Negligible Δ → (W.fibre I ω Δ).IsBasis (Z W V 1)
    (fun i => g i ∘ₗ (V i).conj (σ i)⁻¹) (fun j i => (V i).conj (σ i) (x j i)) τ

structure IsForm (v : I → AlgebraicPrime) (g : I → O →ₗ[R] Q) (tr : O →ₗ[R] R) (d : I → O →ₗ[R] O) : Prop where
  small : Shtuka.Small V tr
  good : Good V fun i => (v i).p
  frob : ∀ᶠ i in I.𝒰, (v i).frob ∈ (V i).G
  bdd : (W.generic I).Bdd (Z W V 1) (Z W V 1) d 0
  conj : ∀ᶠ i in I.𝒰, ∀ σ ∈ (V i).G, ∀ z, d i ((V i).conj σ z) = (V i).conj σ (d i z)
  nondeg (y : I → O) : (∀ i, g i (y i) = 0) →
    (∀ z : I → O, (∀ᶠ i in I.𝒰, g i (z i) = 0) → I.Null R fun i => tr (d i (y i) * z i)) → I.Null R y

end Speed

open Speed Shtuka TensorProduct in
class HeightedPlaceSystem.HasSpeed [NoisesExist] (W : HeightedPlaceSystem) : Prop where
  dagger {I : Index} {R O M : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup M] [Module R M]
      [Module.Free R M] [Module.Finite R M] {V : I → GalRep R O} {tr d w} {s : I → ℝ} {Y : I → W.Boxes R M} :
    HasWeight V tr d w → (∀ i, 0 < s i) → W.LowLattice Y s →
    (W.generic I).Bdd (tensor W V s Y) (tensor W V s Y) (fun i => (d i).rTensor M) 0
  frob {I : Index} {R O M : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup M] [Module R M]
      [Module.Free R M] [Module.Finite R M] {V : I → GalRep R O} {tr d w} {s Δ : I → ℝ} {Y : I → W.Boxes R M}
      {p : I → ℕ} {a : ℝ} :
    HasWeight V tr d w → (∀ i, 0 < s i) → W.LowLattice Y s → Good V p → I.SizeLE (fun i => p i) a → I.HasSize (Δ / s) 0 →
    HoldsAtPlacesOverPrimeSequence W V p fun ω =>
      (W.fibre I ω Δ).Bdd Y (tensor W V s Y) (fun i => TensorProduct.mk R O M ((V i).ρ (W.frob (ω i)))) (w / 2 * a) ∧
      (W.fibre I ω Δ).Bdd Y (tensor W V s Y) (fun i => TensorProduct.mk R O M (d i ((V i).ρ (W.frob (ω i))))) (w / 2 * a)
  still_of_negligible {I : Index} {R O : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] {V : I → GalRep R O} {tr}
    {ω : I → W.Place} : Shtuka.Small V tr → GoodPlace W V ω → I.Negligible (fun i => W.char (ω i)) → Still W V ω
  still {I : Index} {ℓ : ℕ} [Fact ℓ.Prime] {O₁ O₂ : Type} [Ring O₁] [Algebra ℤ_[ℓ] O₁] [Ring O₂] [Algebra ℤ_[ℓ] O₂]
      {V : I → GalRep ℤ_[ℓ] (O₁ ⊗[ℤ_[ℓ]] O₂)} {V₁ V₂} {v : I → AlgebraicPrime} {C t₁ t₂ : ℕ} :
    IsProduct V V₁ V₂ → Limit V V₁ V₂ t₁ t₂ → (∀ᶠ i in I.𝒰, OrdinaryAt (V₁ i) C (v i) t₁ ∧ OrdinaryAt (V₂ i) C (v i) t₂) →
    ∀ᶠ ω in I.nearly fun i => W.above (v i).p, ∀ σ, Anchored W V v σ ω → Still W V ω
  fixed {I : Index} {R O Q κ : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup Q] [Module R Q]
      [Module.Free R Q] [Module.Finite R Q] [Fintype κ] {V : I → GalRep R O} {tr} {g : I → O →ₗ[R] Q} {v σ ω}
      {P P' : I → O →ₗ[R] O} {m : I → ℤ} {b c c' : ℝ} :
    Shtuka.Small V tr → Anchored W V v σ ω → Still W V ω → Fintype.card κ + Module.finrank R Q = Module.finrank R O →
    (∀ᶠ i in I.𝒰, Function.Surjective (g i)) → (∀ᶠ i in I.𝒰, ∀ z, g i z = 0 → Commute ((V i).ρ (v i).frob) z) →
    I.IntSize m b → (∀ᶠ i in I.𝒰, ∀ z, g i (P i z) = 0) → (∀ᶠ i in I.𝒰, ∀ z, g i z = 0 → P i (P' i z) = m i • z) →
    (W.fibre I ω 0).Bdd (Z W V 1) (Z W V 1) (fun i => (V i).conj (σ i) ∘ₗ P i ∘ₗ (V i).conj (σ i)⁻¹) c →
    (W.fibre I ω 0).Bdd (Z W V 1) (Z W V 1) (fun i => (V i).conj (σ i) ∘ₗ P' i ∘ₗ (V i).conj (σ i)⁻¹) c' →
    ∃ (x : κ → I → O) (τ : κ → ℝ), Fixed W V v g x τ ∧ ∑ j, τ j ≤ Fintype.card κ * c
  factor {I : Index} {R M M' Q κ : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M] [Module.Free R M]
      [Module.Finite R M] [AddCommGroup M'] [Module R M'] [Module.Free R M'] [Module.Finite R M'] [AddCommGroup Q]
      [Module R Q] [Fintype κ] {φ : W.Fibre I} {Y : I → W.Boxes R M} {Y' : I → W.Boxes R M'} {g : I → M →ₗ[R] Q}
      {x : κ → I → M} {τ : κ → ℝ} {f : I → M' →ₗ[R] M} {a : ℝ} :
    φ.IsLattice Y → φ.IsLattice Y' → φ.IsBasis Y g x τ → φ.Bdd Y' Y f a → (∀ᶠ i in I.𝒰, ∀ z, g i (f i z) = 0) →
    ∃ (m : I → ℤ) (l : κ → I → M' →ₗ[R] R), I.IntSize m 0 ∧ (∀ j, φ.Bdd Y' (fun _ => W.β R) (l j) (a - τ j)) ∧
      ∀ᶠ i in I.𝒰, ∀ z, m i • f i z = ∑ j, l j i z • x j i
  gram {I : Index} {R O Q κ : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup Q] [Module R Q]
      [Fintype κ] [DecidableEq κ] {V : I → GalRep R O} {tr d v} {g : I → O →ₗ[R] Q} {x : κ → I → O} {τ} :
    IsForm W V v g tr d → Fixed W V v g x τ → ∃ (m : I → ℤ) (G : I → Matrix κ κ ℤ), I.IntSize m 0 ∧
      IsGram tr d (fun j i => m i • x j i) G ∧ ∀ j k, I.SizeLE (fun i => G i j k) (τ j + τ k)
  form {A R O Q κ : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup Q] [Module R Q] [Fintype κ]
      [DecidableEq κ] (V : A → GalRep R O) (v : A → AlgebraicPrime) (g : A → O →ₗ[R] Q) (tr : O →ₗ[R] R) (d : A → O →ₗ[R] O) (C : ℝ) :
    (∀ (I : Index) (a : I → A), I.SizeLE (fun i => (v (a i)).p) 1 → IsForm W (V ∘ a) (v ∘ a) (g ∘ a) tr (d ∘ a) ∧
      ∃ (x : κ → I → O) (τ : κ → ℝ), Fixed W (V ∘ a) (v ∘ a) (g ∘ a) x τ ∧ ∑ j, τ j ≤ C) →
    ∃ G₀ : A → Matrix κ κ ℤ, ∀ (I : Index) (a : I → A) (σ ω Δ) (y : κ → I → O) (G), I.SizeLE (fun i => (v (a i)).p) 1 →
      Anchored W (V ∘ a) (v ∘ a) σ ω → I.Negligible Δ → (∀ j, I.Null R fun i => g (a i) (y j i)) →
      (∀ j, ∃ b, (W.fibre I ω Δ).Vec (Z W (V ∘ a) 1) (fun i => (V (a i)).conj (σ i) (y j i)) b) →
      IsGram tr (d ∘ a) y G → ∀ᶠ i in I.𝒰, Isometric (G i) (G₀ (a i))

end ShtukaTheory
