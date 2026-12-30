import Gln.Motives.AbelianVarieties.Shtukas.Fibre.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Galois.Defs
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology TensorProduct

section Algebra
variable {R O M M' : Type} [CommRing R] [Ring O] [Algebra R O] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M']

def contr (M : Type) [AddCommGroup M] [Module R M] (l : O →ₗ[R] R) : O ⊗[R] M →ₗ[R] M :=
  (TensorProduct.lid R M).toLinearMap ∘ₗ l.rTensor M

@[simp] theorem contr_tmul (l : O →ₗ[R] R) (z : O) (y : M) : contr M l (z ⊗ₜ y) = l z • y := rfl

def formAt (l : O →ₗ[R] R) (z : O) : O →ₗ[R] R := l ∘ₗ .mulRight R z

@[simp] theorem formAt_apply (l : O →ₗ[R] R) (z x : O) : formAt l z x = l (x * z) := rfl

structure IsTrace (tr : O →ₗ[R] R) : Prop where
  comm (x y) : tr (x * y) = tr (y * x)
  nondeg (x) : (∀ y, tr (x * y) = 0) → x = 0

variable [Adic R]

def Shtuka.resEquiv (n : ℕ) (e : M ≃ₗ[R] M') : Res R M n ≃ Res R M' n where
  toFun := Res.map n e.toLinearMap
  invFun := Res.map n e.symm.toLinearMap
  left_inv := by rintro ⟨x⟩; exact congrArg Submodule.Quotient.mk (e.symm_apply_apply x)
  right_inv := by rintro ⟨x⟩; exact congrArg Submodule.Quotient.mk (e.apply_symm_apply x)

end Algebra

structure GalRep (R O : Type) [CommRing R] [Adic R] [Ring O] [Algebra R O] where
  G : Subgroup GalQ
  ρ : GalQ → O
  map_one : ρ 1 = 1
  map_mul : ∀ g ∈ G, ∀ h ∈ G, ρ (g * h) = ρ g * ρ h
  cont (n : ℕ) : ∀ᶠ g in 𝓝 1, g ∈ G ∧ ρ g - 1 ∈ mults R O n
  S : Finset ℕ
  unram (v : AlgebraicPrime) (σ : GalQ) : v.p ∉ S → v.IsInertia σ → σ ∈ G ∧ ρ σ = 1
  two : 2 ∈ S
  three : 3 ∈ S

namespace GalRep
variable {R O M : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup M] [Module R M] (V : GalRep R O)

def conj (g : GalQ) : O →ₗ[R] O := .mulLeftRight R (V.ρ g, V.ρ g⁻¹)

@[simp] theorem conj_apply (g : GalQ) (z : O) : V.conj g z = V.ρ g * z * V.ρ g⁻¹ := rfl

structure IsFrame (e : ℕ) (g : Fin (Module.finrank R O) → GalQ) : Prop where
  mem (j) : g j ∈ V.G
  span : mults R O e ≤ .span R (.range fun j => V.ρ (g j))

def cls (e : ℕ) (g : GalQ) : Set GalQ := {σ | σ ∈ V.G ∧ V.ρ σ - V.ρ g ∈ mults R O (e + 1)}

def expo : ℕ := sInf {e | ∃ g, V.IsFrame e g}

def frame : Set GalQ := ⋃ j, V.cls V.expo (Classical.epsilon (V.IsFrame V.expo) j)

open Classical in
def raw (A : Set GalQ) (x : ℝ) (v : AlgebraicPrime) : ℝ := if v.p ∈ Galois.window V.S x ∧ v.frob ∈ A then Real.log v.p / v.p else 0

variable (W : HeightedPlaceSystem)

def mark (z : O) {n : ℕ} (y : W.Flag (Res R M n)) : W.Flag (Res R (O ⊗[R] M) n) :=
  W.along (Res.map n (TensorProduct.mk R O M z)) y

def spread (A : Set GalQ) (x s : ℝ) {n : ℕ} (y : W.Flag (Res R M n)) : W.Flag (Res R (O ⊗[R] M) n) :=
  ((s⁻¹ : ℝ) • (W.hn fun v => ((s * (V.raw A x v / ∫ u, V.raw A x u) : ℝ) • ((Module.finrank R O : ℝ) • mark W (V.ρ v.frob) y))))

def win (n : ℕ) : ℝ := Real.exp (Real.log n ^ 2)

def tensor (s : ℝ) (Y : W.Boxes R M) : W.Boxes R (O ⊗[R] M) := fun n t => V.spread W V.frame (win n) s (Y n t)

def shtuka (s : ℝ) : W.Boxes R O := fun n t =>
  W.move (Shtuka.resEquiv n (TensorProduct.rid R O)) (V.tensor W s (W.β R) n t)

end GalRep

namespace Index
variable (I : Index)

structure Admissible (x : I → ℝ) : Prop where
  negligible : I.Negligible x
  large (k : ℕ) : ∀ᶠ i in I.𝒰, I.U i ^ k ≤ x i

open Classical in
def Rare (x : I → ℝ) (B : I → Set ℕ) : Prop :=
  Tendsto (fun i => ∑ q ∈ Galois.window ∅ (x i) with q ∈ B i, Real.log q / q) I.𝒰 (𝓝 0)

end Index

namespace Shtuka
variable {I : Index} {R O M : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup M] [Module R M]
  (W : HeightedPlaceSystem) (V : I → GalRep R O)

structure Small (tr : O →ₗ[R] R) : Prop extends IsTrace tr where
  free : Module.Free R O
  finite : Module.Finite R O
  nontrivial : Nontrivial O
  degree : ∃ C : ℕ, ∀ᶠ i in I.𝒰, (V i).G.index ≤ C
  frame : ∃ e, ∀ᶠ i in I.𝒰, ∃ g, (V i).IsFrame e g
  ramified : I.Poly fun i => Galois.logSum (V i).S
  traces : ∃ C : ℕ, ∀ᶠ i in I.𝒰, ∀ v : AlgebraicPrime, v.p.Prime → C ≤ v.p → v.p ∉ (V i).S → v.frob ∈ (V i).G →
    ∃ m u : ℤ, m ≠ 0 ∧ |m| ≤ v.p ^ C ∧ |u| ≤ v.p ^ C ∧ m * tr ((V i).ρ v.frob) = u

abbrev tensor (s : I → ℝ) (Y : I → W.Boxes R M) : I → W.Boxes R (O ⊗[R] M) := fun i => (V i).tensor W (s i) (Y i)

abbrev Z (s : I → ℝ) : I → W.Boxes R O := fun i => (V i).shtuka W (s i)

structure Good (p : I → ℕ) : Prop where
  prime : ∀ᶠ i in I.𝒰, (p i).Prime
  notMem : ∀ᶠ i in I.𝒰, p i ∉ (V i).S
  moderate : I.Moderate fun i => p i

def DegOne (ω : I → W.Place) : Prop := ∀ᶠ i in I.𝒰, W.frob (ω i) ∈ (V i).G

structure GoodPlace (ω : I → W.Place) : Prop extends Good V fun i => W.char (ω i) where
  degOne : DegOne W V ω

structure Anchored (v : I → AlgebraicPrime) (σ : I → GalQ) (ω : I → W.Place) : Prop extends Good V fun i => (v i).p where
  frob : ∀ᶠ i in I.𝒰, (v i).frob ∈ (V i).G
  mem : ∀ᶠ i in I.𝒰, σ i ∈ (V i).G
  pri : ∀ᶠ i in I.𝒰, W.pri (ω i) = σ i • v i

def HoldsAtPlacesOverPrimeSequence (p : I → ℕ) (P : (I → W.Place) → Prop) : Prop := ∀ᶠ ω in I.nearly fun i => W.above (p i), DegOne W V ω → P ω

def AtWindow (P : (I → W.Place) → Prop) : Prop := ∃ x B, I.Admissible x ∧ I.Rare x B ∧
  ∀ p : I → ℕ, (∀ᶠ i in I.𝒰, p i ∈ Galois.window (V i).S (x i) ∧ p i ∉ B i) → HoldsAtPlacesOverPrimeSequence W V p P

def SmallOn (l : O →ₗ[R] R) (x : I → ℝ) (a : ℝ) : Prop := ∃ B, I.Rare x B ∧ ∀ v : I → AlgebraicPrime,
  (∀ᶠ i in I.𝒰, (v i).p ∈ Galois.window (V i).S (x i) ∧ (v i).p ∉ B i ∧ (v i).frob ∈ (V i).G) →
  ∃ m u : I → ℤ, I.Negligible (fun i => m i) ∧ I.SizeLE (fun i => u i) a ∧
    ∀ᶠ i in I.𝒰, m i ≠ 0 ∧ m i * l ((V i).ρ (v i).frob) = u i

end Shtuka
end ShtukaTheory
