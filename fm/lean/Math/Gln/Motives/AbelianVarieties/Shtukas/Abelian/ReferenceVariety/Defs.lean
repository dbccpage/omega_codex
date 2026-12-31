import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.RepresentationOrder
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Defs
import Gln.Motives.AbelianVarieties.Shtukas.FixedLattice.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian
open Filter Matrix TensorProduct Speed

variable {ℓ : ℕ} [Fact ℓ.Prime]

def WeightOne.traced [Chebotarev] (V : WeightOne ℓ) : Order.Traced ℓ V.O where
  tr := V.tr
  dag := V.dag
  free := inferInstance
  finite := inferInstance
  nontrivial := inferInstance
  rep := ⟨V.d, V.toMatrices, V.order.injective, V.coe_tr⟩
  nondeg := V.isTrace.nondeg
  daggerMulRev := V.dagger_mul₂
  daggerInvolutive := V.dagger_dagger₂
  trace_involution₂ := V.trace_involution₂

namespace Reference
variable (M : Moduli ℓ) (V : WeightOne ℓ) (g : ℕ)

def trace : V.O ⊗[ℤ_[ℓ]] Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ] →ₗ[ℤ_[ℓ]] ℤ_[ℓ] :=
  LinearMap.mul' _ _ ∘ₗ TensorProduct.map V.tr (traceLinearMap _ _ _)

@[simp] theorem trace_tmul (x y) : trace V g (x ⊗ₜ y) = V.tr x * y.trace := rfl

def dagger : V.O ⊗[ℤ_[ℓ]] Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ] →ₗ[ℤ_[ℓ]] V.O ⊗[ℤ_[ℓ]] Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ] :=
  TensorProduct.map V.dag (adjoint ℓ g)

@[simp] theorem dagger_tmul (x y) : dagger V g (x ⊗ₜ y) = V.dag x ⊗ₜ adjoint ℓ g y := rfl

variable {V g} in
structure Along {I : Index} {X : Family ℓ g} (A : I → Point V X) : Prop where
  base : HasWeight (fun _ : I => V.base) V.tr (fun _ => V.dag) 1
  repV : HasWeight (fun i => (A i).galoisRepOverStabilizer) V.tr (fun _ => V.dag) 1
  repT : HasWeight (fun i => (A i).tateModuleGaloisRep) (traceLinearMap _ _ _) (fun _ => adjoint ℓ g) 1
  rep : HasWeight (fun i => (A i).rep) (trace V g) (fun _ => dagger V g) 2
  product : IsProduct (fun i => (A i).rep) (fun i => (A i).galoisRepOverStabilizer) fun i => (A i).tateModuleGaloisRep

open Classical in
structure Data [Chebotarev] (e : Qbar →+* ℂ) where
  h : ℕ
  c₀ : ℝ
  frames : Order.Frames h c₀
  C : ℕ
  primes : Set ℕ
  many : ∃ᶠ x : ℕ in atTop, √x ≤ ((Nat.primesLE x).filter (· ∈ primes)).card
  v : primes → AlgebraicPrime
  v_p (a) : (v a).p = a
  w : primes → Weil h c₀
  w_p (a) : (w a).p = (v a).p
  root (a) : Order.IsRoot (w a) (V.rep (v a).frob) (V.dag (V.rep (v a).frob))
  deligne (a g) : 0 < g → (M.family g).p₀ ≤ (v a).p → ∀ D : DeligneModule g (w a).p (w a).P (w a).j,
    ∃ x f, (M.family g).IsLift D (v a).abs e x f ∧ height x ≤ M.bound g (v a).p
  x₀ : primes → Fin (M.family (8 * h)).m → Qbar
  f₀ : primes → Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) ℤ
  lift (a) : (M.family (8 * h)).IsLift (frames.D (w a)) (v a).abs e (x₀ a) (f₀ a)
  height₀ (a) : height (x₀ a) ≤ M.bound (8 * h) (v a).p
  A : primes → Point V (M.family (8 * h))
  good (a) : (v a).p ∉ (A a).S
  frob (a) : (v a).frob ∈ (A a).G
  near (a) : Near (v a).abs (A a).x (x₀ a)
  congruent (a k) : (v a).abs ((A a).x k - x₀ a k) ≤ ((v a).p : ℝ)⁻¹
  degree (a) : (A a).G.index ≤ C
  height (a) : height (A a).x ≤ C * Real.log (v a).p
  conductor (a) : Galois.logSum (A a).S ≤ C * Real.log (v a).p
  t : ℕ
  ordinary (a) : OrdinaryAt (A a).galoisRepOverStabilizer C (v a) t ∧ OrdinaryAt (A a).tateModuleGaloisRep C (v a) ((8 * h) ^ 2)
  along {I : Index} (a : I → primes) : I.Moderate (fun i => (v (a i)).p) → Along fun i => A (a i)
  limit {I : Index} (a : I → primes) : I.Moderate (fun i => (v (a i)).p) →
    Limit (fun i => (A (a i)).rep) (fun i => (A (a i)).galoisRepOverStabilizer) (fun i => (A (a i)).tateModuleGaloisRep) t ((8 * h) ^ 2)
  v₁ : AlgebraicPrime
  x₁ : Fin (M.family (8 * h)).m → Qbar
  prime₁ : v₁.p.Prime
  on₁ : (M.family (8 * h)).IsPointOfBase x₁
  hom₁ (σ) : v₁.IsFrob σ → σ ∘ x₁ = x₁ ∧
    ∃ c, ∀ e, (M.family (8 * h)).IsHomAt (M.family (8 * h)) x₁ x₁ e c ((M.family (8 * h)).gal σ x₁)
  good₁ (a) : v₁.p ∉ (A a).S
  spanning : ∃ n, ∀ a, ∃ τ : _ → GalQ, (A a).tateModuleGaloisRep.IsFrame n (fun j => (τ j • v₁).frob) ∧
    ∀ j k, (τ j • v₁).abs ((A a).x k - τ j (x₁ k)) ≤ (v₁.p : ℝ)⁻¹

def DataExist [Chebotarev] : Prop := V.Connected → ∀ e, Nonempty (Data M V e)

end Reference
end ShtukaTheory.Abelian
