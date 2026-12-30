import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Family
import Gln.Motives.AbelianVarieties.Shtukas.Theta.Defs

noncomputable section
namespace ShtukaTheory.Abelian.Reference.Data
open Filter Matrix TensorProduct Shtuka Order

variable {ℓ : ℕ} [Fact ℓ.Prime] [Chebotarev] {M : Moduli ℓ} {V : WeightOne ℓ} {e : Qbar →+* ℂ} (D : Data M V e)

theorem dim_pos : 0 < 8 * D.h := by have := D.frames.pos; omega

abbrev Tensor := Matrix (HomologyBasisIndex (8 * D.h)) (HomologyBasisIndex (8 * D.h)) V.O

def toLift (a : D.primes) (σ : GalQ) : GL (HomologyBasisIndex (8 * D.h)) ℤ_[ℓ] :=
  (((M.basic D.dim_pos).isUnit_gal (D.lift a).on σ).mul (((M.basic D.dim_pos).isUnit_betti (D.lift a).on e).mul
    (show IsUnit (intMat ℤ_[ℓ] (D.f₀ a)) from (D.lift a).unit.map (Int.castRingHom ℤ_[ℓ]).mapMatrix))).unit

theorem toLift_val (a σ) : (D.toLift a σ).val =
    (M.family _).gal σ (D.x₀ a) * ((M.family _).betti (D.x₀ a) e * intMat ℤ_[ℓ] (D.f₀ a)) := rfl

theorem isPrime (a) : (D.v a).p.Prime := D.w_p a ▸ (D.w a).prime

def toTateModule (a : D.primes) : GL (HomologyBasisIndex (8 * D.h)) ℤ_[ℓ] :=
  ((M.basic D.dim_pos).isUnit_red' ((D.v a).isPrimeOver (D.isPrime a)) ((D.A a).large (D.good a)).1 (D.lift a).on
    (D.A a).on ((D.near a).symm (AlgebraicPrime.isNonarchimedean (D.isPrime a)))).unit * D.toLift a 1

theorem toTateModule_val (a) : (D.toTateModule a).val =
    (M.family _).red (D.v a).abs (D.x₀ a) (D.A a).x * ((M.family _).betti (D.x₀ a) e * intMat ℤ_[ℓ] (D.f₀ a)) := by
  rw [toTateModule, Units.val_mul, toLift_val, (M.basic D.dim_pos).gal_one (D.lift a).on, one_mul]; rfl

def toTensor (a : D.primes) (x : D.Tensor) : V.O ⊗[ℤ_[ℓ]] Matrix (HomologyBasisIndex (8 * D.h)) (HomologyBasisIndex (8 * D.h)) ℤ_[ℓ] :=
  1 ⊗ₜ (D.toTateModule a).val * matrixEquivTensor _ ℤ_[ℓ] V.O x * 1 ⊗ₜ (D.toTateModule a)⁻¹.val

def conjLift (a : D.primes) (σ : GalQ) : (M.theta D.dim_pos).Pt := ⟨σ ∘ D.x₀ a, (D.lift a).on.gal σ⟩

variable (W : HeightedPlaceSystem) {I : Index} (a : I → D.primes)

def EventuallyAtAnchoredPlacesOfFamily (P : (I → GalQ) → (I → W.Place) → Prop) : Prop := ∀ᶠ ω in I.nearly fun i => W.above (D.v (a i)).p,
  ∀ σ, Anchored W (fun i => (D.A (a i)).rep) (fun i => D.v (a i)) σ ω → P σ ω

def IsVector (x : I → D.Tensor) (c : ℝ) : Prop := D.EventuallyAtAnchoredPlacesOfFamily W a fun σ ω => (W.fibre I ω fun _ => 1).Vec
  (Z W (fun i => (D.A (a i)).rep) 1) (fun i => (D.A (a i)).rep.conj (σ i) (D.toTensor (a i) (x i))) c

def Λ : Set (I → D.Tensor) :=
  {x | (∀ᶠ i in I.𝒰, Linear (D.frames.D (D.w (a i))).F (V.rep (D.v (a i)).frob) (x i)) ∧ ∃ c, D.IsVector W a x c}

def Traces : Prop := ∀ d : List (I → V.O), d ≠ [] → (∀ y ∈ d, ∃ x ∈ D.Λ W a, ∃ j k, y = fun i => x i j k) →
  ∃ u m, Equals ℓ (fun i => V.tr (d.prod i)) u m

def Coacts : Prop := ∀ x c, D.IsVector W a x c → D.EventuallyAtAnchoredPlacesOfFamily W a fun σ ω =>
  ∀ f : I → (HomologyBasisIndex (8 * D.h) → ℤ_[ℓ]) ⊗[ℤ_[ℓ]] ℤ_[ℓ] →ₗ[ℤ_[ℓ]] (HomologyBasisIndex (8 * D.h) → ℤ_[ℓ]) ⊗[ℤ_[ℓ]] V.O,
    (∀ᶠ i in I.𝒰, ∀ k, f i ((D.toLift (a i) (σ i)).val.col k ⊗ₜ 1) =
      ∑ j, (D.toLift (a i) (σ i)).val.col j ⊗ₜ V.base.conj (σ i) (x i j k)) →
    (W.fibre I ω fun _ => 1).Bdd ((M.theta D.dim_pos).tateBoxes W (fun i => D.conjLift (a i) (σ i)) fun _ => W.β ℤ_[ℓ])
      ((M.theta D.dim_pos).tateBoxes W (fun i => D.conjLift (a i) (σ i)) (Z W (fun _ => V.base) 1)) f c

structure Fixed : Prop where
  vectors : Order.Vectors V.traced D.frames (fun i => D.w (a i)) (fun i => V.rep (D.v (a i)).frob) (D.Λ W a)
  size {x u m c} : x ∈ D.Λ W a →
    Equals ℓ (fun i => V.traced.form (V.traced.dagger (D.frames.D (D.w (a i))).ψ (x i)) (x i)) u m →
    I.SizeLE (fun i => u i) c → D.IsVector W a x (c / 2)

end ShtukaTheory.Abelian.Reference.Data
