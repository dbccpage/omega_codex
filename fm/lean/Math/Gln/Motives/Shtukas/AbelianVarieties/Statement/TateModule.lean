import Mathlib

noncomputable section
namespace ShtukaTheory.Abelian
open CategoryTheory AlgebraicGeometry MonObj

abbrev Qbar := AlgebraicClosure ℚ

abbrev GalQ := Gal(Qbar/ℚ)

structure IsPrimeOver (p : ℕ) (v : AbsoluteValue Qbar ℝ) : Prop where
  prime : p.Prime
  ultra : IsNonarchimedean v
  apply_eq : v p = (p : ℝ)⁻¹

def IsFrob (v : AbsoluteValue Qbar ℝ) (q : ℕ) (σ : GalQ) : Prop := ∀ a, v a ≤ 1 → v (σ a - a ^ q) < 1

structure AbelianVariety (K : Type) [Field K] where
  X : Over (Spec (.of K))
  [group : GrpObj X]
  [proper : IsProper X.hom]
  [integral : GeometricallyIntegral X.hom]

attribute [instance] AbelianVariety.group AbelianVariety.proper AbelianVariety.integral

variable {K L : Type} [Field K] [Field L] [Algebra K L]

variable (K L) in
abbrev specOver : Over (Spec (.of K)) := .mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))

def specAut (σ : Gal(L/K)) : specOver K L ⟶ specOver K L :=
  Over.homMk (Spec.map (CommRingCat.ofHom (σ : L →+* L))) <| by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact σ.commutes a

variable {ℓ : ℕ} [Fact ℓ.Prime] {V W : Type} [AddCommGroup V] [Module ℚ_[ℓ] V] [AddCommGroup W] [Module ℚ_[ℓ] W]

structure TateModule (A : AbelianVariety K) (ρ : Representation ℚ_[ℓ] Gal(L/K) V) where
  point : V → (specOver K L ⟶ A.X)
  point_add (a b) : point (a + b) = point a * point b
  range (P) : (∃ a, point a = P) ↔ ∃ n : ℕ, P ^ ℓ ^ n = 1
  kernel : ∃ (n : ℕ) (b : Module.Basis (Fin n) ℚ_[ℓ] V), ∀ a, point a = 1 ↔ ∀ i, ‖b.repr a i‖ ≤ 1
  galois (σ a) : point (ρ σ a) = specAut σ ≫ point a

def TateModule.Induces {A B : AbelianVariety K} {ρ : Representation ℚ_[ℓ] Gal(L/K) V}
    {τ : Representation ℚ_[ℓ] Gal(L/K) W} (S : TateModule A ρ) (T : TateModule B τ) (φ : A.X ⟶ B.X)
    (f : V →ₗ[ℚ_[ℓ]] W) : Prop :=
  ∀ a, S.point a ≫ φ = T.point (f a)

end ShtukaTheory.Abelian
