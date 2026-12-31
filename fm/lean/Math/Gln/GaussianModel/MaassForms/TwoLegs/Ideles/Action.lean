import Gln.GaussianModel.MaassForms.TwoLegs.Ideles.Defs
import Gln.GaussianModel.MaassForms.Adelic.Matrix

namespace Maass.Legs
open GaussianFoundations Line Adelic Topology
variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [NormedField E] (Q : Quadratic ℓ E) {Z : Flow}

def SplitsAt (p : ℕ) : Prop := ∃ r s : ZMod p, r ≠ s ∧ r + s = Q.tr ∧ r * s = Q.nm

variable (ℓ Z) in
structure Cyclotomic where
  χ : Z →ₜ* (Af ℓ)ˣ
  norm_eq (z p) : ‖ev p (χ z).1‖ = 1
  real (s) : χ (Z.real s) = 1

structure IsPrimeIdele (p : Away ℓ) (m : GL (Fin 2) (Af ℓ)) : Prop where
  integral (i j) : m.1 i j ∈ Zhat ℓ
  eq_one : ∀ q ≠ p, m.1.map (ev q) = 1
  norm_det : ‖ev p m.1.det‖ = (p : ℝ)⁻¹

structure IsAction (C : Cyclotomic ℓ Z) (Fr : ℕ → Z → Prop) (R : Subgroup (Z × Q.ideles)) : Prop where
  det {z t} : (z, t) ∈ R → ∃ q : ℚ, 0 < q ∧ ‖(q : ℚ_[ℓ])‖ = 1 ∧ t.1.1.det = (Z.exp z, (C.χ z).1) * algebraMap ℚ _ q
  modulus {z t} : (z, t) ∈ R → modulus t.1 = Z.exp z
  real (s) : ∃ t, (Z.real s, t) ∈ R ∧ t.1.1 = pairMat (Real.exp (s / 2) • 1, 1)
  surjective (t) : ∃ z, (z, t) ∈ R
  ker {t} : (1, t) ∈ R ↔ ∃ γ ∈ RationalGLUnitDet ℓ, t.1 = rationalAdelicGL γ
  near : ∀ V ∈ 𝓝 1, ∀ᶠ z in 𝓝 1, ∃ t ∈ V, (z, t) ∈ R
  index : (R.map (.fst _ _)).index = 2
  conj {z t g} : (z, t) ∈ R → (∀ s, (g, s) ∉ R) → ∃ s, (g * z * g⁻¹, s) ∈ R ∧ s.1.1 = t.1.1.adjugate
  frob {p : Away ℓ} {z} : SplitsAt Q p → Generates Q → Fr p z → ∃ t m, (z, t) ∈ R ∧ t.1 = (finiteAdelicGL m)⁻¹ ∧ IsPrimeIdele p m

end Maass.Legs
