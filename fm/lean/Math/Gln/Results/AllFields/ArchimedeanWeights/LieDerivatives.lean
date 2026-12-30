import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.Clauses.AutomorphicForms.Eigenforms.CasimirEigenvalue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix Complex

noncomputable section
namespace MainClauses.ArithmeticGeometry.Congruence.Place
open RamanujanSelberg (lie SmoothAt InfAt elementaryLieDerivative)
open RamanujanSelberg.CapelliOperatorCalculus (RightLieDerivative rightLieDerivative_add Rt_real_smul Rt_commutator)
open AutomorphicRepresentation (rt)
open AutomorphicRepresentationsGL.Loc (SmS)
open Eigen (lie_along casimirValue s_casimir)

variable {𝕜 H : Type} [RCLike 𝕜] [Group H] {n : ℕ} (j : GL (Fin n) 𝕜 →* H)

def SmoothAlongSubmodule₂ : Submodule ℂ (H → ℂ) where
  carrier := {φ | SmoothAt j φ}
  add_mem' a b g := AutomorphicRepresentationsGL.Loc.smoothG_add₂ (a g) (b g)
  zero_mem' _ := AutomorphicRepresentationsGL.Loc.smoothG_const 0
  smul_mem' c _ a g := AutomorphicRepresentationsGL.Loc.smoothG_smul c (a g)

def orbit (g : H) : SmoothAlongSubmodule₂ j →ₗ[ℂ] SmS 𝕜 (Fin n) where
  toFun φ := ⟨fun h => φ.1 (g * j h), φ.2 g⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem orbit_ext {φ ψ : SmoothAlongSubmodule₂ j} (h : ∀ g, orbit j g φ = orbit j g ψ) : φ = ψ := Subtype.ext (funext fun g => by
  have : φ.1 (g * j 1) = ψ.1 (g * j 1) := congrArg (fun f : SmS 𝕜 (Fin n) => f.1 1) (h g)
  rwa [map_one, mul_one] at this)

def der (X : Matrix (Fin n) (Fin n) 𝕜) (φ : SmoothAlongSubmodule₂ j) : SmoothAlongSubmodule₂ j := ⟨lie j X φ.1, fun g =>
  (congrArg AutomorphicRepresentationsGL.SmoothG (funext (lie_along j g X φ.1))).mp (AutomorphicRepresentationsGL.Loc.smoothG_lieDerivative (φ.2 g) X)⟩

theorem orbit_der (X : Matrix (Fin n) (Fin n) 𝕜) (φ : SmoothAlongSubmodule₂ j) (g : H) : orbit j g (der j X φ) = RightLieDerivative X (orbit j g φ) :=
  Subtype.ext (funext (lie_along j g X φ.1)).symm

def D (X : Matrix (Fin n) (Fin n) 𝕜) : Module.End ℂ (SmoothAlongSubmodule₂ j) where
  toFun := der j X
  map_add' a b := orbit_ext j fun g => by rw [map_add, orbit_der, orbit_der, orbit_der, map_add, map_add]
  map_smul' c a := orbit_ext j fun g => by rw [RingHom.id_apply, map_smul, orbit_der, orbit_der, map_smul, map_smul]

theorem orbit_D (X : Matrix (Fin n) (Fin n) 𝕜) (φ : SmoothAlongSubmodule₂ j) (g : H) : orbit j g (D j X φ) = RightLieDerivative X (orbit j g φ) := orbit_der j X φ g
theorem D_val (X : Matrix (Fin n) (Fin n) 𝕜) (φ : SmoothAlongSubmodule₂ j) : (D j X φ).1 = lie j X φ.1 := rfl

theorem D_add (X Y : Matrix (Fin n) (Fin n) 𝕜) (φ : SmoothAlongSubmodule₂ j) : D j (X + Y) φ = D j X φ + D j Y φ := orbit_ext j fun g => by
  rw [map_add, orbit_D, orbit_D, orbit_D, rightLieDerivative_add, LinearMap.add_apply]
theorem D_real (c : ℝ) (X : Matrix (Fin n) (Fin n) 𝕜) (φ : SmoothAlongSubmodule₂ j) : D j (c • X) φ = (c : ℂ) • D j X φ := orbit_ext j fun g => by
  rw [map_smul, orbit_D, orbit_D, Rt_real_smul, LinearMap.smul_apply]
theorem D_bracket (X Y : Matrix (Fin n) (Fin n) 𝕜) (φ : SmoothAlongSubmodule₂ j) : D j X (D j Y φ) - D j Y (D j X φ) = D j (X * Y - Y * X) φ := orbit_ext j fun g => by
  rw [map_sub, orbit_D, orbit_D, orbit_D, orbit_D, orbit_D, ← Rt_commutator]
  rfl
theorem D_neg (X : Matrix (Fin n) (Fin n) 𝕜) (φ : SmoothAlongSubmodule₂ j) : D j (-X) φ = -D j X φ := by
  rw [← neg_one_smul ℝ X, D_real, ofReal_neg, ofReal_one, neg_one_smul]

theorem lie_zero (φ : H → ℂ) : lie j 0 φ = 0 := funext fun g => by
  have (t : ℝ) : (Matrix.isUnit_exp ((t : 𝕜) • (0 : Matrix (Fin n) (Fin n) 𝕜))).unit = 1 := Units.ext (by simp)
  simp only [lie, this]
  exact deriv_const ..

theorem rightTranslation_lieDerivative (X : Matrix (Fin n) (Fin n) 𝕜) (κ : GL (Fin n) 𝕜) (φ : H → ℂ) : rt (j κ) (lie j X φ) = lie j (κ.val * X * κ⁻¹.val) (rt (j κ) φ) :=
  funext fun g => congrArg (deriv · (0 : ℝ)) (funext fun t => congrArg φ (by
    show g * j κ * j (AutomorphicRepresentationsGL.matrixExpGL X t) = g * j (AutomorphicRepresentationsGL.matrixExpGL (κ.val * X * κ⁻¹.val) t) * j κ
    rw [AutomorphicRepresentationsGL.Loc.expG_conj, map_mul, map_mul, map_inv]
    group))

theorem lie_of_exp {X : Matrix (Fin n) (Fin n) 𝕜} {φ : H → ℂ} {c : ℂ} (h : ∀ t : ℝ, rt (j (AutomorphicRepresentationsGL.matrixExpGL X t)) φ = exp (t * c) • φ) : lie j X φ = c • φ := funext fun g => by
  have b : HasDerivAt (fun t : ℝ => exp (t * c) * φ g) (c * φ g) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const c).cexp).mul_const (φ g)
  exact (congrArg (deriv · (0 : ℝ)) (funext fun t => congrFun (h t) g)).trans b.deriv

variable {j} {φ : H → ℂ}

theorem infAt_unique {l l' : Multiset ℂ} (ne : φ ≠ 0) (h : InfAt j φ l) (h' : InfAt j φ l') : l = l' := by
  obtain ⟨g, ne⟩ := Function.ne_iff.1 ne
  have e (l : Multiset ℂ) (u) : (((l.map Neg.neg).map fun a => Polynomial.X - Polynomial.C a).prod).eval u = (l.map (u + ·)).prod := by
    rw [Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun _ _ => by simp)
  refine Multiset.map_injective neg_injective ?_
  rw [← Polynomial.roots_multiset_prod_X_sub_C (l.map _), ← Polynomial.roots_multiset_prod_X_sub_C (l'.map _)]
  exact congrArg _ (Polynomial.funext fun u => by rw [e, e]; exact mul_right_cancel₀ ne ((h.2.2 u g).symm.trans (h'.2.2 u g)))

theorem laplacian_real {j : GL (Fin n) ℝ →* H} {l : Multiset ℂ} (h : InfAt j φ l) : laplacian j φ = (-(1 / 2) * casimirValue n l) • φ := funext fun g => by
  have z (a b : Fin n) : single a b (RCLike.I : ℝ) = 0 := single_zero a b
  have e (a b) (ψ : H → ℂ) : elementaryLieDerivative j a b ψ = lie j (single a b 1) ψ := funext fun x => by
    rw [elementaryLieDerivative, z, lie_zero]
    simp
  have := (s_casimir ℝ H n j φ l h).2 g
  simp only [e] at this
  simp only [laplacian, z, lie_zero, Pi.zero_apply, sub_zero, this, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem laplacian_complex {j j' : GL (Fin n) ℂ →* H} (c : ∀ X ψ, lie j' X ψ = lie j (X.map (starRingEnd ℂ)) ψ) {l l' : Multiset ℂ} (h : InfAt j φ l) (h' : InfAt j' φ l') :
    laplacian j φ = (-(casimirValue n l + casimirValue n l')) • φ := funext fun g => by
  have e (a b) (ψ : SmoothAlongSubmodule₂ j) : elementaryLieDerivative j a b ψ.1 = ((1 / 2 : ℂ) • (D j (single a b 1) ψ - I • D j (single a b I) ψ)).1 := funext fun x => by
    show (_ - I * lie j (single a b I) ψ.1 x) / _ = 1 / 2 * (lie j (single a b 1) ψ.1 x - I * lie j (single a b I) ψ.1 x)
    rw [finrank_real_complex]
    push_cast
    ring
  have e' (a b) (ψ : SmoothAlongSubmodule₂ j) : elementaryLieDerivative j' a b ψ.1 = ((1 / 2 : ℂ) • (D j (single a b 1) ψ + I • D j (single a b I) ψ)).1 := funext fun x => by
    have p : (single a b (1 : ℂ)).map (starRingEnd ℂ) = single a b 1 := by rw [map_single, map_one]
    have q : (single a b I).map (starRingEnd ℂ) = -single a b I := by rw [map_single, conj_I, single_neg]
    have r : lie j (-single a b I) ψ.1 x = -lie j (single a b I) ψ.1 x := congrArg (fun f : SmoothAlongSubmodule₂ j => f.1 x) (D_neg j _ ψ)
    show (_ - I * lie j' (single a b I) ψ.1 x) / _ = 1 / 2 * (lie j (single a b 1) ψ.1 x + I * lie j (single a b I) ψ.1 x)
    rw [finrank_real_complex, c, c, p, q, r]
    push_cast
    ring
  have k (a b) : lie j (single a b 1) (lie j (single b a 1) φ) g - lie j (single a b I) (lie j (single b a I) φ) g =
      2 * (elementaryLieDerivative j a b (elementaryLieDerivative j b a φ) g + elementaryLieDerivative j' a b (elementaryLieDerivative j' b a φ) g) := by
    rw [e b a ⟨φ, h.2.1⟩, e, e' b a ⟨φ, h.2.1⟩, e']
    simp only [map_smul, map_sub, map_add, Submodule.coe_smul, Submodule.coe_sub, Submodule.coe_add, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, D_val, smul_eq_mul]
    linear_combination (-lie j (single a b I) (lie j (single b a I) φ) g) * I_sq
  have s := (s_casimir ℂ H n j φ l h).2 g
  have s' := (s_casimir ℂ H n j' φ l' h').2 g
  show -(1 / 2) * ∑ a, ∑ b, (lie j (single a b 1) (lie j (single b a 1) φ) g - lie j (single a b I) (lie j (single b a I) φ) g) = _
  simp only [k, ← Finset.mul_sum, Finset.sum_add_distrib, s, s', Pi.smul_apply, smul_eq_mul]
  ring

end MainClauses.ArithmeticGeometry.Congruence.Place
