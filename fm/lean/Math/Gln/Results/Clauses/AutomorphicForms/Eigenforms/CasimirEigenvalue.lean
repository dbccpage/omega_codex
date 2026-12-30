import Gln.Results.Clauses.AutomorphicForms.Eigenforms.Steps
import Gln.Results.Clauses.AutomorphicForms.Eigenforms.CapelliCasimir
import Gln.Functoriality.SmallRank.RealGroups.Capelli.DifferentialOperators

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Eigen

section
variable {𝕜 H : Type} [RCLike 𝕜] [Group H] {n : ℕ} (j : GL (Fin n) 𝕜 →* H) (g : H)

theorem lie_along (X : Matrix (Fin n) (Fin n) 𝕜) (φ : H → ℂ) (h : GL (Fin n) 𝕜) :
    RamanujanSelberg.lie (.id _) X (fun h => φ (g * j h)) h = RamanujanSelberg.lie j X φ (g * j h) := by
  refine congrArg (fun f : ℝ → ℂ => deriv f 0) (funext fun t => congrArg φ ?_)
  rw [map_mul, mul_assoc]
  rfl

theorem dE_translate_comp (a b : Fin n) (φ : H → ℂ) :
    RamanujanSelberg.elementaryLieDerivative (.id _) a b (fun h => φ (g * j h)) = fun h => RamanujanSelberg.elementaryLieDerivative j a b φ (g * j h) := funext fun h =>
  congrArg₂ (fun x y : ℂ => (x - Complex.I * y) / (Module.finrank ℝ 𝕜 : ℂ)) (lie_along j g _ φ h) (lie_along j g _ φ h)

theorem fold_along (σ : Equiv.Perm (Fin n)) (c : Fin n → ℂ) (φ : H → ℂ) (L : List (Fin n)) :
    L.foldr (fun b f x => RamanujanSelberg.elementaryLieDerivative (.id (GL (Fin n) 𝕜)) (σ b) b f x + if σ b = b then c b * f x else 0) (fun h => φ (g * j h)) =
      fun h => L.foldr (fun b f x => RamanujanSelberg.elementaryLieDerivative j (σ b) b f x + if σ b = b then c b * f x else 0) φ (g * j h) := by
  induction L with
  | nil => rfl
  | cons b L ih => rw [List.foldr_cons, List.foldr_cons, ih, dE_translate_comp]

theorem capelli_along (u : ℂ) (φ : H → ℂ) (h : GL (Fin n) 𝕜) :
    RamanujanSelberg.capelli (.id _) u (fun h => φ (g * j h)) h = RamanujanSelberg.capelli j u φ (g * j h) :=
  Finset.sum_congr rfl fun σ _ => congrArg (fun x : ℂ => ((σ.sign : ℤ) : ℂ) * x)
    (congrFun (fold_along j g σ (fun b => u + ((n : ℂ) - 1) / 2 - b.val) φ (List.finRange n)) h)
end

theorem s_casimir : St_casimir := by
  intro 𝕜 H _ _ n j φ l ⟨hl, hs, hc⟩
  refine ⟨hs, fun g => ?_⟩
  obtain ⟨W, E, -, hW, hE, hr, hd, -⟩ := RamanujanSelberg.capCalc 𝕜 n
  let f : W := ⟨fun h => φ (g * j h), (hW _).2 (hs g)⟩
  have k := CapelliCasimir.casimir_apply E hr f l hl fun u => Subtype.ext ((hd u f).trans (funext fun h =>
    (capelli_along j g u φ h).trans (hc u _)))
  have e : ∀ a b, ((E a b * E b a) f).1 1 = RamanujanSelberg.elementaryLieDerivative j a b (RamanujanSelberg.elementaryLieDerivative j b a φ) g := fun a b => by
    rw [Module.End.mul_apply, hE, hE]
    show RamanujanSelberg.elementaryLieDerivative (.id _) a b (RamanujanSelberg.elementaryLieDerivative (.id _) b a fun h => φ (g * j h)) 1 = _
    rw [dE_translate_comp, dE_translate_comp]
    show RamanujanSelberg.elementaryLieDerivative j a b (RamanujanSelberg.elementaryLieDerivative j b a φ) (g * j 1) = _
    rw [map_one, mul_one]
  have k' := congrArg (fun w : W => w.1 1) k
  simp only [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply, e] at k'
  refine k'.trans ?_
  show casimirValue n l * φ (g * j 1) = _
  rw [map_one, mul_one]

end MainClauses.ArithmeticGeometry.Eigen
