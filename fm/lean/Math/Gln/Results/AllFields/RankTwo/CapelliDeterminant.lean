import Gln.Results.Clauses.AutomorphicForms.Eigenforms.CasimirEigenvalue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace MainClauses.ArithmeticGeometry.Eigen

theorem capelliDet_rank_two {A : Type} [Ring A] [Algebra ℂ A] (E : Fin 2 → Fin 2 → A)
    (hE : ∀ a b c d, E a b * E c d - E c d * E a b = (if b = c then E a d else 0) - (if d = a then E c b else 0)) (u : ℂ) :
    RamanujanSelberg.capelliColumnDet E u = (1 / 2 : ℂ) • ((∑ a, E a a) * (∑ a, E a a) - ∑ a, ∑ b, E a b * E b a) + u • ∑ a, E a a + (u ^ 2 - 1 / 4) • (1 : A) := by
  have all : ∀ σ : Equiv.Perm (Fin 2), ¬(σ ≠ 1 ∧ σ ≠ Equiv.swap 0 1) := by decide
  have r : List.finRange 2 = [0, 1] := by decide
  have a : u + (((2 : ℕ) : ℂ) - 1) / 2 - ((0 : Fin 2).val : ℂ) = u + 1 / 2 := by norm_num
  have b : u + (((2 : ℕ) : ℂ) - 1) / 2 - ((1 : Fin 2).val : ℂ) = u - 1 / 2 := by norm_num; ring
  have h1 : E 0 1 * E 1 0 = E 0 0 - E 1 1 + E 1 0 * E 0 1 := sub_eq_iff_eq_add.1 (by simpa using hE 0 1 1 0)
  have h2 : E 1 1 * E 0 0 = E 0 0 * E 1 1 := sub_eq_zero.1 (by simpa using hE 1 1 0 0)
  have c : RamanujanSelberg.capelliColumnDet E u = (E 0 0 + (u + 1 / 2) • 1) * (E 1 1 + (u - 1 / 2) • 1) - E 1 0 * E 0 1 := by
    rw [RamanujanSelberg.capelliColumnDet, Fintype.sum_eq_add 1 (Equiv.swap 0 1) (by decide) fun σ h => (all σ h).elim, r]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, a, b, Algebra.algebraMap_eq_smul_one]
    simp [sub_eq_add_neg]
  rw [c]
  simp only [Fin.sum_univ_two, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h1, h2]
  module

theorem eigen_two {W : Type} [AddCommGroup W] [Module ℂ W] (E : Fin 2 → Fin 2 → Module.End ℂ W)
    (hE : ∀ a b c d, E a b * E c d - E c d * E a b = (if b = c then E a d else 0) - (if d = a then E c b else 0)) (f : W) (s t : ℂ) :
    (∀ u, RamanujanSelberg.capelliColumnDet E u f = ((u + s) * (u + t)) • f) ↔ (∑ a, E a a) f = (s + t) • f ∧ (∑ a, ∑ b, E a b * E b a) f = (s ^ 2 + t ^ 2 - 1 / 2) • f := by
  simp only [capelliDet_rank_two E hE]
  generalize ∑ a, E a a = Z
  generalize ∑ a, ∑ b, E a b * E b a = C
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply]
  constructor
  · intro h
    have z : Z f = (s + t) • f := by linear_combination (norm := module) h 1 - h 0
    have k := h 0
    rw [z, map_smul, z] at k
    exact ⟨z, by linear_combination (norm := module) (-2 : ℂ) • k⟩
  · rintro ⟨z, c⟩ u
    rw [z, map_smul, z, c]
    module

variable {𝕜 H : Type} [RCLike 𝕜] [Group H] {n : ℕ}

theorem smoothAt_elementaryDerivative {j : GL (Fin n) 𝕜 →* H} {φ : H → ℂ} (hs : RamanujanSelberg.SmoothAt j φ) (a b : Fin n) : RamanujanSelberg.SmoothAt j (RamanujanSelberg.elementaryLieDerivative j a b φ) := fun g => by
  obtain ⟨W, E, -, hW, hE, -⟩ := RamanujanSelberg.capCalc 𝕜 n
  have k := (hW _).1 (E a b ⟨fun h => φ (g * j h), (hW _).2 (hs g)⟩).2
  rw [hE] at k
  exact (dE_translate_comp j g a b φ ▸ k : AutomorphicRepresentationsGL.SmoothG fun h => RamanujanSelberg.elementaryLieDerivative j a b φ (g * j h))

theorem infAt_two {j : GL (Fin 2) 𝕜 →* H} {φ : H → ℂ} (hs : RamanujanSelberg.SmoothAt j φ) (s t : ℂ) : RamanujanSelberg.InfAt j φ {s, t} ↔
    (∀ g, ∑ a, RamanujanSelberg.elementaryLieDerivative j a a φ g = (s + t) * φ g) ∧ ∀ g, ∑ a, ∑ b, RamanujanSelberg.elementaryLieDerivative j a b (RamanujanSelberg.elementaryLieDerivative j b a φ) g = (s ^ 2 + t ^ 2 - 1 / 2) * φ g := by
  obtain ⟨W, E, -, hW, hE, hr, hd, -⟩ := RamanujanSelberg.capCalc 𝕜 2
  let f (g : H) : W := ⟨fun h => φ (g * j h), (hW _).2 (hs g)⟩
  have key (x : H → W) (y : H → ℂ) (c : ℂ) (e : ∀ g h, (x g).1 h = y (g * j h)) : (∀ g, x g = c • f g) ↔ ∀ g, y g = c * φ g := by
    refine ⟨fun k g => ?_, fun k g => Subtype.ext (funext fun h => (e g h).trans (k _))⟩
    have : y (g * j 1) = c * φ (g * j 1) := (e g 1).symm.trans (congrArg (fun w : W => w.1 1) (k g))
    rwa [map_one, mul_one] at this
  have e1 (a b g) : (E a b (f g)).1 = fun h => RamanujanSelberg.elementaryLieDerivative j a b φ (g * j h) := (hE ..).trans (dE_translate_comp j g a b φ)
  have e2 (a b g) : ((E a b * E b a) (f g)).1 = fun h => RamanujanSelberg.elementaryLieDerivative j a b (RamanujanSelberg.elementaryLieDerivative j b a φ) (g * j h) := by
    rw [Module.End.mul_apply, hE, e1, dE_translate_comp]
  rw [← key (fun g => (∑ a, E a a) (f g)) _ _ fun g h => by simp only [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply, e1],
    ← key (fun g => (∑ a, ∑ b, E a b * E b a) (f g)) _ _ fun g h => by simp only [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply, e2],
    ← forall_and, ← forall_congr' fun g => eigen_two E hr (f g) s t, forall_comm]
  refine (and_iff_right rfl).trans ((and_iff_right hs).trans (forall_congr' fun u => ?_))
  rw [key (fun g => RamanujanSelberg.capelliColumnDet E u (f g)) (RamanujanSelberg.capelli j u φ) _ fun g h => (congrFun (hd u _) h).trans (capelli_along j g u φ h)]
  simp

end MainClauses.ArithmeticGeometry.Eigen
