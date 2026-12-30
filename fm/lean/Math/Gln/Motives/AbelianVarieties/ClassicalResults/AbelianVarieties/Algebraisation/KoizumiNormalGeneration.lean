import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NormalGeneration.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open Complex MvPolynomial
open scoped Real

namespace KoizumiNormalGeneration
variable {g n d a b : ℕ} {τ : sym g} {u u' w : Fin g → ℂ} {f f' : (Fin g → ℂ) → ℂ}

theorem cl_mul (h : a • u + b • u' = (a + b) • w) (hf : IsClassicalThetaFunction a τ u f) (hf' : IsClassicalThetaFunction b τ u' f') : IsClassicalThetaFunction (a + b) τ w (f * f') where
  diff := hf.diff.mul hf'.diff
  one j z := by rw [Pi.mul_apply, Pi.mul_apply, hf.one, hf'.one]
  tau j z := by
    have e := congrFun h j
    simp only [Pi.add_apply, Pi.smul_apply] at e
    simp only [nsmul_eq_mul] at e
    rw [Pi.mul_apply, Pi.mul_apply, hf.tau, hf'.tau, mul_mul_mul_comm, ← exp_add]
    congr 2
    push_cast at e ⊢
    linear_combination (-2 * π * I) * e

theorem step (hB : Cv.LevelThreeProductsGenerateLevelSix) (hS : Cv.TranslateProductsGenerateLevelSum) (hτ : τ ∈ siegel g) {e : ℕ} (he : 0 < e) (hf : IsClassicalThetaFunction (3 * (e + 1)) τ u f) :
    f ∈ Submodule.span ℂ {h | ∃ f₁ f₂, IsClassicalThetaFunction 3 τ u f₁ ∧ IsClassicalThetaFunction (3 * e) τ u f₂ ∧ h = f₁ * f₂} := by
  obtain ⟨e, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  rcases e.eq_zero_or_pos with rfl | e0
  · exact hB g τ u u u f hτ (two_smul ℕ u).symm hf
  rw [show 3 * (e + 1 + 1) = 6 + 3 * e by ring] at hf
  rw [show 3 * (e + 1) = 3 + 3 * e by ring]
  refine Submodule.span_le.2 ?_ (hS g 6 (3 * e) τ u f (by omega) (by omega) hτ hf)
  rintro _ ⟨v, v', f₁, f₂, hv, h₁, h₂, rfl⟩
  have := hB g τ u (2 • v - u) v f₁ hτ (add_sub_cancel _ _) h₁
  rw [SetLike.mem_coe, ← LinearMap.mulRight_apply ℂ f₂ f₁, ← Submodule.mem_comap]
  refine Submodule.span_le.2 ?_ this
  rintro _ ⟨g₁, g₂, k₁, k₂, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulRight_apply]
  refine Submodule.subset_span ⟨g₁, g₂ * f₂, k₁, cl_mul ?_ k₂ h₂, mul_assoc _ _ _⟩
  funext j
  have e := congrFun hv j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at e ⊢
  simp only [nsmul_eq_mul] at e ⊢
  push_cast at e ⊢
  linear_combination e

def forms (m : Par g n d) (e : ℕ) : Submodule ℂ ((Fin g → ℂ) → ℂ) where
  carrier := {f | ∃ Q : MvPolynomial (Fin (n + 1)) ℂ, Q.IsHomogeneous e ∧ ∀ z, f z = eval (ProjectiveMapComplex m z) Q}
  add_mem' := fun ⟨P, hP, p⟩ ⟨Q, hQ, q⟩ => ⟨P + Q, hP.add hQ, fun z => by rw [Pi.add_apply, p, q, map_add]⟩
  zero_mem' := ⟨0, isHomogeneous_zero _ _ _, fun z => by simp⟩
  smul_mem' := fun c _ ⟨Q, hQ, q⟩ => ⟨C c * Q, hQ.C_mul c, fun z => by simp [q]⟩

theorem mem_one (hb : StBasis) {m : Par g n d} (hd : 0 < d) (hn : n + 1 = d ^ g) (hm : Good m) (hf : IsClassicalThetaFunction d m.1 m.2.1 f) :
    f ∈ forms m 1 := by
  obtain ⟨k, hk⟩ := (hb g d m.1 m.2.1 hd hm.1).2 f hf
  have top := hm.2.span_eq_top_of_card_eq_finrank' (by simpa using hn)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (top ▸ Submodule.mem_top : k ∈ _)
  refine ⟨∑ i, C (c i) * X i, IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X ℂ i).C_mul _, fun z => ?_⟩
  simp only [hk, map_sum, map_mul, eval_C, eval_X, ProjectiveMapComplex, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
end KoizumiNormalGeneration

theorem aNormal : StBasis → Cv.LevelThreeProductsGenerateLevelSix → Cv.TranslateProductsGenerateLevelSum → ANormal := by
  intro hb hB hS g n m hn hm e f he hf
  change f ∈ KoizumiNormalGeneration.forms m e
  induction e, he using Nat.le_induction generalizing f with
  | base => exact KoizumiNormalGeneration.mem_one hb (by omega) hn hm hf
  | succ e he ih =>
    refine Submodule.span_le.2 ?_ (KoizumiNormalGeneration.step hB hS hm.1 he hf)
    rintro _ ⟨f₁, f₂, h₁, h₂, rfl⟩
    obtain ⟨P, hP, p⟩ := KoizumiNormalGeneration.mem_one hb (by omega) hn hm h₁
    obtain ⟨Q, hQ, q⟩ := ih f₂ h₂
    exact ⟨Q * P, hQ.mul hP, fun z => by rw [Pi.mul_apply, p, q, map_mul, mul_comm]⟩

end AbelianMotives.ClassicalResults₂.SiegelFamily
