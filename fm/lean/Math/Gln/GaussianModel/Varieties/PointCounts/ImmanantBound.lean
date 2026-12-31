import Gln.GaussianModel.Varieties.WeilCohomology.PermutationTrace

noncomputable section

namespace GaussianVarieties.Count
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Finset Asymptotics GaussianVarieties.Weil Super H

variable {C ι J : Type*} [Category C] [CartesianMonoidalCategory C] [Fintype ι] {E W X : C} {T : Super E} {m n : ℕ} {w : ι → ℕ} {l : Filter J}

theorem isBigO_immanant (e : Module.Basis ι ℂ (T.H X)) (par : ∀ a, (e a).par = (-1 : ℂ) ^ w a • e a) {φ : J → T.A (X ⊗ X)} {ρ : J → ℝ} (pos : ∀ j, 0 ≤ ρ j)
    (h : ∀ a b, (fun j => e.repr (app (of (φ j)) (e b)) a) =O[l] (ρ · ^ w a)) {c : Equiv.Perm (Fin m) → ℝ} (kill : ∀ f, n ≤ ∑ k, w (f k) → Young.Kills w c f)
    (x y : Fin m → (W ⟶ X)) (ℓ : Module.Dual ℂ (T.A W)) : (fun j => ℓ (immanant (φ j) c x y)) =O[l] fun j => ∑ v ∈ range n, ρ j ^ v := by
  classical
  choose g hg using fun b => form_bijective.2 (e.coord b)
  let f (j a) := ∑ b, e.repr (app (of (φ j)) (e b)) a • g b
  have k (j) (i k : Fin m) : T.pull (lift (x i) (y k)) (φ j) = ∑ a, (H.pull (x i) (e a) * H.pull (y k) (f j a)).even := by
    have : of (φ j) = ∑ a, H.pull (fst ..) (e a) * H.pull (snd ..) (f j a) := app_bijective.1 <| e.ext fun u => by
      simp only [map_sum, LinearMap.sum_apply, app_box, ← form_apply]; simp [f, hg, Finsupp.single_apply, -form_apply]
    have := congr((H.pull (lift (x i) (y k)) $this).even)
    simp only [map_sum, map_mul, H.pull_pull, lift_fst, lift_snd] at this
    simp [← this]
  have eq (j) : ℓ (immanant (φ j) c x y) = ∑ a : Fin m → ι, ℓ (∑ σ, (c σ : ℂ) • ∏ i, (H.pull (x i) (e (a i)) * H.pull (y (σ i)) (f j (a i))).even) := by
    simp only [← map_sum ℓ, immanant, k, Fintype.prod_sum, smul_sum]; rw [sum_comm]
  simp only [eq]
  refine .fun_sum fun a _ => ?_
  obtain s | s := le_or_gt n (∑ k, w (a k))
  · exact (isBigO_zero ..).congr_left fun j => ((congrArg ℓ ((kill a s).sum ((rankOne par (f j) x y).obeys a))).trans ℓ.map_zero).symm
  simp only [f, map_sum, map_smul, mul_sum, mul_smul_comm, Fintype.prod_sum, prod_smul, smul_eq_mul, mul_comm _ (ℓ _)]
  refine .fun_sum fun σ _ => .fun_sum fun b _ => .const_mul_left (.const_mul_left ((IsBigO.finsetProd fun i _ => h (a i) (b i)).trans (.of_norm_le fun j => ?_)) _) _
  rw [prod_pow_eq_pow_sum, norm_pow, Real.norm_of_nonneg (pos j)]
  exact single_le_sum (fun v _ => pow_nonneg (pos j) v) (mem_range.2 s)

end GaussianVarieties.Count
