import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.GenericDegree.IntegralJets

namespace RankTwoForms.Integers.Orbits.Sharp
open GaussianFoundations Maass Planes Points.Line Polynomial
open GaussianFoundations.Motives (Qbar)

theorem rankOn_affine {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q : Width τ} [Q.Linear] (Φ : Planes.Frame W Q) {κ α : Type} [Finite κ] {A A' : Qbar → L.Sub Unit}
    {Z : Finset α} {c c' : α → Qbar} {v : ℝ} {a t : Qbar} {ε} (z : 0 ≤ v) (n : a ≠ 0) (h : ∀ i ∈ Z, c' i = a * c i + t ∧ A' (c' i) = A (c i))
    (off : ∀ i, On Φ.sitesᶜ (A (c i))) :
    rankOn Φ.toActs κ v ⊤ A' Z c' ε ≤ rankOn Φ.toActs κ v ⊤ A Z c ε := by
  simp only [rankOn, show (⊤ : L.Sub Unit).pow κ = ⊤ by ext; simp, inf_top_eq]
  refine le_trans (excess_mono₃ (fun x m => ?_) ?_) ((Φ.affine κ a⁻¹ (-t / a)).excess_image_le₄ ..)
  · exact Lin.Map.mem_image.2 ⟨_, Φ.affine_mem_polys (.adm a) (.adm t) z m, by simp [Φ.affine_affine, n, mul_div_cancel₀]⟩
  refine Lin.Map.image_le_iff.2 fun x k => ?_
  simp only [Lin.Map.mem_preimage, mem_conditions] at k ⊢
  intro i m
  rw [(h i m).2]
  have o : IsOper (τ := τ) Adm _ := .affine (.adm a⁻¹) (.adm 0)
  convert Φ.oper_mem (κ' := κ) o (Φ.stable (off i)) (k i m) using 1
  rw [Φ.oper_jet o (.adm _), Acts.jet, Φ.oper_affine (.jet (.adm _) _) (.adm _) (.adm _)]
  congr 2; ext j f k
  rw [show taylor (c' i) (f.comp (C a⁻¹ * X + C (-t / a))) = f.comp (C a⁻¹ * X + C (c i)) from Polynomial.funext fun y => by simp [taylor_eval, (h i m).1]; congr 1; field]
  simp only [coeff_comp_affine, taylor_zero, coeff_modByMonic_X_pow]; split <;> simp

end RankTwoForms.Integers.Orbits.Sharp
