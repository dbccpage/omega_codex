import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.Polynomials

namespace RankTwoForms.Points.Far
open GaussianFoundations Maass Filter
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] [Countable F.I]

theorem Polys.exists_rowOf (P : F.Polys) {α : Type} (u : α → F.I → Qbar) (a : ∀ k, u k ∈ F.integralSequences)
    (d : Pairwise fun j k => (u j - u k)⁻¹ ∈ F.integralSequences ∧ ∀ᶠ i in F.𝒰, u j i ≠ u k i) :
    ∃ x : Integers.Orbits.Row α P.low, ∀ k i, x.pt k i = intEmb (F.p i.1).gen * u k i.1 := by
  refine ⟨P.rowOf (fun k i => intEmb (F.p i).gen / (F.q i : ℕ) * u k i) (fun k => mul_mem F.gen_div_mem (a k)) fun j k n => ⟨?_, ?_⟩, fun k i => ?_⟩
  · convert mul_mem F.div_gen_mem (d n).1 using 1
    ext i; simp only [Pi.inv_apply, Pi.sub_apply, Pi.mul_apply, ← mul_sub, mul_inv, inv_div]
  · simpa [intEmb_gen_ne_zero] using (d n).2
  · exact (mul_assoc ..).symm.trans (by rw [mul_div_cancel₀ _ (by simp)])

end RankTwoForms.Points.Far
