import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.SectionAlgebra

namespace GaussianFoundations.Points.Construction.FlatSheaf.Untwisted
open Lin.Sub
variable {Z : Flow} {S : Zeros.Spectrum Z} {k U ι : Type} [Field k] [Finite ι] [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] {K : Lin} [Ranked K]
  [Module k K.M] [Linear k K] {W : FlatSheaf k U K} {N : Submodule ℝ S.N} [IsProbeSpace N] {x v : U} {A a m : ℝ} {Y' Y : K.Sub ι} {φ : N}

theorem ht_sup_of_pure (G : W.Untwisted x N A) (pos : 0 ≤ m) (s' : W.Safe x A a m Y') (s : W.Safe x A a m Y) (l : Y' ≤ Y) (n : W.Neutral v Y') (f : W.Fin v Y)
    (h : G.sheaf.ht (0, φ) (G.Ψ a Y) ≤ G.sheaf.ht (0, φ) (G.Φ Y' ⊔ G.Ψ a Y) + G.sheaf.ht (0, φ) (G.Ψ a Y')) :
    G.sheaf.ht (v, φ) (G.Φ Y' ⊔ G.Ψ a Y) = G.sheaf.ht (v, φ) (G.Ψ a Y) - G.sheaf.ht (v, φ) (G.Ψ a Y') := by
  have le : a ≤ A := by linarith [s.le']
  have z {Y : K.Sub ι} (s : W.Safe x A a m Y) : W.h0 x Y ⊤ (a - A) = 0 := W.h0_eq_zero (W.isBundleQuotientAlong_top s.fin) s.h0 (by linarith)
  have y φ := G.fin_Ψ φ s.fin f le (z s)
  have y' φ := G.fin_Ψ φ s'.fin n.1 le (z s')
  have sum φ := Class.sup _ (G.fin_Φ φ n.1) (y φ)
  have e := G.Ψ_eq s'.fin le (z s')
  have mono : G.Ψ a Y' ≤ G.Ψ a Y := inf_le_inf_right _ (G.Γ.mono l)
  have gain φ := G.sheaf.ht_sup_add_inf (G.fin_Φ φ n.1) (y φ)
  rw [show G.Φ Y' ⊓ G.Ψ a Y = G.Ψ a Y' from le_antisymm (e ▸ inf_le_inf_left _ G.Ψ_le_T) (le_inf G.Ψ_le_Φ mono)] at gain
  simp only [G.sheaf.ht_of_neutral (G.neutral_Φ _ n)] at gain
  have untwisted := G.sheaf.ht_inf_neutral (sum 0) (Class.pow _ (G.neutral_T v a))
  rw [sup_comm, sup_inf_assoc_of_le _ G.Ψ_le_T, ← e, sup_eq_left.2 mono, sup_comm] at untwisted
  have law {E : G.lin.Sub ι} (h : ∀ φ, G.sheaf.Fin (v, φ) E) :
      G.sheaf.ht (v, φ) E + G.sheaf.ht (v, -φ) E = 2 * G.sheaf.ht (v, 0) E + 2 * G.sheaf.ht (0, φ) E := by
    have pure : G.sheaf.Fin (0, φ) E := by simpa using G.sheaf.fin_add (h φ) (G.sheaf.fin_smul (-1) (h 0))
    simpa [G.sheaf.form_eq (h _), G.sheaf.form_eq pure] using (G.sheaf.form E).parallelogram (v, 0) (0, φ)
  linarith [law y, law y', law sum, gain φ, gain (-φ), G.sheaf.ht_nonneg (y' 0)]

end GaussianFoundations.Points.Construction.FlatSheaf.Untwisted
