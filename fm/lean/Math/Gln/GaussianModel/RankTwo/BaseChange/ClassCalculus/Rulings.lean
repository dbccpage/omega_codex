import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.SubsheafClassRules
import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.HeightConvergence

noncomputable section
namespace RankTwoForms.Surf
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {k : Lin} [Tensor k] [Complete k] (S : Surf k)

theorem nef_rulings {a : Fin 2 → ℝ} (p : 0 ≤ a) : Nef ((a, 0) : S.SystemClass₂) := by
  have key {a : Fin 2 → ℝ} (p : 0 ≤ a) (z : a 0 * a 1 = 0) : Nef ((a, 0) : S.SystemClass₂) := by
    obtain ⟨X, b⟩ := S.V.family.exists_box p
    have x := b.even.rational
    obtain ⟨B, -, s, -, l⟩ := Varieties.Sheaf.exists_terms (ρ := fun n => (X n).rank) (x.over.mono fun n o => ⟨o.source, o.kernel, o.pos, le_rfl⟩)
      (fun i Λ l => ⟨x.over.tilt_le_of_nat (x.tilt_le i) l, x.over.tendsto_tilt i l⟩) x.tendsto_deg
    have m n := (nef_poles (S := S) (B n)).smul (inv_nonneg.2 (X n).rank_nonneg)
    rw [b.even.deg_eq] at l
    have t i : Tendsto (fun n => ((X n).rank⁻¹ • S.poles (B n)).1 i) S.V.family.𝒰 (𝓝 (a i)) := (l i).congr fun n => by
      rw [Prod.smul_fst, Pi.smul_apply, poles_fst (S := S) (Y := B n) (s n), smul_eq_mul, inv_mul_eq_div]; exact div_one _
    refine .of_tendsto ((Prod.tendsto_iff ..).2 ⟨tendsto_pi_nhds.2 t, squeeze_zero_norm (fun n => Real.le_sqrt_of_sq_le (m n).norm_snd_sq_le) ?_⟩) (.of_forall m)
    simpa only [z, Real.sqrt_zero] using ((t 0).mul (t 1)).sqrt
  convert (key (a := Pi.single 0 (a 0)) (by simpa using p 0) (by simp)).add (key (a := Pi.single 1 (a 1)) (by simpa using p 1) (by simp)) using 1
  simp [funext_iff]

end RankTwoForms.Surf
