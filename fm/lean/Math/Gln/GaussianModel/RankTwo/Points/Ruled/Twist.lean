import Gln.GaussianModel.RankTwo.Points.Ruled.Defs
import Gln.GaussianModel.RankTwo.Points.Values.Symmetry

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Filter ValuedField
variable {Ω K : Lin} [Tensor Ω] {S : GenericSurface Ω} {R : Sys Ω} {d : Fin 2 → ℝ} {u v : Member} {i : Fin 2} {r : ℝ}

theorem ScaledDeg.act (h : ScaledDeg S R d) (v : Member) : ScaledDeg S ((S.act v).sysMap R) fun i => d i * v.scale i :=
  ⟨S.over_act.2 h.isOver, fun u i Λ l => by simpa [mul_assoc] using h.tilt (v * u) i Λ l⟩

theorem Ruled.tilt_mirror (R : Sys Ω) (i Λ) : (S.height i).tilt (S.mirror.sysMap R) Λ = (S.height i.rev).tilt R Λ := by
  obtain ⟨N, A, rfl⟩ := R.exists_rep
  rw [SitedFieldEmbedding.sysMap_sys, Height.tilt_sys _ trivial trivial, Height.tilt_sys _ trivial trivial]
  fin_cases i <;> simp [S.height_zero, S.height_one, S.mirror_mirror] <;> rfl

theorem ScaledDeg.mirror (h : ScaledDeg S R d) : ScaledDeg S (S.mirror.sysMap R) fun i => d i.rev :=
  ⟨S.over_mirror.2 h.isOver, fun u i Λ l => by
    have := h.tilt u.mirror i.rev Λ l
    rw [← Ruled.tilt_mirror, S.mirror_act_sys] at this; simpa using this⟩

theorem Ruled.skew_mul (h : r * v.scale i.rev / v.scale i * u.scale i.rev ≤ u.scale i) : r * (u * v).scale i.rev ≤ (u * v).scale i := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (v.pos i)] at h; simp only [Member.mul_scale]; linarith

variable [Complete Ω] [Tensor K] [ValuedField K] {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f} {w : Weight Q.P}

theorem Sample.Ruled.act (h : Q.Ruled w) (g : Q.IsGeneric w) (e : v.g = 1) : (Q.twist (.act S v)).Ruled w := fun i m p =>
  (h i m p).mono fun _ ⟨R, d, s, l, _, h⟩ => ⟨R, d, s, l, _, fun u a b => (h (u * v) (by simp [a, e]) (Ruled.skew_mul b)).imp fun _ h =>
    ⟨(g.isLattice_twist _ (s.act u).isOver).2 (by simpa using h.1), h.2⟩⟩

theorem Sample.Ruled.mirror (h : Q.Ruled w) (g : Q.IsGeneric w) : (Q.twist (.mirror S)).Ruled w := fun i m p =>
  (h i.rev m p).mono fun _ ⟨R, d, s, l, r, h⟩ => ⟨_, _, s.mirror, l, r, fun u a b => (h u.mirror a (by simpa using b)).imp fun _ h =>
    ⟨(g.isLattice_twist _ (s.mirror.act u).isOver).2 (by simpa [S.mirror_act_sys] using h.1), by rw [SitedFieldEmbedding.rank_sysMap]; exact h.2⟩⟩

end RankTwoForms.Points
