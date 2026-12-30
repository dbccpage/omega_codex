import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Twist
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Saturation
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.GridParts
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.TwistBounds
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Restriction.Main

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Master.Realises
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] {W : Stages c U I} {M : Master W} {𝒰 : Ultrafilter I} {N : Submodule ℝ c.spectrum.N} [IsProbeSpace N]
  {A : ℝ} {k : Type} [Field k] [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k] {K : Lin} [Ranked K] [Module k K.M] [Linear k K] {F : FlatSheaf k U K}
  {Λ : W.Limit 𝒰 k K} {G : F.Untwisted M.x N A} {B : ℝ≥0∞}

@[reducible] def sections (R : M.Realises Λ G.toValues A) (g : Λ.Gives F) (flat : W.IsFlat 𝒰 B) (rounds : W.Rounds 𝒰 M.round) : F.Sections M.x N A where
  toUntwisted := G
  cut := R.cut g flat rounds
  ht_twist := R.ht_twist g flat rounds
  ht_sup_twist {_ _ _ Y _ a _ φ} room s' s l n f := G.ht_sup_of_pure room.nonneg s' s l n f <| le_of_mul_le_mul_left (by
    obtain ⟨u, -, h⟩ := room.1
    rw [R.ht_twist g flat rounds room s (F.fin_zero Y), Prod.mk_zero_zero, FlatSheaf.ht_zero]
    have e := R.ht_twist g flat rounds room s' (F.fin_zero _)
    rw [Prod.mk_zero_zero, FlatSheaf.ht_zero] at e
    simp only [map_zero, mul_zero, sub_zero, zero_add] at e ⊢
    rw [mul_add, e]
    rcases class_zero_or_mass_pos (h true).1 (h true).2.1 with z | p
    · obtain rfl : φ = 0 := by simpa using z
      simp [Prod.mk_zero_zero]
    · linarith [R.le_ht_twist g flat rounds (by linarith [(h true).2.2.1]) s' s l φ]) G.pos
  h1_twist := R.h1_twist g (M.degree_first G.pos.le)
  h0_twist room s' s l n := R.h0_twist g (M.degree_first G.pos.le) room s' s l n.1

end GaussianFoundations.Points.Construction.Flat.Master.Realises
