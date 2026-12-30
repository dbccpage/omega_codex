import Gln.GaussianModel.SteinbergForms.Crossing.Main
import Gln.GaussianModel.SteinbergForms.Automorphic.Consequences
import Gln.GaussianModel.LanglandsGroup.Models.GL3

namespace SteinbergForms
open GaussianFoundations

theorem geometry : Analysis.Geometry := by
  intro n F D _ _ _ _ f h
  revert f
  refine h.induction fun st ramanujan L _ _ equipped => ?_
  obtain ⟨_⟩ := SteinbergRankThree.Isogeny.Tate.nonempty
  obtain ⟨O, inherits, fin, -⟩ := equipped.exists_isogeny SteinbergRankThree.Isogeny.Tate.parameter_eq
  obtain ⟨φ, form, ne⟩ := Crossing.exists_form _ st
  exact inherits.reaches (LanglandsGroupTheory.reaches_self (form.coefficientIn ne (Filter.Eventually.mono ramanujan fun _ h => (norm_sum_le ..).trans (by simp [h])) fin))

theorem claims : Statement.Claims := Analysis.claims geometry

theorem virtualCovers : Statement.VirtualCovers := Analysis.virtualCovers geometry

end SteinbergForms
