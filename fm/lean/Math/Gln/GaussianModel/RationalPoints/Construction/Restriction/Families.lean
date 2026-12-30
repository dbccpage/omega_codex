import Gln.GaussianModel.RationalPoints.Construction.Restriction.SheafHypotheses
import Gln.GaussianModel.RationalPoints.Construction.Peeling.TwoSidedInequality
import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.Family.EnsembleMembers

namespace GaussianFoundations.Points.Construction
variable {k : Type} [Field k] [Ground k] [Uncountable k] [CharZero k] {L : Lin} [World L] [Module k L.M] [Scalars k L] [Sheaves L] [Places L] {Z : Flow}
  {c : Curve L Z} [c.Equipped k] [c.Spectral] [c.spectrum.Growth] {e : c.spectrum.N}

namespace GaussianMixingBounds.Sheaf
variable (S : Sheaf k e)

omit [CharZero k] in
theorem exists_le_chi (v) : ∃ f : Form (S.I → e.ideal), ∀ x, f x ≤ S.chi (.inl x) v := by
  suffices ∀ a, ∃ f : Form (S.I → e.ideal), ∀ x, f x ≤ (Plane.dirs e S.I).ch (.inl x) v (S.form a) + S.error a (.inl x) v by
    choose f h using this
    exact ⟨∑ a, S.R.weight a • f a, fun x => (Form.sum_apply ..).trans_le (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a x) (S.rk_H a ▸ rk_nonneg _))⟩
  intro a
  obtain v | t := v
  · refine ⟨(S.form a).1.ch v + -((20 : ℝ) • ∑ F ∈ S.vars.axes, S.bondSize a F v • S.bondSize a F), fun x => add_le_add (by simp [Form.auxForm_comm _ x]) ?_⟩
    refine le_trans ?_ (abs_le.1 (WeightedConfiguration.Bond.abs_error_le _ (S.R.closed a) _ _)).1
    simp [mul_comm]
  · exact ⟨(S.form a).2.1 t • (S.form a).1, by simp [error, mul_comm]⟩

theorem exists_probed (r : S.sheaf.Roch S.chi) :
    ∃ A : Cut.Probed (S.I → e.ideal) S.sheaf.data S.chi, A.dir = Sum.inl ∧ ∀ a b x, A.law a b x = S.vars.famSlopes (S.probe x) a.1 b.1 :=
  ⟨r.setting.probed (law := fun a b x => S.vars.famSlopes (S.probe x) a.1 b.1) (fun _ _ f f' l x => Vars.slopes_general (f.probe x).fin (f'.probe x).fin l)
    S.exists_le_chi, rfl, fun _ _ _ => rfl⟩

end GaussianMixingBounds.Sheaf
end GaussianFoundations.Points.Construction
