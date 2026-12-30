import Gln.GaussianModel.RankTwo.GenericSurface.FunctionField.ProductHull
import Gln.GaussianModel.RankTwo.GenericSurface.FunctionField.FarLineHeight
import Gln.GaussianModel.RankTwo.GenericSurface.FunctionField.FixedPointSequence
import Gln.GaussianModel.RankTwo.GenericSurface.FunctionField.Rescale

noncomputable section
namespace RankTwoForms.Generic
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Y : Coordinate W} {Ω : Lin} [Tensor Ω] {S : Members Ω} (R : S.Realises Y)

def toModel : Model Y.toRules Ω := { R with
  letter := S.letter
  on := R.sites_eq ▸ fun | (none, m) => S.on_member m | (some g, m) => S.on_value g.g m }

theorem degree_pos (h : Y.HasDegree) {d} (deg : R.HasDegree S.coord d) : 0 < d := by
  obtain ⟨c, pos, h⟩ := h 1
  obtain ⟨e, v⟩ := Expr.exists_gen R.base.toClass (fun _ : Equiv.Perm Site × Letter => Unit) (1, none, 1)
  obtain ⟨t, deg, one⟩ := ((deg _ (half_pos pos)).and (eventually_ge_atTop 1)).exists
  obtain ⟨l, deg, h, p, q⟩ := ((deg e 1).and ((((tendsto_comap_iff (f := fun l : Leg × Leg => l.1 / l.2)).2
    (by simpa only [Function.comp_def, Leg.coe_div] using! GenericLegs.far_iff.1 tendsto_id)).eventually h).and GenericLegs.far_pos)).exists
  obtain ⟨ζ, deg, h, z⟩ := (deg.and ((h l.2).and (eventually_gt_atTop 1))).exists
  have u : 0 < l.1 * Real.log ζ := mul_pos p (Real.log_pos (mod_cast z))
  have le : c ≤ tiltHt (t * (l.1 * Real.log ζ)) (Y.val (onLine 1 l ζ)) / (l.1 * Real.log ζ) := (le_div_iff₀ u).2 <| le_tiltHt fun B b => by
    grw [← one]
    simp only [Leg.coe_div, div_mul_cancel, div_mul_cancel₀ _ q.ne'] at h
    obtain k | k := le_total (dist B (Y.val (onLine 1 l ζ))) c
    · exact le_add_of_le_of_nonneg (mul_assoc c .. ▸ h B b k) (by positivity)
    · nlinarith [Degrees.ht_nonneg b]
  simp only [Members.Realises.eval, Members.Realises.generic, v, allCopies, perm_one, Members.letter, Rules.letter, Letter.problem, Option.elim, problem_one,
    S.member_one, dist_self, abs_le] at deg
  linarith [deg.2]

theorem exists_presurface (h : Y.HasLimits) (late : IsUniformlyEventual Y.toRules) (E : Y.HasEntropy)
    (deg : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, S.Formula X → ∃ d, R.HasDegree X d) (half : R.HasDegree S.coord (1 / 2)) :
    ∃ T : Presurface Ω, Nonempty (T.Realises Y) := by
  obtain ⟨g, small, t⟩ := (toModel R).exists_points h late
  replace t : TendsToType atTop (fun _ => .refl S.const) (fun n => S.value (g n)) S.member := fun _ _ p m K k => t p m K (R.const_eq.le k)
  obtain ⟨H, tilt⟩ := exists_line R fun | (none, m) => deg (S.formula_member m) | (some g, m) => deg (S.formula_const (S.const_value g.g m))
  have act {ι : Type} [Finite ι] {X : Ω.Sub ι} {d} (h : R.HasDegree X d) (m : Member) : Bdl (H.emb (S.act m X)) ∧ ht (H.emb (S.act m X)) = m.scale 0 * d := by
    refine ht_of_tilts (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε pos => ?_)
    filter_upwards [(tendsto_id.atTop_div_const (m.pos 0)).eventually (tilt h _ (div_pos pos (m.pos 0)))] with t h
    simpa [(m.pos 0).ne', mul_div_cancel₀, Real.dist_eq] using h m
  have one {ι : Type} [Finite ι] {X : Ω.Sub ι} {d} (h : R.HasDegree X d) : Bdl (H.emb X) ∧ ht (H.emb X) = d := by simpa using act h 1
  replace deg {ι : Type} [Finite ι] {X : Ω.Sub ι} (f : S.Formula X) : R.HasDegree X (ht (H.emb X)) := (deg f).elim fun _ h => (one h).2 ▸ h
  refine ⟨{
    toMembers := S
    generate := top_unique (R.generate.ge.trans (SubField.adjoin_le.2 ⟨R.base_le.trans (S.const.le_adjoin _),
      fun | (none, m) => S.const.adjoin_self S.member m | (some g, m) => SubField.adjoin_const (S.const_value g.g m)⟩))
    holder := ⟨Y.C, fun m => by simpa [toModel, Members.letter] using (toModel R).dist_letter fun _ _ => near_letter none m 1⟩
    generic := g
    tendsto := t
    line := H
    bdl f := (one (deg f)).1
    ht_coord := (one half).2
    ht_act m _ f := (act (deg f) m).2
    le_tilt f ε pos := ((eventually_gt_atTop 0).and (tilt (deg f) ε pos)).exists.imp fun _ h => ⟨h.1, fun m => by linarith [(abs_le.1 (h.2 m)).1]⟩
    entropy := hull_le R h E small t }, ⟨R, fun m ε pos => ?_, deg⟩⟩
  exact (small m ε pos).mono fun _ => (tendsto_ex h ..).eventually_le_const

end RankTwoForms.Generic
