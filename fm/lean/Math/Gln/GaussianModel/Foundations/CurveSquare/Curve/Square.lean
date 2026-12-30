import Gln.GaussianModel.Foundations.CurveSquare.Curve.DistantTranslates
import Gln.GaussianModel.Foundations.CurveSquare.Smoothing.SlopeAdditivityPrice
import Gln.GaussianModel.Foundations.CurveSquare.ThinBoxes.Main
import Gln.GaussianModel.Foundations.Slopes.Packing

noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Places Graphs Filter Topology MeasureTheory Rules
variable {L : Lin} [World L] {Z : Flow}

theorem Class.Ample.hasSteps {P Q : Class L} (a : Q.Ample) (n : Q ≤ Neutral) (l : Q ≤ P) (c : P.IsCopyClosedClass)
    (h : ∀ Y' Y : L.Sub Unit, P Y' → P Y → IsSubbundlePair Y' Y → ∀ a, P (step Y' Y a)) : P.HasSteps := fun ι _ Y' Y s y' y t => by
  obtain _ | _ := isEmpty_or_nonempty ι
  · convert y; ext x; simp [Subsingleton.elim x 0]
  obtain ⟨S, cS, o', o⟩ := Site.exists_large ((eventually_on Y').and (eventually_on Y))
  obtain ⟨Φ, p, q, oΦ⟩ := a.exists_packing ι cS
  have := P.unpack (l q) (h _ _ (P.pack (l q) y') (P.pack (l q) y) ⟨Bdl.pack (n q).1 s.1, Bdl.pack (n q).1 s.2, pack_mono s.3⟩ t)
  rw [p.step_pack (n q) s t, p.packs.unpack_pack] at this
  exact c.of_inf_pow (On.indep_compl (on_step s o' o t) oΦ).base p.base_ne_bot this

variable [Sheaves L] [Places L] [RegularDivisors L] (c : Curve L Z) [MovingDivisors c] [Graphs c] [GraphBoxes c]

namespace Curve

def regulars : AddSubmonoid (L.Place → ℝ) where
  carrier := {J | c.Regular J}
  zero_mem' := c.C.regularLaws.zero
  add_mem' := c.C.regularLaws.add

open Classical in
def square : Square L Z where
  Const := c.C.toClass
  Alg := c.Alg
  Reg := c.Reg
  const_neutral _ _ _ := c.C.neutral
  const_alg _ _ _ := c.alg_of_const
  alg_reg _ _ _ := c.reg_of_alg
  ample := c.C.ample
  copious_alg := Constants.ample_algebraic.1
  copious_reg := Constants.ample_regular.1
  reg_step y' y s := Constants.regular_step s y' y
  reg_le h := Class.stepClosure_le le_rfl c.closed_alg
    (c.C.ample.hasSteps (fun _ _ _ => c.C.neutral) (fun _ _ _ => c.alg_of_const) Constants.ample_algebraic.1 h)
  prices := (hasManyDisjointDivisors_sheaves c).prices
  reg_smoothing r := HasManyDisjointDivisors.smoothing (hasManyDisjointDivisors_sheaves c) Constants.ample_regular.1 (Class.hasSteps_stepClosure _) fun _ => Constants.exists_regular_subbundle_near c.bdl r
  tr := c.tr
  alg_tr := c.alg_tr
  tr_one _ := c.tr_one _
  tr_tr _ _ _ := c.tr_tr ..
  tr_const _ := c.tr_const
  tr_perm _ _ _ := c.tr_perm ..
  continuous_tr _ := c.continuous_tr _
  Point := {y : c.Point // y.Fine}
  generic := Filter.comap Subtype.val c.generic
  neBot := NeBot.comap_of_range_mem inferInstance (fine.mono fun y f => ⟨⟨y, f⟩, rfl⟩)
  dom y := y.1.Dom
  val y := y.1.emb
  eventually_dom a := (c.eventually_dom a).comap _
  dom_tr {y} _ u := y.1.dom_tr u
  const_val {y} _ _ := y.1.const _
  val_const h := .of_forall fun y => y.1.map_const h
  on_val _ o := .of_forall fun y => y.1.on o
  distant h := (Rules.distant c h).comap _
  Div := c.regulars
  degree := ⟨⟨fun J => ∫ v, J.1 v, by simp⟩, fun J J' => integral_add (Constants.Regular.integrable J.2) (Constants.Regular.integrable J'.2)⟩
  degree_nonneg J := integral_nonneg_of_ae (Constants.Regular.nonneg J.2)
  len J := excMod J.1
  graph y φ := if h : IsProfile φ then ⟨_, y.2.regular h⟩ else 0
  degree_graph y φ p := by simpa [p, mass] using y.2.integral_graph p.2.1
  graph_add y φ ψ p q := by simp [p, q, p.add q, y.1.graph_add]; rfl
  Bump ψ := ∃ t, c.S.t₁ < t ∧ t < c.S.γ ∧ ψ = c.S.bump t
  genus := 450 * c.S.C₀ ^ 2
  exists_bump p := (c.S.exists_bump (Metric.closedBall_mem_nhds 1 p)).elim fun t ⟨l, l', s⟩ =>
    ⟨_, ⟨t, l, l', rfl⟩, c.S.isProfile_bump l, c.S.continuous_bump l, GraphBoxes.adj_bump l, c.S.bump_one_pos l l', fun _ z => s (subset_tsupport _ z)⟩
  box := GraphBoxes.ℓ c
  isEven := GraphBoxes.isEven
  box_eq_zero := Rules.box_eq_zero c _

theorem square_graph (y : c.square.Point) {φ : Z → ℝ} (p : IsProfile φ) : Subtype.val (c.square.graph y φ) = (Subtype.val y).graph φ := by
  classical exact congrArg Subtype.val (dite_eq_left p)

end Curve
end GaussianFoundations
