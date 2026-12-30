import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Representation.EigenvectorPairings
import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Representation.ContinuousAction
import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Ultrapower.TrueClasses

noncomputable section

namespace SteinbergRankThree.Descent.Representation
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hodge Hodge.Variety Finsupp

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] [IsRich K] {W : Weil Z} {σ : Action Z K} (𝓜 : Model W σ) {f : SteinbergForm}

theorem turn_ofGt (g : Gt) : turn 𝓜.classes (ofGt W g) = 𝓜.base.act g :=
  (show turn 𝓜.classes _ = 𝓜.classes.act (ofGt W g) by rw [turn, show (ofGt W g).1.1 = 1 from rfl, Z.exp_one, inv_one, one_smul]).trans
    (Hom.cl_congr fun A _ => 𝓜.act_translate (g := g) rfl A)

theorem isTrue_turn {y} (t : 𝓜.base.IsTrue y) (φ) : 𝓜.base.IsTrue (turn 𝓜.classes φ y) := by
  have k {ξ} (n : Nef ξ) : Nef (turn 𝓜.classes φ ξ) := ((𝓜.toMap φ).towerHom.nef n).smul (inv_pos.2 (Z.exp_pos _)).le
  have e : turn 𝓜.classes φ 𝓜.v.H = 𝓜.v.H := turn_H ..
  exact ⟨(H_dot_turn 𝓜.classes φ y).trans t.prim, t.nef.imp fun c h => ⟨by simpa only [map_add, map_smul, e] using k h.1, by simpa only [map_sub, map_smul, e] using k h.2⟩⟩

def space : Submodule ℝ (Prim 𝓜.classes.H) := (𝓜.base.trueClasses.comap (Prim.val (h := 𝓜.classes.H)).toLinearMap).topologicalClosure

instance : CompleteSpace (space 𝓜) := Submodule.topologicalClosure.completeSpace _

def action : W.pairs →* space 𝓜 →ₗᵢ[ℝ] space 𝓜 where
  toFun φ := ⟨(rep 𝓜.classes φ).toLinearMap.restrict fun _ m => map_mem_closure (rep _ φ).continuous m fun y t =>
    (congrArg 𝓜.base.IsTrue (val_rep _ φ y)).mpr (isTrue_turn 𝓜 t _), fun y => (rep _ φ).norm_map y.1⟩
  map_one' := LinearIsometry.ext fun y => Subtype.ext congr($(map_one (rep 𝓜.classes)) y.1)
  map_mul' φ ψ := LinearIsometry.ext fun y => Subtype.ext congr($(map_mul (rep 𝓜.classes) φ ψ) y.1)

theorem val_action (φ y) : Prim.val (action 𝓜 φ y).1 = turn 𝓜.classes φ⁻¹ (Prim.val y.1) := val_rep ..

theorem continuous_action (y) : Continuous (action 𝓜 · y) := by
  refine Continuous.subtype_mk (f := (rep 𝓜.classes · y.1)) (continuous_of_uniform_approx_of_continuous fun u m => ?_) _
  obtain ⟨ε, e, l⟩ := Metric.mem_uniformity_dist.1 m
  obtain ⟨x, ⟨-, c, a, b⟩, d⟩ := Metric.mem_closure_iff.1 y.2 ε e
  exact ⟨_, continuous_rep 𝓜.classes a b, fun φ => l (by rwa [LinearIsometry.dist_map])⟩

variable {𝓜} in
def Family.algebraic (F : Family (action 𝓜) f) : Frobenius.Algebraic 𝓜.classes f where
  d := F.d
  pos := F.pos
  τ := F.τ
  Y h := (Prim.val (h := 𝓜.classes.H)).toLinearMap ∘ₗ (space 𝓜).subtype ∘ₗ F.Y h
  faithful u z := F.faithful u fun h c => Subtype.ext ((map_eq_zero_iff _ Prim.val_injective).1 (z h c))
  bounded h u := ⟨Prim.dot_val _, closure_closure.le
    (map_mem_closure (f := Prim.val (h := 𝓜.classes.H)) (x := (F.Y h u).1) (map_continuous _) (F.Y h u).2 fun _ t => Base.IsTrue.bounded (A := 𝓜.base) t)⟩
  act φ z h u e := by
    have := congr(Prim.val ($(F.act φ z h u e)).1)
    rwa [val_action, inv_inv, turn_apply, inv_smul_eq_iff₀ (Z.exp_pos _).ne', e] at this
  relation c h u z := by simp only [LinearMap.comp_apply, ← map_sum, F.relation c h u z, map_zero]

end SteinbergRankThree.Descent.Representation
