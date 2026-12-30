import Gln.GaussianModel.FormsAsCovers.NearClass.CrossingNumbers.DegreeFormula
import Gln.GaussianModel.FormsAsCovers.NearClass.StrictTransform

namespace FormsAsCovers.Near.Cross
open Filter Tests Tests.Space Tests.Sheaves
open MvPolynomial (X)
variable {P : Type} {Y : Space P} {U W z Ω : P → ℝ}

theorem restricts_todd_of_cone_eq {T : Sheaves P} {F : T.Formal Ω} {O} (on : T.LiesOn z O) (e : F.cone z = T.cone W O) :
    Restricts F z W (T.todd W) (T.todd z) O := ⟨on, fun _ _ _ => by rw [Formal.res_apply, res_apply, e, act_comm]⟩

theorem restricts_strict (dU : U ∈ Y.Div) (dW : W ∈ Y.Div) (dz : z ∈ Y.Div) (nU : 0 ≤ U) (nW : 0 ≤ W) (flat : X U ∈ Y.null U) (band : X W ∈ Y.null W)
    {N : ℝ} (pos : 0 ≤ N) : ∀ᶠ T in Y.rich, ∀ (F : T.Formal Ω) O, T.LiesOn z O → F.cone z = T.cone (N • (W - U ⊓ W)) O →
      Restricts F z W (T.log (U ⊓ W)) (N • (T.log U * T.todd z)) O := by
  have d : U ⊓ W ∈ Y.Div := by divisor
  have a : X U ∈ Y.null (U ⊓ W) := null_inf flat
  have b : X U - X (U ⊓ W) ∈ Y.null (W - U ⊓ W) := Ideal.Quotient.eq.1 (cls_congr (Y := Y) (v := U ⊓ W) fun p h => by simp at h ⊢; linarith)
  have sq : X (N • (W - U ⊓ W)) * X (N • (W - U ⊓ W)) ∈ Y.null (U ⊓ W) := by
    refine X_mul_mem (cls_eq_zero.1 ?_)
    rw [cls_smul N, cls_sub, cls_eq_zero.2 (null_mono band fun p _ => by simp), cls_congr (v := U) fun p h => ?_, cls_eq_zero.2 (null_inf a), sub_self, mul_zero]
    exact min_eq_left (not_lt.1 fun l => by simp [l.le] at h)
  filter_upwards [eventually_div dU, eventually_div dW, eventually_div d, eventually_null (null_inf a) (inf_div d dz), eventually_null (null_inf sq) (inf_div d dz),
    eventually_null (null_inf b) (inf_div (sub_mem dW d) dz), eventually_inf dW dz, eventually_inf d dz, eventually_inf (sub_mem dW d) dz]
    with T dU dW d a sq b iW iD iS F O on e
  refine ⟨on, fun c t h => ?_⟩
  have q := T.thick_liesOn z
  have qW := T.thick_liesOn (W ⊓ z)
  have qD := T.thick_liesOn (U ⊓ W ⊓ z)
  obtain ⟨c, h⟩ := qW.exists_act h (T.todd z)
  simp only [Formal.res_apply, e, act_comm (T.todd z), map_smul, map_mul, LinearMap.smul_apply, Module.End.mul_apply, Pi.smul_apply, smul_eq_mul, ← op_X]
  rw [op_X, act_comm, ← op_X]
  generalize T.act (T.todd z) t = t at h
  have eU : T.Eff U := ⟨dU, nU⟩
  have eD : T.Eff (U ⊓ W) := ⟨d, le_inf nU nW⟩
  have eS : T.Eff (W - U ⊓ W) := ⟨sub_mem dW d, sub_nonneg.2 inf_le_right⟩
  have eN : T.Eff (N • (W - U ⊓ W)) := ⟨T.Div.smul_mem N eS.1, smul_nonneg pos eS.2⟩
  have lD M (l : T.LiesOn (U ⊓ W ⊓ z) M) : T.LiesOn (W ⊓ z) M := l.mono fun _ _ => min_le_min_right _ (min_le_right ..)
  have lS M (l : T.LiesOn ((W - U ⊓ W) ⊓ z) M) : T.LiesOn (W ⊓ z) M := l.mono fun p _ => min_le_min_right _ (sub_le_self _ (eD.2 p))
  have add := q.res_add eS eD (t := T.op (X U) t) ((qW.additive_op h.additive _).mono fun M m => iW M (by simpa using m.2) m.1) on
  rw [sub_add_cancel, q.res_congr eD (s := 0) (fun M x y => a (h.mono lD) (iD M y x)) on, q.res_congr eS (s := T.res (U ⊓ W) t) (fun M x y => by
    rw [qW.res_eq_op eD h.additive (lS M (iS M y x))]; simpa [sub_eq_zero] using b (h.mono lS) (iS M y x)) on, map_zero, Pi.zero_apply, add_zero] at add
  obtain ⟨_, s⟩ := qD.exists_act (h.mono lD) (T.todd (U ⊓ W))
  have m := iD _ (liesOn_cone eD O) (q.cone eD on)
  rw [add, ← qW.res_eq_op eD h.additive (lS _ (iS _ (liesOn_cone eN O).of_smul (q.cone eN on))), res_comm eS eD, res_apply, T.cone_comm eD eN,
    cone_eq_op qD eN (by rwa [pow_two]) s m, qD.op_X_smul s m eS.1, ← qD.res_eq_op eS s.additive m, res_act eS]
  rfl

end FormsAsCovers.Near.Cross
