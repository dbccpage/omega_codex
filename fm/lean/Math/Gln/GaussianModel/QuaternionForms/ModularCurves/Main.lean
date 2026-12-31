import Gln.GaussianModel.QuaternionForms.ModularCurves.CuspForms.Theorems
import Gln.GaussianModel.QuaternionForms.ModularCurves.Galois.TateModule
import Gln.GaussianModel.QuaternionForms.ModularCurves.Galois.Motive

namespace QuaternionForms.Modular
open Filter Finset

theorem hasSteinberg {p : ℕ} (hp : p.Prime) : QuaternionForms.Cone.HasSteinberg p := by
  obtain ⟨a, N, w, d, n, small, φ, m, nz, eig⟩ := exists_eigenclass hp
  have : NeZero N := ⟨w.pos.ne'⟩
  obtain ⟨r, ⟨B⟩⟩ := exists_frame N
  obtain ⟨ρ, c, h⟩ := B.exists_representation 2
  choose C b using fun i => hecke_bound (φ := (B.coord · i)) ⟨fun γ δ => congrFun (B.coord_mul γ δ) i, congrFun B.coord_shift i⟩ (B.loop i)
  let i := (PadicInt.Coe.ringHom (p := 2)).mapMatrix (m := Fin r)
  refine ⟨a, N, w, d, n, small, 2, inferInstance, exists_motive (ρ := i.toMonoidHom.comp ρ) (c.matrix_map continuous_subtype_val) (x := φ ∘ B.loop) (C := 11)
    (fun z => nz (funext fun γ => (B.eq_sum m γ).trans (sum_eq_zero fun i _ => mul_eq_zero_of_right _ (congrFun z i)))) ?_⟩
  filter_upwards [eventually_gt_atTop (6 * (2 * N)), tendsto_natCast_atTop_atTop.eventually_ge_atTop (∑ i, C i)] with q l big hq
  have nd := Nat.not_dvd_of_pos_of_lt w.pos (show N < q by omega)
  replace h (g) := h q g hq (Nat.not_dvd_of_pos_of_lt (NeZero.pos _) l)
  obtain ⟨t, ht⟩ := exists_isHecke hq nd
  refine ⟨fun g k => by rw [MonoidHom.comp_apply, (h g).1 k, map_one], B.hecke t, ?_, funext fun k => ?_, fun g k => ?_⟩
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => b i q t hq ht).trans ?_)
    grw [← sum_mul, big, ← pow_succ']
  · refine Eq.trans ?_ (eig q t hq nd ht (B.loop k))
    rw [sum_congr rfl fun i _ => B.eq_sum m (t _ i), sum_comm]
    simp only [Matrix.mulVec, dotProduct, Frame.hecke, Matrix.map_apply, Matrix.of_apply, Int.cast_sum, sum_mul, Function.comp]
  · have := congrArg i ((h g).2 k t ht)
    rwa [map_add, map_mul, map_mul, map_natCast, show i ((B.hecke t).map (↑)) = (B.hecke t).map (↑) by ext; simp [i]] at this

end QuaternionForms.Modular
