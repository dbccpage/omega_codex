import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.LoweringClasses.IntersectionBound
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.LoweringClasses.ZariskiDecomposition

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Surf RankTwoForms.Hybrid Filter Topology

variable {K F : RankTwoForms.Ground} {e : K.Hom F} {D : F.S.Prim}

theorem Lowering.nef_neg (h : Lowering e (1, D)) (nef : Nef (1, D)) : Nef (1, -D) := nef_of_effective fun ξ eff => by
  refine le_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun t => t * dot ξ ξ) (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) ?_
  have l : Tendsto (fun t : ℝ => (1, 0) - t • ξ) (𝓝[>] 0) (𝓝 (1, 0)) := tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 fun i => (l.fst_nhds.apply_nhds i).eventually_const_le zero_lt_one,
    (l.dot l).eventually_const_le (u := 0) (by simp)] with t (p : 0 < t) d sq
  obtain ⟨β, n, le, big⟩ := zariski d sq
  grw [h.sq_le nef n (le.trans ((eff.smul p.le).congr (by simp))), le.dot nef] at big
  simp only [dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right, dot_rulings_left, dot_rulings_right,
    Prod.fst_sub, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul] at big
  rw [show dot (1, -D) ξ = 2 * (ξ.1 0 + ξ.1 1) - dot (1, D) ξ by simp [dot]; ring]
  exact le_of_mul_le_mul_left (by linarith) p

theorem Lowering.isTrue (h : Lowering e (1, D)) (nef : Nef (1, D)) : IsTrue D := ⟨1, nef, h.nef_neg nef⟩

end SteinbergRankThree.Descent
