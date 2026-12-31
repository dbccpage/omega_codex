import Gln.GaussianModel.RankTwo.BaseChange.Slopes.HeightCompatibility

open GaussianFoundations GaussianFoundations.Galois Maass Maass.Norms RankTwoForms.Slopes Filter Topology

theorem Maass.Variety.tendsto_hull {Ω : Lin} [Tensor Ω] [Complete Ω] (V : Variety Ω (Fin 2)) (i : Fin 2) {Y : Ω.Sub Unit} {x x' : ℝ} (y : V.field Y)
    (p : 0 < x) (p' : 0 ≤ x') : Tendsto (fun b => (1 - rk Y) * (V.hull (sys ⊤ Y) (Function.update (fun _ => b) i x) ((x + x') * b) / b - x)) atTop
      (𝓝 (skewHt x' x ((V.height i).emb Y))) := by
  obtain z | z := (rk_le_one Y).eq_or_lt
  · obtain rfl : Y = ⊤ := eq_of_le_of_rk_le le_top (by simp [z])
    simpa using (skewHt_nonneg p' p.le ⊤).antisymm (by simpa using skewHt_le (L := (V.height i).L) p' p.le (Class.top _) ⊤)
  refine Metric.tendsto_nhds.2 fun ε e => ?_
  filter_upwards [eventually_good V i p (Metric.tendsto_nhds.1 (count V i y p' p).1 _ (half_pos e)) y z (add_nonneg p.le p') (half_pos e)] with b ⟨P, a, c⟩
  simp only [Real.dist_eq, abs_lt] at a c ⊢
  constructor <;> linarith

namespace RankTwoForms.Surf
variable {k : Lin} [Tensor k] [Complete k] (S : Surf k) (i : Fin 2) {Y : (Fun k).Sub Unit} {x x' : ℝ}

theorem tendsto_hull (y : S.V.field Y) (p : 0 < x) (p' : 0 ≤ x') :
    Tendsto (fun b => (1 - rk Y) * (S.V.hull (sys ⊤ Y) (Function.update (fun _ => b) i x) ((x + x') * b) / b - x)) atTop
      (𝓝 (⨅ B : {B // Bdl B}, ht B.1 + x' * exc B.1 ((S.V.height i).emb Y) + x * exc ((S.V.height i).emb Y) B.1)) := S.V.tendsto_hull i y p p'

theorem exists_attains (y : S.V.field Y) (p : 0 < x) (p' : 0 ≤ x') : letI e := (S.V.height i).emb
    ∃ X, S.V.field X ∧ Bdl (e X) ∧ ∀ B, Bdl B → ht (e X) + x' * exc X Y + x * exc Y X ≤ ht B + x' * exc B (e Y) + x * exc (e Y) B :=
  (count S.V i y p' p).2.imp fun _ h => ⟨h.1, h.2.1, fun _ b => h.2.2.trans (skewHt_le p' p.le b _)⟩

end RankTwoForms.Surf
