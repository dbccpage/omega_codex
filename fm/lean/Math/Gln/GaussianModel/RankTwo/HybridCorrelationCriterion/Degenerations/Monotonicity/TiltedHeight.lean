import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Monotonicity.Hull
import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.LoadTests
import Gln.GaussianModel.RankTwo.BaseChange.Slopes.HullsDetermineHeights

namespace RankTwoForms.Hybrid.Deg
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Algebraicity₂.Gauss
variable {A C C' : Ground} {f : A.Hom C} {f' : A.Hom C'} {R : Set Site} (δ : Deg f.emb f'.emb R) {Y : (Fun C.k).Sub Unit} {x : ℝ}

theorem surf_tiltHt_le_of_subsheaf (r : On Rᶜ Y) (s : C.S.V.Subsheaf Y) (p : 0 < x) (i) :
    tiltHt x ((C'.S.V.height i).emb (δ.upow _ Y)) ≤ tiltHt x ((C.S.V.height i).emb Y) ∧ C'.S.V.field (δ.upow _ Y) := by
  have rank := (δ.upow _).rk_eq r
  obtain ⟨y, _, o, rfl⟩ := exists_ultralimit_on r
  obtain ⟨S, c, oy⟩ := HasLim.exists_on y
  rw [δ.degenerationUltrapower_ultralimit _ o] at rank ⊢
  have base : δ.Rises (.id _) (.id _) f.emb f'.emb := fun _ _ _ _ y z => δ.base z ▸ δ.le_rk_inf y (f.emb.on z)
  have h : Algebraicity₂.Gauss.Rises 0 f f' y fun n => δ (y n) :=
    ⟨s, f'.change.field_eq ▸ A.S.fieldOver_spec _ δ.countable δ.on δ.base o (f.change.field_eq ▸ s.1), by simp [rank], _, c.union δ.countable, _, univ_mem,
      fun _ _ n _ _ Z _ _ _ a z => by simpa using base.excess_pi_le (Z := Z) (fun j => o (n j)) (fun _ => oy _) a (by sites)⟩
  have t {C : Ground} (f : A.Hom C) {Y} (y : C.S.V.field Y) :
      Tendsto (fun b => stable f 1 (Function.update (fun _ => b) i x) ((x + x) * b) Y / b - x * (1 - rk Y)) atTop (𝓝 (tiltHt x ((C.S.V.height i).emb Y))) := by
    convert C.S.tendsto_hull i y p p.le using 2
    · simp only [stable, lift, Fun.sys, Sys.map_one, one_mul]; ring
    · simp only [tiltHt, dist_eq_excess_add_excess, mul_add, add_assoc]
  refine ⟨le_of_tendsto_of_tendsto (t f' h.field) (t f s.1) ?_, h.field⟩
  filter_upwards [eventually_gt_atTop 0] with b b0
  rw [rank]; gcongr
  simpa using h.stable_le (a := Function.update (fun _ => b) i x) (Λ := (x + x) * b) le_rfl .one (fun j => by rw [Function.update_apply]; positivity) (by positivity)

theorem surf_tiltHt_le (r : On Rᶜ Y) (y : C.S.V.field Y) (y' : C'.S.V.field (δ.upow _ Y)) (p : 0 < x) (i) :
    tiltHt x ((C'.S.V.height i).emb (δ.upow _ Y)) ≤ tiltHt x ((C.S.V.height i).emb Y) :=
  Degree.le_of_small (fun ε => tiltHt x ((C.S.V.height i).emb Y) + 2 * x * ε) fun ε e => by
    obtain ⟨X, s, d⟩ := Metric.mem_closure_iff.1 (C.S.dense y) ε e
    obtain ⟨g, fix, o⟩ := exists_perm_off δ.countable r X
    rw [← (perm g).dist_eq, fix] at d
    replace s := (Surf.subsheaf_perm g).2 s
    obtain ⟨h, s'⟩ := δ.surf_tiltHt_le_of_subsheaf o s p i
    have a := tiltHt_le_add p.le ((C'.S.V.height i).emb (δ.upow _ Y)) ((C'.S.V.height i).emb (δ.upow _ (perm g X)))
    have b := tiltHt_le_add p.le ((C.S.V.height i).emb (perm g X)) ((C.S.V.height i).emb Y)
    rw [PartialRankEmbedding.dist_eq _ y' s'] at a; rw [PartialRankEmbedding.dist_eq _ s.1 y, dist_comm] at b
    linear_combination a + b + h + x * (δ.upow _).dist_le r o + 2 * x * d.le

end RankTwoForms.Hybrid.Deg
