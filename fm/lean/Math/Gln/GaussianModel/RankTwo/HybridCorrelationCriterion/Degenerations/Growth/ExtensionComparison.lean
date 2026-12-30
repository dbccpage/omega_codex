import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Growth.FixedSystems
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Growth.GeneralSubspace
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.NumericalClasses.Lemmas
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Existence.PaddingProducts

namespace RankTwoForms.Hybrid.Growth
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology
variable {P B B' : Multi} {n : ℕ} [NeZero n] {u : ℕ → ℕ} {Z : Sys (MultiSurfaceFunctions n P.k)}

theorem exists_big (P : Multi) (top : Tendsto u (hyperfilter ℕ) atTop) : ∃ Z, P.Fixed (n := n) Z ∧ 0 < (NS.mk (P.line u Z)).vol := by
  obtain ⟨_, ⟨Z, z, r, r0, rfl⟩, near⟩ := Metric.mem_closure_iff.1 (Multi.steady_H (A := P) (n := n) (u := 1) fun _ => one_pos) _ one_half_pos
  have le := (NS.le_norm _).trans (smul_le_smul_of_nonneg_right ((dist_eq_norm ..).ge.trans near.le) NS.H_nonneg)
  have p := (NS.nef_H.smul one_half_pos.le).vol_mono ((NS.nef_cls _).smul r0) (le_trans (le_of_eq (by module)) (sub_le_comm.1 le))
  rw [NS.vol_smul, NS.vol_smul, NS.vol_H] at p
  exact ⟨Z, z, (pos_of_mul_pos_right (p.trans_lt' (by positivity)) (pow_nonneg r0 _)).trans_eq
    ((vol_line z (.of_forall fun _ => le_rfl)).trans (vol_line z (top.eventually_ge_atTop 1)).symm)⟩

variable (top : Tendsto u (hyperfilter ℕ) atTop) {p : P.Hom B} {p' : P.Hom B'} {X : ℕ → Sys (MultiSurfaceFunctions n B.k)} {X' : ℕ → Sys (MultiSurfaceFunctions n B'.k)}
  (x : (B.scaled u n).Rational X) (x' : (B'.scaled u n).Rational X')
  (h : ∀ᶠ i in hyperfilter ℕ, ∀ M : Sys _, M.Over (P.var n).const (P.var n).field → ∀ Λ ≥ 0,
    (p'.sys M * X' i).hull (B'.var n).const Λ ≤ (p.sys M * X i).hull (B.var n).const Λ) (z : P.Fixed Z)
include x x' h z

theorem hull_le (t : ℕ) {Λ : ℝ} (l : 0 ≤ Λ) :
    (B'.scaled u n).hull ((fun i => p'.sys Z ^ u i) ^ t * X') Λ ≤ (B.scaled u n).hull ((fun i => p.sys Z ^ u i) ^ t * X) Λ := by
  refine le_of_tendsto_of_tendsto' (p'.tendsto_product (((rational_line (z.map p') u).pow t).mul x').over l)
    (p.tendsto_product (((rational_line (z.map p) u).pow t).mul x).over l) fun T => ?_
  have r : (P.scaled u n).Rational fun i => ∏ j : Fin n, (Fun.value P.k j).sysMap ((T j).sys i) :=
    Finset.prod_fn (M := fun _ : ℕ => Sys (MultiSurfaceFunctions n P.k)) _ _ ▸ Finset.prod_induction _ _ (fun _ _ => Rational.mul) .one fun j _ => (P.pull u j).rational (T j).rational
  have κ i : 0 < ∏ j, (T j).κ i := Finset.prod_pos fun j _ => (T j).κ_pos i
  have lim {B : Multi} (p : P.Hom B) {X} (x : (B.scaled u n).Rational X) :=
    (tendsto_hullIn (((p.arrow u n).rational r).mul (((rational_line (z.map p) u).pow t).mul x)).over κ l).mono_left (y := hyperfilter ℕ) le_rfl
  refine le_of_tendsto_of_tendsto (lim p' x') (lim p x) ?_
  filter_upwards [h, (r.mul ((rational_line z u).pow t)).over] with i h o
  refine div_le_div_of_nonneg_right ?_ (κ i).le
  simpa only [MultiSurfaceFunctions.prod, Pi.mul_apply, Pi.pow_apply, Multi.Hom.sys, map_mul, map_pow, mul_assoc] using! h _ o _ (mul_nonneg l (κ i).le)

include top

theorem slope_le_of_big (big : 0 < (NS.mk (P.line u Z)).vol) :
    slope (NS.mk (B'.line u (p'.sys Z))) (NS.cls _ X') ≤ slope (NS.mk (B.line u (p.sys Z))) (NS.cls _ X) := by
  have line {B} (p : P.Hom B) := line_pow (z.map p) top (by simpa only [p.numericalMap_cls (rational_line z u), map_pow] using p.vol_neronSeveri (NS.mk (P.line u Z))) big
  refine le_of_forall_gt_imp_ge_of_dense fun q lt => ?_
  obtain ⟨Λ, l, g⟩ := growth_le_slope (line p) x lt
  obtain ⟨U, o, i, size, le⟩ := exists_bounded x'
  refine (slope_mono (NS.nef_cls _) le).trans <| slope_le_growth (line p') o (by simp) size l ((slope_nonneg (NS.nef_cls _) (NS.nef_cls _)).trans lt.le) <| g.mono fun t g => ?_
  have r := (rational_line (z.map p') u).over.pow t
  have l := mul_nonneg (pow_nonneg t.cast_nonneg (Fintype.card (Fin n × Fin 2))) (big.trans l).le
  exact ((((i.covers o x'.over).mul_left r).hull_le (r.mul x'.over) (r.mul o) l).trans (hull_le x x' h z t l)).trans_lt g

theorem inter_le : (B'.scaled u n).inter ((B'.line u (p'.sys Z)).toChow ^ (2 * n - 1) * (B'.scaled u n).cls X') ≤
    (B.scaled u n).inter ((B.line u (p.sys Z)).toChow ^ (2 * n - 1) * (B.scaled u n).cls X) := by
  obtain ⟨W, w, big⟩ := exists_big (n := n) P top
  have e {B : Multi} {Z W} (z : B.Fixed (n := n) Z) (w : B.Fixed W) (k : ℕ) : NS.mk (B.line u (Z ^ k * W)) = (k : ℝ) • NS.mk (B.line u Z) + NS.mk (B.line u W) := by
    rw [← NS.cls_pow (rational_line z u), ← NS.cls_mul ((rational_line z u).pow k) (rational_line w u)]
    exact congrArg (NS.cls _) (funext fun _ => by rw [mul_pow, pow_right_comm]; rfl)
  have lim {B} (p : P.Hom B) (X) : Tendsto (fun k : ℕ => (2 * n - 1).factorial * ((k : ℝ)⁻¹ ^ (2 * n - 1) * slope (NS.mk (B.line u (p.sys (Z ^ k * W)))) (NS.cls _ X))) atTop
      (𝓝 ((B.scaled u n).inter ((B.line u (p.sys Z)).toChow ^ (2 * n - 1) * (B.scaled u n).cls X))) := by
    have c : Continuous fun t : ℝ => Cyc.deg (B.scaled u n) ((NS.mk (B.line u (p.sys Z)) + t • NS.mk (B.line u (p.sys W))).cyc ^ (2 * n - 1) * NS.cls (B.scaled u n) X) :=
      by simpa only [NS.coe_add, NS.coe_smul] using Cycles.continuous_line (Cyc.deg _) ..
    refine ((c.tendsto' 0 _ ?_).comp tendsto_inv_atTop_nhds_zero_nat).congr' ((eventually_gt_atTop 0).mono fun k k0 => ?_)
    · rw [zero_smul, add_zero, NS.coe_mk, NS.coe_mk, ← map_pow, ← map_mul, Cyc.deg_mk]
    · rw [Function.comp_apply, show 2 * n = Fintype.card (Fin n × Fin 2) by simp [mul_comm], deg_eq_slope]
      simp only [← slope_smul, Multi.Hom.sys, map_mul, map_pow, e (z.map p) (w.map p), smul_add, inv_smul_smul₀ (show (k : ℝ) ≠ 0 by positivity)]
  refine le_of_tendsto_of_tendsto' (lim p' X') (lim p X) fun k => ?_
  gcongr _ * (_ * ?_)
  refine slope_le_of_big top x x' h ((Rational.pow z k).mul w) (big.trans_le ((NS.nef_cls _).vol_mono (NS.nef_cls _) ?_))
  exact (le_add_of_nonneg_left ((NS.nef_cls _).smul k.cast_nonneg).nonneg).trans (e z w k).ge

end RankTwoForms.Hybrid.Growth
