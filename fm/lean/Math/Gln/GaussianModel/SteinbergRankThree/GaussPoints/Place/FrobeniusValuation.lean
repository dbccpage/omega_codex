import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Hull
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PointTypes.Basic
import Gln.GaussianModel.SteinbergRankThree.Frobenius.Radius.Defs

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField
open scoped MatrixGroups

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {x : Place W σ} {𝓢 : Setting 𝓜 x}
  {ι : Type} [Finite ι]

variable (𝓜) in
theorem exists_level (A : 𝓜.Fn.Sub Unit) {ε : ℝ} (p : 0 < ε) : ∃ (N : ℕ+) (B : _), 𝓜.v.fieldAt (G.toLevel N N.ne_zero) B ∧ dist A B < ε := by
  have e := 𝓜.v.iSup_fieldAt (U := fun N : ℕ+ => G.toLevel N N.ne_zero) fun V m =>
    let ⟨N, n, h⟩ := G.exists_toLevel m; ⟨⟨N, Nat.pos_of_ne_zero n⟩, subset_of_mem_nhdsSet h⟩
  have l {N M : ℕ+} (d : N ∣ M) := 𝓜.v.fieldAt_anti (G.toLevel_anti (n := N.ne_zero) (m := M.ne_zero) (PNat.dvd_iff.1 d))
  exact (SubField.iSup_directed fun N M => ⟨N * M, l (dvd_mul_right N M), l (dvd_mul_left M N)⟩).1 (by rw [e, 𝓜.field_eq]; trivial) _ p

variable (𝓜) in
theorem dense_good : Dense {A : 𝓜.Fn.Sub Unit | A = ⊤ ∨ 𝓜.Good (sys ⊤ A)} := fun A => Metric.mem_closure_iff.2 fun ε p => by
  obtain ⟨N, B, b, d⟩ := exists_level 𝓜 A (half_pos p)
  obtain ⟨s, M, m, e, l⟩ := 𝓜.exists_stage N.ne_zero
  obtain ⟨C, -, c, f⟩ := s.exists_finite (A := B) (by rw [s.field_eq, e]; exact 𝓜.v.fieldAt_anti (G.toLevel_anti (n := N.ne_zero) l) b) (half_pos p)
  exact ⟨C, or_iff_not_imp_left.2 fun n => ⟨s, ⟨M, m, e.ge⟩, f _ (Class.top _) ((exc_nonneg ⊤ C).lt_of_ne' (by simpa using n))⟩,
    by linarith [dist_triangle A B C]⟩

namespace Setting

variable (𝓢) in
theorem liesOver_act {φ : x.pairs} {y} (m : W.Moves φ.1 y y) : LiesOver (((𝓢.val y).comp (𝓢.act φ).toPoint).comp 𝓢.old.toPoint) 𝓜.v (𝓜.cm y) := by
  obtain ⟨j, e⟩ := (Place.mem_pairs.1 φ.2).2
  refine ⟨.of_over 𝓜.const_eq (e := 𝓢.incl.comp ((x.frob j).comp x.old)) ⟨fun X => by simp [𝓢.const_compatibility, 𝓢.act_const e, 𝓢.val_const]⟩,
    𝓜.rational y, fun {T ψ} t f => ?_⟩
  obtain ⟨Y, h⟩ := exists_takes_baseChange (𝓢 := 𝓢) (.inl (𝓜.rational y T t ψ)) y
  have k : 𝓢.Takes y (𝓢.old (T.K 𝓜.v.pt ψ)) (x.old Y) := fun Ω _ _ e ξ o k => .trans (by simpa using k T ψ 1 f) (h Ω e ξ o k)
  exact (k.moves m e).val.trans (h.moves m e).val.symm

namespace Limit
variable (ℓ : 𝓢.Limit)

theorem pair_mem {φ : W.pairs} {j : ℤ} {g : GL (Fin 3) ℚ_[x.p]} (e : φ.1 = (x.θ ^ j, x.s.gl g)) (d : g.det = x.ϖ ^ j) (a : g 0 1 = 0) (b : g 0 2 = 0) :
    ∃ ψ ∈ ℓ.group, ψ.1 = φ.1 := by
  let h : SL(3, ℚ_[x.p]) := ⟨(firstGL (x.ϖ ^ j)⁻¹ * g).1, by
    rw [Units.val_mul, Matrix.det_mul, ← Matrix.GeneralLinearGroup.val_det_apply g, d]
    generalize x.ϖ ^ j = u; simp [firstGL, Fin.prod_univ_three, -_root_.map_inv]⟩
  refine ⟨_, mul_mem (zpow_mem ℓ.frobPair_mem j) (ℓ.shift_mem (g := x.s.sl h) ?_), ?_⟩
  · rw [x.s.slAt_sl]; simp [h, firstGL, a, b, -_root_.map_inv, -map_zpow]
  have : h.toGL = firstGL (x.ϖ ^ j)⁻¹ * g := Units.ext rfl
  change (x.θ, x.s.gl (firstGL x.ϖ)) ^ j * (1, x.s.gl h.toGL) = _
  rw [this, e]; ext : 1 <;> simp

variable (dense : 𝓢.v.DenseOrbits (Set.range G.toGt))
include dense

theorem excess_parabolic_act {g} (m : x.shift g ∈ ℓ.group) (A B : 𝓢.F.Sub ι) :
    exc (ℓ.ζ.x (𝓢.ρ.toAction g A)) (ℓ.ζ.x (𝓢.ρ.toAction g B)) = exc (ℓ.ζ.x A) (ℓ.ζ.x B) := by
  have := tendsto_nhds_unique_of_eventuallyEq (tendsto_test_zero (.fst + .snd) (ℓ.point.x (𝓢.ρ.toAction g (A.prod B))))
    (tendsto_test_zero (.fst + .snd) (ℓ.point.x (A.prod B))) <| eventually_nhdsWithin_of_forall fun t p => by
      simpa only [zpow_zero, one_mul] using! test_act dense m (zpow_zero _).symm p _ (A.prod B)
  simp only [Lax.map_prod, ← Lin.Sub.sup_eq_map] at this
  rw [← excess_reduction_limit_point, ← excess_reduction_limit_point]; simp [exc, this]

theorem isLimit : ℓ.ζ.IsLimit := fun A s ε p => by
  obtain ⟨_, -, o⟩ := exists_on A
  obtain ⟨Y, v, c, -⟩ := exists_const_values (𝓢.field_eq.ge trivial) o
  obtain ⟨y, a, b⟩ := (((ℓ.tendsto_generic dense).eventually (eventually_near v (half_pos p))).and
    (s.eventually_all.2 fun X _ => Metric.tendsto_nhds.1 (tendsto_pi_nhds.1 ℓ.tendsto (A, X)) _ (half_pos p))).exists
  have l := one_smul 𝔾 (𝓜.cm y) ▸ 𝓢.liesOver y 1
  have a : dist (𝓢.val y A) (𝓢.val y (Y (𝓜.cm y))) ≤ ε / 2 := by simpa [𝓢.ρ.one_apply] using a _ _ l
  refine ⟨_, c _ l.rational, fun X m => ?_⟩
  grw [← red.dist_le, dist_eq_excess_add_excess] at a
  have b := abs_lt.1 (b X m)
  rw [← (𝓢.cm y).const (c _ l.rational), abs_le]
  simp only [Fibre.Rat.type, cm_apply] at b ⊢
  generalize red (𝓢.val y A) = B, red (𝓢.val y (Y _)) = C at a b
  constructor <;> linarith [excess_triangle₄ X B C, excess_triangle₄ X C B, exc_nonneg B C, exc_nonneg C B, b.1, b.2]

theorem congruence (A : 𝓜.Fn.Sub ι) : ℓ.ζ.x (𝓢.old (𝓜.act x.S A)) = ℓ.ζ.x (𝓢.old A) := by
  obtain ⟨Y, X, v, e⟩ := 𝓜.exists_values A
  refine eq_of_le_of_rk_le (excess_eq_zero₂.1 (le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε p => le_of_tendsto (ℓ.tendsto_excess₂ ..) ?_)
    (exc_nonneg ..))) (by simp)
  filter_upwards [ℓ.ordinary, (𝓢.generic_eq ▸ ℓ.tendsto_generic dense).eventually (eventually_near v (half_pos p))] with y o h
  have a := h _ _ (𝓢.liesOver_act (x.moves o 0))
  have b := h _ _ (𝓢.liesOver_act (x.moves o 1))
  have k (X : K.Sub ι) : red (𝓢.val y (𝓢.old (𝓜.const X))) = 𝓢.scales.res (red (x.old X)) := by rw [𝓢.const_compatibility, 𝓢.val_const, 𝓢.scales.res_red]
  grw [← red.dist_le, ← e] at a b
  simp only [zpow_zero, zpow_one, Galois.Point.comp_apply, SitedFieldEmbedding.toPoint_apply, 𝓢.act.one_apply] at a b
  rw [𝓢.act_original, 𝓢.act_original, 𝓜.act_const, k] at b
  rw [k, ← x.red_θ] at a
  exact (excess_le_dist₂ ..).trans ((dist_triangle_right ..).trans ((add_le_add b a).trans_eq (add_halves ε)))

theorem red_congruence (A : 𝓜.Fn.Sub ι) : red (ℓ.point.x (𝓢.old (𝓜.act x.S A))) = red (ℓ.point.x (𝓢.old A)) :=
  eq_of_le_of_rk_le (excess_eq_zero₂.1 (by simp [excess_reduction_limit_point, ℓ.congruence dense])) (by simp)

theorem exists_test {g : Gt} {A : 𝓜.Fn.Sub Unit}
    (n : ℓ.ζ.x (𝓢.ρ.toAction g (𝓢.old (𝓜.act x.S A))) ≠ ℓ.ζ.x (𝓢.ρ.toAction g (𝓢.old A))) :
    ∃ A Y, 𝓜.Good (sys ⊤ A) ∧ (ℓ.ζ.move 𝓢.ρ g).type (𝓢.old A, red (𝓢.incl Y)) ≠ ℓ.ζ.type (𝓢.old A, red (𝓢.incl Y)) := by
  contrapose! n
  have c (z : 𝓢.B.Pt) (Y) : Continuous fun A => z.type (𝓢.old A, Y) := continuous_excess₃ (continuous_const (y := z.j Y)) (z.x.continuous.comp 𝓢.old.continuous)
  have h Y := congrFun <| (c (ℓ.ζ.move 𝓢.ρ g) (red (𝓢.incl Y))).ext_on (dense_good 𝓜) (c ℓ.ζ (red (𝓢.incl Y))) fun A m =>
    m.elim (fun e => by simp [e, Fibre.Pt.type]) (n A Y)
  let X := (𝓜.act x.S A).prod A
  let D {L : Lin} : L.Sub (Unit ⊕ Unit) := relOfMat 1
  let Δ : Mat Unit (Unit ⊕ Unit) := .pair 1 1
  obtain ⟨Φ, p, q⟩ := x.packings (Unit ⊕ Unit)
  obtain ⟨S, s, a⟩ := exists_on X
  obtain ⟨u, -, o⟩ := exists_perm_off s (Class.top (On (L := K) _) (ι := Unit)) Φ
  replace q : IsPacking (red (x.old (perm u Φ))) := by simpa using q.perm u
  replace p := (p.perm u).hom 𝓜.const.toHom
  generalize perm u Φ = Φ at p q o
  have o := 𝓜.const.on o
  have k (z : 𝓢.B.Pt) : z.type (𝓢.old (pack (𝓜.const Φ) X), red (𝓢.incl (x.old (pack Φ D)))) =
      (1 - rk A + exc (z.x (𝓢.old (𝓜.act x.S A))) (z.x (𝓢.old A))) / 2 := by
    let ξ := z.x.comp 𝓢.old.toPoint
    have q : IsPacking (ξ (𝓜.const Φ)) := by
      change IsPacking (z.x (𝓢.old _))
      rw [𝓢.const_compatibility, z.const (𝓢.const_mem _), c_const, ← 𝓢.scales.res_red]; exact (q.hom 𝓢.scales.res.toHom).hom z.j.toHom
    have e {L : Lin} : (D : L.Sub _) = (⊤ : L.Sub Unit).map Δ := by
      ext v; exact ⟨fun m => mem_map.2 ⟨fun i => v (.inl i), by simp, by ext (i | i) <;> simp_all [Δ, D, relOfMat, sub_eq_zero, funext_iff]⟩,
        fun m => by obtain ⟨_, -, rfl⟩ := mem_map.1 m; simp [Δ, D, relOfMat]⟩
    have r {L : Lin} [Ranked L] (X : L.Sub Unit) : rk (X.map Δ) = rk X :=
      (rk_map_le ..).antisymm (le_of_eq_of_le (congrArg rk (by ext; simp [Δ])) (rk_map_le .fst _))
    have d : ξ D = D := by rw [e, e]; exact (eq_of_le_of_rk_le (by simpa using ξ.map_le (⊤ : 𝓜.Fn.Sub Unit) Δ) (by simp [r])).symm
    have i : On S (D : 𝓜.Fn.Sub _) := Class.relOfMat ..
    have := ξ.on o; have := ξ.on i; have := ξ.on a
    rw [type_const, ← 𝓢.const_compatibility, 𝓜.const.map_pack, show 𝓜.const D = D by simp [D]]
    change exc (ξ _) (ξ _) = (_ + exc (ξ _) (ξ _)) / 2
    rw [point_pack ξ p q (X := X) (by sites), point_pack ξ p q (X := D) (by sites), q.excess_pack_eq_div_card (X := ξ D) (X' := ξ X) (by sites) (by sites), d, excess_eq_rank_sub_rank_inf₂,
      show D ⊓ ξ X = (ξ (𝓜.act x.S A) ⊓ ξ A).map Δ by rw [e, ← map_inf_comap]; congr 1; ext; simp [Δ, X], e, r, r, excess_eq_rank_sub_rank_inf₂]
    simp
  have := h (x.old (pack Φ D)) (pack (𝓜.const Φ) X)
  rw [k, k, ℓ.congruence dense] at this
  exact eq_of_le_of_rk_le (by simpa using this) (by simp)

variable {g : SL(3, ℚ_[x.p])} {A : 𝓜.Fn.Sub Unit}
  (n : ℓ.ζ.x (𝓢.ρ.toAction (G.toGt (x.s.sl g)) (𝓢.old (𝓜.act x.S A))) ≠ ℓ.ζ.x (𝓢.ρ.toAction (G.toGt (x.s.sl g)) (𝓢.old A)))

@[reducible] def valuation : Frobenius.Valuation 𝓜.classes x.toPrime where
  L := x.L
  Ω := ℓ.point.Ω
  old := x.old
  incl := ℓ.point.e
  scales := ℓ.point_d ▸ ℓ.point.scales
  emb := (ℓ.emb dense).comp 𝓢.old
  emb_const X := (congrArg (ℓ.point.x ·) (𝓢.const_compatibility X)).trans (ℓ.point.const.eq _)
  frob := x.frob
  frob_add := x.frob_add
  frob_scales := x.frob_scales
  frob_compat_base := x.frob_compat_base
  parabolic {φ j _} e d a b t p _ _ _ _ _ _ f Y A := by
    obtain ⟨ψ, m, k⟩ := ℓ.pair_mem e d a b
    have e : ψ.1.1 = x.θ ^ j := by rw [k, e]
    simpa only [Lax.map_prod, 𝓢.act_const e, 𝓢.act_original, ℓ.point.const.eq, k] using! test_act dense m e p f ((𝓢.const Y).prod (𝓢.old A))
  moved := by
    obtain ⟨A, Y, good, h⟩ := ℓ.exists_test dense n
    refine ⟨⟨_, (x.shift (G.toGt (x.s.sl g))).2.1⟩, g, ⊤, A, Y, rfl, by simpa using! good, by simp, by simp, ?_⟩
    rwa [Fibre.Pt.type_move, type_const, type_const, ← excess_reduction_limit_point, ← excess_reduction_limit_point, ℓ.point.const.eq, show 𝓢.ρ.toAction _ _ = _ from 𝓢.act_original ..] at h
  hull {N A _ _} _ p h := (ℓ.eventually_hull dense (A := 𝓜.const N ⊓ A) inf_le_left p (by rwa [unnormalisedHull_inf_kernel (by simp) p])).mono fun T h Y m => by
    refine (h Y m).trans_eq (congrArg _ (congrArg _ ?_))
    have e : ℓ.point.x (𝓢.old (𝓜.const N ⊓ A)) = ℓ.point.x (𝓢.old A) ⊓ ℓ.point.e (x.old N) := by
      rw [inf_comm, ← ℓ.point.const.eq, ← 𝓢.const_compatibility]; exact ((ℓ.emb dense).comp 𝓢.old).map_inf ..
    rw [e, Hom.map_inf, ← sup_inf_assoc_of_le _ (by simp [lat])]
    exact len_inf_of_le (by simpa using ℓ.point.scales.mod.mono (m.2.trans inf_le_left))

def link : Frobenius.Radius.Link (ℓ.valuation dense n) 𝓢.old ℓ.ζ where
  const := 𝓢.const
  const_eq := 𝓢.const_eq
  emb := ℓ.emb dense
  emb_compatibility _ := rfl
  emb_const := ℓ.point.const.eq
  exc_eq := ℓ.excess_reduction_limit_point
  packings := ℓ.packings
  limit := ℓ.isLimit dense
  congruence := ℓ.red_congruence dense

end Limit
end Setting
end SteinbergRankThree.Gauss
