import Gln.GaussianModel.SteinbergRankThree.Frobenius.Radius.VanishingOrder
import Gln.GaussianModel.SteinbergRankThree.Frobenius.Radius.Arcs
import Gln.GaussianModel.SteinbergRankThree.Frobenius.Radius.CommonPower
import Gln.GaussianModel.SteinbergRankThree.Frobenius.Radius.ChangeOfBasis
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.CellLists.RadiusBounds
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.CommutingPlaces

namespace SteinbergRankThree.Frobenius.Radius
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Gauss Hodge
open scoped MatrixGroups
noncomputable section

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {x : Gauss.Place W σ}
  {𝓢 : Setting 𝓜 x} {ζ : 𝓢.B.Pt} {η : Valuation 𝓜.classes x.toPrime} {M : ℕ}

variable (𝓢 ζ) in
def Away : Prop := ∀ g : G, x.s.slAt g = 1 → ∀ ⦃ι : Type⦄ [Finite ι] (A B : 𝓢.F.Sub ι),
  exc (ζ.x (𝓢.ρ.toAction (G.toGt g) A)) (ζ.x (𝓢.ρ.toAction (G.toGt g) B)) = exc (ζ.x A) (ζ.x B)

variable (𝓜) in
def HasLinks : Prop := ∀ N ≠ 0, ∃ (s : 𝓜.v.Stage) (M : ℕ) (m : M ≠ 0), s.level = G.toLevel M m ∧ N ∣ M ∧ ∃ A, s.field A ∧ ∃ δ > 0,
  ∀ᶠ x in sound W σ, ∃ (𝓢 : Setting 𝓜 x) (ζ : 𝓢.B.Pt) (η : Valuation 𝓜.classes x.toPrime) (_ : Link η 𝓢.old ζ) (_ : Multiplicity 𝓢.V),
    𝓢.IsLimit A δ ζ ∧ Fibre.IsGauss 𝓢.ρ (𝓢.old A) δ s.level.toSubgroup ζ ∧ Away 𝓢 ζ

def Link.move (ℒ : Link η 𝓢.old ζ) (h : Away 𝓢 ζ) (g : x.s.slAt.ker) : Link η ((𝓢.ρ.toAction (G.toGt g)).comp 𝓢.old) ζ :=
  { ℒ with
    emb := ℒ.emb.comp (𝓢.ρ.toAction (G.toGt g.1⁻¹))
    emb_compatibility A := (congrArg (fun X => ℒ.emb X) ((𝓢.ρ.toAction.mul_apply ..).symm.trans (by simp [Action.one_apply]))).trans (ℒ.emb_compatibility A)
    emb_const X := (congrArg (fun X => ℒ.emb X) (𝓢.ρ.const _ (ℒ.const_mem X))).trans (ℒ.emb_const X)
    exc_eq A B := (ℒ.exc_eq ..).trans (h _ g⁻¹.2 A B) }

theorem eventually_mem_level (m : M ≠ 0) {N} (n : N ≠ 0) : ∀ᶠ u : Gt in 𝓝 1, u ∈ (G.toLevel M m).toSubgroup → u ∈ (G.toLevel N n).toSubgroup := by
  rw [← _root_.map_one G.toGt, ← G.isOpenEmbedding_toGt.map_nhds_eq, eventually_map]
  filter_upwards [G.eventually_level n] with g h ⟨u, l, e⟩
  obtain rfl := G.isOpenEmbedding_toGt.injective e
  exact ⟨u, by simpa [G.realPart_of_level l] using h, rfl⟩

theorem exists_part {u : G} (h : u ∈ G.level M) : ∃ (k : _) (m : k ∈ x.unif.K) (g : x.s.slAt.ker), x.toG m * g = u := by
  have m : x.unif.special _ (x.s.slAt u).2 ∈ x.unif.K := Unif.special_mem.2 (x.integral.norm_le_one h)
  exact ⟨_, m, ⟨(x.toG m)⁻¹ * u, show x.s.slAt ((x.s.sl (x.s.slAt u))⁻¹ * u) = 1 by simp⟩, mul_inv_cancel_left ..⟩

theorem toAction_baseChange_eq_of_mem_level {s : 𝓜.v.Stage} {A : 𝓜.Fn.Sub Unit} (a : s.field A) {u : Gt} (m : u ∈ s.level.toSubgroup) : 𝓢.ρ.toAction u (𝓢.old A) = 𝓢.old A :=
  (𝓢.toAction_baseChange_eq_baseChange_act u A).trans (congrArg _ (𝓜.v.act_of_mem m (s.field_eq.le a)))

theorem upper (ℒ : Link η 𝓢.old ζ) (h : Away 𝓢 ζ) (large : M < x.p) {m : M ≠ 0} {τ c ε s} (bound : 𝓢.Bounds (G.toLevel M m).toSubgroup ζ τ c ε) (c0 : 0 < c)
    {X : η.Metric} (stable : Stable x.unif.K X) (s0 : 0 < s)
    (packs : Packs (fun g : (G.level M).subgroupOf x.s.slAt.ker => ℒ.move h g) (arcs τ ζ c) X (c * s)) :
    (c * s) ^ 2 ≤ (𝓜.v.variety.cls X.base.1 + (ε * c * s) • 𝓜.v.H) ⬝ (𝓜.v.variety.cls X.base.1 + (ε * c * s) • 𝓜.v.H) := by
  obtain ⟨N, A, Λ, is⟩ := X.exists_is
  obtain ⟨E, -, ⟨b⟩⟩ := exists_basis Λ
  obtain ⟨t, ⟨_, n, level⟩, fin⟩ := id is.good
  have move (u) : push (𝓢.ρ.toAction u) (sys (ℒ.const E) ((ℒ.const b.rel).relPreimage (𝓢.old A))) =
      sys (ℒ.const E) ((ℒ.const b.rel).relPreimage (𝓢.ρ.toAction u (𝓢.old A))) := by
    rw [push_sys, Hom.map_relPreimage, 𝓢.ρ.const u (ℒ.const_mem E), 𝓢.ρ.const u (ℒ.const_mem b.rel)]
  have iso := b.iso.symm.hom ℒ.const.toHom
  rw [core_eq_bot (is.comm.1.trans (lat_within_ball _ _)), is.span_eq, Lax.map_bot,
    show ℒ.const (η.old N) = 𝓢.old (𝓜.const N) from ℒ.emb.eq_iff.1 (by rw [ℒ.emb_compatibility, ℒ.emb_const, η.emb_const])] at iso
  have old : (sys (𝓜.const N) A).map 𝓢.toMap.towerHom.emb.toPPoint = sys (𝓢.old (𝓜.const N)) (𝓢.old A) := push_sys 𝓢.old ..
  obtain ⟨finite, cls⟩ := cls_iso (V := 𝓢.V) (ℒ.const_mem _) iso (old ▸ 𝓢.toMap.towerHom.finite is.good.finite)
  simp only [Hom.map_relSymm, relImage_relSymm] at finite cls
  refine (bound _ s s0.le finite (Upper.finite_translates (G.toLevel M m).compact ((eventually_mem_level m n).mono fun u l i => ?_)) fun u i => ⟨u, i, rfl, ?_⟩).trans_eq ?_
  · rw [move, toAction_baseChange_eq_of_mem_level (s := t) (Sys.over_sys.1 fin.over).2.1 (level (l i))]
  · obtain ⟨u, i, rfl⟩ := i
    obtain ⟨k, mem, g, rfl⟩ := exists_part (x := x) i
    have low : x.toG mem ∈ G.level M := x.integral.sl_mem_level (Unif.mem_K.1 mem).1
      (Padic.norm_natCast_eq_one_iff.2 (Nat.coprime_of_lt_prime m large x.prime.out))
    have reps := (ℒ.move h g).reps_basis (is.smul_of_mem (inv_mem mem)) b
    rw [stable _ (inv_mem mem), map_inv, inv_inv, x.pair_of_mem mem, 𝓜.act_translate (g := G.toGt (x.toG mem)) rfl] at reps
    rw [move, map_mul, Action.mul_apply, 𝓢.toAction_baseChange_eq_baseChange_act (G.toGt (x.toG mem))]
    exact (packs_iff c0 s0 reps.isOver).2 fun e p => (packs.2 e p).mono fun n d =>
      d ⟨g, (mul_mem_cancel_left low).1 i⟩ 1 (one_mem _) _ (by rwa [one_smul])
  · have H : 𝓢.toMap.towerHom.cl 𝓜.v.H = 𝓢.v.H := (Surface.Var.Map.cl_H ..).trans (one_smul ..)
    rw [cls, ← old, ← 𝓢.toMap.towerHom.cl_cls is.good.finite, ← H, ← map_smul, ← map_add, Variety.Hom.cl_dot, is.base_eq]
    simp [show (1 : Scaling 𝔾).scale = 1 from rfl]

theorem hasReductions (contacts : 𝓜.v.HasContacts) (h : HasLinks 𝓜) : HasReductions 𝓜.classes ((sound W σ).map Gauss.Place.toPrime) := by
  refine hasReductions_of_big fun ε e => ?_
  filter_upwards [Ioo_mem_nhdsGT e, nhdsWithin_le_nhds ((Continuous.tendsto' (f := fun δ => (1 + δ) * δ * (𝓜.v.H ⬝ 𝓜.v.H)) (by fun_prop) 0 0
    (by simp)).eventually_lt_const (Real.sqrt_pos.2 𝓜.classes.timelike.1))] with δ ⟨d, le⟩ small X good big
  choose t l fin using good
  choose N n l using l
  obtain ⟨s, M, m, level, dvd, A, a, γ, g, links⟩ := h _ (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => n i)
  replace fin (i) : s.variety.Finite (X i) :=
    Surface.Var.Stage.finite_of_le (level.trans_le ((G.toLevel_anti ((Finset.dvd_prod_of_mem N (Finset.mem_univ i)).trans dvd)).trans (l i))) (fin i)
  have b : 𝓜.v.tower.level ≤ s.level := bot_le
  have vol (i) : 𝓜.classes.V.cls (X i) ⬝ 𝓜.classes.V.cls (X i) = s.variety.cls (X i) ⬝ s.variety.cls (X i) := by
    rw [← Surface.Var.Stage.incl_cls b (fin i)]; simp
  obtain ⟨τ, c, n, Q, c0, pads, shape⟩ := exists_shape contacts s a g (fun i => vol i ▸ big i) d
  refine ⟨n, Q, fun i => ⟨(pads i).1, ⟨s, ⟨M, m, level.ge⟩, (pads i).2.1⟩, ?_⟩, eventually_map.2 ?_⟩
  · refine Lists.le_of_degree 𝓜.v.tower.nef_H 𝓜.v.tower.H_dot_H (Variety.nef_cls _) ?_
    have := s.nef_H.dot_le (pads i).2.2
    rw [dot_smul, s.H_dot_H] at this
    rw [← Surface.Var.Stage.incl_cls b (pads i).2.1, ← show _ = 𝓜.v.H from Surface.Var.Stage.incl_H b, Variety.Hom.cl_dot,
      Surface.Var.Stage.scale_incl]
    linarith [dot_comm s.H (s.variety.cls (Q i))]
  filter_upwards [links, shape, Place.tendsto_p.eventually_gt_atTop M] with x ⟨𝓢, ζ, η, ℒ, mult, limit, gauss, away⟩ shape large
  obtain ⟨lower, bound⟩ := shape 𝓢 mult ζ limit
  let links (g : (G.level M).subgroupOf x.s.slAt.ker) := ℒ.move away g
  have : Inhabited ((G.level M).subgroupOf x.s.slAt.ker) := ⟨1⟩
  obtain ⟨R, low⟩ := exists_reduction links (near_arcs (τ.map 𝓢.old) ζ c) d.le le.le small fun Y r stable packs => by
    obtain rfl | p := packs.1.eq_or_lt
    · positivity
    obtain ⟨r, rfl⟩ : ∃ t, c * t = r := ⟨_, mul_div_cancel₀ r c0.ne'⟩
    rw [← mul_assoc]
    exact (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith)).trans'
      (Real.le_sqrt_of_sq_le (upper ℒ away large (level ▸ bound gauss) c0 stable (pos_of_mul_pos_right p c0.le) packs))
  refine ⟨R, fun i Y y => ?_⟩
  obtain ⟨r, r0, packs, near⟩ := lower i
  rw [vol]; refine near.trans ?_
  obtain rfl | r0 := r0.eq_or_lt
  · simpa using R.radius.nonneg _
  have f : s.variety.Finite Y.1 := y ▸ ((fin i).pow _).mul (pads i).2.1
  refine low _ _ (packs_plain links (near_arcs _ ζ c) (by positivity) (fun g => ?_)
    ((packs_iff (U := push 𝓢.old Y.1) c0 r0 (𝓢.toMap.towerHom.finite Y.good.finite).over.top).1 (y ▸ packs)))
  have u : G.toGt g.1.1 ∈ s.level.toSubgroup := level ▸ ⟨_, g.2, rfl⟩
  exact congrArg₂ sys (toAction_baseChange_eq_of_mem_level (s.variety.le f.over.source) u) (toAction_baseChange_eq_of_mem_level f.over.kernel u)

end
end SteinbergRankThree.Frobenius.Radius
