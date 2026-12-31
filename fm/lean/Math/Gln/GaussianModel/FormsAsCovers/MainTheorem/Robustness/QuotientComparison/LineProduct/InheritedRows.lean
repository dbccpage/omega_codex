import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.LineProduct.GroundRingRestriction

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open CategoryTheory QuaternionForms RamanujanBound Ram Filter Topology Robustness Robustness.Link
open Summit.Model (dim)
open Summit.Model.Over (mul IsOver)
open Grand.Limit (Divisors IsConvex)
open Products.Rough (HasLengths ex)
open Transport (IsAmple)
open Diagonal.PartialClassEmbedding (ground groundMap ground_mem)
open Robustness.Covers (Cvx)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {H' : (convex (P × ℝ)).Convex} (T : PolarisedCircleProduct Y H H') {M N : Y.Mod H} {a b p v : Deg H'} {ε δ : ℝ}

def IsTrim (ε : ℝ) (v : Deg H') : Prop := ∃ t > 0, (∀ x, v.1 (x.1, 0) + t * |x.2| ≤ v.1 x) ∧ breadth v < 2 * t + ε

theorem IsTrim.smul {c : ℝ} (h : IsTrim ε v) (z : 0 < c) (l : c * ε ≤ δ) : IsTrim δ (c • v) :=
  let ⟨t, p, x, y⟩ := h; ⟨c * t, mul_pos z p, fun i => by dsimp; nlinarith [x i], by rw [map_smul, smul_eq_mul]; nlinarith⟩

theorem IsTrim.pos (h : IsTrim ε v) : 0 < breadth v := by
  obtain ⟨t, z, le, -⟩ := h
  have := (HasSlopes.of_eq (w := (t, t)) (v.1 ⟨·, 0⟩) fun _ _ z => by simp [abs_of_pos z, mul_comm] : HasSlopes (fun x : P × ℝ => v.1 (x.1, 0) + t * |x.2|) _).le (hasSlopes v) le
  exact (add_pos z z).trans_le (add_le_add this.1 this.2)

set_option maxHeartbeats 600000 in
theorem gen_lined [HasLengths M] (rows : ∀ a, tame M a = ⊤) (reg : Summit.Model.Over.IsRegular M) (wide : 0 < breadth p) (ap : IsAmple (Y.all.rich H) (T.mid p)) (cv : Cvx v)
    (av : IsAmple (Y.all.rich H) (T.mid v)) (pos : 0 < ε) (trim : IsTrim (ε * T.L) v) (e : p + v = b) {U S}
    (keeps : ∀ c, U ≤ Submodule.comap (onRow M (T.mid b) c) U ∧ S ≤ Submodule.comap (onRow M (T.mid b) c) S) :
    Rk ⊤ (T.part U ⊓ (Products.GradedSubmodules.gen (M := (lined T).obj M) (a := p) ⊤).1 b ⊔ T.part S) ≤ .ofReal (2 * ε * ex ⊤ S) + Rk ⊤ (U ⊔ S) := by
  obtain ⟨n, n0, nd, large, dom⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_gt_atTop (0 : ℝ)).and ((eventually_ge_atTop (d + 1 : ℝ)).and
    ((eventually_gt_atTop ((d + 1 : ℕ) * breadth v / breadth p)).and (ap.eventually ((2 * d + 1 : ℝ) • T.mid v)))))).exists
  have low : Cvx (T.mid (p - (d + 1) • (n : ℝ)⁻¹ • v) - d • (n : ℝ)⁻¹ • T.mid v) := ((Cvx.of (a := (n : ℝ) • T.mid p - (2 * d + 1 : ℝ) • T.mid v) dom.2).smul (inv_pos.2 n0).le).congr (by
    rw [map_sub, map_nsmul, map_smul]; match_scalars <;> field_simp <;> ring)
  have eq : b - (p - (d + 1) • (n : ℝ)⁻¹ • v) = (1 + (d + 1) / n : ℝ) • v := by rw [← e]; module
  have L0 : (0 : ℝ) < T.L := by positivity
  obtain ⟨t, t0, le, slim⟩ := eq.symm ▸ trim.smul (c := 1 + (d + 1) / n) (δ := 2 * (ε * T.L)) (by positivity) (by grw [div_le_one_of_le₀ nd n0.le, one_add_one_eq_two])
  obtain ⟨s, high, lt⟩ := exists_between (show max (t - ε * T.L) (breadth (b - (p - (d + 1) • (n : ℝ)⁻¹ • v)) / 2 - ε * T.L) < t from max_lt (sub_lt_self _ (mul_pos pos L0)) (by linarith only [slim]))
  obtain ⟨G, same⟩ : ∃ G : Submodule Y.Cᵐᵒᵖ ((T.long M).obj b), ∀ w, w ∈ (Products.GradedSubmodules.gen (M := (lined T).obj M) (a := p) ⊤).1 b ↔ inverseRegroupMap (T.long M) b w ∈ G := by
    generalize (Products.GradedSubmodules.gen (M := (lined T).obj M) (a := p) ⊤).1 b = U
    exact ⟨⟨U.toAddSubmonoid, fun x w m => Set.mem_of_eq_of_mem (((inverseRegroupMap (T.long M) b).map_smulₛₗ (.op (Grand.Variety.regroup • x.unop)) w).trans
      (congrArg (· • w) (by simp : _ = x))).symm (U.smul_mem _ m)⟩, fun _ => Iff.rfl⟩
  refine (Rk_turn (U := ⊤) (U' := ⊤) (V' := U.comap (T.incl M b) ⊓ G ⊔ S.comap (T.incl M b)) (fun _ => Iff.rfl) fun _ => Submodule.mem_sup.trans (.trans
    (exists_congr fun w => and_congr_left' (and_congr_right' (same w).symm)) (Submodule.mem_sup (p := T.part U ⊓ _) (p' := T.part S)).symm)).trans_le ((ex_gen_times T (G := G) (a := p - (d + 1) • (n : ℝ)⁻¹ • v) rows ?_ t0 lt le
    (scalars_onto reg (av.smul (inv_pos.2 n0)) low (n + (d + 1)) ?_) (fun s m w => (same (mul (T.times M) _ b s w)).1
      (mem_gen_res (a := p) (b := b) (Y := Y.line) (M := T.times M) (cv.smul (inv_pos.2 n0).le) n ?_ m w)) keeps).trans
      (add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ((div_le_iff₀ L0).2 (abs_le.2 ?_)) (Products.Rough.ex_nonneg ..))) le_rfl))
  · rw [map_sub, map_nsmul, map_smul, nsmul_eq_mul, smul_eq_mul, sub_pos, mul_left_comm, inv_mul_lt_iff₀ n0]; exact (div_lt_iff₀ wide).1 large
  · rw [← e, map_sub, map_add, map_nsmul, map_smul]; match_scalars <;> field_simp <;> ring
  · rw [← Nat.cast_smul_eq_nsmul ℝ n, smul_inv_smul₀ n0.ne', e]
  generalize b - _ = u at le high
  have := (HasSlopes.of_eq (w := (t, t)) (u.1 ⟨·, 0⟩) fun _ _ z => by simp [abs_of_pos z, mul_comm] : HasSlopes (fun x : P × ℝ => u.1 (x.1, 0) + t * |x.2|) _).le (hasSlopes u) le
  replace this : t + t ≤ breadth u := add_le_add this.1 this.2
  constructor <;> linarith only [this, lt, (max_lt_iff.1 high).2, mul_pos pos L0]

theorem ker_lined (u : M ⟶ N) : (((lined T).map u).app a).hom.ker = T.part (u.app (T.mid a)).hom.ker := Submodule.ext fun _ => Subtype.ext_iff

theorem part_const {U c} (h : ∀ v ∈ U, mul M (T.mid a) (T.mid a) (Y.const (Grand.Variety.ev <| c ·)) v ∈ U) : ∀ v ∈ T.part U, mul (T.times M) a a (Y.line.const c) v ∈ T.part U :=
  fun v m => Set.mem_of_eq_of_mem (s := U) (T.incl_mul (Summit.Model.Over.const_mem_sub (Y := Y.line) c a) (Summit.Model.Over.const_mem_sub (Y := Y) (Grand.Variety.ev <| c ·) _)
    (by rw [T.fn_const, ← Y.fn_toEven]; exact congrArg _ (funext fun _ => Grand.Variety.map_ev ..)) v) (h _ m)

theorem kills_lined (pos : 0 ≤ v.1) (zero : mul M (T.mid a) (T.mid (a + v)) 1 = 0) : ((lined T).obj M).act a (a + v) (X.line.self.all.of v 1) = 0 := by
  replace pos : 0 ≤ (a + v - a).1 := by rwa [add_sub_cancel_left]
  refine (congrArg (_ ∘ (X.line.self.all.of · 1)) (add_sub_cancel_left a v).symm).trans ((res_mul (X.line.self.all.one pos)).trans (ModuleCat.hom_ext (LinearMap.ext fun w => T.incl_injective ?_)))
  exact (T.incl_mul (ground_mem Y.line (X.line.self.all.one pos)) (Y.all.one fun _ => pos _) (by simp only [map_one]) w).trans congr($zero _)

theorem loss_lined [HasLengths M] (rows : ∀ a, IsOver M a ∧ tame M a = ⊤) (e : b - a = v) {f z η} (m : Transport.fixed X.line.self f ∈ X.line.self.all.sec v) (k : z ∈ Y.all.sec (T.mid v))
    (eq : Y.fn z = T.fn (Transport.ground Y.line f)) (l : 2 * Summit.Model.Over.loss M (T.mid a) (T.mid b) z + |breadth v| / T.L * dim M (T.mid b) ≤ η) :
    ex ⊤ (((lined T).obj M).act a b (X.line.self.all.of v (Transport.fixed _ f))).hom.range ≤ η ∧ dim (T.times M) a ≤ dim (T.times M) b + η := by
  subst e
  replace l := (T.loss_long ⟨(rows _).1, (rows _).1⟩ ⟨(rows _).2, (rows _).2⟩ (ground_mem Y.line m) k
    (eq.trans (congrArg _ ((Diagonal.PartialClassEmbedding.fn_ground ..).trans (Covers.groundFn_embed ..)).symm))).trans l
  have fin a := T.finite_long (a := a) (rows _).1.finite
  rw [res_mul m, dim_turn, dim_turn]
  refine ⟨le_trans (congrArg ENNReal.toReal (Rk_turn (U' := ⊤) (V' := (mul (T.long M) a b _).hom.range) (fun _ => Iff.rfl) fun _ => Iff.rfl)).le
    ((le_add_of_nonneg_left ENNReal.toReal_nonneg).trans l), ?_⟩
  rw [Summit.Model.Over.loss_eq (fin a) (fin b)] at l
  grw [Summit.Model.reach_le_right (fin b)] at l; linarith only [l]

end FormsAsCovers.Summit.Prime.StrongRankDescent
