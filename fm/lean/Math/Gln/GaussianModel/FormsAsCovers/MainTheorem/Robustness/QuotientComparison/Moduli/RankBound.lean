import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Relations.SmallDegree

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values.Bed

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Compare
open Summit.Model.Over
open Robustness.Covers (Cvx)
open Products.Rough (ex dm HasLengths)

variable {P : Type} [Grand.Limit.Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : Summit.Near.EvenSiteBaseChange Y} (Γ : Bed H 𝕋) {a v p : Deg H} {r : ℝ}

theorem rank_le {s} (k : Γ.R.Kernels a v r) (c : Cvx v) (m : s ∈ Y.all.sec v) : Γ.R.dim a * ‖Y.fn s‖ ≤ Mx.rk (Γ.R.act a (a + v) s) + r := by
  have odd : Laurent.Lies (.range TestsBoundedBy.odd) (Γ.R.act a a 1) := lies_pi.2 fun i => lies_pi.2 fun j =>
    (Weak.lies_of_spare countable_empty fun g _ => congrFun₂ ((Γ.smul g (Γ.R.one a)).symm.trans (congrArg _ (smul_one g))) i j).mono (by simp)
  have const c : Mx.rk (Γ.R.act a a (Y.const c)) ≤ ‖UltraPower.mk late c‖ * Γ.R.dim a := by
    rw [Γ.const, Mx.rk_smul (a := Γ.R.act a a 1) ((lies_ev _).apart odd disjoint_halves), rkOf_field, norm_hom, 𝕋.change.j.rank_map]; rfl
  obtain ⟨z, n, c, l, u⟩ := exists_completion c m
  have o : z * Y.const c ∈ Y.all.sec v := by simpa using Y.all.mul n (Y.const_mem_sec c)
  have := k _ (add_mem m o) u
  grw [Γ.R.add (mem_step m a) (mem_step o a), Mx.rk_add_le, ← Γ.R.mul' (fun h _ => h) (const_mem_sub c a) (mem_step n a), Mx.rk_mul_le_right, const] at this
  linarith [mul_le_mul_of_nonneg_right l (Γ.R.dim_nonneg a)]

theorem isStout {R : ℝ} {M : RamanujanBound.GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} (fin : IsSlim M) {ι} {ω : ℝ → ℝ} (of : Γ.R.IsRowMatrixModel M ι) (am : Weak.ample H p)
    (h : ∀ θ ∈ Ioc 0 1, ∀ a v : Deg H, Cvx (a - p) → Cvx (R • p - (a + v)) → Cvx v → Cvx (θ • p - v) → Γ.R.Kernels a v (ω θ) ∧ Γ.R.dim (a + v) ≤ Γ.R.dim a + ω θ ∧ θ * Γ.R.dim a ≤ ω θ) :
    IsStout M p R (5 * ω ·) := fun θ i a b s low high cv narrow m full => by
  obtain ⟨v, rfl⟩ := add_left_surjective a b
  beta_reduce at *
  have ca : Cvx a := (low.add (.of (Weak.isConvex_of_ample am))).congr
  obtain ⟨_, _⟩ := And.intro (fin ca) (fin (show Cvx (a + v) from (ca.add cv).congr))
  have ga := Γ.good (add_sub_cancel p a ▸ (Weak.ample H).add am low)
  have gb : Γ.G (a + v) := Γ.G.add ga (show Cvx v from cv.congr)
  have reach {a b s} (p : Γ.G a) (q : Γ.G b) (m : s ∈ Y.all.sec ↑(b - a)) : dm (hit M a b s).range = Mx.rk (Γ.R.act a b s) :=
    (congrArg ENNReal.toReal ((of.shows p).rank (f := hit M a b s) (of.shows q).ker (Γ.R.mul_one m) (of.comm p q m))).trans (ENNReal.toReal_ofReal (Mx.rk_nonneg _))
  have size {a} (p : Γ.G a) : dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a)) = Γ.R.dim a :=
    .trans (congrArg dm (LinearMap.range_eq_top.2 fun v => ⟨v, by simp [hit, Tests.Filtration.of_one, M.act_one]⟩).symm) (reach p p (Γ.R.one a))
  obtain ⟨ker, grow, small⟩ := h θ i a v low high cv.congr narrow.congr
  have le := Γ.rank_le ker cv.congr (s := s) (by rwa [add_sub_cancel_left] at m)
  have sum := Products.Rough.dim_map_eq_sub_dim_inf_ker (hit M a (a + v) s) ⊤
  rw [Submodule.map_top, top_inf_eq] at sum
  rw [Exact.off, ← Rk.ofReal_real, ← Rk.ofReal_real (Rk.ne_top ⊤ (hit M a (a + v) s).range), ← ENNReal.ofReal_add (by exact ENNReal.toReal_nonneg) (by exact ENNReal.toReal_nonneg)]
  refine ENNReal.ofReal_le_ofReal (show dm _ + ex _ _ ≤ _ from ?_)
  linarith only [le, sum, grow, small, size ga, size gb, reach ga gb m, Products.Rough.ex_of_le (le_top (a := (hit M a (a + v) s).range)), mul_le_mul_of_nonneg_left full (Γ.R.dim_nonneg a)]

end FormsAsCovers.Summit.Robustness.Values.Bed
