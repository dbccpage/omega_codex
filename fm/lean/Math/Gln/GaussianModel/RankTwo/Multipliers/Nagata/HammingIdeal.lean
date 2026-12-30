import Gln.GaussianModel.RankTwo.Multipliers.Nagata.SubsystemInclusion
import Gln.GaussianModel.RankTwo.Multipliers.Jets.LineBundles

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Surf Nagata

variable {K L : Ground} {O : Origin K} {B : Ball} {u k : ℕ → ℕ} {t : ℝ}

namespace Nagata
variable (top : Tendsto u 𝒩 atTop) {X : Sys (Fun K.k)}
include top

theorem tendsto_self : Tendsto (fun n => (u n / u n : ℝ)) 𝒩 (𝓝 1) := tendsto_const_nhds.congr' ((top.eventually_gt_atTop 0).mono fun n h => by simp [h.ne'])

theorem tendsto_quot (h : Tendsto (fun n => (k n / u n : ℝ)) 𝒩 (𝓝 t)) (r : ℕ) : Tendsto (fun n => ((k n / r : ℕ) / u n : ℝ)) 𝒩 (𝓝 (t / r)) := by
  have := (h.div_const r).sub (tendsto_bdd_div_atTop_nhds_zero (.of_forall fun n => Int.fract_nonneg (k n / r : ℝ)) (.of_forall fun _ => (Int.fract_lt_one _).le)
    (tendsto_natCast_atTop_atTop.comp top))
  refine (sub_zero (t / r) ▸ this).congr fun n => ?_
  rw [div_right_comm, Function.comp, ← sub_div, Int.self_sub_fract, ← natCast_floor_eq_intCast_floor (by positivity), Nat.floor_div_eq_div]

theorem rational_pow (x : K.S.Fixed X) : (fam K u).Rational fun n => X ^ u n := (x.converges_pow top (tendsto_self top)).2.rational

theorem hasTerms_pow (x : K.S.Fixed X) : HasTerms ((fam K u).cls fun n => X ^ u n) fun _ => K.S.cls X := by simpa using HasTerms.pow top x (tendsto_self top)

theorem HasTerms.vol_eq {ξ α} (x : HasTerms ξ fun _ => α) : (fam K u).vol ξ = dot α α / 2 := by rw [Varieties.vol_eq_dot, x.dot_eq top x]

end Nagata

namespace Origin.Proper
variable (h : O.Proper B) (z : Centre K L)
include h

theorem rest_induction {P : L.S.SystemClass₂ → Prop} (closed : IsClosed {α | P α}) (of : ∀ W (r : ℕ), L.S.Fixed W → 0 < r →
    (∀ u : ℕ → ℕ, Tendsto u 𝒩 atTop → L.S.V.family.Covers (fun n => (O.ham z B (u n)).sub) fun n => W ^ (u n / r)) → P ((r : ℝ)⁻¹ • L.S.cls W)) : P (O.rest z B) :=
  closed.closure_subset <| Metric.mem_closure_iff.2 fun _ e =>
    let ⟨W, r, w, p, d, c⟩ := h.exists_covers z (half_pos e)
    ⟨_, of W r w p c, by rw [dist_eq_norm']; linarith⟩

variable (top : Tendsto u 𝒩 atTop)
include top

theorem over_sub : (fam L k).Over fun n => (O.ham z B (u n)).sub := (h.converges_hamming z top).1.over

theorem hasTerms_sub : HasTerms ((fam L u).cls fun n => (O.ham z B (u n)).sub) fun _ => O.rest z B :=
  (HasTerms.cls (h.converges_hamming z top)).limit ((h.tendsto_cls z).comp top)

theorem le_hull_sub {X α Λ} (x : (fam L u).Line X) (a : HasTerms ((fam L u).cls X) fun _ => α) (l : 0 ≤ Λ) :
    min (dot (α + O.rest z B) (α + O.rest z B) / 2) Λ ≤ (fam L u).hull (X * fun n => (O.ham z B (u n)).sub) Λ :=
  h.rest_induction z (P := fun β => min (dot (α + β) (α + β) / 2) Λ ≤ _) (isClosed_le (by fun_prop) continuous_const) fun W j w p c => by
    have q := one_div (j : ℝ) ▸ tendsto_quot top (tendsto_self top) j
    have line := w.fixed_line top q
    rw [← (a.add (.pow top w q)).vol_eq top, ← Varieties.cls_mul x.rational line.rational, ← (x.mul line).hull_eq l]
    exact (Varieties.Covers.mul_left (𝓕 := fam L u) (c u top) x.over).hull_le (x.over.mul (h.over_sub z top)) (x.mul line).over l

end Origin.Proper
end RankTwoForms
