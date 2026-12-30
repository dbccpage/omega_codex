import Gln.GaussianModel.RankTwo.Multipliers.Nagata.HammingIdeal
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.SmallBalls.CommonDivisors

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Surf Nagata

variable {K L : Ground} {O : Origin₃ K} {B : Ball} {u k : ℕ → ℕ} {t : ℝ}

namespace Origin₃.Proper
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

end Origin₃.Proper
end RankTwoForms
