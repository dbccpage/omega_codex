import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Hulls.HullGrowth.Layers
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.BrunnMinkowski.Main
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.SingleScale.StableHulls

namespace SteinbergRankThree.Descent.Pads.Thin
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Family Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Hodge.Variety Ω} {𝓢} {𝓕 : Family V 𝓢} {w η θ ε Λ : ℝ}

theorem grows {p o : ℕ → Sys Ω × ℝ} {Y : ℕ → Sys Ω} (unit : ∀ n, 𝓕.unit n = 1) (w0 : 0 < w) (η0 : 0 < η) (e : 0 < ε) (y : 𝓕.Over Y)
    (pad : 𝓕.IsPad p) (last : 𝓕.IsPad o)
    (add : ∀ X, 𝓕.Over X → ∀ a ≥ 0, a ^ 2 ≤ 𝓕.hull X (a ^ 2) → (a + η) ^ 2 ≤ 𝓕.hull (X * Y) ((a + η) ^ 2))
    (sub : ∀ K σ c, 𝓕.HasShare K (fun n => (p n).1) σ → (∀ᶠ n in 𝓕.𝒰, (p n).1.size - (K n).size ≤ c * (p n).2 * (p n).1.rank) →
      w ^ 2 ≤ σ * 𝓕.hull K (w ^ 2) + c) :
    ∀ᶠ n in 𝓕.𝒰, ∀ K : Sys Ω, K.IsSub V.const (p n).1 → (w + η) ^ 2 - ε - (1 + η / w) ^ 2 * (((p n).1.size - K.size) / (p n).1.rank / (p n).2) ≤
      K.rank / (p n).1.rank * ((K * ((o n).1 * Y n)).hull V.const ((o n).2 * (w + η) ^ 2) / (o n).2) := by
  by_contra no
  simp only [← Ultrafilter.eventually_not, not_forall, exists_prop, not_le] at no
  obtain ⟨K, h⟩ := Filter.skolem.1 no
  obtain ⟨σ, k⟩ := exists_hasShare (h.mono fun _ => And.left)
  have s := k.sourced.mul y.sourced
  have t := k.share.mul ((last.over.sourced.mul s).tendsto_hullIn last.pos (sq_nonneg (w + η)))
  have low : σ * ((1 + η / w) ^ 2 * 𝓕.hull K (w ^ 2)) ≤ σ * 𝓕.hullIn ((fun n => (o n).1) * (K * Y)) (fun n => (o n).2) ((w + η) ^ 2) := by
    obtain rfl | z := k.nonneg.eq_or_lt
    · simp
    have x := k.over pad.over z
    refine mul_le_mul_of_nonneg_left ((mul_hull_le x y (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) fun u m X x full => ?_).trans
      (last.hull_le (x.mul y) (sq_nonneg _))) z.le
    obtain ⟨a, a0, rfl⟩ : ∃ a ≥ 0, a ^ 2 = u := ⟨_, Real.sqrt_nonneg u, Real.sq_sqrt m.1⟩
    have le : a ≤ w := (sq_le_sq₀ a0 w0.le).1 m.2
    grw [← hull_mono (x.mul y) (sq_nonneg (a + η)) (by gcongr), ← add X x a a0 full, ← mul_pow]
    gcongr
    linear_combination (norm := (apply le_of_eq; field)) η / w * le
  generalize σ * 𝓕.hullIn _ _ _ = b at t low
  have := sub K σ (((w + η) ^ 2 - b - ε / 2) / (1 + η / w) ^ 2) k (by
    filter_upwards [h, pad.over, pad.pos, t.eventually_const_le (sub_lt_self b (half_pos e))] with n h x z t
    simp only [unit, one_pow, mul_one, Pi.mul_apply, mul_left_comm (o n).1] at t
    rw [← div_le_iff₀ x.pos, ← div_le_iff₀ z, le_div_iff₀ (by positivity)]
    linarith [h.2])
  refine e.not_ge ?_
  linear_combination (norm := (apply le_of_eq; field)) 2 * ((1 + η / w) ^ 2 * this + low)

variable (tame : V.IsTame)
include tame

theorem eventually_full (unit : ∀ n, 𝓕.unit n = 1) (z : 0 < w) : ∀ᶠ p in 𝓕.pads fun _ => w,
    𝓕.IsPad p ∧ w ^ 2 ≤ 𝓕.hull (fun n => (p n).1) (w ^ 2) ∧ 𝓕.Steady (fun n => (p n).1) fun n => (p n).2 := by
  rw [show (fun _ => w) = (w * 𝓕.unit ·) by simp [unit]]
  filter_upwards [𝓕.eventually_isPad z, 𝓕.pad_full z, hullIn_eq_const tame (V.width_over V.width_one) z, eventually_steady z] with p a b c d
  exact ⟨a, b.trans_eq (by simpa using c _ (sq_nonneg w)), by simpa using d (B := 1) Family.Over.one (by simp)⟩

theorem eventually_grow (sharp : V.IsSharp) (w0 : 0 < w) (η0 : 0 < η) (θ0 : 0 < θ) (e : 0 < ε) : ∀ᶠ p in V.pads w, ∀ᶠ q in V.pads η, ∀ᶠ o in V.pads θ,
    ∀ K : Sys Ω, K.IsSub V.const p.1 → (w + η) ^ 2 - ε - (1 + η / w) ^ 2 * ((p.1.size - K.size) / p.1.rank / p.2) ≤
      K.rank / p.1.rank * ((K * (o.1 * q.1)).hull V.const (o.2 * (w + η) ^ 2) / o.2) := by
  have unit : ∀ n, (single sharp).unit n = 1 := fun _ => rfl
  refine (eventually_const (f := ((single sharp).𝒰 : Filter ℕ))).1 ?_
  apply eventually_of_pads
  filter_upwards [eventually_full tame unit w0] with p ⟨a, full, steady⟩
  refine eventually_of_pads ?_
  filter_upwards [eventually_full tame unit η0] with q ⟨b, full', _⟩
  exact eventually_of_pads ((eventually_full tame unit θ0).mono fun o c => grows unit w0 η0 e b.over a c.1
    (fun X x a z h => le_hull_mul sharp tame x b.over z η0.le h full') fun K σ c k h => full.trans (steady (sq_nonneg w) k (by simpa [unit] using h)))

end SteinbergRankThree.Descent.Pads.Thin
