import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.Real.Lemmas

namespace RankTwoForms
open Filter Topology

variable {I : Type*} {l : Filter I} {g g' : I → ℝ → ℝ} {u u' : ℝ → ℝ} {a b a' b' c θ : ℝ}

structure Depths (l : Filter I) (g : I → ℝ → ℝ) (u : ℝ → ℝ) (a b : ℝ) : Prop where
  tendsto {θ : ℝ} : 0 < θ → Tendsto (g · θ) l (𝓝 (u θ))
  bot_le {θ : ℝ} : 0 < θ → a ≤ u θ
  le_top {θ : ℝ} : 0 < θ → u θ ≤ b
  zero : Tendsto u (𝓝[>] 0) (𝓝 a)
  atTop : Tendsto u atTop (𝓝 b)

namespace Depths
variable (h : Depths l g u a b)
include h

protected theorem add (k : Depths l g' u' a' b') : Depths l (fun i θ => g i θ + g' i θ) (fun θ => u θ + u' θ) (a + a') (b + b') :=
  ⟨fun p => (h.tendsto p).add (k.tendsto p), fun p => add_le_add (h.bot_le p) (k.bot_le p), fun p => add_le_add (h.le_top p) (k.le_top p),
    h.zero.add k.zero, h.atTop.add k.atTop⟩

protected theorem sub {r : I → ℝ} (k : Tendsto r l (𝓝 c)) : Depths l (fun i θ => g i θ - r i) (fun θ => u θ - c) (a - c) (b - c) :=
  ⟨fun p => (h.tendsto p).sub k, fun p => sub_le_sub_right (h.bot_le p) c, fun p => sub_le_sub_right (h.le_top p) c,
    h.zero.sub_const c, h.atTop.sub_const c⟩

protected theorem congr (e : ∀ θ, 0 < θ → u θ = u' θ) (x : a = a') (y : b = b') : Depths l g u' a' b' := by
  subst x y
  exact ⟨fun p => e _ p ▸ h.tendsto p, fun p => e _ p ▸ h.bot_le p, fun p => e _ p ▸ h.le_top p,
    h.zero.congr' (eventually_nhdsWithin_of_forall e), h.atTop.congr' ((eventually_gt_atTop 0).mono e)⟩

theorem eventually_atTop {ε} (p : 0 < ε) : ∀ᶠ θ in Filter.atTop, ∀ᶠ i in l, |g i θ - b| < ε := by
  filter_upwards [h.atTop.eventually (eventually_abs_sub_lt b p).eventually_nhds, eventually_gt_atTop 0] with θ e q using (h.tendsto q).eventually e

theorem eventually_zero {ε} (p : 0 < ε) : ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ i in l, |g i θ - a| < ε := by
  filter_upwards [h.zero.eventually (eventually_abs_sub_lt a p).eventually_nhds, self_mem_nhdsWithin] with θ e q using (h.tendsto q).eventually e

variable [l.NeBot]

theorem le_top_of (p : 0 < θ) (e : ∀ᶠ i in l, c ≤ g i θ) : c ≤ b := (ge_of_tendsto (h.tendsto p) e).trans (h.le_top p)

theorem bot_le_of (p : 0 < θ) (e : ∀ᶠ i in l, g i θ ≤ c) : a ≤ c := (h.bot_le p).trans (le_of_tendsto (h.tendsto p) e)

theorem top_le_of (e : ∀ θ > 0, ∀ᶠ i in l, g i θ ≤ c) : b ≤ c :=
  le_of_tendsto h.atTop ((eventually_gt_atTop 0).mono fun θ p => le_of_tendsto (h.tendsto p) (e θ p))

theorem le_bot_of (e : ∀ θ > 0, ∀ᶠ i in l, c ≤ g i θ) : c ≤ a :=
  ge_of_tendsto h.zero (eventually_nhdsWithin_of_forall fun θ p => ge_of_tendsto (h.tendsto p) (e θ p))

protected theorem top_le_iff : b ≤ c ↔ ∀ θ > 0, ∀ ε > 0, ∀ᶠ i in l, g i θ ≤ c + ε :=
  ⟨fun e _ p _ q => (h.tendsto p).eventually_le_const (by linarith [h.le_top p]),
    fun e => le_of_forall_pos_le_add fun ε q => h.top_le_of fun θ p => e θ p ε q⟩

protected theorem le_bot_iff : c ≤ a ↔ ∀ θ > 0, ∀ ε > 0, ∀ᶠ i in l, c ≤ g i θ + ε :=
  ⟨fun e _ p ε q => ((h.tendsto p).add_const ε).eventually_const_le (by linarith [h.bot_le p]),
    fun e => le_of_forall_sub_le fun ε q => h.le_bot_of fun θ p => by simpa using e θ p ε q⟩

protected theorem le_top_iff : c ≤ b ↔ ∀ ε > 0, ∃ θ > 0, ∀ᶠ i in l, c ≤ g i θ + ε := by
  refine ⟨fun e ε q => ?_, fun e => le_of_forall_sub_le fun ε q => let ⟨θ, p, e⟩ := e ε q; h.le_top_of p (by simpa using e)⟩
  obtain ⟨θ, p, k⟩ := ((eventually_gt_atTop 0).and (h.eventually_atTop q)).exists
  exact ⟨θ, p, k.mono fun i k => by linarith [(abs_lt.1 k).1]⟩

protected theorem bot_le_iff : a ≤ c ↔ ∀ ε > 0, ∃ θ > 0, ∀ᶠ i in l, g i θ ≤ c + ε := by
  refine ⟨fun e ε q => ?_, fun e => le_of_forall_pos_le_add fun ε q => let ⟨θ, p, e⟩ := e ε q; h.bot_le_of p e⟩
  obtain ⟨θ, p, k⟩ := (eventually_mem_nhdsWithin.and (h.eventually_zero q)).exists
  exact ⟨θ, p, k.mono fun i k => by linarith [(abs_lt.1 k).2]⟩

theorem top_le_iff_tendsto (n : c ≤ a) : b ≤ c ↔ ∀ θ > 0, Tendsto (g · θ) l (𝓝 c) :=
  ⟨fun e _ p => ((h.le_top p).trans e).antisymm (n.trans (h.bot_le p)) ▸ h.tendsto p,
    fun e => h.top_le_iff.2 fun θ p _ q => (e θ p).eventually_le_const (by linarith)⟩

theorem le_bot_iff_tendsto (n : b ≤ c) : c ≤ a ↔ ∀ θ > 0, Tendsto (g · θ) l (𝓝 c) :=
  ⟨fun e _ p => ((h.le_top p).trans n).antisymm (e.trans (h.bot_le p)) ▸ h.tendsto p,
    fun e => h.le_bot_iff.2 fun θ p ε q => ((e θ p).add_const ε).eventually_const_le (by linarith)⟩

end Depths
end RankTwoForms
