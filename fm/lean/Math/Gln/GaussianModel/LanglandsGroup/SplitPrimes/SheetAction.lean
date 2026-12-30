import Gln.GaussianModel.LanglandsGroup.Lattice.Main
import Gln.GaussianModel.LanglandsGroup.LowPoint.Main

namespace LanglandsGroupTheory.Split
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Rules Filter Topology MeasureTheory
open GaussianFoundations.Probe (Separate)
open Low (bump_add bump_pullback)

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {ι α : Type} [Finite ι] {φ χ : Z → ℝ} {g u : Z}

theorem pullback_of_pos (h : Z.pos g = 0) (φ : Z → ℝ) : Z.pullback g φ = fun z => φ (g * z) := by ext; simp [Flow.pullback, Flow.exp, h]

theorem bump_min (h : IsBump φ) (p : 0 ≤ χ) (c : Continuous χ) : IsBump (φ ⊓ χ) :=
  ⟨le_inf h.nonneg p, h.continuous.min c, h.compact.mono fun z n e => n (by simpa [e] using p z)⟩

structure Spaced (ψ : α → Z → ℝ) : Prop where
  bump (k) : IsBump (ψ k)
  eq {k k' z z'} : ψ k z ≠ 0 → ψ k' z' ≠ 0 → Z.pos z = Z.pos z' → k = k'

variable {M : Cover Θ Z} (S : Low M) {ψ : α → Z → ℝ}

theorem Spaced.pull (h : Spaced ψ) (u : Z) : Spaced fun k => Z.pullback u (ψ k) :=
  ⟨fun k => bump_pullback (h.bump k) u, fun a b e => h.eq (right_ne_zero_of_mul a) (right_ne_zero_of_mul b) (by rw [Z.pos_mul, Z.pos_mul, e])⟩

theorem Spaced.add_pull (h : Spaced ψ) (p : Z.pos g = 0) : Spaced fun k => ψ k + Z.pullback g (ψ k) := by
  have key {k z} (n : (ψ k + Z.pullback g (ψ k)) z ≠ 0) : ∃ w, ψ k w ≠ 0 ∧ Z.pos w = Z.pos z := by
    by_cases e : ψ k z = 0
    · exact ⟨g * z, by simpa [pullback_of_pos p, e] using n, by simp [Z.pos_mul, p]⟩
    · exact ⟨z, e, rfl⟩
  refine ⟨fun k => bump_add (h.bump k) (bump_pullback (h.bump k) g), fun a b e => ?_⟩
  obtain ⟨w, a, x⟩ := key a
  obtain ⟨w', b, y⟩ := key b
  exact h.eq a b (by rw [x, y, e])

theorem separate (h : Spaced ψ) : Separate fun k => S.J (ψ k) := by
  refine ⟨fun k => S.J_nonneg (h.bump k), fun i j n => ?_⟩
  have : ψ i ⊓ ψ j = 0 := funext fun z => by
    by_cases e : ψ i z = 0
    · simpa [e] using (h.bump j).nonneg z
    · simpa [not_not.1 fun e' => n (h.eq e e' rfl)] using (h.bump i).nonneg z
  simp only [← S.J_inf (h.bump i) (h.bump j), this, S.J_zero, map_zero]

variable [Integers.Large L] [Fintype α] {Y : α → L.Sub ι} (y : ∀ k, Neutral (Y k)) (h : Spaced ψ)
include y h

theorem step_mem (a : ℝ) : M.field (latStep Y (fun k => S.J (ψ k)) a) :=
  (latStep_act M y (separate S h) (separate S (h.pull 1)) (fun k => S.divMap (h.bump k) 1) a).1

theorem act_step (u : Z) (a : ℝ) : M.act u (latStep Y (fun k => S.J (ψ k)) a) = latStep Y (fun k => S.J (Z.pullback u (ψ k))) (Z.exp u * a) :=
  (latStep_act M y (separate S h) (separate S (h.pull u)) (fun k => S.divMap (h.bump k) u) a).2

theorem steady (a : ℝ) : Steady M (latStep Y (fun k => S.J (ψ k)) a) := by
  intro η pos
  have b k := (y k).1
  have sum := IsBump.sum .univ h.bump
  have bump {ε : ℝ} (p : 0 < ε) : IsBump ((∑ k, ψ k) ⊓ fun _ => ε) := bump_min sum (fun _ => p.le) continuous_const
  have small : Tendsto (fun ε => mass ((∑ k, ψ k) ⊓ fun _ => ε)) (𝓝[>] 0) (𝓝 (∫ _ : Z, 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence (∑ k, ψ k) ?_ ?_ sum.profile.integrable (.of_forall fun z => ?_)
    · exact eventually_mem_nhdsWithin.mono fun ε p => (bump p).continuous.aestronglyMeasurable
    · exact eventually_mem_nhdsWithin.mono fun ε p => .of_forall fun z => (Real.norm_of_nonneg ((bump p).nonneg z)).trans_le inf_le_left
    · exact ((continuous_const.min continuous_id).tendsto' 0 0 (min_eq_right (sum.nonneg z))).mono_left nhdsWithin_le_nhds
  have near : Tendsto (fun ε => a - mass ((∑ k, ψ k) ⊓ fun _ => ε)) (𝓝[>] 0) (𝓝[≤] a) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using small.const_sub a, eventually_mem_nhdsWithin.mono fun ε p => sub_le_self _ (integral_nonneg (bump p).nonneg)⟩
  obtain ⟨ε, l, p : 0 < ε⟩ := ((((continuous_rk.tendsto _).comp ((tendsto_latStep b (separate S h) a).comp near)).eventually_le_const
    (lt_add_of_pos_right _ pos)).and eventually_mem_nhdsWithin).exists
  have close k : ∀ᶠ g in 𝓝 (1 : Z), ∀ z, ψ k z ≤ ψ k (g * z) + ε := by
    obtain ⟨δ, d, u⟩ := Metric.uniformContinuous_iff.1 ((h.bump k).compact.uniformContinuous_of_continuous (h.bump k).continuous) ε p
    filter_upwards [Metric.ball_mem_nhds _ d] with g m z
    linarith [(abs_sub_lt_iff.1 (@u (g * z) z (by simpa using (dist_mul_right g 1 z).trans_lt m))).2]
  refine ⟨_, l, ((continuous_subtype_val.tendsto (1 : Z.ker)).eventually (eventually_all.2 close)).mono fun g u => ?_⟩
  rw [act_step S y h, Flow.exp, Z.mem_ker.1 g.2, Real.exp_zero, one_mul, Function.comp_apply, ← S.degree_eq_mass (bump p)]
  refine latStep_le_of_le b (separate S h) (separate S (h.pull g)) (S.J_nonneg (bump p)) (fun k => ?_) a
  rw [← S.J_add (bump_pullback (h.bump k) g) (bump p)]
  refine S.J_mono (h.bump k) (bump_add (bump_pullback (h.bump k) g) (bump p)) fun z => ?_
  rw [pullback_of_pos (Z.mem_ker.1 g.2), Pi.add_apply, Pi.inf_apply, add_min]
  exact le_min (le_add_of_nonneg_of_le ((h.bump k).nonneg _) (Finset.single_le_sum (fun k _ => (h.bump k).nonneg) (Finset.mem_univ k) z)) (u k z)

end LanglandsGroupTheory.Split
