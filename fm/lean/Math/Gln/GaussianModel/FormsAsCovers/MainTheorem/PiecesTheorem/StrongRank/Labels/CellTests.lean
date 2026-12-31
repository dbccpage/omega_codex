import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.EventualDensityMeans
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.EventualTermsOfStage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Twist.Values
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.ProductInHeart

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit
open Grand.Limit Filter Topology Products Products.Lat Strong
open Products.Generic (Site)

section
variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (Summit.convex P).Convex} {𝒯 : Deg H → Set (Transport.Test H)}

theorem Strong.HasNorm.scaled {U 𝒟 b a} {c : ℝ} (norm : HasNorm X 𝒯 U 𝒟 b a) (pos : 0 < c) : HasNorm X (fun h => (c • ·) '' 𝒯 h) U 𝒟 b (c * a) := fun r p _ q ε z =>
  (norm r p q (ε / c) (div_pos z pos)).mono fun _ k => k.mono fun _ le _ _ _ _ _ E h _ o u s on => Set.forall_mem_image.2 fun τ m => by
    grw [LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos pos, le o u s on τ m]; exact le_of_eq (by field_simp)

theorem Strong.norm_cutoff {ρ c x b : ℝ} (h : |ρ| ≤ 1) (le : |c * x| ≤ b) : ‖c * (ρ * x)‖ ≤ b := by grw [Real.norm_eq_abs, mul_left_comm, abs_mul, h, one_mul, le]

theorem Strong.sum_twists (θ : Transport.Test H) (Q : Y.Cx H) {h : Deg H} (cv : IsConvex h.1) (o) (k : ℕ) :
    ∑ r, Summit.Generic.twistWeights d k r * θ (Rough.shift (o + (k + r.1) • h) Q.obj.chi) = θ (Rough.shift o Q.obj.chi) := by
  have step (n : ℕ) (χ : Deg H → ℝ) : (fwdDiff 1)^[n] (fun j : ℕ => θ (Rough.shift (o + j • h) χ)) = fun j => θ (Rough.shift (o + j • h) ((fwdDiff h)^[n] χ)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact funext fun j => (θ.map_sub ..).symm.trans (congrArg θ (funext fun a => congrArg ((fwdDiff h)^[n] χ · - _) (by module)))
  have := (Summit.Generic.exists_weights d k).choose_spec (fun j : ℕ => θ (Rough.shift (o + j • h) Q.obj.chi))
    (by rw [step, Robustness.Exact.diff_chi (A := Y.all.rich H) cv Q]; simp only [map_zero]; rfl)
  rw [zero_smul, add_zero, ← Summit.Generic.twistWeights_def] at this; exact this.symm

end

namespace Main.Choices
open Fibres (polars)
open Real (exp)
variable {G : Given} (C : Choices G) [C.HasGrids] (a : Fin 2 → signs) (k : Option (Fin 2))

def meanTest (H) (w : Prime.Weight C.Λ) (ρ : C(w.zone.Space, ℝ)) (μ : MeasureTheory.Measure w.zone.Space) [MeasureTheory.IsFiniteMeasure μ] (j : ℕ) : Transport.Test (P := C.Top) H where
  toFun χ := ∫ v, ρ v * C.density a k j H χ ((C.tower.towerLevels.C j).q (w.graph v)) ∂μ
  map_add' x y := by
    have cont (χ) := ρ.continuous.mul ((C.continuous_density a k j H χ).comp ((C.tower.towerLevels.C j).q.2.comp w.graph.2))
    rw [map_add]; exact (congrArg (MeasureTheory.integral μ) (funext fun v => mul_add (ρ v) _ _)).trans (MeasureTheory.integral_add (Prime.integrable (cont x)) (Prime.integrable (cont y)))
  map_smul' t x := by rw [map_smul]; exact (congrArg (MeasureTheory.integral μ) (funext fun v => mul_left_comm (ρ v) t _)).trans (MeasureTheory.integral_const_mul ..)

def scaledDominatedCellTests (y K c : ℝ) (H : (Summit.convex C.Top).Convex) (h : Deg H) := (c • ·) '' dominatedTests (corners C.top (C.allDensities a k y H) K) h

theorem exists_cellNorm (y K : ℝ) {t : ℚ≥0} (t0 : 0 < t) (t1 : t ≤ 1) : ∃ A > 0, ∀ Q : Fin 2 → C.T.P → ℝ,
    (∀ i, k.getD i = i → ∃ U, Fibres.Polytope.Exceeds C.total (C.fast + ∑ j, ![C.slow] j) majorant U (Q i)) → ∀ᶠ H in polars C.Top, C.top.IsBig H.1 →
      ∀ ⦃b : Deg H⦄, b.1 = C.poles → ∀ c > 0, HasNorm C.top (C.scaledDominatedCellTests a k y K c H) (C.onSides ((t : ℝ) • Q ·) k) ∅ b (c * A) := by
  have pos : (0 : ℝ) < t := mod_cast t0
  obtain ⟨A, A0, strong⟩ := C.exists_strong_all a k y (K := (t : ℝ)⁻¹) ((one_le_inv₀ pos).2 (mod_cast t1))
  have := Transport.cost_twist_constant_pos C.dim K
  exact ⟨A * Transport.cost C.dim K + 1, by positivity, fun Q exceeds => (strong ((t : ℝ) • Q ·) (by simpa only [inv_smul_smul₀ pos.ne'] using exceeds)).mono
    fun H norm big b e c c0 => (((norm big e).corners A0 K).dominatedTests (by positivity)).scaled c0⟩

namespace Frame
variable {C k} {Q : Fin 2 → C.T.P → ℝ} {H : (Summit.convex C.Top).Convex} (F : C.Frame Q H) {W : Stage F.frame} (S : Site W) {b : Deg H}

theorem mem_scaledDominatedCellTests {n j} {h o : Deg H} {x y t r s K c : ℝ} {w : Prime.Weight C.Λ} {μ} [MeasureTheory.IsProbabilityMeasure μ] {ρ : C(w.zone.Space, ℝ)}
    (cutoff : ∀ v, |ρ v| ≤ 1) (x0 : 0 < x) (y0 : 0 < y) (t0 : 0 < t)
    (legs : IsConvex (h - (x • F.frame.deg (S.L.up 1) n + y • F.frame.deg (Dir.slow.by 1) n)).1) (lines : ∀ i, k.getD i = i → IsConvex (h.1 - (t * F.N n) • C.farPoints i))
    (le : |r| ≤ x * y * t ^ (C.factorParameters a k).lines.length / 4 * W.unit n) (slab : ∀ z ∈ tsupport w.ψ, |GaussianFoundations.Flow.pos _ z| ≤ s) (dom : Transport.Dom (C.top.self.all.rich H) (K • h) o) :
    c • (r * (F.area S n * F.N n ^ (C.factorParameters a k).lines.length)) • (C.meanTest a k H w ρ μ j ∘ₗ Rough.shift o) ∈ C.scaledDominatedCellTests a k s K c H h := by
  refine ⟨_, fun χ b _ all => ?_, rfl⟩
  have := MeasureTheory.norm_integral_le_of_norm_le_const (μ := μ) (.of_forall fun v => Strong.norm_cutoff (cutoff v)
    (c := r * (F.area S n * F.N n ^ (C.factorParameters a k).lines.length)) (x := C.density a k j H (Rough.shift o χ) ((C.tower.towerLevels.C j).q (w.graph v))) (all _ ⟨_, F.mem_all a S (j := j)
    (σ := (C.tower.towerLevels.C j).q (w.graph v)) x0 y0 t0 legs lines le (w.pos_graph _ slab v), o, dom, rfl⟩))
  rw [MeasureTheory.probReal_univ, mul_one] at this
  exact (congrArg abs (MeasureTheory.integral_const_mul ..)).ge.trans this

omit [C.HasGrids] in
theorem legs_le (e : b.1 = C.poles) {n} {t : ℝ} (x : t ≤ S.L.f * (legUnit * F.N' n)) (y : t ≤ legUnit * F.N n) :
    IsConvex (F.frame.deg (S.L.up 1) n + F.frame.deg (Dir.slow.by 1) n - t • b).1 := by
  replace y : t ≤ legUnit * ⌈exp (F.L n / 9)⌉₊ * F.N n := by
    have := legUnit_pos; have := (F.pos n).1; grw [← Nat.one_le_ceil_iff.2 (Real.exp_pos _), Nat.cast_one, mul_one, y]
  refine (congrArg IsConvex ?_).mp (Divisors.add_mem (Divisors.smul_mem (sub_nonneg.2 x) C.convex_legs.1) (Divisors.smul_mem (sub_nonneg.2 y) C.convex_legs.2))
  simp only [Leg.up, Lat.Frame.deg_by, Lat.Frame.dir, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower, F.fast, F.slow,
    show b.1 = C.fast ∘ C.place 0 + C.slow ∘ C.place 0 from e.trans (congrArg (· ∘ C.place 0) C.poles_add)]
  push_cast; module

omit [C.HasGrids] in
theorem exists_long (e : b.1 = C.poles) (n) : ∃ t : ℝ, IsConvex (t • (F.frame.deg (S.L.up 1) n + F.frame.deg (Dir.slow.by 1) n) - b).1 := by
  obtain ⟨t, pos, x, y⟩ := (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds ((eventually_le_nhds (mul_pos (NNRat.cast_pos.2 S.L.pos) (mul_pos legUnit_pos (F.pos n).2.1))).and
    (eventually_le_nhds (mul_pos legUnit_pos (F.pos n).1)))) (f := 𝓝[>] (0 : ℝ))).exists
  refine ⟨t⁻¹, ?_⟩
  rw [← inv_smul_smul₀ (Set.mem_Ioi.1 pos).ne' b, ← smul_sub t⁻¹ _ (t • b)]; exact (F.legs_le S e x y).const_mul (inv_pos.2 (Set.mem_Ioi.1 pos)).le

omit [C.HasGrids] in
theorem isTall (e : b.1 = C.poles) {h : F.ι → Deg H} {γ : ℕ → ℝ} (pos : ∀ L, 0 < γ L) (round : ∀ᶠ n in F.frame.𝒰, IsConvex (h n - γ (F.L n) • Tests.Space.polar H).1) :
    DominatesPolarisation F.frame b fun n => h n + (F.frame.deg (S.L.up 1) n + F.frame.deg (Dir.slow.by 1) n) := fun q late => by
  have f0 : (0 : ℝ) < S.L.f := mod_cast S.L.pos
  have := legUnit_pos
  filter_upwards [round, F.between.1.eventually_le_const f0, F.lim.eventually (p := fun x => q (γ x.1) (legUnit / γ x.1 * x.2))
    (eventually_curry_iff.2 (.of_forall fun L => (tendsto_id.const_mul_atTop (div_pos this (pos L))).eventually (late _ (pos L))))] with n round le k
  refine ⟨_, _, k, (congrArg (IsConvex ·.1) (show _ + _ = (_ : Deg H) by have := pos (F.L n); match_scalars <;> field_simp)).mp
    (show IsConvex (h n - γ (F.L n) • Tests.Space.polar H + (_ - (legUnit * F.N n) • b)).1 from round.add (F.legs_le S e ?_ le_rfl))⟩
  grw [(div_le_iff₀ (F.pos n).2.1).1 le, mul_left_comm]

end Frame
end Main.Choices
end FormsAsCovers.Summit
