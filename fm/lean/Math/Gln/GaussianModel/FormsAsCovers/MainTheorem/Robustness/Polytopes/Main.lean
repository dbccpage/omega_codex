import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.GenericChain
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.FibreIntersection

namespace FormsAsCovers.Summit.Robustness.Polytopes
open Grand Grand.Limit FormsAsCovers.Graph Filter Topology
open FormsAsCovers.Blur.Hodge (IsGeneric height divisor)
open FormsAsCovers.Blur.True (special)
open scoped Pointwise

variable {P : Type} {n d : ℕ} [HasField n] [Meets d P] (X : Model P (d + 1)) (c : P → Chain n)

noncomputable abbrev point : Graph.Cycle P := cl (c · |>.z) * cl (c · |>.mirror.z)

structure IsShtukas : Prop where
  vol : X.vol = FormsAsCovers.Tests.volume
  weak : X.weak = Graph.weak
  units : FormsAsCovers.Tests.Flat.IsUnits c
  areLegs : AreLegs (c · |>.z) (c · |>.mirror.z)
  generic : ∀ᶠ p in along (point c), IsGeneric (c p)
  le_height : ∃ C > 0, ∀ᶠ p in along (point c), Graph.weak p ≤ C * height 1 (c p)

namespace IsShtukas
variable {X c} (h : IsShtukas X c) {A B : P → ℝ}
include h

theorem atMost (a : IsDivisor A) (b : IsDivisor B) (le : ∀ p, IsGeneric (c p) → A p ≤ B p) : X.AtMost (legs c) A B :=
  h.areLegs.atMost h.vol a b (h.generic.mono le)

theorem convex_legs : IsConvex (legs c) := (h.areLegs.poly.1.add h.areLegs.poly.2).convex

theorem tendsto_vol (A) : Tendsto (fun N : ℝ => X.vol (A + N • legs c) / N ^ 2) atTop (𝓝 (volOn (point c) A)) :=
  h.vol ▸ tendsto_volume h.areLegs.dim h.areLegs.square.1 h.areLegs.square.2 A

variable [NeZero n] (Θ : Thetas n)

theorem le_translate : ∃ S ∈ 𝓝 1, ∀ a > (0 : ℝ), ∀ᶠ j in atTop, ∀ g ∈ S, g ∈ special n → ∀ i, g = 1 ∨ 1 ≤ i → ∀ m,
    X.AtMost (legs c) (Θ.Q c m) (hull c (Θ.γ 0) (g • Θ.Φ j) + a • Θ.div c j i) :=
  (Θ.exists_le_translate c).imp fun _ => .imp_right fun k a z => (k a z).mono fun j k g near s i o m => h.atMost (Θ.isHull h.units m).convex.isDivisor
    ((isHull_hull h.units (Θ.finite j).smul_set (Θ.nonempty j).smul_set _).add ((Θ.isHull h.units j).smul z.le)).convex.isDivisor (k g near s i o m)

theorem eventually_atMost_add_smul_div {a : ℝ} (z : 0 < a) : ∀ᶠ j in atTop, ∀ i m, X.AtMost (legs c) (Θ.Q c m) (Θ.Q c j + a • Θ.div c j i) :=
  let ⟨_, near, k⟩ := h.le_translate Θ
  (k a z).mono fun j k i m => by simpa only [one_smul] using k 1 (mem_of_mem_nhds near) (one_mem _) i (.inl rfl) m

theorem div_nonneg : ∀ᶠ j in atTop, ∀ i, X.AtMost (legs c) 0 (Θ.div c j i) := (Θ.le_div c).mono fun j k i =>
  h.atMost .zero (Θ.isHull h.units j).convex.isDivisor fun p g => nonneg_of_mul_nonneg_right (((Θ.mem i).1.divisor_nonneg _).trans (k i p g)) two_pos

theorem le_majorant : ∃ C > (0 : ℝ), ∀ m, X.AtMost (legs c) (Θ.Q c m) (C • majorant) := by
  obtain ⟨j, k⟩ := (h.eventually_atMost_add_smul_div Θ one_pos).exists
  have q := Θ.isHull h.units j (γ := Θ.γ 0)
  obtain ⟨C, z, l⟩ := (q.add (q.smul zero_le_one)).convex.isDivisor.exists_le
  exact ⟨C, z, fun m => (k 0 m).mono fun p => le_max_of_le_left (sub_le_sub_left (le_of_abs_le (l p)) _)⟩

theorem tendsto_excess : ∃ C > (0 : ℝ), ∀ᶠ j in atTop, ∀ δ > (0 : ℝ), ∀ u, IsDivisor u → u ≤ δ • Graph.weak → ∀ x, Made IsPoly x →
    Tendsto (fun i => deg (cl (u - (δ * C) • Θ.div c j i)⁺ * (point c * x))) atTop (𝓝 0) := by
  obtain ⟨⟨C, z, le⟩, φ₀, m, e⟩ := And.intro h.le_height Θ.mixed
  obtain ⟨N, tail⟩ := eventually_atTop.1 (Blur.Equation.mixed_tail one_ne_zero m 1)
  refine ⟨32 * C, by positivity, (Θ.le_div c).mono fun j half δ y u a l x => ?_⟩
  have b (i) := (Θ.isHull h.units j (γ := Θ.γ i)).convex.isDivisor
  have pos := mul_pos y z
  refine tendsto_along h.areLegs.made (fun i => isDivisor_excess a ((b i).const_mul _)) (fun _ => posPart_nonneg _)
    (fun k => a.sub ((b (k + N)).const_mul (8 * (δ * C)))) ?_ fun k => (eventually_ge_atTop (k + N)).mono fun i o => h.generic.mono fun p g => max_le_max_right _ ?_
  · filter_upwards [le, h.generic] with p le g
    obtain ⟨k, s⟩ : ∃ k, height 1 (c p) / 4 ≤ divisor (c p) (Θ.γ (k + N)) := by
      obtain o | o := le_or_gt (height 1 (c p)) 0
      · exact ⟨0, le_trans (by linarith) ((Θ.mem _).1.divisor_nonneg _)⟩
      simp only [e]
      exact (((Blur.Equation.tendsto_mixed one_ne_zero m g).comp (tendsto_add_atTop_nat N)).eventually_const_le
        (by linarith [show height 1 (c p) ≤ _ from (Blur.Equation.Size.mixed one_ne_zero m).lower g])).exists
    exact ⟨k, by nlinarith [half (k + N) p g, show u p ≤ δ * _ from l p]⟩
  · have t := (tail _ le_add_self i o).1.divisor_nonneg (c p)
    rw [add_nsmul, one_nsmul, one_nsmul, ← e, ← e, g.proper.divisor_sub, g.proper.divisor_add] at t
    dsimp; nlinarith [half i p g, Θ.div_le c g j (k + N)]

theorem le_div : ∃ C > (0 : ℝ), ∀ᶠ j in atTop, ∀ δ > (0 : ℝ), ∀ u, IsDivisor u → u ≤ δ • Graph.weak →
    X.ExcessTendstoZero (legs c) atTop (fun _ => u) fun i => (δ * C) • Θ.div c j i := by
  obtain ⟨C, z, k⟩ := h.tendsto_excess Θ
  refine ⟨3 * C, by positivity, k.mono fun j k δ y u ⟨H, a⟩ l U big => ?_⟩
  replace big := big.smul (c := 3⁻¹) (by simp)
  obtain ⟨ε, ⟨x, x'⟩, pos, small⟩ := (((big.eventually_near a.convex_add).and (big.eventually_near a.convex)).and (Ioo_mem_nhdsGT y)).exists
  obtain ⟨⟨A, pA, nA⟩, B, pB, nB⟩ := And.intro (Meets.dense a.convex_add ε pos) (Meets.dense a.convex ε pos)
  replace x := (x A pA.convex (by simpa only [h.weak, abs_sub_comm] using nA)).2
  replace x' := (x' B pB.convex (by simpa only [h.weak, abs_sub_comm] using nB)).1
  have b (i) := (isHull_iff.2 pB).add ((Θ.isHull h.units j (γ := Θ.γ i)).smul (t := 3 * δ * C) (by positivity))
  refine (h.areLegs.excessTendstoZero_of_deg_tendsto_zero h.vol (l := atTop) (fun _ => pA.convex) (b · |>.convex) (fun V v r s => ?_) big).mono fun i e => e.mono fun N e =>
    ((x.add x').add e).mono fun p => ?_
  · refine (k (3 * δ) (by positivity) (A - B) (pA.convex.isDivisor.sub pB.convex.isDivisor) (fun p => ?_) _
      (made_mul (made_pow ((isHull_iff.2 pA).add v).poly r) (made_pow ((b 0).add v).poly s))).congr fun i => ?_
    · dsimp; nlinarith [abs_le.1 (nA p), abs_le.1 (nB p), show u p ≤ δ * _ from l p, weak_pos p]
    rw [sub_sub]; congr 5
    rw [hull_origin (Θ.γ i) (Θ.γ 0)]; simp only [map_add cl, map_smul cl, cl_unit (h.units.unit _), add_zero]
  simp only [posPart_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.sup_apply, Pi.zero_apply, smul_eq_mul, legs, Thetas.div]
  clear * -; grind

theorem majorant_le : ∃ C > (0 : ℝ), ∀ᶠ j in atTop, X.ExcessTendstoZero (legs c) atTop (fun _ => majorant) fun i => C • Θ.div c j i :=
  (h.le_div Θ).imp fun _ => .imp_right (·.mono fun _ k => by simpa only [one_mul] using k 1 one_pos _ .majorant (by rw [one_smul]; exact le_weak))

include Θ in
theorem exists_narrow : ∃ C > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ u, IsDivisor u → u ≤ δ • Graph.weak → X.Negligible (legs c) (u - (δ * C) • majorant) := by
  obtain ⟨C, z, k⟩ := h.le_div Θ
  obtain ⟨j, k⟩ := k.exists
  obtain ⟨M, y, le⟩ := (Θ.isHull h.units j (γ := Θ.γ 0)).convex.isDivisor.exists_le
  refine ⟨C * M, by positivity, fun δ x u a l U big => ?_⟩
  obtain ⟨i, k⟩ := (k δ x u a l big).exists
  refine k.mono fun N e => (e.add (.of_convex (.of_unit (Submodule.smul_mem _ (-(δ * C)) (h.units.unit (Θ.γ i - Θ.γ 0)))))).mono fun p => ?_
  simp only [Θ.div_eq c j i, posPart_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.sup_apply, smul_eq_mul]
  grw [← le_max_left]
  linarith [mul_le_mul_of_nonneg_left (le_of_abs_le (le p)) (mul_pos x z).le]

theorem volOn_mono : Monotone fun j => volOn (point c) (Θ.Q c j) := fun _ _ l =>
  h.areLegs.volOn_mono (Θ.isHull h.units _).convex (Θ.isHull h.units _).convex (.of_forall (Θ.Q_mono c l))

theorem exists_volume : ∃ v > 0, Tendsto (fun j => volOn (point c) (Θ.Q c j)) atTop (𝓝 v) := by
  have q (j i) := Θ.isHull h.units j (γ := Θ.γ i)
  have bdd : BddAbove (.range fun j => volOn (point c) (Θ.Q c j)) := by
    obtain ⟨j, half⟩ := (Θ.le_div c).exists
    exact ⟨_, Set.forall_mem_range.2 fun m => h.areLegs.volOn_mono (q m 0).convex ((q j 0).smul zero_le_two).convex
      (h.generic.mono fun p g => (Θ.div_le c g m 0).trans (half 0 p g))⟩
  refine ⟨_, ?_, tendsto_atTop_ciSup (h.volOn_mono Θ) bdd⟩
  obtain ⟨⟨C, z, k⟩, H, poly, big⟩ := And.intro (h.tendsto_excess Θ) h.areLegs.big
  obtain ⟨⟨j, k⟩, M, y, l⟩ := And.intro k.exists poly.convex.isDivisor.le_weak
  have pos := mul_pos y z
  have b (i) := (q j i).smul pos.le
  have lim := ((tendsto_finsetSum (Finset.range (d - 1)) fun r _ => k M y H poly.convex.isDivisor (le_of_abs_le <| l ·) _
    (made_mul (made_pow poly.poly r) (made_pow (b 0).poly (d - 1 - 1 - r)))).div_const ((d - 1).factorial : ℝ)).const_add (volOn (point c) ((M * C) • Θ.Q c j))
  replace lim := big.trans_le <| ge_of_tendsto' lim fun i =>
    (h.areLegs.volOn_mono poly.convex (poly.sup (b i)).convex (.of_forall fun _ => le_max_left ..)).trans_eq <| by
      have e : cl ((M * C) • Θ.div c j i) = cl ((M * C) • Θ.Q c j) := by rw [Θ.div_eq]; simp only [map_add cl, map_smul cl, cl_unit (h.units.unit _), add_zero]
      simpa only [add_zero, volOn, e] using volOn_sup (w := point c) (U := 0) poly.convex.isDivisor (b i).convex.isDivisor
  rw [Finset.sum_const_zero, zero_div, add_zero, volOn_smul] at lim
  exact (pos_of_mul_pos_right lim (by positivity)).trans_le (le_ciSup bdd j)

end IsShtukas
end FormsAsCovers.Summit.Robustness.Polytopes
