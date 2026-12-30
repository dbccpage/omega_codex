import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.SolutionBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.TwistInvariantDensity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.BoundaryEquation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Uniform.StrongNorm

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit
open Grand.Limit Filter Topology Products Products.Lat Strong
open Products.Generic (Site)
open FormsAsCovers.Tests.Mods (row)

section
variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (Summit.convex P).Convex} {𝒯 : Deg H → Set (Transport.Test H)}

variable (𝒯) in
def Strong.dominatedTests (h : Deg H) : Set (Transport.Test H) := {θ | ∀ χ, ∀ b ≥ 0, (∀ τ ∈ 𝒯 h, |τ χ| ≤ b) → |θ χ| ≤ b}

theorem Strong.HasNorm.dominatedTests {U 𝒟 b a} (norm : HasNorm X 𝒯 U 𝒟 b a) (a0 : 0 ≤ a) : HasNorm X (dominatedTests 𝒯) U 𝒟 b (a + 1) := fun r p _ q ε z =>
  (norm r p q ε z).mono fun _ k => k.mono fun _ le _ _ _ _ _ E h _ o u s on τ m => by
    have x := Transport.size_nonneg h E; have := x.trans s.size
    exact (m _ _ (by positivity) (le o u s on)).trans (by linarith only [x])

theorem Strong.HasNorm.eventually_tame {ι : Type} {F : Lat.Frame ι X H} {U b a κ} (norm : HasNorm X 𝒯 U ∅ b a) (W : Stage F) (a0 : 0 ≤ a) (cv : IsConvex b.1) (late : HasLongBase F b) (pos : 0 < κ) (μ : ℝ) :
    ∀ᶠ n in F.𝒰, IsConvex ((F.deg 1 n).1 - U) → ∀ ⦃E : (W.Y n).Cx H⦄, Rough.IsTame (F.deg 1 n) κ (μ * W.unit n) E → ∀ τ ∈ 𝒯 (F.deg 1 n), |τ E.obj.chi| ≤ (a * μ + 1) * W.unit n := by
  have lim : Tendsto (fun θ : ℝ => μ * θ ^ κ) (𝓝[>] 0) (𝓝 0) := have := Real.continuous_rpow_const pos.le; (Continuous.tendsto' (by fun_prop) 0 0 (by simp [pos.ne'])).mono_left nhdsWithin_le_nhds
  filter_upwards [late fun r r0 => norm.uniform cv r0 lim one_pos]
  rintro n ⟨r, N, le, holds⟩ has E tame τ m
  have size : Transport.size (F.deg 1 n) E ≤ μ * W.unit n := by simpa using (le_add_of_nonneg_left (Transport.thin_nonneg ..)).trans (tame 1 (by simp))
  grw [le (E := E) (h := F.deg 1 n) holds.rest has (W.pos n).le (fun θ o => (tame θ o).trans_eq (mul_right_comm ..)) (fun _ o => o.elim) τ m, size]; exact le_of_eq (by ring)

theorem Strong.exists_share {ε : ℝ} (pos : 0 < ε) (x : ℝ) : ∃ m : ℕ, 0 < m ∧ (m : ℝ)⁻¹ * x ≤ ε :=
  ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.inv_tendsto_atTop.mul_const x).eventually_le_const ((zero_mul x).trans_lt pos))).exists

theorem Strong.shift_twist {α : Type} {Y : X.Over} (f : (Deg H → ℝ) → α) (E : Y.Cx H) (c u : Deg H)
    (e : f (Rough.shift u ((FormsAsCovers.Shear.tw _ _ c).obj E).obj.chi) = f ((FormsAsCovers.Shear.tw _ _ c).obj E).obj.chi) : f (Rough.shift (c + u) E.obj.chi) = f (Rough.shift c E.obj.chi) := by
  rw [show _ = Rough.shift c E.obj.chi from funext (Transport.Frame.chi_shift E c)] at e
  exact (congrArg f (funext fun _ => congrArg E.obj.chi (by module))).trans e

theorem Strong.legs_under {ι : Type} {F : Lat.Frame ι X H} {W : Stage F} (S : Site W) (n) :
    IsConvex (F.deg 1 n - ((S.L.f : ℝ)⁻¹ • F.deg (S.L.up 1) n + (1 : ℝ) • F.deg (Dir.slow.by 1) n)).1 := by
  have f0 : (0 : ℝ) < S.L.f := mod_cast S.L.pos
  obtain ⟨g, e⟩ : ∃ g, (1 : Point) = g + (Dir.fast.by 1 + Dir.slow.by 1) := ⟨Function.update (Function.update 1 .fast 0) .slow 0, by ext1 i; cases i <;> simp⟩
  refine (congrArg (fun a : Deg H => IsConvex a.1) ?_).mp (F.convex_deg g n)
  rw [e]
  simp only [Lat.Frame.deg_add, Leg.up, Lat.Frame.deg_by]; push_cast; match_scalars <;> field

theorem Strong.add_slow {ι : Type} (F : Lat.Frame ι X H) {x : ℚ≥0} (zero : x = 0) (n c) : c + F.deg (Dir.slow.by x) n = c := by rw [zero, F.deg_by]; push_cast; module

theorem Strong.corner_le {h g : Deg H} {τ : Transport.Test H} {w K b : ℝ} {χ} (pos : 0 < w) (mem : w • τ ∈ 𝒯 h) (x : IsConvex g.1) (y : IsConvex (K • h - g).1)
    (le : ∀ τ ∈ corners X 𝒯 K h, |τ χ| ≤ b) : |τ (Rough.shift g χ)| ≤ b / w := by
  have := le _ ⟨_, mem, g, ⟨by rw [show K • h + g = K • h - g + g + g by abel]; exact (y.add x).add x, y⟩, rfl⟩
  rwa [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos pos, ← le_div_iff₀' pos] at this

end

namespace Main.Choices
open Fibres (polars polars_mem Lifting)
open Real (exp)
variable {G : Given} (C : Choices G) [C.HasGrids] (a : Fin 2 → signs)

set_option maxHeartbeats 800000 in
theorem exists_solutions_le (k : Option (Fin 2)) (y : ℝ) {t : ℚ≥0} (t0 : 0 < t) (t1 : t ≤ 1) {K : ℝ} (K0 : 0 ≤ K) : ∃ c ≥ 0, ∀ Q : Fin 2 → C.T.P → ℝ,
    (∀ i, k.getD i = i → ∃ U, Fibres.Polytope.Exceeds C.total (C.fast + ∑ j, ![C.slow] j) majorant U (Q i)) →
    ∀ᶠ H in polars C.Top, ∀ (F : C.Frame Q H) {W : Stage F.frame} (S : Site W) {e o p : Point}, (∀ i, e i ≤ K * p i) → (∀ i, o i ≤ K * p i) →
    (∀ i, k.getD i = i → t ≤ p (![.two, .one] i)) → ∀ κ > 0, ∀ μ, ∀ ε > 0, ∀ᶠ n in F.frame.𝒰, ∀ ⦃E s⦄, Transport.IsThick E → Rough.IsTame (F.frame.deg 1 n) κ (μ * W.unit n) E →
      (∀ m ≤ C.dim, ∀ᶠ i in atTop, row E (F.frame.deg ((S.add (o + m • p)).far i) n) ≤ s * S.unit n i) →
        ∀ j σ, |GaussianFoundations.Flow.pos _ σ| ≤ y → |F.solution a (S.add e) k j n E σ| ≤ c * s + ε := by
  have pos : (0 : ℝ) < t := mod_cast t0
  have deg : (0 : ℝ) < Grand.fdeg G.n := mod_cast Module.finrank_pos
  obtain ⟨c, c0, strong⟩ := C.exists_strong_all a k y (K := (t : ℝ)⁻¹) ((one_le_inv₀ pos).2 (mod_cast t1))
  have := Transport.cost_twist_constant_pos C.dim (2 * K)
  refine ⟨4 / t ^ (C.factorParameters a k).lines.length * (c * Transport.cost C.dim (2 * K) * (C.dim + 1) ^ 3), by positivity, fun Q exceeds => ?_⟩
  filter_upwards [strong ((t : ℝ) • Q ·) (by simpa only [inv_smul_smul₀ pos.ne'] using exceeds),
    polars_mem (Tests.Space.mem_div (Y := convex C.Top) ((C.lifting_place 0).pulls C.convex_poles))] with H norm mem F W S e o p de near large κ κ0 μ ε ε0
  have trans {u v w : C.Top → ℝ} (x : IsConvex (u - v)) (y : IsConvex (v - w)) : IsConvex (u - w) := sub_add_sub_cancel u v w ▸ Divisors.add_mem x y
  have has (n) := (F.has_sides t0 large n).1
  filter_upwards [(norm F.frame.big (b := ⟨_, mem⟩) rfl).eventually_le S c0 (C.grows_all a k y H) (F.hasLongBase_frame rfl) K0 de near has κ0
    (ε := t ^ (C.factorParameters a k).lines.length / 4 * ε) (by positivity) μ] with n le E s thick tame rows j σ slab
  have u0 := W.pos n; have f0 : (0 : ℝ) < S.L.f := mod_cast S.L.pos
  obtain ⟨N0, N1, -⟩ := F.pos n
  have w0 : 0 < (t : ℝ) ^ (C.factorParameters a k).lines.length / 4 * W.unit n := by positivity
  replace le := le thick tame rows ((t ^ (C.factorParameters a k).lines.length / 4 * W.unit n * (F.area S n * F.N n ^ (C.factorParameters a k).lines.length)) • (LinearMap.proj σ ∘ₗ C.density a k j H)) fun i => by
    have nef (g) := nef_deg (F := F.frame) (Y := W.Y n) g n
    have legs : IsConvex ((stretch S p n i).1 - (F.frame.deg p n).1) :=
      show stretch S p n i - F.frame.deg p n ∈ ((W.Y n).all.rich H).nef from Set.mem_of_eq_of_mem (by unfold stretch; abel) (add_mem (nsmul_mem (nef (S.L.up 1)) (2 ^ i)) (nsmul_mem (nef (Dir.slow.by 1)) (2 ^ i)))
    rw [smul_smul]
    refine Set.mem_iUnion_of_mem j <| C.mem_densities a (x := 2 ^ i * S.L.f * (legUnit * F.N' n)) (y := 2 ^ i * (legUnit * ⌈exp (F.L n / 9)⌉₊) * F.N n) (K := t * F.N n) (by positivity) (by positivity) (by positivity) ?_
      (fun i mem => trans legs ((F.has_sides t0 large n).2 i mem (exceeds i mem).choose_spec.convex)) ?_ slab
    · refine Eq.subst (motive := IsConvex) (a := (F.frame.deg p n).1) ?_ (nef p)
      simp only [stretch, Leg.up, Lat.Frame.deg_by, Lat.Frame.dir, Submodule.coe_add, Submodule.coe_smul_of_tower, F.fast, F.slow]
      push_cast; module
    grw [Frame.area, abs_of_pos (by positivity), mul_pow, show (4 : ℝ) ^ i = 2 ^ i * 2 ^ i by rw [← mul_pow]; norm_num]
    exact le_of_eq (by field_simp)
  rw [mul_smul, LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos w0] at le
  exact le_of_mul_le_mul_left (le.trans_eq (by field_simp)) w0

variable {C} in
theorem Frame.mem_all {Q H} (F : C.Frame Q H) {W : Stage F.frame} (S : Site W) {k : Option (Fin 2)} {n j σ} {h : Deg H} {x y t w s : ℝ} (x0 : 0 < x) (y0 : 0 < y) (t0 : 0 < t)
    (legs : IsConvex (h - (x • F.frame.deg (S.L.up 1) n + y • F.frame.deg (Dir.slow.by 1) n)).1) (lines : ∀ i, k.getD i = i → IsConvex (h.1 - (t * F.N n) • C.farPoints i))
    (le : |w| ≤ x * y * t ^ (C.factorParameters a k).lines.length / 4 * W.unit n) (slab : |GaussianFoundations.Flow.pos _ σ| ≤ s) :
    (w * (F.area S n * F.N n ^ (C.factorParameters a k).lines.length)) • (LinearMap.proj σ ∘ₗ C.density a k j H) ∈ C.allDensities a k s H h := by
  have u0 := W.pos n; have f0 : (0 : ℝ) < S.L.f := mod_cast S.L.pos
  have deg : (0 : ℝ) < Grand.fdeg G.n := mod_cast Module.finrank_pos
  obtain ⟨N0, N1, -⟩ := F.pos n
  have := legUnit_pos
  refine Set.mem_iUnion_of_mem j <| C.mem_densities a (x := x * S.L.f * (legUnit * F.N' n)) (y := y * (legUnit * ⌈exp (F.L n / 9)⌉₊) * F.N n) (by positivity) (by positivity)
    (by positivity) ((congrArg IsConvex ?_).mp legs) lines ?_ slab
  · simp only [Leg.up, Lat.Frame.deg_by, Lat.Frame.dir, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower, F.fast, F.slow]
    push_cast; module
  grw [Frame.area, abs_mul, le, abs_of_pos (by positivity)]
  exact le_of_eq (by rw [mul_pow]; field_simp)

set_option maxHeartbeats 800000 in
theorem eventually_slow (k : Option (Fin 2)) : ∀ᶠ H in polars C.Top, ∀ {Q} (F : C.Frame Q H) {W : Stage F.frame} {n} {E : (W.Y n).Cx H}, Transport.IsThick E → ∀ j (c : Deg H) (x : ℚ≥0),
    C.density a k j H (Rough.shift (c + F.frame.deg (Dir.slow.by x) n) E.obj.chi) = C.density a k j H (Rough.shift c E.obj.chi) := by
  refine (eventually_countable_forall.2 (C.eventually_leg a k)).mono fun H leg Q F W n E thick j c x => ?_
  obtain zero | x0 := eq_zero_or_pos x
  · exact congrArg (fun c => C.density a k j H (Rough.shift c E.obj.chi)) (Strong.add_slow F.frame zero n c)
  have pos : (0 : ℝ) < x * (legUnit * ⌈exp (F.L n / 9)⌉₊ * F.N n) := by have := legUnit_pos; have := (F.pos n).1; positivity
  have eq : (F.frame.deg (Dir.slow.by x) n).1 = (x * (legUnit * ⌈exp (F.L n / 9)⌉₊ * F.N n) : ℝ) • C.slow ∘ C.place 0 := by
    rw [Lat.Frame.deg_by, mul_smul]; exact congrArg ((x : ℝ) • ·) (F.slow n)
  exact Strong.shift_twist (C.density a k j H) E c _ (leg j (thick.twist c) (isLeg_deg W n x).2.isPencil pos (.inr eq))

set_option maxHeartbeats 2400000 in
theorem eventually_corner (k : Option (Fin 2)) (y : ℝ) {Q : Fin 2 → C.T.P → ℝ}
    (exceeds : ∀ i, k.getD i = i → ∃ U, Fibres.Polytope.Exceeds C.total (C.fast + ∑ j, ![C.slow] j) majorant U (Q i)) :
    ∀ᶠ H in polars C.Top, ∀ (F : C.Frame Q H) {W : Stage F.frame} (S : Site W), ∀ κ > 0, ∀ μ, ∀ ε > 0, ∃ θ > (0 : ℝ), ∀ᶠ n in F.frame.𝒰, ∀ ⦃E : (W.Y n).Cx H⦄ ⦃c e : Deg H⦄ ⦃x : ℚ≥0⦄,
      Transport.IsThick E → Rough.IsTame (F.frame.deg 1 n) κ (μ * W.unit n) E → IsConvex e.1 → IsConvex (θ • F.frame.deg 1 n - e).1 →
      c + F.frame.deg (Dir.slow.by x) n = F.frame.deg S.g n + e → ∀ j σ, |GaussianFoundations.Flow.pos _ σ| ≤ y →
        |F.area S n * F.N n ^ (C.factorParameters a k).lines.length * C.density a k j H (Rough.shift c E.obj.chi) σ - F.solution a S k j n E σ| ≤ ε := by
  obtain ⟨A, A0, strong⟩ := C.exists_strong_all a k y le_rfl
  obtain ⟨D, D1, drift⟩ := exists_drift C.dim
  filter_upwards [strong Q (by simpa only [one_smul] using exceeds), polars_mem (Tests.Space.mem_div (Y := convex C.Top) ((C.lifting_place 0).pulls C.convex_poles)),
    C.eventually_slow a k] with H norm mem leg F W S κ κ0 μ ε ε0
  obtain ⟨K, K0, dom⟩ := ((eventually_ge_atTop (0 : ℝ)).and (eventually_all.2 fun i => eventually_ge_atTop (S.g i : ℝ))).exists
  have f0 : (0 : ℝ) < S.L.f := mod_cast S.L.pos
  have := Transport.cost_twist_constant_pos C.dim (K + C.dim)
  obtain ⟨m, m0, small⟩ := Strong.exists_share ε0 (D * (4 * (S.L.f : ℝ) * (A * Transport.cost C.dim (K + C.dim) * μ + 1)))
  have bounded := ((norm F.frame.big (b := ⟨_, mem⟩) rfl).corners A0 (K + C.dim)).eventually_tame W (by positivity) ((C.lifting_place 0).pulls C.convex_poles) (F.hasLongBase_frame rfl) κ0 μ
  refine ⟨(m : ℝ)⁻¹, by positivity, bounded.mono ?_⟩
  intro n le E c e x thick tame cv tiny eq j σ slab
  have nef (g) : IsConvex (F.frame.deg g n).1 := nef_deg (Y := W.Y n) g n
  have u0 := W.pos n
  have same := leg F thick j c x; rw [eq] at same
  have sides := F.has_sides (k := k) (p := 1) one_pos (by simp) n
  have admits := F.mem_all a S (k := k) (n := n) (h := F.frame.deg 1 n) (j := j) (x := (S.L.f : ℝ)⁻¹) (w := W.unit n / (4 * S.L.f)) (by positivity) one_pos one_pos
    (Strong.legs_under S n) (fun i o => by simpa only [NNRat.cast_one] using sides.2 i o (exceeds i o).choose_spec.convex)
    (by rw [abs_of_pos (by positivity), one_pow]; exact le_of_eq (by field_simp)) slab
  rw [mul_smul] at admits
  replace le := le (by simpa only [NNRat.cast_one, one_smul] using sides.1) tame
  replace drift := drift (m : ℚ≥0)⁻¹ (Nat.cast_inv_le_one m) (g := (m : ℝ) • e) E (F.frame.deg S.g n) (b := 4 * S.L.f * (A * Transport.cost C.dim (K + C.dim) * μ + 1))
    ((F.area S n * F.N n ^ (C.factorParameters a k).lines.length) • (LinearMap.proj σ ∘ₗ C.density a k j H)) (cv.const_mul m.cast_nonneg)
  replace drift := drift fun i l => by
    have up : IsConvex (F.frame.deg S.g n + (i : ℝ) • (m : ℝ) • e).1 := (nef _).add ((cv.const_mul m.cast_nonneg).const_mul i.cast_nonneg)
    have down : IsConvex ((K + C.dim) • F.frame.deg 1 n - (F.frame.deg S.g n + (i : ℝ) • (m : ℝ) • e)).1 := by
      rw [show (K + C.dim) • F.frame.deg 1 n - (F.frame.deg S.g n + (i : ℝ) • (m : ℝ) • e) = K • F.frame.deg 1 n - F.frame.deg S.g n +
        (i * m : ℝ) • ((m : ℝ)⁻¹ • F.frame.deg 1 n - e) + (C.dim - i : ℝ) • F.frame.deg 1 n by match_scalars <;> field]
      exact (IsConvex.add (dom_deg (Y := W.Y n) (e := 1) (by simpa using dom) n).2 (tiny.const_mul (by positivity))).add ((nef 1).const_mul (sub_nonneg.2 (mod_cast l)))
    exact (Strong.corner_le (by positivity) admits up down le).trans (le_of_eq (by field_simp))
  rw [NNRat.cast_inv, NNRat.cast_natCast] at drift; beta_reduce at drift
  rw [inv_smul_smul₀ (by positivity), zero_smul, add_zero] at drift
  rw [← same]; exact drift.trans small

end Main.Choices
end FormsAsCovers.Summit
