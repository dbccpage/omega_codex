import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Assembly.ParameterChoices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RayComparison.TopModelLine

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Good
open Filter Topology Summit.Main _root_.FormsAsCovers.Summit.Joint Far.Short
open Real (exp)
open Grand.Limit (Divisors IsConvex)
open Summit.Prime.Strong (AreInnerWalls lineTest)
open Degrees (IsLean)
variable {G : Given} {C : Choices G} [C.HasGrids] {Θ : Polytopes.Thetas G.n}

variable (C) in
abbrev equation (s : ℝ) (l : ℕ) := (Prime.Strong.strict (C.bandData.B s - (l : ℝ) • C.fast) (exp s))⁺

theorem exists_mix {a} (short : IsSound (C.shortWing a)) (x : ℂ) (s : ℚ) : ∃ c : Bool → ℝ, ∀ᶠ H₀ in Summit.Fibres.polars _, ∀ {P : Type} [Divisors P] {d} [NeZero d] {X : Summit.Model P d} {π}
    (f : C.total.Hom X (· ∘ π)) {H} (dom : H₀.1 ∘ Prod.map π id ∈ Deg H) (N : ℝ) {Y : X.line.Over} (E : Y.Cx H),
    (N • (exp s)⁻¹ • lineTest d ((C.bandData.ζ x s).pull π) (C.bandData.B s ∘ π) (exp s) H) E.obj.chi = ∑ b, c b * prime C s b H₀ N (E.obj.chi ∘ f.line.isPull.deg dom) := by
  obtain ⟨u, v, -, mix⟩ := C.classes.mix x s
  refine ⟨((exp s)⁻¹ * cond · u v), (eventually_all.2 (Prime.Strong.eventually_terms short s)).mono fun H₀ vars P _ d _ X π f H dom N Y E => ?_⟩
  simp only [prime, ExactTestTheory.exact, LinearMap.smul_apply, Prime.Strong.hilbertTest_pull f.line dom (vars _) E, Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
  rw [Choices.bandData, mix, C.classes.class_params_eq.2.2.2, Summit.Exact.Class.pull_add, Summit.Exact.Class.pull_smul, Summit.Exact.Class.pull_smul, Prime.Strong.lineTest_comb]
  simp only [lineTest, Summit.Exact.Class.pull_pull, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  have key (r a b : ℝ) : N * (r * (u * a + v * b)) = r * u * (N * a) + r * v * (N * b) := by ring
  exact key ..

namespace Eleven
variable (X : Eleven C Θ)

abbrev factor := Whole.trueFactor (W := C.T.counted) C.target.square.full.fibres (C.T.place · |>.1.chain) Θ X.Λ X.R.toFooted X.letters 0 C.atlases.one

structure IsBaseWithEnds (t σ : ℝ) (Y Z z : C.T.P × ℝ → ℝ) : Prop where
  mem : Z ∈ X.factor.bases
  nonneg : 0 ≤ Z
  lean : IsLean Z t σ
  above : IsConvex (Z - t • (|·.2|) - t • Y)
  small : (convex _).Dominates Z z

set_option maxHeartbeats 1600000 in
theorem exists_bases (s : ℚ) {Ω F σ} (ribs : AreInnerWalls C s (equation C s) Ω F σ) : ∃ K > (0 : ℕ), ∃ r > 0, ∃ t > (0 : ℚ), ∀ α > 0, ∃ (J : ℕ) (𝓣 : Finset ℚ),
    (∀ t ∈ 𝓣, (t : ℝ) ∈ Set.Icc 0 1) ∧ ∃ δ > 0, ∀ R > (0 : ℝ), ∀ S ≥ (0 : ℝ), ∃ σ' > 0, ∀ᶠ j in atTop, ∃ᶠ H : (convex _).Convex in Summit.Fibres.polars _, ∃ Q h : Deg H,
    Q.1 = X.factor.Q j ∧ Transport.IsAmple (C.total.line.self.all.rich H) h ∧ ∀ᶠ e : ℝ in atTop, letI E := R * t * e; ∃ Z z : ℕ → Deg H,
      (∃ Z₀ M, IsSlight X.factor.bases {Z | X.R.toFooted.line.IsInner Z ∧ IsSolid C (Z ⟨·, 0⟩)} t (t / E) M Z₀ ∧ ∃ y > (0 : ℝ), ∀ l, (Z l).1 = Z₀ + ((2 * t : ℝ) • F ∘ Prod.fst + y • Ω l)) ∧
      (∀ l, (z l).1 = e⁻¹ • equation C s l ∧ X.IsBaseWithEnds t (t / E * σ') ((2 : ℝ) • F ∘ Prod.fst + (S / E) • Ω l) (Z l) (z l)) ∧
      ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ᶠ l in atTop, ∀ (b) ⦃ω⦄, Tendsto ω (𝓝[>] 0) (𝓝 0) → ∀ᶠ θ in 𝓝[>] 0, Degrees.Decided X.factor (scale s b (z l)) (c • h) Q (Z l) J 𝓣 K δ θ α r ω := by
  obtain ⟨K, K0, r, r0, t, t0, M, -, -, _, main⟩ := X.decides ⟨1, by simp⟩ s
  refine ⟨K, K0, r, r0, t, t0, fun α α0 => ?_⟩
  replace t0 : (0 : ℝ) < t := mod_cast t0
  obtain ⟨J, 𝓣, unit, δ, δ0, ε, ε0, main⟩ := main α α0
  obtain ⟨flat, wall⟩ := ribs.inner X.inner
  have mem {u} (k : X.R.toFooted.line.IsInner u) := Summit.Fibres.polars_mem (FormsAsCovers.Tests.Space.mem_div (Y := convex _) k.comes.convex)
  refine ⟨J, 𝓣, unit, δ, δ0, fun R R0 S S0 => ⟨1 + (S + R + R / ε) * |σ|, by positivity, main.mono fun j main => main.mp ?_⟩⟩
  filter_upwards [mem flat, eventually_countable_forall.2 fun l => (mem (wall l).1).and (mem (wall l).2)] with H mF mΩ ⟨_, Q, h, eQ, am, _, main⟩
  refine ⟨Q, h, eQ, am, ?_⟩
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ((S + R + R / ε) / (R * t))] with e e0 long
  obtain ⟨Z₀, slight, main⟩ := main (t / (R * t * e)) (by positivity)
  obtain ⟨y, ey⟩ : ∃ y : ℝ, y = t * (S / (R * t * e)) + e⁻¹ + e⁻¹ / ε := ⟨_, rfl⟩
  have y0 : 0 < y := by rw [ey]; positivity
  have y1 : y ≤ t := le_of_eq_of_le (by rw [ey]; field_simp) (mul_le_of_le_one_right t0.le ((div_le_one e0).2 long))
  have y2 : e⁻¹ ≤ ε * y := (div_le_iff₀' ε0).1 ((le_add_of_nonneg_left (by positivity)).trans ey.ge)
  have pos {a b : ℝ} (z : 0 ≤ b) (k : b ≤ a) (l) : 0 ≤ (2 * a) • F ∘ Prod.fst + b • Ω l := fun p => by
    have x := mul_nonneg z ((posPart_nonneg (α := C.T.P × ℝ → ℝ) _ p).trans (ribs.le l p)); have y := mul_nonneg (sub_nonneg.2 k) (ribs.flat.2 p.1)
    dsimp at x ⊢; linarith only [x, y]
  have base {c : ℝ} {u} (z : 0 < c) (k : X.R.toFooted.line.IsInner u) (p : 0 ≤ u) : c • Z₀.1 + u ∈ X.factor.bases :=
    have k := (slight.mem.2.smul z.le).add k; let ⟨a, a0, l⟩ := slight.mem.1.2
    ⟨⟨k.comes, a / c, div_pos a0 z, by rw [smul_add, smul_smul, div_mul_cancel₀ _ z.ne']; exact le_add_of_le_of_nonneg l (smul_nonneg (div_pos a0 z).le p)⟩, k⟩
  have twice := flat.smul (mul_pos two_pos t0).le
  have more (l) := twice.add ((wall l).1.smul y0.le)
  have whole (l) := one_smul ℝ Z₀.1 ▸ base one_pos (more l) (pos y0.le y1 l)
  let Z (l) : Deg H := Z₀ + ((2 * t : ℝ) • ⟨_, mF⟩ + y • ⟨_, (mΩ l).1⟩)
  let z (l) : Deg H := e⁻¹ • ⟨equation C s l, sub_sub_cancel (Ω l) (equation C s l) ▸ sub_mem (mΩ l).1 (mΩ l).2⟩
  have dom {c : ℝ} (p : 0 < c) (k : e⁻¹ ≤ c * y) (l) : (convex _).Dominates (c • (Z l).1) (z l).1 :=
    have w := (((slight.mem.2.add twice).smul p.le).add ((wall l).1.smul (sub_nonneg.2 k))).comes.convex
    ⟨(w.add (IsConvex.const_mul (ribs.wall l).1 (inv_pos.2 e0).le)).congr fun _ => by dsimp [Z, z]; ring,
      (w.add (IsConvex.const_mul (ribs.wall l).2 (inv_pos.2 e0).le)).congr fun _ => by dsimp [Z, z]; ring⟩
  have y3 : t * (S / (R * t * e)) + e⁻¹ ≤ y := (le_add_of_nonneg_right (by positivity)).trans ey.ge
  refine ⟨Z, z, ⟨_, _, slight, y, y0, fun _ => rfl⟩, fun l => ⟨rfl, whole l, add_nonneg slight.nonneg (pos y0.le y1 l), ?_, ?_,
    one_smul ℝ (Z l).1 ▸ dom one_pos (((le_add_of_nonneg_left (by positivity)).trans y3).trans (one_mul y).ge) l⟩, main.mono fun c main => main.mono fun l main => ?_⟩
  · refine (slight.lean.add (((IsLean.flat F).smul (mul_pos two_pos t0).le).add ((ribs.lean l).smul y0.le))).mono (by simp) ?_
    linarith only [mul_le_mul_of_nonneg_left (le_abs_self σ) y0.le, show y * |σ| = t / (R * t * e) * ((S + R + R / ε) * |σ|) by rw [ey]; field_simp]
  · exact (slight.cut.add ((wall l).1.smul (sub_nonneg.2 ((le_add_of_nonneg_right (inv_pos.2 e0).le).trans y3))).comes.convex).congr fun _ => by dsimp [Z]; ring
  refine main (whole l) (by rw [add_sub_cancel_left]; exact (more l).comes.convex) (le_add_of_nonneg_right (pos y0.le y1 l))
    ⟨_, (inv_pos.2 e0).le, smul_nonneg (inv_pos.2 e0).le (posPart_nonneg _), by rw [Prime.Strong.core_eq]; rfl⟩ ?_ (dom ε0 y2 l).1
  refine Set.mem_of_eq_of_mem (by dsimp [Z, z]; module) (base ε0 (((twice.smul ε0.le).add ((wall l).1.smul (sub_nonneg.2 y2))).add ((wall l).2.smul (inv_pos.2 e0).le)) ?_)
  exact (add_nonneg (pos (sub_nonneg.2 y2) (sub_le_sub_right (mul_le_mul_of_nonneg_left y1 ε0.le) _) l) (smul_nonneg (inv_pos.2 e0).le (sub_nonneg.2 (ribs.le l)))).trans_eq (by module)

end Eleven
end FormsAsCovers.Summit.Robustness.Good
