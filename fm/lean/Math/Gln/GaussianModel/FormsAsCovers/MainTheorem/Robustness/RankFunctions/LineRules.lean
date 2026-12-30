import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.RanksAlongLines
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.SmallEquations.MoveAndSizeBounds

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport Set
open Transport.Frame (rowModuleFunctor)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open Summit.Near (EvenSiteBaseChange)
open Products.Rough (HasLengths ex dm ex_mono constants sharp isSharp_sharp submoduleKoszulLength hilbert shift IsSlim convex_of convex_add convex_smul)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {N K : ℕ} {η : ℝ}

open Summit.Model.Over (Kills)
open Products.Rough (IsTestOn IsNear IsPair Window ray)

variable (d) in
def HasLaws [NeZero d] (N : ℕ) (K : ℝ) (C : ℕ) : Prop := ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} {Z : Products.GradedSubmodules M} {D h c t A B ω δ},
  Window X N K h h c → AreSmall X.self D (Products.Rough.SmallEquations.slack d • h) → IsSlim M h 1 ω → (∀ W ∈ D, Kills M W) →
  (∀ {c'}, Window X N K h h c' → IsTestOn X D t h A B 1 → (∀ j ≤ C, IsNear (Products.GradedSubmodules.mod Z) h (ray h (c + (j / C : ℝ) • (c' - c)) N) δ) →
    |t (hilbert h c' Z) - t (hilbert h c Z)| ≤ C * (A * δ + B * ω)) ∧
  (IsTestOn X D t h A B 1 → IsPair Z ⊤ h (ray h c N) δ → (∀ a ∈ ray h c N, ex ⊤ (Z.1 a) ≤ δ) → letI p := hilbert h c (⊤ : Products.GradedSubmodules M) - hilbert h c Z
    |t p| ≤ C * (A * δ + B * ω) ∧ ∀ ε ∈ Icc 0 K, ∀ ⦃s⦄, Dom (X.self.all.rich H) (ε • h) s → |t (shift s p) - t p| ≤ ε * C * (A * δ + B * ω)) ∧
  ∀ {h'}, IsAmple (X.self.all.rich H) h' → AreSmall X.self D (Products.Rough.SmallEquations.slack d • h') → IsConvex (h - h').1 → IsTestOn X D t h' A B 1 → IsNear (Products.GradedSubmodules.mod Z) h (ray h c N) δ →
    |t (shift c (hilbert h' c Z - hilbert h c Z))| ≤ C * (A * δ + B * ω)

theorem exists_laws (d : ℕ) [NeZero d] : ∃ N, ∀ K, ∃ C > 0, HasLaws d N K C := by
  obtain ⟨n, D, -, narrow⟩ := Products.Rough.SmallEquations.exists_move d
  obtain ⟨N, big, move, size⟩ := ((eventually_ge_atTop n).and ((Products.Rough.SmallEquations.eventually_move d).and (Products.Rough.SmallEquations.eventually_size d))).exists
  refine ⟨N, fun K => ?_⟩
  obtain ⟨D', -, narrow⟩ := narrow _ (le_max_left 1 K)
  obtain ⟨C, C0, move, size, l₁, l₂⟩ := ((eventually_gt_atTop 0).and ((move K).and
    (tendsto_natCast_atTop_atTop.eventually ((size K).and ((eventually_ge_atTop D).and (eventually_ge_atTop D')))))).exists
  refine ⟨C, C0, fun {P _ X Y H M Z E h c t A B ω δ} w small slim kills => ?_⟩
  let _ : Products.Rough.SmallEquations.EquationSet P := ⟨E⟩
  refine ⟨fun w' test => move ⟨w, small⟩ ⟨w', small⟩ test ⟨slim, kills⟩, fun test => size ⟨w, small⟩ test ⟨slim, kills⟩, fun am s le test near => ?_⟩
  have := slim.1.lengths; have := near.nonneg w.ample; have := slim.nonneg; obtain ⟨_, _⟩ := test.nonneg
  grw [narrow (c' := c) s w.big ⟨slim, kills⟩ w.ample am le (sub_self c ▸ .zero w.ample.nef) (convex_add w.first (convex_nsmul w.ample.nef (N - n)) (by rw [sub_nsmul _ big]; module))
    ((max_eq_right w.one_le).symm ▸ w.centre) (near.mono (Products.Rough.ray_mono big)) test, l₁, l₂]
  linarith only

variable {ι : Type} {𝒰 : Ultrafilter ι} {H : ι → (convex P).Convex} {𝕋 : ι → EvenSiteBaseChange Y}

theorem exists_test {t : ∀ i, Test (H i)} {D g a} (deep : Deep X 𝒰 t D g a) (a0 : 0 ≤ a) (pos : 0 < η) (ω m : ℝ) :
    ∃ ε ∈ Icc (0 : ℝ) 1, ε * ω ≤ η ∧ ε * m ≤ η ∧ ∀ᶠ i in 𝒰, IsTestOn X (D i) (t i) (g i) (a + ε) ε 1 := by
  have small (x : ℝ) := ((continuous_mul_const x).tendsto' 0 0 (zero_mul x)).eventually_le_const pos
  obtain ⟨ε, p, l, x, y⟩ := ((eventually_le_nhds one_pos).and ((small ω).and (small m))).exists_gt
  obtain ⟨J, _, b, θ, w, sum, k⟩ := deep (tendsto_id.mono_left nhdsWithin_le_nhds) ε p
  refine ⟨ε, ⟨p.le, l⟩, x, y, k.mono fun i k => ⟨⟨by positivity, p.le⟩, fun Y E n fine tame => (k fine).trans (add_le_add le_rfl ?_)⟩⟩
  have : 0 ≤ n := by simpa using (Ranks.Kind.gauge_nonneg (κ := kind Y (H i) ∅) zero_le_one).trans (tame 1 (by simp))
  grw [← sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (tame _ ⟨w.pos j, (w.le j).trans l⟩) (w.nonneg j)).trans_eq (by simp; ring)

variable [∀ i, Fact (X.IsBig (H i))] [NeZero d]

variable (𝒰 H 𝕋) in
structure Scene (k L : ℕ) (W : ∀ i, Deg (H i)) (M : Ground H 𝕋) (η m : ℝ) where
  ω : ℝ
  E (i : ι) : (𝕋 i).base.flat.Sheaf (H i)
  Z (i : ι) : Products.GradedSubmodules (E i).M
  kills : ∀ᶠ i in 𝒰, Kills (E i).M (W i)
  pos : 0 < η

variable (X 𝒰) in
structure Normed (N : ℕ) (W : ∀ i, Deg (H i)) (t : ∀ i, Test (H i)) (g : ∀ i, Deg (H i)) (a : ℝ) : Prop where
  ample (i : ι) : IsAmple (X.self.all.rich (H i)) (g i)
  small : ∀ᶠ i in 𝒰, AreSmall X.self {(W i).1} ((N : ℝ)⁻¹ • g i)
  deep : Deep X 𝒰 t (fun i => {(W i).1}) g a

omit [∀ i, Fact (X.IsBig (H i))] [NeZero d] in
theorem Normed.le {W t g a} {x : ℝ} (n : Normed X 𝒰 (H := H) N W t g a) (p : 0 < x) (l : x⁻¹ ≤ N) : ∀ᶠ i in 𝒰, AreSmall X.self {(W i).1} (x • g i) :=
  n.small.mono fun i s => small_of_le s (n.ample i).nef (inv_le_of_inv_le₀ p l)

namespace Scene
variable {k L : ℕ} {W : ∀ i, Deg (H i)} {M : Ground H 𝕋} {m : ℝ} (S : Scene 𝒰 H 𝕋 k L W M η m)

def Has (g γ : ∀ i, Deg (H i)) : Prop := ∀ᶠ i in 𝒰, Lined η (g i) (γ i) k L m (M i) (S.Z i) S.ω

def test (t : ∀ i, Test (H i)) (u g γ : ∀ i, Deg (H i)) (i : ι) : ℝ := t i (shift (u i) ((S.E i).cx.obj.chi - hilbert (g i) (γ i + (k + (2 * d + 4)) • g i) (S.Z i)))

structure Rules (R : ℝ) (C : ℕ) : Prop where
  narrow ⦃t u g g' γ γ'⦄ : Normed X 𝒰 L W t g' 1 → S.Has g γ → (∀ᶠ i in 𝒰, IsConvex (g i - g' i).1 ∧ γ' i + (k + (2 * d + 4)) • g' i = γ i + (k + (2 * d + 4)) • g i ∧
    Dom (X.self.all.rich (H i)) (R • g i) (γ i) ∧ Dom (X.self.all.rich (H i)) (R • g' i) (u i - γ' i)) → ∀ᶠ i in 𝒰, |S.test t u g' γ' i - S.test t u g γ i| ≤ L * η
  move ⦃t u g γ x⦄ : Normed X 𝒰 L W t g 1 → (∀ j ≤ C, S.Has g (γ + (j / C : ℝ) • x)) → (∀ᶠ i in 𝒰, ∀ a ∈ [u i, γ i, γ i + x i], Dom (X.self.all.rich (H i)) (R • g i) a) →
    ∀ᶠ i in 𝒰, |S.test t u g (γ + x) i - S.test t u g γ i| ≤ L * η
  size ⦃t g a⦄ : Normed X 𝒰 L W t g a → a ∈ Icc 0 1 → S.Has g 0 → ∀ᶠ i in 𝒰, |S.test t 0 g 0 i| ≤ L * (η + a * m) ∧
    ∀ ξ ∈ Icc (0 : ℝ) 1, ∀ ⦃u⦄, Dom (X.self.all.rich (H i)) (ξ • g i) (u i) → |S.test t u g 0 i - S.test t 0 g 0 i| ≤ ξ * (L * (η + a * m))

end Scene

omit [NeZero d] in
theorem Lined.window {H : (convex P).Convex} [big : Fact (X.IsBig H)] {𝕋 : EvenSiteBaseChange Y} {E : 𝕋.base.flat.Sheaf H} {Z : Products.GradedSubmodules E.M} {g γ k L m M ω} {R : ℝ} (l : Lined η g γ k L m M Z ω) (p : 0 ≤ R)
    (dom : Dom (X.self.all.rich H) (R • g) γ) : Window X k (R + (k + (2 * d + 4) : ℕ)) g g (γ + (k + (2 * d + 4)) • g) :=
  have one : 1 ≤ R + (k + (2 * d + 4) : ℕ) := le_add_of_nonneg_of_le p (Nat.one_le_cast.2 (by omega))
  ⟨big.out, l.ample, one, convex_of (convex_smul l.ample.nef (sub_nonneg.2 one)) (by module), convex_add l.start (convex_nsmul l.ample.nef (2 * d + 3)) (by module), convex_of (show IsConvex (R • g - γ).1 from dom.2) (by module)⟩

set_option maxHeartbeats 1000000 in
theorem exists_rules (d : ℕ) [NeZero d] : ∃ k, ∀ R ≥ (0 : ℝ), ∃ C > 0, ∀ᶠ L : ℕ in atTop, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {𝒰 : Ultrafilter ι}
    {H : ι → (convex P).Convex} {𝕋 : ι → EvenSiteBaseChange Y} [∀ i, Fact (X.IsBig (H i))] {W M η m} (S : Scene 𝒰 H 𝕋 k L W M η m), S.Rules R C := by
  obtain ⟨k, laws⟩ := exists_laws d
  refine ⟨k, fun R R0 => ?_⟩
  have one : 1 ≤ R + (k + (2 * d + 4) : ℕ) := le_add_of_nonneg_of_le R0 (Nat.one_le_cast.2 (by omega))
  obtain ⟨C, C0, laws⟩ := laws (R + (k + (2 * d + 4) : ℕ))
  obtain ⟨s, s0, turn⟩ := Products.Rough.exists_shift d
  obtain ⟨c, c0, turn⟩ := turn _ one
  have T0 : 0 ≤ conversionConstantCost d := by unfold conversionConstantCost; positivity
  have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x; have sl := Products.Rough.SmallEquations.slack_pos d
  refine ⟨C, C0, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * k + (2 * d + 4)), large s⁻¹, large (Products.Rough.SmallEquations.slack d)⁻¹, large (C * (c * (2 * conversionConstantCost d + 1))), large (C * (2 * (conversionConstantCost d + 2) + 2))]
    with L l₀ l₁ l₂ l₃ l₄ P ι _ X Y 𝒰 H 𝕋 big W M η m S
  have pos := S.pos
  have arith {ε} (i : ε ∈ Icc (0 : ℝ) 1) (l : ε * S.ω ≤ η) : C * (c * (1 + ε) * (conversionConstantCost d * η) + c * ε * S.ω) ≤ L * η := by grw [mul_assoc c ε, l, i.2, ← l₃]; linarith only
  refine ⟨fun t u g g' γ γ' n has all => ?_, fun t u g γ x n has dom => ?_, fun t g a n ⟨a0, a1⟩ has => ?_⟩
  · obtain ⟨ε, mem, le, -, test⟩ := exists_test n.deep zero_le_one pos S.ω 0
    filter_upwards [has, all, test, S.kills, n.le s0 l₁, n.le sl l₂] with i l ⟨cv, e, x, y⟩ test kills s₁ s₂
    have am := n.ample i
    have := (laws (Z := S.Z i) (l.window R0 x) (s₂.more am.nef cv sl.le le_rfl) l.slim fun _ m => m ▸ kills).2.2 am s₂ cv
      (turn (big i).out s₁ (by simp) am am.nef (convex_of (convex_smul am.nef (sub_nonneg.2 one)) (by module))
        ((y.add (dom_nsmul am.nef (k + (2 * d + 4))).2).congr (by module) (show _ = u i - (γ i + (k + (2 * d + 4)) • g i) by rw [← e]; abel)) test) (l.ray l₀).1
    refine le_of_eq_of_le ?_ (this.trans (arith mem le))
    rw [Scene.test, Scene.test, abs_sub_comm, ← map_sub, ← map_sub, sub_sub_sub_cancel_left, e]
    exact congrArg (|t i ·|) (funext fun _ => congrArg (_ - _ : Deg (H i) → ℝ) (by dsimp only; abel))
  · obtain ⟨ε, mem, le, -, test⟩ := exists_test n.deep zero_le_one pos S.ω 0
    have first := has 0 zero_le; have last := has C le_rfl
    rw [Nat.cast_zero, zero_div, zero_smul, add_zero] at first
    rw [div_self (by positivity), one_smul] at last
    filter_upwards [first, last, (eventually_all_finite (finite_Iic C)).2 has, dom, test, S.kills, n.le s0 l₁, n.le sl l₂] with i first last all dom test kills s₁ s₂
    have am := n.ample i
    have := (laws (Z := S.Z i) (δ := conversionConstantCost d * η) (first.window R0 (dom _ (by simp))) s₂ first.slim fun _ m => m ▸ kills).1 (last.window R0 (dom _ (by simp)))
      (turn (big i).out s₁ (by simp) am am.nef (convex_of (convex_smul am.nef (sub_nonneg.2 one)) (by module))
        ((dom _ (.head _)).of_le am.nef (le_add_of_nonneg_right (by positivity))) test) fun j l => by
          convert ((all j l).ray l₀).1 using 2; simp only [Pi.add_apply, Pi.smul_apply]; module
    refine le_of_eq_of_le ?_ (this.trans (arith mem le))
    simp only [Scene.test, map_sub, sub_sub_sub_cancel_left]; exact abs_sub_comm ..
  obtain ⟨ε, ⟨ε0, ε1⟩, x, y, test⟩ := exists_test n.deep a0 pos S.ω m
  filter_upwards [has, test, S.kills, n.le sl l₂] with i l test kills s₂
  have m0 : 0 ≤ m := (len_nonneg _).trans (l.len 1 ⟨le_rfl, by omega⟩ _ rfl)
  have w := l.window R0 (.zero (convex_smul l.ample.nef R0)); have Tη := mul_nonneg T0 pos.le
  have main := (laws (Z := S.Z i) (δ := m + (conversionConstantCost d + 2) * η) w s₂ l.slim fun _ m => m ▸ kills).2.1 test ⟨le_top, (l.ray l₀).1.mono le_rfl (by linarith only [m0, pos]),
    (l.slim.1.isPair l.ample fun b m => by simpa using Products.Rough.convex_ray w.first l.ample.nef m 0).right.mono le_rfl (by positivity)⟩ fun b m => ((l.ray l₀).2 b m).trans (by linarith only [Tη])
  rw [(Products.Rough.hilbert_ends l.ample (S.E i) (convex_add l.start (convex_nsmul l.ample.nef (k + (2 * d + 2))) (by module))).2] at main
  have le : C * ((a + ε) * (m + (conversionConstantCost d + 2) * η) + ε * S.ω) ≤ L * (η + a * m) := by
    grw [← l₄, mul_assoc]; gcongr _ * ?_
    linarith only [x, y, mul_le_mul_of_nonneg_right (add_le_add a1 ε1) (show 0 ≤ (conversionConstantCost d + 2) * η by positivity), show 0 ≤ (2 * conversionConstantCost d + 5) * (a * m) by positivity]
  have zero : S.test t 0 g 0 i = t i ((S.E i).cx.obj.chi - hilbert (g i) ((0 : ∀ i, Deg (H i)) i + (k + (2 * d + 4)) • g i) (S.Z i)) :=
    congrArg (t i) (funext fun _ => congrArg (_ - _ : Deg (H i) → ℝ) (add_zero _))
  rw [zero]
  exact ⟨main.1.trans le, fun ξ mem u dom => (main.2 ξ ⟨mem.1, mem.2.trans one⟩ dom).trans ((mul_assoc ..).trans_le (mul_le_mul_of_nonneg_left le mem.1))⟩

end FormsAsCovers.Summit.Robustness.Values
