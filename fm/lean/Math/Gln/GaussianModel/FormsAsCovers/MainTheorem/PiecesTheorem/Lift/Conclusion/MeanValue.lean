import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.Constants

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent MeasureTheory Filter Topology Finset
open GaussianFoundations.Galois (SubField)
open Grand.Volume (Exact)
variable {Z : Type} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z] {μ ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {𝓕 : ℕ → Set C(Z, ℝ)} {g : ℕ → C(Z, ℝ)} {D δ : ℝ}
namespace Banded
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] [Wild k] {G I ι : Type} [Group G] [TopologicalSpace G] [MulAction G Z] [ContinuousSMul G Z]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [Countable I] {𝒰 : Ultrafilter I} {B : Banded k Z G} {rows shared : Set Site} {count : (rows ∪ shared).Countable}
  {apart : Disjoint rows shared} (c : (B.ground count apart).Cell 𝒰)

theorem gap_mul (smul : ∀ (c : ℝ) j, ∀ f ∈ 𝓕 j, c • f ∈ 𝓕 j) {c : ℝ} (pos : 0 < c) (j N) : B.gap 𝓕 (c * D) j N = c * B.gap 𝓕 D j N := by
  let S (D : ℝ) := {|B.mean (f - u) N| | (f : C(Z, ℝ)) (u : C(Z, ℝ)) (_ : (∃ i k, f ∈ 𝓕 k ∧ u ∈ 𝓕 i) ∧ (∀ z, |f z - u z| ≤ D + D) ∧ ∀ v ∈ 𝓕 j, ∫ z, v z * (f - u) z ∂B.μ = 0)}
  have key {c D x : ℝ} (pos : 0 < c) : x ∈ S D → c * x ∈ S (c * D) := by
    rintro ⟨f, u, ⟨⟨i, k, a, b⟩, l, z⟩, rfl⟩
    refine ⟨c • f, c • u, ⟨⟨i, k, smul _ _ _ a, smul _ _ _ b⟩, fun z => ?_, fun v m => ?_⟩, ?_⟩
    · simpa [← mul_sub, ← mul_add, abs_of_pos pos, pos] using l z
    · simpa [← mul_sub, mul_left_comm _ c, integral_const_mul, pos.ne'] using z v m
    rw [← abs_of_pos pos, ← abs_mul, abs_of_pos pos]; congr 1
    exact (((B.tendsto_mean (f - u).norm_coe_le_norm N).const_mul c).congr fun _ => (integral_const_mul ..).symm.trans (congrArg _ (funext fun _ => mul_sub ..))).limUnder_eq
  refine Eq.trans ?_ (Real.sSup_smul_of_nonneg pos.le (S D))
  refine congrArg sSup (Set.ext fun x => ⟨fun m => ⟨_, (inv_mul_cancel_left₀ pos.ne' D ▸ key (inv_pos.2 pos) m : c⁻¹ * x ∈ S D), mul_inv_cancel_left₀ pos.ne' x⟩, ?_⟩)
  rintro ⟨_, m, rfl⟩; exact key pos m

end Banded
end FormsAsCovers.Summit.Prime

namespace FormsAsCovers.Summit.Prime.Tuple.Test
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety
variable {B : Ground} {A : B.Tame tripleUltrafilter} {V : Tuple A} {C : ℝ} (t : V.Test C) {c : B.Cell tripleUltrafilter}

theorem top_le (s : B.SplitsAt tripleUltrafilter) (top : V.IsTrue c ⊤) : t.t c ⊥ ⊤ ≤ t.val c ⊤ := by
  simpa [t.val_eq s V.isSub_whole, c.limit_part s] using t.near .bot top .bot (V.isSub_whole.isTrue s) bot_le bot_le

theorem abs_le_one {X} (h : V.IsTrue c X) : |t.t c ⊥ X| ≤ 1 := (t.bound .bot h bot_le).trans (by simpa using GaussianFoundations.rk_le_card (Ground.Cell.limit X))

end FormsAsCovers.Summit.Prime.Tuple.Test

namespace FormsAsCovers.Summit.Prime.Lift

theorem lift_meanValue_le {ι : Type} [Fintype ι] {z γ f : ι → ℝ} {g g₀ t t₀ s v u k c e ε e₁ e₂ Z : ℝ} (e0 : 0 < e) (ε0 : 0 ≤ ε) (k0 : 0 < k) (c0 : 0 ≤ c) (eq : ε * (k + e * c) = e)
    (weights : ∀ i, |z i| * (k + e * c) ≤ Z) (range : t₀ - t ≤ 2) (growth : g + (∑ i, z i * γ i + s * v) ≤ g₀ + e₁) (test : t + k * (∑ i, z i * f i + s * u) ≤ t₀ + e₂) :
    g + s * (v + e * u) + ε * (t - Z * ∑ i, |γ i / e + f i| - e₂ - e * c / k * (2 + e₂)) ≤ g₀ + ε * t₀ + e₁ := by
  have side : -(∑ i, z i * γ i + e * ∑ i, z i * f i) ≤ ε * (Z * ∑ i, |γ i / e + f i|) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have : e * (γ i / e) = γ i := by field_simp
    linear_combination e * (neg_le_abs (z i * (γ i / e + f i))).trans_eq (abs_mul ..) + ε * |γ i / e + f i| * weights i + z i * this - |z i| * |γ i / e + f i| * eq
  have far : ∑ i, z i * f i + s * u ≤ (2 + e₂) / k := (le_div_iff₀' k0).2 (by linarith)
  linear_combination growth + ε * test + side + ε * (e * c) * far - (∑ i, z i * f i + s * u) * eq

end FormsAsCovers.Summit.Prime.Lift

namespace FormsAsCovers.Summit.Prime.Term.Stand
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Powers Model Model.Over
open Products.Lat (Stage Mult Presented Leg Dir Margins)
open Products.Steps (tick)
open Yoneda (Sites ClosureSquareData Decides)
open FormsAsCovers.Summit.Prime.Ends (Ready StepScaleParameters corner generic)
open UltraPower (diag)
open Closed
open Products.Generic (relations)
open Products.Lat (grid)
open FormsAsCovers.Close (flow)

variable {P ι : Type} [Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Stage F}
variable {𝕃 : Lin} [World 𝕃] [Arith 𝕃] {n₀ : ℕ} [HasField n₀] [NeZero n₀] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n₀))] [FormsAsCovers.Graph.IsGauss (Fld n₀)] {Z : GaussianFoundations.Flow}
  {𝓦 : Integers.Cover (thetaCode 𝕃) Z} {Λ : LanglandsGroupTheory.Labels 𝓦 (Fld n₀)}
variable {P₀ : Type} [FormsAsCovers.Graph.Meets 1 P₀] {W : Counted P₀} {A : W.Atlas} {pull : (P₀ → ℝ) → P → ℝ} {towerLevels : ℕ → LieCover Λ} {i₀ : Op (Far.Const 𝕃) →ₒ X.k} {κ₀} {S : Settled i₀ κ₀ E}
variable (𝒮 : Stand A pull towerLevels S) {place : ∀ x : 𝒮.𝒬.Spot, x.Place 𝒮.π} (w : Weight Λ) {rows shared : Set Site} (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared)
variable {𝒮 w count apart} {x : Query.Task place} {r : ℕ} (t : 𝒮.TestedTerm w count apart x r) (fixed : 𝒮.Fixed w) (pos : 0 ≤ 𝒮.C) (j : ℕ) (gap : (ℕ → (𝒮.home.hosts.banded w.zone).ring → ℝ) → ℝ)

theorem gapAt_mul {c : ℝ} (pos : 0 < c) (D N) : w.gapAt 𝒮.home.hosts towerLevels (c * D) j N = c * w.gapAt 𝒮.home.hosts towerLevels D j N :=
  Banded.gap_mul (fun c _ _ => Or.imp (fun e => by rw [e, smul_zero]) (.imp_right fun ⟨χ, k, e⟩ => ⟨c • χ, k.const_smul c, (congrArg (c * ·) <| e ·)⟩)) pos ..

theorem mean_three {f g h u : flow Λ → ℝ} {a b : ℝ} (x : Continuous f) (y : Continuous g) (z : Continuous h) (e : ∀ v, u v = f v - a * g v + b * h v) (N) :
    w.mean 𝒮.home.hosts u N = w.mean 𝒮.home.hosts f N - a * w.mean 𝒮.home.hosts g N + b * w.mean 𝒮.home.hosts h N := by
  rw [show u = fun v => (f v + -a * g v + 0) + b * h v + 0 by ext; rw [e]; ring, w.mean_affine _ (by fun_prop) z, w.mean_affine _ x y]; ring

namespace TestedTerm

def side (k : Fin (d + 1)) (N : ℕ → (𝒮.home.hosts.banded w.zone).ring → ℝ) : ℝ := w.mean 𝒮.home.hosts
  (𝒮.𝒟.first ((𝒮.𝒬.site x.r (x.g + grid 𝒮.𝒬.M.q' 0 ((place x.toSpot).side.row k) 0)).add (Dir.one.by (place x.toSpot).later)) j t.n ((x.neutral k).Q t.n) ∘ (towerLevels j).q) N

def LiftGrowthAndTest (z : Fin (d + 1) → ℝ) (s : ℝ) (v u e₁ e₂ : (ℕ → (𝒮.home.hosts.banded w.zone).ring → ℝ) → ℝ) : Prop :=
  ∀ {I : Type} [Countable I] {𝒰 : Ultrafilter I} {π} (e : 𝒰.map π = tripleUltrafilter) (c : (𝒮.home.ground w.zone count apart).Cell 𝒰),
  (c.along π e).Within r → (c.along π e).IsPower → ∃ (c' : (𝒮.home.ground w.zone count apart).Cell 𝒰) (P : _), c.Embeds c' ∧ (t.T.V.tuple t.T.V.poles).IsLift c' e P ∧
    (t.above fixed).frame.tilt (c'.along π e) (Ground.Cell.limit P) + t.T.m' / x.m * (∑ k, z k * (x.neutral k).γ + s * v c.slow) ≤ t.T.V.excess 𝒮.𝒬.M.l ⊤ + e₁ c.slow ∧
    (t.test pos).t (c'.along π e) ⊥ P + 𝒮.π.k * (t.T.m' / x.m * (∑ k, z k * t.side j k c.slow + s * u c.slow)) ≤ (t.test pos).val (c'.along π e) ⊤ + e₂ c.slow

set_option maxHeartbeats 1000000 in
variable {t fixed pos j} in
theorem LiftGrowthAndTest.lifts {z s v u e₁ e₂ Q} {g : _ → ℝ} (h : t.LiftGrowthAndTest fixed pos j z s v u e₁ e₂) (weights : ∀ k, |z k| * (2 * 𝒮.π.k) ≤ 𝒮.π.sides)
    (small : 𝒮.𝒬.M.ε * (𝒮.C * 4 * (x.job 𝒮.late).K + 𝒮.π.k * 𝒮.𝒬.M.C) ≤ 𝒮.π.k * (𝒮.π.α / 256))
    (sum : ∀ N, w.mean 𝒮.home.hosts (𝒮.𝒟.moved 𝒮.𝒬.M (𝒮.𝒬.site x.r x.g) (place x.toSpot).later j t.n Q ∘ (towerLevels j).q) N = v N + 𝒮.𝒬.M.ε * u N)
    (le : ∀ N, 0 ≤ e₁ N ∧ 0 ≤ e₂ N ∧ 2 * 𝒮.π.k / 𝒮.𝒬.M.ε * e₁ N + 2 * (e₂ N + 8 * 𝒮.C * t.T.error ⊤) ≤ 3 * 𝒮.π.α / 128 + g N) :
    t.Lifts fixed pos j (fun N => g N + t.loss j N - 3 * 𝒮.π.α / 32) s Q := fun {_ _ _ π} e c within power => by
  obtain ⟨c', P, emb, lift, growth, test⟩ := h e c within power
  refine ⟨c', P, emb, lift, le_trans ?_ (le_posPart _)⟩
  have same := (((t.test pos).isConvex (t.Φ.sites w.zone count apart t.inf).splits (by positivity) (Tuple.isSub_whole _)).2.along e).le emb
  rw [show Tuple.err _ ⊤ = (t.T.V.tuple t.T.V.poles).irr ⊤ from sup_idem _] at same
  replace test := test.trans (show _ ≤ (t.test pos).val (c.along π e) ⊤ + (e₂ c.slow + 8 * 𝒮.C * t.T.error ⊤) by
    linear_combination same + 8 * 𝒮.C * (t.irr_whole fixed).1)
  obtain ⟨⟨k0, -, α0, α1⟩, one, mem, -⟩ := And.intro 𝒮.π.pos 𝒮.late.margins
  have e0 := mem.1.trans_le mem.2
  have c0 : 0 ≤ 𝒮.C * 4 * (x.job 𝒮.late).K + 𝒮.π.k * 𝒮.𝒬.M.C := by have : 0 ≤ (x.job 𝒮.late).M.C := zero_le_one.trans one; unfold Job.K cost; positivity
  have eq : (x.job 𝒮.late).ε (𝒮.C * 4) 𝒮.π.k * (𝒮.π.k + 𝒮.𝒬.M.ε * (𝒮.C * 4 * (x.job 𝒮.late).K + 𝒮.π.k * 𝒮.𝒬.M.C)) = 𝒮.𝒬.M.ε :=
    div_mul_cancel₀ _ (add_pos_of_pos_of_nonneg k0 (mul_nonneg e0.le c0)).ne'
  generalize (x.job 𝒮.late).ε (𝒮.C * 4) 𝒮.π.k = ε, 𝒮.C * 4 * (x.job 𝒮.late).K + 𝒮.π.k * 𝒮.𝒬.M.C = C at eq c0 small
  have ε0 : 0 ≤ ε := nonneg_of_mul_nonneg_left (e0.le.trans eq.ge) (by positivity)
  have less : 𝒮.𝒬.M.ε * C ≤ 𝒮.π.k := by nlinarith only [small, α1, k0]
  have m0 := div_pos ((div_pos x.pos (mul_pos two_pos (x.job 𝒮.late).pos.2.2.2)).trans_le t.T.mem.1) x.pos
  have loss : t.loss j c.slow = 𝒮.π.sides * (t.T.m' / x.m) * ∑ k, |(x.neutral k).γ / 𝒮.𝒬.M.ε + t.side j k c.slow| := by simp only [loss, side, ← Finset.sum_div]; ring
  beta_reduce; rw [loss, sum]; generalize t.T.m' / x.m = m at m0 growth test ⊢
  rw [mul_add m, Finset.mul_sum] at growth test; simp only [← mul_assoc m] at growth test
  have range : |(t.test pos).t (c'.along π e) ⊥ P| ≤ 1 ∧ |(t.test pos).val (c.along π e) ⊤| ≤ 1 :=
    ⟨(t.test pos).abs_le_one (let ⟨_, U, a, b, sub, keeps⟩ := lift; ⟨U, a, b, sub.along e, keeps⟩),
      ((t.test pos).abs_val _ (t.Φ.sites w.zone count apart t.inf).splits (Tuple.isSub_whole _)).trans (by simp)⟩
  have key := Lift.lift_meanValue_le (Z := 𝒮.π.sides * m) e0 ε0 k0 c0 eq (fun k => by grw [less, ← weights k, abs_mul, abs_of_pos m0]; linarith only)
    (by linarith only [(abs_le.1 range.1).1, (abs_le.1 range.2).2]) growth test
  obtain ⟨p, q, l⟩ := le c.slow
  have first : e₁ c.slow ≤ ε * (2 * 𝒮.π.k / 𝒮.𝒬.M.ε * e₁ c.slow) := by
    rw [← mul_assoc, ← mul_div_assoc]; exact le_mul_of_one_le_left p ((one_le_div e0).2 (by linear_combination ε * less - eq))
  have second : 𝒮.𝒬.M.ε * C / 𝒮.π.k * (2 + (e₂ c.slow + 8 * 𝒮.C * t.T.error ⊤)) ≤ 𝒮.π.α / 128 + (e₂ c.slow + 8 * 𝒮.C * t.T.error ⊤) := by
    have := (t.irr_whole fixed).2; grw [(div_le_iff₀' k0).2 small]; nlinarith only [α1, q, mul_nonneg pos this]
  linear_combination key + first + ε * (second + l)

end TestedTerm
end FormsAsCovers.Summit.Prime.Term.Stand
