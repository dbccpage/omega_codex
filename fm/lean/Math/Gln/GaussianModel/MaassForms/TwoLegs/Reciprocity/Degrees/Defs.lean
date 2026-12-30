import Gln.GaussianModel.MaassForms.Line.Values.Count
import Gln.GaussianModel.MaassForms.Descent.AlgebraicFamilies
import Gln.GaussianModel.MaassForms.RichFields.Stack
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace Maass.Legs.ReciprocityClassField.Degrees
open GaussianFoundations GaussianFoundations.Galois Filter Topology Set Line Descent MeasureTheory

variable {k k' : Lin} [Tensor k] [Complete k] [Tensor k'] [Complete k'] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P]

variable (k) in
structure Spectator extends Label k ℝ where
  uniform : toLabel.IsUniform
  own : Set Site
  W : Set Site
  countable : (W ∪ own).Countable
  on : toLabel.In (On own)
  apart : Disjoint W own

def Spectator.map (u : Spectator k) (j : SitedFieldEmbedding k k') : Spectator k' :=
  ⟨u.image j.toEmb, u.uniform.image _, u.own, u.W, u.countable, fun _ => j.on (u.on _), u.apart⟩

def IsSlope (r : ℝ → ℝ) (D ρ : ℝ) : Prop := ∀ D', r D + (D' - D) * ρ ≤ r D'

structure Steps (u : Spectator k) (B : Set P) (r : ℝ → ℝ) (U : P → ℝ → k.Sub Unit) : Prop where
  mono (x) : Monotone (U x)
  on (x D) : On u.W (U x D)
  zero : r 0 = 0
  slope : ∀ x ∈ B, ∀ D, IsSlope r D (rk (U x D))

structure Follows (u : Spectator k) (T : Frame k G P) (M : Problem k G P) (m : Modulus G) (B : Set P) (U : P → ℝ → k.Sub Unit)
    (N : ℝ → k.Sub Unit) : Prop where
  new : Disjoint (u.W ∪ u.own) T.sites
  mono_N : Monotone N
  on_N (D) : On (u.W ∪ T.sites) (N D)
  le_sol (D) : N D ≤ sol T M
  follows : ∀ ε > 0, ∀ α ∈ m.profiles ε, ∀ x ∈ B, exc (u.integral N) (T.K (α.about x) ⊔ u.integral (U x)) ≤ ε * (T.unit * α.mass)

structure Sections (u : Spectator k) (T : Frame k G P) (M : Problem k G P) (m : Modulus G) (B : Set P) (r : ℝ → ℝ) (U : P → ℝ → k.Sub Unit)
    (N : ℝ → k.Sub Unit) : Prop extends Steps u B r U, Follows u T M m B U N where
  le_rk : ∀ D ∈ Icc 0 T.width, ∀ ρ, IsSlope r D ρ → T.unit * (r D + (T.width - D) * ρ) ≤ rk (N D)

def Balanced (M : Problem k G P) (δ : ℝ) : Prop := ∀ Z, ∀ ε > 0, ∃ (J : Type) (s : Finset J) (E : J → Divisor G P) (Y : J → k.Sub Unit),
  (∀ j ∈ s, (E j, Y j) ∈ M) ∧ (s : Set J).PairwiseDisjoint E ∧ ∑ j ∈ s, (E j).mass ≤ 1 ∧ rk Z - ∑ j ∈ s, (E j).mass * exc Z (Y j) ≤ rk Z / 2 + δ + ε

variable {u : Spectator k} {T : Frame k G P} {M : Problem k G P} {m : Modulus G} {B : Set P} {r : ℝ → ℝ} {U : P → ℝ → k.Sub Unit} {N : ℝ → k.Sub Unit}
  {D D' ρ ρ' w : ℝ} {x : P}

theorem IsSlope.le (h : IsSlope r D ρ) (h' : IsSlope r D' ρ') (l : D < D') : ρ ≤ ρ' :=
  le_of_mul_le_mul_left (by linarith [h D', h' D]) (sub_pos.2 l)

theorem IsSlope.tangent_le (h : IsSlope r D ρ) (h' : IsSlope r D' ρ') (l : D < D') (l' : D' ≤ w) : r D + (w - D) * ρ ≤ r D' + (w - D') * ρ' := by
  nlinarith [h D', h.le h' l]

theorem IsSlope.eq (h : IsSlope r D ρ) (d : HasDerivAt r ρ' D) : ρ' = ρ := sub_eq_zero.1 <|
  IsLocalMin.hasDerivAt_eq_zero (.of_forall fun t => by have := h t; simp only [Pi.sub_apply]; linarith) (d.sub (hasDerivAt_mul_const ρ))

theorem Spectator.hasIntegral (u : Spectator k) (m : Monotone N) (o : ∀ t, On u.ownᶜ (N t)) : u.HasIntegral N (u.integral N) :=
  u.hasIntegral_of_monotone m fun t => u.on.off (o t)

theorem Spectator.off (u : Spectator k) {Y : k.Sub Unit} (o : On u.W Y) : On u.ownᶜ Y := On.compl o u.apart.symm

namespace Steps
variable (h : Steps u B r U)
include h

theorem hasIntegral (x) : u.HasIntegral (U x) (u.integral (U x)) := u.hasIntegral (h.mono x) fun _ => u.off (h.on ..)

theorem on_stack (x) : On (u.W ∪ u.own) (u.integral (U x)) := (h.hasIntegral x).mem (On.closed _) (fun _ => On.inr (u.on _)) fun _ => On.inl (h.on ..)

omit [Complete k] in
theorem mono_rk (x) : Monotone fun D => rk (U x D) := fun _ _ l => rk_mono (h.mono x l)

omit [Complete k] in
theorem lipschitz (b : x ∈ B) : LipschitzWith 1 r := .of_le_add fun s t => by
  have := h.slope x b s t; have := rk_le_one (U x s); have := rk_nonneg (U x s)
  rw [Real.dist_eq]; nlinarith [le_abs_self (s - t), abs_nonneg (s - t)]

omit [Complete k] in
theorem hasDerivAt (b : x ∈ B) (c : ContinuousAt (fun D => rk (U x D)) D) : HasDerivAt r (rk (U x D)) D := by
  refine .of_isLittleO (.of_bound fun ε e => (Metric.tendsto_nhds.1 c ε e).mono fun t n => ?_)
  have := h.slope x b D t; have := h.slope x b t D
  rw [Real.norm_of_nonneg (by rw [smul_eq_mul]; linarith), smul_eq_mul]
  grw [← n, Real.dist_eq, Real.norm_eq_abs, ← abs_mul, ← le_abs_self]; linarith

theorem rk_stack (b : x ∈ B) : rk (u.integral (U x)) = r 1 := by
  rw [u.uniform.rk_eq (h.hasIntegral x), integral_eq_of_hasDerivAt_off_countable r _ (h.mono_rk x).countable_not_continuousAt
    (h.lipschitz b).continuous.continuousOn (fun _ m => h.hasDerivAt b (not_not.1 m.2)) (h.mono_rk x).intervalIntegrable, h.zero, sub_zero]

omit [Complete k] in
theorem ae_hasDerivAt (b : x ∈ B) : ∀ᵐ D ∂u.law, HasDerivAt r (rk (U x D)) D :=
  u.uniform ▸ ae_restrict_of_ae (((h.mono_rk x).countable_not_continuousAt.ae_notMem _).mono fun _ c => h.hasDerivAt b (not_not.1 c))

end Steps

theorem Follows.hasIntegral_N (h : Follows u T M m B U N) : u.HasIntegral N (u.integral N) :=
  u.hasIntegral h.mono_N fun D => by sites [h.on_N D, h.new, u.apart]

theorem Sections.le_rk_deriv (h : Sections u T M m B r U N) (b : x ∈ B) (i : D ∈ Icc 0 T.width) (d : HasDerivAt r ρ D) :
    T.unit * (r D + (T.width - D) * ρ) ≤ rk (N D) := h.le_rk D i ρ ((h.slope x b D).eq d ▸ h.slope x b D)

theorem Sections.le_rk_stack (h : Sections u T M m B r U N) (b : x ∈ B) (w : 1 ≤ T.width) : T.unit * ((T.width - 1) * r 1) ≤ rk (u.integral N) := by
  rw [← h.rk_stack b, u.uniform.rk_eq (h.hasIntegral x), u.uniform.rk_eq h.hasIntegral_N, ← mul_assoc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one ((h.mono_rk x).intervalIntegrable.const_mul _)
    (rk_strictMono.monotone.comp h.mono_N).intervalIntegrable fun D i => le_trans ?_ (h.le_rk D ⟨i.1, i.2.trans w⟩ _ (h.slope x b D))
  rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ T.unit_pos.le
  nlinarith [h.slope x b 0 D, h.zero, rk_nonneg (U x 0), rk_nonneg (U x D), i.1, i.2]

end Maass.Legs.ReciprocityClassField.Degrees
