import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.MeanDensity

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open CategoryTheory RamanujanBound RamanujanBound.Axes Grand.GradedComplexes Filter Topology Transport Finset Robustness.Ranks Generic
open Grand.Limit (Divisors)
open FormsAsCovers.Tests (Cox RegularFrom)
open FormsAsCovers.Tests.Cox (ob)
attribute [local instance] Abelian.hasFiniteBiproducts
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Module ℝ G] [Algebra ℚ R] {O : Over 𝒜} {z z' h : G} {κ : Kind 𝒜} {M : GrMod O.deg (GenericFibreTheory.Rational.Spaces R)} {W : Set G} {η μ ε ρ ζ : ℝ} {N : ℕ}
local notation "𝐩" => plane z z'
variable [NeZero r] {P P' A' k ι ι' : Type} {K : Cox 𝔸 P} [Divisors P'] [Ring A'] {d : ℕ} {F : Tests.Filtration (convex P') d A'} {w w' : P' → ℝ} {α : Acts F w w' O K z z'}
  {A : Language.Rich (O.axes 𝔸)} {𝓡 : Set (Axes.Form O.deg)} [Field k] [NumberField k] {Y : GaussianFoundations.Flow} {𝓑 : Period.Boxes k Y ι'} {𝒯 : AddSubmonoid (Y → ℝ)} (X : Cover R α A 𝓡 𝓑 𝒯)
variable (reg : RegularFrom 𝔸 0) {A₀ : Language.Rich 𝔸} (D : Scale ι A₀) [HasStandard 𝔸] {ω : ι → ℝ → ℝ} {ν : ℝ → ℝ}
local notation "𝕋" => K.sheaves reg R
local notation "𝐍" => rowCount r (reach r)

variable (M W ρ) in
def Cover.TilesTo {R₀ : Type} [Ring R₀] [BigLength R₀] (ψ : Y → ℝ) (m : ℕ) (V₀ : GrMod 𝒜 (ModuleCat.{0} R₀)) (μ : (Y → ℝ) → ℝ) (𝓕 : Finset (Query 𝒜 W)) (γ : ℝ) : Prop :=
  ∀ ε > 0, ∃ (n : ℕ) (c : ℝ) (σ τ : ℕ → Query 𝒜 W → ℝ), 0 < c ∧ (n + 1) * c ≤ ρ ∧ (∀ q ∈ 𝓕, |c / m * ∑ j ∈ range (n + 1), σ j q - q.gauge V₀| ≤ γ) ∧
    ∀ δ > 0, ∃ (φ : ℕ → Y → ℝ) (E : ℕ → eqns F w w'), (∀ g, Continuous g → (∀ y ∈ ψ.support, |g y| ≤ 1) → |c * ∑ j ∈ range (n + 1), (∫ y, φ j y * g y) - μ g| ≤ ε) ∧
      ∀ j ≤ n, (φ j ∈ 𝒯 ∧ φ j ≤ ψ) ∧ X.IsUnder ψ δ (E j) ∧ X.IsOver (φ j) δ (E j) ∧ HasRanks z z' M (α.form (E j) ^ m) 𝓕 (σ j) (τ j) δ

set_option maxHeartbeats 1600000 in
theorem eventually_meanTo (mod : IsModulus D.𝒰 ω) (pos : 0 < ε) (η0 : 0 < η) (μ0 : 0 < μ) (ρ0 : 0 < ρ) (le : ∀ i, ∀ θ ∈ Set.Icc 0 1, ν θ * (boxSumConstantCost r * ρ * μ) ≤ ω i θ)
    (lim : Tendsto ν (𝓝[>] 0) (𝓝 0)) : ∀ᶠ i in D.𝒰, IsAmple A (D.h i) →
    ∀ {R₀ : Type} [Ring R₀] [Algebra ℚ R₀] [BigLength R₀] {V₀} {Q₀ : 𝔸.Mod R₀}, IsRead (D.κ i) (D.h i) (ω i) V₀ Q₀ (boxSumErrorCostConstant r (reach r) * η) → ∃ 𝓕, ∃ γ > 0,
    ∀ {k ι' : Type} [Field k] [NumberField k] {Y} {𝓑 : Period.Boxes k Y ι'} {𝒯} (X : Cover R α A 𝓡 𝓑 𝒯) {ψ m U J mean}, X.Suits ψ m 𝐍 (D.κ i) (D.h i) U J → (D.κ i).unit.Finite →
    (∀ ⦃ε E⦄, X.IsUnder ψ ε E → ∀ c ∈ baseRows (D.h i) (D.κ i) 𝐍, IsEven (α.form E ^ m) (α.form (X.fibre J)) M c z z' (η / ρ * m / (16 * 𝐍 * (𝐍 + 1) + 18)) (O.cox K).form) →
    (∀ ρ ∈ 𝓡, Ends ρ M) → X.TilesTo M (window (D.κ i) (D.h i) (reach r)) ρ ψ m V₀ mean 𝓕 γ → letI Z := K.ord (X.spot (𝓑.prime J)).leg ⊓ K.ord (X.spot (𝓑.prime J)).leg'
    ∀ {a δ}, (𝕋).IsTest ((𝕋).LiesOn Z) a δ → (∀ Q : 𝔸.Mod R, (D.κ i).Has (D.h i) Q → (𝕋).LiesOn Z (ob Q) → D.t Q = δ (ob Q)) →
    ∀ C > 0, ∀ᶠ p : ℕ in atTop, ∀ ⦃Q g⦄ (light : IsLight A 𝓡 U (D.h i + (4 * p) • z) (μ * (m * p)) Q ν),
      Rounds (allRows z z' (D.h i) (D.κ i) 𝐍 p (m * ((∫ y, ψ y) + 1))) M Q (η / ρ * (m * p)) → Continuous g → (∀ y ∈ ψ.support, |g y| ≤ C) →
      (∀ φ ∈ 𝒯, φ ≤ ψ → (X.system light.tied).Has reg J φ δ (∫ y, φ y * g y)) → |C * mean (C⁻¹ • g) - D.t Q₀| ≤ Scale.slack r * (boxSumErrorCostConstant r (reach r) * η) + 3 * ε := by
  have := cost_twist_constant_pos r (reach r); have := cost_twist_constant_pos r 1; have := splitCostConstant_nonneg (r := r)
  have e0 : 0 ≤ boxSumErrorCostConstant r (reach r) := by unfold boxSumErrorCostConstant; positivity
  have s0 : 0 ≤ boxSumConstantCost r := by unfold boxSumConstantCost; positivity
  filter_upwards [agree_finite D (η := boxSumErrorCostConstant r (reach r) * η) mod pos (by positivity) le]
  intro i agree ample R₀ _ _ _ V₀ Q₀ read
  choose β dom using exists_dom ample
  obtain ⟨𝓕, γ, γ0, agree⟩ := agree R (fun a => cost r (β a) * 𝐍) read
  refine ⟨𝓕, γ / 2, half_pos γ0, ?_⟩
  intro k ι' _ _ Y 𝓑 𝒯 X ψ m U J mean suits few even ends tiles a δ test same C C0
  obtain ⟨ξ, ξ0, lt⟩ := exists_pos_mul_lt one_pos (μ / (η / ρ) ⊔ ρ * a * μ / ε)
  rw [max_mul_of_nonneg _ _ ξ0.le, max_lt_iff, div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_one (by positivity), div_lt_one pos] at lt
  obtain ⟨n, c, σ, τ, c0, weight, ranks, tiles⟩ := tiles (ε / C) (by positivity)
  have m0 := suits.pos
  obtain ⟨e, shown, e0, small⟩ := ((suits.exists_shown X reg dom ξ0 lim).and (Ioc_mem_nhdsGT (by positivity : 0 < γ * m / (8 * ρ) / (8 * (#𝓕 + 1))))).exists
  obtain ⟨φ, E, means, tiles⟩ := tiles e e0
  choose mem under above has using tiles
  filter_upwards [eventually_gt_atTop 0, (Set.finite_Iic n).eventually_all.2 fun j l => (shown _ (under j l)).and <| ((has j l).mono small).eventually (𝔸 := 𝔸) (even (under j l)) few
    (fun _ => mem_baseRows le_rowCount) (by positivity) (by positivity) (by simp [α.form_g, X.deg]) (nsmul_nonneg (degrees_nonneg (E j)) m) (by rw [pow_g, map_nsmul, α.form_g])
      (Θ := m * ((∫ y, ψ y) + 1)) (by grw [Prod.smul_snd, nsmul_eq_mul, (under j l).2.choose_spec.2.1])] with p p0 box Q g light rounds cont bound has
  have := (Limits.HasZeroObject.zero (C := GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R))).nonempty
  choose! shown V b b0 box near using box
  obtain ⟨N, x, y⟩ := exists_sum (V := V) (t := (D.t ·)) (v := fun j => m * p * ∫ y, φ j y * g y) (fun _ _ _ => (D.natural i).add) fun j l =>
    (shown j l light rounds (by grw [← lt.1]; linarith only) (b0 j l) ends (by convert box j l using 1; field_simp)).imp fun Q k =>
      ⟨k.1, (congrArg (|_ - ·|) (same Q k.1.1.choose_spec.2.1.1 k.2.1)).trans_le (k.2.2 test (above j l) ((mem j l).elim (has _)))⟩
  have scaled {c x y : ℝ} (p : 0 < c) (l : |x| ≤ y) : |c * x| ≤ c * y := by grw [abs_mul, abs_of_pos p, l]
  have w0 : 0 < c / (m * p) := by positivity
  have h₁ := agree w0 (x.mono (le_of_eq_of_le (b := (n + 1) * c / ρ * _) (by field_simp) (mul_le_of_le_one_left (by positivity) ((div_le_one ρ0).2 weight)))
    (by grw [← weight]; exact le_of_eq (by field_simp)) (fun a => by have := cost_twist_constant_pos r (β a); positivity) fun _ p => p.le.trans (light.le p)) fun q o => by
      have l := scaled w0 ((abs_sum_le_sum_abs ..).trans (sum_le_card_nsmul (range (n + 1)) _ _ fun j l => near j (mem_range_succ_iff.1 l) q o))
      refine ((abs_sub_le ..).trans (add_le_add (le_of_eq_of_le (congrArg _ ?_) (l.trans ?_)) (ranks q o))).trans_eq (add_halves γ)
      · rw [Query.rank, mrank_total, sum_sub_distrib, ← sum_mul]; field_simp
      exact le_of_eq_of_le (b := (n + 1) * c / ρ * _) (by simp; field_simp; ring) (mul_le_of_le_one_left (by positivity) ((div_le_one ρ0).2 weight))
  have := test.nonneg
  have h₂ := (scaled w0 y).trans (le_of_eq_of_le (b := (n + 1) * c * a * μ * ξ) (by field_simp) (by grw [weight, lt.2] : _ ≤ ε))
  have h₃ := scaled C0 ((means (C⁻¹ • g) (cont.const_smul _) fun y m => (scaled (inv_pos.2 C0) (bound y m)).trans_eq (inv_mul_cancel₀ C0.ne')).trans le_rfl)
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ C⁻¹, MeasureTheory.integral_const_mul, ← mul_sum] at h₂ h₃
  rw [mul_sub, mul_inv_cancel_left₀ C0.ne', mul_div_cancel₀ _ C0.ne'] at h₃
  rw [mul_sub, ← mul_assoc, div_mul_cancel₀ _ (by positivity)] at h₂
  rw [abs_le] at h₁ h₂ h₃ ⊢; constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

end FormsAsCovers.Summit.Fibres.Finer
