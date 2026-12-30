import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.CoreDecomposition.ShortDirectionsVolume
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.LatticeCore

noncomputable section
namespace AutomorphicGLn.Family.GeometricSide₂.Cut
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField MeasureTheory Filter Matrix Module
open scoped ENNReal NNReal

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}
  [IsImaginaryQuadratic k] {ℓ : ℕ → ℝ}

instance instCountableSubmoduleRatForallFin : Countable (Submodule ℚ (Fin n → ℚ)) :=
  Function.Surjective.countable (f := fun s : Finset (Fin n → ℚ) => Submodule.span ℚ (s : Set (Fin n → ℚ))) IsNoetherian.noetherian

omit [IsImaginaryQuadratic k] in
theorem measurableSet_core_mem (hℓ : Monotone ℓ) (T : Set (Submodule ℚ (Fin n → ℚ))) : MeasurableSet {g : G k n | core ℓ g ∈ T} := by
  convert MeasurableSet.biUnion T.to_countable fun S _ => measurableSet_core (k := k) hℓ S
  ext; simp

theorem tsum_indicator_core {E : Type} [AddCommMonoid E] [TopologicalSpace E] {γ : avoiding n r → GL (Fin n) ℚ}
    (hγ : ∀ S, move (γ S) S = firstSpan n r) {Φ : G k n → E} (inv : ∀ S g, Φ (rationalGL₂ k (γ S) * g) = Φ g) (g) :
    ∑' S, {g | core ℓ g = firstSpan n r}.indicator Φ (rationalGL₂ k (γ S) * g) = {g | core ℓ g ∈ avoiding n r}.indicator Φ g := by
  classical
  have (S : avoiding n r) : core ℓ (rationalGL₂ k (γ S) * g) = firstSpan n r ↔ core ℓ g = S := by
    rw [core_rationalGL_mul, ← move, move_eq_iff, ← move_eq_iff.1 (hγ S)]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, this, inv]
  split_ifs with h
  · rw [tsum_eq_single ⟨_, h⟩ fun S hS => ite_eq_right fun e => hS (Subtype.ext e.symm), ite_eq_left rfl]
  · exact (tsum_congr fun S : avoiding n r => ite_eq_right fun e : core ℓ g = S.1 => h (e ▸ S.2)).trans tsum_zero

variable (k) in
theorem exists_piece_le (e : r + (m + 1) = n) {A : ℝ} (hA : 0 ≤ A) : ∃ f, Moderate f ∧ ∀ X ≥ 2, ∀ ε ≥ 0, ∀ ℓ : ℕ → ℝ, Monotone ℓ →
    (∀ h : G k r, core ℓ h = ⊤ → shortSpan A h = ⊤) → ∀ Φ : G k n → ℂ, Measurable Φ →
    Integrable Φ (dquot (RationalMirabolic k n) (real k n)) → LeftInv (RationalMirabolic k n) Φ → IsCompactInvariant₂ Φ → (∀ g ∈ real k n, Φ g ≠ 0 → g ∈ box k n X) →
    (∀ h ∈ real k r, core ℓ h = ⊤ → ∀ x : Matrix _ _ (Adele k), (∀ i j, x i j ∈ realAdeles k) →
      ‖∫ g in long k (m + 1) (ℓ r), Φ (block e h x g) * (absDet g ^ (-(r / 2) : ℝ) : ℝ) ∂mirabolicQuotMeasure k (m + 1)‖ ≤ ε) →
    ‖∫ g, {g | core ℓ g ∈ avoiding n r}.indicator Φ g ∂dquot (RationalMirabolic k n) (real k n)‖ ≤ f X * ε := by
  classical
  obtain ⟨f, hf, H⟩ := exists_stab_le k e hA
  refine ⟨f, hf, fun X hX ε hε ℓ hℓ short Φ hΦ int left right hbox le => ?_⟩
  choose γ last hγ using fun S : avoiding n r => exists_comap_eq_firstSpan S.2.1
  replace hγ (S) : move (γ S) S = firstSpan n r := (hγ S).trans (by rw [S.2.2])
  have tr := isTransversal (k := k) e last hγ
  have inv (S g) := left _ (tr.mem S) g
  have mΨ := hΦ.indicator (measurableSet_core hℓ (firstSpan n r))
  have lΨ : LeftInv (Stab k e) ({g | core ℓ g = firstSpan n r}.indicator Φ) := fun a ha g => by
    obtain ⟨a, -, rfl⟩ := mem_rationalMirabolic.1 ha.1
    refine if_congr ?_ (left _ ha.1 g) rfl
    change core ℓ _ = _ ↔ core ℓ g = _
    rw [core_rationalGL_mul, ← move, move_eq_iff, ← move_eq_iff.1 ((rationalGL_mem_parabolic_iff e).1 ha.2)]
  have iΨ : Integrable ({g | core ℓ g = firstSpan n r}.indicator Φ) (dquot (Stab k e) (real k n)) := by
    refine ⟨mΨ.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, ← tr.lintegral rationalMirabolic_le closedReal rationalMirabolic_subset mΨ.enorm fun a ha g => congrArg _ (lΨ a ha g)]
    simp only [enorm_indicator_eq_indicator_enorm, tsum_indicator_core hγ (Φ := fun g => ‖Φ g‖ₑ) fun S g => congrArg _ (inv S g)]
    exact (lintegral_mono (Set.indicator_le_self _ _)).trans_lt int.2
  simp only [← tsum_indicator_core hγ inv]
  rw [(tr.integral rationalMirabolic_le closedReal rationalMirabolic_subset mΨ lΨ iΨ).2]
  refine H X hX ε hε _ mΨ lΨ (fun κ hκ g => ?_) (fun g hg ne => hbox g hg (Set.indicator_apply_ne_zero.1 ne).2)
    (fun h x g ne => short h ((core_block hℓ e h x g).1 (Set.indicator_apply_ne_zero.1 ne).1).1) fun h hh x hx => ?_
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, core_mul_maximalCompact g hκ.2, right κ hκ]
  by_cases top : core ℓ h = ⊤
  · have := le h hh top x hx
    rw [← integral_indicator (measurableSet_long _)] at this
    simpa [Set.indicator_apply, core_block hℓ, top] using this
  · simpa [Set.indicator_apply, core_block hℓ, top] using hε

variable (k r) in
theorem eventually_tight : ∀ᶠ C : ℕ in atTop, ∀ ℓ : ℕ → ℝ, Monotone ℓ → 0 ≤ ℓ 0 → ∀ h : G k r, core ℓ h = ⊤ →
    shortSpan (C * ℓ (r - 1)) h = ⊤ := by
  obtain ⟨A, -, hA⟩ := exists_core_short k r
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop A] with C hC ℓ hℓ h0 h top
  rw [eq_top_iff, ← (Pi.basisFun k (Fin r)).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have := hA ℓ hℓ h0 h (Pi.single i 1) (by simp [top])
  rw [top, finrank_top, finrank_fin_fun] at this
  refine shortSpan_mono (mul_le_mul_of_nonneg_right hC (h0.trans (hℓ (Nat.zero_le _)))) h ?_
  convert this using 2 with j
  by_cases j = i <;> simp [*]

omit [IsImaginaryQuadratic k] in
theorem indicator_compl_long (hn : 1 ≤ n) (hℓ : Monotone ℓ) (Φ : G k n → ℂ) (g) : (long k n (ℓ 0))ᶜ.indicator Φ g =
    {g | core ℓ g ∈ {S | lastVec ℚ n ∈ S}}.indicator Φ g + ∑ r ∈ Finset.Ico 1 n, {g | core ℓ g ∈ avoiding n r}.indicator Φ g := by
  classical
  simp only [Set.indicator_apply, Set.mem_compl_iff, ← core_eq_bot hℓ, Set.mem_ofPred_eq, avoiding]
  by_cases h : lastVec ℚ n ∈ core ℓ g
  · have : core ℓ g ≠ ⊥ := fun e => by
      rw [e, Submodule.mem_bot] at h
      simpa [lastVec, hn] using congrFun h ⟨n - 1, by omega⟩
    simp [h, this]
  · have : finrank ℚ (core ℓ g) < n := by simpa using Submodule.finrank_lt (s := core ℓ g) fun e => h (by simp [e])
    simp [h, this]

end AutomorphicGLn.Family.GeometricSide₂.Cut
