import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.Defs
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Adeles
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Smooth

noncomputable section
namespace AutomorphicGLn.Family.Spectral
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField MeasureTheory ComplexConjugate

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {n p₀ p₁ : ℕ} {ψ : AddChar (Adele k) Circle}
  {f f' : G k n → ℂ}

section
omit [IsImaginaryQuadratic k]

theorem IsSeed.zero : IsSeed ψ (0 : G k n → ℂ) := ⟨fun _ _ _ => by simp, isSmooth_zero, ∅, isCompact_empty, by simp⟩

theorem IsSeed.add (h : IsSeed ψ f) (h' : IsSeed ψ f') : IsSeed ψ (f + f') := by
  obtain ⟨C, hC, s⟩ := h.compact
  obtain ⟨C', hC', s'⟩ := h'.compact
  refine ⟨fun u hu g => by simp [h.whittaker u hu, h'.whittaker u hu, mul_add], h.smooth.add h'.smooth, C ∪ C',
    hC.union hC', fun g hg => ?_⟩
  by_cases z : f g = 0
  · exact (s' g (by simpa [z] using hg)).imp fun _ h => ⟨h.1, .inr h.2⟩
  · exact (s g z).imp fun _ h => ⟨h.1, .inl h.2⟩

theorem IsSeed.smul (h : IsSeed ψ f) (c : ℂ) : IsSeed ψ (c • f) :=
  ⟨fun u hu g => by simp [h.whittaker u hu, mul_left_comm], h.smooth.smul c,
    h.compact.imp fun _ h => ⟨h.1, fun g hg => h.2 g (right_ne_zero_of_mul hg)⟩⟩

protected theorem IsSeed.right (h : IsSeed ψ f) (a : G k n) : IsSeed ψ (right a f) := by
  obtain ⟨C, hC, s⟩ := h.compact
  exact ⟨fun u hu g => by simp only [right, mul_assoc, h.whittaker u hu], h.smooth.right a, (· * a⁻¹) '' C,
    hC.image (by fun_prop), fun g hg => (s _ hg).imp fun u hu => ⟨hu.1, _, hu.2, by simp [mul_assoc]⟩⟩

protected theorem IsSeed.derivs (h : IsSeed ψ f) (L : List (Lie n)) : IsSeed ψ (derivs L f) := by
  obtain ⟨C, hC, s⟩ := h.compact
  refine ⟨h.whittaker.derivs L, h.smooth.derivs L, C, hC, fun g hg => ?_⟩
  obtain ⟨u, hu, c, hc, rfl⟩ := support_derivs_subset (φ := f) (isClosed_Uni.mul_right_of_isCompact hC) (fun g hg => by
    obtain ⟨u, hu, hc⟩ := s g hg
    exact ⟨u⁻¹, inv_mem hu, _, hc, by simp⟩) L hg
  exact ⟨u⁻¹, inv_mem hu, by simpa⟩

theorem IsSeed.bounded (h : IsSeed ψ f) : ∃ A, ∀ g, ‖f g‖ ≤ A :=
  (tame_of_compactMod h.smooth h.compact (fun u hu => ⟨_, norm_generic u, h.whittaker u hu⟩) 0).imp fun _ h => h.norm_le

theorem poincare_right (a : G k n) (f : G k n → ℂ) : poincare (right a f) = right a (poincare f) := by
  ext g; simp only [poincare, right, orbitSum, mul_assoc]

theorem poincare_smul (c : ℂ) (f : G k n → ℂ) : poincare (c • f) = c • poincare f := by
  ext g; simp only [poincare, orbitSum, Pi.smul_apply, smul_eq_mul, tsum_mul_left, integral_const_mul]

end

namespace Poincare

variable (k n) in
abbrev scalar (x : ℝ) : G k n := torus fun _ => realUnit k x 1

omit [IsImaginaryQuadratic k] in
theorem coe_realUnit (x : ℝ) : (realUnit k x 1).1 = ((Real.exp x : ℂ), 1) := by
  simp [realUnit, MulEquiv.prodUnits]

omit [IsImaginaryQuadratic k] in
theorem scalar_add (x y : ℝ) : scalar k n (x + y) = scalar k n x * scalar k n y := by
  rw [← map_mul]
  exact congrArg _ (funext fun _ => Units.ext (by simp [coe_realUnit, Complex.exp_add]))

omit [IsImaginaryQuadratic k] in
theorem continuous_scalar : Continuous (scalar k n) := by
  have c (i j) : Continuous fun x => scalar k n x i j := by
    simp only [torus_apply, coe_realUnit]
    split_ifs <;> fun_prop
  have zero : scalar k n 0 = 1 := by simpa using scalar_add (k := k) (n := n) 0 0
  have inv (x) : (scalar k n x)⁻¹ = scalar k n (-x) := inv_eq_of_mul_eq_one_right (by rw [← scalar_add, add_neg_cancel, zero])
  refine continuous_G_iff.2 ⟨c, fun i j => ?_⟩
  simp only [inv]
  exact (c i j).comp continuous_neg

def height (g : G k n) : ℝ := Real.log (absDet g) / (2 * n)

omit [IsImaginaryQuadratic k] in
theorem continuous_height : Continuous (height : G k n → ℝ) :=
  (continuous_absDet.log fun g => (absDet_pos g).ne').div_const _

theorem height_scalar_mul (hn : 0 < n) (x : ℝ) (g : G k n) : height (scalar k n x * g) = x + height g := by
  rw [height, absDet_mul, Real.log_mul (absDet_pos _).ne' (absDet_pos _).ne', absDet_realUnit, height]
  simp
  field_simp

theorem exists_bound (hn : 0 < n) {C : Set (G k n)} (hC : IsCompact C) : ∃ R > 0, ∃ M > 0, ∀ f : G k n → ℂ,
    (∀ g, f g ≠ 0 → ∃ u ∈ Uni k n, u * g ∈ C) → ∀ A, (∀ g, ‖f g‖ ≤ A) → ∀ g x,
      ‖orbitSum ⊤ f (scalar k n x * g)‖ ≤ (Metric.closedBall (-height g) R).indicator (fun _ => M * A) x := by
  obtain ⟨R, hR, le⟩ := (hC.image continuous_height).isBounded.exists_pos_norm_le
  obtain ⟨M, hM⟩ := exists_card_cosets_le hC
  refine ⟨R, hR, M + 1, by positivity, fun f s A hA g x => ?_⟩
  by_cases hx : x ∈ Metric.closedBall (-height g) R
  · obtain ⟨fin, card⟩ := Set.encard_le_coe_iff_finite_ncard_le.1 (hM ⊤ (scalar k n x * g))
    rw [Set.ncard_eq_toFinset_card _ fin] at card
    rw [Set.indicator_of_mem hx, orbitSum, tsum_eq_sum (s := fin.toFinset) fun c hc =>
      by_contra fun h => hc (fin.mem_toFinset.2 (s _ h))]
    refine (norm_sum_le_of_le _ fun _ _ => hA _).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card.trans M.le_succ) ((norm_nonneg _).trans (hA 1))
  · have (c : Cosets (⊤ : Subgroup (G k n))) : f (c.out.1 * (scalar k n x * g)) = 0 := by_contra fun h => hx (by
      obtain ⟨u, hu, mem⟩ := s _ h
      have := le _ ⟨_, mem, rfl⟩
      rw [height, absDet_mul, absDet_mul, absDet_of_mem_Uni hu, absDet_of_mem_global c.out.2.1, one_mul, one_mul,
        ← height, height_scalar_mul hn] at this
      simpa [Real.dist_eq] using this)
    simp [Set.indicator_of_notMem hx, orbitSum, this]

theorem integrable_ball (a R A : ℝ) : Integrable ((Metric.closedBall a R).indicator fun _ => A) :=
  (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall

theorem exists_norm_le (hn : 0 < n) {C : Set (G k n)} (hC : IsCompact C) : ∃ M > 0, ∀ f : G k n → ℂ,
    (∀ g, f g ≠ 0 → ∃ u ∈ Uni k n, u * g ∈ C) → ∀ A, (∀ g, ‖f g‖ ≤ A) → ∀ g, ‖poincare f g‖ ≤ M * A := by
  obtain ⟨R, hR, M, hM, le⟩ := exists_bound hn hC
  refine ⟨2 * R * M, by positivity, fun f s A hA g =>
    (norm_integral_le_of_norm_le (integrable_ball _ _ _) (.of_forall (le f s A hA g))).trans_eq ?_⟩
  rw [integral_indicator_const _ measurableSet_closedBall, Real.volume_real_closedBall hR.le, smul_eq_mul, ← mul_assoc]

theorem integrable (hn : 0 < n) (h : IsSeed ψ f) (g : G k n) : Integrable fun x => orbitSum ⊤ f (scalar k n x * g) := by
  obtain ⟨C, hC, s⟩ := h.compact
  obtain ⟨A, hA⟩ := h.bounded
  obtain ⟨R, -, M, -, le⟩ := exists_bound hn hC
  exact (integrable_ball _ _ _).mono' ((continuous_orbitSum ⊤ h.compact h.smooth.cont).comp
    (continuous_scalar.mul continuous_const)).aestronglyMeasurable (.of_forall (le f s A hA g))

theorem isSmooth_orbitSum (h : IsSeed ψ f) :
    IsSmooth (orbitSum ⊤ f) ∧ ∀ L, derivs L (orbitSum ⊤ f) = orbitSum ⊤ (derivs L f) := by
  obtain ⟨e, he⟩ := h.smooth.level
  have := isSmooth_tsum (f := fun (c : Cosets (⊤ : Subgroup (G k n))) g => f (c.out.1 * g)) (e := e)
    (fun c => h.smooth.left _) (fun c a ha g => by simp only [← mul_assoc, he a ha]) fun g => by
      obtain ⟨C, hC, mem⟩ := exists_compact_mem_nhds g
      exact ⟨C, mem, (finite_cosets ⊤ h.compact hC).subset fun c ⟨x, h₁, h₂⟩ => ⟨x, h₂, h₁⟩⟩
  simp only [derivs_left] at this
  exact this

theorem isSmooth (hn : 0 < n) (h : IsSeed ψ f) :
    IsSmooth (poincare f) ∧ ∀ L, derivs L (poincare f) = poincare (derivs L f) := by
  obtain ⟨sm, der⟩ := isSmooth_orbitSum h
  obtain ⟨e, he⟩ := sm.level
  have := isSmooth_integral (μ := volume) (f := fun x g => orbitSum ⊤ f (scalar k n x * g)) (e := e)
    (fun x => sm.left _) (fun x a ha g => by simp only [← mul_assoc, he a ha])
  simp only [derivs_left, der] at this
  refine this (fun L g => (integrable hn (h.derivs L) g).1) fun L g₀ => ?_
  obtain ⟨C, hC, s⟩ := (h.derivs L).compact
  obtain ⟨A, hA⟩ := (h.derivs L).bounded
  obtain ⟨R, -, M, hM, le⟩ := exists_bound hn hC
  refine ⟨_, integrable_ball (-height g₀) (R + 1) (M * A), _,
    continuous_height.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds _ one_pos),
    .of_forall fun x g hg => (le _ s A hA g x).trans ?_⟩
  refine Set.indicator_le_indicator_of_subset (Metric.closedBall_subset_closedBall' ?_)
    (fun _ => mul_nonneg hM.le ((norm_nonneg _).trans (hA 1))) x
  simpa using hg

omit [IsImaginaryQuadratic k] in
theorem automorphic (hψ : IsChar p₀ ψ) (h : IsSeed ψ f) : ∀ γ ∈ global k n, ∀ g, poincare f (γ * g) = poincare f g := by
  intro γ hγ g
  simp only [poincare, (commute_torus_const _ γ).left_comm,
    orbitSum_mul (H := ⊤) (h.whittaker.isPeriodic hψ) ⟨hγ, trivial⟩]

omit [IsImaginaryQuadratic k] in
theorem fixed_scalars (f : G k n → ℂ) : Fixed (scalars k n) (poincare f) := by
  intro a ha g
  obtain ⟨y, rfl⟩ := mem_scalars_iff.1 ha
  rw [← (commute_torus_const _ g).eq]
  refine Eq.trans ?_ (integral_add_right_eq_self (fun x => orbitSum ⊤ f (scalar k n x * g)) y)
  simp only [poincare, scalar_add, mul_assoc]

end Poincare

end AutomorphicGLn.Family.Spectral
