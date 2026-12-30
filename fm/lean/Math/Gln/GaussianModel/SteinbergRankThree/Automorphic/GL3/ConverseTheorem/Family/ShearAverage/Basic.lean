import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ShearAverage.BlockMatrices
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ShearAverage.FundamentalDomain
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ShearAverage.TermCount

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory Matrix
open scoped Pointwise
set_option linter.unusedSectionVars false

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {n r m p₀ : ℕ} {ψ : AddChar (Adele k) Circle}
  {F W W' : G k n → ℂ} {y : ℝ}

variable (e : r + (m + 1) = n)

namespace Sharp

theorem integrable_shear (hF : IsCompactWhittaker ψ F) (a : G k r) (g : G k n) :
    Integrable fun y => F (block e a 0 1 * shear e y * g) := by
  obtain ⟨s, Y, hY, h⟩ := exists_finite_shear e hF.compact (isCompact_singleton (x := g))
  exact (hF.continuous.comp (by fun_prop)).integrable_of_hasCompactSupport (.intro hY ((h g rfl).1 a))

theorem summable_shear (hF : CompactMod (Uni k n) F) (g : G k n) :
    Summable fun c : Cosets (⊤ : Subgroup (G k r)) => ∫ y, F (block e c.out.1 0 1 * shear e y * g) := by
  obtain ⟨s, Y, hY, h⟩ := exists_finite_shear e hF (isCompact_singleton (x := g))
  exact summable_of_ne_finset_zero (s := s) fun c hc => by simp [(h g rfl).2 c hc]

theorem exists_dominated (cont : Continuous F) (hF : CompactMod (Uni k n) F) (a : G k r) (g₀ : G k n) :
    ∃ b : Mat k m r → ℝ, Integrable b ∧ ∃ U ∈ nhds g₀, ∀ y, ∀ g ∈ U, ‖F (block e a 0 1 * shear e y * g)‖ ≤ b y := by
  obtain ⟨C, hC, hg⟩ := exists_compact_mem_nhds g₀
  obtain ⟨s, Y, hY, h⟩ := exists_finite_shear e hF hC
  obtain ⟨A, hA⟩ := (hY.prod hC).exists_bound_of_continuousOn (f := fun p => F (block e a 0 1 * shear e p.1 * p.2))
    (cont.comp (by fun_prop)).continuousOn
  refine ⟨Y.indicator fun _ => A, (integrable_indicator_iff hY.measurableSet).2 (integrableOn_const hY.measure_ne_top),
    C, hg, fun y g hg => ?_⟩
  by_cases hy : y ∈ Y
  · simpa [hy] using hA (y, g) ⟨hy, hg⟩
  · simp [hy, (h g hg).1 a y hy]

theorem integral_shear_mirabolic_comm {p : G k (m + 1)} (hp : p ∈ MirabolicSubgroup₄ k (m + 1)) (one : absDet p = 1) (φ : G k n → ℂ) :
    ∫ y, φ (block e 1 0 p * shear e y) = ∫ y, φ (shear e y * block e 1 0 p) := by
  simp only [mul_shear e hp]
  exact integral_mul_left (a := p.1.submatrix Fin.castSucc Fin.castSucc) (det_submatrix_of_mem_mirabolic hp ▸ isUnits_det_units p)
    (by rw [det_submatrix_of_mem_mirabolic hp]; exact one) fun y => φ (shear e y * block e 1 0 p)

theorem sharp_shear_mul (y₀ : Mat k m r) (g : G k n) : sharp e F (shear e y₀ * g) = sharp e F g :=
  tsum_congr fun c => by
    rw [← integral_add_right_eq_self (fun y => F (block e c.out.1 0 1 * shear e y * g)) y₀]
    simp only [shear_add, mul_assoc]

theorem sharp_block_mul_eq_tsum {p : G k (m + 1)} (hp : p ∈ MirabolicSubgroup₄ k (m + 1)) (one : absDet p = 1) (g : G k n) :
    sharp e F (block e 1 0 p * g) = ∑' c : Cosets (⊤ : Subgroup (G k r)), ∫ y, F (block e c.out.1 0 p * shear e y * g) :=
  tsum_congr fun c => by
    have : block e c.out.1 0 p = block e c.out.1 0 1 * block e 1 0 p := by simp [block_mul]
    simpa only [this, mul_assoc] using (integral_shear_mirabolic_comm e hp one fun x => F (block e c.out.1 0 1 * x * g)).symm

end Sharp
open Sharp

theorem sharp_right (a g : G k n) : sharp e (right a F) g = sharp e F (g * a) := by simp only [sharp, right, mul_assoc]

theorem sharp_smul (c : ℂ) : sharp e (c • F) = c • sharp e F := by
  funext g
  simp only [sharp, Pi.smul_apply, smul_eq_mul, integral_const_mul, tsum_mul_left]

theorem sharp_add (hW : IsCompactWhittaker ψ W) (hW' : IsCompactWhittaker ψ W') : sharp e (W + W') = sharp e W + sharp e W' := by
  funext g
  simp only [sharp, Pi.add_apply]
  rw [← (summable_shear e hW.compact g).tsum_add (summable_shear e hW'.compact g)]
  exact tsum_congr fun c => integral_add (integrable_shear e hW _ g) (integrable_shear e hW' _ g)

theorem sharp_sum {ι : Type} (s : Finset ι) {f : ι → G k n → ℂ} (hf : ∀ i ∈ s, IsCompactWhittaker ψ (f i)) :
    sharp e (∑ i ∈ s, f i) = ∑ i ∈ s, sharp e (f i) := by
  funext g
  simp only [sharp, Finset.sum_apply]
  rw [← Summable.tsum_finsetSum fun i hi => summable_shear e (hf i hi).compact g]
  exact tsum_congr fun c => integral_finsetSum _ fun i hi => integrable_shear e (hf i hi) _ g

theorem fixed_sharp {H : Set (G k n)} (hF : Fixed H F) : Fixed H (sharp e F) := fun a ha g => by
  simp only [sharp, ← mul_assoc, hF a ha]

theorem continuous_sharp (hF : IsCompactWhittaker ψ F) : Continuous (sharp e F) := continuous_iff_continuousAt.2 fun g₀ => by
  obtain ⟨C, hC, hg⟩ := exists_compact_mem_nhds g₀
  obtain ⟨s, Y, hY, h⟩ := exists_finite_shear e hF.compact hC
  refine ContinuousAt.congr (f := fun g => ∑ c ∈ s, ∫ y, F (block e c.out.1 0 1 * shear e y * g))
    (tendsto_finsetSum _ fun c _ => ?_) (Filter.eventually_of_mem hg fun g hg => (tsum_eq_sum fun c hc => by simp [(h g hg).2 c hc]).symm)
  obtain ⟨b, hb, U, hU, le⟩ := exists_dominated e hF.continuous hF.compact c.out.1 g₀
  have := hF.continuous
  exact continuousAt_of_dominated (F := fun g y => F (block e c.out.1 0 1 * shear e y * g))
    (.of_forall fun g => Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.eventually_of_mem hU fun g hg => .of_forall fun y => le y g hg) hb (.of_forall fun y => by fun_prop)

theorem isSmooth_sharp (hF : IsSmooth F) (cpt : CompactMod (Uni k n) F) :
    IsSmooth (sharp e F) ∧ ∀ L, derivs L (sharp e F) = sharp e (derivs L F) := by
  obtain ⟨l, hl⟩ := hF.level
  have one (a : G k r) := isSmooth_integral (μ := volume) (f := fun y g => F (block e a 0 1 * shear e y * g)) (e := l)
    (fun y => hF.left _) (fun y b hb g => by simp only [← mul_assoc, hl b hb])
    (fun L g => by have := hF.continuous L; simp only [derivs_left]; exact Continuous.aestronglyMeasurable (by fun_prop))
    fun L g₀ => by
      obtain ⟨b, hb, U, hU, le⟩ := exists_dominated e (hF.continuous L) (compactMod_derivs cpt L) a g₀
      exact ⟨b, hb, U, hU, .of_forall (by simpa only [derivs_left] using le)⟩
  have := isSmooth_tsum (e := l) (fun c : Cosets (⊤ : Subgroup (G k r)) => (one c.out.1).1)
    (fun c b hb g => by simp only [← mul_assoc, hl b hb]) fun g₀ => by
      obtain ⟨C, hC, hg⟩ := exists_compact_mem_nhds g₀
      obtain ⟨s, Y, hY, h⟩ := exists_finite_shear e cpt hC
      exact ⟨C, hg, s.finite_toSet.subset fun c ⟨g, ne, hg⟩ => not_not.1 fun hc => ne (by simp [(h g hg).2 c hc])⟩
  simp only [(one _).2] at this
  simp only [derivs_left] at this
  exact this

theorem sharp_block (h : G k r) (x : Matrix (Fin (m + 1)) (Fin r) (Adele k)) (g : G k (m + 1)) :
    sharp e F (block e h x g) = sharp e F (frame e h (x (Fin.last m)) g) := by
  rw [block_eq_shear_mul, sharp_shear_mul]

theorem Sharp.sharp_mirabolic_mul_block {p : G k (m + 1)} (hp : p ∈ MirabolicSubgroup₄ k (m + 1)) (h x g) :
    sharp e F (block e 1 0 p * block e h x g) = sharp e F (frame e h (x (Fin.last m)) (p * g)) := by
  rw [block_mul, sharp_block, one_mul, Matrix.zero_mul, zero_add]
  congr 2
  funext j
  simp [mul_apply, hp (Fin.last m) _ rfl, one_apply]

theorem sharp_global_mul (hψ : IsChar p₀ ψ) (hF : IsWhittaker ψ F) {γ : G k r} (hγ : γ ∈ global k r) (h : G k r)
    (z : Fin r → Adele k) (g : G k (m + 1)) : sharp e F (frame e (γ * h) z g) = sharp e F (frame e h z g) := by
  have mul (a b : G k r) : block e (a * b) 0 1 = block e a 0 1 * block e b 0 1 := by simp [block_mul]
  rw [← block_mul_frame]
  generalize frame e h z g = x
  have per : IsPeriodic fun a => ∫ y, F (block e a 0 1 * shear e y * x) := fun u hu a => by
    simp only [mul, mul_assoc, hF _ ((block_mem_Uni e u 0 1).2 ⟨hu.2, rfl, one_mem _⟩), generic_block,
      generic_of_global hψ hu.1, generic_one, one_mul]
  have := orbitSum_mul (H := ⊤) per ⟨hγ, trivial⟩ 1
  simp only [orbitSum, mul_one] at this
  refine (tsum_congr fun c => ?_).trans this
  rw [← Sharp.integral_mul_right (absDet_of_mem_global hγ) fun y => F (block e (c.out.1 * γ) 0 1 * shear e y * x)]
  congr with y
  rw [mul, mul_assoc _ (block e γ 0 1), ← shear_mul_block]
  simp only [mul_assoc]

theorem isWhittaker_sharp (hF : IsWhittaker ψ F) (h : G k r) (z : Fin r → Adele k) :
    IsWhittaker ψ fun g => sharp e F (frame e h z g) := fun u hu g => by
  have := sharp_mirabolic_mul_block e (F := F) (Uni_le_Mir hu) h (.of (Fin.snoc 0 z)) g
  rw [show Matrix.of (Fin.snoc 0 z) (Fin.last m) = z from Fin.snoc_last (α := fun _ => Fin r → Adele k) _ _,
    sharp_block_mul_eq_tsum e (Uni_le_Mir hu) (absDet_of_mem_Uni hu)] at this
  refine this.symm.trans ((tsum_congr fun c => ?_).trans tsum_mul_left)
  have : block e c.out.1 0 u = block e 1 0 u * block e c.out.1 0 1 := by simp [block_mul]
  simp only [this, mul_assoc, hF _ ((block_mem_Uni e 1 0 u).2 ⟨one_mem _, rfl, hu⟩), generic_block, generic_one, one_mul,
    integral_const_mul, frame]

theorem isWhittaker_reduced (hF : IsWhittaker ψ F) (z : Fin r → Adele k) (h : G k r) : IsWhittaker ψ (reduced e F z h) :=
  fun u hu g => by
    have := isWhittaker_sharp e hF h z u hu g
    simp only at this
    simp only [reduced, this, absDet_mul, absDet_of_mem_Uni hu, one_mul, mul_assoc]

theorem continuous_reduced (hF : IsCompactWhittaker ψ F) (z : Fin r → Adele k) (h : G k r) : Continuous (reduced e F z h) :=
  ((continuous_sharp e hF).comp (by fun_prop)).mul
    (Complex.continuous_ofReal.comp (continuous_absDet.rpow_const fun g => .inl (absDet_pos g).ne'))

theorem Sharp.reduced_mul {a : G k (m + 1)} (ha : a ∈ Kmax k (m + 1)) (hF : ∀ g, F (g * block e 1 0 a) = F g) (z h g) :
    reduced e F z h (g * a) = reduced e F z h g := by
  have : frame e h z (g * a) = frame e h z g * block e 1 0 a := by simp [frame_mul_block]
  simp only [reduced, sharp, this, ← mul_assoc, hF, absDet_mul, absDet_of_mem_maximalCompact ha, mul_one]

theorem fixed_real_reduced (hF : Fixed (real k n ⊓ Kmax k n : Subgroup (G k n)) F) (z : Fin r → Adele k) (h : G k r) :
    Fixed (real k (m + 1) ⊓ Kmax k (m + 1) : Subgroup (G k (m + 1))) (reduced e F z h) := fun a ha =>
  reduced_mul e ha.2 (hF _ ⟨(block_mem_real e 1 0 a).2 ⟨one_mem _, fun _ _ => zero_mem _, ha.1⟩,
    block_mem_maximalCompact e 1 a (one_mem _) ha.2⟩) z h

theorem fixed_level_reduced {q : ℕ} (hF : Fixed (PrincipalCongruenceAdelic k n q) F) (z : Fin r → Adele k) (h : G k r) :
    Fixed (PrincipalCongruenceAdelic k (m + 1) q) (reduced e F z h) := fun a ha =>
  reduced_mul e (principalCongruence_le_maximalCompact q ha) (hF _ (block_mem_principalCongruenceAdelic e 1 0 a (one_mem _) (by simp) ha)) z h

end AutomorphicGLn.Family
