import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.TestFunction.RealMatrices
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.FiniteTestFunction

noncomputable section
namespace AutomorphicGLn.Family.Spectral
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField MeasureTheory ComplexConjugate

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {n p₀ p₁ : ℕ} {ψ : AddChar (Adele k) Circle}
  {q : ℕ} {a c g : G k n} {s s' : Finset (G k n)} {φ : G k n → ℂ}

def simpleSum (ψ : AddChar (Adele k) Circle) (p₀ q : ℕ) (s : Finset (G k n)) (g : G k n) : ℂ := ∑ c ∈ s, simple ψ p₀ q (g * c)

omit [IsImaginaryQuadratic k] in
theorem mem_Iwahori_of_simple_ne_zero (ha : a ∈ PrincipalCongruenceAdelic k n 1) (h : simple ψ p₀ q g ≠ 0) (h' : simple ψ p₀ q (g * a) ≠ 0) :
    a ∈ Iwahori k n p₀ q := by
  obtain ⟨c, u, κ, hu, hu1, hκ, rfl⟩ := exists_of_simple_ne_zero h
  obtain ⟨c', u', κ', hu', hu1', hκ', e⟩ := exists_of_simple_ne_zero h'
  obtain rfl : c = c' := by simpa [hu1, hu1', hκ.1.1, hκ'.1.1, ha.1] using congrArg infPart e
  rw [mul_assoc, mul_right_inj] at e
  have e' : a = κ⁻¹ * (u⁻¹ * u' * κ') := by rw [mul_assoc, ← e]; group
  rw [e'] at ha ⊢
  rw [Subgroup.mul_mem_cancel_left _ (inv_mem hκ.1), Subgroup.mul_mem_cancel_right _ hκ'.1] at ha
  exact mul_mem (inv_mem hκ) (mul_mem (mem_Iwahori_of_mem_Uni (mul_mem (inv_mem hu) hu') ha) hκ')

omit [IsImaginaryQuadratic k] in
theorem IsRealReps.eq_zero (hs : IsRealReps p₀ q s) (h : ∀ c ∈ RealIntegralMatrices k n, simple ψ p₀ q (g * c) = 0) : simpleSum ψ p₀ q s g = 0 :=
  Finset.sum_eq_zero fun c hc => h c (hs.mem c hc)

variable (hψ : IsChar p₀ ψ) (hn : 3 ≤ n)
include hψ hn

omit [IsImaginaryQuadratic k] in
theorem simpleSum_mul_atInfinity (g : G k n) (c : GL (Fin n) ℂ) (hs : IsRealReps p₀ q s) :
    simpleSum ψ p₀ q s (g * atInfinity c) = simpleSum ψ p₀ q s g :=
  Finset.sum_congr rfl fun a ha => by
    rw [(commute_atInfinity c (hs.mem a ha).2.1).right_comm, simple_mul_atInfinity hψ hn]

theorem IsRealReps.eq_simple (hs : IsRealReps p₀ q s) (ha : a ∈ RealIntegralMatrices k n) (h : simple ψ p₀ q (g * a) ≠ 0) :
    simpleSum ψ p₀ q s g = simple ψ p₀ q (g * a) := by
  obtain ⟨c, hc, m⟩ := hs.cover a ha
  have e : simple ψ p₀ q (g * c) = simple ψ p₀ q (g * a) := by
    simpa [mul_assoc, affine_of_mem_real hψ (mul_mem (inv_mem ha) (hs.mem c hc)).1] using simple_mul hψ hn m (g * a)
  rw [← e] at h ⊢
  refine Finset.sum_eq_single_of_mem c hc fun b hb ne => by_contra fun h' => ne (hs.unique c hc b hb ?_).symm
  exact mem_Iwahori_of_simple_ne_zero (mul_mem (inv_mem (hs.mem c hc)) (hs.mem b hb)).2 h (by simpa [mul_assoc] using h')

theorem IsRealReps.norm_le (hs : IsRealReps p₀ q s) (g : G k n) : ‖simpleSum ψ p₀ q s g‖ ≤ 1 := by
  by_cases! h : ∀ c ∈ RealIntegralMatrices k n, simple ψ p₀ q (g * c) = 0
  · simp [hs.eq_zero h]
  · obtain ⟨c, hc, h⟩ := h
    rw [hs.eq_simple hψ hn hc h]
    exact norm_simple_le _

theorem IsRealReps.mul_real (hs : IsRealReps p₀ q s) (ha : a ∈ RealIntegralMatrices k n) (g : G k n) :
    simpleSum ψ p₀ q s (g * a) = simpleSum ψ p₀ q s g := by
  by_cases! h : ∀ c ∈ RealIntegralMatrices k n, simple ψ p₀ q (g * c) = 0
  · rw [hs.eq_zero h, hs.eq_zero fun c hc => by rw [mul_assoc, h _ (mul_mem ha hc)]]
  · obtain ⟨c, hc, h⟩ := h
    rw [hs.eq_simple hψ hn hc h, hs.eq_simple hψ hn (mul_mem (inv_mem ha) hc) (by simpa [mul_assoc] using h)]
    simp [mul_assoc]

theorem IsRealReps.cut_eq (hs : IsRealReps p₀ 1 s) (h₁ : Splits k p₁) (ne : p₀ ≠ p₁) {j : ℕ} (hs' : IsRealReps p₀ (p₁ ^ j) s') :
    cut (p₁ ^ j) (simpleSum ψ p₀ 1 s) = simpleSum ψ p₀ (p₁ ^ j) s' := by
  ext g
  by_cases! h : ∀ c ∈ RealIntegralMatrices k n, simple ψ p₀ (p₁ ^ j) (g * c) = 0
  · rw [hs'.eq_zero h, cut, Set.indicator_apply_eq_zero]
    refine fun hg => hs.eq_zero fun c hc => by_contra fun h' => ?_
    obtain ⟨b, u, κ, hu, hu1, hκ, e⟩ := exists_of_simple_ne_zero h'
    obtain ⟨c', hc', m⟩ := exists_real_mul_mem hψ.prime h₁ ne hκ ((isRealMod_translate b hu).1 (e ▸ isRealMod_mul hg hc))
    refine simple_ne_zero hψ hn b hu hu1 m ?_
    rw [← h _ (mul_mem hc hc'), ← mul_assoc g, e]
    simp only [mul_assoc]
  · obtain ⟨c, hc, h⟩ := h
    obtain ⟨b, u, κ, hu, hu1, hκ, e⟩ := exists_of_simple_ne_zero h
    have hg : g ∈ {g | IsRealMod (p₁ ^ j) g} := by
      simpa [← e] using isRealMod_mul ((isRealMod_translate b hu).2 (isRealMod_of_mem hκ)) (inv_mem hc)
    rw [cut, Set.indicator_of_mem hg, hs'.eq_simple hψ hn hc h,
      hs.eq_simple hψ hn hc (e ▸ simple_ne_zero hψ hn b hu hu1 (Iwahori_le_one hκ)), e,
      simple_eq hψ hn b hu hu1 hκ, simple_eq hψ hn b hu hu1 (Iwahori_le_one hκ)]

omit hψ hn [IsImaginaryQuadratic k] in
theorem IsRealReps.mul_eq_sum (hs : IsRealReps p₀ q s) (hφ : IsArch ψ φ) :
    φ * simpleSum ψ p₀ q s = ∑ c ∈ s, right c (φ * simple ψ p₀ q) := by
  ext g
  simp only [Pi.mul_apply, simpleSum, Finset.mul_sum, Finset.sum_apply, right]
  exact Finset.sum_congr rfl fun c hc => by rw [hφ.eq_of_infPart (a := g * c) (b := g) (by simp [(hs.mem c hc).2.1])]

theorem IsRealReps.isTest (hs : IsRealReps p₀ 1 s) (hφ : IsArch ψ φ) (hK : Fixed (real k n ⊓ Kmax k n : Subgroup (G k n)) φ) :
    IsTest p₀ ψ 0 (φ * simpleSum ψ p₀ 1 s) := by
  have seed := hφ.isSeed hψ hn one_ne_zero
  refine ⟨fun u hu g => ?_, ?_, fun a ha g => ?_, fun a ha g => ?_, fun g hg => ?_⟩
  · simp only [hs.mul_eq_sum hφ, Finset.sum_apply, right, mul_assoc, seed.whittaker u hu, Finset.mul_sum]
  · rw [hs.mul_eq_sum hφ]
    exact isSmooth_sum fun c _ => seed.smooth.right c
  · refine congrArg₂ (fun x y : ℂ => x * y) (hφ.eq_of_infPart (by simp [ha.1])) (Finset.sum_congr rfl fun c hc => ?_)
    obtain ⟨m, e⟩ := mem_iwahori_of_mem_principalCongruenceAdelic (q := 1) hψ hn
      ((mul_one (p₀ ^ 2)).symm ▸ conj_mem_principalCongruenceAdelic (inv_mem (hs.mem c hc)).2.2.1 ha)
    have := simple_mul hψ hn m (g * c)
    rw [e] at this
    simpa [mul_assoc] using this
  · refine congrArg₂ (fun x y : ℂ => x * y) (hK a ha g) ?_
    have m : part {none}ᶜ a ∈ RealIntegralMatrices k n := ⟨part_mem_real (by
      rintro (_ | v) hv (_ | w) e <;> simp_all [under, (prime_below _).ne_zero.symm]) ha.1,
      mem_principalCongruenceAdelic_one.2 ⟨mem_At_finite_iff.1 (part_mem_At _ a), (part_mem_maximalCompact _ ha.2).2⟩⟩
    rw [← part_mul_part_compl {none} a, ← mul_assoc, hs.mul_real hψ hn m, part_none, simpleSum_mul_atInfinity hψ hn _ _ hs]
  · rw [Function.mem_support, hs.mul_eq_sum hφ, Finset.sum_apply] at hg
    obtain ⟨c, hc, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
    exact (mul_maximalCompact_mem_supp_iff (principalCongruence_le_maximalCompact _ (hs.mem c hc).2)).1 (hφ.support_mul_simple h)

theorem IsRealReps.flicker_eq (hs : IsRealReps p₀ 1 s) (h : IsTest p₀ ψ 0 (φ * simpleSum ψ p₀ 1 s)) :
    flickerIntegral₂ (φ * simpleSum ψ p₀ 1 s) =
      ∫ x : Fin n → ℝ, φ (torus fun i => realUnit k (x i) 1) * (∏ i, Real.exp (x i) ^ (2 * i.1 + 1 - n : ℤ) : ℝ) := by
  have snd (x d) : (realUnit k x d).1.2 = (principal k (d.1 : k)).2 := rfl
  rw [flickerIntegral₂, tsum_eq_single 1]
  · congr 1 with x
    have e : (torus fun i => realUnit k (x i) 1) = atInfinity (infPart (torus fun i => realUnit k (x i) 1)) := by
      refine Units.ext (Matrix.ext fun i j => Prod.ext rfl ?_)
      rw [atInfinity_apply, torus_apply, Matrix.one_apply]
      split_ifs <;> simp [snd]
    have one : simple ψ p₀ 1 ((torus fun i => realUnit k (x i) 1) * 1) = 1 := by
      rw [e, ← mul_one (1 : G k n), simple_eq hψ hn _ (one_mem _) (map_one _) (one_mem _), affine_one_eq hn, generic_one, mul_one]
    simp [(hs.eq_simple hψ hn (one_mem _) (one ▸ one_ne_zero)).trans one]
  · intro d ne
    refine integral_eq_zero_of_ae (.of_forall fun x => mul_eq_zero_of_left (by_contra fun h0 => ne ?_) _)
    obtain ⟨int, le⟩ := torus_mem_supp.1 (h.support h0)
    rw [neg_zero, Real.exp_zero] at le
    ext i
    have : ‖(realUnit k (x i) (d i)).1.2‖ = 1 := by
      refine (int i).1.finNorm_le.antisymm (le.trans ?_)
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      refine mul_le_of_le_one_right (finNorm_nonneg _) ?_
      rw [← finNorm_prod]
      exact (IsInt.prod fun j _ => (int j).1).finNorm_le
    rw [snd, finNorm_ratCast (d i).2.ne', inv_eq_one] at this
    exact (pow_eq_one_iff_of_nonneg (d i).2.le two_ne_zero).1 (by exact_mod_cast this)

end AutomorphicGLn.Family.Spectral
