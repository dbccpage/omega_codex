import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.AdelicHypotheses
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.LFunctionHypotheses
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.PrimePowers

noncomputable section
namespace AutomorphicGLn.Family.Spectral.Phase
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse ComplexConjugate Filter Topology
open scoped ComplexOrder

theorem prod_one_sub_nonneg {m : Multiset ℂ} (symm : m.map conj = m) (le : ∀ z ∈ m, ‖z‖ ≤ 1) {x : ℝ} (h0 : 0 ≤ x)
    (h1 : x < 1) : 0 ≤ (m.map (1 - · * (x : ℂ))).prod := by
  have slit (z) (hz : z ∈ m) : 1 - z * (x : ℂ) ∈ Complex.slitPlane := by
    rw [sub_eq_add_neg]
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    nlinarith [le z hz]
  set S := (m.map fun z => Complex.log (1 - z * (x : ℂ))).sum with hS
  have e : (m.map (1 - · * (x : ℂ))).prod = Complex.exp S := by
    rw [hS, Complex.exp_multiset_sum, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun z hz => (Complex.exp_log (Complex.slitPlane_ne_zero (slit z hz))).symm)
  have real : conj S = S := by
    conv_rhs => rw [hS, ← symm, Multiset.map_map]
    rw [hS, map_multiset_sum, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun z hz => ?_)
    simpa using (Complex.log_conj _ (Complex.slitPlane_arg_ne_pi (slit z hz))).symm
  rw [e, ← Complex.conj_eq_iff_re.1 real, ← Complex.ofReal_exp]
  exact Complex.zero_le_real.2 (Real.exp_pos _).le

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {F : Forms k} {σ : F.Form}

theorem asai_nonneg (hF : F.ImaginaryQuadraticCuspFormHypotheses) (hσ : F.IsRegular σ) (v : Place k) {s : ℝ} (hs : 0 < s) : 0 ≤ asaiEulerFactorInv F σ v s := by
  have le (v) (z) (hz : z ∈ F.α σ v) : ‖z‖ ≤ 1 := by simpa [hF.tempered σ hσ] using hF.bound σ v z hz
  have h0 : 0 ≤ (below v : ℝ) ^ (-s) := by positivity
  have h1 : (below v : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (mod_cast (prime_below v).one_lt) (by linarith)
  unfold asaiEulerFactorInv
  generalize (below v : ℝ) ^ (-s) = x at h0 h1
  dsimp only
  split_ifs with h
  · have symm : (F.α σ v).map conj = F.α σ v := by rw [← hσ.selfDual, h]
    refine mul_nonneg (prod_one_sub_nonneg symm (le v) h0 h1) ?_
    have := prod_one_sub_nonneg (m := ((F.α σ v).powersetCard 2).map Multiset.prod) (x := x ^ 2) ?_ ?_
      (by positivity) (by nlinarith)
    · simpa [Multiset.map_map] using this
    · conv_rhs => rw [← symm, Multiset.powersetCard_map]
      simp [Multiset.map_map, map_multiset_prod]
    · intro z hz
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hz
      obtain ⟨sub, card⟩ := Multiset.mem_powersetCard.1 ht
      obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 card
      simpa using norm_mul_le_of_le (le v a (Multiset.mem_of_le sub (by simp))) (le v b (Multiset.mem_of_le sub (by simp)))
  · refine prod_one_sub_nonneg ?_ ?_ h0 h1
    · rw [hσ.selfDual]
      simp only [tensor, SProd.sprod, Multiset.product, Multiset.map_bind, Multiset.map_map]
      rw [Multiset.bind_map_comm]
      simp [mul_comm]
    · intro z hz
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hz
      simpa using norm_mul_le_of_le (le _ _ (Multiset.mem_product.1 ha).1) (le _ _ (Multiset.mem_product.1 ha).2)

theorem residue_nonneg (hF : F.ImaginaryQuadraticCuspFormHypotheses) (hσ : F.IsRegular σ) {ι : Type} (P : ι → Place k) {R : ℂ}
    (h : Tendsto (fun s : ℝ => (s - 1) * ∏' p, (asaiEulerFactorInv F σ (P p) s)⁻¹) (𝓝[>] 1) (𝓝 R)) : 0 ≤ R := by
  refine ge_of_tendsto h (eventually_nhdsWithin_of_forall fun s (hs : 1 < s) => mul_nonneg ?_ ?_)
  · exact_mod_cast sub_nonneg.2 hs.le
  by_cases m : Multipliable fun p => (asaiEulerFactorInv F σ (P p) s)⁻¹
  · exact ge_of_tendsto' m.hasProd fun t => Finset.prod_nonneg fun p _ =>
      inv_nonneg.2 (asai_nonneg hF hσ _ (by linarith))
  · rw [tprod_eq_one_of_not_multipliable m]
    exact zero_le_one

end AutomorphicGLn.Family.Spectral.Phase
