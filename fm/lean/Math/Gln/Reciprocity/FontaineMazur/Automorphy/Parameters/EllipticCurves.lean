import Gln.Reciprocity.FontaineMazur.Automorphy.Parameters.Forms
import Gln.Reciprocity.FontaineMazur.Automorphy.Parameters.Modularity
import Gln.Reciprocity.FontaineMazur.Automorphy.Parameters.Reduction
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas

open NumberField Filter Polynomial FontaineMazurTheory.Local.Parameters SymmetricPowerDeduction.Loc

namespace FontaineMazurTheory.Automorphy.Parameters

namespace Curves

theorem parameterTrace_eq_steinberg_of_pole {x : WeilDeligneTheory.Pt} {φ : WeilDeligneTheory.Par x} (tempered : IsTemperedParameter₂ φ) (rank : parameterDim φ = 2) (pole : ParameterLFactorInv φ (-(1 / 2)) = 0) {g : CharactersWithLocalConditions.G}
    (hg : g ∈ x.W) : WeilDeligneTheory.chP x φ g = WeilDeligneTheory.nrm x.k x.P (1 / 2) g + WeilDeligneTheory.nrm x.k x.P (-(1 / 2)) g := by
  obtain ⟨⟨⟨θ, j⟩, t⟩, mem, zero⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 pole)
  obtain rfl : t = 0 := tempered _ mem
  have unr : WeilDeligneTheory.IsUnramifiedIrreducible θ := by_contra fun no => one_ne_zero ((if_neg no).symm.trans zero)
  have eq := sub_eq_zero.1 ((if_pos unr).symm.trans zero)
  have big := (WeilDeligneTheory.weil.phi x).2.2.1
  obtain rfl : j = 1 := by
    have norm := congrArg norm eq
    rw [norm_mul, unr.norm WeilDeligneTheory.weil x, one_mul, norm_one, Complex.norm_natCast_cpow_of_pos (by omega), ← Real.rpow_zero x.q,
      Real.rpow_right_inj (by positivity) (mod_cast big.ne')] at norm
    norm_num at norm
    exact_mod_cast (by linarith : (j : ℝ) = 1)
  have pos (θ : WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P) : 0 < ⌊(θ.1 1).re⌋₊ := by
    obtain ⟨n, ρ, -, irr, -, e⟩ := θ.2
    rw [e, show WeilDeligneTheory.ch ρ 1 = (ρ 1).trace from dif_pos (one_mem _)]
    simpa using irr.1
  obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem mem
  obtain rfl : rest = 0 := Multiset.eq_zero_of_forall_notMem fun b hb => by
    obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem hb
    simp only [parameterDim, Multiset.map_cons, Multiset.sum_cons] at rank
    change ⌊(θ.1 1).re⌋₊ * 2 + (⌊(b.1.1.1 1).re⌋₊ * b.1.2.succ + _) = 2 at rank
    have := pos θ; have := Nat.mul_pos (pos b.1.1) b.1.2.succ_pos
    omega
  have one : θ.1 g = 1 := by rw [unr.val WeilDeligneTheory.weil x hg, show θ.1 (WeilDeligneTheory.Phi x.k x.P) = 1 by simpa using eq.symm, one_zpow]
  change θ.1 g * WeilDeligneTheory.seg x 1 (0 : ℝ) g + 0 = _
  norm_num [one, WeilDeligneTheory.seg, Finset.sum_range_succ]

theorem exists_roots (t : ℂ) : ∃ x y, x * y = 1 ∧ x + y = t ∧ (X ^ 2 - C t * X + 1 : ℂ[X]).roots = {x, y} := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ 2 - 4) two_pos
  obtain ⟨x, y, one, rfl⟩ : ∃ x y, x * y = 1 ∧ x + y = t := ⟨(t + d) / 2, (t - d) / 2, by linear_combination -hd / 4, by ring⟩
  refine ⟨x, y, one, rfl, (congrArg roots ?_).trans (roots_multiset_prod_X_sub_C _)⟩
  rw [← C_1, ← one]; simp; ring

theorem unramified_and_satake_eq_of_spherical [Correspondence] (π : AutomorphicRepresentationsGL.UC rationals) {v} (spherical : (π.1.2.loc v).Sph) :
    Unr ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) ∧ sat ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) = RamanujanSelberg.satR π.1.2 v := by
  obtain ⟨α, h⟩ := RankinSelbergTheory.hecke_ex (LocalCoefficients.locF_holds _ _ π.1.2 v).1.1 spherical
  obtain ⟨β, h, eq⟩ := Classical.epsilon_spec (p := fun t => ∃ α, AutomorphicRepresentationsGL.HeckeM (π.1.2.loc v) α ∧ t = AutomorphicRepresentationsGL.ms α) ⟨_, α, h, rfl⟩
  exact (sat_of_heckeM h).imp_right (·.trans eq.symm)

end Curves

open Curves in
theorem curves [Correspondence] [Modularity] : ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ∃ P ∈ cuspidal, P.real = {(.induced 1, 0)} ∧
    (∀ᶠ p : Nat.Primes in cofinite, ∃ α β : ℂ, α * β = (p : ℕ) ∧
      α + β = (p : ℕ) + 1 - Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point ∧
      ∀ j φ, HasDegree j φ → P.trace p j φ = (α ^ j + β ^ j) / (√(p : ℕ) : ℝ) ^ j) ∧
    ∀ q : Nat.Primes, W = ⟨1, 0, 0, 0, (q : ℕ)⟩ →
      ∀ j φ, HasDegree j φ → P.trace q j φ = (1 + ((q : ℕ) : ℂ) ^ j) / (√(q : ℕ) : ℝ) ^ j := by
  intro W ne
  have : (curve W).IsElliptic := ⟨(curve_ne_zero ne).isUnit⟩
  obtain ⟨f, weight, fits⟩ := Modularity.form rationals (curve W)
  let π : AutomorphicRepresentationsGL.UC rationals := ⟨⟨2, f⟩, two_pos, weight.1⟩
  have tempered := Correspondence.transfers.c3a rationals π (show 2 ≤ 5 by norm_num)
  obtain ⟨P, h⟩ := exists_writes (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π)
  have root (p : Nat.Primes) : ((√(p : ℕ) : ℝ) : ℂ) ≠ 0 := by simp [p.2.ne_zero]
  have square (p : ℕ) : ((√p : ℝ) : ℂ) * (√p : ℝ) = p := mod_cast Real.mul_self_sqrt p.cast_nonneg
  refine ⟨P, ⟨π, tempered, h⟩, ?_, ?_, fun q eq j φ deg => ?_⟩
  · rw [h.real, show (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).re realPlace = _ from weight.2 _]; simp [realBlock]
  · filter_upwards [Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually W.Δ.natAbs.divisors.eventually_cofinite_notMem] with p no
    obtain ⟨good, count⟩ := good ne fun d => no (Nat.mem_divisors.2 ⟨Int.natCast_dvd.1 d, Int.natAbs_ne_zero.2 ne⟩)
    obtain ⟨unr, same⟩ := unramified_and_satake_eq_of_spherical π (fits _ good).1
    obtain ⟨x, y, prod, sum, roots⟩ := exists_roots (TotallyRealModularity.a (curve W) (placeAt p) / (√(TotallyRealModularity.q (placeAt p)) : ℝ))
    refine ⟨x * (√(p : ℕ) : ℝ), y * (√(p : ℕ) : ℝ), by rw [mul_mul_mul_comm, prod, square, one_mul], ?_, fun j φ deg => ?_⟩
    · rw [← add_mul, sum, TotallyRealModularity.q, absNorm_placeAt, div_mul_cancel₀ _ (root p), count]; push_cast; rfl
    · rw [h.trace_of_unr unr deg, same.trans ((fits _ good).2.trans roots), eq_div_iff (pow_ne_zero j (root p))]
      simp [mul_pow, add_mul]
  obtain ⟨pole, split⟩ := split ne eq
  have factor := Modularity.factors rationals (curve W) f weight fits _ pole (-(1 / 2))
  rw [if_pos split, neg_add_cancel, neg_zero, Complex.cpow_zero, sub_self] at factor
  have half : ((q : ℕ) : ℂ) ^ (1 / 2 : ℂ) = (√(q : ℕ) : ℝ) := by rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg _)]; simp
  rw [h.trace_eq deg, parameterTrace_eq_steinberg_of_pole (tempered.1 _) (dim_parameter_finite π _) factor (hasDegree_iff_deg.1 deg).1, nrm_eq deg, nrm_eq deg, neg_neg,
    Complex.cpow_neg, half, eq_div_iff (pow_ne_zero j (root q)), add_mul, ← mul_pow, ← mul_pow, square, inv_mul_cancel₀ (root q), one_pow]

end FontaineMazurTheory.Automorphy.Parameters
