import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.ClassicalForms.BorelJacquetCuspForms

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix Polynomial
open scoped Classical

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence
open RamanujanSelberg (G Ad Pl lie finitePlaceEmbedding q)
open AutomorphicRepresentation (rt)
open FlathDecomposition (RealPlace realPlaceEmbedding₂ complexPlaceAdelicEmbedding)
open AutomorphicRepComparison.Z.P (iR iC)
open GeneralLinearForms.RankinSelbergDefinitions (Lev pv gv)
open GeneralLinearForms.BorelJacquet (Lie D LieLaplacian CompactLaplacian pl St_lie borelJacquet_lie_algebra_action exponentials_generate lf_env)
open GeneralLinearForms.Main.Top

namespace Spec
theorem exp_skew {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (Y : Matrix (Fin n) (Fin n) 𝕜) (h : star Y = -Y) : (Matrix.isUnit_exp Y).unit.val * star (Matrix.isUnit_exp Y).unit.val = 1 := by
  have : IsTopologicalRing 𝕜 := NonUnitalSeminormedRing.toIsTopologicalRing
  rw [IsUnit.unit_spec, star_eq_conjTranspose, ← Matrix.exp_conjTranspose, ← star_eq_conjTranspose, h, ← Matrix.exp_add_of_commute _ _ (Commute.refl Y).neg_right, add_neg_cancel]
  exact @NormedSpace.exp_zero _ _ _ (_)
theorem skew {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (t : ℝ) (X : Matrix (Fin n) (Fin n) 𝕜) : star ((t : 𝕜) • (X - star X)) = -((t : 𝕜) • (X - star X)) := by
  rw [star_smul, star_sub, star_star, RCLike.star_def, RCLike.conj_ofReal, ← smul_neg, neg_sub]
theorem exp_rot (Y : Matrix (Fin 2) (Fin 2) ℝ) (h : star Y = -Y) : ∃ θ, (Matrix.isUnit_exp Y).unit = rot θ := by
  have u := exp_skew Y h
  have d : (Matrix.isUnit_exp Y).unit.val.det = 1 := by
    have := congrArg det (exp_skew ((2⁻¹ : ℝ) • Y) (by rw [star_smul, h, star_trivial, smul_neg]))
    rw [IsUnit.unit_spec, det_mul, star_eq_conjTranspose, det_conjTranspose, star_trivial, ← det_mul, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, det_one] at this
    rwa [show (2⁻¹ + 2⁻¹ : ℝ) = 1 by norm_num, one_smul] at this
  suffices ∃ θ, (Matrix.isUnit_exp Y).unit.val = !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] from this.imp fun θ e => Units.ext e
  generalize (Matrix.isUnit_exp Y).unit.val = o at u d
  have a : o 0 0 * o 0 0 + o 0 1 * o 0 1 = 1 := by simpa [Matrix.mul_apply] using congrFun (congrFun u 0) 0
  have b : o 1 0 * o 1 0 + o 1 1 * o 1 1 = 1 := by simpa [Matrix.mul_apply] using congrFun (congrFun u 1) 1
  rw [det_fin_two] at d
  have e : o 1 1 = o 0 0 := by nlinarith [sq_nonneg (o 1 1 - o 0 0), sq_nonneg (o 1 0 + o 0 1)]
  have f : o 1 0 = -o 0 1 := by nlinarith [sq_nonneg (o 1 1 - o 0 0), sq_nonneg (o 1 0 + o 0 1)]
  have m : ‖(⟨o 0 0, o 0 1⟩ : ℂ)‖ = 1 := by rw [Complex.norm_def, Complex.normSq_mk, a, Real.sqrt_one]
  refine ⟨Complex.arg ⟨o 0 0, o 0 1⟩, ?_⟩
  rw [Complex.cos_arg (norm_ne_zero_iff.1 (m ▸ one_ne_zero)), Complex.sin_arg, m, div_one, div_one, ← f]
  conv_rhs => enter [2, 2, 1, 2, 1]; rw [← e]
  exact eta_fin_two o

theorem lie_scalar {𝕜 H : Type} [RCLike 𝕜] [Group H] {n : ℕ} (j : GL (Fin n) 𝕜 →* H) (X : Matrix (Fin n) (Fin n) 𝕜) (P : (H → ℂ) → Prop)
    (h : ∀ t : ℝ, ∃ c : ℂ, ∀ φ, P φ → rt (j (Matrix.isUnit_exp ((t : 𝕜) • X)).unit) φ = c • φ) : ∃ c : ℂ, ∀ φ, P φ → lie j X φ = c • φ := by
  choose c hc using h
  exact ⟨deriv c 0, fun φ p => funext fun g => (congrArg (deriv · (0 : ℝ)) (funext fun t => congrFun (hc t φ p) g)).trans (deriv_mul_const_field (φ g))⟩

variable {F : Type} [Field F] [NumberField F] {r : ℕ} {e : Fin r → Lie F 2}

theorem compact (fr : Frame e) (k : RealPlace F → ℤ) : ∃ c : ℂ, ∀ φ, Weighted k φ → CompactLaplacian e φ = c • φ := by
  have one (i) : ∃ c : ℂ, ∀ φ, Weighted k φ → D (e i - star (e i)) φ = c • φ := by
    obtain ⟨w, X, h⟩ | ⟨w, X, h⟩ := fr.place i
    · have s : e i - star (e i) = (X - star X).map (iR w) := h ▸ Matrix.ext fun a b =>
        ((map_sub (iR w) _ _).trans (congrArg (_ - ·) (FlathDecomposition.Groups.iR_map_star w (X b a)))).symm
      simp only [s, ← lie_real]
      refine lie_scalar _ _ _ fun t => ?_
      obtain ⟨θ, x⟩ := exp_rot _ (skew t X)
      exact ⟨_, fun φ p => x ▸ p.1 w θ⟩
    · have s : e i - star (e i) = (X - star X).map (iC w) := h ▸ Matrix.ext fun a b =>
        ((map_sub (iC w) _ _).trans (congrArg (_ - ·) (FlathDecomposition.Groups.iC_map_star w (X b a)))).symm
      simp only [s, ← lie_complex]
      exact lie_scalar _ _ _ fun t => ⟨1, fun φ p => (funext (p.2.1 w _ (mem_unitaryGroup_iff.2 (exp_skew _ (skew t X))))).trans (one_smul _ _).symm⟩
  choose c hc using one
  refine ⟨∑ i, c i * c i, fun φ p => ?_⟩
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul, ← hc i φ p]
  conv_lhs => rw [hc i φ p]
  exact funext fun g => deriv_const_mul_field (c i)

open scoped Matrix.Norms.Operator in
theorem modulus {n : ℕ} (𝔫 : Ideal (𝓞 F)) (ne : 𝔫 ≠ ⊥) : ∃ M : (Ad F)ˣ, ∀ φ : G F n → ℂ, Continuous φ →
    (∀ v, GeneralLinearForms.MainStatements₂.HasLevel v (multiplicity v.asIdeal 𝔫) φ) → Lev Set.univ M φ := by
  obtain ⟨x, m, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have C := adelicAnalysis_aux_three_holds F n
  have B := adelic_analysis_basis_statement F
  refine ⟨Units.map (algebraMap F (Ad F)).toMonoidHom (Units.mk0 (x : F) (RingOfIntegers.coe_ne_zero_iff.2 x0)), fun φ c h => C.lev _ _ _ c fun v _ y g N => ?_⟩
  have y' : y = finitePlaceEmbedding v (gv v y) := C.ext _ _ ((Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 N.1))).trans (C.jF v _).1.symm) fun w => by
    by_cases t : w = v
    · rw [t, (C.jF v _).2.1]
    · rw [(C.jF v _).2.2 w t, N.2.1 w t]
  rw [y']
  refine h v _ (N.2.2 v).1 (fun a b _ => ((N.2.2 v).2 a b).trans ?_) g
  have val : Valued.v (pv v (algebraMap F (Ad F) x)) = v.intValuation x := by
    rw [(B.alg x).2.1 v, ← v.valuation_of_algebraMap (K := F)]
    exact v.valuedAdicCompletion_eq_valuation' _
  have le := (v.intValuation_le_pow_iff_mem x (multiplicity v.asIdeal 𝔫)).2 (Ideal.le_of_dvd (pow_multiplicity_dvd _ _) m)
  rw [← WithZero.exp_log (v.intValuation_ne_zero x x0)] at val le
  have q1 : 1 ≤ q v := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot))
  have := ((B.nrm v _).2.1 (-WithZero.log (v.intValuation x))).1 (by rw [neg_neg]; exact val)
  rw [neg_neg] at this
  rw [inv_pow, ← zpow_natCast, ← _root_.zpow_neg]
  exact this.trans_le (zpow_le_zpow_right₀ q1 (WithZero.exp_le_exp.1 le))
end Spec
open Spec

theorem s_dimension (b : St_basic) : St_dimension := fun F _ _ 𝔫 η k μ ne u => by
  replace b := b F 2 two_pos
  have := s_Ra_adelesLocallyCompact F
  have h3 : St_lie F 2 := borelJacquet_lie_algebra_action two_pos (exponentials_generate two_pos)
  obtain ⟨r, e, fr⟩ := frame h3
  have h4 := lf_env two_pos fr.cas (exponentials_generate two_pos) h3
  obtain ⟨c, hc⟩ := compact fr k
  obtain ⟨M, hM⟩ := modulus (n := 2) 𝔫 ne
  have fin := (analytic b two_pos u fr).2 M _ (X_sub_C_ne_zero (-2 * (∑ w : RealPlace F, μ w.1 + ∑ w : FlathDecomposition.ComplexPlace F, μ w.1) + 2⁻¹ * c))
  refine @Submodule.finiteDimensional_of_le _ _ _ _ _ _ _ fin (Submodule.span_mono fun φ ⟨a, ce, l, w, x⟩ => ?_)
  have s := cc b a.finite
  refine ⟨a, ce, hM φ (h3.2.2.1 φ s).1 l, ?_⟩
  obtain ⟨-, -, -, P, d, hP, hd, -⟩ := h3
  obtain ⟨T, hT⟩ := GeneralLinearForms.BorelJacquet.BorelJacquetFiniteDimension.IsEndomorphismOn.la (e := e) (P := P) fun X => ⟨d X, hd X⟩
  rw [GeneralLinearForms.BorelJacquet.pl_coe_eq_aeval T hT _ ⟨φ, (hP φ).2 s⟩, map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Submodule.coe_sub, hT, Module.algebraMap_end_apply,
    Submodule.coe_smul, sub_eq_zero, (h4 φ s).1, fr.casimir φ s, hc φ w, total]
  simp only [x.1, x.2, add_smul, mul_smul, Finset.sum_smul]

end MainClauses.ArithmeticGeometry.Congruence
