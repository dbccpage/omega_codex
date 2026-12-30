import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.SimpleAlgebra
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Defs
import Gln.GaussianModel.SteinbergRankThree.Shimura.SpecialPoints.UnramifiedMatrices
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Topology.Algebra.Polynomial

noncomputable section
namespace SteinbergRankThree
open Polynomial Filter Topology

variable [Datum]

def Inert (δ : D) : Prop := δ ∉ (⊥ : Subalgebra E D) ∧ ∀ a, Commute a δ → 3 ∣ (embL (divisionReducedNorm a)).valuation

variable {δ : D}

namespace Special

def poly (δ : D) : E[X] := X ^ 3 - C (divisionReducedTrace δ) * X ^ 2 + C (reducedSecondCoeffBase δ) * X - C (divisionReducedNorm δ)

theorem monic_poly (δ) : (poly δ).Monic := by unfold poly; monicity!
@[simp] theorem natDegree_poly (δ) : (poly δ).natDegree = 3 := by unfold poly; compute_degree!
@[simp] theorem aeval_poly (δ) : aeval δ (poly δ) = 0 := by simp [poly, division_reduced_cayley_hamilton δ, Algebra.smul_def]; abel

theorem minpoly_eq (h : δ ∉ (⊥ : Subalgebra E D)) : minpoly E δ = poly δ := by
  have i : IsIntegral E δ := .of_finite ..
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic i) (monic_poly δ) (minpoly.dvd _ _ (aeval_poly δ)) ?_).symm
  rw [natDegree_poly, ← finrank_adjoinD h]
  have := (Algebra.adjoin E {δ}).toSubmodule.finrank_mono (t := Submodule.span E (Set.range fun j : Fin (minpoly E δ).natDegree => δ ^ j.1))
    fun a m => i.mem_span_pow (by simpa [Algebra.adjoin_singleton_eq_range_aeval, eq_comm] using m)
  exact this.trans ((finrank_range_le_card _).trans (by simp))

theorem irreducible_poly (h : δ ∉ (⊥ : Subalgebra E D)) : Irreducible (poly δ) := minpoly_eq h ▸ minpoly.irreducible (.of_finite ..)

theorem derivative_ne_zero (h : δ ∉ (⊥ : Subalgebra E D)) {K : Type} [Field K] {f : E →+* K} {c} (r : (poly δ).eval₂ f c = 0) :
    (poly δ).derivative.eval₂ f c ≠ 0 := (irreducible_poly h).separable.eval₂_derivative_ne_zero f r

section
variable {R K : Type} [CommRing R] [Algebra E R] [CommRing K] (ρ : Alg R →+* M3 K) (φ : R →+* K)
  (h : ∀ r, ρ (algebraMap R _ r) = algebraMap K _ (φ r)) (δ : D) (c : K)

omit [Datum] in
theorem det_sub (m : M3 K) : (c • 1 - m).det = c ^ 3 - m.trace * c ^ 2 + m.adjugate.trace * c - m.det := by
  simp [Matrix.det_fin_three, Matrix.trace_fin_three, Matrix.adjugate_fin_three]; ring

include h

theorem det_eq_eval₂ : (c • 1 - ρ (Alg.of R δ)).det = (poly δ).eval₂ (φ.comp (algebraMap E R)) c := by
  simp [det_sub, trace_eq_reducedTrace ρ φ h, trace_adjugate_eq_reducedMiddleCoeff ρ φ h, det_eq_reducedNorm ρ φ h, poly]

theorem trace_eq_eval₂ : (c • 1 - ρ (Alg.of R δ)).adjugate.trace = (poly δ).derivative.eval₂ (φ.comp (algebraMap E R)) c := by
  have (m : M3 K) : (c • 1 - m).adjugate.trace = 3 * c ^ 2 - m.trace * (2 * c) + m.adjugate.trace := by
    simp [Matrix.trace_fin_three, Matrix.adjugate_fin_three]; ring
  simp [this, trace_eq_reducedTrace ρ φ h, trace_adjugate_eq_reducedMiddleCoeff ρ φ h, poly, map_ofNat]; ring

end

theorem reducedNorm_sub_eq_eval_poly (δ : D) (t : E) : divisionReducedNorm (algebraMap E D t - δ) = (poly δ).eval t := by
  obtain ⟨K, _, ρ, φ, h, i⟩ := Alg.exists_matrices E
  refine i ((det_eq_reducedNorm ρ φ h _).symm.trans (.trans ?_ ((det_eq_eval₂ ρ φ h δ (φ t)).trans (by simp))))
  simp [h, ← Algebra.algebraMap_eq_smul_one]

theorem matL_mem_adjoin {a} (h : a ∈ Algebra.adjoin E {δ}) : matL a ∈ Algebra.adjoin ℚ_[ℓ] {matL δ} := by
  induction h using Algebra.adjoin_induction with
  | mem _ h => cases h; exact Algebra.subset_adjoin rfl
  | algebraMap => simp [matL_algebraMap]
  | add _ _ _ _ a b => simpa using add_mem a b
  | mul _ _ _ _ a b => simpa using mul_mem a b

theorem inert_of_mem (h : matL δ ∈ inertSet ℓ) : Inert δ := by
  obtain ⟨n, h⟩ := interior_subset h
  have b : δ ∉ (⊥ : Subalgebra E D) := by
    rintro ⟨a, rfl⟩; exact n (le_bot_iff.1 (Algebra.adjoin_singleton_le ⟨_, (matL_algebraMap a).symm⟩))
  exact ⟨b, fun a c => det_matL a ▸ h _ (matL_mem_adjoin ((mem_adjoinD b).2 c.symm))⟩

end Special
open Special

theorem exists_isOpen_inert : ∃ O : Set (M3 ℚ_[ℓ]), IsOpen O ∧ 1 ∈ closure {m ∈ O | m.det = 1} ∧ ∀ δ, matL δ ∈ O → Inert δ :=
  ⟨_, isOpen_inertSet, one_mem_closure, fun _ => inert_of_mem⟩

theorem Inert.conj (h : Inert δ) (γ : Dˣ) : Inert (γ * δ * γ⁻¹.1) := by
  refine ⟨fun m => h.1 ?_, fun a c => ?_⟩
  · obtain ⟨a, e⟩ := Algebra.mem_bot.1 m
    rw [Units.eq_mul_inv_iff_mul_eq, Algebra.commutes, Units.mul_right_inj] at e
    exact ⟨a, e⟩
  · have := h.2 (γ⁻¹.1 * a * γ) (by simpa [commute_iff_eq, mul_assoc] using congrArg (γ⁻¹.1 * · * γ) c.eq)
    rwa [map_mul, map_mul divisionReducedNorm, mul_right_comm, ← map_mul, Units.inv_mul, map_one, one_mul] at this

theorem Inert.irreducible (h : Inert δ) : Irreducible ((poly δ).map embL) := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp) fun c r => ?_
  obtain ⟨g, e⟩ := dvd_iff_isRoot.2 r
  have n : g.eval c ≠ 0 := by
    simpa [eval₂_eq_eval_map, ← derivative_map, e] using derivative_ne_zero h.1 ((eval_map ..).symm.trans r)
  have v {a : ℚ_[ℓ]} (n : a ≠ 0) : ∀ᶠ b in 𝓝 a, b.valuation = a.valuation := by
    filter_upwards [(IsUltrametricDist.isOpen_sphere (0 : ℚ_[ℓ]) (norm_ne_zero_iff.2 n)).mem_nhds (x := a) (by simp), eventually_ne_nhds n] with b e z
    rw [mem_sphere_zero_iff_norm, Padic.norm_eq_zpow_neg_valuation z, Padic.norm_eq_zpow_neg_valuation n] at e
    simpa using (zpow_right_strictMono₀ (Nat.one_lt_cast.2 (Fact.out : ℓ.Prime).one_lt)).injective e
  have k (t : ℚ_[ℓ]) (n : ((poly δ).map embL).eval t ≠ 0) : 3 ∣ (((poly δ).map embL).eval t).valuation := by
    obtain ⟨q, e⟩ := (Padic.denseRange_ratCast ℓ).mem_nhds ((((poly δ).map embL).continuous.tendsto t).eventually (v n))
    rw [← e.out, ← map_ratCast embL, eval_map, eval₂_hom, ← reducedNorm_sub_eq_eval_poly]
    exact h.2 _ ((Algebra.commute_algebraMap_left ..).sub_left rfl)
  have t : Tendsto (fun j : ℕ => g.eval (c + ℓ ^ j)) atTop (𝓝 (g.eval c)) :=
    (g.continuous.tendsto c).comp (by simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := ℓ))).const_add c)
  have : ∀ᶠ j : ℕ in atTop, 3 ∣ j + (g.eval c).valuation := by
    filter_upwards [t.eventually (v n), t.eventually_ne n] with j a b
    simpa [e, b, NeZero.ne, Padic.valuation_mul, a] using k (c + ℓ ^ j)
  obtain ⟨j, a⟩ := eventually_atTop.1 this
  have := a j le_rfl; have := a (j + 1) (by simp); omega

end SteinbergRankThree
