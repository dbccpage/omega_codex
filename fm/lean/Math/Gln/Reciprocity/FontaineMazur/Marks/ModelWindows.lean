import Gln.Reciprocity.FontaineMazur.Marks.BundleWindows
import Gln.Reciprocity.FontaineMazur.Marks.Places
import Gln.Reciprocity.FontaineMazur.Marks.Windows.Galois
import Gln.Reciprocity.FontaineMazur.Model.CentredPointBundle

open NumberField IsDedekindDomain Real Filter Topology Finset FontaineMazurTheory.Primes CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Windows

variable {Λ : DepthSpace} {E : Bundle Λ} {P : PrimeDepths Λ} {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]

theorem notMem_ramified_of_separating {p : ℕ} (h : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), 𝔭.residueChar = p → Separating 𝔭) :
    p ∉ ramified F := by
  refine notMem_ramified_iff_ramificationIdx.2 fun 𝔭 eq => ?_
  obtain ⟨r, hr⟩ := h 𝔭 eq
  rw [← 𝔭.ramificationIdx_ringOfIntegers_rat, ← 𝔭.card_inertia, Subgroup.card_eq_one, Subgroup.eq_bot_iff_forall]
  exact fun σ mem => hr σ 1 (by simpa using mem r)

theorem exists_family {V : FieldDepths P F} {X : FiltrationCone F} (R : Receives E V X) {s : Finset ℕ}
    (separating : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), 𝔭.residueChar ∈ s → Separating 𝔭) :
    ∃ x : ℝ → Gal(F/ℚ) → RealFiltration E.Sub, IsFamily P V.galois s x := by
  obtain ⟨α, Z, x, h⟩ := exists_windows X (s.sup id).factorial_ne_zero
  have dvd (𝔭 : HeightOneSpectrum (𝓞 F)) (mem : 𝔭.residueChar ∈ s) : 𝔭.residueChar ∣ (s.sup id).factorial :=
    Nat.dvd_factorial 𝔭.residueChar_prime.pos (s.le_sup (f := id) mem)
  have centred (μ τ) : IsCentered (x μ τ) := (h.centered μ τ).1
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ → ℝ≥0, ∀ u, (μ u : ℝ) = exp u := ⟨fun u => ⟨exp u, exp_nonneg u⟩, fun _ => rfl⟩
  have pos (u) : 0 < μ u := NNReal.coe_pos.1 (hμ u ▸ exp_pos u)
  have norm (u τ) : ‖x (μ u) τ‖ ^ 2 = 3 / 2 := by
    rw [← inner_self, h.gram _ (pos u) _ le_rfl (le_mul_of_one_le_left' one_le_two), hμ]
    field
  refine ⟨fun u τ => R.point (x (μ u) τ), ?distinct, ?continuous, ?height, ?apart, ?fermat⟩
  case distinct =>
    refine ⟨2 ^ 21, by positivity, fun u σ τ ne => ?_⟩
    have tail (τ) : dist (R.point (x (μ u) τ)) ((R.point (x (μ u) τ)).truncate (2 ^ 21)) ≤ 1 / 4 := by
      grw [R.dist_truncate, h.tails _ (pos u) τ _ (by simp), exp_neg, ← add_one_le_exp]
      norm_num
    have far : 3 / 2 ≤ dist (R.point (x (μ u) σ)) (R.point (x (μ u) τ)) := by
      refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg ?_
      rw [R.dist_eq, dist_sq_eq, norm, norm, h.orthogonal _ (pos u) _ _ ne]
      norm_num
    generalize (2 ^ 21 : ℝ≥0) = r at tail ⊢
    linarith [tail σ, tail τ, dist_triangle4_right (R.point (x (μ u) σ)) (R.point (x (μ u) τ))
      ((R.point (x (μ u) σ)).truncate r) ((R.point (x (μ u) τ)).truncate r)]
  case continuous =>
    intro ε hε
    have small : ∀ᶠ t in 𝓝 (0 : ℝ), exp t < 2 ∧ 3 - 4 * exp (-t) + exp t < ε ^ 2 :=
      (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp)).and
        (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by norm_num; positivity))
    obtain ⟨θ, hθ, small⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 small
    have key (u v τ) (le : u ≤ v) (near : |v - u| ≤ θ) : dist (x (μ u) τ) (x (μ v) τ) ≤ ε := by
      obtain ⟨two, lt⟩ := small (x := v - u) (by simpa using near)
      refine le_of_pow_le_pow_left₀ two_ne_zero hε.le (le_of_eq_of_le ?_ lt.le)
      rw [exp_sub, div_lt_iff₀ (exp_pos u)] at two
      rw [dist_sq_eq, norm, norm, h.gram _ (pos u) _ (by simpa [← NNReal.coe_le_coe, hμ] using le)
        (by simpa [← NNReal.coe_le_coe, hμ] using two.le), hμ, hμ, exp_neg, exp_sub]
      field
    refine ⟨θ, hθ, fun u v τ near => (R.dist_eq ..).trans_le ?_⟩
    obtain le | le := le_total u v
    · exact key u v τ le (by rwa [abs_sub_comm])
    · exact (dist_comm ..).trans_le (key v u τ le near)
  case height =>
    intro ε hε
    obtain ⟨C, bound⟩ := h.height (ε / 2) (half_pos hε)
    refine ⟨2 * (|C| + 1), fun u τ => ?_⟩
    obtain ⟨L, hL⟩ : ∃ L : ℝ≥0, L * ε = 2 * (|C| + 1) * exp u :=
      ⟨⟨_ / ε, by positivity⟩, div_mul_cancel₀ (2 * (|C| + 1) * exp u) hε.ne'⟩
    obtain ⟨y, k, hy, lt⟩ := R.exists_near (x (μ u) τ) (L := L) (c := L * ε)
      ((bound _ (pos u) τ L).trans_lt (by rw [hμ]; nlinarith [exp_pos u, le_abs_self C]))
    exact ⟨y, (lt_of_mul_lt_mul_left (by linarith [hy.nonneg]) L.coe_nonneg).le,
      hy.mono (by linarith [mul_nonneg L.coe_nonneg (dist_nonneg (x := y) (y := R.point (x (μ u) τ)))])⟩
  case apart =>
    intro p mem u σ τ ne a b t ht
    refine contact_step_eq_zero (P.nonneg p) ?_ a b ht
    rw [R.inner_eq, h.orthogonal _ (pos u) _ _ ne, mul_zero,
      ← V.sum_primesAbove (notMem_ramified_of_separating fun 𝔭 eq => separating 𝔭 (eq ▸ mem)),
      pairing_sum_depth (V.apart _).nonneg (V.apart _).disjoint]
    refine sum_nonpos fun 𝔭 above => ?_
    obtain rfl : 𝔭.residueChar = p := by simpa using above
    have := h.apart 𝔭 (dvd 𝔭 mem) (separating 𝔭 mem) _ (pos u) σ τ ne 1
    rw [one_smul] at this
    rw [R.pairing_eq, this, mul_zero]
  case fermat =>
    intro ε hε
    obtain ⟨N, large⟩ := eventually_atTop.1 (h.large ε hε)
    refine ⟨N, fun p hp g u τ => ?_⟩
    by_cases good : p ∈ ramified F
    · simp [V.galois.eq_zero good, defect]
    suffices (3 / 2 - ε) * size (exp u • V.galois p g) ≤
        pairing (exp u • V.galois p g) (R.point (x (μ (u + log p)) (g * τ))) (R.point (x (μ u) τ)) by
      rw [defect, R.norm_eq, R.norm_eq, norm, norm]
      linarith
    have apart := (V.apart (places F p g)).smul fun _ _ => exp_nonneg u
    rw [V.galois_apply good, smul_sum, pairing_sum_depth apart.nonneg apart.disjoint, size_sum, mul_sum]
    refine sum_le_sum fun 𝔭 mem => ?_
    obtain ⟨rfl, frobenius⟩ := mem_places.1 mem
    have up : μ (u + log 𝔭.residueChar) = 𝔭.residueChar * μ u := NNReal.eq <| by
      simp [hμ, exp_add, exp_log (Nat.cast_pos.2 𝔭.residueChar_prime.pos), mul_comm]
    rw [← hμ, R.pairing_smul]
    obtain mem | le := hp
    · have := h.exact 𝔭 (dvd 𝔭 mem) (separating 𝔭 mem) _ frobenius _ (pos u) τ
      have nonneg := smul_nonneg (μ u).coe_nonneg (V.nonneg 𝔭)
      rw [← this, ← up, inv_inv, ← R.pairing_smul, pairing_self nonneg, R.norm_eq, norm]
      nlinarith [size_nonneg nonneg]
    · have := large _ le 𝔭 rfl _ frobenius _ (pos u) τ
      rw [← up, inv_inv] at this
      rw [size_smul, V.size_eq]
      nlinarith [𝔭.normalizedLogNorm_pos]

end FontaineMazurTheory.Windows
