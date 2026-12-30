import Mathlib

noncomputable section

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem IsDedekindDomain Complex
open scoped Real

namespace FontaineMazurTheory.Automorphy.Poles

theorem exists_three_characters : ∃ U : Fin 3 → ℂˣ →* Circle, (∀ i, Continuous (U i)) ∧ ∀ z, (∀ i, U i z = 1) → z = 1 := by
  have (y : ℝ) : ∃ U : ℂˣ →* Circle, Continuous U ∧ ∀ z, (U z : ℂ) = z / ‖z.val‖ * Circle.exp (y * Real.log ‖z.val‖) := by
    let u (z : ℂˣ) : Circle := ⟨z / ‖z.val‖, mem_sphere_zero_iff_norm.2 (by simp)⟩
    have mul (z w) : u (z * w) = u z * u w := Circle.ext (by
      change (z * w : ℂ) / ‖(z * w : ℂ)‖ = z / ‖z.val‖ * (w / ‖w.val‖)
      rw [norm_mul, ofReal_mul, mul_div_mul_comm])
    have cont : Continuous u := Continuous.subtype_mk (Units.continuous_val.div (by fun_prop) (by simp)) _
    exact ⟨.mk' (fun z => u z * Circle.exp (y * Real.log ‖z.val‖)) fun z w => by
      rw [mul, Units.val_mul, norm_mul, Real.log_mul (by simp) (by simp), mul_add, Circle.exp_add, mul_mul_mul_comm],
      cont.mul (Circle.exp.continuous.comp ((Units.continuous_val.norm.log (by simp)).const_mul y)), fun _ => rfl⟩
  choose U cont eq using this
  refine ⟨fun i => U (![0, 1, √2] i), fun _ => cont _, fun z h => ?_⟩
  have real : (z : ℂ) / ‖z.val‖ = 1 := by simpa [show U 0 z = 1 from h 0] using (eq 0 z).symm
  have int {y} (k : U y z = 1) := Circle.exp_eq_one.1 (Circle.ext (by rw [← k, eq, real, one_mul]) :
    Circle.exp (y * Real.log ‖z.val‖) = 1)
  obtain ⟨m, hm⟩ := int (y := 1) (h 1)
  obtain ⟨n, hn⟩ := int (y := √2) (h 2)
  obtain rfl : m = 0 := by_contra fun k => (irrational_sqrt_two.mul_intCast k).ne_int n
    (mul_right_cancel₀ Real.two_pi_pos.ne' (by linear_combination hn - √2 * hm))
  simpa [Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.2 z.ne_zero) (by push_cast at hm; linarith)] using real

variable (K : Type) [Field K] [NumberField K]

def embeddings : Kˣ →* InfinitePlace K → ℂˣ := MonoidHom.pi fun w => Units.map w.embedding.toMonoidHom

abbrev ofUnit : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom

theorem exists_coordinates : ∃ t : Fin (rank K) → (InfinitePlace K → ℂˣ) → ℝ, (∀ i, Continuous (t i)) ∧
    (∀ i x y, t i (x * y) = t i x + t i y) ∧
    ∀ (ζ : torsion K) (m : Fin (rank K) → ℤ) i, t i (embeddings K (ofUnit K (ζ * ∏ j, fundSystem K j ^ m j))) = m i := by
  classical
  let b := (basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)
  let L (x : InfinitePlace K → ℂˣ) : logSpace K := fun w => w.1.mult * Real.log ‖(x w.1).val‖
  have mul (x y) : L (x * y) = L x + L y := by ext w; simp [L, Real.log_mul, mul_add]
  have unit (u) : L (embeddings K (ofUnit K u)) = logEmbedding K (.ofMul u) := by
    ext w; simp [L, embeddings, InfinitePlace.norm_embedding_eq]
  have fund (j) : logEmbedding K (.ofMul (fundSystem K j)) = b j := by simp [b, logEmbedding_fundSystem]
  refine ⟨fun i x => b.coord i (L x), fun i => (b.coord i).continuous_of_finiteDimensional.comp
    (continuous_pi fun w => (Continuous.log (by fun_prop) (by simp)).const_mul _), by simp [mul], fun ζ m i => ?_⟩
  dsimp only
  rw [unit, ofMul_mul, map_add, logEmbedding_eq_zero_iff.2 ζ.2, zero_add, ofMul_prod, map_sum]
  simp only [ofMul_zpow, map_zsmul, fund, map_sum]
  simp [Finsupp.single_apply]

theorem exists_infinity_types : ∃ (J : Type) (_ : Finite J) (c : J → (InfinitePlace K → ℂˣ) →* Circle),
    (∀ j, Continuous (c j)) ∧ (∀ j u, c j (embeddings K (ofUnit K u)) = 1) ∧
    ∀ x, (∀ j, c j (embeddings K x) = 1) → ∃ m > 0, ∃ u, x ^ m = ofUnit K u := by
  obtain ⟨U, cU, sep⟩ := exists_three_characters
  obtain ⟨t, ct, mul, coord⟩ := exists_coordinates K
  let σ : K →+* ℂ := (w₀ : InfinitePlace K).embedding
  let q (i : Option (Fin (rank K))) (x : InfinitePlace K → ℂˣ) : ℂ :=
    i.elim ((x w₀ / exp (∑ j, t j x * log (σ (fundSystem K j)))) ^ torsionOrder K) fun j => exp (t j x * (2 * π * I))
  have ne (i x) : q i x ≠ 0 := by cases i <;> simp [q]
  have cq (i) : Continuous (q i) := by cases i <;> simp only [q, Option.elim] <;> fun_prop (disch := simp)
  let Q (i) : (InfinitePlace K → ℂˣ) →* ℂˣ := .mk' (fun x => .mk0 _ (ne i x)) fun x y => Units.ext (by
    change q i _ = q i _ * q i _
    cases i <;> simp [q, mul, add_mul, Finset.sum_add_distrib, exp_add, mul_div_mul_comm, mul_pow])
  have key (x : Kˣ) (m : Fin (rank K) → ℤ) (h : ∀ j, t j (embeddings K x) = m j) :
      Q none (embeddings K x) = Units.map σ.toMonoidHom ((x / ofUnit K (∏ j, fundSystem K j ^ m j)) ^ torsionOrder K) := by
    apply Units.ext
    change (σ x / exp _) ^ _ = _
    simp [h, exp_sum, exp_int_mul, exp_log]
  refine ⟨Fin 3 × Option (Fin (rank K)), inferInstance, fun j => (U j.1).comp (Q j.2),
    fun j => (cU _).comp (Units.isEmbedding_val₀.continuous_iff.2 (cq _)), fun ⟨j, i⟩ u => ?_, fun x h => ?_⟩
  · obtain ⟨⟨ζ, m⟩, rfl, -⟩ := exist_unique_eq_mul_prod K u
    refine (congrArg (U j) (?_ : Q i _ = 1)).trans (map_one _)
    cases i with
    | none =>
      have : ζ.1 ^ torsionOrder K = 1 := (_root_.mem_rootsOfUnity ..).1 ((rootsOfUnity_eq_torsion (K := K)).ge ζ.2)
      rw [key _ m (coord ζ m), map_mul, mul_div_cancel_right, ← map_pow, this, map_one, map_one]
    | some i => exact Units.ext (exp_eq_one_iff.2 ⟨m i, by rw [coord]; rfl⟩)
  · have one (i) : Q i (embeddings K x) = 1 := sep _ fun j => h (j, i)
    choose m hm using fun i => exp_eq_one_iff.1 (congrArg Units.val (one (some i)))
    have := one none
    rw [key x m fun i => ofReal_injective (mul_right_cancel₀ two_pi_I_ne_zero (hm i)),
      map_eq_one_iff _ (Units.map_injective (f := σ.toMonoidHom) σ.injective), div_pow, div_eq_one, ← map_pow] at this
    exact ⟨_, torsionOrder_pos K, _, this⟩

variable {K}

theorem exists_ofUnit_iff (x : Kˣ) : (∃ u, x = ofUnit K u) ↔ ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K x = 1 := by
  constructor
  · rintro ⟨u, rfl⟩ v
    exact v.valuation_eq_one_iff_notMem.2 (Ideal.notMem_of_isUnit _ u.isUnit)
  intro h
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K x fun v => (h v).le
  obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K x.val⁻¹ fun v => by simp [h v]
  exact ⟨.mkOfMulEqOne a b (RingOfIntegers.coe_injective (by simp [ha, hb])), Units.ext ha.symm⟩

theorem exists_generator (v : HeightOneSpectrum (𝓞 K)) :
    ∃ x : Kˣ, v.valuation K x = WithZero.exp (-classNumber K : ℤ) ∧ ∀ w ≠ v, w.valuation K x = 1 := by
  have mem := mem_nonZeroDivisors_of_ne_zero v.ne_bot
  have one : ClassGroup.mk0 ⟨v.asIdeal, mem⟩ ^ classNumber K = 1 := by rw [classNumber]; exact pow_card_eq_one
  rw [← map_pow, SubmonoidClass.mk_pow, ClassGroup.mk0_eq_one_iff] at one
  obtain ⟨a, ha⟩ : ∃ a, v.asIdeal ^ classNumber K = Ideal.span {a} := one.principal
  have ne : a ≠ 0 := fun h => pow_ne_zero _ v.ne_bot (ha.trans (by simp [h]))
  refine ⟨.mk0 (algebraMap _ K a) (by simpa), ?_, fun w hw => w.valuation_eq_one_iff_notMem.2 fun h => hw ?_⟩
  · rw [Units.val_mk0, v.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity ne, ← ha,
      multiplicity_pow_self_of_prime v.prime]
  · exact HeightOneSpectrum.ext ((prime_dvd_prime_iff_eq w.prime v.prime).1
      (w.prime.dvd_of_dvd_pow (ha ▸ Ideal.dvd_span_singleton.2 h)))

end FontaineMazurTheory.Automorphy.Poles
