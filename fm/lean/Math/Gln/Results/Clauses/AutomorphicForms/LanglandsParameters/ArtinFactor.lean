import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.ComparisonSteps
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.FinitePlaceComparison

set_option autoImplicit false

open NumberField Matrix Complex RamanujanSelberg MeasureTheory
open scoped ComplexConjugate

namespace MainClauses.ArithmeticGeometry.Param
open LocalLanglandsTheory
open GeneralLinearForms.MainStatements₂ (Langlands Isobaric Weil WeilDeligne)
open GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial qs)

theorem integral_proj {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν] {n : ℕ} (R : G → Mat n) (mul : ∀ g h, R (g * h) = R g * R h)
    (inv : ∀ g, (R g)ᴴ = R g⁻¹) (c : Continuous R) (E : Mat n) (h1 : Eᴴ = E) (h2 : E * E = E)
    (h3 : ∀ X : Mat n, E * X = X ↔ ∀ τ, R τ * X = X) (A : Mat n) : ∫ τ, (R τ⁻¹ * A).trace ∂ν = (E * A).trace := by
  have int : ∀ f : G → ℂ, Continuous f → Integrable f ν := fun f hf => (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩).integrable ν
  have c' : Continuous fun τ => R τ⁻¹ := c.comp continuous_inv
  let N : Mat n := Matrix.of fun i j => ∫ τ, R τ⁻¹ i j ∂ν
  have key : ∀ (X : Mat n) i j, (N * X) i j = ∫ τ, (R τ⁻¹ * X) i j ∂ν := fun X i j => by
    simp only [Matrix.mul_apply]
    rw [integral_finset_sum _ fun k _ => (int _ (c'.matrix_elem i k)).mul_const _]
    exact Finset.sum_congr rfl fun k _ => (integral_mul_const _ _).symm
  have a : N * E = E := by
    ext i j
    rw [key]
    simp [(h3 E).1 h2]
  have b : ∀ σ, N * R σ⁻¹ = N := fun σ => by
    ext i j
    rw [key]
    simp only [← mul, ← _root_.mul_inv_rev]
    exact integral_mul_left_eq_self (fun τ => R τ⁻¹ i j) σ
  have d : E * Nᴴ = Nᴴ := (h3 _).2 fun τ => by
    have := congrArg conjTranspose (b τ)
    rwa [conjTranspose_mul, inv, inv_inv] at this
  have e : N = E := by
    have := congrArg conjTranspose d
    rw [conjTranspose_mul, conjTranspose_conjTranspose, h1, a] at this
    exact this.symm
  rw [← e]
  simp only [Matrix.trace, Matrix.diag_apply, key]
  exact integral_finset_sum _ fun k _ => int _ ((c'.matrix_mul continuous_const).matrix_elem k k)

theorem mean_proj {p : ℕ} [Fact p.Prime] (J : Subgroup (Weil p)) (hJ : IsCompact (J : Set (Weil p))) {n : ℕ} (R : J → Mat n)
    (mul : ∀ g h, R (g * h) = R g * R h) (inv : ∀ g, (R g)ᴴ = R g⁻¹) (c : Continuous R) (E : Mat n) (h1 : Eᴴ = E) (h2 : E * E = E)
    (h3 : ∀ X : Mat n, E * X = X ↔ ∀ τ, R τ * X = X) (A : Mat n) (F : Weil p → ℂ) (hF : ∀ τ : J, F τ = (R τ⁻¹ * A).trace) :
    GeneralLinearForms.MainStatements₂.mean J F = (E * A).trace := by
  letI : MeasurableSpace J := borel J
  haveI : BorelSpace J := ⟨rfl⟩
  haveI : CompactSpace J := isCompact_iff_compactSpace.1 hJ
  have ex : ∃ ν : Measure J, ν.IsMulLeftInvariant ∧ IsProbabilityMeasure ν :=
    ⟨Measure.haarMeasure ⊤, inferInstance, ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩⟩
  obtain ⟨i1, i2⟩ := Classical.epsilon_spec ex
  rw [← integral_proj (Classical.epsilon fun ν : Measure J => ν.IsMulLeftInvariant ∧ IsProbabilityMeasure ν) R mul inv c E h1 h2 h3 A]
  simp only [← hF]
  rfl

theorem chebyshev {t s : ℂ} {x : ℝ} (h : t * s = 1) (hx : t + s = 2 * x) (k : ℕ) :
    (((Polynomial.Chebyshev.U ℝ k).eval x : ℝ) : ℂ) = ∑ i ∈ Finset.range (k + 1), t ^ i * s ^ (k - i) := by
  have step : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1 + 1), t ^ i * s ^ (k + 1 - i) = s * ∑ i ∈ Finset.range (k + 1), t ^ i * s ^ (k - i) + t ^ (k + 1) := fun k => by
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [show k + 1 - i = k - i + 1 by have := Finset.mem_range.1 hi; omega]
    ring
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => rw [step]; simp; linear_combination -hx
  | more k a b =>
    have u : Polynomial.Chebyshev.U ℝ ((k + 2 : ℕ) : ℤ) = 2 * Polynomial.X * Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ) - Polynomial.Chebyshev.U ℝ k := by
      push_cast
      exact Polynomial.Chebyshev.U_add_two ℝ k
    rw [u, step (k + 1)]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat, ofReal_sub, ofReal_mul, ofReal_ofNat]
    rw [a, b, ← hx, step]
    linear_combination (∑ i ∈ Finset.range (k + 1), t ^ i * s ^ (k - i)) * h

theorem pairs_eq {Q : ℝ} (hQ : 1 < Q) {b b' : Multiset (ℂ × ℕ)} (h : ∀ y ∈ b, ‖y.1‖ = 1) (h' : ∀ y ∈ b', ‖y.1‖ = 1)
    (e : (b.map fun y : ℂ × ℕ => y.1 * ((Q ^ (-(y.2 : ℝ) / 2) : ℝ) : ℂ)) = b'.map fun y : ℂ × ℕ => y.1 * ((Q ^ (-(y.2 : ℝ) / 2) : ℝ) : ℂ)) : b = b' := by
  have h0 : 0 < Q := zero_lt_one.trans hQ
  rw [← Multiset.rel_eq, Multiset.rel_map] at e
  refine Multiset.rel_eq.1 (e.mono fun y hy z hz e => ?_)
  have n := congrArg norm e
  rw [norm_mul, norm_mul, h y hy, h' z hz, one_mul, one_mul, norm_real, norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.rpow_right_inj h0 hQ.ne'] at n
  have k : y.2 = z.2 := Nat.cast_injective (R := ℝ) (by linarith)
  rw [k] at e
  exact Prod.ext (mul_right_cancel₀ (ofReal_ne_zero.2 (by positivity)) e) k

theorem s_factor : St_factor := by
  intro hW _ L D θ I K _ _ ε laws _ n ρ P hρ hd v
  obtain ⟨⟨p₀, hp₀⟩, x₀, σ₀, w₀⟩ := (hW D).ex K ε v 0
  obtain ⟨x₀, rfl⟩ := θ.surjective x₀
  haveI : Fact p₀.Prime := ⟨hp₀⟩
  have pl₀ := (I.place_iff x₀).1 w₀.1
  obtain ⟨b, hb, hr, -⟩ := (laws.finite _ p₀ v P pl₀).factor
  have hq : 1 < q v := by
    obtain ⟨f, hf, e⟩ := absNorm_of_place pl₀
    rw [q_eq e]
    exact one_lt_pow₀ (Nat.one_lt_cast.2 hp₀.one_lt) hf.ne'
  have h0 : 0 < q v := zero_lt_one.trans hq
  refine ⟨b, ⟨hb, ?_⟩, fun s => ?_⟩
  · rintro ⟨p, hp⟩ x E h1 h2 h3 σ m c t hσ hc
    obtain ⟨x, rfl⟩ := θ.surjective x
    haveI : Fact p.Prime := ⟨hp⟩
    have pl := (I.place_iff x).1 hσ.1
    obtain ⟨f, hf, hv⟩ := absNorm_of_place pl
    obtain ⟨-, w, dw, sw, gw⟩ := (I.weil_iff x hf hv _ _).1 hσ
    have A := laws.finite _ p v P pl
    obtain ⟨b', hb', hr', hm⟩ := A.factor
    obtain rfl : b = b' := pairs_eq hq hb hb' (hr.symm.trans hr')
    obtain ⟨e, he⟩ := I.unit
    obtain ⟨y, rfl⟩ := e.surjective c
    have sg : L.fin p (w, y) ∈ L.sub (translatedEmbedding L x ε) := (fin_mem (w, y)).2 sw
    have hm' := hm (w, y)⁻¹ (m + 1) (by rw [map_inv]; exact inv_mem sg) ((hasDegree_inv hv (w, y) (m + 1)).2 dw) m.succ_pos
    have one : (1 : SU2).val = quaternionMatrix (1 : Metric.sphere (0 : Quaternion ℝ) 1) := by rw [← he, map_one]
    let φ : L.Z → D.Z := fun z => θ (x⁻¹ * z * x)
    have φH : ∀ z ∈ L.sub (translatedEmbedding L x ε), D.H ε (φ z) := fun z hz => (I.H_iff _).2 ((mem_sub_mv x z).1 hz)
    have φmul : ∀ z ∈ L.sub (translatedEmbedding L x ε), ∀ z' ∈ L.sub (translatedEmbedding L x ε), ρ (φ (z * z')) = ρ (φ z) * ρ (φ z') := fun z hz z' hz' => by
      rw [← hρ.mul _ _ (φH z hz) (φH z' hz'), ← map_mul]
      exact congrArg (fun u => ρ (θ u)) (by group)
    have Jm : ∀ τ : L.inertiaOf (translatedEmbedding L x ε) p, L.fin p (τ.1, 1) ∈ L.sub (translatedEmbedding L x ε) := fun τ => τ.2.2
    let R : L.inertiaOf (translatedEmbedding L x ε) p → Mat n := fun τ => ρ (φ (L.fin p (τ.1, 1)))
    have Rmul : ∀ g h, R (g * h) = R g * R h := fun g h => by
      rw [← φmul _ (Jm g) _ (Jm h), ← map_mul, Prod.mk_mul_mk, mul_one]
      rfl
    have R1 : R 1 = 1 := by
      rw [← hρ.one]
      refine congrArg ρ ?_
      have : L.fin p ((1 : L.inertiaOf (translatedEmbedding L x ε) p).1, 1) = 1 := map_one (L.fin p)
      simp only [φ, this]
      simp
    have Rinv : ∀ g, (R g)ᴴ = R g⁻¹ := fun g => by
      rw [← mul_one (R g)ᴴ, ← R1, ← mul_inv_cancel g, Rmul, ← mul_assoc, hρ.unitary _ (φH _ (Jm g)), one_mul]
    have Rc : Continuous R := hρ.cont.comp_continuous
      (θ.continuous_toFun.comp ((continuous_const.mul ((L.fin p).continuous_toFun.comp (continuous_subtype_val.prodMk continuous_const))).mul continuous_const))
      fun τ => φH _ (Jm τ)
    have h3' : ∀ X : Mat n, E * X = X ↔ ∀ τ, R τ * X = X := fun X => by
      rw [h3]
      refine ⟨fun h τ => ?_, fun h τ hτ => ?_⟩
      · have g : L.gal (L.fin p (τ.1, 1)) = L.gal x * ((L.gal x)⁻¹ * L.gal (L.fin p (τ.1, 1)) * L.gal x) * (L.gal x)⁻¹ := by group
        have d : τ.1.val.2 = 1 := τ.2.1
        have := h _ ((I.weil_iff x hf hv _ 0).2 ⟨pl, τ.1, by rw [d]; simp, Jm τ, g⟩)
        rwa [I.loc_eq x (g := (τ.1, 1)) one g] at this
      · obtain ⟨-, u, du, su, gu⟩ := (I.weil_iff x hf hv _ _).1 hτ
        rw [I.loc_eq x (g := (u, 1)) one gu]
        have d : u.val.2 = 1 := by simpa using du
        exact h ⟨u, d, su⟩
    rw [mean_proj _ A.defined.1 R Rmul Rinv Rc E h1 h2 h3' (ρ (φ (L.fin p (w, y))))] at hm'
    · rw [I.loc_eq x (g := (w, y)) (he y) gw, trace_mul_comm]
      refine hm'.trans (congrArg Multiset.sum (Multiset.map_congr rfl fun z _ => congrArg _ (chebyshev ?_ ?_ _)))
      · have := (Matrix.mem_specialUnitaryGroup_iff.1 (e y).2).2
        rw [hc] at this
        simpa using this
      · have k : (e y⁻¹).val = star (e y).val := by rw [map_inv]; rfl
        rw [he, hc] at k
        have k' := congrArg re (congrFun (congrFun k 0) 0)
        have : ((y⁻¹ : Metric.sphere (0 : Quaternion ℝ) 1) : Quaternion ℝ).re = t.re := by simpa only [quaternionMatrix, star_apply, of_apply, cons_val', cons_val_zero, cons_val_fin_one, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, RCLike.star_def, conj_re] using k'
        rw [add_conj, ← this]
        push_cast
        rfl
    · intro τ
      rw [← φmul _ (Jm τ⁻¹) _ sg, hd.trace_conj (laws.bijection ε) x (mul_mem (Jm τ⁻¹) sg), ← map_mul, ← map_inv]
      congr 2
      simp
  · rw [hr, euler, eulerFactorPolynomial, qs, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun y _ => ?_)
    rw [Function.comp_apply, ofReal_cpow h0.le, mul_assoc, ← cpow_add _ _ (ofReal_ne_zero.2 h0.ne')]
    congr 3
    push_cast
    ring

end MainClauses.ArithmeticGeometry.Param
