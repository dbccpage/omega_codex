import Gln.Motives.AbelianVarieties.Shtukas.Galois.AlgebraicPrimes
import Gln.Motives.AbelianVarieties.Shtukas.Theta.AbelianFamily

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Curves
open MeasureTheory NumberField
open scoped BigOperators

def i₀ : Qbar := (IsAlgClosed.exists_pow_nat_eq (-1 : Qbar) two_pos).choose

theorem apply_i₀ (e : Qbar →+* ℂ) : e i₀ = Complex.I ∨ e i₀ = -Complex.I := sq_eq_sq_iff_eq_or_eq_neg.1 <| by
  rw [← map_pow, i₀, (IsAlgClosed.exists_pow_nat_eq (-1 : Qbar) two_pos).choose_spec]; simp

def emb (v : AlgebraicPrime) : Qbar →+* ℂ :=
  @Classical.epsilon _ ⟨(IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ)⟩ fun e : Qbar →+* ℂ => (∀ a, v.abs a = ‖e a‖) ∧ e i₀ = Complex.I

variable {v : AlgebraicPrime}

theorem emb_spec (h : v.p = 0) : (∀ a, v.abs a = ‖emb v a‖) ∧ emb v i₀ = Complex.I := by
  refine Classical.epsilon_spec (p := fun e : Qbar →+* ℂ => (∀ a, v.abs a = ‖e a‖) ∧ e i₀ = Complex.I) ?_
  obtain ⟨e, he⟩ := AlgebraicPrime.exists_complex h
  rcases apply_i₀ e with k | k
  exacts [⟨e, he, k⟩, ⟨(starRingEnd ℂ).comp e, by simpa using he, by simp [k]⟩]

theorem emb_eq_or (h : v.p = 0) {e : Qbar →+* ℂ} (he : ∀ a, v.abs a = ‖e a‖) :
    e = emb v ∨ (starRingEnd ℂ).comp e = emb v :=
  InfinitePlace.mk_eq_iff.1 (InfinitePlace.ext _ _ fun a => (he a).symm.trans ((emb_spec h).1 a))

theorem emb_smul (h : v.p = 0) {σ : GalQ} (fix : σ i₀ = i₀) : (emb (σ • v)).comp σ = emb v := by
  have s := emb_spec (v := σ • v) h
  refine (emb_eq_or h fun a => by simpa using s.1 (σ a)).resolve_right fun e => ?_
  have := congrArg Complex.im (RingHom.congr_fun e i₀)
  norm_num [fix, s.2, (emb_spec h).2] at this

theorem integral_le_expect (K : IntermediateField ℚ Qbar) [NumberField K] (e : Qbar →+* ℂ) {F : (K →+* ℂ) → ℝ}
    (h0 : 0 ≤ F) : Integrable (fun σ : GalQ => F ((e.comp σ).comp (algebraMap K Qbar))) haar ∧
      ∫ σ, F ((e.comp σ).comp (algebraMap K Qbar)) ∂haar ≤ 𝔼 φ, F φ := by
  classical
  set u := fun σ : GalQ => F ((e.comp σ).comp (algebraMap K Qbar))
  have lc : IsLocallyConstant u := (IsLocallyConstant.iff_exists_open _).2 fun σ =>
    ⟨(σ⁻¹ * ·) ⁻¹' K.fixingSubgroup, K.fixingSubgroup_isOpen.preimage (continuous_const_mul _), by simp,
      fun τ h => congrArg F <| RingHom.ext fun a => congrArg e (σ.symm_apply_eq.1 (h a))⟩
  have int : Integrable u haar := lc.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨int, ?_⟩
  have (φ : K →ₐ[ℚ] Qbar) : ∃ τ : GalQ, ∀ a : K, τ a = φ a :=
    ⟨.ofBijective (φ.liftNormal Qbar) (AlgHom.normal_bijective ℚ Qbar Qbar _), φ.liftNormal_commutes Qbar⟩
  choose τ hτ using this
  have le (σ : GalQ) : ∑ φ, u (σ * τ φ) ≤ ∑ φ, F φ := by
    refine le_trans (le_of_eq (Finset.sum_image (f := F) fun φ _ ψ _ h => ?_).symm) (Finset.sum_le_univ_sum_of_nonneg h0)
    refine AlgHom.ext fun a => ?_
    rw [← hτ, ← hτ]
    exact σ.injective (e.injective (RingHom.congr_fun h a))
  have := integral_mono (integrable_finsetSum _ fun φ _ => int.comp_mul_right (τ φ)) (integrable_const _) le
  rw [integral_finsetSum _ fun φ _ => int.comp_mul_right (τ φ)] at this
  simp only [integral_mul_right_eq_self u] at this
  rw [Fintype.expect_eq_sum_div_card, Embeddings.card, le_div_iff₀' (by exact_mod_cast Module.finrank_pos)]
  simpa using this

theorem mild_of_integral {Pt : Type} {h : Pt → ℝ} {f u : Pt → AlgebraicPrime → ℝ} {C : ℝ} {k : ℕ} (h1 : ∀ x, 1 ≤ h x)
    (loc : ∀ x, AlgebraicPrime.LocConst (u x)) (h0 : ∀ x v, 0 ≤ u x v) (int : ∀ x, ∫ v in {v : AlgebraicPrime | v.p = 0}, u x v ≤ C * h x)
    (le : ∀ x (v : AlgebraicPrime), v.p = 0 → f x v ≤ (2 + u x v) ^ k) : Theta.Mild h f := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 + (|C| + 1)) (one_lt_two (α := ℝ))
  refine ⟨(n + 1) * k, fun x t ht => ?_⟩
  have hx := h1 x
  have th : 2 ≤ t * h x := by nlinarith
  have i : IntegrableOn (u x) {v : AlgebraicPrime | v.p = 0} := by simpa using (loc x).integrableOn {0}
  have M := (mul_meas_ge_le_integral_of_nonneg (.of_forall (h0 x)) i ((|C| + 1) * (t * h x))).trans (int x)
  have : IsFiniteMeasure (volume.restrict {v : AlgebraicPrime | v.p = 0}) := by rw [AlgebraicPrime.volume_restrict (.inl rfl)]; infer_instance
  calc _ ≤ volume.restrict {v : AlgebraicPrime | v.p = 0} {v | (|C| + 1) * (t * h x) ≤ u x v} := by
        rw [Measure.restrict_apply' (AlgebraicPrime.measurableSet_p (· = 0))]
        refine measure_mono fun v ⟨a, b⟩ => ⟨Set.mem_setOf.2 <| not_lt.1 fun c => b.not_ge ((le x v a).trans ?_), a⟩
        rw [pow_mul, pow_succ]
        have := h0 x v
        gcongr
        have : 2 ^ n ≤ (t * h x) ^ n := by gcongr
        nlinarith
    _ ≤ _ := by
        rw [← ofReal_measureReal]
        refine ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left (M.trans ?_) (by positivity))
        field_simp
        linarith [le_abs_self C]

end ShtukaTheory.Abelian.Curves
