import Gln.GaussianModel.MaassForms.Adelic.Defs
import Gln.GaussianModel.MaassForms.Automorphic.SpectralGap.PoincareDensity
import Gln.GaussianModel.MaassForms.Automorphic.SpectralGap.HilbertMatrixCoefficients

noncomputable section
namespace Maass.Automorphic.Gap
open Adelic Operators Function MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate
variable {ℓ : ℕ} [Fact ℓ.Prime] {M : ℕ} {f : Edges ℓ → ℝ} {v : L2 ℓ} {odd : Bool}

def proj (odd : Bool) : L2 ℓ →L[ℝ] L2 ℓ := (Submodule.span ℝ {f : L2 ℓ | FromVertex odd f})ᗮᗮ.starProjection

theorem proj_eq (h : FromVertex odd v) : proj odd v = v :=
  Submodule.starProjection_eq_self_iff.2 (Submodule.le_orthogonal_orthogonal _ (Submodule.subset_span h))

theorem inner_proj (odd) (v w : L2 ℓ) : ⟪proj odd v, w⟫ = ⟪v, proj odd w⟫ := Submodule.inner_starProjection_left_eq_right ..

@[simp] theorem proj_proj : proj odd (proj odd v) = proj odd v := Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem ..)

theorem fromVertex_of_ae (e : v =ᵐ[volume] f) (h : ∀ γ ∈ Γv ℓ odd.toInt, ∀ g : G ℓ, f ↑(g * γ) = f g) : FromVertex odd v := fun γ m => by
  have e := (ae_quotient _).1 e
  filter_upwards [e, (measurePreserving_mul_right volume γ).quasiMeasurePreserving.ae e] with g a b
  rw [a, b, h γ m]

theorem step_mul (odd f) : ∀ γ ∈ Γv ℓ odd.toInt, ∀ g : G ℓ, step odd f (↑(g * γ) : Edges ℓ) = step odd f g := fun γ m g => by
  rw [step_mk, step_mk, around_mul _ _ m]

structure Represents (M : ℕ) (v : L2 ℓ) (f : Edges ℓ → ℝ) : Prop where
  ae : v =ᵐ[volume] f
  continuous : Continuous f
  bounded : ∃ B, ∀ x, ‖f x‖ ≤ B
  invariant : ∀ v ∈ V ℓ M, ∀ g : G ℓ, f ↑(v * g) = f g

theorem exists_ae (c : Continuous f) {B} (b : ∀ x, ‖f x‖ ≤ B) : ∃ v : L2 ℓ, v =ᵐ[volume] f :=
  ⟨_, (MemLp.of_bound c.aestronglyMeasurable B (.of_forall b)).coeFn_toLp⟩

theorem Represents.step (h : Represents M v f) (odd) : Represents M (proj odd v) (step odd f) := by
  obtain ⟨e, c, ⟨B, b⟩, i⟩ := h
  have c' : Continuous (Gap.step odd f) := QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff.1 (by
    simp only [comp_def, step_mk, around]; fun_prop)
  have b' x : ‖Gap.step odd f x‖ ≤ _ := norm_mul_le_of_le le_rfl (norm_sum_le_of_le _ fun _ _ => b _)
  obtain ⟨w, k⟩ := exists_ae c' b'
  suffices proj odd v = w from ⟨this ▸ k, c', ⟨_, b'⟩, fun u m g => by simp only [step_mk, around, mul_assoc, i u m]⟩
  have o : proj odd (v - w) = 0 := by
    refine (Submodule.starProjection_apply_eq_zero_iff _).2 (Submodule.le_orthogonal_orthogonal _
      (Submodule.isOrtho_span.2 ?_ (Submodule.mem_span_singleton_self _)))
    rintro _ rfl u m
    rw [L2.inner_def, ← (integral_around odd (L2.integrable_inner _ u)).2]
    refine integral_eq_zero_of_ae (ae_out _ (P := (around odd _ · = 0)) ?_)
    filter_upwards [ae_all_iff.2 fun i => m _ (rat_adjacentEdgeMatrix_mem odd i), ae_all_iff.2 fun i =>
      (measurePreserving_mul_right volume (rat (slToRationalGL (adjacentEdgeMatrix ℓ odd i)))).quasiMeasurePreserving.ae
        ((ae_quotient _).1 ((Lp.coeFn_sub v w).trans (e.sub k)))] with g a b
    simp only [around, a, b, ← sum_inner, Pi.sub_apply, step_mul _ _ _ (rat_adjacentEdgeMatrix_mem odd _), Finset.sum_sub_distrib]
    simp [step_mk, around, Nat.cast_add_one_ne_zero, -Fintype.sum_option]
  rwa [map_sub, sub_eq_zero, proj_eq (fromVertex_of_ae k (step_mul _ _))] at o

theorem sum_series {F : G ℓ → ℂ} (s : HasCompactSupport F) (g) :
    ∑ i, series (Γe ℓ) F (g * rat (slToRationalGL (adjacentEdgeMatrix ℓ false i))) = series (Γv ℓ 0) F g := by
  let e (p : Option (Fin ℓ) × Γe ℓ) : Γv ℓ 0 := ⟨_, mul_mem (rat_adjacentEdgeMatrix_mem false p.1) (Γe_le false p.2.2)⟩
  have b : Bijective e := (bijective_iff_existsUnique _).2 fun γ => by
    obtain ⟨i, m, u⟩ := existsUnique_adjacentEdgeMatrix (odd := false) γ.2
    refine ⟨(i, ⟨_, m⟩), by simp [e], ?_⟩
    rintro ⟨j, δ⟩ rfl
    obtain rfl := u j (by simp [e])
    simp [e]
  exact (hasSum_fintype _).unique (((Equiv.ofBijective e b).hasSum_iff.2 (summable_series _ s g).hasSum).prod_fiberwise fun i =>
    (summable_series (Γe ℓ) s _).hasSum.congr_fun fun γ => by simp [e, mul_assoc])

theorem exists_vector {F : L2 ℓ} (z : ∫ x, F x = 0) (n : F ≠ 0) : ∃ M p f K, ∃ C ≥ 0, ¬ℓ ∣ M ∧ ⟪p, F⟫ ≠ 0 ∧ Represents M p f ∧
    Decays M (step false f) C ∧ ∀ {v f C}, Represents M v f → Decays M f C → 0 ≤ C → ⟪p, v⟫ ≤ K * C := by
  obtain ⟨M, φ, k, h, o, t⟩ := exists_twist z n
  obtain ⟨ζ, t⟩ := t.isUnit.exists_left_inv
  have c := h.continuous_twist k; have s := h.compact_twist k
  let f (x : Edges ℓ) := (ζ * series (Γe ℓ) (twist M k φ) x.out).re
  have e (g : G ℓ) : f g = (ζ * series (Γe ℓ) (twist M k φ) g).re := by
    obtain ⟨γ, e⟩ := QuotientGroup.mk_out_eq_mul (Γe ℓ) g
    simp only [f, e, series_mul _ _ γ.2]
  have c' : Continuous f := QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff.1 (by
    have := continuous_series (Γe ℓ) c s
    simp only [comp_def, e]; fun_prop)
  obtain ⟨B, -, b⟩ := exists_series_le (Γe ℓ) c s
  replace b x : ‖f x‖ ≤ ‖ζ‖ * B := (Complex.abs_re_le_norm _).trans (norm_mul_le_of_le le_rfl (b _))
  obtain ⟨p, a⟩ := exists_ae c' b
  have i (v : L2 ℓ) : ⟪p, v⟫ = (ζ * ∫ g, twist M k φ g * v (g : G ℓ)).re := by
    obtain ⟨j, u⟩ := integral_unfold (Γe ℓ) ((locallyIntegrable_comp_mk _
      (((Lp.memLp v).integrable one_le_two).ofReal (𝕜 := ℂ))).integrable_smul_left_of_hasCompactSupport c s)
    refine .trans (integral_congr_ae (a.mono fun x a => ?_)) ((integral_re (j.const_mul ζ)).trans (by rw [integral_const_mul, u]; rfl))
    simp [a, f, series, tsum_mul_right]; ring
  obtain ⟨K, l⟩ := h.integral_twist_le k
  obtain ⟨C, _, d⟩ := h.coeffLe o
  refine ⟨M, p, f, ‖ζ‖ * K, ‖((ℓ + 1 : ℝ)⁻¹ : ℝ) * ζ‖ * C, by positivity, h.not_dvd, by rw [i, t]; simp,
    ⟨a, c', ⟨_, b⟩, fun u m g => by rw [e, e, h.series_invariant _ _ u m]⟩, fun u m r => ?_, fun {v f C} r d n => ?_⟩
  · simpa only [step_mk, around, e, ← Complex.re_sum, ← Finset.mul_sum, sum_series s, mul_assoc (G := ℂ), mul_assoc (G := ℝ),
      Complex.re_ofReal_mul] using ((d u m r).mul (((ℓ + 1 : ℝ)⁻¹ : ℝ) * ζ)).re
  · grw [i, Complex.re_le_norm, norm_mul, mul_assoc, ← l f C n r.continuous r.bounded r.invariant d]
    rw [integral_congr_ae (((ae_quotient _).1 r.ae).mono fun g e => congrArg (fun t : ℝ => twist M k φ g * t) e)]

instance gap : Adelic.Gap ℓ := by
  have p := mul_pos (rate_pos (ℓ := ℓ) false) (rate_pos (ℓ := ℓ) true)
  have l := rate_lt_one (ℓ := ℓ)
  set ρ := rate ℓ false * rate ℓ true
  obtain ⟨B, b⟩ : ∃ B : L2 ℓ →L[ℝ] L2 ℓ, ∀ v, B v = proj false (proj true (proj false v)) := ⟨proj false ∘L proj true ∘L proj false, fun _ => rfl⟩
  have s : IsSelfAdjoint B := LinearMap.IsSymmetric.isSelfAdjoint fun v w => by simp [b, inner_proj]
  obtain ⟨e, a⟩ := exists_ae (ℓ := ℓ) (continuous_const (y := 1)) fun _ => le_rfl
  have i (v : L2 ℓ) : ⟪e, v⟫ = ∫ x, v x := integral_congr_ae (a.mono fun x a => by simp [a])
  have k odd : proj odd e = e := proj_eq (fromVertex_of_ae a (by simp))
  refine ⟨√ρ, by simpa using Real.sqrt_lt_sqrt p.le l, fun v w x y z => ?_⟩
  suffices ‖B v‖ ≤ ρ * ‖v‖ by
    have : ‖proj true v‖ ≤ √ρ * ‖v‖ := le_of_sq_le_sq (by
      grw [mul_pow, Real.sq_sqrt p.le, sq ‖v‖, ← mul_assoc, ← this, ← real_inner_le_norm, ← real_inner_self_eq_norm_sq]
      simp only [b, inner_proj, proj_eq x, proj_proj, le_rfl]) (by positivity)
    grw [← this, ← abs_real_inner_le_norm, inner_proj, proj_eq y]
  refine norm_le_of_total s p l (e := e) (by simp [b, k]) (fun F n z o => ?_) ((i v).trans z)
  obtain ⟨M, q, f, K, C, _, d, n, r, c, u⟩ := exists_vector ((i F).symm.trans z) n
  refine ⟨proj false q, K * C, fun e => n (by simpa [inner_sub_left, e] using o (q - proj false q) (by simp [b])), fun n => ?_⟩
  obtain ⟨v, f, e, r, c⟩ : ∃ v f, (B ^ n) (proj false q) = proj false v ∧ Represents M v f ∧ Decays M (step false f) (ρ ^ n * C) := by
    induction n with
    | zero => exact ⟨q, f, rfl, r, by simpa⟩
    | succ n h =>
      obtain ⟨v, f, e, r, c⟩ := h
      exact ⟨_, _, by simp [pow_succ', e, b], (r.step false).step true, by
        simpa only [pow_succ', ρ, mul_assoc] using (c.step d (odd := true) (step_mul _ _)).step d (odd := false) (step_mul _ _)⟩
  rw [e, inner_proj, proj_proj]
  exact (u (r.step false) c (by positivity)).trans_eq (by ring)

end Maass.Automorphic.Gap
