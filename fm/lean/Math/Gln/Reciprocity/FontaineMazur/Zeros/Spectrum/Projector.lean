import Gln.Reciprocity.FontaineMazur.Zeros.CoverPairingOnProducts

noncomputable section

open MeasureTheory Set InnerProductSpace
open scoped ContDiff ComplexConjugate

namespace FontaineMazurTheory.Zeros.Spectrum

variable {K : Type} [Group K] [SheetGroup K]

theorem integrable_sheet {X : Type*} [NormedAddCommGroup X] {f : K → X} {μ : Measure K} [IsFiniteMeasure μ]
    (hf : Continuous f := by fun_prop) : Integrable f μ := hf.integrable_of_hasCompactSupport (.of_compactSpace f)

theorem integral_sheet_pos {f : K → ℝ} (hf : Continuous f) (h0 : ∀ k, 0 ≤ f k) (ne : f 1 ≠ 0) : 0 < ∫ k, f k :=
  hf.integral_pos_of_hasCompactSupport_nonneg_nonzero (.of_compactSpace f) h0 ne

theorem isSmoothInEntries_hom {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] (R : K →* A) (hR : Continuous R) :
    IsSmoothInEntries R := by
  have := FiniteDimensional.complete ℝ A
  let x (i : Fin (SheetGroup.rank K) × Fin (SheetGroup.rank K)) : C(K, ℝ) :=
    ⟨fun k => entries k i.1 i.2, SheetGroup.continuous_rep.matrix_elem _ _⟩
  let value := MvPolynomial.aeval (R := ℝ) x
  have smooth (P) : ∀ b : K → A, Continuous b → IsSmoothInEntries fun κ => ∫ k, value P (κ⁻¹ * k) • b k := by
    induction P using MvPolynomial.induction_on with intro b hb
    | C a => simpa using IsSmoothInEntries.const _
    | add P P' h h' =>
      simp only [map_add, ContinuousMap.add_apply, add_smul]
      obtain ⟨f, hf, eq⟩ := (h b hb).add (h' b hb)
      exact ⟨f, hf, fun κ => (integral_add integrable_sheet integrable_sheet).trans (eq κ)⟩
    | mul_X P i h =>
      choose f hf eq using fun l => h (fun k => x (l, i.2) k • b k) (by fun_prop)
      refine ⟨fun m => ∑ l, m l i.1 • f l m, by fun_prop, fun κ => ?_⟩
      simp only [← eq, ← integral_smul]
      rw [← integral_finsetSum _ fun _ _ => integrable_sheet]
      congr with k
      simp only [smul_comm (entries κ _ _), ← Finset.smul_sum, map_mul, ContinuousMap.mul_apply, mul_smul]
      simp [value, x, entries, SheetGroup.rep_inv, Matrix.mul_apply, Finset.sum_smul, smul_smul, mul_comm]
  let M : Submodule ℝ A :=
    { carrier := {a | IsSmoothInEntries fun κ => R κ * a}
      zero_mem' := by simpa using IsSmoothInEntries.const _
      add_mem' := fun ha hb => by simpa [mul_add, Pi.add_def] using IsSmoothInEntries.add ha hb
      smul_mem' := fun r _ ha => by simpa [Pi.smul_def] using IsSmoothInEntries.smul ha r }
  by_contra out
  obtain ⟨l, ne, zero⟩ := M.exists_le_ker_of_notMem (v := 1) (by simpa [M] using out)
  let f : C(K, ℝ) := ⟨l ∘ R, l.continuous_of_finiteDimensional.comp hR⟩
  have orthogonal (P) : ∫ k, value P k * f k = 0 := by
    have mem : IsSmoothInEntries fun κ => R κ * ∫ k, value P k • R k := by
      obtain ⟨g, hg, eq⟩ := smooth P R hR
      refine ⟨g, hg, fun κ => Eq.trans ?_ ((integral_mul_left_eq_self _ κ).trans (eq κ))⟩
      dsimp only
      rw [← integral_const_mul_of_integrable integrable_sheet]
      simp
    simpa [f] using (l.toContinuousLinearMap.integral_comp_comm (φ := fun k => value P k • R k) integrable_sheet).trans (zero mem)
  have dense := ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints value.range (fun a b ne => by
    obtain ⟨i, j, h⟩ : ∃ i j, entries a i j ≠ entries b i j := by simpa [funext_iff] using injective_entries.ne ne
    exact ⟨_, ⟨x (i, j), ⟨.X (i, j), by simp [value]⟩, rfl⟩, h⟩) f
  have continuous : Continuous fun φ : C(K, ℝ) => ∫ k, φ k * f k := by
    rw [← continuousOn_univ]
    exact continuousOn_integral_of_compact_support isCompact_univ (Continuous.continuousOn (by fun_prop)) (by simp)
  refine (integral_sheet_pos (f := fun k => f k * f k) (by fun_prop) (fun _ => mul_self_nonneg _) (by simpa [f])).ne' ?_
  exact closure_minimal (by rintro _ ⟨P, rfl⟩; exact orthogonal P) (isClosed_eq continuous continuous_const) dense

def sheetConvolution (e e' : K → ℂ) (κ : K) : ℂ := ∫ k, e k * e' (k⁻¹ * κ)

structure IsProjector (e : K → ℂ) : Prop where
  smooth : IsSmoothInEntries e
  inv : ∀ k, e k⁻¹ = conj (e k)
  idem : sheetConvolution e e = e
  real_or : star e = e ∨ sheetConvolution e (star e) = 0

structure IsCentral (Φ : (K → ℂ) → ℂ) : Prop where
  add : ∀ {e e'}, IsSmoothInEntries e → IsSmoothInEntries e' → Φ (e + e') = Φ e + Φ e'
  smul : ∀ {e}, IsSmoothInEntries e → ∀ c : ℂ, Φ (c • e) = c * Φ e
  conjugate : ∀ {e}, IsSmoothInEntries e → ∀ a, Φ (fun k => e (a⁻¹ * k * a)) = Φ e

theorem isCentral_integral : IsCentral fun e : K → ℂ => ∫ k, e k where
  add h h' := integral_add (integrable_sheet h.continuous) (integrable_sheet h'.continuous)
  smul _ _ := integral_const_mul ..
  conjugate {e} _ a := (integral_mul_left_eq_self (fun k => e (k * a)) _).trans (integral_mul_right_eq_self ..)

theorem IsProjector.exists_integral_eq {e : K → ℂ} (h : IsProjector e) : ∃ m : ℕ, m = ∫ k, e k := by
  have := h.smooth.continuous
  have square : ∫ κ, sheetConvolution e e κ = (∫ k, e k) * ∫ k, e k := by
    unfold sheetConvolution
    rw [integral_integral_swap_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)]
    simp only [integral_const_mul, integral_mul_left_eq_self, integral_mul_const]
  rw [h.idem] at square
  obtain h | h := IsIdempotentElem.iff_eq_zero_or_one.1 square.symm
  exacts [⟨0, by simp [h]⟩, ⟨1, by simp [h]⟩]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {R : K →* V →L[ℂ] V}
  {W : Submodule ℂ V}

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable (R) in
def coefficient (A : V →L[ℂ] V) (k : K) : ℂ := LinearMap.trace ℂ V (R k * A : V →L[ℂ] V)

theorem isSmoothInEntries_coefficient (hR : Continuous R) (A : V →L[ℂ] V) : IsSmoothInEntries (coefficient R A) :=
  (isSmoothInEntries_hom R hR).comp ((LinearMap.trace ℂ V ∘ₗ ContinuousLinearMap.coeLM ℂ ∘ₗ
    LinearMap.mulRight ℂ A).toContinuousLinearMap.contDiff.restrict_scalars ℝ)

omit [SheetGroup K] in
theorem coefficient_rankOne (w : V) : coefficient R (rankOne ℂ w w) = fun k => ⟪w, R k w⟫ := by
  ext k
  rw [coefficient, ContinuousLinearMap.mul_def, comp_rankOne, trace_rankOne]

theorem IsCentral.exists_linear {Φ : (K → ℂ) → ℂ} (h : IsCentral Φ) (hR : Continuous R) :
    ∃ l : (V →L[ℂ] V) →L[ℂ] ℂ, ∀ A, Φ (coefficient R A) = l A := by
  have smooth := isSmoothInEntries_coefficient hR
  refine ⟨LinearMap.toContinuousLinearMap ⟨⟨fun A => Φ (coefficient R A), fun A B => ?_⟩, fun c A => ?_⟩, fun _ => rfl⟩
  · exact (congrArg Φ (by ext; simp [coefficient, mul_add])).trans (h.add (smooth A) (smooth B))
  · exact (congrArg Φ (by ext; simp [coefficient])).trans (h.smul (smooth A) c)

theorem integral_sheet_mem {f : K → V} (h : ∀ k, f k ∈ W) (hf : Continuous f := by fun_prop) : ∫ k, f k ∈ W :=
  (W.restrictScalars ℝ).convex.integral_mem W.closed_of_finiteDimensional (.of_forall h) (integrable_sheet hf)

variable (hR : Continuous R) (unitary : ∀ k v w, ⟪v, R k⁻¹ w⟫ = ⟪R k v, w⟫)
include hR unitary

theorem exists_vector (stable : ∀ k, ∀ v ∈ W, R k v ∈ W) (ne : W ≠ ⊥)
    (schur : ∀ A : V →ₗ[ℂ] V, (∀ v, A v ∈ W) → (∀ k v, A (R k v) = R k (A v)) → ∃ c : ℂ, ∀ v ∈ W, A v = c • v) :
    ∃ w ∈ W, w ≠ 0 ∧ ((∀ k, ⟪R k w, w⟫ = ⟪w, R k w⟫) ∨ ∀ κ, ∫ k, ⟪w, R k w⟫ * ⟪R (k⁻¹ * κ) w, w⟫ = 0) := by
  obtain ⟨w, mem, ne⟩ := W.ne_bot_iff.1 ne
  obtain ⟨J, hJ⟩ : ∃ J : V →ₗ⋆[ℂ] V, ∀ v, J v = ∫ k, ⟪R k⁻¹ v, w⟫ • R k w := by
    refine ⟨⟨⟨_, fun v v' => ?_⟩, fun c v => ?_⟩, fun _ => rfl⟩
    · simp only [map_add, inner_add_left, add_smul]
      exact integral_add integrable_sheet integrable_sheet
    · simp only [map_smul, inner_smul_left, mul_smul, integral_smul]
  have range (v) : J v ∈ W := hJ v ▸ integral_sheet_mem fun k => W.smul_mem _ (stable k w mem)
  have commutes (a v) : J (R a v) = R a (J v) := by
    rw [hJ, hJ, ← (R a).integral_comp_comm integrable_sheet, ← integral_mul_left_eq_self _ a]
    simp only [map_smul, ← mul_apply_eq_comp, ← map_mul, mul_inv_rev, inv_mul_cancel_right]
  have form (v v') : ⟪v, J v'⟫ = ∫ k, ⟪v, R k w⟫ * ⟪R k⁻¹ v', w⟫ := by
    rw [hJ, ← integral_inner integrable_sheet]
    simp only [inner_smul_right, mul_comm]
  have symmetric (v v') : ⟪v, J v'⟫ = ⟪v', J v⟫ := by simp only [form, ← unitary, inv_inv, mul_comm]
  by_cases zero : J w = 0
  · refine ⟨w, mem, ne, .inr fun κ => ?_⟩
    simpa [commutes, zero] using (form w (R κ w)).symm
  have real {v : V} {θ : ℝ} (hθ : θ ≠ 0) (h : J v = (θ : ℂ) • v) (k) : ⟪R k v, v⟫ = ⟪v, R k v⟫ := by
    have := symmetric (R k v) v
    rw [commutes, h, map_smul, inner_smul_right, inner_smul_right] at this
    exact mul_left_cancel₀ (mod_cast hθ) this
  obtain ⟨c, hc⟩ := schur (J.comp J) (fun _ => range _) (by simp [commutes])
  obtain ⟨θ, hθ, square⟩ : ∃ θ : ℝ, θ ≠ 0 ∧ J (J w) = (θ ^ 2 : ℂ) • w := by
    refine ⟨‖J w‖ / ‖w‖, by simp [zero, ne], (hc w mem).trans (congrArg (· • w) ?_)⟩
    have := symmetric w (J w)
    rw [show J (J w) = _ from hc w mem, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    rwa [Complex.ofReal_div, div_pow, eq_div_iff (by simpa)]
  by_cases h : J w + (θ : ℂ) • w = 0
  · exact ⟨w, mem, ne, .inl (real (neg_ne_zero.2 hθ) (by rw [Complex.ofReal_neg, neg_smul, eq_neg_iff_add_eq_zero, h]))⟩
  · refine ⟨_, W.add_mem (range w) (W.smul_mem _ mem), h, .inl (real hθ ?_)⟩
    rw [map_add, J.map_smulₛₗ, square, Complex.conj_ofReal]
    module

theorem exists_projector (stable : ∀ k, ∀ v ∈ W, R k v ∈ W) (ne : W ≠ ⊥)
    (irreducible : ∀ W' < W, (∀ k, ∀ v ∈ W', R k v ∈ W') → W' = ⊥) :
    ∃ e, IsProjector e ∧ ∀ Φ, IsCentral Φ → Φ (coefficient R W.starProjection) = Φ e := by
  have schur (A : V →ₗ[ℂ] V) (range : ∀ v, A v ∈ W) (commutes : ∀ k v, A (R k v) = R k (A v)) :
      ∃ c : ℂ, ∀ v ∈ W, A v = c • v := by
    have := Submodule.nontrivial_iff_ne_bot.2 ne
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (A.restrict (p := W) fun v _ => range v)
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    suffices W ≤ Module.End.eigenspace A c from ⟨c, fun v h => Module.End.mem_eigenspace_iff.1 (this h)⟩
    by_contra lt
    have := irreducible _ (inf_lt_left.2 lt) (by simp +contextual [stable, commutes])
    exact hv.2 (Subtype.ext (this.le ⟨v.2, Module.End.mem_eigenspace_iff.2 (congrArg Subtype.val hv.apply_eq_smul)⟩))
  obtain ⟨w, mem, ne, real⟩ := exists_vector hR unitary stable ne schur
  have integrable : Integrable fun k => rankOne ℂ (R k w) (R k w) :=
    integrable_sheet (continuous_clm_apply.2 fun v => by simp only [rankOne_apply]; fun_prop)
  obtain ⟨S, hS⟩ : ∃ S, S = ∫ k, rankOne ℂ (R k w) (R k w) := ⟨_, rfl⟩
  have value (v) : S v = ∫ k, ⟪R k w, v⟫ • R k w := hS ▸ ContinuousLinearMap.integral_apply integrable v
  have form (v) : ⟪w, S v⟫ = ∫ k, ⟪w, R k w⟫ * ⟪R k w, v⟫ := by
    rw [value, ← integral_inner integrable_sheet]
    simp only [inner_smul_right, mul_comm]
  obtain ⟨c, hc : ∀ v ∈ W, S v = _⟩ := schur S
    (fun v => show S v ∈ W from value v ▸ integral_sheet_mem fun k => W.smul_mem _ (stable k w mem)) fun a v => by
      rw [ContinuousLinearMap.coe_coe, value, value, ← (R a).integral_comp_comm integrable_sheet, ← integral_mul_left_eq_self _ a]
      simp only [← unitary, map_smul, ← mul_apply_eq_comp, ← map_mul]
      simp [mul_assoc]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r * c = 1 := by
    have pos := integral_sheet_pos (f := fun k => ‖⟪w, R k w⟫‖ ^ 2) (by fun_prop) (fun _ => sq_nonneg _) (by simpa)
    refine ⟨‖w‖ ^ 2 / ∫ k, ‖⟪w, R k w⟫‖ ^ 2, ?_⟩
    rw [Complex.ofReal_div, div_mul_eq_mul_div, div_eq_one_iff_eq (mod_cast pos.ne'), ← integral_complex_ofReal]
    simp only [Complex.ofReal_pow, ← Complex.mul_conj', inner_conj_symm, ← form, hc w mem]
    simp [mul_comm]
  have projection : W.starProjection = (r : ℂ) • S := by
    ext v
    have : S (v - W.starProjection v) = 0 := by
      simp only [value, W.sub_starProjection_mem_orthogonal v _ (stable _ w mem), zero_smul, integral_zero]
    rw [map_sub, sub_eq_zero, hc _ (W.starProjection_apply_mem v)] at this
    change _ = (r : ℂ) • S v
    rw [this, smul_smul, hr, one_smul]
  have smooth : IsSmoothInEntries fun k => ⟪w, R k w⟫ := coefficient_rankOne (R := R) w ▸ isSmoothInEntries_coefficient hR _
  refine ⟨fun k => r * ⟪w, R k w⟫, ⟨smooth.smul r, by simp [unitary], funext fun κ => ?_, real.imp (fun h => ?_) fun h => ?_⟩,
    fun Φ hΦ => ?_⟩
  · simp only [sheetConvolution, mul_mul_mul_comm (r : ℂ), integral_const_mul, map_mul, mul_apply_eq_comp, unitary, ← form,
      hc _ (stable κ w mem), inner_smul_right]
    linear_combination r * ⟪w, R κ w⟫ * hr
  · ext k
    simp [h]
  · ext κ
    simp only [sheetConvolution, Pi.star_apply, RCLike.star_def, map_mul (starRingEnd ℂ), inner_conj_symm, mul_mul_mul_comm (r : ℂ) ⟪_, _⟫,
      integral_const_mul, h, mul_zero, Pi.zero_apply]
  obtain ⟨l, hl⟩ := hΦ.exists_linear hR
  have same (a : K) : l (rankOne ℂ (R a w) (R a w)) = Φ fun k => ⟪w, R k w⟫ := by
    rw [← hl, coefficient_rankOne, ← hΦ.conjugate smooth a]
    simp [unitary]
  rw [hl, projection, map_smul, hS, ← l.integral_comp_comm integrable]
  simp only [same, integral_const, probReal_univ, one_smul]
  exact (hΦ.smul smooth r).symm

theorem exists_projectors (stable : ∀ k, ∀ v ∈ W, R k v ∈ W) : ∃ s : List (K → ℂ), (∀ e ∈ s, IsProjector e) ∧
    ∀ Φ, IsCentral Φ → Φ (coefficient R W.starProjection) = (s.map Φ).sum := by
  induction W using WellFoundedLT.induction with | _ W ih
  obtain rfl | ne := eq_or_ne W ⊥
  · exact ⟨[], by simp, fun Φ hΦ => by obtain ⟨l, hl⟩ := hΦ.exists_linear hR; simp [hl]⟩
  by_cases! irreducible : ∀ W' < W, (∀ k, ∀ v ∈ W', R k v ∈ W') → W' = ⊥
  · obtain ⟨e, he⟩ := exists_projector hR unitary stable ne irreducible
    exact ⟨[e], by simpa using he⟩
  obtain ⟨A, lt, hA, ne⟩ := irreducible
  obtain ⟨s, hs, eq⟩ := ih A lt hA
  obtain ⟨s', hs', eq'⟩ := ih (W ⊓ Aᗮ) (inf_lt_left.2 fun le => ne (A.orthogonal_disjoint.eq_bot_of_le (lt.le.trans le)))
    fun k v hv => ⟨stable k v hv.1, fun a ha => by rw [← inv_inv k, unitary]; exact hv.2 _ (hA _ a ha)⟩
  have sub : (W ⊓ Aᗮ).starProjection = W.starProjection - A.starProjection := by
    ext v
    have h₁ := W.sub_starProjection_mem_orthogonal v
    refine Submodule.eq_starProjection_of_mem_orthogonal' (v := W.starProjection v - A.starProjection v)
      ⟨W.sub_mem (by simp) (lt.le (by simp)), ?_⟩ (add_mem (Submodule.orthogonal_le inf_le_left h₁)
        (Submodule.orthogonal_le inf_le_right (A.le_orthogonal_orthogonal (A.starProjection_apply_mem v)))) (by abel)
    simpa using Aᗮ.sub_mem (A.sub_starProjection_mem_orthogonal v) (Submodule.orthogonal_le lt.le h₁)
  refine ⟨s ++ s', List.forall_mem_append.2 ⟨hs, hs'⟩, fun Φ hΦ => ?_⟩
  obtain ⟨l, hl⟩ := hΦ.exists_linear hR
  simp [← eq Φ hΦ, ← eq' Φ hΦ, hl, sub]

end FontaineMazurTheory.Zeros.Spectrum
