import Gln.PCurvature.GrothendieckKatz.Fields.RationalFunctions

noncomputable section

open Polynomial
open scoped Matrix

namespace GrothendieckKatz

namespace Curves

open Submodule (span)

variable {k K Ω ι κ : Type} [Field k] [Field K] [Field Ω] [Algebra k Ω] [Fintype ι] [Fintype κ]

theorem fg_comap_of_le_range (σ : K →+* Ω) {R : Subalgebra ℤ Ω} (hR : R.FG)
    (h : R ≤ σ.toIntAlgHom.range) : (R.comap σ.toIntAlgHom).FG :=
  Subalgebra.fg_of_fg_map _ σ.toIntAlgHom σ.injective (by rwa [Subalgebra.map_comap_eq_self h])

section Algebraic

variable [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

variable (K) in
theorem exists_finite_extension {R : Subalgebra ℤ Ω} (hR : R.FG) :
    ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧ ∀ r ∈ R, r ∈ L := by
  obtain ⟨s, rfl⟩ := hR
  let L := IntermediateField.adjoin K (s : Set Ω)
  exact ⟨L, IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z,
    fun _ hr => Algebra.adjoin_le (S := L.toSubalgebra.restrictScalars ℤ)
      (IntermediateField.subset_adjoin K (s : Set Ω)) hr⟩

theorem zeroModP_linear_of_isAlgebraic (φ : Ω →ₗ[K] K) {c : ℕ → Ω} (h : ZeroModP c) :
    ZeroModP fun p => φ (c p) := by
  obtain ⟨R, p₀, hR, h⟩ := h
  obtain ⟨L, _, hL⟩ := exists_finite_extension K hR
  have hquot : ∀ p ≥ p₀, p.Prime → ∃ r : L, (r : Ω) ∈ R ∧ c p = L.val (p * r) := fun p hle hp => by
    obtain ⟨r, hr, hc⟩ := h p hle hp
    exact ⟨⟨r, hL r hr⟩, hr, hc⟩
  choose! r hr hc using hquot
  obtain ⟨S, p₁, hS, h₁⟩ := zeroModP_linear (φ ∘ₗ L.val.toLinearMap) (c := fun p => p * r p)
    ⟨_, p₀, fg_comap_of_le_range (algebraMap L Ω) hR fun z hz => ⟨⟨z, hL z hz⟩, rfl⟩,
      fun p hle hp => ⟨r p, hr p hle hp, rfl⟩⟩
  refine ⟨S, p₀ + p₁, hS, fun p hle hp => ?_⟩
  obtain ⟨s, hs, hφ⟩ := h₁ p (by omega) hp
  exact ⟨s, hs, (congrArg φ (hc p (by omega) hp)).trans hφ⟩

theorem zeroModP_linear_pi [DecidableEq ι] (φ : (ι → Ω) →ₗ[K] K) {c : ℕ → ι → Ω}
    (h : ∀ a, ZeroModP fun p => c p a) : ZeroModP fun p => φ (c p) := by
  refine zeroModP_congr (zeroModP_sum fun a =>
    zeroModP_linear_of_isAlgebraic (φ ∘ₗ LinearMap.single K (fun _ : ι => Ω) a) (h a)) fun p => ?_
  simp only [LinearMap.comp_apply, LinearMap.coe_single, ← map_sum, Finset.univ_sum_single]

end Algebraic

section Operator

variable {V : Type} [AddCommGroup V] [Module K V]

theorem exists_matrix_of_finiteDimensional {θ : V → V} {v : V}
    (h : FiniteDimensional K (span K (Set.range fun m => θ^[m] v))) :
    ∃ (n : ℕ) (w : Fin n → V) (B : Matrix (Fin n) (Fin n) K),
      LinearIndependent K w ∧ v ∈ span K (Set.range w) ∧ ∀ j, θ (w j) = ∑ i, B i j • w i := by
  obtain ⟨w, hmem, hspan, hw⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq K (Set.range fun m => θ^[m] v)
  have hstable : ∀ j, θ (w j) ∈ span K (Set.range w) := fun j => by
    obtain ⟨m, hm⟩ := hmem j
    exact hspan.ge (Submodule.subset_span
      ⟨m + 1, (Function.iterate_succ_apply' θ m v).trans (congrArg θ hm)⟩)
  choose B hB using fun j => (Submodule.mem_span_range_iff_exists_fun K).1 (hstable j)
  exact ⟨_, w, (Matrix.of B)ᵀ, hw, hspan.ge (Submodule.subset_span ⟨0, rfl⟩), fun j => (hB j).symm⟩

variable [DecidableEq κ] {δ : K → K} {θ : V →+ V} {w : κ → V} {B : Matrix κ κ K}

theorem iterate_eq_sum_iterMatrix (hθ : ∀ f v, θ (f • v) = δ f • v + f • θ v)
    (hB : ∀ j, θ (w j) = ∑ i, B i j • w i) (m : ℕ) (j : κ) :
    (⇑θ)^[m] (w j) = ∑ i, iterMatrix δ B m i j • w i := by
  induction m with
  | zero => simp [iterMatrix, Matrix.one_apply]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [map_sum, hθ, hB, iterMatrix, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply,
      add_smul, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]

theorem zeroModP_iterMatrix_of_linearIndependent (hθ : ∀ f v, θ (f • v) = δ f • v + f • θ v)
    (hB : ∀ j, θ (w j) = ∑ i, B i j • w i) (hw : LinearIndependent K w)
    (h : ∀ (φ : V →ₗ[K] K) v, ZeroModP fun p => φ ((⇑θ)^[p] v)) (i j : κ) :
    ZeroModP fun p => iterMatrix δ B p i j := by
  obtain ⟨ψ, hψ⟩ := (Fintype.linearCombination K w).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hw.fintypeLinearCombination_injective)
  refine zeroModP_congr (h (LinearMap.proj i ∘ₗ ψ) (w j)) fun p => ?_
  rw [iterate_eq_sum_iterMatrix hθ hB]
  exact congrFun (LinearMap.congr_fun hψ fun l => iterMatrix δ B p l j) i

end Operator

section Covariant

variable (D : Derivation k Ω Ω) (A : Matrix ι ι Ω)

def covariant : (ι → Ω) →+ ι → Ω :=
  AddMonoidHom.mk' (fun v a => D (v a) + ∑ b, A a b * v b) fun v w => by
    ext a
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
    ring

theorem covariant_apply (v : ι → Ω) (a : ι) : covariant D A v a = D (v a) + ∑ b, A a b * v b := rfl

theorem covariant_smul (f : Ω) (v : ι → Ω) :
    covariant D A (f • v) = D f • v + f • covariant D A v := by
  ext a
  simp only [covariant_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz,
    mul_left_comm (A _ _) f, ← Finset.mul_sum]
  ring

theorem iterate_covariant_single [DecidableEq ι] (m : ℕ) (a b : ι) :
    (⇑(covariant D A))^[m] (Pi.single b 1) a = iterMatrix D A m a b := by
  induction m generalizing a with
  | zero => simp [iterMatrix, Matrix.one_apply, Pi.single_apply]
  | succ m ih =>
    simp only [Function.iterate_succ_apply', covariant_apply, ih, iterMatrix, Matrix.add_apply,
      Matrix.map_apply, Matrix.mul_apply]

variable [CharZero k] {d : ℕ} {x : Fin d → Ω}

theorem exists_fg_iterate_mem (hx : IsTranscendenceBasis k x) (f : Ω) (v : ι → Ω) :
    ∃ R : Subalgebra ℤ Ω, R.FG ∧ (∀ m, (⇑D)^[m] f ∈ R) ∧ ∀ m a, (⇑(covariant D A))^[m] v a ∈ R := by
  obtain ⟨R, hR, hmem, hD⟩ := exists_stable hx D
    (((Set.finite_range v).union (Set.finite_range fun t : ι × ι => A t.1 t.2)).insert f)
  refine ⟨R, hR, iterate_of_stable (· ∈ R) hD (hmem (Or.inl rfl)),
    iterate_of_stable (fun w : ι → Ω => ∀ a, w a ∈ R) (fun w hw a => ?_)
      fun a => hmem (Or.inr (Or.inl ⟨a, rfl⟩))⟩
  rw [covariant_apply]
  exact add_mem (hD _ (hw a))
    (sum_mem fun b _ => mul_mem (hmem (Or.inr (Or.inr ⟨(a, b), rfl⟩))) (hw b))

theorem finiteDimensional_span_iterate [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (hx : IsTranscendenceBasis k x) (v : ι → Ω) :
    FiniteDimensional K (span K (Set.range fun m => (⇑(covariant D A))^[m] v)) := by
  obtain ⟨R, hR, -, hv⟩ := exists_fg_iterate_mem D A hx 0 v
  obtain ⟨L, _, hL⟩ := exists_finite_extension K hR
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (L.val.toLinearMap.compLeft ι))
    (Submodule.span_le.2 ?_)
  rintro _ ⟨m, rfl⟩
  exact ⟨fun a => ⟨_, hL _ (hv m a)⟩, rfl⟩

theorem zeroModP_iterate_covariant [DecidableEq ι] (hx : IsTranscendenceBasis k x)
    (hD : ∀ f, ZeroModP fun p => (⇑D)^[p] f) (h : ∀ a b, ZeroModP fun p => iterMatrix D A p a b)
    (v : ι → Ω) (a : ι) : ZeroModP fun p => (⇑(covariant D A))^[p] v a := by
  induction v using Pi.single_induction with
  | zero => exact zeroModP_of_eq_zero fun p _ => by rw [iterate_map_zero, Pi.zero_apply]
  | add v w hv hw => simpa only [iterate_map_add, Pi.add_apply] using zeroModP_add hv hw
  | single b f =>
    obtain ⟨R, hR, hf, hv⟩ := exists_fg_iterate_mem D A hx f (Pi.single b 1)
    have hleibniz := zeroModP_leibniz (covariant_smul D A) (LinearMap.proj a) hR hf
      (v := Pi.single b 1) fun m => hv m a
    refine zeroModP_congr (zeroModP_add hleibniz (zeroModP_add (zeroModP_mul (h a b) f)
      (zeroModP_mul (hD f) ((Pi.single b 1 : ι → Ω) a)))) fun p => ?_
    simp only [LinearMap.proj_apply, iterate_covariant_single, sub_add_cancel, ← Pi.single_smul',
      smul_eq_mul, mul_one]

end Covariant

section Horizontal

variable {D : Derivation k Ω Ω} {A : Matrix ι ι Ω}

theorem derivation_matrix_mul {α β : Type} (M : Matrix α κ Ω) (N : Matrix κ β Ω) :
    (M * N).map D = M.map D * N + M * N.map D := by
  ext a b
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem derivation_matrix_inv [DecidableEq κ] {Z : Matrix κ κ Ω} (hZ : IsUnit Z.det) :
    Z⁻¹.map D = -(Z⁻¹ * Z.map D) * Z⁻¹ := by
  have h : Z⁻¹.map D * Z + Z⁻¹ * Z.map D = 0 := by
    rw [← derivation_matrix_mul, Z.nonsing_inv_mul hZ]
    ext a b
    simp [Matrix.one_apply, apply_ite D]
  rw [← eq_neg_of_add_eq_zero_left h, Matrix.mul_nonsing_inv_cancel_right _ _ hZ]

theorem mem_span_horizontal [DecidableEq κ] {w : κ → ι → Ω} {B Z : Matrix κ κ Ω}
    (hB : ∀ j, covariant D A (w j) = ∑ i, B i j • w i) (hZ : IsUnit Z.det) (hDZ : Z.map D = Z * B)
    (j : κ) : w j ∈ span Ω {y | covariant D A y = 0} := by
  obtain ⟨P, rfl⟩ : ∃ P : Matrix ι κ Ω, P.col = w := ⟨(Matrix.of w)ᵀ, rfl⟩
  have hcol (M : Matrix ι κ Ω) (N : Matrix κ κ Ω) (l : κ) :
      (M * N).col l = ∑ i, N i l • M.col i := by
    ext a
    simp [Matrix.mul_apply, mul_comm]
  have hP : P.map D + A * P = P * B :=
    Matrix.ext fun a l => congrFun ((hB l).trans (hcol P B l).symm) a
  have hY : (P * Z⁻¹).map D + A * (P * Z⁻¹) = 0 := by
    rw [derivation_matrix_mul, derivation_matrix_inv hZ, hDZ,
      Matrix.nonsing_inv_mul_cancel_left _ _ hZ, eq_sub_of_add_eq hP]
    simp only [Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    abel
  rw [← Matrix.nonsing_inv_mul_cancel_right Z P hZ, hcol]
  exact sum_mem fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (congrArg (Matrix.col · i) hY))

theorem exists_fundamental_of_span_eq_top [DecidableEq ι]
    (h : span Ω {y | covariant D A y = 0} = ⊤) :
    ∃ Z : Matrix ι ι Ω, IsUnit Z.det ∧ Z.map D = Z * A := by
  obtain ⟨y, hmem, -, hy⟩ := Submodule.exists_fun_fin_finrank_span_eq Ω {y | covariant D A y = 0}
  have e : ι ≃ Fin (Module.finrank Ω (span Ω {y | covariant D A y = 0})) :=
    Fintype.equivFinOfCardEq (by rw [h, finrank_top, Module.finrank_fintype_fun_eq_card])
  let Y : Matrix ι ι Ω := (Matrix.of (y ∘ e))ᵀ
  have hY : IsUnit Y.det :=
    Y.isUnit_iff_isUnit_det.1 (Matrix.linearIndependent_cols_iff_isUnit.1 (hy.comp e e.injective))
  have hDY : Y.map D + A * Y = 0 := Matrix.ext fun a j => congrFun (hmem (e j)) a
  refine ⟨Y⁻¹, Y.isUnit_nonsing_inv_det hY, ?_⟩
  rw [derivation_matrix_inv hY, eq_neg_of_add_eq_zero_left hDY, Matrix.mul_neg, neg_neg,
    Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hY]

theorem exists_fundamental_of_isAlgebraic [CharZero k] [DecidableEq ι] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] {d : ℕ} {x : Fin d → Ω} (hx : IsTranscendenceBasis k x)
    (hD : ∀ f, ZeroModP fun p => (⇑D)^[p] f) {δ : K → K}
    (hδ : ∀ f, D (algebraMap K Ω f) = algebraMap K Ω (δ f))
    (hK : ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) K),
      (∀ i j, ZeroModP fun p => iterMatrix δ B p i j) →
      ∃ Z : Matrix (Fin n) (Fin n) Ω, IsUnit Z.det ∧ Z.map D = Z * B.map (algebraMap K Ω))
    (h : ∀ a b, ZeroModP fun p => iterMatrix D A p a b) :
    ∃ Z : Matrix ι ι Ω, IsUnit Z.det ∧ Z.map D = Z * A := by
  have hθ (f : K) (v : ι → Ω) : covariant D A (f • v) = δ f • v + f • covariant D A v := by
    simpa only [hδ, algebraMap_smul] using covariant_smul D A (algebraMap K Ω f) v
  refine exists_fundamental_of_span_eq_top (Submodule.eq_top_iff'.2 fun v => ?_)
  obtain ⟨n, w, B, hw, hv, hB⟩ :=
    exists_matrix_of_finiteDimensional (finiteDimensional_span_iterate (K := K) D A hx v)
  obtain ⟨Z, hZ, hDZ⟩ := hK n B (zeroModP_iterMatrix_of_linearIndependent hθ hB hw
    fun φ u => zeroModP_linear_pi φ (zeroModP_iterate_covariant D A hx hD h u))
  refine Submodule.span_le.2 (Set.range_subset_iff.2 (mem_span_horizontal (w := w) ?_ hZ hDZ))
    (Submodule.span_subset_span K Ω _ hv)
  simpa only [Matrix.map_apply, algebraMap_smul] using hB

end Horizontal

section RationalFunctions

variable {D : Derivation k Ω Ω} {x : Ω}

theorem transcendental_of_derivation_eq_one [CharZero k] (hD : D x = 1) : Transcendental k x := by
  intro h
  obtain ⟨Q, hQ, hQ'⟩ := exists_simple_root (algebraMap k Ω).injective h
  exact hQ' (by simpa only [hQ, hD, map_zero, smul_eq_mul, mul_one] using (D.map_aeval Q x).symm)

theorem isTranscendenceBasis_const (ht : Transcendental k x)
    (hx : ∀ z : Ω, IsAlgebraic (Algebra.adjoin k {x}) z) :
    IsTranscendenceBasis k fun _ : Fin 1 => x := by
  have h : AlgebraicIndependent k fun _ : Fin 1 => x := algebraicIndependent_unique_type_iff.2 ht
  rw [h.isTranscendenceBasis_iff_isAlgebraic, Set.range_const]
  exact ⟨hx⟩

theorem exists_algebra_ratFunc (ht : Transcendental k x)
    (hx : ∀ z : Ω, IsAlgebraic (Algebra.adjoin k {x}) z) :
    ∃ _ : Algebra (RatFunc k) Ω, Algebra.IsAlgebraic (RatFunc k) Ω ∧
      ∀ f : k[X], algebraMap (RatFunc k) Ω (algebraMap _ _ f) = aeval x f := by
  have hi : Function.Injective (aeval (R := k) x).toRingHom := transcendental_iff_injective.1 ht
  let _ : Algebra (RatFunc k) Ω := (IsFractionRing.lift hi).toAlgebra
  have hσ (f : k[X]) : algebraMap (RatFunc k) Ω (algebraMap _ _ f) = aeval x f :=
    IsFractionRing.lift_algebraMap hi f
  let e := Polynomial.algEquivOfTranscendental k x ht
  refine ⟨inferInstance, ⟨fun z => ?_⟩, hσ⟩
  refine (hx z).ringHom_of_comp_eq ((algebraMap k[X] (RatFunc k)).comp e.symm.toAlgHom.toRingHom)
    (RingHom.id Ω) ((RatFunc.algebraMap_injective k).comp e.symm.injective)
    (RingHom.ext fun a => (hσ (e.symm a)).trans ?_)
  obtain ⟨f, rfl⟩ := e.surjective a
  rw [e.symm_apply_apply]
  exact aeval_algebraMap_apply Ω (⟨x, Algebra.self_mem_adjoin_singleton k x⟩ : Algebra.adjoin k {x})
    f

theorem exists_derivation_ratFunc (hD : D x = 1) {σ : RatFunc k →+* Ω}
    (hσ : ∀ f : k[X], σ (algebraMap _ _ f) = aeval x f) :
    ∃ δ : Derivation k (RatFunc k) (RatFunc k),
      (∀ f : k[X], δ (algebraMap _ _ f) = algebraMap _ _ (derivative f)) ∧
      ∀ f, D (σ f) = σ (δ f) := by
  have : Algebra.FormallyEtale k[X] (RatFunc k) := .of_isLocalization (nonZeroDivisors k[X])
  obtain ⟨δ, hδ⟩ := exists_extension (RatFunc k) (derivative' (R := k))
  refine ⟨δ, hδ, fun f => ?_⟩
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := k[X]) f
  rw [map_div₀, D.leibniz_div, δ.leibniz_div]
  simp only [hδ, smul_eq_mul, map_mul, map_pow, map_inv₀, map_sub, hσ, D.map_aeval, hD, mul_one,
    derivative'_apply]

end RationalFunctions

end Curves

theorem SeriesForm.exists_fundamental_curve {k Ω : Type} [Field k] [CharZero k] [Field Ω]
    [IsAlgClosed Ω] [Algebra k Ω] {ι : Type} [Fintype ι] [DecidableEq ι] (hk : SeriesForm k) {x : Ω}
    (hx : ∀ z : Ω, IsAlgebraic (Algebra.adjoin k {x}) z) {D : Derivation k Ω Ω} (hD : D x = 1)
    (A : Matrix ι ι Ω) (h : ∀ a b, ZeroModP fun p => iterMatrix D A p a b) :
    ∃ Z : Matrix ι ι Ω, IsUnit Z.det ∧ Z.map D = Z * A := by
  have ht := Curves.transcendental_of_derivation_eq_one hD
  have hbasis := Curves.isTranscendenceBasis_const ht hx
  have hdual : IsDual (fun _ : Fin 1 => x) fun _ => D := fun i j => by
    simp [hD, Subsingleton.elim i j]
  obtain ⟨_, _, hσ⟩ := Curves.exists_algebra_ratFunc ht hx
  obtain ⟨δ, hδ, hDδ⟩ := Curves.exists_derivation_ratFunc hD hσ
  exact Curves.exists_fundamental_of_isAlgebraic hbasis (zeroModP_dual hbasis hdual 0) hDδ
    (fun _ => hk.exists_fundamental_ratFunc _ hδ hDδ) h

end GrothendieckKatz
