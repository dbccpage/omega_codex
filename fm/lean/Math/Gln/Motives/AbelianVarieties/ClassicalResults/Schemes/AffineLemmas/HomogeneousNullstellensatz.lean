import Gln.Motives.AbelianVarieties.ClassicalResults.Schemes.AffineLemmas.CramerRule
import Mathlib.RingTheory.Nullstellensatz

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open Matrix MvPolynomial

variable {R K σ ι κ : Type} [CommRing R] [Field K]

theorem exists_single_mem [Fintype κ] [DecidableEq κ] (φ : R →+* K) (U : Submodule R (κ → R))
    (h : ∀ q : κ → K, (∀ u ∈ U, (φ ∘ u) ⬝ᵥ q = 0) → q = 0) : ∃ f : R, φ f ≠ 0 ∧ ∀ k, Pi.single k f ∈ U := by
  obtain ⟨B, T, hdet, hT, hrow⟩ := exists_minor (fun u : U => u.1) φ
  have hall (j) : B j ∈ U := by
    by_cases hj : j ∈ T
    · obtain ⟨u, hu⟩ := hT j hj
      exact hu ▸ u.2
    · have h0 := h (φ ∘ fun l => B.adjugate l j) fun u hu => hrow _ (fun k hk => by
        rw [row_dot_adjugate, if_neg]
        rintro rfl
        exact hj hk) ⟨u, hu⟩
      have h1 := row_dot_adjugate B φ j j
      rw [h0, dotProduct_zero, if_pos rfl] at h1
      exact absurd h1.symm hdet
  refine ⟨B.det, hdet, fun k => ?_⟩
  have : Pi.single k B.det = ∑ j, B.adjugate k j • B j := by
    ext l
    have := congrArg (fun A => A k l) B.adjugate_mul
    simp only [mul_apply, Matrix.smul_apply, one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
    simp [Finset.sum_apply, this, Pi.single_apply, eq_comm]
  rw [this]
  exact U.sum_mem fun j _ => U.smul_mem _ (hall j)

theorem exists_pow_mem {A : Type} [CommRing A] [Fintype σ] (I : Ideal A) (x : σ → A) (h : ∀ i, x i ∈ I.radical) :
    ∃ m : ℕ, ∀ i, x i ^ m ∈ I := by
  choose m hm using h
  exact ⟨Finset.univ.sup m, fun i => I.pow_mem_of_pow_mem (hm i) (Finset.le_sup (Finset.mem_univ i))⟩

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem homogeneousComponent_mul_form (x : MvPolynomial σ R) {F : MvPolynomial σ R} {e : ℕ} (h : F.IsHomogeneous e) (m : ℕ) :
    homogeneousComponent m (x * F) = if e ≤ m then homogeneousComponent (m - e) x * F else 0 := by
  rw [← decomposition.decompose'_apply, ← decomposition.decompose'_apply]
  exact DirectSum.coe_decompose_mul_of_right_mem (homogeneousSubmodule σ R) m h

theorem linear_eq_zero_of_mem_map (φ : R →+* K) (I : Ideal (MvPolynomial σ R)) (l : MvPolynomial σ K →ₗ[K] K)
    (h : ∀ G ∈ I, l (map φ G) = 0) (H : MvPolynomial σ K) (hH : H ∈ I.map (map φ)) : l H = 0 := by
  suffices ∀ x, l (x * H) = 0 by simpa using this 1
  refine Submodule.span_induction (p := fun H _ => ∀ x, l (x * H) = 0) ?_ (fun x => by simp)
    (fun a b _ _ ha hb x => by rw [mul_add, map_add, ha, hb, add_zero])
    (fun c a _ ha x => by rw [smul_eq_mul, ← mul_assoc, ha]) hH
  rintro _ ⟨G, hG, rfl⟩ x
  induction x using MvPolynomial.induction_on' with
  | monomial d c =>
    have : monomial d c * map φ G = c • map φ (monomial d 1 * G) := by
      rw [map_mul, map_monomial, map_one, ← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
    rw [this, map_smul, h _ (I.mul_mem_left _ hG), smul_zero]
  | add a b ha hb => rw [add_mul, map_add, ha, hb, add_zero]

theorem null_near [IsAlgClosed K] [Fintype σ] (φ : R →+* K) (F : ι → MvPolynomial σ R)
    (hF : ∀ a, ∃ e, (F a).IsHomogeneous e) (h0 : ∀ p : σ → K, p ≠ 0 → ∃ a, eval₂ φ p (F a) ≠ 0) :
    ∃ (f : R) (m : ℕ), φ f ≠ 0 ∧ ∀ i, C f * X i ^ m ∈ Ideal.span (Set.range F) := by
  classical
  set I := Ideal.span (Set.range F) with hI
  obtain ⟨m, hm⟩ := exists_pow_mem (I.map (map φ)) X fun i => by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    intro p hp
    have : p = 0 := by
      by_contra hp0
      obtain ⟨a, ha⟩ := h0 p hp0
      have := hp _ (Ideal.mem_map_of_mem (map φ) (Ideal.subset_span ⟨a, rfl⟩ : F a ∈ I))
      rw [aeval_eq_eval, eval_map] at this
      exact ha this
    simp [this]
  set N := Fintype.card σ * m + 1 with hN
  let s : Finset (σ →₀ ℕ) := Finset.finsuppAntidiag Finset.univ N
  have hs (d : σ →₀ ℕ) : d ∈ s ↔ d.degree = N := by
    simp [s, Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  have hmon (d : σ →₀ ℕ) (hd : d ∈ s) : monomial d (1 : K) ∈ I.map (map φ) := by
    obtain ⟨i, hi⟩ : ∃ i, m ≤ d i := by
      by_contra! H
      have h1 := Finset.sum_le_card_nsmul Finset.univ d m fun i _ => (H i).le
      have h2 := (hs d).1 hd
      rw [Finsupp.degree_eq_sum] at h2
      rw [h2, Finset.card_univ, smul_eq_mul] at h1
      omega
    have : monomial d (1 : K) = monomial (d - Finsupp.single i m) 1 * X i ^ m := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hi)]
    rw [this]
    exact Ideal.mul_mem_left _ _ (hm i)
  let L : MvPolynomial σ R →ₗ[R] (s → R) := LinearMap.pi fun d => lcoeff R d.1
  obtain ⟨f, hf, hU⟩ := exists_single_mem φ ((I.restrictScalars R).map L) fun q hq => funext fun d => by
    have := linear_eq_zero_of_mem_map φ I (∑ k : s, q k • lcoeff K k.1) (fun G hG => by
      have := hq _ ⟨G, hG, rfl⟩
      rw [dotProduct_comm] at this
      simpa [L, dotProduct, coeff_map, LinearMap.sum_apply] using this) _ (hmon d.1 d.2)
    rw [LinearMap.sum_apply, Finset.sum_eq_single d] at this
    · simpa using this
    · intro k _ hk
      have : d.1 ≠ k.1 := fun e => hk (Subtype.ext e).symm
      simp [coeff_monomial, this]
    · simp
  refine ⟨f, N, hf, fun i => ?_⟩
  have hi : Finsupp.single i N ∈ s := (hs _).2 (by simp)
  obtain ⟨G, hG, hGL⟩ := hU ⟨_, hi⟩
  have : C f * X i ^ N = homogeneousComponent N G := by
    ext d
    rw [coeff_homogeneousComponent, C_mul_X_pow_eq_monomial, coeff_monomial]
    by_cases hd : d.degree = N
    · have := congrFun hGL ⟨d, (hs d).2 hd⟩
      rw [Pi.single_apply] at this
      rw [if_pos hd, show G.coeff d = _ from this]
      simp only [Subtype.mk.injEq, eq_comm]
    · rw [if_neg hd, if_neg]
      rintro rfl
      exact hd ((hs _).1 hi)
  rw [this]
  obtain ⟨c, rfl⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.1 (hG : G ∈ Ideal.span (Set.range F))
  rw [Finsupp.sum, map_sum]
  refine I.sum_mem fun a _ => ?_
  obtain ⟨e, he⟩ := hF a
  rw [homogeneousComponent_mul_form _ he]
  split_ifs
  exacts [I.mul_mem_left _ (Ideal.subset_span ⟨a, rfl⟩), I.zero_mem]

theorem null_all [Fintype σ] (F : ι → MvPolynomial σ R)
    (h0 : ∀ (K : Type) [Field K] (φ : R →+* K) (p : σ → K), p ≠ 0 → ∃ a, eval₂ φ p (F a) ≠ 0) :
    ∃ m : ℕ, ∀ i, X i ^ m ∈ Ideal.span (Set.range F) := by
  refine exists_pow_mem _ X fun i => ?_
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro P ⟨hP, hp⟩
  by_contra hi
  let ψ := algebraMap (MvPolynomial σ R) P.ResidueField
  have hψ (x) : ψ x = 0 ↔ x ∈ P := Ideal.algebraMap_residueField_eq_zero
  obtain ⟨a, ha⟩ := h0 P.ResidueField (ψ.comp C) (ψ ∘ X) fun e => hi ((hψ _).1 (congrFun e i))
  rw [← eval₂_comp_left, eval₂_eta] at ha
  exact ha ((hψ _).2 (hP (Ideal.subset_span ⟨a, rfl⟩)))

theorem null_coeff (F : ι → MvPolynomial σ R) (e : ι → ℕ) (H : MvPolynomial σ R) (m : ℕ)
    (hF : ∀ a, (F a).IsHomogeneous (e a)) (hH : H.IsHomogeneous m) (h : H ∈ Ideal.span (Set.range F)) :
    ∃ c : ι →₀ MvPolynomial σ R, (∀ a, (c a).IsHomogeneous (m - e a) ∧ (m < e a → c a = 0)) ∧
      H = c.sum fun a x => x * F a := by
  obtain ⟨c, hc⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.1 h
  refine ⟨Finsupp.onFinset c.support (fun a => if e a ≤ m then homogeneousComponent (m - e a) (c a) else 0) fun a ha => ?_,
    fun a => ⟨?_, fun ha => ?_⟩, ?_⟩
  · rw [Finsupp.mem_support_iff]
    intro h0
    simp [h0] at ha
  · rw [Finsupp.onFinset_apply]
    split_ifs
    exacts [homogeneousComponent_isHomogeneous _ _, isHomogeneous_zero _ _ _]
  · rw [Finsupp.onFinset_apply, if_neg ha.not_ge]
  · rw [Finsupp.onFinset_sum _ fun a => zero_mul _, ← homogeneousComponent_eq_self hH, ← hc, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [homogeneousComponent_mul_form _ (hF a), ite_mul, zero_mul]

theorem lNull_of : HomogeneousNullstellensatzInFamily := ⟨null_near, null_all, null_coeff⟩

end AbelianMotives.ClassicalResults₂.Cv
