import Mathlib

set_option autoImplicit false

noncomputable section

open MvPolynomial TensorProduct KaehlerDifferential

namespace MainClauses.ArithmeticGeometry.Hodge.Conormal

theorem nakayama {P Ω M : Type} [CommRing P] [Field Ω] [Algebra P Ω] [AddCommGroup M] [Module P M] [Module.Finite P M]
    (h : ∀ (l : M →ₗ[P] Ω) (m : M), l m = 0) : ∃ w : P, algebraMap P Ω w ≠ 0 ∧ ∀ m : M, w • m = 0 := by
  by_contra hc
  let p : PrimeSpectrum P := ⟨RingHom.ker (algebraMap P Ω), RingHom.ker_isPrime _⟩
  have hp : p.asIdeal.IsPrime := p.isPrime
  have h1 : p ∈ Module.support P M := by
    rw [Module.mem_support_iff_of_finite]
    intro w hw
    by_contra hw'
    exact hc ⟨w, hw', Module.mem_annihilator.mp hw⟩
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct] at h1
  let e : p.asIdeal.ResidueField →ₐ[P] Ω := Ideal.ResidueField.liftₐ p.asIdeal (Algebra.ofId P Ω) (fun _ ha => ha)
    (fun a ha => by
      have : algebraMap P Ω a ≠ 0 := ha
      exact this.isUnit)
  have h2 : ∀ m : M, ((1 : p.asIdeal.ResidueField) ⊗ₜ[P] m) = 0 := by
    intro m
    rw [← Module.forall_dual_apply_eq_zero_iff p.asIdeal.ResidueField]
    intro φ
    have h3 : e (φ ((1 : p.asIdeal.ResidueField) ⊗ₜ[P] m)) = 0 :=
      h (e.toLinearMap ∘ₗ LinearMap.restrictScalars P φ ∘ₗ TensorProduct.mk P p.asIdeal.ResidueField M 1) m
    exact (map_eq_zero e).mp h3
  have h4 : ∀ z : p.asIdeal.ResidueField ⊗[P] M, z = 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul a m =>
      have : a ⊗ₜ[P] m = a • ((1 : p.asIdeal.ResidueField) ⊗ₜ[P] m) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this, h2, smul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  obtain ⟨z, hz⟩ := exists_ne (0 : p.asIdeal.ResidueField ⊗[P] M)
  exact hz (h4 z)

theorem generates {P Ω ι : Type} [CommRing P] [IsNoetherianRing P] [Field Ω] [Algebra P Ω] [Fintype ι] (K : Ideal P)
    (hK : ∀ a ∈ K, algebraMap P Ω a = 0) (g : ι → P) (hg : ∀ j, g j ∈ K) (δ : P → ι → P)
    (hδ : ∀ G ∈ K, G - ∑ j, δ G j * g j ∈ K ^ 2) (T : Set P) (hT : ∀ F ∈ T, F ∈ K)
    (h : ∀ G ∈ K, (fun j => algebraMap P Ω (δ G j)) ∈ Submodule.span Ω ((fun G j => algebraMap P Ω (δ G j)) '' T)) :
    ∃ w : P, algebraMap P Ω w ≠ 0 ∧ ∀ G ∈ K, w * G ∈ Ideal.span T := by
  let J : Submodule P K := Submodule.comap K.subtype (Ideal.span T)
  obtain ⟨w, hw, hw'⟩ := nakayama (P := P) (Ω := Ω) (M := K ⧸ J) (by
    intro l m
    let μ : K →ₗ[P] Ω := l ∘ₗ J.mkQ
    have h2 : ∀ a (ha : a ∈ K * K), μ ⟨a, Ideal.mul_le_left ha⟩ = 0 := by
      intro a ha
      induction ha using Submodule.mul_induction_on' with
      | mem_mul_mem a ha b hb =>
        change μ (a • ⟨b, hb⟩) = 0
        rw [map_smul, Algebra.smul_def, hK a ha, zero_mul]
      | add a ha b hb h1 h2 =>
        change μ (⟨a, Ideal.mul_le_left ha⟩ + ⟨b, Ideal.mul_le_left hb⟩) = 0
        rw [map_add, h1, h2, add_zero]
    let φ : (ι → Ω) →ₗ[Ω] Ω := Fintype.linearCombination Ω (fun j => μ ⟨g j, hg j⟩)
    have h3 : ∀ G (hG : G ∈ K), φ (fun j => algebraMap P Ω (δ G j)) = μ ⟨G, hG⟩ := by
      intro G hG
      have h4 := h2 _ (by rw [← pow_two]; exact hδ G hG)
      have h5 : μ (⟨G, hG⟩ - ∑ j, δ G j • ⟨g j, hg j⟩) = 0 := by
        rw [← h4]
        congr 1
        ext
        simp
      rw [map_sub, map_sum, sub_eq_zero] at h5
      rw [h5, Fintype.linearCombination_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, Algebra.smul_def]
    have h6 : Submodule.span Ω ((fun G j => algebraMap P Ω (δ G j)) '' T) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨F, hF, rfl⟩
      change φ _ = 0
      rw [h3 F (hT F hF)]
      have : J.mkQ ⟨F, hT F hF⟩ = 0 := (Submodule.Quotient.mk_eq_zero J).mpr (Ideal.subset_span hF)
      change l (J.mkQ _) = 0
      rw [this, map_zero]
    obtain ⟨⟨G, hG⟩, rfl⟩ := J.mkQ_surjective m
    exact (h3 G hG).symm.trans (h6 (h G hG)))
  refine ⟨w, hw, fun G hG => ?_⟩
  have h7 := hw' (J.mkQ ⟨G, hG⟩)
  rw [← map_smul] at h7
  exact (Submodule.Quotient.mk_eq_zero J).mp h7

section

variable {k A ι : Type} [CommRing k] [CommRing A] [Algebra k A] [Fintype ι]

theorem sum_pderiv_mul_X {M : Type} [AddCommGroup M] [Module A M] (f : MvPolynomial ι k →ₐ[k] A) (c : ι → M) (p : MvPolynomial ι k) (i : ι) :
    ∑ j, f (pderiv j (p * X i)) • c j = f p • c i + f (X i) • ∑ j, f (pderiv j p) • c j := by
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [pderiv_X_of_ne hj.symm]
    simp
  · simp

theorem chain {M : Type} [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] (D : Derivation k A M) (u : ι → A)
    (F : MvPolynomial ι k) : D (aeval u F) = ∑ j, aeval u (pderiv j F) • D (u j) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp => rw [sum_pderiv_mul_X, map_mul, Derivation.leibniz, hp, aeval_X]

theorem split [Algebra.FormallySmooth k A] (f : MvPolynomial ι k →ₐ[k] A) (hf : Function.Surjective f) :
    ∃ g : ι → MvPolynomial ι k, (∀ j, g j ∈ RingHom.ker f.toRingHom) ∧
      ∀ G ∈ RingHom.ker f.toRingHom, G - ∑ j, pderiv j G * g j ∈ RingHom.ker f.toRingHom ^ 2 := by
  obtain ⟨s, hs⟩ := (Algebra.FormallySmooth.iff_split_surjection f hf).mp inferInstance
  choose y hy using fun j => Ideal.Quotient.mk_surjective (s (f (X j)))
  have hg : ∀ j, X j - y j ∈ RingHom.ker f.toRingHom := by
    intro j
    have h1 : f.kerSquareLift (s (f (X j))) = f (X j) := AlgHom.congr_fun hs (f (X j))
    rw [← hy j] at h1
    have h2 : f (y j) = f (X j) := h1
    change f (X j - y j) = 0
    rw [map_sub, h2, sub_self]
  have key : ∀ F, s (f F) = Ideal.Quotient.mk (RingHom.ker f.toRingHom ^ 2) (F - ∑ j, pderiv j F * (X j - y j)) := by
    intro F
    induction F using MvPolynomial.induction_on with
    | C a =>
      simp only [pderiv_C, zero_mul, Finset.sum_const_zero, sub_zero]
      exact (congrArg s (f.commutes a)).trans (s.commutes a)
    | add p q hp hq =>
      rw [map_add, map_add, hp, hq, ← map_add]
      congr 1
      simp only [map_add, add_mul, Finset.sum_add_distrib]
      ring
    | mul_X p i hp =>
      have h3 := sum_pderiv_mul_X (AlgHom.id k (MvPolynomial ι k)) (fun j => X j - y j) p i
      simp only [AlgHom.id_apply, smul_eq_mul] at h3
      rw [map_mul, map_mul, hp, ← hy i, ← map_mul, h3, Ideal.Quotient.eq]
      have h4 : (∑ j, pderiv j p * (X j - y j)) * (X i - y i) ∈ RingHom.ker f.toRingHom ^ 2 := by
        rw [pow_two]
        exact Ideal.mul_mem_mul (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hg j)) (hg i)
      convert h4 using 1
      ring
  refine ⟨fun j => X j - y j, hg, fun G hG => ?_⟩
  have h5 : f G = 0 := hG
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← key, h5, map_zero]

end

section

variable {k A Ω : Type} [Field k] [CommRing A] [Algebra k A] [Field Ω] [Algebra k Ω] [Algebra A Ω] [IsScalarTower k A Ω]

omit [Algebra k Ω] [IsScalarTower k A Ω] in
theorem finrank_fibre (d : ℕ) (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d) (algebraMap k A)) :
    Module.finrank Ω (Ω ⊗[A] KaehlerDifferential k A) = d := by
  obtain ⟨s, hs, h⟩ := h
  obtain ⟨t, ht, ht0⟩ : ∃ t ∈ s, algebraMap A Ω t ≠ 0 := by
    by_contra hc
    have h1 : Ideal.span s ≤ RingHom.ker (algebraMap A Ω) := by
      rw [Ideal.span_le]
      intro t ht
      by_contra h2
      exact hc ⟨t, ht, h2⟩
    rw [hs] at h1
    exact RingHom.ker_ne_top (algebraMap A Ω) (top_le_iff.mp h1)
  have h2 := h t ht
  rw [← IsScalarTower.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap] at h2
  let B := Localization.Away t
  let e : B →+* Ω := IsLocalization.Away.lift t (g := algebraMap A Ω) ht0.isUnit
  let _ : Algebra B Ω := e.toAlgebra
  have : IsScalarTower A B Ω := IsScalarTower.of_algebraMap_eq fun a => (IsLocalization.Away.lift_eq t ht0.isUnit a).symm
  have : Nontrivial B := e.domain_nontrivial
  have : Algebra.IsStandardSmooth k B := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth d
  have : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization (Rₘ := B) (Submonoid.powers t)
  have h3 : Module.finrank B (KaehlerDifferential k B) = d :=
    Module.finrank_eq_of_rank_eq (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential d)
  rw [← (AlgebraTensorModule.cancelBaseChange A B Ω Ω (KaehlerDifferential k A)).finrank_eq,
    (AlgebraTensorModule.congr (LinearEquiv.refl Ω Ω) (tensorKaehlerEquivOfFormallyEtale k A B)).finrank_eq,
    Module.finrank_baseChange, h3]

theorem finrank_add {N : ℕ} (u : Fin N → A) (hu : Function.Surjective (aeval u : MvPolynomial (Fin N) k →ₐ[k] A)) :
    Module.finrank Ω (Submodule.span Ω ((fun (F : MvPolynomial (Fin N) k) j => algebraMap A Ω (aeval u (pderiv j F))) ''
      {F : MvPolynomial (Fin N) k | aeval u F = 0})) + Module.finrank Ω (Ω ⊗[A] KaehlerDifferential k A) = N := by
  classical
  let gr : MvPolynomial (Fin N) k → Fin N → Ω := fun F j => algebraMap A Ω (aeval u (pderiv j F))
  let β : (Fin N → Ω) →ₗ[Ω] Ω ⊗[A] KaehlerDifferential k A := Fintype.linearCombination Ω (fun j => (1 : Ω) ⊗ₜ[A] D k A (u j))
  have hβ : ∀ F, β (gr F) = (1 : Ω) ⊗ₜ[A] D k A (aeval u F) := by
    intro F
    rw [chain, Fintype.linearCombination_apply, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TensorProduct.tmul_smul]
    exact algebraMap_smul Ω _ _
  have hr : LinearMap.range β = ⊤ := by
    have h1 : ∀ ω : KaehlerDifferential k A, (1 : Ω) ⊗ₜ[A] ω ∈ LinearMap.range β := by
      intro ω
      have h2 : ω ∈ Submodule.span A (Set.range (D k A)) := by rw [span_range_derivation]; trivial
      induction h2 using Submodule.span_induction with
      | mem _ ha =>
        obtain ⟨a, rfl⟩ := ha
        obtain ⟨F, rfl⟩ := hu a
        exact ⟨gr F, hβ F⟩
      | zero => simp
      | add a b _ _ ha hb => rw [TensorProduct.tmul_add]; exact add_mem ha hb
      | smul a b _ hb =>
        rw [TensorProduct.tmul_smul, ← algebraMap_smul Ω]
        exact Submodule.smul_mem _ _ hb
    rw [eq_top_iff]
    rintro z -
    induction z using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul a m =>
      have : a ⊗ₜ[A] m = a • ((1 : Ω) ⊗ₜ[A] m) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (h1 m)
    | add a b ha hb => exact add_mem ha hb
  have hk : Submodule.span Ω (gr '' {F : MvPolynomial (Fin N) k | aeval u F = 0}) = LinearMap.ker β := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨F, hF, rfl⟩
      have hF' : aeval u F = 0 := hF
      change β _ = 0
      rw [hβ, hF', map_zero, TensorProduct.tmul_zero]
    · intro v hv
      rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
      intro φ hφ
      rw [Submodule.mem_dualAnnihilator] at hφ
      let δ : A → Ω := fun a => φ (gr (Function.surjInv hu a))
      have hδ : ∀ F, δ (aeval u F) = φ (gr F) := by
        intro F
        have h1 : aeval u (Function.surjInv hu (aeval u F) - F) = 0 := by
          rw [map_sub, Function.surjInv_eq hu, sub_self]
        have h2 := hφ _ (Submodule.subset_span ⟨_, h1, rfl⟩)
        have h3 : gr (Function.surjInv hu (aeval u F) - F) = gr (Function.surjInv hu (aeval u F)) - gr F := by
          ext j
          simp only [gr, map_sub, Pi.sub_apply]
        rw [h3, map_sub, sub_eq_zero] at h2
        exact h2
      let δ₁ : A →ₗ[k] Ω :=
        { toFun := δ
          map_add' := by
            intro a b
            obtain ⟨F, rfl⟩ := hu a
            obtain ⟨G, rfl⟩ := hu b
            rw [← map_add, hδ, hδ, hδ, ← map_add]
            congr 1
            ext j
            simp only [gr, map_add, Pi.add_apply]
          map_smul' := by
            intro c a
            obtain ⟨F, rfl⟩ := hu a
            rw [← map_smul, hδ, hδ, RingHom.id_apply, ← algebraMap_smul Ω c (φ _), ← map_smul]
            congr 1
            ext j
            simp only [gr, Pi.smul_apply]
            rw [Derivation.map_smul, map_smul, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, smul_eq_mul] }
      let δ₂ : Derivation k A Ω := Derivation.mk' δ₁ (by
        intro a b
        obtain ⟨F, rfl⟩ := hu a
        obtain ⟨G, rfl⟩ := hu b
        change δ _ = _ • δ _ + _ • δ _
        rw [← map_mul, hδ, hδ, hδ, ← algebraMap_smul Ω (aeval u F) (φ _), ← algebraMap_smul Ω (aeval u G) (φ _),
          ← map_smul, ← map_smul, ← map_add]
        congr 1
        ext j
        simp only [gr, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Pi.add_apply, Pi.smul_apply])
      have h4 : ∀ j, δ₂ (u j) = φ (Pi.single j 1) := by
        intro j
        have h5 := hδ (X j)
        rw [aeval_X] at h5
        refine h5.trans ?_
        congr 1
        ext i
        by_cases hi : i = j
        · subst hi
          simp [gr]
        · simp only [gr]
          rw [pderiv_X_of_ne (Ne.symm hi), Pi.single_eq_of_ne hi, map_zero, map_zero]
      have h6 : (δ₂.liftKaehlerDifferential.liftBaseChange Ω) ∘ₗ β = φ := by
        refine (Pi.basisFun Ω (Fin N)).ext fun j => ?_
        rw [Pi.basisFun_apply, LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul,
          LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D, h4]
      have hv' : β v = 0 := hv
      rw [← h6, LinearMap.comp_apply, hv', map_zero]
  have h7 := LinearMap.finrank_range_add_finrank_ker β
  rw [hr, finrank_top, ← hk, Module.finrank_fin_fun, add_comm] at h7
  exact h7

end

end MainClauses.ArithmeticGeometry.Hodge.Conormal
