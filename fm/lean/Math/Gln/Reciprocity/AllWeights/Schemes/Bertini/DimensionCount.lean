import Mathlib

noncomputable section

open MvPolynomial

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {O B : Type} [CommRing O] [CommRing B] [Algebra O B] {N : ℕ} {u : Fin (N + 1) → B}

namespace BertiniDimensionCount

open scoped TensorProduct

theorem isIntegral_of_unramified {P B F Ω : Type} [CommRing P] [CommRing B] [Field F] [CommRing Ω]
    [Algebra P B] [Algebra P F] [Algebra F Ω] [Algebra P Ω] [IsScalarTower P F Ω]
    [Algebra.FormallyUnramified P B] [Algebra.FiniteType P B] (x : B →ₐ[P] Ω) (b : B) :
    IsIntegral F (x b) := by
  have : Module.Finite F (F ⊗[P] B) := Algebra.FormallyUnramified.finite_of_free _ _
  have h : IsIntegral F ((1 : F) ⊗ₜ[P] b) := Algebra.IsIntegral.isIntegral _
  have h2 := h.map (Algebra.TensorProduct.lift (Algebra.ofId F Ω) x fun _ _ => Commute.all _ _)
  simpa using h2

theorem not_algebraicIndependent {K F Ω : Type} [Field K] [Field F] [Field Ω] [Algebra K Ω] [Algebra F Ω]
    {n m : ℕ} (y : Fin n → Ω)
    (hF : ∀ a : F, IsAlgebraic (Algebra.adjoin K (Set.range y)) (algebraMap F Ω a))
    (t : Fin m → Ω) (v : Option (Fin n) → Fin m → F) (hv : LinearIndependent F v)
    (hvt : ∀ j, ∑ l, v j l • t l = 0) : ¬ AlgebraicIndependent K t := by
  intro ht
  let φ : (Fin m → F) →ₗ[F] Ω := Fintype.linearCombination F t
  have hker : Submodule.span F (Set.range v) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simpa [φ, Fintype.linearCombination_apply] using hvt j
  have h1 : n + 1 ≤ Module.finrank F (LinearMap.ker φ) := by
    have := Submodule.finrank_mono hker
    rwa [finrank_span_eq_card hv, Fintype.card_option, Fintype.card_fin] at this
  have h2 := φ.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at h2
  let b := Module.finBasis F (LinearMap.range φ)
  let s : Fin (Module.finrank F (LinearMap.range φ)) → Ω := fun k => b k
  let M := AlgebraicIndependent.matroid K Ω
  let S : Set Ω := Set.range y ∪ Set.range s
  have hsub : Set.range t ⊆ M.closure S := by
    have hF' : ∀ a : F, algebraMap F Ω a ∈ M.closure S := fun a =>
      M.closure_subset_closure Set.subset_union_left (by
        rw [AlgebraicIndependent.matroid_closure_eq]; exact hF a)
    have hs : ∀ k, s k ∈ M.closure S := fun k =>
      M.subset_closure S (Set.subset_univ _) (Or.inr ⟨k, rfl⟩)
    rw [AlgebraicIndependent.matroid_closure_eq] at hF' hs ⊢
    rintro _ ⟨l, rfl⟩
    have hl : t l ∈ LinearMap.range φ := by
      rw [Fintype.range_linearCombination]; exact Submodule.subset_span ⟨l, rfl⟩
    have e := congrArg Subtype.val (b.sum_repr ⟨t l, hl⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at e
    rw [← e]
    refine Subalgebra.sum_mem _ fun k _ => ?_
    rw [Algebra.smul_def]
    exact Subalgebra.mul_mem _ (hF' _) (hs k)
  have hind : M.Indep (Set.range t) := ht.to_subtype_range
  have h3 := hind.encard_le_eRk_of_subset hsub
  rw [M.eRk_closure_eq] at h3
  have hr : ∀ {k : ℕ} (f : Fin k → Ω), (Set.range f).encard ≤ k := fun f => by
    rw [← Set.image_univ]
    exact (Set.encard_image_le _ _).trans (by simp)
  have h4 : (Set.range t).encard = m := by
    rw [← Set.image_univ, ht.injective.encard_image]; simp
  have h5 : (m : ℕ∞) ≤ n + (Module.finrank F (LinearMap.range φ) : ℕ) := by
    rw [← h4]
    exact h3.trans ((M.eRk_le_encard _).trans
      ((Set.encard_union_le _ _).trans (add_le_add (hr y) (hr s))))
  have h6 : m ≤ n + Module.finrank F (LinearMap.range φ) := by exact_mod_cast h5
  omega

theorem exists_derivations {n : ℕ} [Algebra.IsStandardSmoothOfRelativeDimension n O B] {i : Fin (N + 1)}
    (one : u i = 1)
    (span : Submodule.span B (Set.range fun l => KaehlerDifferential.D O B (u l)) = ⊤)
    {F : Type} [Field F] (x : B →+* F) :
    ∃ D : Fin n → Derivation O B B, LinearIndependent F
      (fun (j : Option (Fin n)) (l : Fin (N + 1)) => x (j.elim (u l) fun j => D j (u l))) := by
  have : Nontrivial B := x.domain_nontrivial
  have : Algebra.IsStandardSmooth O B := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  have hr : Module.finrank B (KaehlerDifferential O B) = n :=
    Module.finrank_eq_of_rank_eq (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n)
  let b := Module.finBasisOfFinrankEq B (KaehlerDifferential O B) hr
  refine ⟨fun j => (b.coord j).compDer (KaehlerDifferential.D O B), ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hl : ∀ l, c none * x (u l) + ∑ j, c (some j) * x (b.coord j (KaehlerDifferential.D O B (u l))) = 0 := by
    intro l
    have := congrFun hc l
    simpa [Fintype.sum_option] using this
  have h0 : c none = 0 := by simpa [one] using hl i
  have hall : ∀ w : KaehlerDifferential O B, ∑ j, c (some j) * x (b.coord j w) = 0 := by
    intro w
    have hw : w ∈ Submodule.span B (Set.range fun l => KaehlerDifferential.D O B (u l)) := span ▸ trivial
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨l, rfl⟩ := hw
      have := hl l
      rwa [h0, zero_mul, zero_add] at this
    | zero => simp
    | add w w' _ _ h h' => simp only [map_add, mul_add, Finset.sum_add_distrib, h, h', add_zero]
    | smul a w _ h =>
      simp only [map_smul, smul_eq_mul, map_mul, mul_left_comm _ (x a), ← Finset.mul_sum, h, mul_zero]
  rintro (_ | k)
  · exact h0
  · have := hall (b k)
    rw [Finset.sum_eq_single k] at this
    · simpa using this
    · intro j _ hj
      simp [Finsupp.single_eq_of_ne hj]
    · simp

theorem dependent {n : ℕ} [Algebra.IsStandardSmoothOfRelativeDimension n O B] {i : Fin (N + 1)}
    (one : u i = 1)
    (span : Submodule.span B (Set.range fun l => KaehlerDifferential.D O B (u l)) = ⊤)
    {K Ω : Type} [Field K] [Algebra O K] [Field Ω] [Algebra K Ω] (x : B →+* Ω) (t : Fin (N + 1) → Ω)
    (hx : x.comp (algebraMap O B) = (algebraMap K Ω).comp (algebraMap O K))
    (h0 : ∑ l, t l * x (u l) = 0) (h1 : ∀ D : Derivation O B B, ∑ l, t l * x (D (u l)) = 0) :
    ¬ AlgebraicIndependent K t := by
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial n O B
  let y : Fin n → Ω := fun j => x (g (X j))
  let F₀ := IntermediateField.adjoin K (Set.range y)
  have hmem : ∀ p, x (g p) ∈ F₀ := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      have : x (g (C a)) = algebraMap K Ω (algebraMap O K a) := by
        rw [← MvPolynomial.algebraMap_eq, g.commutes]; exact RingHom.congr_fun hx a
      rw [this]; exact F₀.algebraMap_mem _
    | add p q hp hq => rw [map_add, map_add]; exact F₀.add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul, map_mul]; exact F₀.mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)
  have hint : ∀ b, IsIntegral F₀ (x b) := by
    letI : Algebra (MvPolynomial (Fin n) O) B := g.toRingHom.toAlgebra
    letI : Algebra (MvPolynomial (Fin n) O) Ω := (x.comp g.toRingHom).toAlgebra
    letI : Algebra (MvPolynomial (Fin n) O) F₀ := ((x.comp g.toRingHom).codRestrict F₀ hmem).toAlgebra
    haveI : IsScalarTower (MvPolynomial (Fin n) O) F₀ Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : Algebra.Etale (MvPolynomial (Fin n) O) B := hg
    intro b
    exact isIntegral_of_unramified (P := MvPolynomial (Fin n) O) { x with commutes' := fun _ => rfl } b
  let F := algebraicClosure F₀ Ω
  let x' : B →+* F := x.codRestrict F fun b => mem_algebraicClosure_iff'.2 (hint b)
  obtain ⟨D, hD⟩ := exists_derivations (n := n) one span x'
  refine not_algebraicIndependent y (F := F) (fun a => ?_) t _ hD ?_
  · exact IntermediateField.isAlgebraic_adjoin_iff.1 (mem_algebraicClosure_iff.1 a.2)
  · rintro (_ | j)
    · rw [← h0]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    · rw [← h1 (D j)]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end BertiniDimensionCount

theorem exists_relation {n : ℕ} [Algebra.IsStandardSmoothOfRelativeDimension n O B] {i : Fin (N + 1)} (one : u i = 1)
    (span : Submodule.span B (Set.range fun l => KaehlerDifferential.D O B (u l)) = ⊤) (K : Type) [Field K] [Algebra O K] :
    ∃ Δ : MvPolynomial (Fin (N + 1)) K, Δ ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] (κ : K →+* Ω) (x : B →+* Ω) (t : Fin (N + 1) → Ω),
      x.comp (algebraMap O B) = κ.comp (algebraMap O K) → ∑ l, t l * x (u l) = 0 →
      (∀ D : Derivation O B B, ∑ l, t l * x (D (u l)) = 0) → Δ.eval₂ κ t = 0 := by
  let R := MvPolynomial (Fin (N + 1)) (TensorProduct O K B)
  let κ₀ : K →+* R := C.comp (Algebra.TensorProduct.includeLeftRingHom)
  let x₀ : B →+* R := C.comp (Algebra.TensorProduct.includeRight (R := O) (A := K) (B := B)).toRingHom
  let e : MvPolynomial (Fin (N + 1)) K →+* R := eval₂Hom κ₀ X
  let I : Ideal R := Ideal.span (insert (∑ l, X l * x₀ (u l))
    (Set.range fun D : Derivation O B B => ∑ l, X l * x₀ (D (u l))))
  have he : ∀ {Ω : Type} [Field Ω] (ψ : R →+* Ω) (Δ : MvPolynomial (Fin (N + 1)) K),
      ψ (e Δ) = Δ.eval₂ (ψ.comp κ₀) fun l => ψ (X l) := fun ψ Δ => eval₂_comp_left ψ κ₀ X Δ
  by_cases h : ∃ Δ, Δ ≠ 0 ∧ e Δ ∈ I
  · obtain ⟨Δ, hΔ, hI⟩ := h
    refine ⟨Δ, hΔ, fun Ω _ κ x t hx h0 h1 => ?_⟩
    letI : Algebra O Ω := (κ.comp (algebraMap O K)).toAlgebra
    let κ' : K →ₐ[O] Ω := { κ with commutes' := fun _ => rfl }
    let x' : B →ₐ[O] Ω := { x with commutes' := fun a => RingHom.congr_fun hx a }
    let ψ : R →+* Ω := eval₂Hom (Algebra.TensorProduct.lift κ' x' fun _ _ => Commute.all _ _).toRingHom t
    have hX : ∀ l, ψ (X l) = t l := fun l => eval₂Hom_X' _ _ _
    have hb : ∀ b, ψ (x₀ b) = x b := fun b => by
      refine (eval₂Hom_C _ _ _).trans ?_
      change Algebra.TensorProduct.lift κ' x' _ (TensorProduct.tmul O 1 b) = _
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl
    have hκ : ψ.comp κ₀ = κ := RingHom.ext fun a => by
      refine (eval₂Hom_C _ _ _).trans ?_
      change Algebra.TensorProduct.lift κ' x' _ (TensorProduct.tmul O a 1) = _
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl
    have hker : I ≤ RingHom.ker ψ := by
      refine Ideal.span_le.2 ?_
      rintro _ (rfl | ⟨D, rfl⟩)
      · change ψ _ = 0
        simp only [map_sum, map_mul, hX, hb, h0]
      · change ψ _ = 0
        simp only [map_sum, map_mul, hX, hb, h1]
    have h2 : ψ (e Δ) = 0 := hker hI
    rw [he, hκ] at h2
    simpa only [hX] using h2
  · exfalso
    obtain ⟨p, hp, hIp, hd⟩ := I.exists_le_prime_disjoint
      ((nonZeroDivisors (MvPolynomial (Fin (N + 1)) K)).map e) (by
        rw [Set.disjoint_left]
        rintro _ hI ⟨Δ, hΔ, rfl⟩
        exact h ⟨Δ, nonZeroDivisors.ne_zero hΔ, hI⟩)
    let ψ : R →+* p.ResidueField := algebraMap R p.ResidueField
    have hψ : ∀ r, ψ r = 0 ↔ r ∈ p := fun r => Ideal.algebraMap_residueField_eq_zero
    refine @BertiniDimensionCount.dependent O B _ _ _ N u n _ i one span K p.ResidueField _ _ _
      (ψ.comp κ₀).toAlgebra (ψ.comp x₀) (fun l => ψ (X l)) ?_ ?_ ?_ ?_
    · ext a
      change ψ (C (TensorProduct.tmul O 1 (algebraMap O B a))) = ψ (C (TensorProduct.tmul O (algebraMap O K a) 1))
      rw [Algebra.algebraMap_eq_smul_one (A := B) a, Algebra.algebraMap_eq_smul_one (A := K) a,
        TensorProduct.smul_tmul]
    · have := (hψ _).2 (hIp (Ideal.subset_span (Set.mem_insert _ _)))
      simpa only [map_sum, map_mul, RingHom.comp_apply] using this
    · intro D
      have := (hψ _).2 (hIp (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨D, rfl⟩)))
      simpa only [map_sum, map_mul, RingHom.comp_apply] using this
    · letI := (ψ.comp κ₀).toAlgebra
      refine algebraicIndependent_iff.2 fun Δ hΔ => ?_
      by_contra hne
      have h3 : e Δ ∈ p := (hψ _).1 ((he ψ Δ).trans hΔ)
      exact Set.disjoint_left.1 hd h3 ⟨Δ, mem_nonZeroDivisors_of_ne_zero hne, rfl⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
