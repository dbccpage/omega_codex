import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Statements

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open MvPolynomial

theorem unramified_eq_zero_of_points {K B : Type} [Field K] [IsAlgClosed K] [CommRing B] [Algebra K B] [Module.Finite K B]
    [Algebra.FormallyUnramified K B] (x : B) (hx : ∀ χ : B →ₐ[K] K, χ x = 0) : x = 0 := by
  have := Algebra.FormallyEtale.of_formallyUnramified_of_field K B
  let e := Algebra.FormallyEtale.equivPiOfIsSepClosed K B
  refine e.injective (funext fun p => ?_)
  rw [map_zero]
  exact hx ((Pi.evalAlgHom K (fun _ => K) p).comp e.toAlgHom)

theorem exists_relation_of_le_sup {P M : Type} [CommRing P] [IsDomain P] [AddCommGroup M] [Module P M] [Module.Finite P M]
    (m : Ideal P) (hm : m ≠ ⊤) {d D : ℕ} (hd : d ≤ D) (a : Fin d → M)
    (ha : (⊤ : Submodule P M) ≤ Submodule.span P (Set.range a) ⊔ m • ⊤) (u : Fin (D + 1) → M) :
    ∃ Q : Fin (D + 1) → P, Q ≠ 0 ∧ ∑ i, Q i • u i = 0 := by
  classical
  obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup Module.Finite.fg_top le_rfl ha
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hm ((Ideal.eq_top_iff_one m).mpr (by simpa using hr))
  have hdep : ¬ LinearIndependent P fun i => r • u i := fun hi => by
    have h1 := linearIndependent_le_span_aux' _ hi (Set.range a) (by
      rintro _ ⟨i, rfl⟩
      exact hr' (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top))
    have h2 := Fintype.card_range_le a
    simp only [Fintype.card_fin] at h1 h2
    omega
  obtain ⟨Q, hQ, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  refine ⟨fun i => Q i * r, fun h => mul_ne_zero hi hr0 (congrFun h i), ?_⟩
  simpa only [mul_smul] using hQ

theorem lNakayama_of : LNakayama := by
  intro K A κ _ _ _ _ _ t h hfin hh het
  let : Algebra (MvPolynomial κ K) A := (aeval (R := K) t).toRingHom.toAlgebra
  have : IsScalarTower K (MvPolynomial κ K) A := .of_algebraMap_eq fun x => ((aeval (R := K) t).commutes x).symm
  have ht (k : κ) : algebraMap (MvPolynomial κ K) A (X k) = t k := aeval_X t k
  have hC (c : K) : algebraMap (MvPolynomial κ K) A (C c) = algebraMap K A c := aeval_C t c
  have : Module.Finite (MvPolynomial κ K) A := hfin
  set I := Ideal.span (Set.range t) with hI
  have htI (k : κ) : Ideal.Quotient.mk I (t k) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨k, rfl⟩)
  have hmap : (aeval (R := K) fun k => algebraMap A (Localization.Away h) (t k)).toRingHom =
      algebraMap (MvPolynomial κ K) (Localization.Away h) := by
    refine ringHom_ext (fun c => ?_) fun k => ?_
    · rw [IsScalarTower.algebraMap_apply (MvPolynomial κ K) A, hC, ← IsScalarTower.algebraMap_apply]
      exact aeval_C _ c
    · rw [IsScalarTower.algebraMap_apply (MvPolynomial κ K) A, ht]
      exact aeval_X _ k
  rw [hmap, RingHom.etale_algebraMap] at het
  have hu : IsUnit (Ideal.Quotient.mkₐ (MvPolynomial κ K) I h) := by
    rw [show Ideal.Quotient.mkₐ (MvPolynomial κ K) I h = Ideal.Quotient.mk I 1 from Ideal.Quotient.eq.mpr hh, map_one]
    exact isUnit_one
  have : Algebra.FormallyUnramified (MvPolynomial κ K) (A ⧸ I) :=
    .of_surjective (IsLocalization.Away.liftAlgHom (S := Localization.Away h) h hu) fun y => by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨algebraMap A _ y, IsLocalization.Away.lift_eq h hu y⟩
  have hB : Module.Finite K (A ⧸ I) ∧ Algebra.FormallyUnramified K (A ⧸ I) := by
    let : Algebra (MvPolynomial κ K) K := (constantCoeff : MvPolynomial κ K →+* K).toAlgebra
    have : IsScalarTower (MvPolynomial κ K) K (A ⧸ I) := .of_algebraMap_eq' (by
      refine ringHom_ext (fun c => ?_) fun k => ?_
      · change Ideal.Quotient.mk I (algebraMap (MvPolynomial κ K) A (C c)) = algebraMap K (A ⧸ I) (constantCoeff (C c))
        rw [hC, constantCoeff_C]
        rfl
      · change Ideal.Quotient.mk I (algebraMap (MvPolynomial κ K) A (X k)) = algebraMap K (A ⧸ I) (constantCoeff (X k))
        rw [ht, htI, constantCoeff_X, map_zero])
    exact ⟨.of_restrictScalars_finite (MvPolynomial κ K) _ _, .of_restrictScalars (MvPolynomial κ K) _ _⟩
  obtain ⟨_, _⟩ := hB
  let e : ((A ⧸ I) →ₐ[K] K) ≃ {χ : A →ₐ[K] K // ∀ k, χ (t k) = 0} :=
    { toFun := fun χ => ⟨χ.comp (Ideal.Quotient.mkₐ K I), fun k => (congrArg χ (htI k)).trans (map_zero χ)⟩
      invFun := fun χ => Ideal.Quotient.liftₐ I χ.1 fun a ha =>
        (Ideal.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact χ.2 k) : I ≤ RingHom.ker χ.1) ha
      left_inv := fun χ => Ideal.Quotient.algHom_ext K rfl
      right_inv := fun χ => rfl }
  refine ⟨.of_equiv _ e, fun u => ?_⟩
  have hd : Module.finrank K (A ⧸ I) ≤ Nat.card {χ : A →ₐ[K] K // ∀ k, χ (t k) = 0} := by
    let := Fintype.ofFinite ((A ⧸ I) →ₐ[K] K)
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, ← Module.finrank_fintype_fun_eq_card K]
    refine LinearMap.finrank_le_finrank_of_injective (f := LinearMap.pi fun χ : (A ⧸ I) →ₐ[K] K => χ.toLinearMap) ?_
    rw [injective_iff_map_eq_zero]
    exact fun x hx => unramified_eq_zero_of_points x fun χ => congrFun hx χ
  let b := Module.finBasis K (A ⧸ I)
  choose a ha using fun i => Ideal.Quotient.mk_surjective (b i)
  refine exists_relation_of_le_sup (RingHom.ker (constantCoeff : MvPolynomial κ K →+* K)) (RingHom.ker_ne_top _) hd a
    (fun x _ => ?_) u
  have h1 : x - ∑ i, b.repr (Ideal.Quotient.mk I x) i • a i ∈ I := by
    refine Ideal.Quotient.eq.mp ?_
    change _ = Ideal.Quotient.mkₐ K I _
    rw [map_sum]
    simp only [map_smul, Ideal.Quotient.mkₐ_eq_mk, ha, b.sum_repr]
  refine Submodule.mem_sup.mpr ⟨∑ i, b.repr (Ideal.Quotient.mk I x) i • a i, Submodule.sum_mem _ fun i _ =>
    Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), _, ?_, add_sub_cancel _ _⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
  rw [← hc]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [mul_comm, ← ht, ← Algebra.smul_def]
  exact Submodule.smul_mem_smul (constantCoeff_X K k) Submodule.mem_top

end AbelianMotives.ClassicalResults₂.Cv
