import Gln.ForMathlib.Lattices.LatticeLemmas

noncomputable section

open TensorProduct Module Matrix

namespace FontaineMazurTheory.Local.Periods.Range

section

variable {k B V : Type} [Field k] [Field B] [Algebra k B] [AddCommGroup V] [Module k V]

theorem exists_contraction (d : B ⊗[k] V) : ∃ κ : Dual k V →ₗ[k] B, FiniteDimensional k (LinearMap.range κ) ∧
    (∀ ψ : B →ₗ[k] k, ∃ v, ∀ φ, ψ (κ φ) = φ v) ∧ (∃ (n : ℕ) (φ : Fin n → Dual k V) (v : Fin n → V), d = ∑ i, κ (φ i) ⊗ₜ v i) ∧
    ∀ (α : B →ₐ[k] B) (r : V →ₗ[k] V), TensorProduct.map α.toLinearMap r d = d → ∀ φ, α (κ (φ ∘ₗ r)) = κ φ := by
  obtain ⟨S, hS⟩ := exists_finset d
  let κ : Dual k V →ₗ[k] B := ∑ p ∈ S, (Dual.eval k V p.2).smulRight p.1
  have hκ φ : κ φ = ∑ p ∈ S, φ p.2 • p.1 := by simp [κ]
  refine ⟨κ, ?_, fun ψ => ⟨∑ p ∈ S, ψ p.1 • p.2, fun φ => by simp [hκ, mul_comm]⟩, ?_, fun α r h φ => ?_⟩
  · have := FiniteDimensional.span_of_finite k (S.finite_toSet.image Prod.fst)
    refine Submodule.finiteDimensional_of_le (S₂ := .span k (Prod.fst '' (S : Set (B × V)))) ?_
    rintro _ ⟨φ, rfl⟩
    exact hκ φ ▸ Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, rfl⟩)
  · let b := Basis.ofVectorSpace k V
    let f := (b.baseChange B).repr d
    refine ⟨_, fun i => b.coord (f.support.equivFin.symm i), fun i => b (f.support.equivFin.symm i), ?_⟩
    rw [f.support.equivFin.symm.sum_comp fun i => κ (b.coord i) ⊗ₜ[k] b i,
      Finset.sum_coe_sort f.support fun i => κ (b.coord i) ⊗ₜ[k] b i]
    refine ((b.baseChange B).linearCombination_repr d).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    simp [hκ, hS, smul_tmul', sum_tmul]
  · simpa [hκ, hS] using congrArg (Dual.baseChange B φ) h

theorem exists_coordinate {S : Set (B ⊗[k] V)} (span : Submodule.span B S = ⊤) {n : ℕ} {a : Fin n → B} {v : Fin n → V}
    (mem : ∑ i, a i ⊗ₜ v i ∈ S) (ne : ∑ i, a i ⊗ₜ[k] v i ≠ 0) : ∃ D : V →ₗ[k] B, ∑ i, a i * D (v i) = 1 ∧
    ∀ (α : B →ₐ[k] B) (r : V →ₗ[k] V), (∀ z ∈ S, TensorProduct.map α.toLinearMap r z = z) → ∀ x, α (D x) = D (r x) := by
  classical
  have li : LinearIndepOn B id {∑ i, a i ⊗ₜ[k] v i} := .singleton ne
  have sub := Set.singleton_subset_iff.2 mem
  let b := Basis.extendLe li sub span.ge
  obtain ⟨j, hj⟩ := Basis.subset_extendLe li sub span.ge rfl
  have hb i : b i ∈ S := Basis.extendLe_subset li sub span.ge ⟨i, rfl⟩
  replace hj : b j = _ := hj
  clear_value b
  refine ⟨(b.coord j).restrictScalars k ∘ₗ TensorProduct.mk k B V 1, ?_, fun α r h x => ?_⟩
  · have := congrArg (b.coord j) hj.symm
    simp only [map_sum, tmul_eq_smul_one_tmul (a _), LinearMap.map_smul] at this
    simpa using this
  have semi (c : B) z : TensorProduct.map α.toLinearMap r (c • z) = α c • TensorProduct.map α.toLinearMap r z := by
    induction z <;> simp [*, smul_tmul']
  have key z : α (b.coord j z) = b.coord j (TensorProduct.map α.toLinearMap r z) := by
    induction b.mem_span z using Submodule.span_induction with
    | mem z hz => obtain ⟨i, rfl⟩ := hz; simp [h _ (hb i), Finsupp.single_apply]
    | zero => simp
    | add y z _ _ hy hz => simp only [map_add, hy, hz]
    | smul c z _ hz => simp only [semi, LinearMap.map_smul, smul_eq_mul, map_mul, hz]
  simpa using key (1 ⊗ₜ x)

theorem isUnit_of_sum_eq_one {R : Type} [CommRing R] {f : R →+* B} (inj : Function.Injective f) {t : R} {w n : ℕ}
    {a : Fin n → R} {b : Fin n → B} (ha : ∀ i, t ^ (w + 1) ∣ a i) (hb : ∀ i, ∃ y, f y = f t ^ w * b i)
    (h : ∑ i, f (a i) * b i = 1) : IsUnit t := by
  choose x hx using ha
  choose y hy using hb
  refine isUnit_of_dvd_one ⟨∑ i, x i * y i, inj ?_⟩
  rw [map_one, ← h, Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [hx, map_mul, map_pow, hy]; ring

end

variable {ℓ r : ℕ} [Fact ℓ.Prime] {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
  [T2Space A] {ρ : A →* GL (Fin r) (PadicAlgCl ℓ)}

theorem exists_projection (hρ : Continuous ρ) {n : ℕ} (v : Fin n → Fin r → PadicAlgCl ℓ) :
    ∃ P : End ℚ_[ℓ] (Fin r → PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] (LinearMap.range P) ∧ (∀ i, P (v i) = v i) ∧
      ∀ σ x, P ((ρ σ).val *ᵥ x) = (ρ σ).val *ᵥ P x := by
  obtain ⟨E, _, entry, mem⟩ : ∃ E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] E ∧
      (∀ σ i j, (ρ σ).val i j ∈ E) ∧ ∀ i j, v i j ∈ E := by
    obtain ⟨L, _, mem⟩ := LatticeLemmas.LatticeOfBounded.exists_finite_field ρ (Units.continuous_val.comp hρ)
    have := IntermediateField.finiteDimensional_adjoin (K := ℚ_[ℓ]) (S := Set.range v.uncurry)
      fun x _ => Algebra.IsIntegral.isIntegral x
    exact ⟨L ⊔ .adjoin ℚ_[ℓ] (Set.range v.uncurry), inferInstance, fun σ i j => le_sup_left (a := L) (mem σ i j),
      fun i j => le_sup_right (a := L) (IntermediateField.subset_adjoin _ _ ⟨(i, j), rfl⟩)⟩
  obtain ⟨p, one⟩ := Projective.exists_dual_eq_one E (one_ne_zero (α := PadicAlgCl ℓ))
  have mul {c} (h : c ∈ E) x : (p (c * x) : PadicAlgCl ℓ) = c * p x := congrArg Subtype.val (p.map_smul ⟨c, h⟩ x)
  refine ⟨E.val.toLinearMap.compLeft _ ∘ₗ (p.restrictScalars ℚ_[ℓ]).compLeft _,
    Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range ..),
    fun i => funext fun j => by simpa [one] using mul (mem i j) 1, fun σ x => funext fun i => ?_⟩
  simp [mulVec, dotProduct, mul (entry ..)]

theorem continuous_coefficient (hρ : Continuous ρ) (φ : Dual ℚ_[ℓ] (Fin r → PadicAlgCl ℓ)) (v) :
    Continuous fun σ => φ ((ρ σ).val *ᵥ v) := by
  obtain ⟨P, _, fix, comm⟩ := exists_projection hρ fun _ : Fin 1 => v
  have : Continuous fun σ => (⟨(ρ σ).val *ᵥ v, _, (comm σ v).trans (by rw [fix 0])⟩ : LinearMap.range P) :=
    ((Units.continuous_val.comp hρ).matrix_mulVec continuous_const).subtype_mk _
  exact (φ ∘ₗ (LinearMap.range P).subtype).continuous_of_finiteDimensional.comp this

theorem continuous_extend_zero {X Y Z : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace Z] [Zero Z] {i : X → Y} (hi : Topology.IsOpenEmbedding i) {f : X → Z} (hf : Continuous f) :
    Continuous (Function.extend i f 0) := continuous_iff_continuousAt.2 fun y => by
  by_cases h : y ∈ Set.range i
  · obtain ⟨x, rfl⟩ := h
    rw [← hi.continuousAt_iff, Function.extend_comp hi.injective]
    exact hf.continuousAt
  · exact Filter.EventuallyEq.continuousAt (y := 0) <|
      ((isCompact_range hi.continuous).isClosed.isOpen_compl.eventually_mem h).mono fun y => Function.extend_apply' _ _ _

end FontaineMazurTheory.Local.Periods.Range
