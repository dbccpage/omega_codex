import Gln.Results.Clauses.GaloisRepresentations.DeligneNewforms.Steps
import Gln.Results.Clauses.GaloisRepresentations.DeligneNewforms.IntegralityStep
import Gln.Results.Clauses.LFunctions.Varieties.EulerFactors
import Gln.Reciprocity.FontaineMazur.Automorphy.Weights.SignedWeights
import Gln.Reciprocity.FontaineMazur.Comparison.NonnegativeWeights.Weights
import Gln.Reciprocity.FontaineMazur.DeRham.Main
import Gln.Reciprocity.FontaineMazur.WeightMonodromy

set_option autoImplicit false

open NumberField Filter Topology Matrix TensorProduct

namespace MainClauses.ArithmeticGeometry.Deligne

theorem sum_tmul_eq_zero {Q K C : Type} [Field Q] [CharZero Q] [Field K] [Field C] [Algebra Q K] [Algebra K C] [Algebra Q C] [IsScalarTower Q K C]
    [IsAlgClosure Q K] {r : ℕ} (S : Finset (C × (Fin r → K))) (h : ∀ (γ : Gal(K/Q)) i, ∑ p ∈ S, p.1 * algebraMap K C (γ (p.2 i)) = 0) :
    ∑ p ∈ S, p.1 ⊗ₜ[Q] p.2 = 0 := by
  have := IsAlgClosure.isAlgClosed Q (K := K)
  have key (φ : K →ₗ[Q] Q) (i : Fin r) : ∑ p ∈ S, p.1 * algebraMap Q C (φ (p.2 i)) = 0 := by
    let T : Set K := (fun p : C × (Fin r → K) => p.2 i) '' S
    have : Finite T := (S.finite_toSet.image _).to_subtype
    let L := IntermediateField.adjoin Q T
    have : FiniteDimensional Q L := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    obtain ⟨a, ha⟩ := ((Algebra.traceForm Q L).toDual (traceForm_nondegenerate Q L)).surjective (φ.comp L.val.toLinearMap)
    have value (y : L) : algebraMap Q C (φ y) = ∑ s : L →ₐ[Q] K, algebraMap K C (s a) * algebraMap K C (s y) := by
      have e : Algebra.trace Q L (a * y) = φ y := LinearMap.congr_fun ha y
      rw [← e, IsScalarTower.algebraMap_apply Q K C, trace_eq_sum_embeddings K, map_sum]
      simp only [map_mul]
    have ext (s : L →ₐ[Q] K) : ∃ γ : Gal(K/Q), ∀ y : L, γ y = s y :=
      ⟨AlgEquiv.ofBijective (s.liftNormal K) (Algebra.IsAlgebraic.algHom_bijective _), fun y => s.liftNormal_commutes K y⟩
    choose γ hγ using ext
    have step : ∀ p ∈ S, p.1 * algebraMap Q C (φ (p.2 i)) = ∑ s : L →ₐ[Q] K, algebraMap K C (s a) * (p.1 * algebraMap K C (γ s (p.2 i))) := by
      intro p hp
      obtain ⟨y, hy⟩ : ∃ y : L, y = p.2 i := ⟨⟨p.2 i, IntermediateField.subset_adjoin Q T ⟨p, hp, rfl⟩⟩, rfl⟩
      rw [← hy, value, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [hγ, mul_left_comm]
    rw [Finset.sum_congr rfl step, Finset.sum_comm]
    exact Finset.sum_eq_zero fun s _ => by rw [← Finset.mul_sum, h, mul_zero]
  let b := Module.Basis.ofVectorSpace Q K
  refine (Algebra.TensorProduct.basis C (Pi.basis fun _ : Fin r => b)).repr.injective (Finsupp.ext fun j => ?_)
  rw [map_sum, map_zero, Finsupp.finsetSum_apply, Finsupp.zero_apply, ← key (b.coord j.2) j.1]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Algebra.TensorProduct.basis_repr_tmul, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul, Pi.basis_repr]
  rfl

open FontaineMazurTheory.Checks DeRhamExamples NonnegWeightExamples SerreFactorWeights

variable {F : Type} [Field F] [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)}

theorem completedAction_mul (g u : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) (z : ℂ_[ℓ]) : completedAction (g * u) z = completedAction g (completedAction u z) :=
  mul_smul g u z

theorem completedAction_algebraMap (g : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) (x : PadicAlgCl ℓ) :
    completedAction g (algebraMap _ ℂ_[ℓ] x) = algebraMap _ ℂ_[ℓ] (g x) := smul_coe g x

theorem exists_weightVector {e : AlgebraicClosure F →+* PadicAlgCl ℓ} {k : ℤ} (h : IsWeight e ρ k) : ∃ e', ∃ v ∈ weightVectors ρ e' k, v ≠ 0 := by
  obtain ⟨x, inv, ne⟩ := h
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset x
  obtain ⟨γ, i, ne⟩ : ∃ (γ : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) (i : Fin r), ∑ p ∈ S, completedAction γ p.1 * algebraMap _ ℂ_[ℓ] (p.2 i) ≠ 0 := by
    by_contra! no
    refine ne (sum_tmul_eq_zero S fun γ i => ?_)
    have := congrArg (completedAction γ) (no γ⁻¹ i)
    rw [map_sum, map_zero] at this
    refine .trans (Finset.sum_congr rfl fun p _ => ?_) this
    rw [map_mul, ← completedAction_mul, mul_inv_cancel, completedAction_algebraMap]
    exact congrArg (· * _) (one_smul Gal(PadicAlgCl ℓ/ℚ_[ℓ]) p.1).symm
  refine ⟨γ.toRingEquiv.toRingHom.comp e, fun i => ∑ p ∈ S, completedAction γ p.1 * algebraMap _ ℂ_[ℓ] (p.2 i), ?_, fun k => ne (congrFun k i)⟩
  have near : ∀ᶠ g : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) in 𝓝 1, ∀ p ∈ S, ∀ i, g (p.2 i) = p.2 i :=
    (eventually_all_finset S).2 fun p _ => eventually_all.2 fun i =>
      (stabilizer_isOpen_of_isIntegral (K := ℚ_[ℓ]) (p.2 i)).mem_nhds (one_mem (MulAction.stabilizer Gal(PadicAlgCl ℓ/ℚ_[ℓ]) (p.2 i)))
  refine near.mono fun g fixes σ comm => funext fun j => ?_
  obtain ⟨mem, res⟩ := exists_eq_restrict e (g := γ⁻¹ * (g * γ)) (σ := σ) fun y => (γ.symm_apply_eq.2 (comm y).symm).symm
  let m : ℂ_[ℓ] ⊗[ℚ_[ℓ]] (Fin r → PadicAlgCl ℓ) →ₗ[ℚ_[ℓ]] ℂ_[ℓ] := (LinearMap.mul' ℚ_[ℓ] ℂ_[ℓ]).comp (TensorProduct.map (completedAction γ).toLinearMap
    ((IsScalarTower.toAlgHom ℚ_[ℓ] (PadicAlgCl ℓ) ℂ_[ℓ]).toLinearMap.comp (LinearMap.proj j)))
  have hm (c v) : m (c ⊗ₜ v) = completedAction γ c * algebraMap _ ℂ_[ℓ] (v j) := rfl
  have eq := congrArg m (inv ⟨_, mem⟩)
  have rep (v) : localRep e (twist ρ k) ⟨_, mem⟩ v = (twist ρ k σ).val *ᵥ v := res ▸ rfl
  simp only [map_sum, TensorProduct.map_tmul, hm, rep, AlgHom.toLinearMap_apply, ← completedAction_mul, mul_inv_cancel_left] at eq
  refine .trans ?_ eq
  rw [cyclo_eq comm, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  simp only [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [mulVec, dotProduct, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, completedAction_algebraMap, fixes p hp, completedAction_mul, twist_val, Matrix.smul_apply, Algebra.smul_def, map_mul, map_mul,
    ← IsScalarTower.algebraMap_apply, map_zpow₀, Matrix.map_apply]
  ring

theorem s_integral : St_integral := fun F _ i ℓ _ r ρ geo all => by
  refine (iff_weights ρ).2 ⟨geo.deRham, fun e k hk => ?_⟩
  obtain ⟨e', v, hv, ne⟩ := exists_weightVector hk
  obtain ⟨h, ⟨x, a, eq, near⟩, pos⟩ := all (e'.comp i.toRingEquiv.toRingHom)
  have has : FontaineMazurTheory.HasSignedWeights ρ e' h := ⟨x, a, eq, near.mono fun g ⟨s, hs, acts⟩ => ⟨i.autCongr s, fun y =>
    (hs (i.symm y)).trans (congrArg (fun z => g (e' z)) (i.apply_symm_apply y)), acts⟩⟩
  refine pos k (Multiset.count_ne_zero.1 fun zero => ne ?_)
  exact (Submodule.finrank_eq_zero.1 ((has.count k).trans zero)).le (Submodule.subset_span hv)

theorem s_roots : St_roots := fun F _ i ℓ _ r ρ geo all v away 𝔓 max lies g frob Q hQ α root => by
  obtain ⟨w, E, _, _, j, S, P, good, int, size⟩ := FontaineMazurTheory.effectiveRepresentationsAreArithmetic F ℓ r ρ geo.continuous geo.irreducible geo.ramified
    (s_integral F i ℓ r ρ geo all)
  obtain ⟨𝔔, max', lies', -, acts⟩ := Variety.exists_prime i.symm max lies
  obtain ⟨span, -⟩ := FontaineMazurTheory.weightMonodromyForPureRepresentations F E ℓ j w r ρ S P geo.continuous good int size v 𝔔 _ away max' lies' (acts g _ frob)
  rw [← map_inv] at span
  obtain ⟨keeps, rfl⟩ := hQ
  obtain ⟨u, hu⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 root).exists_hasEigenvector
  have mem : u.val ∈ Module.End.maxGenEigenspace (ρ.comp i.autCongr.toMonoidHom g⁻¹).val.mulVecLin α := (Module.End.mem_maxGenEigenspace ..).2
    ⟨1, by rw [pow_one]; exact sub_eq_zero.2 (congrArg Subtype.val hu.apply_eq_smul)⟩
  by_contra no
  refine hu.2 (Subtype.ext (Submodule.disjoint_def.1 (Module.End.independent_maxGenEigenspace _ α) _ mem
    ((span.ge.trans (iSup_le fun n => iSup₂_le fun β hβ => ?_)) Submodule.mem_top)))
  exact le_iSup₂_of_le β (fun e => no (e ▸ hβ.1)) le_rfl

end MainClauses.ArithmeticGeometry.Deligne
