import Gln.Results.Clauses.GaloisRepresentations.DeligneNewforms.DeterminantCharacter
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.AlmostEverywhereMatching

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Topology

namespace MainClauses.ArithmeticGeometry.Deligne
open LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)

theorem nonempty_closure_equiv (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (_ : IsAlgClosure K Ω) : Nonempty (Ω ≃ₐ[K] AlgebraicClosure K) :=
  ⟨IsAlgClosure.equiv K _ _⟩

theorem exists_attached_of_unitary_cuspForm {D : Datum} (B : Base D) {k : Fld} [NumberField k] (π : AutomorphicTensorProduct.CF k) (u : π.f.Unitary) : ∃ ρ : D.Z → LocalLanglandsTheory.Mat π.rk, IsAttachedParameter ({π} : AutomorphicTensorProduct.Isob k) D ρ := by
  have hA : AutomorphicTensorProduct.Unit ({π} : AutomorphicTensorProduct.Isob k) := fun a h => by rw [Multiset.mem_singleton.1 h]; exact u
  have e : AutomorphicTensorProduct.rank ({π} : AutomorphicTensorProduct.Isob k) = π.rk := by simp [AutomorphicTensorProduct.rank]
  exact e ▸ (B.lawsA k).par _ hA

theorem geometric_frobenius {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {g : Gal(Ω/K)} {q : ℕ} {𝔓 : Ideal (𝓞 Ω)} (h : ∀ x, g • x - x ^ q ∈ 𝔓) (y : 𝓞 Ω) :
    (g⁻¹ • y) ^ q - y ∈ 𝔓 := by
  have := 𝔓.neg_mem (h (g⁻¹ • y))
  rwa [smul_inv_smul, neg_sub] at this

theorem s_finite : St_finite := fun F _ ℓ _ σ n ρ P pos geo m u t => by
  obtain ⟨D, B⟩ := exists_base
  obtain ⟨ρ', a⟩ : ∃ ρ' : D.Z → LocalLanglandsTheory.Mat n, IsAttachedParameter {AutomorphicTensorProduct.cf P pos} D ρ' := exists_attached_of_unitary_cuspForm B (AutomorphicTensorProduct.cf P pos) u
  obtain ⟨r, ⟨-, N, fd, hN⟩, o⟩ := descend B a t
  have : Algebra.IsAlgebraic F Qb := .tower_top (K := ℚ) F
  obtain ⟨i⟩ := nonempty_closure_equiv F Qb ⟨inferInstance, this⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Gal(AlgebraicClosure F/F) →* Gal F, ∀ g x, i ((φ g : GQ) x) = g (i x) :=
    ⟨(IntermediateField.fixingSubgroupEquiv F).symm.toMonoidHom.comp i.autCongr.symm.toMonoidHom, fun g x => i.apply_symm_apply _⟩
  obtain ⟨ρ₁, val⟩ : ∃ ρ₁ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ), ∀ g, (ρ₁ g).val = (r (φ g)).map σ.symm.toRingHom :=
    ⟨((σ.symm.toRingHom.mapMatrix.toMonoidHom.comp r).comp φ).toHomUnits, fun _ => rfl⟩
  have near : ∀ᶠ g in 𝓝 1, ρ₁ g = 1 := by
    let b := Module.finBasis ℚ N
    have : ∀ᶠ g : Gal(AlgebraicClosure F/F) in 𝓝 1, ∀ j, g (i (b j)) = i (b j) :=
      eventually_all.2 fun j => (stabilizer_isOpen_of_isIntegral (K := F) (i (b j))).mem_nhds (one_mem _)
    refine this.mono fun g h => Units.ext ?_
    have e : (φ g : GQ).toLinearMap ∘ₗ N.val.toLinearMap = N.val.toLinearMap := b.ext fun j => i.injective ((hφ g _).trans (h j))
    rw [val, hN _ ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => LinearMap.congr_fun e ⟨x, hx⟩)]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have cont : Continuous ρ₁ := continuous_of_continuousAt_one ρ₁ (continuousAt_const.congr (EventuallyEq.symm near))
  have fin : (Set.range ρ₁).Finite := by
    have : Finite (_ ⧸ ρ₁.ker) := Subgroup.quotient_finite_of_isOpen _ (ρ₁.ker.isOpen_of_mem_nhds near)
    exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange ρ₁).toEquiv
  obtain ⟨T, hT⟩ := (ReciprocityAllWeights.GaloisAwayFromEll.representation_unique pos geo cont m).1 (by
    filter_upwards [m, a.2.2] with v ⟨α, hα, _⟩ un
    refine ⟨α, hα, fun 𝔓 max lies g frob => ?_⟩
    let f : 𝓞 Qb ≃ₐ[𝓞 F] 𝓞 (AlgebraicClosure F) := RingOfIntegers.mapAlgEquiv i
    have smul (x : 𝓞 Qb) : f (((φ g⁻¹ : Gal F) : GQ) • x) = g⁻¹ • f x := RingOfIntegers.ext (hφ g⁻¹ x)
    obtain ⟨p, x, e⟩ := B.weil.onto (𝔓.comap f) inferInstance
    have w : D.Weil (inc F) v p x ((φ g⁻¹ : Gal F) : GQ) (-1) := by
      refine ⟨fun z => ?_, fun z => (φ g⁻¹).2 ⟨z.1, z.2⟩, ?_⟩
      · rw [e]
        exact Ideal.mem_of_liesOver (𝔓.comap f) v.asIdeal z
      · rw [e]
        refine ⟨0, 1, rfl, fun y => Ideal.mem_comap.2 ?_⟩
        rw [pow_zero, pow_one, pow_one, map_sub, map_pow, smul]
        exact geometric_frobenius frob _
    have := frobenius_roots B a.2.1 un w
    rw [o _ _ (B.weil.gal p x _ 1 (B.weil.inW F _ v p x _ _ w).1), AutomorphicTensorProduct.satI, Multiset.singleton_bind] at this
    rw [val, charpoly_map, Polynomial.map_map, RingEquiv.toRingHom_comp_symm_toRingHom, Polynomial.map_id, ← this]
    exact IsobaricReciprocityDirectSums.sat_eq hα)
  refine (fin.image fun y => T⁻¹ * y * T).subset ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨_, ⟨g, rfl⟩, by simp [hT, mul_assoc]⟩

end MainClauses.ArithmeticGeometry.Deligne
