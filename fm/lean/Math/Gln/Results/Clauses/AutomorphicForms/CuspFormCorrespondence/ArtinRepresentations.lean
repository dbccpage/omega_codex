import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.GaloisStatement
import Gln.Results.Clauses.PadicHodgeTheory.HodgeNumbers.SatakeFromPointCounts
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.SpectralMapping
import Gln.Reciprocity.LocalLanglands.Compatibility.LocalGlobal
import Gln.GaussianModel.RankTwo.CombinedTheorems

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace MainClauses.ArithmeticGeometry.Dict
open LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob satI)
open GeneralLinearForms.MainStatements₂ (Isobaric ComplexUnitaryGroup₂)

variable {k : Fld} [NumberField k]

theorem exists_restriction {N : Type} [Field N] [Algebra k N] [IsGalois k N] (ε : N →+* Qb) (h : ∀ a : k, ε (algebraMap k N a) = a) :
    ∃ π : Gal k →* Gal(N/k), Function.Surjective π ∧ ∀ g a, ε (π g a) = (g : GQ) (ε a) := by
  let := ε.toAlgebra
  have : IsScalarTower k N Qb := .of_algebraMap_eq fun a => (h a).symm
  have := WeilAux.galoisK k
  exact ⟨(AlgEquiv.restrictNormalHom N).comp (IntermediateField.fixingSubgroupEquiv k).toMonoidHom,
    (AlgEquiv.restrictNormalHom_surjective Qb).comp (IntermediateField.fixingSubgroupEquiv k).surjective,
    fun g a => AlgEquiv.restrictNormal_commutes (IntermediateField.fixingSubgroupEquiv k g) N a⟩

theorem unitary_conj {n : ℕ} {M : Mat n} (h : Mᴴ * M = 1) : (M.map conj)ᴴ * M.map conj = 1 := by
  rw [show (M.map conj)ᴴ = Mᴴ.map conj from rfl, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]

theorem exists_dual (r : GeneralLinearForms.MainStatements₂.Artin k) : ∃ R, IsDualOf r R := by
  let ε : r.N →ₐ[k] Qb := IsAlgClosed.lift
  obtain ⟨π, -, h⟩ := exists_restriction (ε : r.N →+* Qb) ε.commutes
  refine ⟨(starRingEnd ℂ).mapMatrix.toMonoidHom.comp (((unitaryGroup _ ℂ).subtype.comp r.ρ).comp π), ε, ε.commutes, fun g s e => ?_⟩
  obtain rfl : π g = s := AlgEquiv.ext fun a => (ε : r.N →+* Qb).injective ((h g a).trans (e a).symm)
  rfl

theorem IsDualOf.isArtin {r : GeneralLinearForms.MainStatements₂.Artin k} {R : Gal k →* Mat r.d} (h : IsDualOf r R) : IsArtin R := by
  obtain ⟨ε, e, h⟩ := h
  obtain ⟨π, -, hπ⟩ := exists_restriction ε e
  refine ⟨fun g => ?_, ε.toRatAlgHom.fieldRange, (AlgEquiv.ofInjectiveField ε.toRatAlgHom).toLinearEquiv.finiteDimensional, fun g m => ?_⟩
  · rw [h g _ (hπ g)]
    exact unitary_conj (mem_unitaryGroup_iff'.1 (r.ρ _).2)
  · rw [h g 1 fun a => ((IntermediateField.mem_fixingSubgroup_iff _ _).1 m _ ⟨a, rfl⟩).symm, map_one]
    exact Matrix.map_one _ (map_zero _) (map_one _)

theorem exists_artin {n : ℕ} {R : Gal k →* Mat n} (h : IsArtin R) : ∃ (r : GeneralLinearForms.MainStatements₂.Artin k) (h : n = r.d), IsDualOf r (h ▸ R) := by
  obtain ⟨u, M, fd, h⟩ := h
  have : FiniteDimensional ℚ k := inferInstance
  have := WeilAux.galoisQ
  let N : Fld := IntermediateField.normalClosure ℚ (k ⊔ M : Fld) Qb
  have le : k ⊔ M ≤ N := IntermediateField.le_normalClosure _
  have : FiniteDimensional ℚ N := normalClosure.is_finiteDimensional ..
  have : NumberField N := {}
  have : IsGalois ℚ N := IsGalois.normalClosure ..
  let : Algebra k N := (IntermediateField.inclusion (le_sup_left.trans le)).toAlgebra
  have : IsScalarTower ℚ k N := .of_algebraMap_eq' (Subsingleton.elim _ _)
  have : IsGalois k N := IsGalois.tower_top_of_isGalois ℚ k N
  obtain ⟨π, on, hπ⟩ := exists_restriction (k := k) (inc N) fun _ => rfl
  let U : Gal k →* ComplexUnitaryGroup₂ n := ((starRingEnd ℂ).mapMatrix.toMonoidHom.comp R).codRestrict _ fun g => mem_unitaryGroup_iff'.2 (unitary_conj (u g))
  have ker : π.ker ≤ U.ker := fun g m => Subtype.ext (by
    have : R g = 1 := h g ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun a j => by
      have := hπ g ⟨a, le (le_sup_right (a := k) j)⟩
      rw [MonoidHom.mem_ker.1 m] at this
      exact this.symm)
    show (R g).map conj = 1
    rw [this, Matrix.map_one _ (map_zero _) (map_one _)])
  refine ⟨{ N := N, d := n, ρ := π.liftOfSurjective on ⟨U, ker⟩ }, rfl, inc N, fun _ => rfl, fun g s e => ?_⟩
  obtain rfl : π g = s := AlgEquiv.ext fun a => (inc N).injective ((hπ g a).trans (e a).symm)
  have e : π.liftOfSurjective on ⟨U, ker⟩ (π g) = U g := π.liftOfRightInverse_comp_apply _ _ _ g
  refine Eq.trans ?_ (congrArg (fun x : ComplexUnitaryGroup₂ n => x.val.map conj) e).symm
  ext i j
  exact (Complex.conj_conj _).symm

theorem exists_frobenius (D : Datum) (v : AutomorphicTensorProduct.Pl k) : ∃ (p : Nat.Primes) (x : D.Z) (g : Gal k), (∀ y, (g : GQ) • y - y ^ Ideal.absNorm v.asIdeal ∈ D.prime p x) ∧
    ∀ m : ℤ, D.Weil (inc k) v p x (g ^ m : Gal k) m := by
  have := WeilAux.galoisK k
  have := v.isMaximal
  have : Finite (𝓞 k ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  obtain ⟨P, hP, hv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 Qb) v.asIdeal
  obtain ⟨σ, hσ⟩ := WeilAux.exists_frob k Qb v.asIdeal P
  obtain ⟨p, x, rfl⟩ := WeilAux.prime_onto D P hP
  let g : Gal k := ⟨σ.restrictScalars ℚ, (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun a j => σ.commutes ⟨a, j⟩⟩
  have h (y) : (g : GQ) • y - y ^ Ideal.absNorm v.asIdeal ∈ D.prime p x := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact hσ y
  refine ⟨p, x, g, h, fun m => ⟨fun a => ?_, fun a => (IntermediateField.mem_fixingSubgroup_iff _ _).1 (g ^ m).2 _ a.2,
    WeilAux.deg_zpow (σ := g) ⟨1, 0, by simp, fun y => ?_⟩ m⟩⟩
  · rw [hv.over]; rfl
  · rw [pow_zero, pow_one, pow_one]
    exact h y

theorem powerSum_eig {n : ℕ} (U : ComplexUnitaryGroup₂ n) (m : ℕ) : (((U ^ m)⁻¹).val.map conj).trace = ((GeneralLinearForms.MainStatements₂.unitaryMatrixEigenvalues U).map (· ^ m)).sum := by
  have e : ((U ^ m)⁻¹).val.map conj = (U.val ^ m)ᵀ := Matrix.ext fun i j => Complex.conj_conj _
  rw [e, Matrix.trace_transpose, Matrix.trace_eq_sum_roots_charpoly, ReciprocityAllWeights.EtaleCohomologyOfVarieties.ComplexEigenvalues.roots_pow]
  rfl

theorem same_of_matches (O : GeneralLinearForms.MainStatements₂.Foundations k) {r : GeneralLinearForms.MainStatements₂.Artin k} {R : Gal k →* Mat r.d} (h : IsDualOf r R) {P : Isobaric k} {A : Isob k}
    (G : r.Gives P) (u : AutomorphicTensorProduct.Unit A) (M : LocalLanglandsTheory.Matches R A) : Same P A := by
  obtain ⟨D, hD, -⟩ := Collection.Top.langlandsGroup.2.1
  obtain ⟨ρ, att⟩ := (lawsTranslation_holds compatibilityPrerequisites_holds D (s_weil D) k (hD k _)).par A u
  have c := (localGlobal.2 D hD).1 k A _ ρ att
  obtain ⟨ε, e, h⟩ := h
  obtain ⟨π, -, hπ⟩ := exists_restriction ε e
  refine ⟨u, ?_⟩
  filter_upwards [att.2.2, Hodge.eventually_members P fun π => (O.invariants π).unramified] with v unr zero
  obtain ⟨p, x, g, fr, w⟩ := exists_frobenius D v
  have max := ((s_weil D).max p x).1
  have under : ((D.prime p x).comap (RingOfIntegers.mapRingHom ε)).under (𝓞 k) = v.asIdeal := Ideal.ext fun a => by
    rw [(w 0).1 a, show RingOfIntegers.mapRingHom (inc k) a = RingOfIntegers.mapRingHom ε (algebraMap _ _ a) from RingOfIntegers.ext (e a).symm]
    rfl
  let Q : RamanujanSelberg.Pl r.N := ⟨(D.prime p x).comap (RingOfIntegers.mapRingHom ε), Ideal.comap_isPrime _ _, fun b => v.ne_bot (by
    rw [← under, b]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _))⟩
  have eQ : Q.under (𝓞 k) = v := IsDedekindDomain.HeightOneSpectrum.ext under
  have mem : π g ∈ r.frobenius Q 1 := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun y => by
    refine Ideal.mem_comap.2 ?_
    rw [eQ, pow_one, map_sub, map_pow, show RingOfIntegers.mapRingHom ε (π g • y) = (g : GQ) • RingOfIntegers.mapRingHom ε y from RingOfIntegers.ext (hπ g y)]
    exact fr _⟩
  have sat : GeneralLinearForms.MainStatements₂.Satake P v (P.roots v) := ⟨Multiset.sum_eq_zero fun n j => by obtain ⟨π, m, rfl⟩ := Multiset.mem_map.1 j; exact (zero π m).1, rfl⟩
  refine Eq.trans ?_ (((G.unramified Q (P.roots v)).1 (by rw [eQ]; exact sat)).2 _ mem)
  refine AutomorphicRepresentationsGL.psum_inj fun m => ?_
  have W := ((((s_bridge k).2 D).2 p x max _ _ _).1 (w (-m))).2.1
  refine (unr p x _ m 1 (w (-m))).symm.trans ((c.fin p x 1 _ W).trans ((M.1 _ 1 (g ^ (-m : ℤ)) max W).trans ?_))
  have pw : r.ρ (π (g ^ (-m : ℤ))) = (r.ρ (π g) ^ m)⁻¹ :=
    (map_zpow (r.ρ.comp π) g (-m)).trans ((_root_.zpow_neg (r.ρ (π g)) m).trans (congrArg Inv.inv (zpow_natCast (r.ρ (π g)) m)))
  rw [h _ _ (hπ (g ^ (-m : ℤ))), pw]
  exact powerSum_eig _ m

theorem s_artin (E : ∀ (F : Type) [Field F] [NumberField F], GeneralLinearForms.MainStatements₂.OverField F) (_ : MainClauses.ArithmeticGeometry.AutomorphicFormDictionary) (k : Fld) [NumberField k] : ArtinRepresentations k := by
  refine ⟨fun r => ⟨exists_dual r, fun R h => ⟨h.isArtin, fun P A s => ⟨fun G => ?_, fun M => ?_⟩⟩⟩, fun _ _ => exists_artin⟩
  · obtain ⟨D, hD, -⟩ := Collection.Top.langlandsGroup.2.1
    obtain ⟨B, u, M, -⟩ := (localGlobal.2 D hD).2.2.strongArtin k _ R h.isArtin
    rwa [compatibilityPrerequisites_holds.inn.smo k A B s.1 u (s.2.trans (same_of_matches (E k).foundations h G u M).2.symm)]
  · obtain ⟨Q, G, -⟩ := (E k).strongArtin r
    rwa [(E k).foundations.unique P Q (s.2.symm.trans (same_of_matches (E k).foundations h G s.1 M).2)]

end MainClauses.ArithmeticGeometry.Dict
