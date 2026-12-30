import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.CorollarySteps
import Gln.Reciprocity.FontaineMazur.Automorphy.Galois.Reduction

set_option autoImplicit false

noncomputable section

open Matrix NumberField IsDedekindDomain FontaineMazurTheory.SatoTate MeasureTheory
open scoped ComplexOrder MatrixOrder

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

namespace Unitary

variable {n : Type} [Fintype n] [DecidableEq n]

theorem sum_indicator (Z : Multiset ℂ) (z : ℂ) : (Z.map fun a => if z = a then (1 : ℂ) else 0).sum = Z.count z := by
  induction Z using Multiset.induction_on with
  | empty => simp
  | cons a Z ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    split_ifs <;> simp [add_comm]

theorem roots_part (part : St_Part) {ψ : ℂ → ℂ} {M s : Matrix n n ℂ} (h : IsPart ψ M s) : s.charpoly.roots = M.charpoly.roots.map ψ := by
  refine Multiset.ext.2 fun z => Nat.cast_injective (R := ℂ) ?_
  obtain ⟨t, ht, -⟩ := part.existsUnique (fun a => if z = a then (1 : ℂ) else 0) s
  have ht' : IsPart ((fun a => if z = a then (1 : ℂ) else 0) ∘ ψ) M t := fun α k v e => ht (ψ α) 1 v <| by
    rw [pow_one, sub_mulVec, h α k v e, smul_mulVec, one_mulVec, sub_self]
  rw [← sum_indicator, ← sum_indicator, ← part.trace ht, part.trace ht', Multiset.map_map]

theorem charpoly_conj (g k : GL n ℂ) : (g * k * g⁻¹).val.charpoly = k.val.charpoly := by
  rw [Units.val_mul, charpoly_mul_comm, ← Units.val_mul, ← mul_assoc, inv_mul_cancel, one_mul]

theorem map {F K K' : Type} [Field F] [NumberField F] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [Group K'] [TopologicalSpace K']
    [IsTopologicalGroup K'] {x : HeightOneSpectrum (𝓞 F) → K} (h : IsEquidistributed x) (p : K →* K') (hp : Continuous p)
    (onto : Function.Surjective p) : IsEquidistributed fun 𝔭 => p (x 𝔭) := by
  let _ := borel K
  let _ := borel K'
  have : BorelSpace K := ⟨rfl⟩
  have : BorelSpace K' := ⟨rfl⟩
  obtain ⟨μ, haar, prob, mean⟩ := h
  refine ⟨μ.map p, Measure.isHaarMeasure_map_of_isFiniteMeasure μ p hp onto,
    Measure.isProbabilityMeasure_map hp.measurable.aemeasurable, fun f hf inv => ?_⟩
  rw [integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable]
  exact mean (fun k => f (p k)) (hf.comp hp) fun g k => by rw [map_mul, map_mul, map_inv, inv]

theorem exists_unitary (compact : St_Compact) (K : Subgroup (GL n ℂ)) [CompactSpace K] :
    ∃ p : K →* unitaryGroup n ℂ, Continuous p ∧ ∀ k, (p k).val.charpoly = k.val.val.charpoly := by
  have cont : Continuous fun k : K => k.val.val := Units.continuous_val.comp continuous_subtype_val
  obtain ⟨q, pos, fix⟩ := compact.form ((Units.coeHom _).comp K.subtype) cont
  obtain ⟨_, ⟨g, rfl⟩, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 (isStrictlyPositive_iff_posDef.2 pos)
  have mem (k : K) : (g * k.val * g⁻¹).val ∈ unitaryGroup n ℂ := by
    have e : star k.val.val * (star g.val * g.val) * k.val.val = star g.val * g.val := fix k
    rw [mem_unitaryGroup_iff', Units.val_mul, Units.val_mul, star_mul, star_mul]
    calc _ = star g⁻¹.val * (star k.val.val * (star g.val * g.val) * k.val.val) * g⁻¹.val := by simp only [mul_assoc]
      _ = star (g.val * g⁻¹.val) * (g.val * g⁻¹.val) := by rw [e, star_mul]; simp only [mul_assoc]
      _ = 1 := by rw [Units.mul_inv, star_one, one_mul]
  refine ⟨((Units.coeHom _).comp ((MulAut.conj g).toMonoidHom.comp K.subtype)).codRestrict _ mem, ?_, fun k => charpoly_conj g k.val⟩
  exact Continuous.subtype_mk ((continuous_const.mul cont).mul continuous_const) mem

end Unitary

theorem st_unitary (part : St_Part) (compact : St_Compact) : St_Unitary := by
  intro F Ω _ _ _ _ ℓ r _ ι ρ law
  obtain ⟨K, hK⟩ := law.exists_group
  obtain ⟨x, classes, equi⟩ := law.equidistributed K hK
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.prop.2
  obtain ⟨p, hp, char⟩ := Unitary.exists_unitary compact K
  refine ⟨p.range, (isCompact_range hp).isClosed, fun 𝔭 => p.rangeRestrict (x 𝔭),
    Unitary.map equi _ (hp.subtype_mk _) p.rangeRestrict_surjective, fun 𝔭 away unr φ frob => ?_⟩
  obtain ⟨g, -, h⟩ := (classes 𝔭 away unr φ frob (x 𝔭)).2 (IsConj.refl _)
  rw [← charpoly_map, ← Unitary.roots_part part ((isUnitaryPart_iff _ _).1 h), Unitary.charpoly_conj]
  exact congrArg _ (char _)

theorem polynomials_of (unitary : St_Unitary) (pure : FontaineMazurTheory.SatoTateForPureRepresentations) : FontaineMazurTheory.SatoTateForPolynomials := by
  intro F E _ _ _ _ ℓ _ j ι w r ρ S P cont good integral weight
  obtain ⟨σ, rfl⟩ := FontaineMazurTheory.Automorphy.Completion.exists_equiv_comp j ι
  obtain ⟨K, closed, x, equi, roots⟩ := unitary F _ ℓ r σ.toRingHom ρ (pure F E ℓ j _ w r ρ S P cont good integral weight)
  refine ⟨K, closed, x, equi, fun 𝔭 out away => ?_⟩
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  have : IsAlgClosure ℚ (AlgebraicClosure F) := ⟨inferInstance, inferInstance⟩
  have : IsGalois ℚ (AlgebraicClosure F) := {}
  have fr := isFrobenius_frob (AlgebraicClosure F) 𝔭
  rw [roots 𝔭 away (fun 𝔓 max lies => (good 𝔭 out 𝔓 max lies).1) _ fr]
  obtain ⟨𝔓, max, lies, acts⟩ := fr
  have e := (good 𝔭 out 𝔓 max lies).2 _ acts
  rw [inv_inv] at e
  rw [e, Polynomial.map_map]
  exact Multiset.map_congr rfl fun α hα => by rw [weight 𝔭 out _ α hα]

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
