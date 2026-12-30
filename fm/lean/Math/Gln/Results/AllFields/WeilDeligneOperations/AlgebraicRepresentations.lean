import Gln.Results.AllFields.WeilDeligneOperations.Semisimplifications
import Gln.Results.AllFields.WeilDeligneOperations.LieComposite
import Gln.Results.Clauses.AutomorphicForms.Functoriality.PropertiesMain

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix

namespace MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
open MainClauses.ArithmeticGeometry.FunctorialOperations (Rep st_alg)
open MainClauses.ArithmeticGeometry.FunctorialOperations.Galois

theorem composite [Fact St_character] {F : CharactersWithLocalConditions.Fld} [NumberField F] {i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F} {ℓ n : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {ρ : Rep F ℓ n}
    {A : AutomorphicTensorProduct.Isob F} (p : IsPair i σ ρ A) : Composite i σ ρ A := fun m r alg => by
  obtain ⟨ρ₀, ch, -, c, wt⟩ := p.model
  obtain ⟨τ₀, val₀, key, -, wτ⟩ := exactLifts.2.2.2.2.2.2.2.2 F i ℓ n σ ρ₀ A c m r alg
  obtain ⟨-, -, -, ⟨Y, y, -⟩, -⟩ := exactLifts.2.2.2.2.2.1 F n m r A alg c.exact.choose_spec.rank
  let τ : Rep F ℓ m := (GeneralLinearGroup.map σ.symm.toRingHom).comp (r.comp ((GeneralLinearGroup.map σ.toRingHom).comp ρ))
  have val (g) : GeneralLinearGroup.map σ.toRingHom (τ g) = r (GeneralLinearGroup.map σ.toRingHom (ρ g)) :=
    Units.ext (Matrix.ext fun _ _ => σ.apply_symm_apply _)
  have g : IsGeometric τ := geometric_of_coefficient fun a b => coefficient_reg σ p.geometric (alg a b)
  clear_value τ
  have map {k : ℕ} (a : GL (Fin k) (PadicAlgCl ℓ)) : a.val.charpoly.map σ.toRingHom = (GeneralLinearGroup.map σ.toRingHom a).val.charpoly :=
    (charpoly_map _ _).symm
  have c' := (key Y).2 y
  have s : IsSemisimplification τ τ₀ := ⟨c'.semisimple, fun t => Polynomial.map_injective σ.toRingHom σ.injective (by
    rw [map, map, val, val₀]
    exact st_alg.charpoly n m r _ _ alg (by rw [← map, ← map, ch]))⟩
  have q := (pair_iff g s Y).2 c'
  refine ⟨τ, val, g, fun Y => (pair_iff g s Y).trans (key Y), fun e a h b b' => wτ e a h (wt _ _ b) (weights_congr c'.geometric s.2 b'), fun w d a deg => ?_⟩
  have exact := (exactLiftsMore.2.2.2.2.2.2.2 F i ℓ n σ ρ₀ A c w d m r τ₀ Y (((isPair c.geometric c.weak).pure w).2 ((pure_congr ch).2 a)).1 alg deg c' y).1
  have k : PureOf i σ τ (d * w) := by
    obtain ⟨v⟩ := Growth.place F
    refine (q.pure_iff v).2 fun b mem => ?_
    obtain ⟨π, mπ, mem⟩ := Multiset.mem_bind.1 mem
    exact PureGeometricRepresentations.exponent_eq LocalLanglandsTheory.compatibilityPrerequisites_holds.supercuspidalCorrespondence₅ exact mπ v b mem
  refine ⟨k, fun v V U x z => ?_⟩
  have par := words.2.2.2.1.classes.fss (WeilDeligneTheory.ptV F v)
  obtain ⟨⟨V', f⟩, all⟩ := par n V
  obtain ⟨T, t⟩ := exists_composite alg V
  obtain ⟨T', t'⟩ := exists_composite alg V'
  have e := y.fin v V' T' ⟨(all V' f).1, (all V' f).2.trans (p.par a x)⟩ t'
  exact ⟨T, t, (q.par k z).trans (e.2.symm.trans ((par m T).2 T' (isFrobeniusSemisimplification_composite alg f t t' e.1)).2)⟩

end MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
