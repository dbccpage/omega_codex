import Gln.Results.AllFields.Covers.Steps
import Gln.Results.Clauses.NumberFields.ReciprocityModels.Main
import Gln.Results.Clauses.LFunctions.RankinSelberg.RiemannHypothesis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.AllSums
open LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)
open Transfer (Grp)

theorem s_families : St_families := by
  refine ⟨fun F _ _ e => ?_, fun D pos G k _ a ε rec l F _ _ σ n => ?_⟩
  · exact ⟨_, .of_ringEquiv _ _ e.toRatAlgHom.equivFieldRange.toRingEquiv, e.toRatAlgHom.equivFieldRange.toRingEquiv.symm, RingHom.ext fun _ => rfl⟩
  obtain ⟨pol, -, h, P, G⟩ := G
  obtain ⟨⟨χ, c⟩, B⟩ := G k
  have M : Model.Forms rec σ := ((models.2.2.2.2 a ε rec l).1 k F σ).1
  obtain ⟨e, he⟩ := (B n).sums
  have cls {A : Isob k} {ρ : Rep D k n} (p : IsParameter A ρ) : e ⟨A, (B n).rank A ρ p⟩ = Quot.mk _ ⟨ρ, p.1⟩ := (he _ ⟨ρ, p.1⟩).2 p
  have one {A A' : Isob k} {ρ : Rep D k n} (p : IsParameter A ρ) (p' : IsParameter A' ρ) : A = A' := congrArg Subtype.val (e.injective ((cls p).trans (cls p').symm))
  have cj {A : Isob k} {ρ ρ' : Rep D k n} (p : IsParameter A ρ) : IsParameter A ρ' ↔ ∃ a, ∀ z, ρ' z = a * ρ z * a⁻¹ := by
    refine ⟨fun p' => ((B n).classes ⟨ρ, p.1⟩ ⟨ρ', p'.1⟩).1.1 ((cls p).symm.trans (cls p')), fun ⟨a, x⟩ => ?_⟩
    have s : IsSemisimple ρ'.toMonoidHom := (pol.1 _ _ (Fin n) _ _ _ P.add (c.polar n ρ p.1)).semisimple n _ ⟨a.val, a⁻¹.val, a.mul_inv, a.inv_mul, fun z => by
      have m : mat ρ z = (ρ z).val := dite_eq_left z.2
      show (ρ' z).val * a.val = a.val * mat ρ z
      rw [m, x, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul]⟩
    exact (he _ ⟨ρ', s⟩).1 ((cls p).trans (Quot.sound ⟨a, x⟩))
  refine ⟨fun z => (Transfer.Global.mem (Pairs.base h) z).symm.trans σ.symm.surjective.forall, fun ψ => (M.isobaric n ψ).2.1.trans ⟨fun ⟨A, x⟩ => ?_, fun ⟨_, A, x, _⟩ => ⟨A, x⟩⟩,
    fun ρ => ⟨fun s => ?_, fun ⟨_, _, _, p⟩ => p.1⟩, ?_⟩
  · obtain ⟨ρ, y⟩ := Quot.exists_rep (e ⟨A, (M.unique n ψ A x).1⟩)
    exact ⟨ρ.1, A, x, (he _ ρ).1 y.symm⟩
  · obtain ⟨⟨A, rfl⟩, y⟩ := e.surjective (Quot.mk _ ⟨ρ, s⟩)
    exact (M.exist A).imp fun ψ x => ⟨A, x, (he _ ⟨ρ, s⟩).1 y⟩
  rintro ρ ψ ⟨A, x, p⟩
  obtain ⟨-, u, v, w⟩ := M.unique n ψ A x
  refine ⟨fun ρ' => .trans ⟨fun ⟨A', x', p'⟩ => v A' x' ▸ p', fun p' => ⟨A, x, p'⟩⟩ (cj p), fun ψ' => .trans ⟨fun ⟨A', x', p'⟩ => one p' p ▸ x', fun x' => ⟨A, x', p⟩⟩ (u ψ'),
    ((B n).cuspidal ρ).trans (.trans ⟨fun ⟨π, p'⟩ => one p' p ▸ Multiset.card_singleton π, fun y => (Multiset.card_eq_one.1 y).imp fun π (y : A = {π}) => y ▸ p⟩ w),
    (M.isobaric n ψ).2.2.trans (.trans ⟨fun ⟨A', x', y⟩ => v A' x' ▸ y, fun y => ⟨A, x, y⟩⟩ (((B n).unitary A ρ).2 p))⟩

end MainClauses.ArithmeticGeometry.AllSums
