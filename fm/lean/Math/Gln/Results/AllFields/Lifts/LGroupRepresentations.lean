import Gln.Results.AllFields.Lifts.Charts
import Gln.Results.Clauses.GaloisRepresentations.LGroup.HolomorphicAlgebraic
import Gln.Results.Clauses.AutomorphicForms.Functoriality.UnitaryTrick
import Gln.Results.Clauses.AutomorphicForms.Functoriality.CompactForm
import Gln.Results.Clauses.AutomorphicForms.Functoriality.CentralWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Topology

noncomputable section
namespace SectionsAndComplements.Close.FunctorialLifts
open MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld Qb Gal)

namespace Chart
variable {F : Type} [Field F] {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ} (C : Chart F E n)

theorem compact_mem (a : LocalLanglandsTheory.LGroup C.k C.K n) : C.Φ (FunctorialOperations.compact a) ∈ compact F E n := by
  rw [C.Φ_eq]
  exact fun i t => (a.left i _).2

def κ : LocalLanglandsTheory.LGroup C.k C.K n →* compact F E n := (C.Φ.toMonoidHom.comp FunctorialOperations.compact).codRestrict _ C.compact_mem

theorem κ_surjective : Function.Surjective C.κ := fun a =>
  ⟨⟨fun i t => ⟨(a.1.left i (C.emb i t)).val, a.2 i _⟩, C.gal.symm a.1.right⟩, Subtype.ext
    ((C.Φ_mk a.1.left a.1.right).symm.trans (congrArg C.Φ (by exact SemidirectProduct.ext (funext₂ fun _ _ => Units.ext rfl) rfl))).symm⟩

theorem comp_surjective {M : Type} [Monoid M] (r' : FunctorialOperations.ComplexLGroup C.k C.K n →* M) : ∃ r : LGroup ℂ F E n →* M, r.comp C.Φ.toMonoidHom = r' :=
  ⟨r'.comp C.Φ.symm.toMonoidHom, MonoidHom.ext fun a => congrArg r' (C.Φ.symm_apply_apply a)⟩
end Chart

theorem a_representations (H : St_chart) : A_representations := fun a ε rec L F _ _ s E _ _ _ n => by
  obtain ⟨⟨C⟩, -, H⟩ := H a ε rec L F s E n
  obtain ⟨rk, cen, H⟩ := H C
  have R := LGroupGaloisRepresentations.representations C.k s C.K C.le n
  have cen {m} (r : LGroup ℂ F E n →* GL (Fin m) ℂ) (x z) : (r (central x z)).val = (r.comp C.Φ.toMonoidHom (FunctorialOperations.central x z)).val := congrArg (fun b => (r b).val) (cen x z).symm
  refine ⟨fun m r => ⟨(H m r).2.1.trans ((LGroupGaloisRepresentations.algebraic C.k s C.K C.le n m _).trans (H m r).1.symm), fun h => ⟨?_, fun irr x => ?_⟩⟩, fun m r₀ c => ?_,
    fun i => ⟨?_, fun m r h => ?_⟩, fun i e c => ⟨?_, fun m r h => ?_⟩⟩
  · obtain ⟨r₀, -, T, e⟩ := (FunctorialOperations.blocks 0 FunctorialOperations.st_blocks ((H m r).1.1 h)).1
    refine ⟨T, fun b mem => ?_⟩
    obtain ⟨u, hu⟩ := C.κ_surjective ⟨b, mem⟩
    have q : r b = T * Unitary.toUnits (r₀ u) * T⁻¹ := (congrArg (fun y : compact F E n => r y.1) hu).symm.trans (e u)
    rw [q, show T⁻¹ * (T * Unitary.toUnits (r₀ u) * T⁻¹) * T = Unitary.toUnits (r₀ u) by group]
    exact (r₀ u).2
  · refine ((FunctorialOperations.blocks x FunctorialOperations.st_blocks ((H m r).1.1 h)).2.2 ⟨irr.1, fun W w => irr.2 W fun g => ?_⟩).imp fun y e z => (cen r x z).trans (e z)
    obtain ⟨g, rfl⟩ := C.Φ.surjective g
    exact w g
  · have u : Continuous fun (b : LocalLanglandsTheory.Dual C.k C.K n) i t => Unitary.toUnits (b i ((C.emb i).symm t)) :=
      continuous_pi fun i => continuous_pi fun t => FunctorialOperations.Trick.continuous_toUnits.comp ((continuous_apply _).comp (continuous_apply i))
    obtain ⟨r', ⟨h, e⟩, one⟩ := FunctorialOperations.unitaryTrick.2 C.k s C.K n m (r₀.comp C.κ) ((c.comp ((u.prodMap C.continuous_gal).subtype_mk fun b i t => (b.1 i _).2)).congr
      fun b => congrArg r₀ (Subtype.ext (C.Φ_eq (FunctorialOperations.compact ⟨b.1, b.2⟩)).symm))
    obtain ⟨r, rfl⟩ := C.comp_surjective r'
    refine ⟨r, ⟨(H m r).1.2 h, C.κ_surjective.forall.2 fun b => congrArg Units.val (e b)⟩, fun r₁ ⟨h₁, e₁⟩ => MonoidHom.ext (C.Φ.surjective.forall.2 fun b => ?_)⟩
    exact DFunLike.congr_fun (one (r₁.comp C.Φ.toMonoidHom) ⟨(H m r₁).1.1 h₁, fun b => Units.ext (e₁ (C.κ b))⟩) b
  · rw [← rk]
    obtain ⟨r', h⟩ := (R i).1
    obtain ⟨r, rfl⟩ := C.comp_surjective r'
    exact ⟨r, ((H _ r).2.2 i).1.2 h⟩
  · obtain ⟨x, y, -⟩ := ((R i).2.2 m _).1 (((H m r).2.2 i).1.1 h)
    exact ⟨rk i ▸ x, (H m r).2.1.2 y⟩
  · obtain ⟨r', h⟩ := (R i).2.1 e (c.imp_right (rk i).trans)
    obtain ⟨r, rfl⟩ := C.comp_surjective r'
    rw [← rk]
    exact ⟨r, (((H _ r).2.2 i).2 e c).2 h⟩
  · obtain ⟨x, y, w, -⟩ := ((R i).2.2 m _).2 e ((((H m r).2.2 i).2 e c).1 h)
    rw [← rk]
    exact ⟨x, (H m r).2.1.2 y, fun x z => (cen r x z).trans (w x z)⟩

end SectionsAndComplements.Close.FunctorialLifts
