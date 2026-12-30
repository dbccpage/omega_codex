import Gln.Results.AllFields.MackeyObstruction.Steps
import Gln.Results.AllFields.Descent.CuspFormsAlongModels
import Gln.Results.AllFields.Descent.GaloisArtinRepresentations
import Gln.Results.AllFields.Descent.TrivialBaseChange
import Gln.Results.AllFields.Descent.DescentOnModels
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ConverseTheoremConclusion

set_option autoImplicit false

open NumberField Matrix

namespace SectionsAndComplements.Close.Gu
open MainClauses.ArithmeticGeometry DescentOverNumberFields Desc LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob cf twI)

namespace OnModel
theorem iff_epsilon {α : Type} [Nonempty α] {p : α → Prop} (h : ∃! a, p a) (a) : p a ↔ a = Classical.epsilon p :=
  ⟨fun x => h.unique x (Classical.epsilon_spec h.exists), fun x => x ▸ Classical.epsilon_spec h.exists⟩

variable {rec : LocalCorrespondence.Rec} {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] {s : k ≃+* F} {d : CF k ≃ CuspidalRepresentation F} (a : Along rec s d)
include a
theorem rank_map (A : Isob k) : rank (A.map d) = AutomorphicTensorProduct.rank A := congrArg Multiset.sum ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun π _ => a.rank π))

theorem mul_map {A B Y : Isob k} (y : FunctorialOperations.IsProduct A B Y) : mul rec (A.map d) (B.map d) = Y.map d :=
  ((iff_epsilon ((bij d).existsUnique_iff.2 ((existsUnique_congr (a.product A B)).2 ((exactOperations.2.2.2.1 k A).1 B).1)) _).1 ((a.product A B Y).2 y)).symm
end OnModel
open OnModel

theorem st_field : St_field := fun x ε rec L F _ _ => by
  obtain ⟨k, _, ⟨s⟩⟩ := models.2.2.2.1.1.1 F
  obtain ⟨d, a⟩ := st_along x ε rec L k F s
  obtain ⟨θ, t⟩ := Model.exists_transport s
  obtain ⟨-, -, -, -, -, ex, pa, -, -, -, de, -⟩ := Formal.result
  have P := exactOperations.2.2.2.1
  have D := (bij d).2
  have S := d.surjective
  choose m p using fun A B => ((P k A).1 B).1.exists
  have art {n} := artin (n := n) a t st_gal
  have tw (η A) := (P k A).2.1 η
  have ch (χ) (o : (d χ).1.1 = 1) := FunctorialOperations.exists_hecke ((CliffordTheory.rank_one χ).trans ((a.rank χ).symm.trans o))
  refine ⟨S.forall.2 fun π => π.2.trans_eq (a.rank π).symm, fun A B => iff_epsilon ((st_sums x ε rec L F).product A B),
    D.forall₂.2 fun A B => (mul_map a (p A B)).trans (mul_map a (p A B).symm).symm, D.forall₃.2 fun A B C => ?_, D.forall₃.2 fun A B C => ?_, D.forall₂.2 fun A B => ?_,
    ⟨d (normPower k 0), (art 1 (1 • {normPower k 0})).2 (corresponds_one k 1), D.forall.2 fun A => mul_map a (CliffordTheory.mul_one P A), S.forall.2 fun χ o => ?_⟩,
    S.forall₂.2 fun π χ o => ?_, fun n r c => (bij d).existsUnique_iff.2 ((existsUnique_congr (art r)).2 (((ex k).2.1 n _).1 (c.comp t.continuous))),
    fun n r => D.forall.2 fun A c => ?_, S.forall.2 fun χ r n c => ?_, S.forall₂.2 fun χ χ' r r' u c c' e => ?_⟩
  · rw [mul_map a (p A B), mul_map a (p B C), mul_map a (p _ C), mul_map a ((((P k A).1 _).2 (m (m A B) C)).1.2 ?_)]
    filter_upwards [(p A B).weak, (p B C).weak, (p (m A B) C).weak] with v y z w
    rw [w, y, z, LFunctionPoles.tens_assoc]
  · rw [← Multiset.map_add, mul_map a (p A C), mul_map a (p B C), mul_map a ((p A C).add (p B C)), Multiset.map_add]
  · rw [mul_map a (p A B), rank_map a, rank_map a, rank_map a, ((((P k A).1 B).2 _).2 (p A B)).1]
  · obtain ⟨η, e⟩ := ch χ o
    have y := (tw η (twI (η.pow (-1)) {normPower k 0})).symm
    rw [AutomorphicTensorProduct.TensorLocalData.isobaric_twist_twist_inv, ← e] at y
    exact ⟨_, a.rank _, mul_map a y⟩
  · obtain ⟨η, e⟩ := ch χ o
    exact ⟨_, mul_map a (e ▸ tw η {π} : FunctorialOperations.IsProduct {π} {χ} (twI η {π}))⟩
  · have q := pa k n _ A ((art r A).1 c)
    exact ⟨(rank_map a A).trans q.type.2.2, Multiset.card_map d A ▸ q.cuspidal.trans (Model.semisimple_iff θ r).2, (Formal.s_finite F _ n r c.1).2.1,
      fun r' => (art r' A).trans ((q.classes _).trans (exists_congr fun b => (θ.surjective.forall (p := fun g => r' g = b * r g * b⁻¹)).symm))⟩
  · obtain ⟨ω, -, -, -, e, y⟩ := de k 1 _ {χ} ((art r {χ}).1 c)
    obtain ⟨ρ, v, y⟩ := (pull θ).exists.1 (y n 1 _ (corresponds_one k n))
    rw [twI, Multiset.map_nsmul, ← twI, ((P k _).1 _).1.unique (tw ω _) (CliffordTheory.mul_one P _).symm, ← e rfl, ← art, Multiset.map_nsmul] at y
    exact ⟨ρ, θ.surjective.forall.2 v, y⟩
  · obtain ⟨ω, -, -, -, o, y⟩ := de k 1 _ {χ} ((art r {χ}).1 c)
    obtain ⟨ρ, v, y⟩ := (pull θ).exists.1 (y 1 _ _ ((art r' {χ'}).1 c'))
    obtain rfl : ρ = u := MonoidHom.ext (θ.surjective.forall.2 fun g => Units.ext ((v g).trans (Matrix.ext fun i j => by simp [e, Matrix.mul_apply, Subsingleton.elim i 0])))
    exact (mul_map a (o rfl ▸ (tw ω {χ'}).symm : FunctorialOperations.IsProduct {χ} {χ'} (twI ω {χ'}))).symm ▸ (art ρ _).2 y

end SectionsAndComplements.Close.Gu
