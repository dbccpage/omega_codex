import Gln.Results.AllFields.WeilForm.Reduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.WeilForm
open WeilDeligneTheory

theorem s_irreducible : St_irreducible := by
  intro G _ m R ι _ d S i e
  let M : Multiset (G → ℂ) := Finset.univ.val.map fun j => trc ((Units.coeHom _).comp (S j))
  have irr : ∀ a ∈ M, a ∈ IrreducibleCharacters ℂ G := fun a h => by
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 h
    exact ⟨_, (Units.coeHom _).comp (S j), i j, rfl⟩
  have s : M.sum = trc ((Units.coeHom _).comp R) := funext fun g => (Finset.sum_apply g Finset.univ _).trans (e g).symm
  have c : Fintype.card ι = M.card := (Multiset.card_map ..).symm
  rw [c]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [multiset_eq_of_sum_irreducible_eq irr (M' := {trc ((Units.coeHom _).comp R)}) (fun a ha => ⟨_, (Units.coeHom _).comp R, h, Multiset.mem_singleton.1 ha⟩) (s.trans (Multiset.sum_singleton _).symm),
      Multiset.card_singleton]
  · obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 h
    rw [ha] at s irr
    refine irred_of_trace_mem_irreducibleCharacters (ρ := (Units.coeHom _).comp R) ?_
    rw [← s, Multiset.sum_singleton]
    exact irr a (Multiset.mem_singleton_self a)

end SectionsAndComplements.Close.WeilForm
