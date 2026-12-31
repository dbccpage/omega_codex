import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.InfinityTypes

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open NumberField Filter Matrix Complex

namespace MainClauses.ArithmeticGeometry.Name
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param MainClauses.ArithmeticGeometry.Joint
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob satI)
open AutomorphicRepresentationsGL (chC)

theorem s_realise : St_realise := by
  intro D k _ I n ρ h
  obtain ⟨B, par⟩ := Motivic.exists_sum I ρ
  choose! w hw using (Motivic.iff_typed I par).1 h
  have p := Motivic.part_map (B := B) (g := id) fun π m => Motivic.part_twist I (par.unitary π m) (-(w π / 2))
  rw [Multiset.map_id] at p
  refine ⟨B.map fun π => normTwist (-(w π / 2) : ℝ) π, B, Multiset.forall_mem_map_iff.2 fun π m e z hz => ?_, (congrArg Multiset.sum (Multiset.map_map _ _ _)).trans ((I.par.bijection n).rank B ρ par), p, par⟩
  obtain ⟨x, rfl⟩ := I.par.localMaps.2.2.1 e
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le (ReciprocityAllWeights.GaloisAwayFromEll.inf_twAbs (P := π.f) π.2 _ _).le hz)
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le (ReciprocityAllWeights.GaloisAwayFromEll.infinitesimalCharacter_eq_of_archimedeanParameter _).le hy)
  obtain ⟨zero, j, hj⟩ := hw π m x a ha
  refine ⟨j, ?_⟩
  rw [zero, eq_add_of_sub_eq hj]
  push_cast
  ring

end MainClauses.ArithmeticGeometry.Name
