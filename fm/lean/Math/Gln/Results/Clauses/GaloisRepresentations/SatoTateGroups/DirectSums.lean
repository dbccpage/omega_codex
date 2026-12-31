import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.Steps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.ClassFunctionMeans
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.ArtinSummand
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.ImageClosureProjections

set_option autoImplicit false

noncomputable section

open NumberField Function Matrix
open GeneralLinearForms.MainStatements₂ (unitaryMatrixEigenvalues)

namespace MainClauses.ArithmeticGeometry.Name
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param MainClauses.ArithmeticGeometry.Joint MainClauses.ArithmeticGeometry.Name.Artin
open Lift (U)

namespace Fill

theorem exists_blocks (n m : ℕ) : ∃ s : U n × U m →ₜ* U (n + m), (∀ x, (s x).val = sum x.1.val x.2.val) ∧ Injective s := by
  have st (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ) : star (sum A B) = sum (star A) (star B) := by
    simp [sum, star_eq_conjTranspose, fromBlocks_conjTranspose]
  refine ⟨⟨MonoidHom.mk' (fun x => ⟨sum x.1.val x.2.val, mem_unitaryGroup_iff'.2 (by rw [st, ← Artin.sum_mul, x.1.2.1, x.2.2.1, sum_one])⟩) fun x y => Subtype.ext (Artin.sum_mul _ _ _ _),
    Continuous.subtype_mk (((continuous_subtype_val.comp continuous_fst).matrix_fromBlocks continuous_const continuous_const
      (continuous_subtype_val.comp continuous_snd)).matrix_reindex _ _) _⟩, fun x => rfl, fun x y h => ?_⟩
  have e : sum x.1.val x.2.val = sum y.1.val y.2.val := congrArg Subtype.val h
  have := fromBlocks_inj.1 ((reindex finSumFinEquiv finSumFinEquiv).injective e)
  exact Prod.ext (Subtype.ext this.1) (Subtype.ext this.2.2.2)

theorem mat_sum {D : Datum} {k : CharactersWithLocalConditions.Fld} [NumberField k] {n m : ℕ} {ρ : Rep D k n} {τ : Rep D k m} {ρ' : Rep D k (n + m)} (h : IsSum ρ τ ρ') (z : D.Z) :
    mat ρ' z = sum (mat ρ z) (mat τ z) := by
  rw [mat, mat, mat]
  split
  · exact h _
  · rw [sum, fromBlocks_zero]
    rfl

end Fill

theorem s_plus : St_plus := fun k _ n ℓ _ σ R m T r t => by
  obtain ⟨R', e⟩ := exists_sum R T
  refine ⟨R', geometric_sum e r t, e, fun g => ?_⟩
  rw [phases, phases, phases, ← charpoly_map, ← charpoly_map, ← charpoly_map, e, sum_map _ (map_zero σ.toRingHom), roots_sum, Multiset.map_add]

theorem s_blocks (G : St_generic) : St_blocks := fun D k _ n m ρ τ => by
  have := (G k).1
  have := (G k).2.1
  have := compact_unitary
  obtain ⟨s, val, inj⟩ := Fill.exists_blocks n m
  have sm : IsSum ρ τ (s.comp (ρ.prod τ)) := fun z => val _
  refine ⟨_, sm, fun a b x => ⟨fun t h => ?_, ?_⟩, fun z => ?_, fun γ => ?_⟩
  · rw [Fill.mat_sum sm, (a x).1 t h, (b x).1 t h, sum_one]
  · rw [Fill.mat_sum sm, Fill.mat_sum sm, (a x).2, (b x).2]
  · exact (congrArg (fun M : Matrix _ _ ℂ => M.charpoly.roots) (sm z)).trans (roots_sum _ _)
  · obtain ⟨p, hp, sp⟩ := Fibre.exists_map ((ρ.prod τ).prod γ) ((s.comp (ρ.prod τ)).prod γ) (s.prodMap (.id _)) fun _ => rfl
    obtain ⟨q, hq, sq⟩ := Fibre.exists_map ((ρ.prod τ).prod γ) (ρ.prod γ) ((ContinuousMonoidHom.fst _ _).prodMap (.id _)) fun _ => rfl
    have := compact_image ((ρ.prod τ).prod γ)
    obtain ⟨π, e⟩ := Fill.factor p q ⟨fun u v h => Subtype.ext (inj.prodMap injective_id ((hp u).symm.trans ((congrArg Subtype.val h).trans (hp v)))), sp⟩
    refine ⟨π, fun y => (sq y).elim fun u h => ⟨p u, (e u).trans h⟩, fun z => ?_, fun u => ?_⟩
    · exact (congrArg π (Subtype.ext (hp (toImage _ z)).symm)).trans ((e _).trans (Subtype.ext (hq _)))
    · obtain ⟨u, rfl⟩ := sp u
      rw [e, hp, hq]
      rfl

end MainClauses.ArithmeticGeometry.Name
