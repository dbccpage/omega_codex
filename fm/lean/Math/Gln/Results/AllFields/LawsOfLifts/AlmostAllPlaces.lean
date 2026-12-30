import Gln.Results.AllFields.LawsOfLifts.TwistedClassFunctions
import Gln.Results.AllFields.BlockLifts.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix
open scoped Classical Pointwise

namespace SectionsAndComplements.Close.LawsOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.FunctorialOperations MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob satI)
open BlockLifts (Splitting twisted)

theorem almostAll : AlmostAll := fun k _ s E _ h => by
  obtain ⟨-, -, -, al, -⟩ := lGroups.2
  obtain ⟨-, -, -, -, -, C, -⟩ := exactLifts.2
  obtain ⟨-, sp, L, -⟩ := BlockLifts.result
  replace sp := sp k s E h
  replace L := L k s E h
  have lift {A : ∀ i, Isob (E i)} {n m} {r : ComplexLGroup k E n →* GL (Fin m) ℂ} (alg : IsAlgebraicLGroupRep r) (rk : ∀ i, AutomorphicTensorProduct.rank (A i) = n i) (S : Splitting k A n) :
      ∃ Y, AutomorphicTensorProduct.rank Y = m ∧ ∀ Y', (IsLiftAlongRepresentation r A Y' ↔ Y' = Y) ∧ (IsComplexLift S.f S.x (r.comp S.β) Y' ↔ Y' = Y) :=
    ((L A n).2 m r ((al k s E h n m r).1 alg) rk).imp fun Y y => ⟨y.1, fun Y' => ⟨⟨fun a => (y.2 S Y').1 (a.2 S), fun e => ⟨rk, fun S' => (y.2 S' Y').2 e⟩⟩, y.2 S Y'⟩⟩
  refine ⟨fun f x m r Y u alg => ?_, fun A n rk => ?_⟩
  · obtain ⟨Z, -, z⟩ := lift alg (fun i => rank_twist ..) ⟨s, _, f, x, sp.1 f x u, .id _, BlockLifts.block_id⟩
    exact (z Y).1.trans (z Y).2.symm
  have ri (S : Splitting k A n) (l v g) : ((S.β.comp (twisted S l v) g).right : GQ) = g.1 :=
    (congrArg _ ((S.isBlockEmbedding.right _).trans (mul_one _))).trans (l.isFin v g).1
  have sat : ∀ᶠ v in cofinite, ∀ (S : Splitting k A n) l g, deg k (ptV k v).P g.1 = -1 → IsSatake h A v (S.β.comp (twisted S l v) g) :=
    (satake_of_character h A).mono fun v H S l => H _ (ri S l v) (((L A n).1 S l).1.fin v)
  obtain ⟨S⟩ := ((sp.2 A).1 n).2 rk
  obtain ⟨l⟩ := (C k _ _ S.f fun j => ⟨h _, S.isSplitting.1 j⟩).2.2.1
  refine ⟨sat.mono fun v H => ⟨H, ⟨_, H S l (⟨_, (weil.phi (ptV k v)).1⟩, 1) (weil.phi (ptV k v)).2.1⟩, fun g p d => ⟨_, Subtype.ext (ri S l v (⟨g, p⟩, 1)), H S l (⟨g, p⟩, 1) d⟩⟩, fun m r alg => ?_⟩
  obtain ⟨Z, rz, z⟩ := lift alg rk S
  have key : ∀ᶠ v in cofinite, ∀ a, IsSatake h A v a → (r a).val.charpoly.roots = satI Z v := by
    filter_upwards [sat, satake_traces (n := n) h A, roots_of_character Z] with v H tr ro a sa
    let g : WW k (ptV k v).P × SU2 := (⟨_, sa.1⟩, 1)
    have e : (S.β.comp (twisted S l v) g).right = a.right := Subtype.ext (ri S l v g)
    refine ro _ sa.1 sa.2.1 _ _ (fun j => (g ^ j).2) fun j => (st_class k s E h n a.right (fun b => ((r b).val ^ j).trace)
      ((continuous_trace_pow j).comp (((al k s E h n m r).1 alg).1.comp (Continuous.prodMk_left a.right))) (fun b c _ _ => ?_) a _ rfl e (tr a _ sa (H S l g sa.2.1) e)).trans ?_
    · rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Units.conj_pow, trace_units_conj]
    · rw [← Units.val_pow_eq_pow_val, ← map_pow, ← map_pow]
      exact ((z Z).2.2 rfl l).1 v (g ^ j)
  refine ⟨⟨Z, (z Z).1.2 rfl, fun Y => (z Y).1.1⟩, fun Y => ⟨fun y => (z Y).1.1 y ▸ ⟨rz, key⟩, fun y => (z Y).1.2 (AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds compatibilityPrerequisites_holds.inn k Y Z ?_)⟩⟩
  filter_upwards [y, key] with v ⟨a, sa, e⟩ H
  exact e.symm.trans (H a sa)

end SectionsAndComplements.Close.LawsOfLifts
