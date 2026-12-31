import Gln.GaussianModel.Ramanujan.Automorphic.Lattice.Level
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
namespace RamanujanBound
open IsLocalRing Module

section
variable (k : Type) [Field k]

def subspaces (d j : ℕ) : ℕ := Nat.card {W : Submodule k (Fin d → k) // finrank k W = j}

variable {k} {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {d i j : ℕ}

theorem card_subspaces (h : finrank k V = d) : Nat.card {W : Submodule k V // finrank k W = j} = subspaces k d j :=
  let e := (finBasisOfFinrankEq k V h).equivFun
  Nat.card_congr <| (Submodule.orderIsoMapComap e).toEquiv.subtypeEquiv fun W => (e.finrank_map_eq W).symm.congr_left

theorem subspaces_symm (h : i + j = d) : subspaces k d i = subspaces k d j := by
  rw [← card_subspaces (V := Dual k (Fin d → k)) (j := j) (by simp)]
  refine Nat.card_congr <| (Subspace.orderIsoFiniteDimensional.toEquiv.trans OrderDual.ofDual).subtypeEquiv fun W => ?_
  have := (Subspace.finrank_add_finrank_dualAnnihilator_eq W).trans (finrank_fin_fun k)
  change _ ↔ finrank k W.dualAnnihilator = j
  omega

theorem subspaces_one [Finite k] : subspaces k d 1 = ∑ i ∈ .range d, Nat.card k ^ i :=
  (Nat.card_congr (Projectivization.equivSubmodule k _).symm).trans (Projectivization.card_of_finrank k _ (finrank_fin_fun k))

end

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
  [Finite (ResidueField O)] {n : ℕ} {A B C : Lat O K n} {d i j : ℕ} {l : ℤ}

variable (O) in
theorem one_lt_residues : 1 < residues O := Finite.one_lt_card

namespace Lat

theorem length_iccIso (h : A ≤ B) (C : Set.Icc A B) : length O (iccIso h C) = index A C.1 := by
  have := length_eq_add_of_exact _ _ (iccIso h C).injective_subtype (iccIso h C).mkQ_surjective (LinearMap.exact_subtype_mkQ _)
  have e : length O (Quot A B ⧸ iccIso h C) = length O (Quot C.1 B) :=
    (Submodule.quotientQuotientEquivQuotient _ _ (Submodule.comap_mono C.2.1)).length_eq
  rw [e, length_add C.2.1 C.2.2, length_eq, length_eq] at this
  exact (WithTop.add_right_cancel (ENat.natCast_ne_top _) this).symm

theorem exists_subspaces (h : A ≤ B) (s : B.scale 1 ≤ A) (e : B.level = A.level + d) :
    ∃ f : Set.Icc A B ≃o Submodule (ResidueField O) (Fin d → ResidueField O), ∀ C, C.1.level = A.level + finrank (ResidueField O) (f C) := by
  have t : IsTorsionBySet O (Quot A B) (maximalIdeal O) := by
    rw [(irreducible_unif O).maximalIdeal_eq, Ideal.span, isTorsionBySet_span_singleton_iff]
    rintro ⟨x⟩
    exact (Submodule.Quotient.mk_eq_zero _).2 (scale_one_le.1 s _ x.2)
  let : Module (ResidueField O) (Quot A B) := t.module
  have : IsScalarTower O (ResidueField O) (Quot A B) := t.isScalarTower
  have onto : Function.Surjective (algebraMap O (ResidueField O)) := residue_surjective
  have dim : finrank (ResidueField O) (Quot A B) = d := by
    have := length_eq A B
    rw [length_eq_of_surjective onto, length_eq_finrank, Nat.cast_inj] at this
    have := level_eq_add h
    omega
  let b := (finBasisOfFinrankEq _ _ dim).equivFun
  let f := (iccIso h).trans (Submodule.orderIsoOfAlgebraMapSurjective onto).symm
  refine ⟨f.trans (Submodule.orderIsoMapComap b), fun C => ?_⟩
  have : length O (f C) = index A C.1 := length_iccIso h C
  rw [length_eq_of_surjective onto, length_eq_finrank, Nat.cast_inj, ← b.finrank_map_eq] at this
  exact this ▸ level_eq_add C.2.1

theorem card_between (h : A ≤ B) (s : B.scale 1 ≤ A) (e : B.level = A.level + d) (e' : l = A.level + j) :
    (between A B l).card = subspaces (ResidueField O) d j := by
  obtain ⟨f, hf⟩ := exists_subspaces h s e
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr <| .trans (.trans (.subtypeEquivRight fun C => ?_) (Equiv.subtypeSubtypeEquivSubtypeInter _ (level · = l)).symm)
    (f.toEquiv.subtypeEquiv fun C => ?_)
  · simp [mem_between, and_assoc]
  · rw [hf, e', add_right_inj, Nat.cast_inj]; rfl

theorem card_lines (h : A ≤ B) (s : B.scale 1 ≤ A) (e : B.level = A.level + d) (e' : l = A.level + 1) :
    (between A B l).card = ∑ i ∈ .range d, residues O ^ i := (card_between h s e e').trans subspaces_one

theorem card_hyperplanes (h : A ≤ B) (s : B.scale 1 ≤ A) (e : B.level = A.level + d) (e' : l = B.level - 1) :
    (between A B l).card = ∑ i ∈ .range d, residues O ^ i := by
  cases d with
  | zero => exact Finset.card_eq_zero.2 <| Finset.eq_empty_of_forall_notMem fun C m => by
              obtain ⟨p, -, q⟩ := mem_between.1 m
              have := level_mono p
              omega
  | succ d => rw [card_between h s e (j := d) (by omega), subspaces_symm rfl, subspaces_one, residues]

theorem card_up : (up j A).card = subspaces (ResidueField O) n j :=
  card_between (by simpa using scale_anti (A := A) (a := -1) (b := 0) (by simp)) (by simp) (by simp) rfl

theorem sum_up_comm {M : Type*} [AddCommMonoid M] (f : Lat O K n → M) (i j : ℕ) (A : Lat O K n) :
    ∑ B ∈ up i A, ∑ C ∈ up j B, f C = ∑ B ∈ up j A, ∑ C ∈ up i B, f C := by
  have key (i j : ℕ) : ∑ B ∈ up i A, ∑ C ∈ up j B, f C = ∑ C ∈ between A (A.scale (-2)) (A.level + (i + j)),
      (between (A ⊔ C.scale 1) (A.scale (-1) ⊓ C) (A.level + i)).card • f C := by
    simp only [← Finset.sum_const]
    refine Finset.sum_comm' fun B C => ?_
    have : B ≤ A.scale (-1) → C ≤ B.scale (-1) → C ≤ A.scale (-2) := fun p q => q.trans (by simpa [scale_le_iff])
    simp only [up, mem_between, sup_le_iff, le_inf_iff, scale_le_iff]
    grind
  rw [key, key, add_comm (j : ℤ)]
  refine Finset.sum_congr rfl fun C m => congrArg (· • f C) ?_
  by_cases l : A ⊔ C.scale 1 ≤ A.scale (-1) ⊓ C
  · have s : (A.scale (-1) ⊓ C).scale 1 = A ⊓ C.scale 1 := by simp [scale_inf]
    have s' := s.trans_le inf_le_sup
    have e := level_sup_add_inf A (C.scale 1)
    rw [← s, level_scale, level_scale, (mem_between.1 m).2.2] at e
    generalize A ⊔ C.scale 1 = X, A.scale (-1) ⊓ C = Y at l s' e
    by_cases h : X.level ≤ A.level + i ∧ X.level ≤ A.level + j
    · obtain ⟨a, ha⟩ := Int.le.dest h.1
      obtain ⟨b, hb⟩ := Int.le.dest h.2
      rw [card_between l s' (d := a + b) (by omega) ha.symm, card_between l s' (d := a + b) (by omega) hb.symm, subspaces_symm rfl]
    · refine congrArg _ (Finset.ext fun B => ?_)
      simp only [mem_between, and_congr_right_iff]
      intro p q
      have := level_mono p
      have := level_mono q
      omega
  · simp only [between, Finset.Icc_eq_empty l, Finset.filter_empty]

end Lat
end RamanujanBound
