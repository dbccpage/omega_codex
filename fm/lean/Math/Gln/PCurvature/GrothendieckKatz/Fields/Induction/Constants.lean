import Gln.PCurvature.GrothendieckKatz.Basic.Derivations

noncomputable section

open Polynomial

namespace GrothendieckKatz.Induction

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

def constants (D : Derivation k Ω Ω) : IntermediateField k Ω where
  carrier := {z | D z = 0}
  mul_mem' {a b} (ha : D a = 0) (hb : D b = 0) := by simp [ha, hb]
  add_mem' {a b} (ha : D a = 0) (hb : D b = 0) := by simp [ha, hb]
  algebraMap_mem' := D.map_algebraMap
  inv_mem' a (ha : D a = 0) := by simp [Derivation.leibniz_inv, ha]

theorem mem_constants {D : Derivation k Ω Ω} {z : Ω} : z ∈ constants D ↔ D z = 0 := Iff.rfl

@[simp]
theorem apply_constants (D : Derivation k Ω Ω) (z : constants D) : D z.1 = 0 := z.2

def overConstants (D : Derivation k Ω Ω) : Derivation (constants D) Ω Ω where
  toFun := D
  map_add' := map_add D
  map_smul' c z := by
    change D (c.1 * z) = c.1 * D z
    simp
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

def restrictConstants {D E : Derivation k Ω Ω} (h : Function.Commute D E) :
    Derivation k (constants D) (constants D) where
  toFun z := ⟨E z.1, by rw [mem_constants, h z.1, apply_constants, map_zero]⟩
  map_add' a b := Subtype.ext (map_add E a.1 b.1)
  map_smul' c a := Subtype.ext (E.map_smul c a.1)
  map_one_eq_zero' := Subtype.ext E.map_one_eq_zero
  leibniz' a b := Subtype.ext (E.leibniz a.1 b.1)

theorem mem_constants_of_isAlgebraic [CharZero k] {D : Derivation k Ω Ω} {z : Ω}
    (h : IsAlgebraic (constants D) z) : z ∈ constants D := by
  obtain ⟨Q, hQ, hQ'⟩ := exists_simple_root (algebraMap (constants D) Ω).injective h
  simpa [mem_constants, hQ'] using derivation_aeval D hQ

instance isAlgClosed_constants [CharZero k] [IsAlgClosed Ω] (D : Derivation k Ω Ω) :
    IsAlgClosed (constants D) := by
  refine IsAlgClosed.of_exists_root _ fun Q _ hQ => ?_
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero Ω Q (degree_pos_of_irreducible hQ).ne'
  refine ⟨⟨z, mem_constants_of_isAlgebraic ⟨Q, hQ.ne_zero, hz⟩⟩,
    (algebraMap (constants D) Ω).injective ?_⟩
  rw [map_zero, ← aeval_algebraMap_apply_eq_algebraMap_eval]
  exact hz

variable {d : ℕ}

theorem commute_dual [CharZero k] {x : Fin d → Ω} {D : Fin d → Derivation k Ω Ω}
    (hx : IsTranscendenceBasis k x) (hD : IsDual x D) (i j : Fin d) :
    Function.Commute (D i) (D j) :=
  fun z => sub_eq_zero.1 (Derivation.congr_fun (lie_dual hx hD i j) z)

variable {x : Fin (d + 1) → Ω} {D : Fin (d + 1) → Derivation k Ω Ω}

def otherVariables (hD : IsDual x D) (i : Fin d) : constants (D 0) :=
  ⟨x i.succ, mem_constants.2 ((hD 0 i.succ).trans (if_neg (Fin.succ_ne_zero i).symm))⟩

theorem isAlgebraic_adjoin_constants (hx : IsTranscendenceBasis k x) (hD : IsDual x D) (z : Ω) :
    IsAlgebraic (Algebra.adjoin (constants (D 0)) {x 0}) z := by
  let S := Algebra.adjoin (constants (D 0)) {x 0}
  have hmem : ∀ i, x i ∈ S := Fin.cases (Algebra.self_mem_adjoin_singleton _ _)
    fun i => S.algebraMap_mem (otherVariables hD i)
  have hle : Algebra.adjoin k (Set.range x) ≤ S.restrictScalars k :=
    Algebra.adjoin_le (Set.range_subset_iff.2 hmem)
  exact (hx.isAlgebraic.isAlgebraic z).tower_top_of_subalgebra_le hle

variable [CharZero k]

theorem isTranscendenceBasis_otherVariables (hx : IsTranscendenceBasis k x) (hD : IsDual x D) :
    IsTranscendenceBasis k (otherVariables hD) := by
  have hind : AlgebraicIndependent k (otherVariables hD) :=
    .of_comp (constants (D 0)).val (hx.1.comp Fin.succ (Fin.succ_injective d))
  have : Algebra.Transcendental (constants (D 0)) Ω :=
    ⟨⟨x 0, fun h => by simpa [mem_constants, hD 0 0] using mem_constants_of_isAlgebraic h⟩⟩
  refine hind.isTranscendenceBasis_of_trdeg_le_of_finite (Cardinal.add_one_le_add_one_iff.1 ?_)
  calc Algebra.trdeg k (constants (D 0)) + 1
      ≤ Algebra.trdeg k (constants (D 0)) + Algebra.trdeg (constants (D 0)) Ω :=
        add_le_add le_rfl (Cardinal.one_le_iff_pos.2 (trdeg_pos _ _))
    _ ≤ Algebra.trdeg k Ω := trdeg_add_le
    _ = Cardinal.mk (Fin d) + 1 := by simp [← hx.cardinalMk_eq_trdeg]

theorem isDual_otherVariables (hx : IsTranscendenceBasis k x) (hD : IsDual x D) :
    IsDual (otherVariables hD) fun i => restrictConstants (commute_dual hx hD 0 i.succ) := by
  refine fun i j => Subtype.ext ((hD i.succ j.succ).trans ?_)
  by_cases h : i = j <;> simp [h]

end GrothendieckKatz.Induction
