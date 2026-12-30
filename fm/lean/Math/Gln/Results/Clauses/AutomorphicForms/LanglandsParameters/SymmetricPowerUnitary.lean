import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.HaarMean
import Gln.Functoriality.SmallRank.Statements.Functoriality.ArtinAutomorphy
import Gln.Reciprocity.LocalLanglands.Compatibility.Interface

set_option autoImplicit false

open Matrix Polynomial
open scoped ComplexOrder MatrixOrder

namespace MainClauses.ArithmeticGeometry.Param
open LocalLanglandsTheory

theorem sym_cont (j : ℕ) : Continuous (TotallyRealAndCMFunctoriality.symPowerMatrix j) := by
  let Q (p : LocalLanglandsTheory.Mat 2 → ℂ[X]) : Prop := ∀ i, Continuous fun g => (p g).coeff i
  have mul {p p'} (h : Q p) (h' : Q p') : Q fun g => p g * p' g := fun i => by
    simp only [coeff_mul]
    exact continuous_finsetSum _ fun c _ => (h c.1).mul (h' c.2)
  have pow {p} (h : Q p) (m : ℕ) : Q fun g => p g ^ m := by
    induction m with
    | zero => exact fun i => by simpa using continuous_const
    | succ m ih => simpa only [pow_succ] using mul ih h
  have lin (a : Fin 2) : Q fun g => C (g 0 a) + C (g 1 a) * X := fun i => by
    simp only [coeff_add, coeff_C_mul, coeff_C]
    refine Continuous.add ?_ ((continuous_id.matrix_elem 1 a).mul continuous_const)
    split_ifs
    · exact continuous_id.matrix_elem 0 a
    · exact continuous_const
  exact continuous_matrix fun i l => mul (pow (lin 0) _) (pow (lin 1) _) i

instance instCompactSpaceSU2 : CompactSpace SU2 := by
  have c : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.univ.pi fun _ : Fin 2 => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine isCompact_iff_compactSpace.1 (IsCompact.of_isClosed_subset (X := LocalLanglandsTheory.Mat 2) c ?_ fun g m i _ j _ =>
    mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary (mem_specialUnitaryGroup_iff.1 m).1 i j))
  have e : (specialUnitaryGroup (Fin 2) ℂ : Set (LocalLanglandsTheory.Mat 2)) = {g | g * gᴴ = 1} ∩ {g | g.det = 1} :=
    Set.ext fun g => mem_specialUnitaryGroup_iff.trans (and_congr_left' mem_unitaryGroup_iff)
  rw [e]
  exact (isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_conjTranspose) continuous_const).inter (isClosed_eq continuous_id.matrix_det continuous_const)

instance instIsTopologicalGroupSU2 : IsTopologicalGroup SU2 where
  continuous_inv := continuous_induced_rng.2 continuous_subtype_val.matrix_conjTranspose

theorem sym_unitary (j : ℕ) : ∃ g : GL (Fin (j + 1)) ℂ, ∀ c : SU2, (g.val * TotallyRealAndCMFunctoriality.symPowerMatrix j c.val * g⁻¹.val)ᴴ * (g.val * TotallyRealAndCMFunctoriality.symPowerMatrix j c.val * g⁻¹.val) = 1 := by
  let T : SU2 →* LocalLanglandsTheory.Mat (j + 1) := ⟨⟨fun c => TotallyRealAndCMFunctoriality.symPowerMatrix j c.val, TotallyRealAndCMFunctoriality.symPowerMatrix_one j⟩, fun a b => TotallyRealAndCMFunctoriality.symPowerMatrix_mul j a.val b.val⟩
  obtain ⟨q, pos, fix⟩ := SatoTateMaximalCompact.Compact.exists_form T ((sym_cont j).comp continuous_subtype_val)
  obtain ⟨_, ⟨g, rfl⟩, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 (isStrictlyPositive_iff_posDef.2 pos)
  refine ⟨g, fun c => ?_⟩
  · have e : star (T c) * (star g.val * g.val) * T c = star g.val * g.val := fix c
    show star (g.val * T c * g⁻¹.val) * (g.val * T c * g⁻¹.val) = 1
    calc _ = star g⁻¹.val * (star (T c) * (star g.val * g.val) * T c) * g⁻¹.val := by simp only [star_mul, mul_assoc]
      _ = star (g.val * g⁻¹.val) * (g.val * g⁻¹.val) := by rw [e, star_mul]; simp only [mul_assoc]
      _ = 1 := by rw [Units.mul_inv, star_one, one_mul]

end MainClauses.ArithmeticGeometry.Param
