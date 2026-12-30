import Gln.Reciprocity.FontaineMazur.Automorphy.EllipticTwists.Galois
import Gln.Reciprocity.FontaineMazur.Automorphy.EllipticTwists.Criterion

open NumberField Filter

namespace FontaineMazurTheory

open Automorphy Automorphy.Completion in
theorem Automorphy.EllipticTwists.automorphic [Borrowed] {F : Type} (Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (induction : RamanujanSelberg.C1 ℚ F) (change : RamanujanSelberg.BaseChangeExists ℚ F) (tensor : SolubleTowers.TensorProductWithTemperedFactor F) (modular : EllipticCurvesAreModular F) :
    PureRepresentationsAreAutomorphic F RamanujanSelberg.Form.IsTemperedAtAlmostAllPlaces := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have : IsAlgClosure ℚ Ω := ⟨‹_›, .trans ℚ F Ω⟩
  refine automorphic_of_irreducible (Ω := Ω) F fun ℓ _ σ _ w τ h irr => ?_
  obtain ⟨Z, bad, hZ, one, induced, twists⟩ := exists_system σ h irr
  have bound : ∃ C, ∀ v, ‖traces Z v‖ ≤ C := exists_bound_of_eventually (C := ‖σ.toRingHom (τ 1)‖) <| hZ.eventually_unitary.mono fun v ⟨card, unit⟩ =>
    (norm_multiset_sum_le _).trans (by rw [card, Multiset.map_congr rfl unit]; simp)
  obtain ⟨f, sat⟩ := exists_form induction change tensor modular (bad := bad ∪ ramifiedPrimes F)
    (fun W ne => (twists W ne).mono (Finset.union_subset_union_left Finset.subset_union_left)) (induced.mono Finset.subset_union_left)
    Finset.subset_union_right bound one
  refine ⟨f, Z, hZ, ?_⟩
  filter_upwards [tendsto_residueChar.eventually (bad ∪ ramifiedPrimes F).eventually_cofinite_notMem,
    tendsto_residueChar.eventually (eventually_cofinite_ne 2), hZ.eventually_unitary] with v good odd unit
  exact sat v good odd fun k => by simpa using unit.2 0 k

theorem automorphyFromEllipticCurves [Automorphy.Borrowed] : AutomorphyFromEllipticCurves :=
  fun F _ _ => Automorphy.EllipticTwists.automorphic (AlgebraicClosure F)

end FontaineMazurTheory
