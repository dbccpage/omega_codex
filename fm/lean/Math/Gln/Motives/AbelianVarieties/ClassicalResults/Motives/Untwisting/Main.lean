import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.BaseChange
import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.GluedVariety
import Gln.Motives.AbelianVarieties.MainTheorems

namespace AbelianMotives.ClassicalResults₂.Hodge
open ShtukaTheory hiding Qbar GalQ
open ShtukaTheory.Abelian

theorem occurs_of_data [Chebotarev] [StateTheory] [ElementFunctorNoiseTheory] [HeightAverageLaws] {M : Moduli 2} {V : WeightOne 2} {e}
    (D : Reference.Data M V e) (le : M.p₁ D.dim_pos ≤ D.v₁.p) (pairing : M.Pairing) (curves : M.HasCurves)
    (base : GluedVarietyUntwist 2) (un : Untwist 2)
    (con : V.Connected) (world : ∀ m : ℕ → Positive.Motive, ∃ W, Works W ∧ ∀ n, (m n).IsPositive W) : V.Occurs := by
  have := curves.germs
  have : Nonempty D.primes := by
    obtain ⟨x, h, pos⟩ := (D.many.and_eventually (Filter.eventually_gt_atTop 0)).exists
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (Nat.cast_pos.1 ((Real.sqrt_pos.2 (Nat.cast_pos.2 pos)).trans_le h))
    classical exact ⟨p, (Finset.mem_filter.1 hp).2⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat D.primes
  obtain ⟨W, ⟨_, _, _, _, _, _⟩, pos⟩ := world fun n => Fixed.motive D (f n)
  have pos : ∀ a, (Fixed.motive D a).IsPositive W := hf.forall.2 pos
  exact occurs_of_glued (Order.glued D W fun _ _ h => ⟨Fixed.fixed_of_positiveAt D pairing
    (fun a => Fixed.positiveAt (pos a) (D.isPrime a) (D.good a) (D.frob a)) h
    (Vectors.traces D (Order.Lifts.factors _ (M.basic D.dim_pos)) le h), Vectors.coacts D le h⟩) base un con

theorem occurs (base : GluedVarietyUntwist 2) (K : Known') (V : WeightOne 2) (con : V.Connected) : V.Occurs := by
  have P : Positivity := fun _ => (Positive.exists_positive modelExists).imp fun _ h => ⟨h.1, h.2.1, fun _ => h.2.2 _⟩
  obtain ⟨M, pairing, curves⟩ := K.moduli
  obtain ⟨W, _⟩ : ∃ W : HeightedPlaceSystem, W.HasScaling := modelExists.imp fun _ h => h.1
  obtain ⟨D, le, -⟩ := Reference.dataExist W M con (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ).toRingHom
    fun h => if p : 0 < 8 * h then M.p₁ p else 0
  refine occurs_of_data D (by rwa [dif_pos D.dim_pos] at le) pairing curves base K.untwist con fun m => ?_
  obtain ⟨W, _, t, pos⟩ := P m
  exact ⟨W, ⟨inferInstance, inferInstance, t, inferInstance, inferInstance, inferInstance⟩, pos⟩

theorem abelianVarieties_of (base : GluedVarietyUntwist 2) (K : Known') : TheoremB 2 ∧ RationalSystemQuaternionicRealization ∧ NewformOccurs ∧ NewformQuaternion :=
  have B := theoremB_of_occurs K.classicalTheorems 2 (occurs base K)
  ⟨B, theoremA_of_theoremB K.classicalTheorems B, newformOccurs_of_theoremB K.classicalTheorems B,
    newformQuaternion_of_theoremB K.classicalTheorems B⟩

theorem abelianVarieties (K : Known') : TheoremB 2 ∧ RationalSystemQuaternionicRealization ∧ NewformOccurs ∧ NewformQuaternion :=
  abelianVarieties_of (u1a 2) K

end AbelianMotives.ClassicalResults₂.Hodge
