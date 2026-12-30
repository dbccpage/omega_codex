import Gln.Reciprocity.RegularWeight.Statements.WeightChange.WeightedSubstitution
import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.IdentityTheorem

noncomputable section
namespace ChangeOfWeight.LoFn

def IsAnalyticJointWeight (O : Type) [CommRing O] (A : Type) [CommRing A] [IsLocalRing A] [Algebra O A] (ϖ : O) (c : ℕ)
    {J : Type} (H : Subgroup (J → Oˣ)) (κ : H →* Aˣ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (w : ι → ℕ) (u : J → Oˣ) (v : J → MvPowerSeries ι O), (∀ i, 0 < w i) →
    (∀ j l, MvPowerSeries.coeff l (v j) ∈ Ideal.span {ϖ ^ (weightedDegree w l + c)}) →
    ∃ k : MvPowerSeries ι A, TateRestrictedSeries.IsRes (IsLocalRing.maximalIdeal A) k ∧ HasWeightedBound (algebraMap O A ϖ) w 0 k ∧
      ∀ (x : ι → O) (y : J → Oˣ), (∀ j, (y j : O) = 1 + TateRestrictedSeries.evF (Ideal.span {ϖ}) (v j) x) →
        ∀ h : u * y ∈ H,
          TateRestrictedSeries.evF (IsLocalRing.maximalIdeal A) k (fun i => algebraMap O A (x i)) = ((κ ⟨u * y, h⟩ : Aˣ) : A)

end ChangeOfWeight.LoFn
