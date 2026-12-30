import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.CrystallineLifting
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false

noncomputable section
namespace DeRhamReciprocity.N.AttachedRepWeights
variable {p : ℕ} [Fact p.Prime]

theorem mu_eq {m : ℕ} {K : Fld} [NumberField K] (ι : Ql p ≃+* ℂ) {μ : HodgeTateWeightFamily p} {r : Rep (m + 1) (Ol p)}
    {π : Cusp K (Fin (m + 1))} (A : DeRhamReciprocity.Aut K ι (AutomorphyLifting.E.hf (m + 1)) μ r π) {a : (K →+* ℂ) → Fin (m + 1) → ℤ}
    (wa : π.Wt a) (j : Qb →+* Ql p) :
    μ j = Finset.univ.val.map (NonPolarizableAndCovers.exW (a (NonPolarizableAndCovers.emb ι K j))) := by
  have h := A.inf j
  have ee : PolarisedDeformation.rsC K (ι.toRingHom.comp j) = NonPolarizableAndCovers.emb ι K j := rfl
  rw [ee, (wa _).2] at h
  have hinj : Function.Injective (fun y : ℤ => ((AutomorphyLifting.E.hf (m + 1) : ℤ) : ℂ) / 2 - (y : ℂ)) := by
    intro x y hxy
    have : (x : ℂ) = (y : ℂ) := sub_right_injective hxy
    exact_mod_cast this
  apply Multiset.map_injective hinj
  rw [← h, Multiset.map_map]
  congr 1
  funext i
  have hi : i.val ≤ m := by omega
  simp only [Function.comp_apply, NonPolarizableAndCovers.exW, AutomorphicRepresentationsGL.rhoB, AutomorphyLifting.E.hf, Nat.add_sub_cancel]
  push_cast [Nat.cast_sub hi]
  ring

end DeRhamReciprocity.N.AttachedRepWeights
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false

noncomputable section
namespace DeRhamReciprocity.N

theorem crEx_two_of : NonPolarizableAndCovers.GeoPol2 → DeRhamReciprocity.CrystallineOverP₂ → DeRhamReciprocity.JointDensityDichotomy → DeRhamReciprocity.JointDensityByDimension → DeRhamReciprocity.CrystallineExactWeights (fun n => n = 2) := by
  intro hG hC h0 h1 p n _ ι K _ μ r π hn fd A big sph P hP hl
  have hn' : n = 1 + 1 := hn
  subst hn'
  have fdK : FiniteDimensional ℚ K := inferInstance
  have rep : IsRep (Gal K) r := A.att.1
  have irr : Irr (Gal K) (gen r) := (h1 h0 p (1 + 1) (1 + 1) K r r fdK rep rep big).2.1 K le_rfl fdK
  refine ⟨(hC p (1 + 1) ι K μ r π (by norm_num) fd A irr P hP hl (sph P hP hl)).1, ?_⟩
  obtain ⟨a, wa⟩ := FramedDeformation.CrystallineLiftingExtension.ra (by norm_num) ι A
  obtain ⟨-, cm, hcj⟩ := A.conjSelfDual₂
  obtain ⟨-, B, hB⟩ := A.att
  let v : UnitarySimilitudeShimura.Over K (PolarisedDeformation.pt K P hP).v := ⟨P, hP, rfl⟩
  have hw : (PolarisedDeformation.pt K P hP).v ∈ UnitaryTraceFormula.ovP K p := (UnitarySimilitudeShimura.Cg.nat_over v p).2 hl
  have atp : NonPolarizableAndCovers.IsAttachedAlmostEverywhere ι π r := ⟨rep, Crystallinity.ResidualFieldFrobenius.semis irr, AutomorphyLifting.E.CrystallinityTowerBaseChange.ae_frob ι B hB⟩
  have hE : NonPolarizableAndCovers.ExD ι a v.P r := hG K p ι 1 π a r le_rfl ⟨⟨a, wa⟩, hcj⟩ wa atp _ v hw
  have hμ : μ = fun j => Finset.univ.val.map (NonPolarizableAndCovers.exW (a (NonPolarizableAndCovers.emb ι K j))) :=
    funext fun j => DeRhamReciprocity.N.AttachedRepWeights.mu_eq ι A wa j
  rw [hμ]
  exact hE

end DeRhamReciprocity.N

end
end
