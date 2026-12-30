import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Crystallinity
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.ResidualFields

open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility
theorem automorphy_semistable_of_tower (hT : NonPolarizableAndCovers.SplitBaseChangeRefinement) (hD : NonPolarizableAndCovers.CuspFormPointExists) (hL : T.LocalGlobalIwahoriDefinite) (hI : NonPolarizableAndCovers.IwahoriRefinements) : T.AutS := by
  intro l m _ L _ ι wt lo hi hm bf hdeg hwt L' _ h π r tw cs wL att irr lv P hP hl
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hn : 0 < n := by omega
  obtain ⟨-, cm, hcj⟩ := cs
  obtain ⟨rep, B, hB⟩ := att
  have rc : π.IsRegularAlgebraicConjSelfDual := ⟨⟨_, wL⟩, hcj⟩
  have atP : NonPolarizableAndCovers.IsAttachedAlmostEverywhere ι π r := ⟨rep, Crystallinity.ResidualFieldFrobenius.semis irr, AutomorphyLifting.E.CrystallinityTowerBaseChange.ae_frob ι B hB⟩
  have fdL' : FiniteDimensional ℚ L' := inferInstance
  have dg : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → n + 1 ≤ PerfectRingCohomology.deg l L' Q := fun Q hQ hq =>
    (hdeg Q hQ hq).trans (SemistableDeRhamOfLocal.deg_mono h fdL' Q)
  have two : ∀ w ∈ ovP L' l, ∃ τ τ', τ ≠ τ' ∧ NonPolarizableAndCovers.OvT ι τ w ∧ NonPolarizableAndCovers.OvT ι τ' w := by
    intro w hw
    obtain ⟨v⟩ : Nonempty (UnitarySimilitudeShimura.Over L' w) := by
      obtain ⟨Q, hQ, rfl⟩ := CharactersWithLocalConditions.exists_over w
      exact ⟨⟨Q, hQ, rfl⟩⟩
    exact SemistableCompatibility.SphericalLocalComponents.two_of ι v (by have := dg v.P v.max ((UnitarySimilitudeShimura.Cg.nat_over v l).1 hw); omega)
  obtain ⟨k', _, _, h', P', gF, coh', sph', at', lle, tr⟩ := hT L' l ι n π _ r rc wL atP two
  have fdk' : FiniteDimensional ℚ k' := inferInstance
  obtain ⟨w', v', eP, ew⟩ : ∃ w' : Pl k', ∃ v' : UnitarySimilitudeShimura.Over k' w', v'.P = P ∧ w' = (PolarisedDeformation.pt k' P hP).v :=
    ⟨_, ⟨P, hP, rfl⟩, rfl, rfl⟩
  have hw' : w' ∈ ovP k' l := (UnitarySimilitudeShimura.Cg.nat_over v' l).2 (eP ▸ hl)
  have und : AutomorphicTensorProduct.und h' w' = (PolarisedDeformation.pt L' P hP).v := by
    subst ew
    exact IsDedekindDomain.HeightOneSpectrum.ext (AutomorphicTensorProduct.under_eq_placeUnder_of_under (h := h') (w := (PolarisedDeformation.pt k' P hP).v) rfl).symm
  have iw : PolarisedDeformation.HasIwahoriFixedVector π P := by simpa [FramedDeformation.Lvl] using lv P hP hl
  obtain ⟨hP2, fx⟩ := iw
  obtain ⟨α, hα⟩ := (hI L' (PolarisedDeformation.pt L' P hP).v (n + 1) (π.loc _) (Nat.succ_pos n) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π _)).1 fx
  have hα' : NonPolarizableAndCovers.HasIwahoriEigenvector (P'.loc w') α := (tr w' hw').1 α (by rw [und]; exact hα)
  have fix' : AutomorphicRepresentationsGL.Fixes (P'.loc w') (AutomorphicRepresentationsGL.Iw w' (n + 1)) := by
    obtain ⟨-, y, y0, yf, -⟩ := hα'
    exact ⟨y, y0, fun k hk => yf ⟨k, hk⟩⟩
  obtain ⟨lD, D, S, Y, α₂, la, pl, -, -, pg⟩ := hD k' l ι n P' _ r {w'} gF coh' sph' at' fun x hx => by
    rw [Finset.mem_singleton] at hx
    rw [hx]
    exact ⟨hw', fun h2 => gF.spl _ hw' (Finset.mem_singleton.1 h2), fix'⟩
  have dk : n + 1 ≤ PerfectRingCohomology.deg l k' v'.P := eP ▸ (dg P hP hl).trans (SemistableDeRhamOfLocal.deg_mono h' fdk' P)
  obtain ⟨sst, box, -⟩ := hL k' l ι n lD D S {w'} Y _ α₂ r w' v' hn gF dk pl (Finset.mem_singleton_self _) pg
  obtain ⟨M, hM, hb⟩ := box
  have e : loc k' P = loc L' P := SemistableDeRhamOfLocal.loc_eq h' (lle P hP hl)
  show IsSemistableWeightsInRange (n + 1) lo hi L' P r
  refine ⟨SemistableDeRhamOfLocal.semistable_of_loc_eq fdL' e (eP ▸ sst), M, SemistableDeRhamOfLocal.dR_of_loc_eq fdL' e (eP ▸ hM), fun j hj x hx => ?_⟩
  have hx2 := hb j (eP ▸ hj) x hx
  rw [la] at hx2
  simp only at hx2
  have h3 := (hwt (((NonPolarizableAndCovers.emb ι k' j).comp (IntermediateField.inclusion h').toRingHom).comp
    (IntermediateField.inclusion h).toRingHom) (Fin.last n)).1
  have h4 := (hwt (((NonPolarizableAndCovers.emb ι k' j).comp (IntermediateField.inclusion h').toRingHom).comp
    (IntermediateField.inclusion h).toRingHom) 0).2
  push_cast at h4
  constructor <;> omega
end SemistableCompatibility
