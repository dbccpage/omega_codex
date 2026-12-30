import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.JacquetModule
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.NegativeDegreeTraces
import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.SmallParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
section
open scoped Matrix Classical NumberField
open AutomorphicComparison (Rp GLv)
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.IwahoriCuspidalSupport
open EichlerShimuraIwahori.IwahoriOperatorsJacquetModule EichlerShimuraIwahori.CuspidalSupportIwahoriEigenvector

theorem nu_eq (x : WeilDeligneTheory.Pt) (ξ : BaseChangeAndInduction.Chr x) (hu : ∀ t : x.Kˣ, Valued.v (t : x.K) = 1 → (ξ t : ℂ) = 1)
    {ϖ : x.Kˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) (z : ℂ) (hz : (x.q : ℂ) ^ (-z) = ξ ϖ) : ξ = BaseChangeAndInduction.nu x z := by
  have o1 : WeilDeligneTheory.E.F.od ϖ = 1 := WeilDeligneTheory.E.F.ord_eq_iff_valued_eq.2 hϖ
  ext t
  have hu0 : WeilDeligneTheory.E.F.od (t * ϖ ^ (-WeilDeligneTheory.E.F.od t)) = 0 := by
    rw [WeilDeligneTheory.E.F.ord_units_mul₂, WeilDeligneTheory.E.F.ord_units_zpow, o1]; ring
  have e : t = (t * ϖ ^ (-WeilDeligneTheory.E.F.od t)) * ϖ ^ (WeilDeligneTheory.E.F.od t) := by
    rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  have h1 : (ξ (t * ϖ ^ (-WeilDeligneTheory.E.F.od t)) : ℂ) = 1 := hu _ (WeilDeligneTheory.E.F.mem_localUnits_iff_valued.1 (WeilDeligneTheory.E.F.mem_localUnits_iff_ord.2 hu0))
  show (ξ t : ℂ) = (x.q : ℂ) ^ (-(WeilDeligneTheory.E.F.od t : ℂ) * z)
  conv_lhs => rw [e]
  rw [map_mul, Units.val_mul, h1, one_mul, map_zpow, Units.val_zpow_eq_zpow_val, ← hz, ← Complex.cpow_int_mul]
  congr 1; ring

theorem supp_nu (x : WeilDeligneTheory.Pt) {N : ℕ} (ρ : Rp (GLv (Fin N) x.v)) (g : ρ.Good) {α : Fin N → ℂ} (h : NonPolarizableAndCovers.HasIwahoriEigenvector ρ α) :
    ∃ z : Fin N → ℂ, LocalHarmonicAnalysis.LinkedSegments.supp (LocalHarmonicAnalysis.LinkedSegments.cl (x := x) ρ) = Finset.univ.val.map (fun i => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu x (z i))) ∧
      ∀ i, (x.q : ℂ) ^ (-z i) = α i := by
  obtain ⟨hα, y, y0, hy, hev⟩ := h
  have hy' : ∀ k ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ x.v N, ρ.π k y = y := fun k hk => hy ⟨k, iwahori_local_eq_iwahori (w := x.v) ▸ hk⟩
  have hI : y ∈ TameTaylorWilesSystems.Iso ρ.π (TameTaylorWilesSystems.IwahoriSubgroup₃ x.v N)
      (TameTaylorWilesSystems.chB x.v (fun i : Fin N => i.val) (fun (_ : Fin N) (_ : TameTaylorWilesSystems.Fv x.v) => (1 : ℂ))) := by
    rw [borelCharacter_trivial_eq_one, mem_iso]; exact hy'
  have hU : ∀ j ≤ N, NonPolarizableAndCovers.refinementEigenvalue x.v α (NonPolarizableAndCovers.fundamentalCoweight N j) ≠ 0 ∧
      TameTaylorWilesSystems.hkR ρ.π (TameTaylorWilesSystems.IwahoriSubgroup₃ x.v N) (TameTaylorWilesSystems.IwahoriSubgroup₃ x.v N)
        (TameTaylorWilesSystems.chB x.v (fun i : Fin N => i.val) (fun (_ : Fin N) (_ : TameTaylorWilesSystems.Fv x.v) => (1 : ℂ)))
        (TameTaylorWilesSystems.diagonalPowerOnSet (SymplecticTransfer.unif x.v) (TameTaylorWilesSystems.firstS N j)) y = NonPolarizableAndCovers.refinementEigenvalue x.v α (NonPolarizableAndCovers.fundamentalCoweight N j) • y := fun j hj => by
    refine ⟨uEigenvalue_ne_zero_of_refinement_ne_zero hα _, ?_⟩
    have := (TameTaylorWilesSystems.finIdx x.k x.v N (fun i => i.val) (fun i => i.val) (TameTaylorWilesSystems.diagonalPowerOnSet (SymplecticTransfer.unif x.v) (TameTaylorWilesSystems.firstS N j))).1
    rw [borelCharacter_trivial_eq_one, LocallySymmetricDeRham.HeckeIwahoriComparison.heckeOperator_eq_hk_of_fixed ρ _ _ hy', iwahori_local_eq_iwahori, diagonalPowerOnSet_eq_fundamentalCoweight]
    exact hev _ (antitone_fundamentalCoweight₂ N j)
  obtain ⟨ξ, -, hs, hu, hv⟩ := TameTaylorWilesSystems.jac x N ρ (fun _ _ => 1) (SymplecticTransfer.unif x.v) (fun j => NonPolarizableAndCovers.refinementEigenvalue x.v α (NonPolarizableAndCovers.fundamentalCoweight N j)) g
    (fun _ => isTameChar_one₂) isUniformiser_chosen_uniformiser y hI y0 hU
  have hv' : ∀ i, (ξ i (SymplecticTransfer.unif x.v) : ℂ) = α i := fun i => val_eq hα i (hv i)
  choose z hz using fun i => AutomorphicRepresentationsGL.Lc.ex_cpow x (inv_ne_zero (hα i))
  have hz' : ∀ i, (x.q : ℂ) ^ (-z i) = α i := fun i => by rw [Complex.cpow_neg, (hz i).1, inv_inv]
  refine ⟨z, ?_, hz'⟩
  rw [hs]
  exact Multiset.map_congr rfl fun i _ => by
    rw [nu_eq x (ξ i) (fun t ht => hu i t ht) isUniformiser_chosen_uniformiser (z i) ((hz' i).trans (hv' i).symm)]

end RegularReciprocity.IwahoriCuspidalSupport
end
end
section
open scoped NumberField Classical
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (Rp GLv)
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.IwahoriCuspidalSupport
open RegularReciprocity.RestrictedParameterSupport (ptK plK)

theorem sum_sing {α β : Type} (s : Multiset α) (f : α → β) :
    (s.map fun a => ({f a} : Multiset β)).sum = s.map f := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, Multiset.singleton_add]

theorem R_nu (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (x : WeilDeligneTheory.Pt) (z : ℂ) : SolubleTowers.SmallParameters.R (BaseChangeAndInduction.ch (BaseChangeAndInduction.nu x z)) = {AutomorphicRepresentationsGL.Lc.un x z} := by
  rw [← BaseChangeAndInduction.CuspFormLocalComponents₂.cl_triv_tw (ι := Fin 1) (by simp) z, SolubleTowers.SmallParameters.rec_cl S (AutomorphicRepresentationsGL.Lc.good_tw AutomorphicRepresentationsGL.Lc.good_triv z),
    AutomorphicRepresentationsGL.Lc.rec_nu LocalCoefficients.wlf (LocalLanglandsCorrespondence.recs.locP S) (by simp) z]

theorem sup_rec (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (x : WeilDeligneTheory.Pt) {N : ℕ} (ρ : Rp (GLv (Fin N) x.v)) (g : ρ.Good) (hN : 0 < N)
    (z : Fin N → ℂ) (hs : LocalHarmonicAnalysis.LinkedSegments.supp (LocalHarmonicAnalysis.LinkedSegments.cl (x := x) ρ) = Finset.univ.val.map (fun i => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu x (z i)))) :
    SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.rec' x _ ρ) = (Finset.univ.val.map (fun i => AutomorphicRepresentationsGL.Lc.un x (z i)) : WeilDeligneTheory.Par x) := by
  rw [← SolubleTowers.SmallParameters.sum_R S g hN, hs, Multiset.map_map]
  simp only [Function.comp_def, R_nu S]
  exact sum_sing _ _

theorem q_eq (x : WeilDeligneTheory.Pt) : (SymplecticTransfer.qv x.v : ℂ) = (x.q : ℂ) := by
  have : x.q = Ideal.absNorm x.v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, WeilDeligneTheory.Pt.q, GaloisComparison.qq, x.ov]
  rw [this]; simp [SymplecticTransfer.qv]

theorem sat_sh (x : WeilDeligneTheory.Pt) {N : ℕ} (s : ℝ) (z : Fin N → ℂ) :
    SymmetricPowerDeduction.Loc.sat (SymmetricPowerDeduction.Loc.shift s (Finset.univ.val.map (fun i => AutomorphicRepresentationsGL.Lc.un x (z i)) : WeilDeligneTheory.Par x)) =
      Finset.univ.val.map (fun i => (x.q : ℂ) ^ (-z i) * (x.q : ℂ) ^ (-(s : ℂ))) := by
  have hq : (WeilDeligneTheory.locOf x).q ≠ 0 := by
    have := (WeilDeligneTheory.weil.phi x).2.2.1
    unfold WeilDeligneTheory.locOf; dsimp only
    exact_mod_cast (by omega : x.q ≠ 0)
  have e : (Finset.univ.val.map (fun i => AutomorphicRepresentationsGL.Lc.un x (z i)) : WeilDeligneTheory.Par x) = ∑ i, {AutomorphicRepresentationsGL.Lc.un x (z i)} := by
    rw [Finset.sum_eq_multiset_sum]; exact (sum_sing _ _).symm
  rw [SymmetricPowerDeduction.Loc.sat_shift hq, e, AutomorphicRepresentationsGL.Lc.sat_sum, Multiset.map_map]; rfl

theorem supIw_of (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : RegularReciprocity.RestrictedParameterSupport.IwahoriSphericalSupport := by
  intro K _ _ P hP N Q α hN hIw
  have g := BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good Q (plK K P hP)
  obtain ⟨z, hs, hz⟩ := supp_nu (ptK K P hP) (Q.loc (plK K P hP)) g hIw
  have e : SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.Cusp.par (ptK K P hP) Q) =
      (Finset.univ.val.map (fun i => AutomorphicRepresentationsGL.Lc.un (ptK K P hP) (z i)) : WeilDeligneTheory.Par (ptK K P hP)) := sup_rec S _ _ g hN z hs
  rw [SymmetricPowerDeduction.Loc.sup_shift, e]
  refine ⟨SymmetricPowerDeduction.Loc.unr_shift.2 fun a ha => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha; exact AutomorphicRepresentationsGL.Lc.unramified_unramifiedPoint _
  · refine (sat_sh _ _ _).trans ?_
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp only [Function.comp_apply]
    rw [hz i, show (SymplecticTransfer.qv (plK K P hP) : ℂ) = ((ptK K P hP).q : ℂ) from q_eq _, mul_comm]
    congr 1; push_cast; ring_nf

end RegularReciprocity.IwahoriCuspidalSupport
end
end
section
namespace RegularReciprocity.IwahoriCuspidalSupport

theorem supIw : RegularReciprocity.RestrictedParameterSupport.IwahoriSphericalSupport := supIw_of LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal

end RegularReciprocity.IwahoriCuspidalSupport

end
