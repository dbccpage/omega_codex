import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.TransportAtP
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.FrobeniusFlags
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.Statement
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.UniformiserEmbeddings
section

open scoped TensorProduct Matrix Classical
open PadicHodge Polynomial

namespace SemistableCompatibility.SemistableTwistWeilDeligne
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem semistable_cyclotomic_twist : LowWeightSumCharacters.CyclotomicTwistSemistable p := fun n H ρ ρj j e h => ((PadicHodge.local_admissibility_laws p).twist n H ρ ρj j e).2.1 h

theorem deg_inv {g : Γ p} {f : ℕ} (hd : Deg g 0 f) : Deg g⁻¹ f 0 := fun x hx => by
  have := hd (g⁻¹ x) (by rw [norm_gal]; exact hx)
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, pow_zero, pow_one, norm_sub_rev] at this
  rwa [pow_zero, pow_one]

theorem deg_comp {g g' : Γ p} {f : ℕ} (hd : Deg g 0 f) (hd' : Deg g' 0 f) : Deg (g⁻¹ * g') 0 0 := fun x hx => by
  have a1 := deg_inv hd (g' x) (by rw [norm_gal]; exact hx)
  have a2 := hd' x hx
  rw [pow_zero, pow_one] at a1 a2
  rw [pow_zero, pow_one, pow_one, AlgEquiv.mul_apply, ← sub_add_sub_cancel _ (g' x ^ p ^ f) _]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt a1 a2)

theorem tmap_galois_mul₃ (g h : Γ p) (x : Qp p ⊗[ℤ_[p]] Bst p) :
    algClosureTensorMap (σS (g * h)) x = algClosureTensorMap (σS g) (algClosureTensorMap (σS h) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [algClosureTensorMap, PadicHodge.W.galois_bst_mul]
  | add a b h1 h2 => simp only [map_add, h1, h2]

theorem act_mul {H : Subgroup (Γ p)} {ρ : LRep p n} (hρ : IsRepL H ρ) {g h : Γ p} (hg : g ∈ H) (hh : h ∈ H)
    (W : Matrix (Fin n) (Fin n) (Qp p ⊗[ℤ_[p]] Bst p)) :
    act σS ρ (g * h) W = act σS ρ g (act σS ρ h W) := by
  have e2 : ((ρ h).val.map (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p))).map (algClosureTensorMap (σS g)) =
      (ρ h).val.map (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p)) := by
    ext i j; simp [algClosureTensorMap]
  have e3 : (W.map (algClosureTensorMap (σS h))).map (algClosureTensorMap (σS g)) = W.map (algClosureTensorMap (σS (g * h))) := by
    ext i j; simp [tmap_galois_mul₃]
  rw [act, act, act, Matrix.map_mul, e2, e3, hρ.2.1 g hg h hh, Units.val_mul, Matrix.map_mul, Matrix.mul_assoc]

theorem wd_const {H : Subgroup (Γ p)} {ρ : LRep p n} {r : Γ p → Matrix (Fin n) (Fin n) (Qp p)}
    {N : Matrix (Fin n) (Fin n) (Qp p)} (hs : SSt H ρ) (hw : IsWeilDeligneRepOf H ρ r N) {f : ℕ} {g g' : Γ p} (hg : g ∈ H)
    (hg' : g' ∈ H) (hd : Deg g 0 f) (hd' : Deg g' 0 f) : r g' = r g := by
  have : Nontrivial (Qp p ⊗[ℤ_[p]] Bst p) := PadicHodge.V.nontrivial_tens.2.1
  have hh : g⁻¹ * g' ∈ H := mul_mem (inv_mem hg) hg'
  have dh := deg_comp hd hd'
  have r1 : r (g⁻¹ * g') = 1 := PadicHodge.Z.isWD_eq_one_of_sSt_of_deg_zero hw hs hh dh
  obtain ⟨hR, H', W, -, -, -, -, hF⟩ := hw
  have a0 := hF _ hh 0 0 dh
  simp only [Function.iterate_zero, Matrix.map_id] at a0
  rw [r1, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at a0
  have e1 : act σS ρ g' W.val = act σS ρ g W.val := by
    calc act σS ρ g' W.val = act σS ρ (g * (g⁻¹ * g')) W.val := by rw [mul_inv_cancel_left]
      _ = act σS ρ g (act σS ρ (g⁻¹ * g') W.val) := act_mul hR hg hh _
      _ = act σS ρ g W.val := by rw [a0]
  have a1 := hF g' hg' 0 f hd'
  rw [e1, hF g hg 0 f hd] at a1
  simp only [Function.iterate_zero, Matrix.map_id] at a1
  exact (Matrix.map_injective (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p)).injective)
    (W.isUnit.mul_left_cancel a1).symm

theorem wdFin : LowWeightSumCharacters.WdFin p := by
  intro n f H ρ r N hs hw
  by_cases hex : ∃ g0 ∈ H, Deg g0 0 f
  · obtain ⟨g0, hg0, hd0⟩ := hex
    refine ⟨(r g0).charpoly.roots.toFinset, fun g hg hd μ hμ => ?_⟩
    rw [wd_const hs hw hg0 hg hd0 hd] at hμ
    exact Multiset.mem_toFinset.2 ((mem_roots (Matrix.charpoly_monic _).ne_zero).2 hμ)
  · exact ⟨∅, fun g hg hd => absurd ⟨g, hg, hd⟩ hex⟩

end
end SemistableCompatibility.SemistableTwistWeilDeligne
end
section

open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.LocalGlobalCompatOfFlag

theorem localGlobalIwahoriDefinite_of_flag (hG : NonPolarizableAndCovers.PointsDeRhamInBox) (hR : EichlerShimuraIwahori.RDw) (hF : FrobeniusFlagAtIwahoriPlace) : SemistableCompatibility.T.LocalGlobalIwahoriDefinite := by
  intro k _ _ p _ ι n l D S T Y lam α r w v hn hK hdeg hP hw hpt
  have hwp := (hP.iw w hw).1
  have hbox : NonPolarizableAndCovers.IsDeRhamInWeightBox ι l.a v.P r :=
    hG k p ι n l D S T Y lam α r w v hn hK.bs hP hw (hK.oth w hwp) (hK.two w hwp) hpt
  have hpP : (p : Zb) ∈ v.P := by
    have h : (p : 𝓞 k) ∈ w.asIdeal := hwp
    rw [v.ov, Ideal.mem_comap, map_natCast] at h
    exact h
  obtain ⟨⟨f0, hf0⟩, -⟩ := hR p k w v hpP
  have hα : ∀ i, α w i ≠ 0 := by
    obtain ⟨ρ, -, h⟩ := hpt.pt.iw w hw
    exact h.1
  refine ⟨⟨hbox.choose_spec.1.1, fun j hj => (hF k p ι n l D S T Y lam α r w v hn hK hdeg hP hw hpt j hj f0 hf0).1⟩,
    hbox, ?_⟩
  intro j hj f hf R N g hW hg hd
  obtain ⟨-, hW'⟩ := hF k p ι n l D S T Y lam α r w v hn hK hdeg hP hw hpt j hj f hf
  obtain ⟨-, Y, hY, -⟩ := hW' R N hW
  exact charpoly_map_eq_heckePolynomial ι w (α w) hα (R g) Y (hY g hg hd).1 (hY g hg hd).2

end SemistableCompatibility.LocalGlobalCompatOfFlag

theorem SemistableCompatibility.localGlobalIwahoriDefinite_of_crystalline_points (hP : SemistableCompatibility.LocalGlobalCompatOfFlag.CrystallinePointsAtIwahoriPlace) :
    NonPolarizableAndCovers.GaloisWeightInterpolation → NonPolarizableAndCovers.SphericalPointProperty → NonPolarizableAndCovers.PointsDeRhamInBox → NonPolarizableAndCovers.LargeGapsForceSphericity → NonPolarizableAndCovers.IwahoriRefinements → NonPolarizableAndCovers.Glue → EichlerShimuraIwahori.RDw →
    (∀ (p : ℕ) [Fact p.Prime], PhiModuleTheory.T.ConjugatesConvergeOfTraces p ∧ EichlerShimuraIwahori.CharpolyOfKillingProduct₂ p ∧ EichlerShimuraIwahori.Laws p ∧ EichlerShimuraIwahori.Slope1 p ∧ SemistableCompatibility.T.CrystallineFrobeniusFlagLimit p ∧ SemistableCompatibility.T.Theta p) →
    SemistableCompatibility.T.LocalGlobalIwahoriDefinite := fun _ _ hG _ _ _ hR hA =>
  SemistableCompatibility.LocalGlobalCompatOfFlag.localGlobalIwahoriDefinite_of_flag hG hR (SemistableCompatibility.LocalGlobalCompatOfFlag.frobeniusFlagAtIwahoriPlace_of_seq hG hR (fun p _ => (hA p).2.2.2.2.1)
    (SemistableCompatibility.LocalGlobalCompatOfFlag.seq_of hG hR (fun p _ => (hA p).2.2.1)
      (fun p _ => SemistableCompatibility.LocalGlobalCompatOfFlag.twS_of hR (hA p).2.2.2.2.2 (hA p).2.2.2.1 (hA p).2.2.1) hP))

theorem SemistableCompatibility.localGlobalIwahoriDefinite_of_limF_theta : NonPolarizableAndCovers.GaloisWeightInterpolation → NonPolarizableAndCovers.SphericalPointProperty → NonPolarizableAndCovers.PointsDeRhamInBox → NonPolarizableAndCovers.LargeGapsForceSphericity → NonPolarizableAndCovers.IwahoriRefinements → NonPolarizableAndCovers.Glue → EichlerShimuraIwahori.RDw →
    (∀ (p : ℕ) [Fact p.Prime], PhiModuleTheory.T.ConjugatesConvergeOfTraces p ∧ EichlerShimuraIwahori.CharpolyOfKillingProduct₂ p ∧ EichlerShimuraIwahori.Laws p ∧ EichlerShimuraIwahori.Slope1 p ∧ SemistableCompatibility.T.CrystallineFrobeniusFlagLimit p ∧ SemistableCompatibility.T.Theta p) →
    SemistableCompatibility.T.LocalGlobalIwahoriDefinite := fun hG hM hGe hS hI hGl hR hA =>
  SemistableCompatibility.localGlobalIwahoriDefinite_of_crystalline_points (SemistableCompatibility.LocalGlobalCompatOfFlag.crystallinePointsAtIwahoriPlace_of hG hM hS hI hR (fun p _ => ⟨(hA p).1, (hA p).2.1, (hA p).2.2.1⟩)
    (SemistableCompatibility.HodgeTatePoint.htPt hM hGl) SemistableCompatibility.FrobeniusDegree.degEq) hG hM hGe hS hI hGl hR hA
end
end
