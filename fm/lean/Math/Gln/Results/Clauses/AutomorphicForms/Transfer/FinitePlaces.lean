import Gln.Results.Clauses.AutomorphicForms.Transfer.IntermediateStatements
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.SatakeParametersWeights
import Gln.Reciprocity.LocalLanglands.Compatibility.LocalGlobal
import Gln.Reciprocity.LocalLanglands.GodementJacquet.TensorCharacter
import Gln.Reciprocity.LocalLanglands.CuspidalSupport.JacquetShalikaBound
import Gln.Reciprocity.LocalLanglands.EulerFactors.RankinSelbergFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.CMFields.GlobalInduction
import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.LocalFactorInductivity
import Gln.Functoriality.SmallRank.AutomorphicForms.SatakeForm.UnramifiedRestriction
import Gln.Functoriality.SmallRank.AutomorphicForms.SatakeForm.UnramifiedInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.EulerPolynomials
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.StrongMultiplicityOne

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise ComplexConjugate

noncomputable section
namespace MainClauses.ArithmeticGeometry.Transfer
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal GalOver)
open AutomorphicTensorProduct (CF Isob dualI twI cf)
open BaseChangeAndInduction (pE ipI cjI twistOrbitSum ov)

namespace Finite

theorem trP_eq_Z (x : Pt) {φ : WeilDeligneTheory.Par x} (h : ∀ a ∈ φ, a.2 = 0) {c : SU2} {t : ℂˣ} (n : ‖(t : ℂ)‖ = 1) (d : Diag c t) (g : GQ) : boundedParameterCharacter x φ g c = WeilDeligneTheory.Z x φ t g := by
  rw [Z_apply, boundedParameterCharacter]
  refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
  rw [GlobalCorrespondence₂.tr_sym _ d, ← inv_eq_conj n, TwistedIrreducibleInvariant, h a ha, WeilDeligneTheory.sg, Units.val_inv_eq_inv_val]
  simp [nrm]

theorem ext_circle {x : Pt} {φ ψ : WeilDeligneTheory.Par x} (h : ∀ t : ℂˣ, ‖(t : ℂ)‖ = 1 → ∀ g ∈ x.W, WeilDeligneTheory.Z x φ t g = WeilDeligneTheory.Z x ψ t g) : φ = ψ := by
  refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.Z_ext fun t g hg => ?_
  have d (ω : WeilDeligneTheory.Par x) : Differentiable ℂ fun z => WeilDeligneTheory.Z x ω (Units.mk0 (exp z) (exp_ne_zero z)) g := by
    simp only [Z_apply]
    refine Root.diff_sum ω (fun a z => TwistedIrreducibleInvariant x a (Units.mk0 (exp z) (exp_ne_zero z)) g) fun a => ?_
    simp only [TwistedIrreducibleInvariant, WeilDeligneTheory.sg, Units.val_inv_eq_inv_val, Units.val_mk0, ← Complex.exp_neg]
    fun_prop
  have e := congrFun (Root.eq_of_axis (d φ) (d ψ) fun r => h _ (norm_exp_ofReal_mul_I r) g hg) (log t)
  have u : Units.mk0 (exp (log t)) (exp_ne_zero _) = t := Units.ext (exp_log t.ne_zero)
  simp only [u] at e
  exact e

variable {k K : Fld} [NumberField k] [NumberField K]

theorem Tg_recF_eq_Z (A : Isob k) (t : ℂˣ) {Q : Ideal (𝓞 Qb)} (hQ : Q.IsMaximal) (g : GQ) :
    AutomorphicRepresentationsGL.CM.TransportedLocalInvariant (fun v => finiteParameter (ptV k v) A) t Q g = WeilDeligneTheory.Z (ptk k Q hQ) (finiteParameter (ptk k Q hQ) A) t g := by
  obtain ⟨w, u, hu, e⟩ := AutomorphicRepresentationsGL.CM.exists_pt k hQ
  rw [AutomorphicRepresentationsGL.CM.Tg_eq_Z_conj _ t hu e]
  refine (Z_bind _ _ _ _ _).trans (Eq.trans ?_ (Z_bind _ _ _ _ _).symm)
  exact congrArg _ (Multiset.map_congr rfl fun π _ => (AutomorphicRepresentationsGL.CM.Tg_eq_Z_conj (AutomorphicRepresentationsGL.CM.fam π.f) t hu e g).symm.trans (AutomorphicRepresentationsGL.CM.Tg_fam_eq_Z_par (LocalCoefficients.Det.parOps compatibilityPrerequisites_holds.supercuspidalCorrespondence₅) π.f t hQ g))

theorem trF_eq_Tg {A : Isob k} (b : TemperedFin A) {c : SU2} {t : ℂˣ} (n : ‖(t : ℂ)‖ = 1) (d : Diag c t) {Q : Ideal (𝓞 Qb)} (hQ : Q.IsMaximal) (g : GQ) :
    finiteParameterCharacter A Q g c = AutomorphicRepresentationsGL.CM.TransportedLocalInvariant (fun v => finiteParameter (ptV k v) A) t Q g :=
  (dif_pos hQ).trans ((trP_eq_Z _ (b Q hQ) n d g).trans (Tg_recF_eq_Z A t hQ g).symm)

theorem unr_ae (A : Isob k) : ∀ᶠ v in cofinite, Unr (finiteParameter (ptV k v) A) ∧ SymmetricPowerDeduction.Loc.sat (finiteParameter (ptV k v) A) = AutomorphicTensorProduct.satI A v := by
  refine (LocalLanglandsTheory.Loc.sph_ae compatibilityPrerequisites_holds A).mono fun v s => ?_
  have u := fun π (m : π ∈ A) => (LocalCoefficients.Det.parOps compatibilityPrerequisites_holds.supercuspidalCorrespondence₅ π.rk (ptV k v) π.f).2.2.2.2.2.1.1 (s π m)
  refine ⟨fun a m => ?_, ?_⟩
  · obtain ⟨π, mπ, m⟩ := Multiset.mem_bind.1 m
    exact u π mπ a m
  · rw [SymmetricPowerDeduction.Loc.sat, finiteParameter, Multiset.map_bind]
    refine Multiset.bind_congr fun π mπ => ?_
    obtain ⟨α, -, e, e'⟩ := PureGeometricRepresentations.hecke_of_unr compatibilityPrerequisites_holds.supercuspidalCorrespondence₅ (u π mπ)
    exact e'.trans e.symm

theorem ne_ae (A : Isob k) : ∀ᶠ v in cofinite, ∀ a ∈ AutomorphicTensorProduct.satI A v, a ≠ 0 :=
  (unr_ae A).mono fun _ u => u.2 ▸ AutomorphicRepresentationsGL.GaloisRepresentationBasics.sat_ne u.1

instance instFiniteEmb : Finite (Emb k K) := by
  have := gal_fi (N := K) inferInstance
  exact Subgroup.finite_quotient_of_finiteIndex

end Finite
open Finite

theorem s_fin : St_fin := fun k K _ _ h A B => by
  refine ⟨fun a b e v w o => ext_circle fun t n g hg => ?_, fun a b e v => ext_circle fun t n g hg => ?_, fun e => ?_, fun e => ?_, fun A' a a' => ?_⟩
  · obtain ⟨c, d⟩ := exists_diag n
    have O := AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver o
    refine Eq.trans ?_ ((Z_res weil O _ t g).trans (restrictConjCharacter_of_mem hg)).symm
    exact (AutomorphicRepresentationsGL.CM.Z_eq_Tg_at_base_prime (fun w => finiteParameter (ptV K w) B) t w g).trans ((trF_eq_Tg b n d (ptV K w).max g).symm.trans ((e _ c g hg).trans
      ((trF_eq_Tg a n d (ptV K w).max g).trans (AutomorphicRepresentationsGL.CM.Tg_eq_Z_conj _ t O.mem O.eq g))))
  · obtain ⟨c, d⟩ := exists_diag n
    let _ := Fintype.ofFinite (Emb k K)
    refine Eq.trans ?_ (AutomorphicRepresentationsGL.CM.Z_indFin h _ t v (reps_out (Gal k) (Gal K)) g).symm
    refine (AutomorphicRepresentationsGL.CM.Z_eq_Tg_at_base_prime (fun v => finiteParameter (ptV k v) A) t v g).trans ((trF_eq_Tg a n d (ptV k v).max g).symm.trans ((e _ c g hg).trans ?_))
    rw [finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun τ _ => trF_eq_Tg b n d (WeilDeligneTheory.max_smul _ (ptV k v).max) _
  · refine ((unr_ae B).and (BaseChangeAndInduction.eventually_placeUnder (h := h) (unr_ae A))).mono fun w ⟨b, a⟩ => ?_
    have o : PlaceLiesOver₆ h (AutomorphicTensorProduct.und h w) w := (BaseChangeAndInduction.placeUnder_eq_iff_comap₂.1 rfl).symm
    obtain ⟨f, hf, -, s⟩ := RamanujanSelberg.UnramifiedParameterRestriction.unramified_restrict_and_satake_eq_map_pow (AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver o) a.1
    have q := (weil.phi (ptV k (AutomorphicTensorProduct.und h w))).2.2
    have ef : f = AutomorphicTensorProduct.fd h w := Nat.pow_right_injective (q.1.trans_eq q.2) (hf.symm.trans (BaseChangeAndInduction.absNorm_eq_absNorm_placeUnder_pow₂ h w))
    rw [← b.2, e _ _ o, s, a.2, ef]
  · filter_upwards [unr_ae A, ne_ae A, (BaseChangeAndInduction.eventually_iff_forall_placesOver (h := h)).1 ((unr_ae B).and ((ne_ae B).and (SolubleTowers.LocalFactorInductivity₂.ram_ae h)))] with v a n b
    refine (BaseChangeAndInduction.eulerPolynomial_eq_finprod_iff_satake_eq_nthRoots n fun w hw => (b w hw).2.1).2 ?_
    rw [← a.2, e, SolubleTowers.LocalFactorInductivity₂.indFin_eq]
    refine (map_sum (Multiset.mapAddMonoidHom _) _ _).trans (Finset.sum_congr rfl fun w hw => ?_)
    have u := BaseChangeAndInduction.mem_placesOver₆.1 hw
    have q : (ptV K w).q = (ptV k v).q ^ AutomorphicTensorProduct.fd h w := by
      rw [(weil.phi (ptV K w)).2.2.2, (weil.phi (ptV k v)).2.2.2, ← u]
      exact BaseChangeAndInduction.absNorm_eq_absNorm_placeUnder_pow₂ h w
    rw [← (b w hw).1.2]
    exact (RamanujanSelberg.UnramifiedParameterInduction.loc (AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver (h := h) (BaseChangeAndInduction.placeUnder_eq_iff_comap₂.1 u).symm) q (b w hw).2.2 _ (b w hw).1.1).2
  · refine AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds compatibilityPrerequisites_holds.inn k A A' ?_
    filter_upwards [a, a', ne_ae A, ne_ae A'] with v e e' n n'
    exact BaseChangeAndInduction.eq_of_eulerPoly_eq n n' (e.trans e'.symm)

end MainClauses.ArithmeticGeometry.Transfer
