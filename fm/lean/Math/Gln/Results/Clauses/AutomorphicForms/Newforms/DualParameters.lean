import Gln.Results.Clauses.AutomorphicForms.Newforms.UnitaryTrickEigenvalues
import Gln.Results.Clauses.LFunctions.RankinSelberg.RiemannHypothesis
import Gln.GaussianModel.RankTwo.CombinedTheorems

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace MainClauses.ArithmeticGeometry.Newform
open LocalLanglandsTheory WeilDeligneTheory GeneralLinearForms.MainStatements₂.Classical2
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob)

namespace Dual

variable {k : Fld} [NumberField k]

theorem power_sum (G : LanglandsGroup) {B : Isob k} (u : AutomorphicTensorProduct.Unit B) {v : AutomorphicTensorProduct.Pl k} (s : AutomorphicTensorProduct.SphI B v) (m : ℕ) :
    finiteParameterCharacter B (ptV k v).P (Phi (ptV k v).k (ptV k v).P ^ m) 1 = ((AutomorphicTensorProduct.satI B v).map (· ^ m)).sum := by
  obtain ⟨U, S⟩ := Loc.unr compatibilityPrerequisites_holds u s
  have ph := weil.phi (ptV k v)
  have e : finiteParameterCharacter B (ptV k v).P = boundedParameterCharacter (ptV k v) (finiteParameter (ptV k v) B) := (Small.at_pt (ptV k v) B).2.1
  have hd : -deg (ptV k v).k (ptV k v).P (Phi (ptV k v).k (ptV k v).P ^ m) = m := by
    rw [← zpow_natCast, weil_deg_zpow₃ weil (ptV k v) ph.1, ph.2.1]; ring
  rw [e, ← S, boundedParameterCharacter, SymmetricPowerDeduction.Loc.sat, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
  obtain ⟨a0, a1⟩ : a.1.2 = 0 ∧ IsUnramifiedIrreducible a.1.1 := U a ha
  rw [a0, CircleWeights₂.tr_tri 0 _ (by simp), a1.val weil (ptV k v) (pow_mem ph.1 m), hd]
  show _ = (a.1.1.1 (Phi (ptV k v).k (ptV k v).P) * (((locOf (ptV k v)).q : ℝ) : ℂ) ^ (-((a.2 : ℝ) : ℂ))) ^ m
  rw [Pairs.bounded G u v a ha]
  simp

theorem frob (x : Pt) : CharactersWithLocalConditions.IsFrob x.k x.P (Phi x.k x.P)⁻¹ := by
  obtain ⟨mem, deg, -⟩ := weil.phi x
  have add := weil.mul x _ (inv_mem mem) _ mem
  rw [inv_mul_cancel, (weil.ker x 1 (one_mem _)).1.2 (one_mem _), deg] at add
  exact (weil.ker x _ (inv_mem mem)).2.1 (by omega)

omit [NumberField k] in
theorem mem_gal (e : k ≃+* ℚ) (g : GQ) : g ∈ CharactersWithLocalConditions.Gal k := by
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  have : x = ((e ⟨x, hx⟩ : ℚ) : Qb) := by
    have := eq_ratCast ((algebraMap k Qb).comp e.symm.toRingHom) (e ⟨x, hx⟩)
    exact (congrArg (algebraMap k Qb) (e.symm_apply_apply ⟨x, hx⟩)).symm.trans this
  rw [this, map_ratCast]

theorem exists_res {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] (ι : E →+* Qb) : ∃ res : GQ →* Gal(E/ℚ), ∀ g x, ι (res g x) = g (ι x) := by
  let := ι.toAlgebra
  have : IsScalarTower ℚ E Qb := .of_algebraMap_eq' (Subsingleton.elim _ _)
  exact ⟨AlgEquiv.restrictNormalHom E, fun g x => AlgEquiv.restrictNormal_commutes g E x⟩

end Dual
open _root_.MainClauses.ArithmeticGeometry.Newform.Dual

theorem dual_of (G : LanglandsGroup) (S : StrongArtin) : St_dual := by
  rintro k _ ⟨e⟩ one A β uniq two E _ _ _ r a hr ι g σ hσ
  obtain ⟨res, hres⟩ := exists_res ι
  obtain ⟨s, tr, un⟩ := Dual.unitary r
  obtain rfl : σ = res g := AlgEquiv.ext fun x => ι.injective ((hσ x).trans (hres g x).symm)
  have art : LocalLanglandsTheory.IsArtin ((s.comp res).comp (CharactersWithLocalConditions.Gal k).subtype) := by
    refine ⟨fun g => un _, ι.toRatAlgHom.fieldRange, (AlgEquiv.ofInjectiveField ι.toRatAlgHom).toLinearEquiv.finiteDimensional, fun g hg => ?_⟩
    have : res g = 1 := AlgEquiv.ext fun x => ι.injective ((hres g x).trans ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ ⟨x, rfl⟩))
    show s (res g) = 1
    rw [this, map_one]
  obtain ⟨B, u, M, -⟩ := S k 2 _ art
  have fin (P : Ideal (𝓞 Qb)) (c) (g : GQ) (hP : P.IsMaximal) (hg : g ∈ WW k P) := (M.1 P c ⟨g, mem_gal e g⟩ hP hg).trans (tr (res g))
  obtain rfl : B = A := by
    refine uniq B u ?_
    filter_upwards [two, Loc.sph_ae compatibilityPrerequisites_holds B] with v c sph
    have max := (ptV k v).max
    have ov : (ptV k v).P.under (𝓞 k) = v.asIdeal := (ptV k v).ov
    have fr : ∀ x, (Phi k (ptV k v).P)⁻¹ • x - x ^ Nat.card (𝓞 k ⧸ (ptV k v).P.under (𝓞 k)) ∈ (ptV k v).P := (frob (ptV k v)).2
    rw [ov] at fr
    obtain ⟨h, hβ⟩ := (hr (nm v) ((ptV k v).P.comap (RingOfIntegers.mapRingHom ι)) (one.1 v).1 (Ideal.comap_isPrime _ _) (by
      have := (one.1 v).2
      have := ov.ge this
      rw [Ideal.mem_comap, map_natCast] at this ⊢
      exact this)).2 (res (Phi k (ptV k v).P)⁻¹) fun x => by
        have i : RingOfIntegers.mapRingHom ι (res (Phi k (ptV k v).P)⁻¹ • x) = (Phi k (ptV k v).P)⁻¹ • RingOfIntegers.mapRingHom ι x :=
          Subtype.ext (hres _ x.1)
        rw [Ideal.mem_comap, map_sub, map_pow, i]
        exact fr _
    rw [← hβ] at c ⊢
    rw [← roots_top _ _ h c]
    refine roots_two _ _ fun m => ?_
    rw [← power_sum G u sph m]
    refine Eq.trans ?_ (fin _ 1 _ max (pow_mem (weil.phi (ptV k v)).1 m)).symm
    rw [← Units.val_pow_eq_pow_val, ← map_pow, ← map_pow, inv_pow, map_inv res]
    rfl
  refine ⟨fun P c => fin P c g, fun τ z => ⟨(M.2 τ z).1, fun h => ((M.2 τ z).2 ⟨g, mem_gal e g⟩ h).trans ((tr (res g)).trans ?_)⟩⟩
  have : g * g = 1 := AlgEquiv.ext fun x => τ.injective (by rw [AlgEquiv.mul_apply, h, h, conj_conj]; rfl)
  rw [← map_inv res, inv_eq_of_mul_eq_one_right this]

theorem s_dual : St_dual := dual_of (Collection.Top.langlandsGroup.2.1.imp fun _ h => h.1) Collection.Top.langlandsGroup.2.2.strongArtin

end MainClauses.ArithmeticGeometry.Newform
