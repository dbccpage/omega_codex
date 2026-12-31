import Gln.Results.AllFields.WeilFormLifts.Steps
import Gln.Results.AllFields.WeilForm.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField

noncomputable section
namespace SectionsAndComplements.Close.Gr
open MainClauses.ArithmeticGeometry FunctorialLifts
open CharactersWithLocalConditions (Fld Qb)

theorem nonempty_J (F : Type) [Field F] [NumberField F] : Nonempty (Qb ≃+* AlgebraicClosure F) :=
  let ⟨f⟩ := nonempty_algHom ℚ F Qb
  let ⟨_, _, σ, _⟩ := FunctorialLifts.exists_model f.toRingHom
  ⟨(exists_lies σ).choose⟩

theorem s_chart (M : St_move) : St_chart := fun _ _ _ _ 𝒲 W F _ _ J _ E _ _ _ n => by
  refine ⟨?_, fun k _ σ h => ⟨fun w => ?_, ?_⟩⟩
  · obtain ⟨k, _, σ, h⟩ := FunctorialLifts.exists_model (J.symm.toRingHom.comp (algebraMap F _))
    exact ⟨k, inferInstance, σ, fun y => (J.symm_apply_eq.1 (h y)).symm⟩
  · obtain ⟨κ, a, m, -⟩ := M F k σ
    let i : F →+* Qb := J.symm.toRingHom.comp (Algebra.ofId F (AlgebraicClosure F)).toRingHom
    have e : i.comp σ.toRingHom = LocalLanglandsTheory.inc k := RingHom.ext fun y => J.symm_apply_eq.2 (h y).symm
    have mem : (w : 𝒲.W) ∈ 𝒲.sub i := Subgroup.mem_comap.2 (Subgroup.mem_iInf.2 (σ.surjective.forall.2 fun y =>
      (congrArg (fun z : Qb => 𝒲.gal w z = z) (RingHom.congr_fun e y)).mpr (CharactersWithLocalConditions.mem_Gal.1 w.2 y y.2)))
    show Real.log (GeneralLinearForms.MainStatements₂.Weil2.modulus (𝒲.artin i w)⁻¹.out) = _
    rw [a 𝒲 W i w mem, e, ← map_inv, m]
    exact (WeilForm.Modulus.log_inv WeilForm.inputs _ (QuotientGroup.out_eq' _).symm).symm
  · have t (i) : Emb F (E i) := (nonempty_algHom F (E i) _).some
    choose K _ τ q using fun i => FunctorialLifts.exists_model (J.symm.toRingHom.comp (t i).toRingHom)
    have fit (i) (y : K i) : t i (τ i y) = J y := J.symm_apply_eq.1 (q i y)
    have up (i) (a : k) : (((τ i).symm (algebraMap F (E i) (σ a)) : K i) : Qb) = a := J.injective (by rw [← fit, (τ i).apply_symm_apply, (t i).commutes, h a])
    have le (i) : k ≤ K i := fun a m => (congrArg (· ∈ K i) (up i ⟨a, m⟩)).mp (Subtype.prop _)
    have comm (i) (a : k) : τ i (AutomorphicRepresentationsGL.incl (le i) a) = algebraMap F (E i) (σ a) := (τ i).eq_symm_apply.1 (Subtype.ext (up i a).symm)
    exact ⟨K, inferInstance, le, τ, comm, _, (chartOf n h comm).right, (chartOf n h comm).left, ⟨⟨_, rfl⟩⟩⟩

theorem s_tied : St_tied := fun 𝒲 W =>
  let ⟨Λ, D, θ, J, s, _, h, l, c, _⟩ := langlandsGroupDefinitionsAgree_holds.2.2.2
  let ⟨q, Q⟩ := s.weil.quotient 𝒲 W
  ⟨D, l, c, fun k _ => (((WeilForm.result.2.1 𝒲 W).2 Λ D θ q (fun K _ _ => (h K).1) J Q).2 k).imp fun _ w => w.2.2⟩

end SectionsAndComplements.Close.Gr
