import Gln.Results.AllFields.LawsOfLifts.Steps
import Gln.Results.AllFields.LawsOfLifts.ContinuousClassFunctions
import Gln.Results.AllFields.LawsOfLifts.SatakeElements

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix MulAction
open scoped Classical

namespace SectionsAndComplements.Close.LawsOfLifts
open LocalLanglandsTheory MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.FunctorialOperations MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld Gal)

theorem exists_section {Γ X : Type} [Group Γ] [MulAction Γ X] (γ : Γ) : ∃ (b : X → X) (y q : X → ℤ), ∀ x,
    b (γ⁻¹ • x) = b x ∧ (γ ^ y x)⁻¹ • x = b x ∧ 1 + y (γ⁻¹ • x) = y x + period γ (b x) * q x := by
  let R := orbitRel (Subgroup.zpowers γ) X
  let b (x : X) := (Quotient.mk R x).out
  have eb (x) : b (γ⁻¹ • x) = b x := congrArg Quotient.out (Quotient.sound (s := R) (orbitRel_apply.2 ⟨⟨γ⁻¹, inv_mem (Subgroup.mem_zpowers γ)⟩, rfl⟩))
  have hb (x) : ∃ y : ℤ, γ ^ y • b x = x := by
    obtain ⟨⟨_, y, rfl⟩, e⟩ := orbitRel_apply.1 (R.symm (Quotient.mk_out (s := R) x))
    exact ⟨y, e⟩
  choose y hy using hb
  have dv (x) : (period γ (b x) : ℤ) ∣ -y x + (1 + y (γ⁻¹ • x)) := zpow_smul_eq_iff_period_dvd.1 (by
    rw [_root_.zpow_add, _root_.zpow_neg, mul_smul, inv_smul_eq_iff, hy, _root_.zpow_one_add, mul_smul, ← eb, hy, smul_inv_smul])
  choose q hq using dv
  exact ⟨b, y, q, fun x => ⟨eb x, inv_smul_eq_iff.2 (hy x).symm, eq_add_of_neg_add_eq (hq x)⟩⟩

theorem st_class : St_class := by
  intro k _ s E _ _ n γ φ c cl a a' ha ha' tr
  choose b y q eb hy hq using fun i => exists_section (X := Emb k (E i)) γ
  have conj (u w z : ComplexDualGroup k E n) (e : ∀ i x, u i x * z i (γ⁻¹ • x) = z i x * w i x) : φ ⟨u, γ⟩ = φ ⟨w, γ⟩ :=
    (congrArg φ (eq_mul_inv_of_mul_eq (SemidirectProduct.ext (funext₂ fun i x => (e i x).trans (congrArg (z i x * w i ·) (inv_smul_eq_iff.2 (one_smul (Gal k) x).symm)).symm)
      ((mul_one γ).trans (one_mul γ).symm)))).trans (cl ⟨w, γ⟩ ⟨z, 1⟩ rfl rfl)
  have fix {a : ComplexLGroup k E n} (ha : a.right = γ) (i) (x : Emb k (E i)) : (a ^ period γ x).right • x = x := by rw [right_pow, ha, pow_period_smul]
  have normal {a : ComplexLGroup k E n} (ha : a.right = γ) : φ a = φ ⟨fun i x => (a ^ period γ (b i x)).left i (b i x) ^ q i x, γ⟩ := by
    subst ha
    refine conj a.left _ (fun i x => (a ^ y i x).left i x) fun i x => ?_
    have := congrArg (fun j => (a ^ j).left i x) (hq i x)
    simp only [_root_.zpow_add, _root_.zpow_mul, _root_.zpow_one, _root_.zpow_natCast] at this
    rw [← left_zpow (fix rfl i _), ← congrArg ((_ : ComplexLGroup k E n).left i) (hy i x), ← show (a ^ y i x).right = a.right ^ y i x from map_zpow SemidirectProduct.rightHom a _]
    exact this
  rw [normal ha, normal ha']
  refine class_eq (ψ := fun u => φ ⟨fun i x => u i (b i x) ^ q i x, γ⟩)
    (c.comp (continuous_pi fun i => continuous_pi fun x => (continuous_zpow_GL _).comp ((continuous_apply (b i x)).comp (continuous_apply i)))) (fun u w e => ?_)
    (a := fun i x => (a ^ period γ x).left i x) (b := fun i x => (a' ^ period γ x).left i x) fun i x => FunctorialOperations.AlgebraicSemisimplicity.newton _ _ fun j => ?_
  · choose z hz using fun i x => isConj_iff.1 (e i x).symm
    refine conj _ _ (fun i x => z i (b i x)) fun i x => ?_
    rw [eb, ← hz, conj_zpow, inv_mul_cancel_right]
  · rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← left_pow (fix ha i x), ← left_pow (fix ha' i x), ← pow_mul, ← pow_mul]
    exact tr i x _ (pow_smul_eq_iff_period_dvd.2 (dvd_mul_right _ _))

end SectionsAndComplements.Close.LawsOfLifts
