import Gln.Results.AllFields.WeilFormLifts.Steps
import Gln.Results.AllFields.Lifts.InfinitePlaces

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Complex Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace SectionsAndComplements.Close.Gr
open MainClauses.ArithmeticGeometry FunctorialLifts ArchimedeanWeilGroup.WeilGroupStructure ArchimedeanWeilGroup.WeilToGaloisMap
open CharactersWithLocalConditions (Fld Qb)
open ArchimedeanLanglandsParameter (W)
open LocalLanglandsTheory (along inc)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate IdeleClass)
open WeilForm (AtInfinity)
open ComplexEmbedding (IsReal)

namespace Arch

theorem atInfinity_mul {K : Type} [Field K] [NumberField K] {τ : K →+* ℂ} {z z' : ℂ} {c c' : IdeleClass K} (h : AtInfinity τ z c) (h' : AtInfinity τ z' c') :
    AtInfinity τ (z * z') (c * c') := by
  obtain ⟨t, y, ct, e, rfl, rfl⟩ := h
  obtain ⟨t', y', ct', e', rfl, rfl⟩ := h'
  have : ∀ x, t x = t' x := fun x => by
    induction x using InfinitePlace.Completion.induction_on with
    | hp => exact isClosed_eq ct ct'
    | ih b => exact (e (WithAbs.equiv _ b)).trans (e' _).symm
  exact ⟨t, y * y', ct, e, by rw [Units.val_mul, map_mul, this y'], (map_mul _ _ _).symm⟩

section
variable {F : Type} [Field F] (τ : F →+* ℂ)

theorem inducing : IsInducing (toW τ) :=
  ((LinearMap.isClosedEmbedding_of_injective (f := Quaternion.ofComplex.toLinearMap) (LinearMap.ker_eq_bot.2 fun _ _ => coe_inj)).isInducing.units_map
    (f := (Quaternion.ofComplex : ℂ →ₐ[ℝ] _).toRingHom.toMonoidHom)).codRestrict (complexUnitToQuat_mem_weilGroup τ)

theorem continuous {H : Type} [Group H] [TopologicalSpace H] [ContinuousMul H] (μ : W τ →* H) (c : Continuous (μ ∘ toW τ)) : Continuous μ := by
  refine continuous_of_continuousAt_one μ (map_one (toW τ) ▸ ((inducing τ).continuousAt_iff' ?_).1 c.continuousAt)
  have o : IsOpen {w : W τ | w.1.val.re ≠ 0} := isOpen_ne_fun (Quaternion.continuous_re.comp (Units.continuous_val.comp continuous_subtype_val)) continuous_const
  exact Filter.mem_of_superset (o.mem_nhds one_ne_zero) fun w m => (exists_eq_complexUnitToQuat_of_inC ((cases τ w).resolve_right fun j => m j.1)).imp fun _ e => Subtype.ext e.1.symm
end

def value (r : Prop) (x : Quaternion ℝ) : ℂ := if r then (x.re ^ 2 + x.imI ^ 2 - x.imJ ^ 2 - x.imK ^ 2 : ℝ) else ⟨x.re, x.imI⟩

theorem value_C {r r' : Prop} (e : r ↔ r') (u : ℂˣ) : value r (complexUnitToQuat u).val = if r' then u * conj (u : ℂ) else u :=
  if_congr e (by rw [mul_conj, normSq_apply]; simp [sq]) rfl
theorem value_J {r : Prop} (h : r) (u : ℂˣ) : value r (quatJUnit * complexUnitToQuat u).val = -1 * value r (complexUnitToQuat u).val := by
  rw [value, value, ite_eq_left h, ite_eq_left h]
  simp [quatJUnit]
  ring
theorem value_j {r : Prop} (h : r) : value r quatJUnit.val = -1 := by simp [value, h, quatJUnit]

variable {𝒲 : Candidate} {F : Type} [Field F] {J : Qb ≃+* AlgebraicClosure F} {K : Type} [Field K] [Algebra F K] {t : Emb F K} {w w' : Weil 𝒲 J}

theorem mem_sub (f : ∀ y, gal w (t y) = t y) : w.1.2 ∈ 𝒲.sub (J.symm.toRingHom.comp t.toRingHom) :=
  Subgroup.mem_comap.2 (Subgroup.mem_iInf.2 fun y => J.injective ((w.2 _).symm.trans
    ((congrArg w.1.1 (J.apply_symm_apply _)).trans ((f y).trans (J.apply_symm_apply _).symm))))

variable [NumberField K] (H : 𝒲.IsWeil) (θ : AlgebraicClosure F →+* ℂ) {L : Fld} {τ : L ≃+* K}

omit [NumberField K] in
theorem along_eq (fit : ∀ y, t (τ y) = J y) : along (θ.comp J.toRingHom) 1 L = (θ.comp t.toRingHom).comp τ.toRingHom := RingHom.ext fun y => congrArg θ (fit y).symm
omit [NumberField K] in
theorem real_iff (fit : ∀ y, t (τ y) = J y) : IsReal (θ.comp t.toRingHom) ↔ IsReal (along (θ.comp J.toRingHom) 1 L) :=
  along_eq θ fit ▸ (ComplexEmbedding.isReal_comp_iff (f := τ)).symm
include H

theorem artin_mul (f : ∀ y, gal w (t y) = t y) (f' : ∀ y, gal w' (t y) = t y) : artin t (w * w') = artin t w * artin t w' :=
  (congrArg (·⁻¹) ((H.abelian K _).mul _ (mem_sub f) _ (mem_sub f'))).trans (mul_inv _ _)

theorem move (M : St_move) [NumberField L] (fit : ∀ y, t (τ y) = J y) (f : ∀ y, gal w (t y) = t y) (z) :
    AtInfinity (θ.comp t.toRingHom) z (artin t w) ↔ AtInfinity (along (θ.comp J.toRingHom) 1 L) z (𝒲.artin (inc L) w.1.2)⁻¹ := by
  obtain ⟨κ, a, -, -, b⟩ := M K L τ
  have e : (J.symm.toRingHom.comp t.toRingHom).comp τ.toRingHom = inc L := RingHom.ext fun y => J.symm_apply_eq.2 (fit y)
  rw [along_eq θ fit, ← b, map_inv, ← e, ← a 𝒲 H _ _ (mem_sub f)]
  rfl
end Arch
open Arch Weil

theorem s_infMap (M : St_move) : St_infMap := fun _ _ _ _ 𝒲 H F _ _ J k _ σ h θ μ => by
  refine ⟨fun m => ?_, fun ⟨ι, i, c, r⟩ => ?_⟩
  · have art (K : Fld) [NumberField K] (le : k ≤ K) : ∃ t : K →+* ℂ, (IsReal t ↔ IsReal (along (θ.comp J.toRingHom) 1 K)) ∧
        ∀ w, w.1 ∈ W t → AtInfinity (along (θ.comp J.toRingHom) 1 K) (value (IsReal t) w.1.val) (𝒲.artin (inc K) (μ w).1.2)⁻¹ := by
      let _ : Algebra F K := ((IntermediateField.inclusion le).toRingHom.comp σ.symm.toRingHom).toAlgebra
      let t : Emb F K := baseOf h (le := le) (τ := .refl K) fun a => congrArg (IntermediateField.inclusion le) (σ.symm_apply_apply a).symm
      have fit (y) : t (RingEquiv.refl K y) = J y := rfl
      exact ⟨_, real_iff θ fit, fun w o => (move H θ M fit (Infinite.fixed t (m.galois w) o) _).1 (m.artin K t w _ o rfl)⟩
    let ν := (eqv 𝒲 h).symm.toMonoidHom.comp μ
    have i : WeilForm.IsInfMap (θ.comp J.toRingHom) (ν.comp (toW _)) := ⟨(eqv 𝒲 h).symm.continuous.comp (m.cont.comp (inducing _).continuous),
      fun u => AlgEquiv.ext fun z => J.injective (((μ (toW _ u)).2 z).symm.trans (DFunLike.congr_fun (rel_uniq θ (m.galois (toW _ u)) (rel_one_of_inC θ (inC_complexUnitToQuat u))) _)), fun K _ u le => by
        obtain ⟨t, e, a⟩ := art K le
        exact value_C e u ▸ a (toW _ u) (complexUnitToQuat_mem_weilGroup t u)⟩
    refine ⟨_, i, fun w u e => (congrArg μ (Subtype.ext e)).trans ((eqv 𝒲 h).apply_symm_apply _).symm, fun w e => ⟨i, fun z => ?_, ?_, fun u u' q => ?_, fun K _ le re => ?_⟩⟩
    · obtain ⟨g, q⟩ := conj_ex θ (j_not _ (e ▸ w.2))
      obtain rfl := rel_uniq θ (m.galois w) (rel_conj_of_inJ θ (e ▸ ⟨rfl, rfl⟩) q)
      exact (congrArg θ ((μ w).2 z).symm).trans (q _)
    · exact (map_mul ν w w).symm.trans (congrArg ν (Subtype.ext ((congrArg₂ (· * ·) e e).trans j_sq)))
    · obtain rfl : u' = star u := Units.ext q
      exact (map_mul ν w _).symm.trans ((congrArg ν (Subtype.ext ((congrArg (· * _) e).trans ((j_mul u).trans (congrArg (_ * ·) e.symm))))).trans (map_mul ν _ w))
    · obtain ⟨t, q, a⟩ := art K le
      have := a w (e ▸ j_mem t (q.2 re))
      rwa [e, value_j (q.2 re)] at this
  have gC (w u) (e : w.1 = complexUnitToQuat u) : Rel θ w.1 (gal (μ w)) := by
    rw [show gal (μ w) = 1 from AlgEquiv.ext (J.surjective.forall.2 fun z => ((μ w).2 z).trans (congrArg J (by rw [c w u e]; exact DFunLike.congr_fun (i.gal u) z)))]
    exact rel_one_of_inC θ (e ▸ inC_complexUnitToQuat u)
  have gJ (w) (e : w.1 = quatJUnit) : Rel θ w.1 (gal (μ w)) :=
    rel_conj_of_inJ θ (e ▸ ⟨rfl, rfl⟩) (J.surjective.forall.2 fun z => (congrArg θ ((μ w).2 z)).trans ((r w e).gal z))
  have cut {w u} (e : w.1 = quatJUnit * complexUnitToQuat u) : μ w = μ ⟨_, j_mem _ (real e)⟩ * μ (toW _ u) := (congrArg μ (Subtype.ext e)).trans (map_mul μ _ _)
  refine ⟨continuous _ μ (((eqv 𝒲 h).continuous.comp i.cont).congr fun u => (c _ u rfl).symm), fun w => ?_, fun K _ _ _ t w x o e => ?_⟩
  · obtain ⟨u, e⟩ | ⟨u, e⟩ := split w
    · exact gC w u e
    · rw [cut e, map_mul, e]
      exact rel_mul θ (gJ ⟨_, j_mem _ (real e)⟩ rfl) (gC (toW _ u) u rfl)
  subst e
  obtain ⟨L, _, τ, q⟩ := exists_model (J.symm.toRingHom.comp t.toRingHom)
  have fit (y : L) : t (τ y) = J y := J.symm_apply_eq.1 (q y)
  have le : k ≤ L := fun a m => (congrArg (· ∈ L) (J.injective (show J (τ.symm (algebraMap F K (σ ⟨a, m⟩)) : L) = J a by
    rw [← fit, τ.apply_symm_apply, t.commutes, ← h]))).mp (Subtype.prop _)
  have fC (u) := Infinite.fixed t (gC (toW _ u) u rfl) (complexUnitToQuat_mem_weilGroup _ u)
  have aC (u) : AtInfinity _ (value (IsReal (θ.comp t.toRingHom)) (complexUnitToQuat u).val) (artin t (μ (toW _ u))) := (move H θ M fit (fC u) _).2 (by
    rw [value_C (real_iff θ fit), c _ u rfl]
    exact i.artin L u le)
  show AtInfinity _ (value (IsReal (θ.comp t.toRingHom)) w.1.val) _
  obtain ⟨u, e⟩ | ⟨u, e⟩ := split w
  · obtain rfl : w = toW _ u := Subtype.ext e
    exact aC u
  · have re := real (w := ⟨_, o⟩) e
    have fJ := Infinite.fixed t (gJ ⟨_, j_mem _ (real e)⟩ rfl) (j_mem _ re)
    rw [cut e, artin_mul H fJ (fC u), e, value_J re]
    exact atInfinity_mul ((move H θ M fit fJ _).2 ((r _ rfl).artin L le ((real_iff θ fit).1 re))) (aC u)

end SectionsAndComplements.Close.Gr
