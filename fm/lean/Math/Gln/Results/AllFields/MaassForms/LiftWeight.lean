import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.MaassForms.IwasawaDecomposition

set_option autoImplicit false

open NumberField Filter Matrix Complex
open NumberField.mixedEmbedding (normAtPlace mixedSpaceOfRealSpace)
open scoped Classical ComplexConjugate

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence
open RamanujanSelberg (G lie uni blockScalarDiagonal Blk emb)
open AutomorphicRepresentation (InfiniteAdeleSpace jArch finiteAdelicInclusion SmFin UnitaryMatrices height rt)
open FlathDecomposition (RealPlace ComplexPlace realPlaceEmbedding₂ complexPlaceAdelicEmbedding)
open GeneralLinearForms.MainStatements₂.Spectrum (infPart IsSmooth)

namespace Geo
variable {F : Type} [Field F] [NumberField F]
open FlathDecomposition.Groups (pR complexPlaceProjection₂ jRe_eq jCo_eq emb_mem iR_map_star iC_map_star pR_apply_eq_fst)
open AutomorphicRepComparison.Z.P (iR iC realPlaceInclusion_apply₂ iC_eq_zero_single)
open RamanujanSelberg.AdelicModelIsomorphism (map_emb_one map_emb_self)

theorem infPart_jArch (b : Basic F 2) (h : GL (Fin 2) (InfiniteAdeleSpace F)) : infPart (jArch h) = h := by
  have := (b.parts.2.1 h 1).1
  rwa [map_one, mul_one] at this
theorem infPart_jAf (b : Basic F 2) (y : GL (Fin 2) (AutomorphicRepresentation.FiniteAdeleRingOf F)) : infPart (finiteAdelicInclusion y) = 1 := by
  have := (b.parts.2.1 1 y).1
  rwa [map_one, one_mul] at this
theorem up_mul (b : Basic F 2) (χ : GL (Fin 2) (InfiniteAdeleSpace F) → ℂ) (g : G F 2) (h : GL (Fin 2) (InfiniteAdeleSpace F)) : up χ (g * jArch h) = χ (infPart g * h) := by
  show χ (infPart (g * jArch h)) = _
  rw [map_mul, infPart_jArch b]
theorem openLevel (b : Basic F 2) (χ : GL (Fin 2) (InfiniteAdeleSpace F) → ℂ) : OpenLevel (up χ) := by
  have e : {y | rt (finiteAdelicInclusion y) (up χ) = up χ} = Set.univ := Set.eq_univ_of_forall fun y => funext fun g => by
    show χ (infPart (g * finiteAdelicInclusion y)) = χ (infPart g)
    rw [map_mul, infPart_jAf b, mul_one]
  rw [OpenLevel, e]
  exact isOpen_univ

variable (k : RealPlace F → ℤ) (f : Pt F → ℂ)
theorem lift_section {p : Pt F} (hp : p ∈ upper) {s : GL (Fin 2) (InfiniteAdeleSpace F)} (hs : IsSection p s) {g : GL (Fin 2) (InfiniteAdeleSpace F)} (hg : Positive g) :
    lift k f (g * s) = slash k f g p := by
  rw [← lift_left k f hg, lift, ite_eq_left (section_pos hp hs), slash_tri k _ (by rw [hs]; rfl) (by rw [hs]; rfl), section_act hp hs]
theorem lift_fix {κ : GL (Fin 2) (InfiniteAdeleSpace F)} (pos : Positive κ) (h : act κ (0, 1) = (0, 1)) (g : GL (Fin 2) (InfiniteAdeleSpace F)) :
    lift k f (g * κ) = (∏ w, ph κ (0, 1) w ^ (-k w)) * lift k f g := by
  by_cases hg : Positive g
  · rw [← lift_left k f hg, lift, lift, ite_eq_left pos, ite_eq_left hg, slash_eq k _ κ, h]
  · rw [lift, lift, ite_eq_right hg, ite_eq_right (mt (pos_right pos g).1 hg), mul_zero]
theorem lift_scalar_mul (z : (InfiniteAdeleSpace F)ˣ) (g : GL (Fin 2) (InfiniteAdeleSpace F)) : lift k f (blockScalarDiagonal 2 z * g) = (∏ w, (SignType.sign (z.val.1 w) : ℂ) ^ k w) * lift k f g := by
  rw [← mul_scalarDiagonal_comm, lift_fix k f (positive_diagonal_two z) (act_scalarDiagonal z _)]
  refine congrArg (· * _) (Finset.prod_congr rfl fun w _ => ?_)
  rw [unitaryCocycle_scalarDiagonal, ← _root_.inv_zpow']
  rcases sign_cases z w with h | h <;> simp [h]
omit [NumberField F] in
theorem phase_of_mem_maximalCompact {κ : GL (Fin 2) (InfiniteAdeleSpace F)} (h : κ ∈ UnitaryMatrices 2 (InfiniteAdeleSpace F)) (w : RealPlace F) :
    ph κ (0, 1) w = (GeneralLinearGroup.map (pR w) κ 1 1 : ℝ) + (GeneralLinearGroup.map (pR w) κ 1 0 : ℝ) * I := by
  rw [unitaryCocycle_eq, denominator_of_mem_maximalCompact h, ev_re w (κ 1 0), ev_re w (κ 1 1)]
  simp [pR_apply_eq_fst]
omit [NumberField F] in
theorem pos_iff (κ : GL (Fin 2) (InfiniteAdeleSpace F)) : Positive κ ↔ ∀ w, 0 < (GeneralLinearGroup.map (pR w) κ).val.det :=
  forall_congr' fun w => by rw [← pR_apply_eq_fst, (pR w).map_det]; rfl

theorem weighted (b : Basic F 2) : Weighted k (up (lift k f)) := by
  refine ⟨fun w θ => funext fun g => ?_, fun w κ h g => ?_, fun z hz => funext fun g => ?_⟩
  · have m := emb_mem _ (iR_map_star w) (rot_mem θ)
    have s := map_emb_self (iR w) (pR w) (fun x => by simp [pR_apply_eq_fst, realPlaceInclusion_apply₂]) (rot θ)
    have o (v) (c : v ≠ w) := map_emb_one (iR w) (pR v) (fun x => by simp [pR_apply_eq_fst, realPlaceInclusion_apply₂, c]) (rot θ)
    have pos : Positive (emb (iR w) (rot θ)) := (pos_iff _).2 fun v => by
      by_cases c : v = w
      · subst c
        rw [s]
        show 0 < det !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]
        rw [det_fin_two_of]
        linarith [Real.cos_sq_add_sin_sq θ]
      · simp [o v c]
    rw [rt, jRe_eq, up_mul b, lift_fix k f pos (act_basePoint_of_mem_maximalCompact m), Finset.prod_eq_single w (fun v _ c => by rw [phase_of_mem_maximalCompact m, o v c]; simp) (by simp), phase_of_mem_maximalCompact m, s]
    refine congrArg (· * _) ?_
    have e : ((rot θ 1 1 : ℝ) : ℂ) + (rot θ 1 0 : ℝ) * I = exp (-θ * I) := by
      show ((Real.cos θ : ℝ) : ℂ) + (-Real.sin θ : ℝ) * I = _
      rw [exp_mul_I]
      simp
    rw [e, ← exp_int_mul]
    congr 1
    push_cast
    ring
  · have m := emb_mem _ (iC_map_star w) h
    have o (v) := map_emb_one (iC w) (pR v) (fun _ => rfl) κ
    rw [jCo_eq, up_mul b, lift_fix k f ((pos_iff _).2 fun v => by simp [o v]) (act_basePoint_of_mem_maximalCompact m), Finset.prod_eq_one fun v _ => by rw [phase_of_mem_maximalCompact m, o v]; simp, one_mul]
    rfl
  · rw [rt, up_mul b, mul_scalarDiagonal_comm, lift_scalar_mul, Finset.prod_eq_one fun v _ => by simp [sign_pos (hz v)], one_mul]
    rfl

def signs : (InfiniteAdeleSpace F)ˣ →* Circle where
  toFun z := ⟨∏ w, (SignType.sign (z.val.1 w) : ℂ) ^ k w, mem_sphere_zero_iff_norm.2 (by
    rw [norm_prod]
    exact Finset.prod_eq_one fun w _ => by rcases sign_cases z w with h | h <;> simp [h])⟩
  map_one' := Circle.ext (by simp)
  map_mul' y z := Circle.ext (by
    show ∏ w, (SignType.sign (y.val.1 w * z.val.1 w) : ℂ) ^ k w = (∏ w, (SignType.sign (y.val.1 w) : ℂ) ^ k w) * ∏ w, (SignType.sign (z.val.1 w) : ℂ) ^ k w
    simp [sign_mul, mul_zpow, Finset.prod_mul_distrib])
theorem central : Central (lift k f) := by
  suffices ∀ z, signs k z ^ 2 = 1 from ⟨signs k, lift_scalar_mul k f, fun u => isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, this _⟩⟩
  intro z
  rw [sq, ← map_mul]
  refine Circle.ext (Finset.prod_eq_one fun w _ => ?_)
  have : 0 < (z * z).val.1 w := mul_self_pos.2 (unit_re z w)
  rw [sign_pos this]
  simp

theorem iwasawa {g : GL (Fin 2) (InfiniteAdeleSpace F)} (hg : Positive g) : ∃ p hp, ∃ h ∈ eigen k, g = sec p hp * h := by
  have hp := (act_upper g _).2 base_upper
  have hs := sec_section _ hp
  refine ⟨_, hp, _, ?_, (mul_inv_cancel_left _ g).symm⟩
  generalize sec _ hp = s at hs
  have pos : Positive (s⁻¹ * g) := (pos_left (section_pos hp hs) _).1 (by rwa [mul_inv_cancel_left])
  obtain ⟨z, hz, m⟩ := stabiliser (h := s⁻¹ * g) (by
    rw [act_mul _ _ base_upper, ← section_act hp hs, ← act_mul _ _ base_upper, inv_mul_cancel, act_one])
  obtain ⟨c, hc⟩ := mem_eigen_of_mem_maximalCompact k m ((pos_left pos _).2 (positive_diagonal_two z))
  exact ⟨c, fun φ hφ => by rw [← hc φ hφ, map_mul jArch (s⁻¹ * g), FlathDecomposition.Groups.rightTranslate_mul, hφ.2.2 z hz]⟩
theorem descend (b : Basic F 2) (χ : GL (Fin 2) (InfiniteAdeleSpace F) → ℂ) (hχ : Weighted k (up χ)) :
    ∃ f, (∀ p ∉ upper, f p = 0) ∧ ∀ g, Positive g → lift k f g = χ g := by
  let f (p : Pt F) : ℂ := if hp : p ∈ upper then χ (sec p hp) else 0
  refine ⟨f, fun p hp => dite_eq_right hp, fun g hg => ?_⟩
  obtain ⟨p, hp, h, ⟨c, hc⟩, rfl⟩ := iwasawa k hg
  have e (ψ : GL (Fin 2) (InfiniteAdeleSpace F) → ℂ) (hψ : Weighted k (up ψ)) : ψ (sec p hp * h) = c * ψ (sec p hp) := by
    have := congrFun (hc _ hψ) (jArch (sec p hp))
    rwa [rt, up_mul b, Pi.smul_apply, up, Function.comp, infPart_jArch b] at this
  have s := lift_section k f hp (sec_section p hp) (pos_of_det (g := 1) (by simp))
  rw [one_mul, slash_one] at s
  rw [e _ hχ, e _ (weighted k f b), s]
  exact congrArg (c * ·) (dite_eq_left hp)

end Geo
end MainClauses.ArithmeticGeometry.Congruence
