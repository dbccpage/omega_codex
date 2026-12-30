import Gln.Results.AllFields.WeilForm.Ideles
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace SectionsAndComplements.Close.WeilForm
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld Gal)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate IdeleClass atPlace modulus)

namespace Modulus
variable {K : Type} [Field K] [NumberField K]

theorem modulus_ne (x : (RamanujanSelberg.Ad K)ˣ) : modulus x ≠ 0 := modulus_eq x ▸ (ideleNorm_pos₂ _).ne'

theorem modulus_mul (x y : (RamanujanSelberg.Ad K)ˣ) : modulus (x * y) = modulus x * modulus y := by
  simp only [modulus_eq, components_mul, ideleNorm_mul₃]

theorem modulus_infinite (v : InfinitePlace K) (y : v.Completionˣ) : modulus (IdeleGroup.ofCompletion (𝓞 K) K v y) = ‖y.val‖ ^ v.mult := by
  rw [modulus, Finset.prod_eq_single v (fun w _ h => ?_) (by simp), finprod_eq_one_of_forall_eq_one fun w => ?_, mul_one]
  · exact congrArg (‖·‖ ^ v.mult) (Pi.mulSingle_eq_same (M := InfinitePlace.Completion) v y.val)
  any_goals exact norm_one
  · exact (congrArg (‖·‖ ^ w.mult) (Pi.mulSingle_eq_of_ne (M := InfinitePlace.Completion) h y.val)).trans (by simp)

omit [NumberField K] in
theorem norm_extension {τ : K →+* ℂ} {t : (InfinitePlace.mk τ).Completion →+* ℂ} (c : Continuous t) (e : ∀ a : K, t (algebraMap K _ a) = τ a) (y) : ‖t y‖ = ‖y‖ := by
  induction y using InfinitePlace.Completion.induction_on with
  | hp => exact isClosed_eq c.norm continuous_norm
  | ih a => exact (congrArg (‖·‖) (e (WithAbs.equiv _ a))).trans (InfinitePlace.Completion.norm_coe _ a).symm

variable (H : Inputs)
include H

theorem out_mul (c c' : IdeleClass K) : modulus (c * c').out = modulus c.out * modulus c'.out := by
  rw [← modulus_mul, ← H.more.free.weil.product K (c.out * c'.out), QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']

theorem log_inv {c : IdeleClass K} (x : (RamanujanSelberg.Ad K)ˣ) (h : c⁻¹ = QuotientGroup.mk x) : -Real.log (modulus c.out) = Real.log (modulus x) := by
  have one : modulus (1 : IdeleClass K).out = 1 := mul_left_cancel₀ (modulus_ne (1 : IdeleClass K).out) (by rw [← out_mul H, mul_one, mul_one])
  have := out_mul H c c⁻¹
  rw [mul_inv_cancel, one, h, H.more.free.weil.product] at this
  rw [eq_inv_of_mul_eq_one_right this.symm, Real.log_inv]

theorem log_infinite {τ : K →+* ℂ} {z : ℂ} {c : IdeleClass K} (h : AtInfinity τ z c⁻¹) : -Real.log (modulus c.out) = (InfinitePlace.mk τ).mult * Real.log ‖z‖ := by
  obtain ⟨t, y, ct, e, rfl, h⟩ := h
  rw [log_inv H (IdeleGroup.ofCompletion (𝓞 K) K _ y) h, modulus_infinite, norm_extension ct e, Real.log_pow]
end Modulus

open Modulus in
theorem s_norm (H : Inputs) : St_norm := fun F hF k _ => by
  have A := hF.abelian k (inc k)
  obtain ⟨-, W, -, -, -, R, -⟩ := H.global.1.2.2.1
  have mem (w : Weil F k) : (w : F.W) ∈ F.sub (inc k) := Subgroup.mem_comap.2 (Subgroup.mem_iInf.2 fun a => CharactersWithLocalConditions.mem_Gal.1 w.2 a a.2)
  have mul (w w' : Weil F k) : logNorm (w * w') = logNorm w + logNorm w' := by
    simp only [logNorm]
    rw [Subgroup.coe_mul, A.mul _ (mem w) _ (mem w'), out_mul H, Real.log_mul (modulus_ne _) (modulus_ne _), neg_add]
  have inf (e) (ι : _ →* Weil F k) (h : IsInfMap e ι) (u) : logNorm (ι u) = 2 * Real.log ‖(u : ℂ)‖ := by
    refine (log_infinite H (h.artin k u le_rfl)).trans ?_
    split_ifs with r
    · rw [(InfinitePlace.isReal_mk_iff.2 r).mult_eq_one, norm_mul, Complex.norm_conj, ← sq, Real.log_pow, Nat.cast_one, one_mul, Nat.cast_ofNat]
    · rw [(InfinitePlace.not_isReal_iff_isComplex.1 (mt InfinitePlace.isReal_mk_iff.1 r)).mult_eq_two, Nat.cast_ofNat]
  refine ⟨fun g => ?_, .neg (.log ?_ fun _ => modulus_ne _), mul, fun P hP ι h σ z => ?_, fun e ι h => ⟨inf e ι h, fun j hj => ?_⟩⟩
  · obtain ⟨w, e⟩ := hF.onto g
    exact ⟨⟨w, show F.gal w ∈ Gal k from e ▸ g.2⟩, Subtype.ext e⟩
  · have c : Continuous fun a : IdeleClass k => modulus a.out := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2
      ((continuous_ideleNorm₃.comp components_cont).congr fun x => (modulus_eq x).symm.trans (H.more.free.weil.product k x).symm)
    exact c.comp (A.proper.continuous.comp (continuous_subtype_val.subtype_mk mem))
  · let y := ptP k inferInstance P hP
    have a := log_inv H (IdeleGroup.ofAdicCompletion (𝓞 y.k) y.k y.v (weilReciprocityMap y σ)) (h.artin y σ σ le_rfl rfl rfl)
    have q : SymplecticTransfer.qv y.v = y.q := congrArg Nat.cast (W.phi y).2.2.2.symm
    rw [modulus_place, SymplecticTransfer.norm_of_val _ (R.val y σ), Real.log_zpow, q] at a
    refine (congrArg (fun t : ℝ => exp (z * t)) a).trans (?_ : _ = nrm y.k y.P z σ)
    rw [nrm, cpow_def_of_ne_zero (Nat.cast_ne_zero.2 (one_pos.trans (W.phi y).2.2.1).ne'), ← natCast_log]
    exact congrArg _ (by push_cast; ring)
  · have := mul j j
    rw [hj.sq, inf e ι h, Units.val_neg, Units.val_one, norm_neg, norm_one, Real.log_one] at this
    linarith

end SectionsAndComplements.Close.WeilForm
