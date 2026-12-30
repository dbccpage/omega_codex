import Gln.GaussianModel.MaassForms.Variety.Roof.Main
import Gln.GaussianModel.MaassForms.Variety.IntersectionForm.Main

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Cycles Filter Topology
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type} [Fintype ι] (𝓕 : Varieties Ω ι)

def Cyc : Type := 𝓕.Chow ⧸ null 𝓕.inter

instance : CommRing (Cyc 𝓕) := inferInstanceAs (CommRing (_ ⧸ null 𝓕.inter))
instance : Algebra ℝ (Cyc 𝓕) := inferInstanceAs (Algebra ℝ (_ ⧸ null 𝓕.inter))

namespace Cyc
variable {𝓕}

def mk : 𝓕.Chow →ₐ[ℝ] Cyc 𝓕 := numerical 𝓕.inter

theorem mk_surjective : Function.Surjective (mk (𝓕 := 𝓕)) := Ideal.Quotient.mk_surjective

theorem mk_eq {a b : 𝓕.Chow} : mk a = mk b ↔ ∀ c, 𝓕.inter (a * c) = 𝓕.inter (b * c) := numerical_eq _

variable (𝓕) in
theorem exists_deg : ∃ f : Cyc 𝓕 →ₗ[ℝ] ℝ, ∀ c, f (mk c) = 𝓕.inter c := by
  obtain ⟨g, h⟩ := (mk (𝓕 := 𝓕)).toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 mk_surjective)
  exact ⟨𝓕.inter ∘ₗ g, fun c => by simpa using mk_eq.1 congr($h (mk c)) 1⟩

variable (𝓕) in
@[irreducible] def deg : Cyc 𝓕 →ₗ[ℝ] ℝ := (exists_deg 𝓕).choose

@[simp] theorem deg_mk (c : 𝓕.Chow) : deg 𝓕 (mk c) = 𝓕.inter c := by rw [deg]; exact (exists_deg 𝓕).choose_spec c

theorem ext {a b : Cyc 𝓕} (h : ∀ c, deg 𝓕 (a * c) = deg 𝓕 (b * c)) : a = b := by
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (mk_surjective a) (mk_surjective b)
  exact mk_eq.2 fun c => by simpa only [← map_mul, deg_mk] using h (mk c)

theorem ext_moving {a b : Cyc 𝓕} (h : ∀ c, Varieties.Moving c → deg 𝓕 (a * mk c) = deg 𝓕 (b * mk c)) : a = b := ext fun c => by
  obtain ⟨c, rfl⟩ := mk_surjective c
  induction c using pow_induction with
  | pow ξ n m => exact h _ ((Varieties.Moving.of n).pow m)
  | _ => simp [mul_add, *]

end Cyc

def NS : Type := LinearMap.range ((Cyc.mk (𝓕 := 𝓕)).toLinearMap ∘ₗ SymmetricAlgebra.ι ℝ 𝓕.Cl)

namespace NS
open Cyc (deg)

instance instAddCommGroup : AddCommGroup (NS 𝓕) := inferInstanceAs (AddCommGroup (LinearMap.range _))
instance : Module ℝ (NS 𝓕) := inferInstanceAs (Module ℝ (LinearMap.range _))

variable {𝓕}

def mk : 𝓕.Cl →ₗ[ℝ] NS 𝓕 := LinearMap.rangeRestrict _

theorem mk_surjective : Function.Surjective (mk (𝓕 := 𝓕)) := LinearMap.surjective_rangeRestrict _

def toCyc : NS 𝓕 →ₗ[ℝ] Cyc 𝓕 := Submodule.subtype _

@[coe] def cyc (ξ : NS 𝓕) : Cyc 𝓕 := toCyc ξ

instance : Coe (NS 𝓕) (Cyc 𝓕) := ⟨cyc⟩

theorem coe_injective : Function.Injective (cyc (𝓕 := 𝓕)) := Subtype.val_injective
theorem coe_mk (ξ : 𝓕.Cl) : (mk ξ : Cyc 𝓕) = Cyc.mk (ξ : 𝓕.Chow) := rfl
@[simp, norm_cast] theorem coe_zero : ((0 : NS 𝓕) : Cyc 𝓕) = 0 := map_zero toCyc
@[simp, norm_cast] theorem coe_add (ξ η : NS 𝓕) : ((ξ + η : NS 𝓕) : Cyc 𝓕) = ξ + η := map_add toCyc ..
@[simp, norm_cast] theorem coe_neg (ξ : NS 𝓕) : ((-ξ : NS 𝓕) : Cyc 𝓕) = -ξ := map_neg toCyc ..
@[simp, norm_cast] theorem coe_sub (ξ η : NS 𝓕) : ((ξ - η : NS 𝓕) : Cyc 𝓕) = ξ - η := map_sub toCyc ..
@[simp, norm_cast] theorem coe_smul (t : ℝ) (ξ : NS 𝓕) : ((t • ξ : NS 𝓕) : Cyc 𝓕) = t • (ξ : Cyc 𝓕) := map_smul toCyc ..
@[simp, norm_cast] theorem coe_sum {α : Type*} (s : Finset α) (ξ : α → NS 𝓕) : ((∑ a ∈ s, ξ a : NS 𝓕) : Cyc 𝓕) = ∑ a ∈ s, (ξ a : Cyc 𝓕) :=
  map_sum toCyc ..

variable (𝓕) in
abbrev cls (X : ∀ n, Sys (Ω n)) : NS 𝓕 := mk (𝓕.cls X)

variable (𝓕) in
abbrev ruling (i : ι) : NS 𝓕 := mk (𝓕.ruling i)

variable (𝓕) in
abbrev H : NS 𝓕 := mk 𝓕.rulings

def vol (ξ : NS 𝓕) : ℝ := deg 𝓕 ((ξ : Cyc 𝓕) ^ Fintype.card ι) / (Fintype.card ι).factorial

open Classical in
def degree (i : ι) : NS 𝓕 →ₗ[ℝ] ℝ := deg 𝓕 ∘ₗ LinearMap.mulRight ℝ (∏ j ∈ {i}ᶜ, (ruling 𝓕 j : Cyc 𝓕)) ∘ₗ toCyc

instance : PartialOrder (NS 𝓕) where
  le ξ η := ∀ ⦃c : 𝓕.Chow⦄, Varieties.Moving c → deg 𝓕 ((ξ : Cyc 𝓕) * Cyc.mk c) ≤ deg 𝓕 ((η : Cyc 𝓕) * Cyc.mk c)
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h k _ m := (h m).trans (k m)
  le_antisymm _ _ h k := coe_injective <| Cyc.ext_moving fun _ m => (h m).antisymm (k m)

instance : IsOrderedAddMonoid (NS 𝓕) where
  add_le_add_left _ _ h _ _ m := by simpa [add_mul] using h m

instance : IsOrderedModule ℝ (NS 𝓕) := .of_smul_nonneg fun _ t _ h _ m => by
  simpa using mul_le_mul_of_nonneg_left (h m) t

instance : Norm (NS 𝓕) := ⟨fun ξ => sInf {t : ℝ | -(t • H 𝓕) ≤ ξ ∧ ξ ≤ t • H 𝓕}⟩

variable [∀ n, Complete (Ω n)] [Nonempty ι] {ξ η : NS 𝓕} {t : ℝ}

theorem mk_mono {ξ η : 𝓕.Cl} (h : ξ ≤ η) : mk ξ ≤ mk η := fun _ m => by
  simpa only [coe_mk, ← map_mul, Cyc.deg_mk] using Varieties.inter_mul_mono h m

theorem cls_nonneg (X) : 0 ≤ cls 𝓕 X := by simpa using mk_mono (Varieties.Nef.cls (𝓕 := 𝓕) X).nonneg

theorem H_nonneg : 0 ≤ H 𝓕 := by simpa using mk_mono 𝓕.nef_rulings.nonneg

theorem le_of_forall_le_add (ρ : NS 𝓕) (h : ∀ ε > (0 : ℝ), ξ ≤ η + ε • ρ) : ξ ≤ η := fun c m =>
  ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (by simpa using tendsto_line (deg 𝓕) η ρ (Cyc.mk c) 1) <|
    eventually_nhdsWithin_of_forall fun ε e => (h ε e m).trans_eq (by rw [coe_add, coe_smul])

theorem mk_le_mk_of_siu_inequality {ξ η : 𝓕.Cl} (x : Varieties.Nef ξ) (y : Varieties.Nef η) (h : Fintype.card ι * Roofs.along η ξ < Roofs.power η) : mk ξ ≤ mk η := by
  obtain ⟨⟨X, r, rfl⟩, Y, s, rfl⟩ := And.intro x.exists_cls y.exists_cls
  intro c m
  simpa only [coe_mk, ← map_mul, Cyc.deg_mk] using (Varieties.siu_theorem r s (sub_pos.2 h) le_rfl).1.inter_le r s m

theorem eventually_le (ξ : NS 𝓕) : ∀ᶠ t : ℝ in atTop, ξ ≤ t • H 𝓕 := by
  obtain ⟨ξ, rfl⟩ := mk_surjective ξ
  obtain ⟨α, β, a, b, rfl⟩ := ξ.exists_sub
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (Fintype.card ι * Roofs.along 𝓕.rulings α)] with t p l
  refine (mk_mono (sub_le_self _ b.nonneg)).trans ((mk_le_mk_of_siu_inequality a (𝓕.nef_rulings.smul p.le) ?_).trans_eq (map_smul ..))
  rw [Roofs.along_smul, Roofs.power_smul, ← pow_sub_one_mul Fintype.card_ne_zero t, mul_left_comm, mul_assoc]
  exact mul_lt_mul_of_pos_left (l.trans_le (le_mul_of_one_le_right p.le Roofs.one_le_power_rulings)) (by positivity)

theorem nonneg_of_le (a : -(t • H 𝓕) ≤ ξ) (b : ξ ≤ t • H 𝓕) : 0 ≤ t := by
  have := a.trans b ((Varieties.Moving.of 𝓕.nef_rulings).pow (Fintype.card ι - 1))
  simp only [coe_neg, coe_smul, neg_mul, smul_mul_assoc, map_neg, map_smul, coe_mk, ← map_mul, Cyc.deg_mk, smul_eq_mul,
    mul_pow_sub_one Fintype.card_ne_zero] at this
  have o := Roofs.one_le_power_rulings (𝓕 := 𝓕)
  rw [Roofs.power] at o
  nlinarith

theorem norm_le_iff : ‖ξ‖ ≤ t ↔ -(t • H 𝓕) ≤ ξ ∧ ξ ≤ t • H 𝓕 := by
  refine ⟨fun h => ?_, fun h => csInf_le ⟨0, fun _ h => nonneg_of_le h.1 h.2⟩ h⟩
  have (ε : ℝ) (e : 0 < ε) : -ξ ≤ t • H 𝓕 + ε • H 𝓕 ∧ ξ ≤ t • H 𝓕 + ε • H 𝓕 := by
    obtain ⟨s, ⟨a, b⟩, l⟩ := exists_lt_of_csInf_lt (((eventually_le (-ξ)).mono fun _ => neg_le.1).and (eventually_le ξ)).exists
      (lt_add_of_le_of_pos h e)
    have := (smul_le_smul_of_nonneg_right l.le (H_nonneg (𝓕 := 𝓕))).trans_eq (add_smul ..)
    exact ⟨(neg_le.1 a).trans this, b.trans this⟩
  exact ⟨neg_le.1 (le_of_forall_le_add _ fun ε e => (this ε e).1), le_of_forall_le_add _ fun ε e => (this ε e).2⟩

theorem core : NormedSpace.Core ℝ (NS 𝓕) := by
  have b (ξ : NS 𝓕) := (norm_le_iff (ξ := ξ)).1 le_rfl
  have s (t : ℝ) (ξ : NS 𝓕) : ‖t • ξ‖ ≤ |t| * ‖ξ‖ := by
    have := (b ξ).imp (smul_le_smul_of_nonneg_left · (abs_nonneg t)) (smul_le_smul_of_nonneg_left · (abs_nonneg t))
    rw [norm_le_iff, mul_smul]
    obtain e | e := abs_choice t
    · simpa [e] using this
    · simpa [e, le_neg] using this.symm
  refine ⟨⟨fun ξ => nonneg_of_le (b ξ).1 (b ξ).2, fun t ξ => (s t ξ).antisymm ?_, fun ξ η => ?_⟩, fun ξ => ⟨fun h => ?_, ?_⟩⟩
  · obtain rfl | n := eq_or_ne t 0
    · simpa using nonneg_of_le (b 0).1 (b 0).2
    · exact (le_inv_mul_iff₀ (by positivity)).1 (by simpa [n] using s t⁻¹ (t • ξ))
  · rw [norm_le_iff, add_smul, neg_add]; exact ⟨add_le_add (b ξ).1 (b η).1, add_le_add (b ξ).2 (b η).2⟩
  · exact le_antisymm_iff.2 (by simpa [h] using (b ξ).symm)
  · rintro rfl; exact (norm_le_iff.2 (by simp)).antisymm (nonneg_of_le (b 0).1 (b 0).2)

instance : NormedAddCommGroup (NS 𝓕) := .ofCore core
instance : NormedSpace ℝ (NS 𝓕) := .ofCore core

def Nef (ξ : NS 𝓕) : Prop := ξ ∈ closure (.range (cls 𝓕))

end NS

variable {𝓕} [∀ n, Complete (Ω n)] [Nonempty ι] in
inductive Cyc.Moving : Cyc 𝓕 → Prop
  | one : Moving 1
  | of {ξ : NS 𝓕} : ξ.Nef → Moving ξ
  | add {c c'} : Moving c → Moving c' → Moving (c + c')
  | mul {c c'} : Moving c → Moving c' → Moving (c * c')
  | smul {t : ℝ} {c} : 0 ≤ t → Moving c → Moving (t • c)

end RankTwoForms.Hybrid
