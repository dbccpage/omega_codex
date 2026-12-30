import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Rounding.DeepTermRounding

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Lift
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Filter Generic Finset Robustness.Ranks Tests.Filtration
open GaussianFoundations.Laurent (OpField)
open QuaternionForms (Mx.rk Rk)
open Grand.Limit (Divisors)
open scoped ENNReal
local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P K : Type} [Divisors P] [OpField K] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} (𝔹 : Axes (Y.all.deg H) d)

theorem koszul_all (V : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) (a) : Generic.koszul 𝔹 ((⊤ : Generic.Part V).mod ⊥) a ≤ Generic.koszul 𝔹 V a := sum_le_sum fun p _ => by
  let f : Shadow V ((⊤ : Generic.Part V).mod ⊥) .univ := ⟨fun _ => ModuleCat.ofHom ((Submodule.mkQ _).codRestrict _ fun v => ⟨v, trivial, rfl⟩),
    fun _ _ _ m => by rw [Generic.Part.act_mod m]; rfl⟩
  have zero {M : ModuleCat.{0} Kᵐᵒᵖ} {X Y : Submodule Kᵐᵒᵖ M} (k : X ≤ Y) : Grand.ParametrisedFamilies.gauge Kᵐᵒᵖ X Y ≤ 0 := (QuaternionForms.Gauge.mono _ k le_rfl).trans (by simp)
  refine (f.homol_le (δ := 0) p trivial trivial trivial (zero fun _ k => (Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val k))
    (zero fun ⟨_, v, _, e⟩ _ => ⟨v, Subtype.ext e⟩)).trans (le_of_eq ?_)
  rw [mul_zero, zero_add, zero_add]

set_option maxHeartbeats 800000 in
theorem koszul_cone {n : Deg H → ℕ} (Γ : Weak.Cone K Y n) {a : Deg H} {η : ℝ} (p : Grand.Limit.IsConvex a.1) (nef : Grand.Limit.IsConvex 𝔹.h.1)
    (k : letI b (U : Finset (Fin (d + 1))) := a + #U • 𝔹.h
      ∑ U, Mx.rk (Γ.act (b U) (b U) 1) - 2 * Mx.rk (tiles fun T U => Γ.act (b T) (b U) (Y.all.value (Koszul.coef 𝔹.cen U T).1)) ≤ η) :
    Generic.koszul 𝔹 Γ.module a ≤ .ofReal ((d + 2) * η) := by
  have cv (U : Finset (Fin (d + 1))) : Grand.Limit.IsConvex (a + #U • 𝔹.h).1 := p.add (nsmul_mem (S := (convex P).Convex) nef _)
  have coef (T U) := Interior.coef_mem (z := 𝔹.cen) 𝔹.mem a U T
  refine (sum_le_card_nsmul _ _ (ENNReal.ofReal η) fun q _ => (homol_le 𝔹 _ _ q).trans ?_).trans_eq (by rw [← ENNReal.ofReal_nsmul]; simp)
  have one := rank_cone Γ cv cv fun T U => value_mem (coef T U)
  simp only [of_value (coef _ _), ← gauge_eq] at one ⊢
  have two := rank_add_ker (Summit.Model.koszul 𝔹 Γ.module (a + #· • 𝔹.h))
  rw [← QuaternionForms.Gauge.add_of_le _ (show (Summit.Model.koszul 𝔹 Γ.module (a + #· • 𝔹.h)).range ≤ LinearMap.ker _ by rintro _ ⟨v, rfl⟩; exact Summit.Model.koszul_koszul ..) bot_le,
    gauge_rows] at two
  generalize 𝔤 (Summit.Model.koszul 𝔹 Γ.module (a + #· • 𝔹.h)).ker (Summit.Model.koszul 𝔹 Γ.module (a + #· • 𝔹.h)).range = x at two ⊢
  rw [Summit.Model.koszul, block_eq, one] at two
  have fin (U) (_ : U ∈ univ) : elen (Γ.module.obj (a + #U • 𝔹.h)) ≠ ⊤ := (QuaternionForms.Rk.map_eq (Γ.val_injective (cv U)) ⊤ ⊥).symm.trans_ne (QuaternionForms.Rk.ne_top _ _)
  lift x to NNReal using fun e => ENNReal.sum_ne_top.2 fin (by simp [← two, e])
  replace two := congrArg ENNReal.toReal two
  rw [ENNReal.toReal_sum fin, ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_ofReal (QuaternionForms.Mx.rk_nonneg _),
    sum_congr rfl fun U _ => show (elen (Γ.module.obj (a + #U • 𝔹.h))).toReal = Mx.rk (Γ.act (a + #U • 𝔹.h) (a + #U • 𝔹.h) 1) from
      (Summit.Model.reach_one ..).symm.trans (Γ.reach_eq (cv U) (cv U) (Y.all.one_mem_sub _))] at two
  exact ENNReal.ofReal_coe_nnreal.ge.trans (ENNReal.ofReal_le_ofReal (by rw [ENNReal.coe_toReal] at two; linarith only [two, k]))

end FormsAsCovers.Summit.Prime.Lift
