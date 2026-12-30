import Gln.Results.AllFields.WeilFormGalois.Steps
import Gln.Results.AllFields.WeilFormGalois.AdeleRingHomomorphisms

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace SectionsAndComplements.Close.Gr
open Move
open GaussianFoundations.Ideles (Adele Idele atInf atFin inf fin level multiples archIdele archPart)
open Maass.Legs.ReciprocityClassField.ClassField (adeleMap₃ both both_self adeleMap_both₂ ext_both continuous_adeleMap₄)
open GeneralLinearForms.WeilForms.Ideles (inc_mk)

namespace Adic
variable {K : Type} [Field K] [NumberField K]
open GaussianFoundations.Ideles

theorem eq_prod {x : Idele K} (h : ∀ v, fin v x = 1) : x = ∏ w, atInf w (inf w x) := by
  refine Units.ext (Prod.ext (funext fun w => congrArg Units.val (show inf w _ = inf w _ from ?_))
    (IsDedekindDomain.FiniteAdeleRing.ext K fun v => congrArg Units.val (show fin v _ = fin v _ from ?_)))
  · rw [map_prod, Finset.prod_eq_single_of_mem w (Finset.mem_univ w) fun w' _ n => inf_ne n.symm _, inf_self]
  · rw [h, map_prod, Finset.prod_eq_one fun w _ => fin_atInf _]

theorem locally_constant {G : Type} [CommGroup G] (ψ : Idele K →* G) (a : ∀ w y, ψ (atInf w y) = 1) {N : ℕ} (n : N ≠ 0) (b : ∀ x ∈ level K N, ψ x = 1) : ∀ᶠ x in 𝓝 1, ψ x = 1 := by
  have near : ∀ᶠ x : Idele K in 𝓝 1, x.1 - 1 ∈ multiples K N :=
    ((Units.continuous_val.sub continuous_const).tendsto' 1 0 (sub_self _)).eventually ((isOpen_multiples n).mem_nhds (zero_mem _))
  filter_upwards [near, (continuous_inv.tendsto' 1 1 inv_one).eventually near] with x p q
  have := b _ (mem_level_of p q)
  rwa [map_mul, eq_prod fun v => fin_archIdele v _, map_prod, Finset.prod_eq_one fun w _ => a w _, one_mul] at this
end Adic
open Adic

theorem s_adic : St_adic := fun K _ _ _ ℓ _ ι => by
  choose A cA eA using fun τ : K →+* ℂ => exists_adic (ι.symm.toRingHom.comp τ)
  choose B cB eB oB using exists_complex (K := K)
  let α (τ) : Idele K →* (PadicAlgCl ℓ)ˣ := Units.map (A τ).toMonoidHom
  let β (τ) : Idele K →* ℂˣ := Units.map (B τ).toMonoidHom
  let j : (PadicAlgCl ℓ)ˣ →* ℂˣ := Units.map ι.toRingHom.toMonoidHom
  refine ⟨fun τ => QuotientGroup.lift _ (j.comp (α τ) / β τ) ?_, fun τ u x n => div_eq_one.2 (Units.ext ?_), fun χ p h => ?_, fun 𝒲 W i σ τ w m => ?_⟩
  · rintro _ ⟨a, rfl⟩
    refine div_eq_one.2 (Units.ext (show ι (A τ (algebraMap K _ a.val)) = B τ (algebraMap K _ a.val) from ?_))
    rw [← both_self, eA, eB]
    exact ι.apply_symm_apply _
  · exact ((congrArg ι (adic_place (cA τ) n _)).trans (map_one ι)).trans (oB τ _ rfl).symm
  · let ψ : Idele K →* ℂˣ := χ.toMonoidHom.comp (QuotientGroup.mk' _) / ∏ τ, β τ ^ p τ
    have val (x : Idele K) : ψ x = χ x / ∏ τ, β τ x ^ p τ := congrArg (χ x / ·) (MonoidHom.finsetProd_apply ..)
    obtain ⟨N, n, sub⟩ := GaussianFoundations.Ideles.exists_U_subset ((Units.continuous_val.comp χ.continuous).tendsto' 1 1 (congrArg Units.val (map_one χ))
      (Metric.closedBall_mem_nhds 1 one_half_pos))
    have lc := locally_constant ψ (fun w y => ?_) n fun x m => ?_
    · have c : Continuous ((ι.symm.toRingHom.toMonoidHom.comp (Units.coeHom ℂ)).comp ψ) := continuous_of_continuousAt_one _
        (continuousAt_const.congr (lc.mono fun x e => (congrArg (fun u : ℂˣ => ι.symm u) e).symm))
      refine (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ((c.mul (Units.continuous_val.comp
        (continuous_finsetProd Finset.univ fun τ _ => (Continuous.units_map (A τ).toMonoidHom (cA τ)).zpow (p τ)))).congr fun x => ι.eq_symm_apply.2 ?_)
      refine (map_mul ι _ _).trans ((congrArg (· * _) (ι.apply_symm_apply _)).trans (congrArg Units.val
        (show ψ x * j (∏ τ, α τ x ^ p τ) = χ x * ∏ τ, (j (α τ x) / β τ x) ^ p τ from ?_)))
      simp only [val, map_prod, map_zpow, div_zpow, Finset.prod_div_distrib]
      exact div_mul_comm .. |>.trans (mul_comm ..)
    · obtain ⟨τ, rfl⟩ : ∃ τ, InfinitePlace.mk τ = w := ⟨_, w.mk_embedding⟩
      obtain ⟨t, c, e⟩ := exists_extension τ
      refine (val _).trans (div_eq_one.2 (Units.ext ((h τ _ _ ⟨t, y, c, e, rfl, rfl⟩).trans ((prod_complex cB eB oB p c e y).symm.trans ?_))))
      simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val]
      rfl
    · rw [val, Finset.prod_eq_one fun τ _ => by rw [show β τ x = 1 from Units.ext (oB τ _ (congrArg Units.val (m.1 _))), one_zpow], div_one]
      refine Units.ext (eq_one fun k => ?_)
      rw [← Units.val_pow_eq_pow_val, ← map_pow]
      exact mem_closedBall_iff_norm.1 (sub ((GaussianFoundations.Ideles.U K N).pow_mem ⟨x, m, rfl⟩ k))
  · obtain ⟨x, e⟩ := QuotientGroup.mk_surjective (𝒲.artin (i.comp σ.toRingHom) w)
    have a : ∀ x, A (τ.comp σ.toRingHom) x = A τ (adeleMap₃ σ.toRingHom x) := ext_both (fun a b => by rw [adeleMap_both₂, eA, eA]; rfl) (cA _) ((cA τ).comp (continuous_adeleMap₄ _))
    have b : ∀ x, B (τ.comp σ.toRingHom) x = B τ (adeleMap₃ σ.toRingHom x) := ext_both (fun a b => by rw [adeleMap_both₂, eB, eB]; rfl) (cB _) ((cB τ).comp (continuous_adeleMap₄ _))
    rw [artin_inc σ W i m, ← e, inc_mk]
    exact congrArg₂ (j · / ·) (Units.ext (a x.val)) (Units.ext (b x.val))

end SectionsAndComplements.Close.Gr
