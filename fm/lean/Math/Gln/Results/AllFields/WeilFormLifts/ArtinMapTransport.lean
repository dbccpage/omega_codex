import Gln.Results.AllFields.WeilFormLifts.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.WeilGroup.StatementComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.Gr
open CharactersWithLocalConditions (Qb)
open RamanujanSelberg (Pl)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate IdeleClass atPlace modulus)
open WeilForm (AtInfinity)
open GaussianFoundations.Ideles (Adele ev arch inf atFin atInf inf_self inf_ne continuous_ev)
open Maass.Legs.ReciprocityClassField.ClassField (adeleMap₃ both below adeleMap_both₂ ext_both continuous_adeleMap₄ ev_adeleMap_eq_one_iff arch_adeleMap_eq_one exists_class pos_map)
open GeneralLinearForms.WeilForms (inc Pre)
open GeneralLinearForms.WeilForms.Ideles (im inc_mk)
open InfinitePlace.Completion

namespace Move
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] (τ : K' ≃+* K)

theorem adeleMap_symm_apply : ∀ x, adeleMap₃ τ.symm.toRingHom (adeleMap₃ τ.toRingHom x) = x :=
  ext_both (g := id) (fun a b => by simp) ((continuous_adeleMap₄ _).comp (continuous_adeleMap₄ _)) continuous_id

theorem inc_back (c : IdeleClass K') : inc τ.symm.toRingHom (inc τ.toRingHom c) = c := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  exact (congrArg _ (inc_mk _ x)).trans ((inc_mk _ _).trans (congrArg _ (Units.ext (adeleMap_symm_apply τ _))))

theorem artin_inc {𝒲 : Candidate} (W : 𝒲.IsWeil) (i : K →+* Qb) {w} (m : w ∈ 𝒲.sub i) : 𝒲.artin i w = inc τ.toRingHom (𝒲.artin (i.comp τ.toRingHom) w) := by
  have O := W.pre.1
  choose y hy using Pre.exists_act O.basic.1 i
  have A := O.basic.2 _ i
  have e : (Finset.univ.filter fun j : K →+* Qb => j.comp τ.toRingHom = i.comp τ.toRingHom) = {i} := Finset.ext fun j => by
    rw [Finset.mem_filter_univ, Finset.mem_singleton]
    exact RingHom.cancel_right τ.surjective
  have n : y i ∈ 𝒲.pre.H i := Pre.mem_H_iff.2 (hy i)
  have m' : w ∈ 𝒲.pre.H i := m
  have t := O.transfer _ _ τ.toRingHom i y hy w (Pre.H_le _ m')
  rw [e, Finset.prod_singleton, Pre.mem_H_iff.1 m', A.mul _ (mul_mem (inv_mem n) m') _ n, A.mul _ (inv_mem n) _ m', A.inv n, inv_mul_cancel_comm] at t
  exact t.symm

theorem modulus_out (c : IdeleClass K) : modulus c.out = Real.exp (-GaussianFoundations.Ideles.pos c) :=
  (GaussianFoundations.Ideles.inorm_eq_exp _).trans (by rw [QuotientGroup.out_eq'])

theorem modulus_inc (c : IdeleClass K') : modulus (inc τ.toRingHom c).out = modulus c.out := by
  have d : Module.finrank ℚ K' = Module.finrank ℚ K := (AlgEquiv.ofRingEquiv (f := τ) fun x : ℚ => by simp).toLinearEquiv.finrank_eq
  have n : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have p := (pos_map (inc τ.toRingHom) c).trans (congrArg GaussianFoundations.Ideles.pos ((exists_class τ.toRingHom).choose_spec.2.1 _))
  rw [GaussianFoundations.Ideles.pos_real, d, div_self n, one_mul] at p
  rw [modulus_out, modulus_out, p]

theorem ev_same (v : Pl K) (y) : ev v (AdeleRing.ofAdicCompletion (𝓞 K) K v y) = y :=
  RestrictedProduct.mulSingle_eq_same (fun v : Pl K => v.adicCompletionIntegers K) ..
theorem ev_ne {v w : Pl K} (h : w ≠ v) (y) : ev w (AdeleRing.ofAdicCompletion (𝓞 K) K v y) = 1 :=
  RestrictedProduct.mulSingle_eq_of_ne (fun v : Pl K => v.adicCompletionIntegers K) _ h

theorem arch_place (v : Pl K) (y) : arch (AdeleRing.ofAdicCompletion (𝓞 K) K v y) = 1 := map_one (InfiniteAdeleRing.ringEquiv_mixedSpace K)

theorem hausdorff (A : Type) [NormedField A] : T2Space A := inferInstance

section
variable {u' : Pl K'} {u : Pl K} (c : u'.adicCompletion K' ≃+* u.adicCompletion K) (cont : Continuous c) (h : ∀ y, c (algebraMap K' _ y) = algebraMap K _ (τ y))
include cont h

theorem ev_move : ∀ z, ev u (adeleMap₃ τ.toRingHom z) = c (ev u' z) :=
  have : T2Space (u.adicCompletion K) := hausdorff _
  ext_both (f := fun z => ev u (adeleMap₃ τ.toRingHom z)) (g := fun z => c (ev u' z)) (fun a b => (congrArg (ev u) (adeleMap_both₂ τ.toRingHom (a, b))).trans (h b).symm)
    ((continuous_ev u).comp (continuous_adeleMap₄ _)) (cont.comp (continuous_ev u'))

theorem adeleMap_ofAdicCompletion (x) : adeleMap₃ τ.toRingHom (AdeleRing.ofAdicCompletion (𝓞 K') K' u' x) = AdeleRing.ofAdicCompletion (𝓞 K) K u (c x) := by
  refine GaussianFoundations.Ideles.Adele.ext (by rw [arch_adeleMap_eq_one _ (arch_place _ _), arch_place]) fun v => ?_
  obtain rfl | n := eq_or_ne v u
  · rw [ev_move τ c cont h, ev_same, ev_same]
  rw [ev_ne n, ev_adeleMap_eq_one_iff]
  refine ev_ne (fun e => ?_) x
  have back : adeleMap₃ τ.toRingHom (adeleMap₃ τ.symm.toRingHom (AdeleRing.ofAdicCompletion (𝓞 K) K v 0)) = _ := adeleMap_symm_apply τ.symm _
  have one := ev_move τ c cont h (adeleMap₃ τ.symm.toRingHom (AdeleRing.ofAdicCompletion (𝓞 K) K v 0))
  rw [back, ev_ne n.symm, eq_comm, map_eq_one_iff c c.injective] at one
  subst e
  rw [← ev_adeleMap_eq_one_iff, back, ev_same] at one
  exact zero_ne_one one

theorem place_inc (x x') (e : x'.val = c x.val) : inc τ.toRingHom (atPlace u' x) = atPlace u x' :=
  (inc_mk τ.toRingHom (atFin u' x)).trans (congrArg QuotientGroup.mk (show _ = atFin u x' from
    Units.ext ((adeleMap_ofAdicCompletion τ c cont h x.val).trans (congrArg (AdeleRing.ofAdicCompletion (𝓞 K) K u) e.symm))))
end

theorem both_infinite (a b : K) (w : InfinitePlace K) : (both K (a, b)).1 w = algebraMap K _ a :=
  congrFun ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm_apply_eq.2 (InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp K)) w

theorem continuous_infinite (w : InfinitePlace K) : Continuous fun x : Adele K => x.1 w := (continuous_apply w).comp continuous_fst

theorem norm_infinite (f : K' →+* K) (w : InfinitePlace K) : ∀ x, ‖(adeleMap₃ f x).1 w‖ = ‖x.1 (w.comap f)‖ :=
  ext_both (fun a b => by
    rw [adeleMap_both₂, both_infinite, both_infinite]
    exact (norm_coe w (WithAbs.toAbs _ (f a))).trans (norm_coe (w.comap f) (WithAbs.toAbs _ a)).symm)
    ((continuous_infinite w).comp (continuous_adeleMap₄ f)).norm (continuous_infinite _).norm

omit [NumberField K] in
theorem exists_extension (θ : K →+* ℂ) : ∃ t : (InfinitePlace.mk θ).Completion →+* ℂ, Continuous t ∧ ∀ a : K, t (algebraMap K _ a) = θ a := by
  have c := (isometry_extensionEmbedding (InfinitePlace.mk θ)).continuous
  have e (a : K) : extensionEmbedding (InfinitePlace.mk θ) (algebraMap K _ a) = (InfinitePlace.mk θ).embedding a := extensionEmbedding_coe _ (WithAbs.toAbs _ a)
  obtain h | h := InfinitePlace.embedding_mk_eq θ
  · exact ⟨_, c, fun a => (e a).trans (RingHom.congr_fun h a)⟩
  · exact ⟨(starRingEnd ℂ).comp (extensionEmbedding _), Complex.continuous_conj.comp c, fun a =>
      (congrArg (starRingEnd ℂ) ((e a).trans (RingHom.congr_fun h a))).trans (Complex.conj_conj _)⟩

theorem infinite_inc {θ : K →+* ℂ} {z c} (h : AtInfinity (θ.comp τ.toRingHom) z c) : AtInfinity θ z (inc τ.toRingHom c) := by
  obtain ⟨t', y, c', e', rfl, rfl⟩ := h
  obtain ⟨t, c, e⟩ := exists_extension θ
  have main : ∀ x, t ((adeleMap₃ τ.toRingHom x).1 _) = t' (x.1 _) :=
    ext_both (fun a b => by rw [adeleMap_both₂, both_infinite, both_infinite, e, e']; rfl) (c.comp ((continuous_infinite _).comp (continuous_adeleMap₄ _))) (c'.comp (continuous_infinite _))
  refine ⟨t, inf _ (im τ.toRingHom (atInf _ y)), c, e, (main _).trans (congrArg (fun u => t' u.val) (inf_self y)),
    (inc_mk _ _).trans (congrArg _ (Units.ext (Prod.ext (funext fun w => ?_) (IsDedekindDomain.FiniteAdeleRing.ext K fun v => (ev_adeleMap_eq_one_iff _).2 rfl))))⟩
  obtain rfl | n := eq_or_ne w (InfinitePlace.mk θ)
  · exact congrArg Units.val (inf_self (inf (InfinitePlace.mk θ) (im τ.toRingHom (atInf _ y)))).symm
  have n' : w.comap τ.toRingHom ≠ InfinitePlace.mk (θ.comp τ.toRingHom) := fun q =>
    n (DFunLike.ext _ _ (τ.surjective.forall.2 fun a => DFunLike.congr_fun q a))
  have z := norm_infinite τ.toRingHom w ((atInf _ y).val - 1)
  rw [map_sub, map_one] at z
  exact (sub_eq_zero.1 (norm_eq_zero.1 (z.trans (norm_eq_zero.2 (sub_eq_zero.2 (congrArg Units.val (inf_ne n' y))))))).trans (congrArg Units.val (inf_ne n _)).symm
end Move

open Move in
theorem s_move : St_move := fun _ _ _ _ _ _ τ =>
  ⟨⟨⟨inc τ.toRingHom, inc τ.symm.toRingHom, inc_back τ, inc_back τ.symm⟩, map_mul _⟩, fun _ W i _ => artin_inc τ W i, modulus_inc τ, fun _ _ => place_inc τ, fun θ z c =>
    ⟨fun h => inc_back τ c ▸ infinite_inc τ.symm (θ := θ.comp τ.toRingHom) ((congrArg (AtInfinity · z _)
      (show (θ.comp τ.toRingHom).comp τ.symm.toRingHom = θ from RingHom.ext fun a => congrArg θ (τ.apply_symm_apply a))).mpr h), infinite_inc τ⟩⟩

end SectionsAndComplements.Close.Gr
