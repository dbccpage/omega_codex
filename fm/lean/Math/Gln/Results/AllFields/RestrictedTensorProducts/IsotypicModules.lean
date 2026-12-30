import Gln.Results.AllFields.RestrictedTensorProducts.Steps
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Cardinality

set_option autoImplicit false

open Module

noncomputable section
namespace MainClauses.ArithmeticGeometry.FlathDecomposition

namespace IsotypicModules
variable {O X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

theorem eqv_lift {b : O → End ℂ Y} {a : O → End ℂ X} {f : Y →ₗ[ℂ] X} (hf : IsEquivariant₂ b a f) (α : FreeAlgebra ℂ O) (y : Y) :
    f (FreeAlgebra.lift ℂ b α y) = FreeAlgebra.lift ℂ a α (f y) := by
  induction α using FreeAlgebra.induction generalizing y with
  | grade0 r => rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul]
  | grade1 o => rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]; exact hf o y
  | mul α β h1 h2 => rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h1, h2]
  | add α β h1 h2 => rw [map_add, map_add (FreeAlgebra.lift ℂ a), LinearMap.add_apply, LinearMap.add_apply, map_add, h1, h2]

def Acts (b : O → End ℂ Y) [Module (FreeAlgebra ℂ O) Y] : Prop := ∀ (α : FreeAlgebra ℂ O) (y : Y), α • y = FreeAlgebra.lift ℂ b α y

theorem exists_acts (b : O → End ℂ Y) : ∃ _ : Module (FreeAlgebra ℂ O) Y, Acts b :=
  ⟨Module.compHom Y (FreeAlgebra.lift ℂ b).toRingHom, fun _ _ => rfl⟩

variable [Module (FreeAlgebra ℂ O) Y] {b : O → End ℂ Y}

theorem Acts.tower (h : Acts b) : IsScalarTower ℂ (FreeAlgebra ℂ O) Y :=
  ⟨fun c α y => by rw [h (c • α), h α, map_smul, LinearMap.smul_apply]⟩

theorem Acts.gen (h : Acts b) (o : O) (y : Y) : FreeAlgebra.ι ℂ o • y = b o y := by rw [h, FreeAlgebra.lift_ι_apply]

theorem Acts.simple (h : Acts b) (hb : Simple b) : IsSimpleModule (FreeAlgebra ℂ O) Y := by
  have := h.tower
  have := hb.1
  rw [isSimpleModule_iff]
  refine ⟨fun N => ?_⟩
  have := hb.2 (N.restrictScalars ℂ) fun o y hy => by
    rw [← h.gen]; exact N.smul_mem _ hy
  rwa [Submodule.restrictScalars_eq_bot_iff, Submodule.restrictScalars_eq_top_iff] at this

def up [Module (FreeAlgebra ℂ O) X] {a : O → End ℂ X} (hb : Acts b) (ha : Acts a) (f : Y →ₗ[ℂ] X) (hf : IsEquivariant₂ b a f) :
    Y →ₗ[FreeAlgebra ℂ O] X where
  toFun := f
  map_add' := f.map_add
  map_smul' α y := by rw [RingHom.id_apply, hb, ha, eqv_lift hf]
end IsotypicModules
open IsotypicModules

theorem density : Density := by
  intro O Y _ _ b hb hs s f
  obtain ⟨_, h⟩ := exists_acts b
  have := h.tower
  have := h.simple hb
  let F : End (End (FreeAlgebra ℂ O) Y) Y :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun g y => by
        obtain ⟨c, hc⟩ := hs (g.restrictScalars ℂ) fun o z => by
          rw [← h.gen, ← h.gen]; exact g.map_smul _ _
        have hc' : ∀ z, g z = c • z := hc
        change f (g y) = g (f y)
        rw [hc', hc', map_smul] }
  obtain ⟨α, hα⟩ := jacobson_density F s
  exact ⟨α, fun y hy => (h α y).symm.trans (hα y hy).symm⟩

open Polynomial in
theorem dixmier : DixmierSchurLemma := by
  classical
  intro O V _ _ b hi hr T hT
  by_contra hc0
  have hc : ∀ c : ℂ, (T - c • 1 : End ℂ V) ≠ 0 := fun c h => hc0 ⟨c, fun y => by
    have := LinearMap.congr_fun (sub_eq_zero.1 h) y
    simpa using this⟩
  have := hi.1
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have cm : ∀ (c : ℂ) o y, (T - c • 1 : End ℂ V) (b o y) = b o ((T - c • 1 : End ℂ V) y) := fun c o y => by
    simp [hT o y]
  have inj : ∀ c : ℂ, Function.Injective (T - c • 1 : End ℂ V) := fun c => by
    rcases hi.2 (LinearMap.ker (T - c • 1 : End ℂ V)) (fun o y hy => by
      rw [LinearMap.mem_ker] at hy ⊢; rw [cm, hy, map_zero]) with h | h
    · exact LinearMap.ker_eq_bot.1 h
    · exact absurd (LinearMap.ker_eq_top.1 h) (hc c)
  have sur : ∀ c : ℂ, Function.Surjective (T - c • 1 : End ℂ V) := fun c => by
    rcases hi.2 (LinearMap.range (T - c • 1 : End ℂ V)) (fun o y hy => by
      obtain ⟨z, rfl⟩ := hy; exact ⟨_, cm c o z⟩) with h | h
    · exact absurd (LinearMap.range_eq_bot.1 h) (hc c)
    · exact LinearMap.range_eq_top.1 h
  have lin : ∀ c : ℂ, aeval (T : End ℂ V) (X - C c) = T - c • 1 := fun c => by
    simp [Algebra.algebraMap_eq_smul_one]
  have pinj : ∀ p : ℂ[X], p ≠ 0 → Function.Injective (aeval (T : End ℂ V) p) := by
    intro p
    induction h : p.natDegree using Nat.strong_induction_on generalizing p with
    | _ k ih =>
      intro hp
      by_cases h0 : p.degree = 0
      · rw [eq_C_of_degree_eq_zero h0] at hp ⊢
        intro u v e
        simpa [Algebra.algebraMap_eq_smul_one, smul_right_inj (C_ne_zero.1 hp)] using e
      · obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p h0
        obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 hc
        have hq : q ≠ 0 := right_ne_zero_of_mul hp
        rw [map_mul, lin]
        refine (inj c).comp (ih q.natDegree ?_ q rfl hq)
        rw [← h, natDegree_mul (X_sub_C_ne_zero c) hq, natDegree_X_sub_C]; omega
  choose y hy using fun c => sur c x
  have li : LinearIndependent ℂ y := by
    refine linearIndependent_iff'.2 fun s m hm i hi => ?_
    let p : ℂ[X] := ∑ i ∈ s, C (m i) * ∏ j ∈ s.erase i, (X - C j)
    have h1 : aeval (T : End ℂ V) p x = aeval (T : End ℂ V) (∏ j ∈ s, (X - C j)) (∑ i ∈ s, m i • y i) := by
      simp only [p, map_sum, LinearMap.sum_apply, map_smul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← s.prod_erase_mul _ hi, map_mul, map_mul, lin, Module.End.mul_apply, Module.End.mul_apply, hy]
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hm, map_zero] at h1
    have p0 : p = 0 := by
      by_contra h; exact hx (pinj p h (by rw [h1, map_zero]))
    have := congrArg (Polynomial.eval i) p0
    simp only [p, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X, eval_zero] at this
    rw [Finset.sum_eq_single i (fun j hj hji => by
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hji.symm, hi⟩) (sub_self i), mul_zero])
      (fun h => absurd hi h)] at this
    exact (mul_eq_zero.1 this).resolve_right (Finset.prod_ne_zero_iff.2 fun j hj =>
      sub_ne_zero.2 (Finset.ne_of_mem_erase hj).symm)
  have r := li.cardinal_le_rank.trans hr
  rw [Cardinal.mk_complex] at r
  exact absurd r (not_le.2 Cardinal.aleph0_lt_continuum)

theorem isotypic : Isotypic := by
  intro ι X Y O _ _ _ _ a i b hj hb ⟨f, f0, hf⟩
  obtain ⟨_, hY⟩ := exists_acts b
  obtain ⟨_, hX⟩ := exists_acts (a i)
  have := hY.tower
  have := hX.tower
  have := hY.simple hb
  have top : isotypicComponent (FreeAlgebra ℂ (O i)) X Y = ⊤ := by
    have := hj.2.2 ((isotypicComponent (FreeAlgebra ℂ (O i)) X Y).restrictScalars ℂ) (by
      rintro ⟨j, o⟩ x hx
      by_cases e : j = i
      · subst e
        change a j o x ∈ isotypicComponent (FreeAlgebra ℂ (O j)) X Y
        rw [← hX.gen]; exact Submodule.smul_mem _ _ hx
      · exact (up hX hX (a j o) fun o' z => LinearMap.congr_fun (hj.1 j i e o o').eq z).le_comap_isotypicComponent Y hx)
    rw [Submodule.restrictScalars_eq_bot_iff, Submodule.restrictScalars_eq_top_iff] at this
    refine this.resolve_left fun h => f0 ?_
    have inj : Function.Injective (up hY hX f hf) :=
      LinearMap.injective_of_ne_zero fun h0 => f0 (LinearMap.ext fun y => LinearMap.congr_fun h0 y)
    have le : LinearMap.range (up hY hX f hf) ≤ isotypicComponent (FreeAlgebra ℂ (O i)) X Y :=
      le_sSup ⟨(LinearEquiv.ofInjective _ inj).symm⟩
    rw [h] at le
    exact LinearMap.ext fun y => (Submodule.mem_bot _).1 (le ⟨y, rfl⟩)
  have : IsSemisimpleModule (FreeAlgebra ℂ (O i)) X :=
    IsSemisimpleModule.congr (LinearEquiv.ofTop _ top).symm
  obtain ⟨J, ⟨E⟩⟩ := (IsIsotypicOfType.of_isotypicComponent_eq_top top).linearEquiv_finsupp
  refine ⟨J, E.restrictScalars ℂ, fun o x j => ?_⟩
  change E (a i o x) j = b o (E x j)
  rw [← hX.gen, ← hY.gen, map_smul, Finsupp.smul_apply]

end MainClauses.ArithmeticGeometry.FlathDecomposition
