import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.TestDistance
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Fibre

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField
open Maass.Adic (Scalars)
open Maass.Reduction.ValuationRanks.Valuations

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {s t θ : ℝ}

variable (K) in
abbrev Tests.of : Tests K := fun θ _ _ _ _ f X => test θ f X

namespace Prevaluation.OfValued

def power (s : ℝ) : Scalars K := (⟨scalarMap s, by simp [Class.subring, Class.HasMap]⟩ : (On (L := K) ∅).subring Unit)

theorem val_power (s : ℝ) : Scalars.val (power s : Scalars K) = scalarMap s := rfl

theorem power_ne_zero (s : ℝ) : (power s : Scalars K) ≠ 0 := fun e => by
  have h := (scalarMap s : K.Map Unit Unit).surjective_iff.1 (scalarMap_bijective s).2
  rw [← val_power, e] at h
  simpa [Lin.Map.range] using congrArg rk h

theorem power_apply (s : ℝ) (x) : sub.onMap (Scalars.val (power s : Scalars K)) x = fun i => scalar s (x i) := by
  rw [← Lin.Map.rel_graph, val_power, ← Hom.map_graph, graph_scalarMap, rel_scalarRel]

theorem mul_apply (y z : Scalars K) (x) : sub.onMap (Scalars.val (y * z)) x = sub.onMap (Scalars.val y) (sub.onMap (Scalars.val z) x) := by
  rw [map_mul]; exact DFunLike.congr_fun (Hom.onMap_comp sub) x

theorem inv_apply (s : ℝ) (x) : sub.onMap (Scalars.val (power s : Scalars K)⁻¹) x = fun i => (scalar s).symm (x i) := by
  have e := mul_apply (power s : Scalars K) (power s)⁻¹ x
  rw [mul_inv_cancel₀ (power_ne_zero s), power_apply] at e
  exact funext fun i => (AddEquiv.eq_symm_apply _).2 ((congrFun e i).symm.trans (by simp))

theorem pol_le {a : K.Map ι κ} (h : ∀ x ∈ (ball 0 : K.Mod ι), sub.onMap a x ∈ (ball 0 : K.Mod κ)) : pol red.toSpec a ≤ 0 := by
  have : (red a.graph).map .fst = ⊤ := by
    rw [← fib_lat, ← fib_map _ (lat_le_ball _), fib_eq_top, lat, Hom.map_graph, ← ball_prod]
    exact fun x m => mem_map_fst.2 ⟨sub.onMap a x, by simp [-ball_prod, Lin.Sub.Rel, Lin.Map.mem_graph, m, h x m]⟩
  rw [pol_eq]; simp [this]

theorem power_mem (s t : ℝ) (x) : sub.onMap (Scalars.val (power s : Scalars K)) x ∈ (ball t : K.Mod Unit) ↔ x ∈ (ball (t - s) : K.Mod Unit) := by
  rw [power_apply, ← mem_twist (t := s) (x := x)]; simp

theorem inv_mem (s t : ℝ) (x) : sub.onMap (Scalars.val (power s : Scalars K)⁻¹) x ∈ (ball t : K.Mod Unit) ↔ x ∈ (ball (s + t) : K.Mod Unit) := by
  rw [inv_apply, ← mem_twist_iff, twist_ball]

end Prevaluation.OfValued

open Prevaluation.OfValued in
variable (K) in
def Prevaluation.of : Prevaluation K where
  Ω := K.Res
  point := red
  const := Data.const
  constants := ⟨const_isRich, const_compatibility, fun _ _ _ _ x y => by rw [← red_sup_const x y]; exact (red.rk_eq _).ge⟩
  power := OfValued.power
  ne_zero := power_ne_zero
  mul_le s t := pol_le fun x m => by
    rw [div_eq_mul_inv, OfValued.mul_apply, OfValued.mul_apply, power_mem, power_mem, OfValued.inv_mem]; convert m using 2; ring
  le_mul s t := pol_le fun x m => by
    rw [div_eq_mul_inv, mul_inv, OfValued.mul_apply, OfValued.mul_apply, power_mem, OfValued.inv_mem, OfValued.inv_mem]; convert m using 2; ring
  zero {s} p := by
    have l : ∀ x ∈ (ball 0 : K.Mod Unit), sub.onMap (Scalars.val (OfValued.power s : Scalars K)) x ∈ (ball s : K.Mod Unit) :=
      fun x m => by rwa [power_mem, sub_self]
    generalize Scalars.val (OfValued.power s : Scalars K) = a at l
    have : (red a.graph).map .snd = ⊥ := by
      rw [← fib_lat, ← fib_map _ (lat_le_ball _), lat, Hom.map_graph, ← ball_prod]
      refine fib_eq_bot (map_le_iff.2 fun x m => ?_) p
      simpa [Lin.Map.mem_graph.1 m.1] using l _ (mem_prod.1 m.2).1
    exact .of_le fun u w r => (mem_bot.1 (this.le (mem_map_snd.2 ⟨u, r⟩))).symm

namespace Prevaluation

@[simp] theorem val_power_of (s : ℝ) : Scalars.val ((of K).power s) = scalarMap s := rfl

theorem scalarRel_unit (s : ℝ) : (scalarRel s : K.Sub (Unit ⊕ Unit)) = scalarGraph s := sub_eq_sub_iff_eq.1 <| Lin.Sub.ext fun x => by
  rw [mem_scalarGraph, ← Sum.elim_comp_inl_inr x, ← Lin.Sub.Rel, rel_scalarRel]
  simp [funext_iff, eq_comm, Unique.forall_iff]

variable (f : Mat ι κ) (X : K.Sub ι)

theorem OfValued.map_snd (s d : ℝ) : (sub (X.comap .fst ⊓ (((of K).power s)⁻¹ • Lin.Map.ofMat f : K.Map ι κ).graph) ⊓
    (ball d : K.Mod ι).prod (ball 0 : K.Mod κ)).map .snd = twist (d - s) ((lat X).map f) ⊓ ball 0 := by
  have a (x) : sub.onMap (((of K).power s)⁻¹ • Lin.Map.ofMat f : K.Map ι κ) x = fun i => (scalar s).symm (f.app x i) := by
    rw [smul_def, Hom.onMap_comp, onMap_diag, Lin.Map.comp_apply, diag_apply]
    simp only [show (of K).power s = OfValued.power s from rfl, OfValued.inv_apply]; simp
  have b : twist s (twist (d - s) ((lat X).map f)) = (sub X ⊓ ball d).map f := by rw [twist_twist, Hom.map_map, twist_lat]; simp
  ext y
  rw [mem_inf, ← mem_twist (t := s) (Y := twist _ _), b, mem_map_snd, Lin.Sub.mem_map, Hom.map_inf, Hom.map_graph, Hom.map_comap]
  simp [-ball_prod, Lin.Sub.Rel, Lin.Map.mem_graph, a, funext_iff, AddEquiv.symm_apply_eq]
  grind

theorem count_of_le (s : ℝ) : (of K).count s f X ≤ rk (lead s ((lat X).map f)) := by
  have e := congrArg (fun Y => fib Y) (OfValued.map_snd f X s 0)
  rw [ball_prod, fib_map _ inf_le_right, fib_inf_ball, fib_inf_ball, fib_sub, zero_sub] at e
  rw [lead, ← e]
  exact rk_mono (α := K.Res.Sub κ) fun y m => mem_map_snd.2 ⟨0, mem_poles.1 m⟩

theorem le_count_of (h : t < s) : rk (lead t ((lat X).map f)) ≤ (of K).count s f X := by
  have p := sub_pos.2 h
  have e := congrArg (fun Y => fib Y) (OfValued.map_snd f X s (s - t))
  rw [fib_map _ (inf_le_right.trans (by rw [← ball_prod]; gcongr)), fib_inf_ball, sub_sub_cancel_left] at e
  rw [lead, ← e]
  refine rk_mono (α := K.Res.Sub κ) fun y m => ?_
  obtain ⟨x, r⟩ := mem_map_snd.1 m
  obtain ⟨a, b⟩ := mem_inf.1 (fib.inf_le _ _ r)
  rw [fib_sub] at a
  obtain rfl : x = 0 := by simpa [fib_ball p] using b
  exact mem_poles.2 a

theorem test_of (p : 0 < θ) : (of K).test θ f X = ValuedField.test θ f X := by
  have m := monotone_rk_lead ((lat X).map f)
  rw [ValuedField.test, len_ball (map_le_ball f (lat_le_ball X)) p.le, Prevaluation.test,
    intervalIntegral.integral_comp_mul_right (fun s => (of K).count s f X) p.ne', zero_mul, one_mul, smul_eq_mul, inv_mul_eq_div]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [m.countable_not_continuousAt.ae_notMem MeasureTheory.volume] with s c _
  exact (count_of_le f X s).antisymm (le_of_tendsto ((not_not.1 c).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio s)))
    (eventually_nhdsWithin_of_forall fun t h => le_count_of f X h))

end Prevaluation
end RankTwoForms
