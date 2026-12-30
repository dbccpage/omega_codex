import Gln.GaussianModel.Ramanujan.Cycles.Degree.FiniteMapDegree
import Gln.GaussianModel.Ramanujan.Cycles.FrobeniusGrading.Grading

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory Test Covering
variable {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective] {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M]
  {C : X.Covering Γ} {D : Y.Covering Γ} {ρ : Representation ℂ Γ M} {B : Type*} [AddCommGroup B] [Module ℂ B] {φ : X.Point → M →ₗ[ℂ] B}
  {x : X.Point} {y : Y.Point} {j : ℕ} {t : C.Test ρ}

theorem Test.injective_of_gen (T : Module.End ℂ (C.Test ρ))
    (h : ∀ x ∈ C.Z, ∀ m, ∃ a : ℂ, a ≠ 0 ∧ T (C.gen ρ x m) - a • C.gen ρ x m ∈ C.below ρ x.dim) : Injective T := by
  let H : Submodule ℂ (C.Test ρ) :=
    { carrier := {t | ∃ q : Polynomial ℂ, q.eval 0 ≠ 0 ∧ q.aeval T t = 0}
      zero_mem' := ⟨1, by simp⟩
      add_mem' := fun ⟨q, n, a⟩ ⟨r, n', b⟩ => ⟨q * r, by simp [n, n'], by rw [map_add]; nth_rw 1 [mul_comm]; simp [a, b]⟩
      smul_mem' := fun c _ ⟨q, n, a⟩ => ⟨q, n, by simp [a]⟩ }
  have le (j) : C.below ρ j ≤ H := by
    induction j using Nat.strong_induction_on with | _ j ih
    refine below_le fun x z d m => ?_
    obtain ⟨a, n, e⟩ := h x z m
    obtain ⟨q, n', e⟩ := ih _ d e
    exact ⟨q * (.X - .C a), by simp [n, n'], by rwa [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]⟩
  refine (injective_iff_map_eq_zero T).2 fun t z => ?_
  obtain ⟨q, n, e⟩ := le _ ((below_eq_top X.dim.lt_succ_self).ge (Submodule.mem_top (x := t)))
  rwa [Module.End.aeval_apply_of_mem_apply_eq_smul (μ := 0) (by simpa), smul_eq_zero_iff_right n] at e

theorem Map.index_pos (f : Map Y X) [f.Linear] [f.Finite] (y : Y.Point) : 0 < f.index y :=
  Point.mult_pos (V := Y.O.quot ((f.pt y).ideal.map f.ring)) .of_finite (fun z m l => (Point.dim_lt l).not_ge <| by
    simpa using Point.dim_anti (x := f.pt y) (y := f.pt z) (f.le_pt.2 (supp_quot_ring.le m))) (supp_quot_ring.ge (f.le_pt.1 le_rfl))

namespace Covering.Hom
variable (f : D.Hom C) [f.Linear] [f.Finite]

def trace : D.Test ρ →ₗ[ℂ] C.Test ρ := lift fun y V m => C.of ρ (C.spread ρ (f.pt y) m) (f.toMap.push V)

theorem trace_symbol {V : Y.Mod} (z : y ∈ D.Z) (o : V.Over y) (m : M) :
    f.trace (D.symbol ρ y V m) = C.of ρ (C.spread ρ (f.pt y) m) (f.toMap.push V) := by
  have O {y} {V : Y.Mod} (z : y ∈ D.Z) (o : V.Over y) (m : M) : (f.toMap.push V).IsCoherentSupportedIn (C.dom ρ (C.spread ρ (f.pt y) m)) :=
    (f.on_push_Ici o).mono (isUpperSet_dom.Ici_subset (mem_dom_spread (f.mem_Z.1 z) m))
  refine lift_symbol' (fun c => ⟨fun _ o n => of_null (f.null_push_of_over o n), fun u v h o i e s => ?_, fun {y w V} h l o => ?_⟩)
    (fun y z V o => ⟨fun m n => ?_, fun a m => ?_⟩) z o m
  · exact (C.isAdditive_of ρ _).exact _ _ (O h.1 o _) (f.pushMap_injective i) (f.pushMap_exact e) (f.pushMap_surjective s)
  · refine of_congr (O (mem_Z_of_le h.1 l) o _) fun x m => ?_
    simp [spread, h.2 w l, f.move_eq h.1 l, ← C.move_mul (f.mem_Z.1 h.1) (f.pt_mono l) ((f.on_push_Ici o).supp m)]
  · simpa using isRule_of.linear (c'' := C.spread ρ (f.pt y) (m + n)) 1 1 (O z o m) (O z o n) (by simp [spread])
  · simpa using isRule_of.linear (c'' := C.spread ρ (f.pt y) (a • m)) a 0 (O z o m) (O z o m) (by simp [spread])

theorem trace_gen_sub (y : Y.Point) (m : M) : f.trace (D.gen ρ y m) - f.degreeAt y • C.gen ρ (f.pt y) m ∈ C.below ρ y.dim := by
  by_cases z : y ∈ D.Z; swap
  · simp [gen_of_notMem z, gen_of_notMem (f.mem_Z.not.1 z)]
  have o := f.on_push_Ici y.over
  have e := of_sub_gen (o.mono (isUpperSet_dom.Ici_subset (mem_dom_spread (ρ := ρ) (f.mem_Z.1 z) m))) o.supp
  rwa [spread_self (f.mem_Z.1 z), ← f.trace_symbol z y.over, f.dim_pt] at e

theorem trace_mem_below {t : D.Test ρ} (h : t ∈ D.below ρ j) : f.trace t ∈ C.below ρ j :=
  below_le (H := (C.below ρ j).comap f.trace) (fun y _ d m => by
    simpa using add_mem (below_mono d.le (f.trace_gen_sub (ρ := ρ) y m)) (nsmul_mem (gen_mem_below ((f.dim_pt y).trans_lt d) m) (f.degreeAt y))) h

variable [X.Integral] [C.Smooth] [D.Smooth] [Y.Integral] (s : Surjective f.pt)
include s

theorem flatOn_of_finite : f.FlatOn D.Z :=
  Smooth.regularAlong.flatOn f.toMap (fun _ z => Smooth.regularAlong _ (f.mem_Z.1 z)) fun _ _ _ _ _ => by simpa using f.dim_le_of_surjective s

theorem pull_gen_sub_of_finite (x : X.Point) (m : M) :
    f.pull (C.gen ρ x m) - ∑ y ∈ (f.finite_fibre x).toFinset, f.index y • D.gen ρ y m ∈ D.below ρ x.dim :=
  f.pull_gen_sub _ ((f.flatOn_of_finite s).mono Set.inter_subset_right) (fun y h => by obtain rfl : f.pt y = x := (by simpa using h); simp)
    (fun y l n => by simpa using Point.dim_lt (l.lt_of_ne (Ne.symm (by simpa using n)))) m

theorem pull_cyc_of_finite {p : ℕ} [CharP k p] [Fact p.Prime] (x : X.Point) (m : M) :
    f.pull (C.cyc ρ x m) = ∑ y ∈ (f.finite_fibre x).toFinset, f.index y • D.cyc ρ y m :=
  f.pull_cyc_of_flat (j := x.dim) _ ((f.flatOn_of_finite s).mono Set.inter_subset_right)
    (fun y h => by obtain rfl : f.pt y = x := (by simpa using h); simp)
    (fun y l n => by simpa using Point.dim_lt (l.lt_of_ne (Ne.symm (by simpa using n))))
    (by rw [f.dim_le_of_finite.antisymm (f.dim_le_of_surjective s)]) m

theorem pull_injective : Injective (f.pull (ρ := ρ)) := by
  refine .of_comp (f := f.trace) (injective_of_gen (f.trace ∘ₗ f.pull) fun x _ m => ?_)
  let F := (f.finite_fibre x).toFinset
  refine ⟨(∑ y ∈ F, f.index y * f.degreeAt y : ℕ), Nat.cast_ne_zero.2 (Finset.sum_pos (fun y _ => mul_pos (f.index_pos y) (f.degreeAt_pos y))
    ((s x).imp fun _ => by simp [F])).ne', ?_⟩
  have e : ∑ y ∈ F, f.index y • (f.trace (D.gen ρ y m) - f.degreeAt y • C.gen ρ x m) ∈ C.below ρ x.dim := sum_mem fun y h => by
    obtain rfl : f.pt y = x := by simpa [F] using h
    rw [f.dim_pt]
    exact nsmul_mem (f.trace_gen_sub y m) _
  rw [Nat.cast_smul_eq_nsmul ℂ]
  simpa [F, smul_sub, Finset.sum_smul, mul_smul] using add_mem (f.trace_mem_below (f.pull_gen_sub_of_finite (ρ := ρ) s x m)) e

theorem degree_pull (c : C.Compatible ρ φ) (h : t ∈ C.below ρ 1) : degree (fun y => φ (f.pt y)) (f.pull t) = f.degreeAt Y.generic • degree φ t := by
  refine below_le (H := LinearMap.eqLocus (degree (fun y => φ (f.pt y)) ∘ₗ f.pull) (f.degreeAt Y.generic • degree φ)) (fun x z d m => ?_) h
  have max := Point.dim_eq_zero.1 (Nat.lt_one_iff.1 d)
  have o := x.over.on_dom (mem_dom_spread (ρ := ρ) z m)
  have flat := f.flatOn_of_finite s
  rw [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.smul_apply]
  rw [c.degree_gen z, gen_eq_of z, f.pull_of_acyclic o (f.rightExact.acyclic_of_injOn flat _),
    (c.comap f).degree_of (V := f.toMap.pull x.sheaf) (b := φ x m) ((f.finOn_tor o).each 0) fun y h => by
      rw [Function.comp_apply, ← max.eq_of_le (x.over.on.supp (f.supp_pull_subset _ h)), spread_self z],
    f.euler_pull_sheaf s max (flat.mono fun y (e : f.pt y = x) => f.mem_Z.2 (e ▸ z)), mul_smul, natCast_zsmul]

theorem degreeOn_pull_of_finite (z : X.generic ∈ C.Z) (h : t ∈ C.below ρ 1) :
    D.degreeOn ρ Y.generic (f.pull t) = f.degreeAt Y.generic • C.degreeOn ρ X.generic t := by
  rw [← f.degree_pull s (compatible_move z fun x _ => generic_le x) h]
  simp only [degreeOn, f.move_eq (f.mem_Z.2 (f.pt_generic s ▸ z)) (generic_le _), f.pt_generic s]

end Covering.Hom
end RamanujanBound.Variety
