import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ExactLattices.TorsionFreeSheaf
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.TameSubmodules

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost)
open scoped ENNReal
open Summit.Products.Rough (HasLengths hom_act)
variable {P K V : Type} [Divisors P] {d : ℕ} {X X₁ : Summit.Model P d} {H : (convex P).Convex} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] {ρ : P → P}

variable (X₁ X H ρ) in
structure Turning where
  shift : Shift X₁.self X.self ρ
  same : Summit.Robustness.SameDegrees H H ρ
  fn : X₁.self.Fn →+* X.self.Fn
  eq (s) : fn (X₁.self.fn s) = X.self.fn (shift.ring s)

namespace Turning
variable (e : Turning X X₁ H ρ)

abbrev deg := e.shift.deg e.same
abbrev map := e.shift.map e.same.mem

section
variable {Λ : Type} [Ring Λ] [Module Λ V] {y : X.self.Fn →+* Module.End Λ V} (A R : Join.Lattice H y)

def lattice : Join.Lattice H (y.comp e.fn) := A.pull e.deg fun a b _ m =>
  ⟨_, of_mem _ _, congrArg y ((congrArg X.self.fn (value_of (g := e.deg b - e.deg a) (e.shift.mem (value_mem m)))).trans (e.eq _).symm)⟩

abbrev side : Join.Side X₁ H Λ := ⟨y.comp e.fn, e.lattice A, e.lattice A ⊓ e.lattice R⟩
end

variable {y : X.self.Fn →+* Module.End Kᵐᵒᵖ V} (A R : Join.Lattice H y)

def toLattice : e.map.res A.itself ⟶ (e.lattice A).itself := GrMod.homMk (fun _ => 𝟙 _) fun a b x m => by
  obtain ⟨s, k, rfl⟩ := exists_of m
  rw [e.map.res_act _ k]
  refine ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext ((A.val_act (of_mem ..) v).trans (.trans ?_ ((e.lattice A).val_act m v).symm)))
  exact congrArg (y · v.1) ((congrArg X.self.fn (value_of (e.shift.mem k))).trans ((e.eq s).symm.trans (congrArg (e.fn <| X₁.self.fn ·) (value_of k).symm)))

variable {A} (fin : A.IsFinite)
include fin

theorem nonempty_iso : Nonempty (e.map.res (A.sp R) ≅ (e.lattice A).sp (e.lattice R)) := by
  have fin' : (e.lattice A).IsFinite := fun _ => fin _
  have : HasLengths (A.mod R) := fun a => ⟨fin.hasRows R a⟩
  rw [fin.sp_eq, fin'.sp_eq]
  refine ⟨Diagonal.SheafComparison.resIso e.map (A.mod R) ≪≫ Rate.Fast.toSpaces.mapIso (ObjectProperty.isoMk _ (Axes.Hom.isoMk' (fun _ => .refl _) fun a b x _ => ?_))⟩
  refine ModuleCat.hom_ext (LinearMap.ext (Quotient.ind fun v => ?_))
  exact (hom_act ((Values.gradedRestrictionFunctor e.map).map (A.toMod R)) x v).symm.trans (hom_act (e.toLattice A ≫ (e.lattice A).toMod (e.lattice R)) x v)

theorem exists_same : ∃ f : (e.side A R).G.sp (e.side A R).N ⟶ e.map.res (A.sp R), ∀ a, isoError (f.app a) ≤ 0 := by
  obtain ⟨⟨i⟩, f, z⟩ := And.intro (e.nonempty_iso R fin) (exists_error (A := e.lattice A) (fun _ => fin _) le_rfl (inf_le_right (a := e.lattice A) (b := e.lattice R)))
  exact ⟨f ≫ i.inv, fun a => (isoError_comp_le (f.app a) (i.inv.app a)).trans_eq (by rw [z a rfl (inf_left_idem ..), isoError_of_isIso, add_zero])⟩

theorem irregularity_side_quotient_le [NeZero d] {p : Deg H} (am : IsAmple (X₁.self.all.rich H) p) (am' : IsAmple (X.self.all.rich H) (e.deg p)) {x η : ℝ} (pos : 0 ≤ η)
    (l : ∀ k ≤ (d + 2) * (d + 1 + 2) + (d + 1), Ranks.koszulHomologyLength₃ am'.axes (A.sp R) ((x + k) • e.deg p) ≤ η) :
    Ranks.koszulHomologyLength₃ am.axes ((e.side A R).G.sp (e.side A R).N) (x • p) ≤ Hodge.flawCostConstant d (d + 1) * η := by
  obtain ⟨f, z⟩ := e.exists_same R fin
  obtain ⟨𝔹, _, h, k⟩ := Values.exists_image (e.shift.proper e.same.mem) am.axes (by rw [am.axes_h]; exact am')
  refine (Ranks.defect_le_add_of_isoError_le f fun _ _ => z _).1.trans ?_
  rw [mul_zero, add_zero, Values.defect_res_eq e.map h k]
  refine Values.defect_le_of_change_axes (𝔸 := am'.axes) (by rw [h, am.axes_h, am'.axes_h]; rfl) (by rw [am'.axes_h]; exact am'.nef) pos fun k m => le_of_eq_of_le (congrArg _ ?_) (l k m)
  rw [am'.axes_h, add_smul, Nat.cast_smul_eq_nsmul]; rfl

end Turning
end FormsAsCovers.Summit.Robustness.Covers
