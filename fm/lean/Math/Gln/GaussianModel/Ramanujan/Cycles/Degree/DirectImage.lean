import Gln.GaussianModel.Ramanujan.Cycles.Degree.Points
import Gln.GaussianModel.Ramanujan.Cycles.Degree.Multiplicity
import Gln.GaussianModel.Ramanujan.Cycles.Pushforward.Basic
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.ClosedSubscheme

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory Test Covering
variable {k : Type} [Field k] {X Y : Variety k} {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M]
  {C : X.Covering Γ} {D : Y.Covering Γ} {ρ : Representation ℂ Γ M} {B : Type*} [AddCommGroup B] [Module ℂ B] {φ : X.Point → M →ₗ[ℂ] B}
  {V : X.Mod} {x : X.Point} {y : Y.Point}

theorem Map.Same.fwdDiff_euler {f : Map Y X} [f.Linear] {N : Y.Mod} (S : f.Same V N) (l : List X.G) (g : X.G) :
    (l.map f.deg).foldr fwdDiff N.euler (f.deg g) = l.foldr fwdDiff V.euler g := by
  induction l generalizing g with
  | nil => exact S.euler g
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, fwdDiff, ← map_add, ih]

theorem Map.Onto.number_pt (f : Map Y X) [h : f.Onto] (y : Y.Point) (l : List X.G) : (f.pt y).number l = y.number (l.map f.deg) := by
  have S : f.Same (f.pt y).sheaf y.sheaf := Map.Tight.same (N := y.sheaf) (f.tight_of_le h.le_irr) h.deg_bijective.1
    (Submodule.mapQ _ _ f.ring.toSemilinearMap (ideal_pt f y).le)
    ⟨Ideal.quotientMap_injective' (H := (ideal_pt f y).le) (ideal_pt f y).ge, Ideal.quotientMap_surjective (H := (ideal_pt f y).le) h.surjective⟩
    (by rintro g _ ⟨a, m, rfl⟩; exact ⟨_, f.map_mem m, rfl⟩)
  rw [Point.number, ← S.fwdDiff_euler, map_zero, Point.number]

variable [X.Projective] [Y.Projective]

theorem Mod.IsCoherentSupportedIn.fwdDiff_euler_eq (o : V.IsCoherentSupportedIn (.Ici x)) {l : List X.G} (e : x.dim ≤ l.length) : l.foldr fwdDiff V.euler 0 = x.mult V * x.number l := by
  let T := Covering.trivial X Unit x.ideal
  have o' : V.IsCoherentSupportedIn (T.dom (.trivial ℂ Unit ℂ) fun _ => 1) := o.mono fun y l => ⟨l, fun _ _ => rfl⟩
  have c : T.Compatible (.trivial ℂ Unit ℂ) fun _ => .id := compatible_const fun _ _ => rfl
  have z := prod_chern_mem_below (j := 0) l (below_mono (by omega) (of_sub_gen o' o.supp))
  rw [below_zero, Submodule.mem_bot, map_sub, sub_eq_zero] at z
  have d := c.degree_prod_chern o' (b := 1) (fun _ _ => rfl) fun y m => (Point.dim_anti (o.supp m)).trans e
  rw [z, map_nsmul, map_nsmul, c.degree_prod_chern_gen (le_refl x.ideal) e] at d
  exact Int.cast_injective (α := ℂ) (by simpa using d.symm)

theorem Covering.Compatible.degree_push (h : C.Compatible ρ φ) (f : D.Hom C) [f.Onto] (t : D.Test ρ) :
    degree φ (f.push t) = degree (fun y => φ (f.pt y)) t := by
  refine LinearMap.congr_fun (gen_ext (φ := degree φ ∘ₗ f.push) fun y z m => ?_) t
  rw [LinearMap.comp_apply, f.push_gen, h.degree_gen (f.mem_Z.1 z), (h.comap f).degree_gen z]
  exact congrArg (· • _) (Map.Onto.number_pt f.toMap y [])

theorem Covering.Hom.push_point [IsGround k] (f : D.Hom C) [f.Onto] (z : y ∈ D.Z) (m : M) : f.push (D.point ρ y m) = C.point ρ (f.pt y) m := by
  obtain ⟨w, l, c⟩ := y.exists_isMax
  rw [point_eq_gen z l c, f.push_gen, point_eq_gen (f.mem_Z.1 z) (f.pt_mono l) (by simpa), spread, spread, f.move_eq z l]

end RamanujanBound.Variety
