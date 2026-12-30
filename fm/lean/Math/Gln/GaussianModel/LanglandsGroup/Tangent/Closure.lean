import Gln.GaussianModel.LanglandsGroup.Tangent.Defs
import Gln.GaussianModel.MaassForms.TwoLegs.Covers.LargeCovers
import Gln.GaussianModel.MaassForms.RichFields.Subfield

namespace LanglandsGroupTheory.KeepsFlow
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Topology
open Maass.Legs (eq_of_act_eq)

variable {L L' : Lin} [World L] [World L'] {Θ : Integers.Theta L} {Θ' : Integers.Theta L'} {Z Z' : Flow} {N : Cover Θ Z} {N' : Cover Θ' Z'}

variable (N) in
theorem exists_extend [HasCopies L] {τ : PartialFieldEmb Θ.field L'} (h : KeepsFlow Θ Θ' τ) (abs : IsAbsolute N') :
    ∃ j : PartialFieldEmb N.field L', KeepsFlow Θ Θ' j ∧ j.range ≤ N'.field := by
  obtain ⟨j, into, e⟩ := IsClosure.embeds abs (M := N.field) ⟨_, _, _, inferInstance, inferInstance, inferInstance, ⟨N.galExt⟩⟩
    (Integers.rich Θ.constants_le) τ fun _ _ _ ⟨X, m, x⟩ => x ▸ h.mem m
  exact ⟨j, h.congr e, fun _ _ _ ⟨X, m, x⟩ => x ▸ (into m).2⟩

theorem exists_hom {j : PartialFieldEmb N.field L'} (h : KeepsFlow Θ Θ' j) (le : j.range ≤ N'.field) : ∃ f : Z' →ₜ* Z, (∀ u, Z.pos (f u) = Z'.pos u) ∧
    ∀ {ι : Type} [Finite ι] (u) {X : L.Sub ι}, N.field X → N'.act u (j X) = j (N.act (f u) X) := by
  replace le := j.range_le.1 le
  have ex (u : Z') : ∃ g : Z.ker, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N.field X → N'.act u (j X) = j (N.act (Z.real (Z'.pos u)) (N.act g X)) :=
    N.galExt.conjugate (j.comp (N.act (Z.real (Z'.pos u))) fun _ _ _ => N.act.mem _) ((N'.act u).comp j le) fun _ _ _ => h.act_eq N N' (by simp)
  choose g hg using ex
  let f (u : Z') : Z := g u * Z.real (Z'.pos u)
  have pos u : Z.pos (f u) = Z'.pos u := by simp [f, Z.mem_ker.1 (g u).2]
  have act {ι : Type} [Finite ι] u {X : L.Sub ι} (m : N.field X) : N'.act u (j X) = j (N.act (f u) X) := by rw [hg u m, N.act.apply_apply _ _ m]
  have mul u u' : f (u * u') = f u * f u' := eq_of_act_eq N (by simp [pos]) fun ι _ X m => (j.eq_iff (N.act.mem _ m) (N.act.mem _ m)).1 <| by
    rw [← act _ m, N.act.mul_apply (f u) _ m, ← act _ (N.act.mem _ m), ← act _ m, N'.act.mul_apply _ _ (le m)]
  have c : Continuous g := N.galExt.continuous_of fun ι _ X m => continuous_iff_continuousAt.2 fun z => tendsto_iff_dist_tendsto_zero.2 <| by
    have y := N.act.mem (g z : Z) m
    have c₁ := N'.act.continuous (le m)
    have c₂ := j.continuous (fun u : Z' => N.act.mem (Z.real (Z'.pos u)) y) ((N.act.continuous y).comp (by fun_prop))
    refine ((c₁.dist c₂).tendsto' z 0 (dist_eq_zero.2 (hg z m))).congr fun u => ?_
    have x := N.act.mem (g u : Z) m
    rw [hg u m]
    exact (j.dist_eq (N.act.mem _ x) (N.act.mem _ y)).trans ((N.act _).dist_eq x y)
  exact ⟨⟨.mk' f mul, (continuous_subtype_val.comp c).mul (by fun_prop)⟩, pos, act⟩

end LanglandsGroupTheory.KeepsFlow
