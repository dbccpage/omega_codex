import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.PrimeTransport
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Points
import Gln.GaussianModel.MaassForms.RichFields.CompositumEmbedding
import Gln.GaussianModel.MaassForms.RichFields.AmbientField

noncomputable section
namespace SteinbergRankThree.Constants
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Topology TopologicalSpace
open Maass.Legs (covers eventually_le_covers eq_of_act_eq)

variable {L L' : Lin} [World L] [World L'] {Θ : Integers.Theta L} {Θ' : Integers.Theta L'} {Z Z' : Flow} {N : Cover Θ Z} {N' : Cover Θ' Z'}
  {j : PartialFieldEmb N.field L'} {ι : Type} [Finite ι] {X : L.Sub ι}

structure KeepsTheta (j : PartialFieldEmb N.field L') (Θ' : Integers.Theta L') : Prop where
  theta (t) : Θ'.A t = j (Θ.A t)
  const {ι : Type} [Finite ι] {X : L.Sub ι} : Neutral X → Neutral (j X)

namespace KeepsTheta
variable (h : KeepsTheta j Θ')
include h

theorem mem (x : Θ.field X) : Θ'.field (j X) :=
  ((fieldOf_le (F := j.preimage Θ'.field)).2 ⟨fun _ _ _ n => ⟨N.act.constants_le n, Θ'.constants_le (h.const n)⟩,
    fun t => ⟨N.le (Θ.mem t), (congrArg (Θ'.field ·) (h.theta t)).mp (Θ'.mem t)⟩⟩ x).2

theorem act_eq {z u} (p : Z.pos z = Z'.pos u) (x : Θ.field X) : N'.act u (j X) = j (N.act z X) :=
  fieldOf_ext ((N'.act u).comp (j.restrict N.le) fun _ _ _ x => N'.le (h.mem x)) (j.comp (N.act z) fun _ _ _ => N.act.mem z) le_rfl N.le
    (fun n => by simp [N.act.const z n, N'.act.const u (h.const n)]) (fun t => by simp [← h.theta, N.act_theta, N'.act_theta, p]) x

theorem eventually_le [HasCopies L] [HasCopies L'] : ∀ᶠ N' in covers Θ', j.range ≤ N'.2.field := by
  obtain ⟨H, E, c, -⟩ := Galois.compositum (fun _ : Unit => N.galExt) (fun _ => j) Θ'.field (fun _ => Integers.rich Θ.constants_le) fun _ _ _ _ => h.mem
  have : CompactSpace H := isCompact_iff_compactSpace.1 c.isCompact
  have : MetrizableSpace H := IsEmbedding.subtypeVal.metrizableSpace
  obtain ⟨M, e, -⟩ := exists_cover Θ'.cover.toAbove E
  exact (eventually_le_covers M).mono fun _ l _ _ _ x => l (e.ge (SubField.sup_right (SubField.mem_iSup () x)))

theorem exists_hom (le : j.range ≤ N'.field) : ∃ f : Z' →ₜ* Z, (∀ u, Z.pos (f u) = Z'.pos u) ∧
    ∀ {ι : Type} [Finite ι] (u) {X : L.Sub ι}, N.field X → N'.act u (j X) = j (N.act (f u) X) := by
  replace le := j.range_le.1 le
  have ex (u : Z') : ∃ g : Z.ker, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N.field X → N'.act u (j X) = j (N.act (Z.real (Z'.pos u)) (N.act g X)) :=
    N.galExt.conjugate (j.comp (N.act (Z.real (Z'.pos u))) fun _ _ _ => N.act.mem _) ((N'.act u).comp j le) fun _ _ _ => h.act_eq (by simp)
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

variable [Integers.Large L] [Integers.Large L']

theorem rk_inf (z) (x : N.field X) {C : L'.Sub ι} (c : Neutral C) : rk (j (N.act z X) ⊓ C) = rk (j X ⊓ C) := by
  obtain ⟨⟨Z', N'⟩, le⟩ := h.eventually_le.exists
  obtain ⟨f, pos, act⟩ := h.exists_hom (N' := N') le
  obtain ⟨K, _, _, 𝓔, base⟩ := exists_enlargement N (j.restrict N.act.constants_le)
  have point : 𝓔.Over j := fun _ _ _ _ => by rw [base]; rfl
  have key z : rk (j (N.act z X) ⊓ C) = rk (𝓔.old X ⊓ 𝓔.const C) := by
    have far : Tendsto (fun t => z * f (Z'.real t)) atTop (cocompact Z) := by
      refine (tendsto_comap_iff.2 (Tendsto.mono_right ?_ atTop_le_cocompact)).mono_right (comap_cocompact_le Z.continuous_pos)
      simpa [Function.comp_def, pos] using tendsto_atTop_add_const_left _ (Z.pos z) tendsto_id
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun t => ?_) ((point.tendsto x C).comp far)
    have y := N.act.mem z x
    have y' : N'.field _ := le (j.range_self y)
    have c' := N'.act.constants_le c
    rw [Function.comp_apply, N.act.mul_apply _ _ x, ← act _ y, ← (N'.act (Z'.real t)).rk_eq (N'.field.inf y' c'), (N'.act _).map_inf y' c',
      N'.act.const _ c]
  rw [key, ← key 1, N.act.one_apply x]

theorem mem_iff (x : N.field X) : Θ.field X ↔ Θ'.field (j X) := ⟨h.mem, fun m => N.fixed x fun g p => by
  obtain ⟨τ, const, old⟩ := (PartialFieldEmb.refl (constants L')).exists_sup ((j.comp (N.act g) fun _ _ _ => N.act.mem g).comp j.symm fun _ _ _ => j.symm_mem)
    fun _ _ Y C y c => by
      obtain ⟨X, x, rfl⟩ := j.range_apply.1 y
      simpa [x] using h.rk_inf g x c
  have act {ι : Type} [Finite ι] {X : L.Sub ι} (x : N.field X) : τ (j X) = j (N.act g X) := by simpa [x] using old (j.range_self x)
  have le : Θ'.field ≤ constants L' ⊔ j.range :=
    fieldOf_le.2 ⟨le_sup_left, fun t => h.theta t ▸ SubField.sup_right (j.range_self (N.le (Θ.mem t)))⟩
  exact (j.eq_iff (N.act.mem _ x) x).1 <| (act x).symm.trans <| fieldOf_ext τ (.refl ⊤) le le_top const
    (fun t => by simp [h.theta, act (N.le (Θ.mem t)), N.act_theta, p]) m⟩

theorem exists_extends (le : j.range ≤ N'.field) : ∃ f, Extends N N' j f := by
  obtain ⟨f, pos, act⟩ := h.exists_hom le
  refine ⟨f, fun z => ?_, pos, h.theta, h.const, fun x => le (j.range_self x), act⟩
  obtain ⟨r, -, s, e⟩ := N.galExt.exists_onto N'.galExt j (fun _ _ _ => h.mem_iff) le
  obtain ⟨g, k⟩ := s ⟨z * (f (Z'.real (Z.pos z)))⁻¹, by simp [pos]⟩
  have : f g = r g := eq_of_act_eq N ((pos _).trans (Eq.trans g.2 (Eq.symm (r g).2))) fun ι _ X m =>
    (j.eq_iff (N.act.mem _ m) (N.act.mem _ m)).1 ((act _ m).symm.trans (e g m))
  exact ⟨g * Z'.real (Z.pos z), by simp [this, k]⟩

end KeepsTheta
end SteinbergRankThree.Constants
