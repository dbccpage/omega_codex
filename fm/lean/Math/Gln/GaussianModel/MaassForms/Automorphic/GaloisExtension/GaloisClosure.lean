import Gln.GaussianModel.MaassForms.TwoLegs.Covers.LargeCovers
import Gln.GaussianModel.Foundations.Integers.Main
noncomputable section
namespace Maass.LargestGaloisExtension.Space
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter

variable {L : Lin} [World L] {Θ : Integers.Theta L} {G ι : Type} [Group G] [TopologicalSpace G] [Finite ι] {Z Z' : Flow} {X : L.Sub ι}

variable (Θ G) in
structure Closure where
  field : SubField L
  closed : IsClosure Θ.field field
  gal : GalExt Θ.field field G

namespace Closure
variable (Ω : Closure Θ G)

structure Aut where
  out : PartialFieldEmb Ω.field L
  pos : ℝ
  mem {ι : Type} [Finite ι] {X : L.Sub ι} : Ω.field X → Ω.field (out X)
  const {ι : Type} [Finite ι] {X : L.Sub ι} : Neutral X → out X = X
  theta (t) : out (Θ.A t) = Θ.A (t + pos)

@[simps] def aut (g : G) : Ω.Aut :=
  ⟨Ω.gal g, 0, Ω.gal.mem g, fun n => Ω.gal.fixes g (Θ.constants_le n), fun t => by rw [add_zero, Ω.gal.fixes g (Θ.mem t)]⟩

structure IsFlow (β : ℝ → Ω.Aut) : Prop where
  pos (t) : (β t).pos = t
  add {ι : Type} [Finite ι] (s t) {X : L.Sub ι} : Ω.field X → (β (s + t)).out X = (β t).out ((β s).out X)
  comm {ι : Type} [Finite ι] (t g) {X : L.Sub ι} : Ω.field X → (β t).out (Ω.gal g X) = Ω.gal g ((β t).out X)

theorem constants_le : constants L ≤ Ω.field := Θ.constants_le.trans Ω.gal.le

variable [Integers.Large L]

theorem exists_flow [IsTopologicalGroup G] [CompactSpace G] [T2Space G] : ∃ β, Ω.IsFlow β := by
  obtain ⟨β, theta, h, -⟩ := (fieldOfIntegers.2 L Θ).2.2.1.automorphisms Ω.gal Ω.closed
  exact ⟨fun s => ⟨β s, s, fun m => ((h _ _ m).2.2 s).1, fun n => ((h _ _ (Ω.constants_le n)).2.2 s).2.1 n, theta s⟩, fun _ => rfl,
    fun s t _ m => ((h _ _ m).2.2 s).2.2.1 t, fun s g _ m => ((h _ _ m).2.2 s).2.2.2 g⟩

theorem le (M : Cover Θ Z) : M.field ≤ Ω.field := Ω.closed.le M.galExt.isGaloisExt

namespace Aut
variable {Ω} (σ : Ω.Aut) (M : Cover Θ Z)

theorem exists_res : ∃ u, Z.pos u = σ.pos ∧ ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, M.field X → M.act u X = σ.out X := by
  obtain ⟨g, e⟩ := M.galExt.conjugate (M.act (Z.real σ.pos)) (σ.out.restrict (Ω.le M)) fun _ _ _ =>
    fieldOf_ext _ _ M.le M.le (fun n => by simp [n, σ.const n]) (by simp [M.act_theta, σ.theta])
  exact ⟨g * Z.real σ.pos, by simp [Z.mem_ker.1 g.2], fun m => (M.act.mul_apply _ _ m).trans (e m).symm⟩

def res : Z := (σ.exists_res M).choose

@[simp] theorem pos_res : Z.pos (σ.res M) = σ.pos := (σ.exists_res M).choose_spec.1

variable {M}

theorem act_res (m : M.field X) : M.act (σ.res M) X = σ.out X := (σ.exists_res M).choose_spec.2 m

theorem act_mul_res (m : M.field X) (τ : Ω.Aut) : M.act (σ.res M * τ.res M) X = τ.out (σ.out X) := by
  rw [M.act.mul_apply _ _ m, τ.act_res (M.act.mem _ m), σ.act_res m]

theorem map_res {N : Cover Θ Z'} {f} (r : Legs.Restricts N M f) : f (σ.res N) = σ.res M :=
  Legs.eq_of_act_eq M (by simp [r.pos_eq]) fun _ _ _ m => by rw [r.act_eq _ m, σ.act_res m, σ.act_res (r.le m)]

end Aut

variable [CompactSpace G] (M : Cover Θ Z)

theorem exists_hom : ∃ f : G →ₜ* Z, (∀ g, f g = (Ω.aut g).res M) ∧ Set.range f = Z.ker := by
  obtain ⟨f, c, onto, e⟩ := M.galExt.exists_onto Ω.gal ((SitedFieldEmbedding.id L).toPartialFieldEmb _) (fun _ _ _ _ => .rfl) (by rintro _ _ _ ⟨X, m, rfl⟩; exact Ω.le M m)
  exact ⟨⟨Z.ker.subtype.comp f, c.subtype_val⟩,
    fun g => Legs.eq_of_act_eq M ((Z.mem_ker.1 (f g).2).trans (by simp)) fun _ _ _ m => (e g m).symm.trans ((Ω.aut g).act_res m).symm,
    (onto.range_comp Subtype.val).trans Subtype.range_val⟩

def res : G →ₜ* Z := (Ω.exists_hom M).choose

theorem res_apply (g) : Ω.res M g = (Ω.aut g).res M := (Ω.exists_hom M).choose_spec.1 g

theorem range_res : Set.range (Ω.res M) = Z.ker := (Ω.exists_hom M).choose_spec.2

variable {Ω} {β : ℝ → Ω.Aut} (h : Ω.IsFlow β)
include h

omit [CompactSpace G] in
theorem IsFlow.res_add (s t) : (β (s + t)).res M = (β s).res M * (β t).res M :=
  Legs.eq_of_act_eq M (by simp [h.pos]) fun _ _ _ m => by rw [Aut.act_res _ m, Aut.act_mul_res _ m, h.add _ _ (Ω.le M m)]

theorem IsFlow.commute (t) (z : Z) : Commute ((β t).res M) z := by
  obtain ⟨g, e⟩ := (Ω.range_res M).ge (show (Z.real (Z.pos z))⁻¹ * z ∈ Z.ker by simp)
  rw [← mul_inv_cancel_left (Z.real (Z.pos z)) z, ← e, res_apply]
  exact .mul_right (Z.real_comm ..).symm <| Legs.eq_of_act_eq M (by simp) fun _ _ _ m => by
    rw [Aut.act_mul_res _ m, Aut.act_mul_res _ m]; exact (h.comm t g (Ω.le M m)).symm

end Closure
end Maass.LargestGaloisExtension.Space
