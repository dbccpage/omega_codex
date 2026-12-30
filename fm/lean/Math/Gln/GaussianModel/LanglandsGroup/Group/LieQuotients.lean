import Gln.GaussianModel.LanglandsGroup.Defs
import Gln.GaussianModel.Foundations.Integers.Main
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Covers
import Gln.GaussianModel.MaassForms.TwoLegs.Covers.LargeCovers

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Topology Function
open Maass.Legs (Restricts)

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Y Z Z' : Flow} {N : Cover Θ Z} {H : Type} [Group H] [TopologicalSpace H]

theorem exists_comp_of_ker {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G'] (q : G →ₜ* G') (h : IsQuotientMap q)
    (π : G →ₜ* H) (k : ∀ g, q g = 1 → π g = 1) : ∃ ρ : G' →ₜ* H, ∀ g, ρ (q g) = π g := by
  let ρ := q.toMonoidHom.liftOfSurjective h.surjective ⟨π.toMonoidHom, k⟩
  have e g : ρ (q g) = π g := q.toMonoidHom.liftOfRightInverse_comp_apply ..
  exact ⟨⟨ρ, h.continuous_iff.2 (π.continuous.congr fun g => (e g).symm)⟩, e⟩

theorem exists_equiv (f : Z →ₜ* Z') (pos : ∀ z, Z'.pos (f z) = Z.pos z) (b : Function.Bijective f) : ∃ e : Z ≃ₜ* Z', (e : Z →ₜ* Z') = f :=
  have o := (Motives.Onto.isOpenQuotientMap ⟨f, b.2, pos⟩).isOpenMap
  ⟨.mk' ((Equiv.ofBijective f b).toHomeomorphOfContinuousOpen f.continuous o) f.map_mul, rfl⟩

theorem IsAbsolute.le (h : IsAbsolute N) (M : Cover Θ Y) : M.field ≤ N.field :=
  IsClosure.le h ⟨_, _, _, inferInstance, inferInstance, inferInstance, ⟨M.galExt⟩⟩

variable [Integers.Large L]

theorem IsAbsolute.exists_restricts (h : IsAbsolute N) (M : Cover Θ Y) : ∃ f, Restricts N M f := Maass.Legs.exists_restricts N M (h.le M)

theorem exists_restricts_hom (N : Cover Θ Z) (q : Z.Hom Y) : ∃ M, Restricts N M q.1 :=
  (N.exists_quotient q).imp fun _ h => ⟨fun _ _ _ m => (h.1.1 m).1, q.surjective, q.pos_map, h.2⟩

theorem exists_factor (N : Cover Θ Z) (π : Z →ₜ* H) (lie : NoSmallSubgroups H) :
    ∃ (Y : Flow) (M : Cover Θ Y) (q : Z.Hom Y) (ρ : Y →ₜ* H), Y.Lie ∧ Restricts N M q.1 ∧ ∀ z, ρ (q z) = π z := by
  obtain ⟨V, n, h⟩ := lie
  obtain ⟨Y, q, lie, k⟩ := exists_lie_hom (π.continuous.tendsto' 1 1 π.map_one n)
  obtain ⟨M, r⟩ := exists_restricts_hom N q
  obtain ⟨ρ, e⟩ := exists_comp_of_ker q.1 q.isOpenQuotientMap.isQuotientMap π fun g e =>
    (h (q.toMonoidHom.ker.map π.toMonoidHom) (Set.image_subset_iff.2 k)).le ⟨g, e, rfl⟩
  exact ⟨Y, M, q, ρ, lie, r, e⟩

end LanglandsGroupTheory
