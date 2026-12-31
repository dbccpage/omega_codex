import Gln.GaussianModel.Foundations.Galois.Main
import Gln.GaussianModel.Foundations.Integers.Covers
import Gln.GaussianModel.Foundations.ChargedBits.Covariances

noncomputable section
namespace GaussianFoundations.Moduli.Height
open Lin.Sub Galois Integers
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {K F N : SubField Ω} {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]

theorem exists_subExt (E : GalExt K N G) (r : K.Rich) (l : K ≤ F) (l' : F ≤ N) : ∃ H : Subgroup G, Nonempty (GalExt F N H) := by
  let H : Subgroup G :=
    { carrier := {g | ∀ (κ : Type) [Finite κ] (Y : Ω.Sub κ), F Y → E g Y = Y}
      one_mem' := fun _ _ _ y => E.one_apply (l' y)
      mul_mem' := fun a b _ _ Y y => by rw [E.mul_apply _ _ (l' y), a _ Y y, b _ Y y]
      inv_mem' := fun {g} a _ _ Y y => by simpa [a _ Y y, E.one_apply (l' y)] using (E.mul_apply g g⁻¹ (l' y)).symm }
  suffices fixedBy E H = F from ⟨H, ⟨this ▸ subExt E H⟩⟩
  ext ι _ X; rw [fixedBy_apply]
  exact ⟨fun h => ((Theory.out Ω).facts E r).intermediate l l' h.1 h.2, fun x => ⟨l' x, fun _ m => m _ X x⟩⟩

theorem exists_image (E : GalExt F N G) (r : F.Rich) : ∃ ρ : PartialRankEmbedding N.toClass Ω, ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι},
    (N X → F (ρ X)) ∧ (F X → ∃ g, ρ X = perm g X) := by
  borelize G
  obtain ⟨u, S, -, b⟩ := (Theory.out Ω).exists_normal E r Set.countable_empty
  obtain ⟨m, copy, off⟩ : ∃ m : Emb Ω Ω, (∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), ∃ g, m X = perm g X) ∧
      ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), On Sᶜ (m X) := by
    obtain ⟨g, odd⟩ := Site.exists_extend b.countable TestsBoundedBy.odd.injective.injOn
    let e := TestsBoundedBy.even.trans g.symm.toEmbedding
    refine ⟨TestsBoundedBy.move e, TestsBoundedBy.exists_move_eq e, fun X => ?_⟩
    obtain ⟨T, t, o⟩ := exists_on X
    obtain ⟨h, even⟩ := Site.exists_extend t e.injective.injOn
    rw [TestsBoundedBy.move_eq o even]
    exact On.mono (On.image o h) (Set.image_subset_iff.2 fun s m n => by simpa [even s m, e] using odd _ n)
  have mem {ι : Type} [Finite ι] {X : Ω.Sub ι} (x : N X) : N (m X) := by obtain ⟨g, e⟩ := copy X; simpa [e]
  have int {ι : Type} [Finite ι] {X : Ω.Sub ι} (x : N X) : u.HasIntegral (E · (m X)) (u.integral (E · (m X))) := by
    obtain ⟨T, l, t, e⟩ := off X
    exact Label.hasIntegral_of_continuous continuous_of_discreteTopology b.on fun g =>
      ⟨T, l, t, fun π f => by rw [← (E g).map_perm π (mem x), e π f]⟩
  have := u.prob
  refine ⟨⟨⟨fun X => u.integral (E · (m X)), fun x y => (int (N.inf x y)).unique ((int x).inf (int y)) (by simp [mem, x, y]),
    fun f _ x => (int (N.map x)).unique ((int x).map f) (by simp [mem x]), fun f _ x => (int (N.comap x)).unique ((int x).comap f) (by simp [mem x])⟩,
    fun x => by simp [(int x).rk_eq, mem x]⟩, @fun _ _ X => ⟨fun x => ((Theory.out Ω).normalFacts r b).direct_image (mem x) (off X), fun x => ?_⟩⟩
  exact (copy X).imp fun g e => ((int (E.le x)).unique (Label.hasIntegral_on b.on (off X)) (E.fixed_iff.1 (by simpa [e])).2).trans e

end GaussianFoundations.Moduli.Height
