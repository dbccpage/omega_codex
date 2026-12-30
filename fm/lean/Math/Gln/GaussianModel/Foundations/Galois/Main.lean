import Gln.GaussianModel.Foundations.Galois.Lemmas
import Gln.GaussianModel.Foundations.Galois.Cocycle.Main
import Gln.GaussianModel.Foundations.Galois.GeneralPosition.Main
import Gln.GaussianModel.Foundations.Galois.CompactGaloisGroups.Main

namespace GaussianFoundations.Galois

instance theory : Theory where
  specialise := specialise
  exists_lie G _ _ _ _ _ _ := exists_lie G
  out Ω _ _ := {
    facts := GalExt.facts
    exists_closure := exists_closure
    isClosure_iff := isClosure_iff
    compositum := fun E _ _ _ => compositum (L := fun _ => Ω) E
    normalFacts := GalExt.normalFacts
    isClosure_self := isClosure_self
    splitting := fun j K' _ _ _ _ _ => splitting j K'
    excessTensor := excess_tensor₂
    complement := SubField.complement
    rescale := SubField.rescale
    exists_normal := by
      intro K N G _ _ _ _ _ _ _ _ E R rich c
      obtain ⟨u, n⟩ := E.action.exists_normal E.faithful_action (E.rich_action_fixed rich)
      obtain ⟨S, s, o⟩ := u.exists_on
      obtain ⟨g, d⟩ := Site.exists_disjoint s c
      exact ⟨_, _, d, s.image g, (o.copy g).emb N.incl, fun _ => N.incl_mem _,
        fun h V m => (E.incl_action h _).symm.trans (congrArg (N.incl ·) (n.copy g h V m))⟩ }

theorem theorem_1 (K : Lin) [Tensor K] [Complete K] (rich : (⊤ : SubField K).Rich) :
    ∃ (L : Lin) (_ : Tensor L) (_ : Complete L) (i : SitedFieldEmbedding K L), i.IsLargest ∧
      (∀ (M : Lin) [Tensor M] [Complete M] (j : SitedFieldEmbedding K M), j.IsLargest → ∃ τ : SitedFieldEmbedding M L, τ.Surjective ∧ τ.comp j = i) ∧
      (∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : T2Space G) (ρ : Action G L),
        ρ.Faithful ∧ ρ.fixed = i.range ∧ Set.BijOn (fun H : Subgroup G => ρ.fixedBy H) {H | IsClosed (H : Set G)} {F | i.range ≤ F}) ∧
      ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
        [MeasurableSpace G] [BorelSpace G] (c : Label K G) (S g), c.IsCocycle S g → ∃ u : Label L G, u.Solves (c.image i.toEmb) S g := by
  obtain ⟨L, _, _, i, h⟩ := isGalois_top.exists_closure rich
  obtain ⟨G, _, _, _, _, _, ρ, f, fix⟩ := h.1.isGalois
  have big := h.isLargest rich
  exact ⟨L, _, ‹_›, i, big, fun _ _ _ _ => theorem_B_unique big,
    ⟨G, _, _, ‹_›, ‹_›, ‹_›, ρ, f, fix, by rw [SitedFieldEmbedding.range, ← fix]; exact theorem_A ρ f (fix ▸ rich.image i)⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ c => (h.exists_solution (rich.1.image i) (c.image i) fun _ => i.range_self _).imp fun _ => And.right⟩

theorem theorem_C {K L : Lin} [Tensor K] [Complete K] [Tensor L] [Complete L] {i : SitedFieldEmbedding K L} {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (rich : (⊤ : SubField K).Rich) (h : i.IsLargest) {c : Label K G} {S g} (k : c.IsCocycle S g) : ∃ (u : Label L G) (H : Subgroup G),
      u.Solves (c.image i.toEmb) S g ∧ IsClosed (H : Set G) ∧ Nonempty (GalExt i.range (i.range ⊔ u.field) H) := by
  obtain ⟨u, s⟩ : ∃ u : Label L G, u.Solves (c.image i.toEmb) S g := by
    obtain ⟨M, _, _, j, big, -, -, all⟩ := theorem_1 K rich
    obtain ⟨τ, rfl⟩ := h.2 M j big.1
    exact (all G c S g k).elim fun u s => ⟨_, s.image τ⟩
  have m : (c.image i.toEmb).In i.range.toClass := fun _ => i.range_self _
  obtain ⟨H, _, _, _, _, _, ⟨E⟩⟩ := s.isGaloisExt k.countable k.disjoint (rich.1.image i) m
  obtain ⟨f, cont, inj, -⟩ := s.exists_injection k.countable k.disjoint (rich.1.image i) m E rfl
  obtain ⟨F, E', e, -⟩ := E.quotient f.rangeRestrict (cont.subtype_mk _) f.rangeRestrict_surjective
  obtain rfl : F = i.range ⊔ u.field := by
    ext; exact e.trans (and_iff_left_of_imp fun x g q => (map_eq_one_iff f inj).1 (congrArg Subtype.val q) ▸ E.one_apply x)
  exact ⟨u, f.range, s, (isCompact_range cont).isClosed, ⟨E'⟩⟩

end GaussianFoundations.Galois
