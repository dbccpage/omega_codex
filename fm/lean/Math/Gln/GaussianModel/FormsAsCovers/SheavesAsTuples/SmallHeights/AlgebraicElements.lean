import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.SmallHeights.Defs
import Gln.GaussianModel.MaassForms.RichFields.Subfield
import Gln.GaussianModel.Foundations.Galois.Main
import Gln.GaussianModel.Foundations.CompactLieGroups.SubgroupChains

noncomputable section
namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω Ω₁ : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω₁] [Complete Ω₁] {ι : Type} [Finite ι] {k k' F N : SubField Ω} {X Y : Ω.Sub ι}

theorem AlgOver.of_mem (g : IsGaloisExt k N) (m : N X) : AlgOver k X :=
  ⟨Ω, inferInstance, inferInstance, .id Ω, N, by rwa [show k.image (.id Ω) = k by ext; simp], m⟩

theorem AlgOver.of_map (σ : SitedFieldEmbedding Ω Ω₁) (h : AlgOver (k.image σ) (σ X)) : AlgOver k X :=
  let ⟨Ω', _, _, j, N, g, m⟩ := h; ⟨Ω', inferInstance, inferInstance, j.comp σ, N, by rwa [← SubField.image_image], m⟩

theorem AlgOver.map (h : AlgOver k X) (r : k.Rich) (σ : SitedFieldEmbedding Ω Ω₁) {F : SubField Ω₁} (l : k ≤ F.preimage σ) : AlgOver F (σ X) := by
  obtain ⟨Ω', _, _, j, N, g, m⟩ := h
  have r' := r.image j
  have le : k.image j ≤ N ⊓ j.range := let ⟨_, _, _, _, _, _, ⟨E⟩⟩ := g; le_inf E.le (j.image_le_range k)
  obtain ⟨W, _, _, i, τ, e⟩ := (g.of_le r' le inf_le_left).extend (g.rich_of_intermediate r' le inf_le_left) ((j.transfer σ).restrict inf_le_right)
  have e' {ι : Type} [Finite ι] {X : Ω.Sub ι} (m : N (j X)) : τ (j X) = i (σ X) := by rw [e ⟨m, j.range_self X⟩]; simp
  refine ⟨W, inferInstance, inferInstance, i, _, (g.hasRoots r' τ (F := F.image i) ?_).isGaloisExt
    (((r.1.image σ).mono ((SubField.gc σ).l_le l)).image i), SubField.sup_right ⟨j X, m, e' m⟩⟩
  rintro κ _ _ ⟨Y, y, rfl⟩
  exact ⟨σ Y, l y, (e' (le ⟨Y, y, rfl⟩).1).symm⟩

theorem AlgOver.mono (h : AlgOver k X) (r : k.Rich) (l : k ≤ F) : AlgOver F X := h.map r (.id Ω) l

namespace AlgClosedIn

theorem trans (h : AlgClosedIn k F) (h' : AlgClosedIn F N) (r : k.Rich) (l : k ≤ F) : AlgClosedIn k N :=
  fun _ _ _ m a => h (h' m (a.mono r l)) a

theorem inf (h : AlgClosedIn k F) (h' : AlgClosedIn k' F) (r : (k ⊓ k').Rich) : AlgClosedIn (k ⊓ k') F :=
  fun _ _ _ m a => ⟨h m (a.mono r inf_le_left), h' m (a.mono r inf_le_right)⟩

theorem iInf {A : Sort*} {k : A → SubField Ω} (h : ∀ a, AlgClosedIn (k a) F) (r : (⨅ a, k a).Rich) : AlgClosedIn (⨅ a, k a) F :=
  fun _ _ _ m x => SubField.iInf_apply.2 fun a => h a m (x.mono r (iInf_le k a))

theorem restrict (h : AlgClosedIn k ⊤) (r : (k ⊓ F).Rich) : AlgClosedIn (k ⊓ F) F :=
  fun _ _ _ m a => ⟨h trivial (a.mono r inf_le_left), m⟩

theorem preimage (h : AlgClosedIn k F) (σ : SitedFieldEmbedding Ω₁ Ω) (r : (k.preimage σ).Rich) : AlgClosedIn (k.preimage σ) (F.preimage σ) :=
  fun _ _ X m a => h (X := σ X) m (a.map r σ le_rfl)

theorem iInf_preimage {A : Type*} {L : A → Lin} [∀ a, Tensor (L a)] [∀ a, Complete (L a)] {k : ∀ a, SubField (L a)}
    (h : ∀ a, AlgClosedIn (k a) ⊤) (σ : ∀ a, SitedFieldEmbedding Ω (L a)) (r : (⨅ a, (k a).preimage (σ a)).Rich) :
    AlgClosedIn (⨅ a, (k a).preimage (σ a)) ⊤ :=
  fun _ _ _ _ x => SubField.iInf_apply.2 fun a => h a trivial (x.map r (σ a) (iInf_le _ a))

theorem image (h : AlgClosedIn k F) (σ : SitedFieldEmbedding Ω Ω₁) : AlgClosedIn (k.image σ) (F.image σ) := by
  rintro κ _ _ ⟨X, m, rfl⟩ a
  exact ⟨X, h m (a.of_map σ), rfl⟩

end AlgClosedIn

namespace Heights
variable {G : Type} [Group G] [TopologicalSpace G] (E : GalExt k N G) {g : G}

def groupOver (F : SubField Ω) : Subgroup G := E.action.fixing (F.preimage N.incl)

omit [Complete Ω] in
theorem mem_groupOver : g ∈ groupOver E F ↔ ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, N X → F X → E g X = X := by
  refine ⟨fun h _ _ X n m => ?_, fun h _ _ X m => N.incl.eq_iff.1 ((E.incl_action ..).trans (h (N.incl_mem X) m))⟩
  obtain ⟨X, rfl⟩ := N.exists_incl n
  rw [← E.incl_action, h (X := X) m]

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

theorem mem_of_groupOver (r : k.Rich) (l : k ≤ F) (n : N X) (h : ∀ g ∈ groupOver E F, E g X = X) : F X :=
  (E.intermediate r (F := N ⊓ F) (le_inf E.le l) inf_le_left n fun g f => h g ((mem_groupOver E).2 fun _ _ _ n m => f _ _ ⟨n, m⟩)).2

theorem dist_conjugate (r : k.Rich) (l : k ≤ F) (m : g ∈ groupOver E F) (x : N X) (y : F Y) : dist (E g X) Y = dist X Y := by
  obtain ⟨H, _, _, _, _, _, ⟨E'⟩⟩ := E.isGaloisExt.enlarge r l
  obtain ⟨f, c, e⟩ := E.exists_restriction E' (.refl N) (fun _ _ _ x => l x) (by simp)
  simp only [PartialFieldEmb.refl_apply] at e
  obtain ⟨h, rfl⟩ : g ∈ f.range := E.subgroup (isCompact_range c).isClosed fun _ _ Z n fix =>
    (mem_groupOver E).1 m n (E'.fixed_iff.2 ⟨SubField.sup_right n, fun h => (e h n).trans (fix _ ⟨h, rfl⟩)⟩)
  rw [← (E' h).dist_eq (SubField.sup_right x) (SubField.sup_left y), E'.fixes h y, e h x]

include E in
theorem exists_gap (r : k.Rich) (lie : NoSmallSubgroups G) {T : Type*} (F : T → SubField Ω) (l : ∀ t, k ≤ F t)
    (chain : ∀ s t, F s ≤ F t ∨ F t ≤ F s) (x : N X) : ∃ ε > 0, ∀ t Y, F t Y → dist X Y < ε → F t X := by
  obtain h | _ := isEmpty_or_nonempty {t // ¬F t X}
  · exact ⟨1, one_pos, fun t _ _ _ => by_contra fun n => h.false ⟨t, n⟩⟩
  have : Lie.IsLie G := ⟨lie⟩
  have anti {s t} (l : F s ≤ F t) : groupOver E (F t) ≤ groupOver E (F s) := fun g h _ _ X m => h (X := X) (l m)
  obtain ⟨s, least⟩ := Lie.exists_least (fun t : {t // ¬F t X} => groupOver E (F t)) (fun _ => E.action.isClosed_fixing _)
    fun s t => (chain s t).elim (fun l => ⟨t, anti l, le_rfl⟩) fun l => ⟨s, le_rfl, anti l⟩
  obtain ⟨g, m, ne⟩ : ∃ g ∈ groupOver E (F s), E g X ≠ X := by
    by_contra! h
    exact s.2 (mem_of_groupOver E r (l s) x h)
  refine ⟨_, half_pos (dist_pos.2 ne), fun t Y y d => by_contra fun n => ?_⟩
  linarith [dist_conjugate E r (l t) (least ⟨t, n⟩ m) x y, dist_triangle_right (E g X) X Y]

end Heights
open Heights

theorem AlgClosedIn.exists_near (h : AlgClosedIn k F) (r : k.Rich) (l : k ≤ F) (a : AlgOver k X) (y : F Y) :
    ∃ Z, k Z ∧ dist X Z ≤ 4 * dist X Y := by
  obtain ⟨Ω', _, _, j, N, gal, m⟩ := a
  have ⟨G, _, _, _, _, _, ⟨E⟩⟩ := gal
  have all g : g ∈ groupOver E (F.image j) := (mem_groupOver E).2 <| by
    rintro κ _ _ n ⟨Z, z, rfl⟩
    exact E.fixes g ⟨Z, h z ⟨Ω', inferInstance, inferInstance, j, N, gal, n⟩, rfl⟩
  obtain ⟨Z, z', d⟩ := (E.facts (r.image j)).near_fixed (ε := 2 * dist X Y) m fun g => by
    linarith [dist_conjugate E (r.image j) ((SubField.image_le_image j).2 l) (all g) (Y := j Y) m ⟨Y, y, rfl⟩,
      dist_triangle_right (j X) (E g (j X)) (j Y), j.dist_eq X Y]
  obtain ⟨Z, z, rfl⟩ := SubField.image_apply.1 z'
  exact ⟨Z, z, by linarith [j.dist_eq X Z]⟩

theorem AlgClosedIn.of_lie (r : k.Rich)
    (h : ∀ (Ω' : Lin) [Tensor Ω'] [Complete Ω'] (j : SitedFieldEmbedding Ω Ω') (N : SubField Ω') (G : Type) [Group G] [MetricSpace G] [IsTopologicalGroup G]
      [CompactSpace G], GalExt (k.image j) N G → NoSmallSubgroups G → ∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), N (j X) → k X) :
    AlgClosedIn k ⊤ := by
  rintro ι _ X - ⟨Ω', _, _, j, N, ⟨G, _, _, _, _, _, ⟨E⟩⟩, m⟩
  suffices all : ∀ g, g ∈ groupOver E j.range from
    (k.preimage_image j).le (E.fixed_iff.2 ⟨m, fun g => (mem_groupOver E).1 (all g) m (j.range_self X)⟩)
  intro g
  by_contra n
  have closed : IsClosed (groupOver E j.range : Set G) := E.action.isClosed_fixing _
  obtain ⟨H, _, _, _, _, _, π, lie, c, onto, ker⟩ := exists_lie G
    ((closed.isOpen_compl.preimage (continuous_const_mul g)).mem_nhds (x := 1) (by simpa using n))
  have := onto.compactSpace c
  obtain ⟨F, E', f, -⟩ := E.quotient π c onto
  obtain ⟨a, ha, e⟩ : g ∈ ((groupOver E j.range).map π).comap π :=
    E.subgroup ((closed.isCompact.image c).isClosed.preimage c) fun κ _ A n fix => by
      obtain ⟨A, rfl⟩ := j.range_apply.1 (mem_of_groupOver E (r.image j) (j.image_le_range k) n fun a m => fix a ⟨a, m, rfl⟩)
      exact E.fixes g ⟨A, h Ω' j F H E' lie κ A (f.2 ⟨n, fun a e => fix a ⟨1, Subgroup.one_mem _, by simp [e]⟩⟩), rfl⟩
  exact ker (g⁻¹ * a) (by simp [e]) (by simpa using ha)

end FormsAsCovers.Tuples
