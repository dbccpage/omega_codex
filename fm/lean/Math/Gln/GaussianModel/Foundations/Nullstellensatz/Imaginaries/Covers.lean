import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.Covers
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Main
import Gln.GaussianModel.Foundations.Nullstellensatz.MeanField.ClosedSystems
import Gln.GaussianModel.Foundations.Integers.Main

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Imaginaries
open Galois Integers Filter Topology Set

variable {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] (Θ : Integers.Theta L)

theorem isCover {F : SubField L} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (E : GalExt Θ.field F G) (lie : NoSmallSubgroups G) : IsCover Θ F :=
  let ⟨Z, N, _, l, e, _⟩ := (fieldOfIntegers.2 L Θ).1.acts E lie; ⟨Z, N, l, e⟩

theorem corollary1011 (B : TheoremB) : ApproximateCocycleNearCover := by
  refine fun G _ _ _ _ _ _ lie ε e0 => (B G lie ε e0).imp fun δ h => ⟨h.1, fun L _ _ _ _ Θ c S g k => ?_⟩
  have r : Θ.field.Rich := Integers.rich le_sup_left
  obtain ⟨c', S', g', l, k, w⟩ := (h.2 _ (.of_image Θ.field.incl (by convert r; exact Θ.field.range_incl)) c S g k).2
  obtain ⟨Ω, cl⟩ := (fieldOfIntegers.2 L Θ).1.embeds
  have m : (c'.image Θ.field.incl.toEmb).In Θ.field.toClass := fun _ => Θ.field.incl_mem _
  obtain ⟨u, -, s⟩ := cl.exists_solution r.packings (k.image Θ.field.incl) m
  obtain ⟨H, _, _, _, _, _, ⟨E⟩⟩ := s.isGaloisExt k.countable k.disjoint r.packings m
  obtain ⟨f, c, inj, -⟩ := s.exists_injection k.countable k.disjoint r.packings m E rfl
  obtain ⟨V, v, small⟩ := lie
  exact ⟨c', S', g', u, l, k, w, s, isCover Θ E ⟨f ⁻¹' V, c.tendsto' 1 1 f.map_one v, fun A a =>
    (A.map_eq_bot_iff_of_injective inj).1 (small _ (image_subset_iff.2 a))⟩⟩

theorem corollary1012 (a : ConsistentSystemHasFlatSolution) (b : SolutionOfApproximateSolutions) (t : EliminationOfImaginaries) : ClosedSystemsOverFieldOfIntegers := by
  intro L _ _ _ _ Θ s h
  have r : Θ.field.Rich := Integers.rich le_sup_left
  have rich : Rich Θ.field.lin := .of_image Θ.field.incl (by convert r; exact Θ.field.range_incl)
  obtain ⟨E, ρ, f, sol⟩ : ∃ (E : Extension _) (ρ : _), E.IsFlat ∧ s.Solves E.j ρ := by
    obtain h | ⟨c, N, l, _, E, C, ρ, e, h⟩ := h; · exact (a _ rich).1 s h
    have e : c.range.image Θ.field.incl = constants L := by rw [SitedFieldEmbedding.range, SubField.image_image, e]; exact SubField.range_incl _
    exact b _ _ c (.of_image Θ.field.incl (hasPackings e.ge)) (.of_image Θ.field.incl ((SubField.Swaps.of_hasSwaps (k := constants L) HasCopies.swaps).mono e.ge le_rfl)) s N l E C ρ h
  obtain ⟨F, cl⟩ := (fieldOfIntegers.2 L Θ).1.embeds
  obtain ⟨i, e⟩ := exists_fEmb_lift F.incl Θ.field.incl fun _ _ X => F.exists_incl (cl.1.le (Θ.field.incl_mem X))
  have ei : i.range.image F.incl = Θ.field := by rw [SitedFieldEmbedding.range, SubField.image_image, e]; exact SubField.range_incl _
  obtain ⟨Γ, _, _, _, _, _, ⟨A⟩⟩ := cl.1
  have fix : A.action.fixed = i.range := A.fixed_action.trans ((congrArg _ ei.symm).trans (SubField.preimage_image _))
  let C : Closure Θ.field.lin := ⟨⟨F.lin, i⟩, IsClosure.isLargest (.of_image F.incl (by convert cl; exact F.range_incl) (rich.image i)) rich, Γ, A.action, A.faithful_action, fix⟩
  have same : HasNoNewConstants i := .galois rich C.largest.1
  obtain ⟨M, σ, q, m⟩ := f.amalgam i (same.rich rich)
  have flat : Flat (M.j.comp i) (.steps fun _ : Unit => img σ.toEmb ρ) := FlatTheory.congr (FlatTheory.family (.steps fun _ => ρ) f.1) (by
    rw [← q, ← typeOver_image σ]; exact congrArg _ (Family.steps_img σ _).symm)
  refine ⟨F, i, M, img σ.toEmb ρ, le_antisymm ?_ (sSup_le ?_), e, q ▸ sol.image σ, flat, same.trans rich m.same, fun D k E' B' B'' x y =>
    (t _ rich C M _ _ D flat k).1 E' B' B'' (by simpa using congrArg (TermValueList.restrict i fun _ a => a) x) (x.trans y.symm)⟩
  · refine F.range_incl.ge.trans ((SubField.gc F.incl).l_le (generated_by_lie A.action A.faithful_action fun N H _ _ _ _ lie E => ?_).ge)
    obtain ⟨E, -⟩ := E.exists_map (F.incl.toPartialFieldEmb N) (F' := Θ.field) (N' := N.image F.incl) (.trans (by rw [← fix]; rfl) ei) rfl
    exact (SubField.gc F.incl).le_u (le_sSup (isCover Θ E lie))
  · rintro _ ⟨Z, N, -, rfl⟩; exact cl.le N.galExt.isGaloisExt

end GaussianFoundations.Nullstellensatz.Imaginaries
