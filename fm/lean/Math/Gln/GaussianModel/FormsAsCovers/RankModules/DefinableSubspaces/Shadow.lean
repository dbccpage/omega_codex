import Gln.GaussianModel.FormsAsCovers.RankModules.DefinableSubspaces.Basic
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRanks.DefinableShadow
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.ShadowSubspace
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.ApproximateIsomorphisms

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding)
open GaussianFoundations.Nullstellensatz

variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] {M : Mod k} {P : L.Sub Unit} {W : Set Site}

theorem exists_definable_flag (j : SitedFieldEmbedding k L) (o : On M.sites P) : ∃ E : GaussianFoundations.Flag (k.Sub Unit),
    IsShadow (Definable M.ring) (fun Z => rk (P ⊓ j Z)) E ∧ E.LawSupportedIn (.Icc 0 1) ∧ ∀ t, On M.sites (E t) := by
  have lat : GaussianFoundations.Flag.IsLat (Definable (M.ring : Set (Op k))) := ⟨.bot, .top, .inf, .sup⟩
  have s := supermodular_meanOn (Shadow.lawSupportedIn_ind P)
  have s : Supermodular (fun Z : k.Sub Unit => rk (P ⊓ j Z)) 0 1 :=
    ⟨by simp, fun X Y => by simpa [Flag.meanOn_ind] using s.add_le (j X) (j Y),
      fun l => by simpa [Flag.meanOn_ind] using s.ge (j.le_iff.2 l), fun l => by simpa [Flag.meanOn_ind] using s.le (j.le_iff.2 l)⟩
  obtain ⟨E, h⟩ := s.exists_shadow lat (Stable.isClosed_definable _)
  refine ⟨E, h, h.lawSupportedIn_of_supermodular lat s, fun t => (on_iff M.countable).2 fun g f => ?_⟩
  refine DFunLike.congr_fun ((h.map (Flag.Map.isEmb_ofEmb (perm g)) (fun Y => ⟨fun d => ?_, ?_⟩) fun X => ?_).unique h) t
  · exact ⟨_, definable_copy d (shared_ring M (g := g⁻¹) fun s m => Equiv.Perm.inv_eq_iff_eq.2 (f s m).symm), perm_perm_inv g Y⟩
  · rintro ⟨X, d, rfl⟩; exact definable_copy d (shared_ring M f)
  · rw [← (perm g).rk_eq (P ⊓ j X), Hom.map_inf, On.fixed o f, ← j.map_perm]; rfl

theorem exists_definable_shadow (j : SitedFieldEmbedding k L) (o : On M.sites P) (inf : W.Infinite) (d : Disjoint M.sites W) :
    ∃ Y, Definable M.ring Y ∧ On (M.sites ∪ W) Y ∧ rk Y = rk P ∧ ∀ C, Definable M.ring C → On Wᶜ C → rk (P ⊓ j C) ≤ rk (Y ⊓ C) := by
  obtain ⟨E, s, b, e⟩ := exists_definable_flag j o
  obtain ⟨u, w, i⟩ : ∃ u : Galois.Label k ℝ, u.IsUniform ∧ u.In (On W) := by
    obtain ⟨u, T, w, -, t, -, i⟩ := (Products.out (L := k)).rich.packings.exists_isUniform Set.countable_empty
    obtain ⟨n, n1⟩ := Set.countable_iff_exists_injOn.1 t
    obtain ⟨g, e⟩ := Site.exists_extend t ((Subtype.val_injective.comp (inf.natEmbedding _).injective).comp_injOn n1)
    exact ⟨u.image (perm g), w, fun V => On.mono (On.image (i V) g) (Set.image_subset_iff.2 fun s m => by simp [e s m])⟩
  have h := u.hasIntegral_flag fun t => i.off (On.compl (e t) d.symm)
  refine ⟨u.integral E, ?_, h.mem (On.closed _) (fun V => On.inr (i V)) fun t => On.inl (e t), by simp [w.rk_eq_mean h b, s.mean],
    fun C x c => w.rk_inf_eq_meanOn h b (i.off c) ▸ s.le x⟩
  obtain ⟨C, -, -, t, r⟩ := h.exists_seq
  refine .lim (fun n => definable_sup fun X m => .inf ?_ ?_) t
  · obtain ⟨t, rfl⟩ := MeasureTheory.SimpleFunc.mem_range.1 m
    obtain ⟨t, e⟩ := r n t
    exact e ▸ s.mem t
  · obtain ⟨p, -, e, l⟩ := exists_idem_off M.countable (Class.pow (κ := Unit) _ (On.compl (i (C n ⁻¹' {X})) d))
    rw [← e, ← img_top]; exact .img (M.mem_of_lies l) .top

end FormsAsCovers.Labels
