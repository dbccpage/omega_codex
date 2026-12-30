import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.Basic
import Gln.GaussianModel.Foundations.CompactLieGroups.Defs

noncomputable section
namespace GaussianFoundations.Laurent.Cover
open Set Function
variable {R R' : Type} [OpField R] [OpField R'] {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [CGroup H] {Y Y' : Cover R G} {Z : Cover R H} {Γ : Subgroup (G × H)} {φ : R →ₒ R'}

theorem iso_iff_reduces : Y ≋ Y' ↔ (Y.prod Y').Reduces (diagSub G) := by
  obtain ⟨f, h⟩ := Y.exists_hom; obtain ⟨f', k⟩ := Y'.exists_hom
  refine ⟨fun i => (h.prod (h.of_iso i)).hasGroup.1.mono (fun _ ⟨_, e⟩ => e ▸ rfl) isClosed_diagSub, fun r => ?_⟩
  obtain ⟨g, e⟩ := (h.prod k).hasGroup.2 r
  refine (h.conj g.1).iso ?_
  convert k.conj g.2 using 1; ext d; exact e _ ⟨d, rfl⟩

theorem HasGroup.iso_iff {Γ} (h : (Y.prod Y').HasGroup Γ) : Y ≋ Y' ↔ ConjLE Γ (diagSub G) :=
  iso_iff_reduces.trans (h.reduces_iff.trans (and_iff_right isClosed_diagSub))

theorem HasGroup.fst (h : (Y.prod Z).HasGroup Γ) : Y.HasGroup (Γ.map (.fst G H)) := (h.push _).of_iso prod_push_fst
theorem HasGroup.snd (h : (Y.prod Z).HasGroup Γ) : Z.HasGroup (Γ.map (.snd G H)) := (h.push _).of_iso prod_push_snd

theorem Connected.hasGroup_diag (h : Y.Connected) (i : Y ≋ Y') : (Y.prod Y').HasGroup (diagSub G) := by
  obtain ⟨f, k⟩ := Y.exists_hom
  convert (k.prod (k.of_iso i)).hasGroup
  ext ⟨x, y⟩; have := k.connected_iff.1 h x; simp; grind

theorem HasGroup.inl_mem (h : (Y.prod Z).HasGroup Γ) (y : (Y.image φ).Connected) (z : Z.image φ ≋ 1) (g) : (g, 1) ∈ Γ := by
  obtain ⟨N, l, k⟩ := h.exists_image φ
  rw [image_prod] at k
  obtain ⟨p, m, rfl⟩ := (k.fst.connected_iff.1 y).ge (Subgroup.mem_top g)
  exact (show p.2 = 1 from (k.snd.iso_one_iff.1 z).le ⟨p, m, rfl⟩) ▸ l m

theorem Connected.prod_or_push (y : Y.Connected) (z : Z.Connected) (s : ∀ N : Subgroup H, N.Normal → IsClosed (N : Set H) → N = ⊥ ∨ N = ⊤) :
    (Y.prod Z).Connected ∨ ∃ π : G →ₜ* H, Surjective π ∧ Z ≋ Y.push π := by
  obtain ⟨f, h⟩ := Y.exists_hom; obtain ⟨g, k⟩ := Z.exists_hom
  rw [h.connected_iff] at y; rw [k.connected_iff] at z
  obtain e | e := s (f.ker.map g.1) (.map inferInstance _ z) ((isClosed_singleton.preimage f.continuous).isCompact.image g.continuous).isClosed
  · obtain ⟨π, q⟩ : ∃ π : G →* H, ∀ d, π (f d) = g d := ⟨_, f.1.liftOfRightInverse_comp_apply _ (rightInverse_surjInv y) ⟨g.1, (Subgroup.map_eq_bot_iff _).1 e⟩⟩
    refine .inr ⟨⟨π, (Topology.IsQuotientMap.of_surjective_continuous y f.continuous).continuous_iff.2 (g.continuous.congr fun d => (q d).symm)⟩,
      z.forall.2 fun d => ⟨_, q d⟩, k.iso ?_⟩
    convert h.push _; ext d; exact (q d).symm
  · refine .inl ((h.prod k).connected_iff.2 (Prod.forall.2 (y.forall.2 fun d b => ?_)))
    obtain ⟨x, (p : f x = 1), (q : g x = _)⟩ := e.ge (Subgroup.mem_top ((g d)⁻¹ * b))
    exact ⟨d * x, by simp [p, q]⟩

theorem Connected.goursat (y : Y.Connected) (z : Z.Connected) (s : Lie.IsSimple G) (t : Lie.IsSimple H) :
    (Y.prod Z).Connected ∨ ∃ π : G →ₜ* H, Bijective π ∧ Z ≋ Y.push π := by
  refine (y.prod_or_push z t.2).imp_right (.imp fun π h => ⟨⟨?_, h.1⟩, h.2⟩)
  refine π.1.ker_eq_bot_iff.1 ((s.2 π.ker inferInstance (isClosed_singleton.preimage π.continuous)).resolve_right fun e => ?_)
  obtain ⟨a, b, n⟩ := h.1.exists.1 t.1
  simp [show π a = 1 from e.ge (Subgroup.mem_top a)] at n

end GaussianFoundations.Laurent.Cover
