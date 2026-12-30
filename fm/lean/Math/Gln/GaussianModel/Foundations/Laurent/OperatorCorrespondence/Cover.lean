import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Label
import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.Cover
import Gln.GaussianModel.Foundations.Galois.Cocycle.Main

noncomputable section
namespace GaussianFoundations.Laurent
open Function Set Label
variable {L L' : Lin} [Tensor L] [Complete L] [Products L] [Tensor L'] [Complete L'] [Products L']
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] {S : Set Site} {g : Sym} {a : Frame}

@[simp] theorem Label.isMul_events {a b c : Label (Op L) G} : a.events.IsMul b.events c.events ↔ IsMul a b c := by
  simp only [Galois.Label.IsMul, events_surjective.exists, ← events_map, events_inj]
  refine ⟨?_, fun h => ⟨_, h.1.pair_fst, h.1.pair_snd, h.2⟩⟩
  rintro ⟨w, rfl, rfl, rfl⟩; constructor <;> simp

namespace Cover
variable {Y : Cover (Op L) G} {c w : Galois.Label L G} {u : Frame →[Sym] Label (Op L) G}

structure Presents (Y : Cover (Op L) G) (a : Frame) (c : Galois.Label L G) (S : Set Site) (g : Sym) : Prop where
  cocycle : c.IsCocycle S g
  subset : S ⊆ range a
  eq : ∃ π : Sym, (∀ s ∈ S, π s = g s) ∧ a ⫫ π • a ∧ (Y a (π • a)).events = c

theorem _root_.GaussianFoundations.Laurent.Frame.image_range : g '' range a = range (g • a) := (range_comp ..).symm

theorem presents (Y : Cover (Op L) G) (h : a ⫫ g • a) : Y.Presents a (Y a (g • a)).events (range a) g := by
  refine ⟨⟨countable_range _, ?_, events_on.2 ?_, fun p q e => ?_⟩, .rfl, g, by simp, h, rfl⟩
  · rw [Frame.image_range, disjoint_range_iff]; exact Frame.apart_frame.1 h
  · exact (lies_prod.2 ⟨a.lies.mono subset_union_left, (a.lies.image g).mono subset_union_right⟩).of (by simp +contextual)
  rw [forall_mem_range] at e
  have e₁ : p • a = g • a := Frame.smul_eq_iff.2 fun n => (e n).1
  have e₂ : q • a = a := Frame.smul_eq_iff.2 fun n => (e n).2.1
  have e₃ : p • g • a = q • g • a := Frame.smul_eq_iff.2 fun n => (e n).2.2
  simp only [← events_smul, isMul_events, Link.smul, e₁, e₂, e₃]
  exact Y.comp h (by simpa only [e₂] using h.smul q) (by simpa only [e₁, e₃] using h.smul p)

theorem exists_cocycle (Y : Cover (Op L) G) (a : Frame) : ∃ c g, Y.Presents a c (range a) g :=
  let ⟨g, h⟩ := exists_apart_copy a a; ⟨_, g, Y.presents h.symm⟩

theorem exists_of_cocycle (h : c.IsCocycle S g) : ∃ (Y : Cover (Op L) G) (a : Frame), Y.Presents a c S g := by
  obtain ⟨c, rfl⟩ := events_surjective c
  obtain ⟨v, i, k⟩ := Site.exists_new ℕ (h.countable.union (h.countable.image g))
  have n := h.countable.union (countable_range v)
  obtain ⟨a, r⟩ : ∃ a : Frame, range a = S ∪ range v := by
    have := n.to_subtype
    have := ((infinite_range_of_injective i).mono (subset_union_right (s := S))).to_subtype
    obtain ⟨e⟩ : Nonempty (ℕ ≃ ↥(S ∪ range v)) := nonempty_equiv_of_countable
    exact ⟨⟨_, Subtype.val_injective.comp e.injective⟩, by simp only [e.surjective.range_comp, Subtype.range_coe]⟩
  obtain ⟨f, d⟩ := Site.exists_disjoint (countable_range v) (n.union (h.countable.image g))
  rw [disjoint_union_left] at d
  obtain ⟨π, e, e'⟩ := Site.exists_glue₂ h.countable (countable_range v) g f (by grind) d.2
  have r' : range (π • a) = g '' S ∪ f '' range v := by rw [← Frame.image_range, r, image_union, image_congr e, image_congr e']
  have ab : a ⫫ π • a := a.lies.apart (π • a).lies <| by
    rw [r, r']; exact (h.disjoint.union_left (disjoint_left.2 (forall_mem_range.2 fun n m => k n (.inr m)))).union_right d.1
  obtain ⟨m, q⟩ := Link.exists_apply ab (u := c) fun p x y => (events_on.1 h.on).fixed fun s m =>
    m.elim (fun m => let ⟨n, e⟩ := r.ge (.inl m); e ▸ Frame.smul_eq_iff.1 x n) fun m => let ⟨n, e⟩ := r'.ge (.inl m); e ▸ Frame.smul_eq_iff.1 y n
  obtain ⟨z, p⟩ := Frame.exists_fresh (a, π • a)
  obtain ⟨az, bz⟩ := prod_apart.1 p.symm
  refine ⟨⟨m, Link.comp_of ab az bz ?_⟩, a, h, by simp [r], π, e, ab, congrArg _ q⟩
  obtain ⟨x, x₁, x₂⟩ := Frame.exists_perm₂ ab bz
  obtain ⟨y, y₁, y₂⟩ := Frame.exists_perm₂ ab az
  simpa only [← events_smul, isMul_events, ← q, Link.smul, x₁, x₂, y₁, y₂] using h.mul x y fun s m => by
    obtain ⟨n, rfl⟩ := r.ge (.inl m)
    rw [← e _ m]; exact ⟨congrArg (· n) x₁, congrArg (· n) y₁, congrArg (· n) (x₂.trans y₂.symm)⟩

namespace Presents
variable (h : Y.Presents a c S g)
include h

theorem image (φ : Op L →ₒ Op L') : (Y.image φ).Presents a (c.image φ.toSitedFieldEmbedding.toEmb) S g :=
  ⟨h.1.image _, h.2, h.3.imp fun _ k => ⟨k.1, k.2.1, by simp [← k.2.2]⟩⟩

theorem solves_iff : (u a).events.Solves c S g ↔ Y.Solves u := by
  obtain ⟨k, l, π, e, ab, rfl⟩ := h
  simp only [Galois.Label.Solves, events_on, ← events_smul, isMul_events]
  refine ⟨fun ⟨o, m⟩ => Cover.solves_iff.2 (Link.ext_at ab ?_), fun s => ?_⟩
  · rw [Link.ratio_apply ab, map_smul, o.congr e, m.div_right.eq]
  have m := s.isMul ab
  have d := Frame.lies_iff.1 (Frame.apart_iff.1 ab)
  have o : Lies (S ∪ (range a)ᶜ) (Y a (π • a), π • a) := lies_prod.2 ⟨(events_on.1 k.on).mono (union_subset_union_right _
    (by grw [← image_congr e, l, Frame.image_range, d])), (Frame.apart_iff.1 ab).mono subset_union_right⟩
  replace o : Lies S (u a) := ((o.of (y := u a) fun p q => by rw [← m.eq, Label.smul_mul, ← map_smul]; exact congrArg (fun x => x.1 * u x.2) q).inter
    (a.lies.of fun p q => by rw [← map_smul, q])).mono (by grind)
  exact ⟨o, by rwa [← o.congr e, ← map_smul]⟩

theorem exists_solves (s : w.Solves c S g) : ∃ u, Y.Solves u ∧ (u a).events = w := by
  obtain ⟨w, rfl⟩ := events_surjective w
  obtain ⟨u, rfl⟩ := a.exists_hom (x := w) fun p e => ((events_on.1 s.1).mono h.2).fixed (forall_mem_range.2 (Frame.smul_eq_iff.1 e))
  exact ⟨u, h.solves_iff.1 s, rfl⟩

end Presents
end Cover

theorem isClosure_iff_covers : Galois.IsClosure (⊤ : Galois.SubField L) ⊤ ↔
    ∀ (G : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] (Y : Cover (Op L) G), Y ≋ 1 := by
  refine (Galois.isClosure_self Products.out.rich).trans ⟨fun h G _ _ _ _ Y => ?_, fun h G _ _ _ _ _ _ _ _ c S g _ k => ?_⟩
  · obtain ⟨c, g, p⟩ := Y.exists_cocycle default
    obtain ⟨w, -, s⟩ := h G c _ g (fun _ => trivial) p.1
    exact Cover.iso_one_iff.2 ((p.exists_solves s).imp fun _ h => h.1)
  · have : CGroup G := {}
    obtain ⟨Y, a, p⟩ := Cover.exists_of_cocycle k
    obtain ⟨u, s⟩ := Cover.iso_one_iff.1 (h G Y)
    exact ⟨_, fun _ => trivial, p.solves_iff.2 s⟩

end GaussianFoundations.Laurent
