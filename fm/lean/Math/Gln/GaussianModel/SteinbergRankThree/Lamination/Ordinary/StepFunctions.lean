import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Defs

noncomputable section

namespace SteinbergRankThree.Lam

open Maass Half Filter Topology Set Function
open scoped NNReal

variable {H H' : Type} [TopologicalSpace H] [MeasurableSpace H] [TopologicalSpace H'] [MeasurableSpace H'] {α β γ ι : Type*} {f : H → α} {f' : H → β}
  {C Z : Set H}

theorem isStep_mem (m : MeasurableSet Z) : IsStep (· ∈ Z) := fun _ _ => ⟨{Z}, by simpa, by simp⟩

namespace IsStep

protected theorem const (a : α) : IsStep fun _ : H => a := fun _ _ => ⟨∅, by simp⟩

theorem of_locally (h : ∀ C, IsCompact C → ∃ f' : H → β, IsStep f' ∧ ∀ g ∈ C, ∀ g' ∈ C, f' g = f' g' → f g = f g') : IsStep f := fun C c =>
  let ⟨_, s, e⟩ := h C c; (s C c).imp fun _ h => ⟨h.1, fun g a g' b k => e g a g' b (h.2 g a g' b k)⟩

theorem mono (h : IsStep f) (e : ∀ g g', f g = f g' → f' g = f' g') : IsStep f' := of_locally fun _ _ => ⟨f, h, fun g _ g' _ => e g g'⟩

protected theorem map (h : IsStep f) (F : α → β) : IsStep fun g => F (f g) := h.mono fun _ _ => congrArg F

theorem prodMk (a : IsStep f) (b : IsStep f') : IsStep fun g => (f g, f' g) := fun C c => by
  classical
  obtain ⟨⟨S, m, a⟩, T, n, b⟩ := And.intro (a C c) (b C c)
  refine ⟨S ∪ T, ?_⟩
  simp only [Finset.forall_mem_union]
  exact ⟨⟨m, n⟩, fun g x g' y e => Prod.ext (a g x g' y e.1) (b g x g' y e.2)⟩

protected theorem map₂ (a : IsStep f) (b : IsStep f') (F : α → β → γ) : IsStep fun g => F (f g) (f' g) := (a.prodMk b).map (uncurry F)

protected theorem pi [Finite ι] {α : ι → Type*} {f : ∀ k, H → α k} (h : ∀ k, IsStep (f k)) : IsStep fun g k => f k g := fun C c => by
  classical
  have := Fintype.ofFinite ι
  choose S m e using fun k => h k C c
  exact ⟨Finset.univ.biUnion S, by simpa using fun Z k => m k Z, fun g a g' b h => funext fun k =>
    e k g a g' b fun Z m => h Z (by simpa using ⟨k, m⟩)⟩

protected theorem indicator [Zero α] (h : IsStep f) (m : MeasurableSet Z) : IsStep (Z.indicator f) := open Classical in (isStep_mem m).map₂ h fun p a => if p then a else 0

protected theorem comp (h : IsStep f) {u : H' → H} (c : Continuous u) (m : Measurable u) : IsStep fun g => f (u g) := fun C k => by
  classical
  obtain ⟨S, n, e⟩ := h _ (k.image c)
  refine ⟨S.image (u ⁻¹' ·), ?_⟩
  simp only [Finset.forall_mem_image]
  exact ⟨fun Z h => m (n Z h), fun g a g' b => e _ ⟨g, a, rfl⟩ _ ⟨g', b, rfl⟩⟩

theorem of_finite (a : ∀ C, IsCompact C → (f '' C).Finite) (m : ∀ a, MeasurableSet (f ⁻¹' {a})) : IsStep f := fun C c =>
  ⟨((a C c).image (f ⁻¹' {·})).toFinset, by simp [m], fun g _ g' b h => (h (f ⁻¹' {f g'}) (by simpa using ⟨g', b, rfl⟩)).2 rfl⟩

theorem of_sets {Z : ι → Set H} (m : ∀ k, MeasurableSet (Z k)) (h : ∀ C, IsCompact C → {k | (Z k ∩ C).Nonempty}.Finite) :
    IsStep fun g => {k | g ∈ Z k} := fun C c => by
  refine ⟨((h C c).image Z).toFinset, ?_⟩
  simp only [Finite.mem_toFinset, forall_mem_image]
  exact ⟨fun k _ => m k, fun g a g' b h => Set.ext fun k => ⟨fun m => (h ⟨g, m, a⟩).1 m, fun m => (h ⟨g', m, b⟩).2 m⟩⟩

theorem finite_image (h : IsStep f) (c : IsCompact C) : (f '' C).Finite := by
  obtain ⟨S, -, e⟩ := h C c
  refine (finite_iUnion (f := fun T : Set S => f '' {g ∈ C | ∀ Z : S, g ∈ Z.1 ↔ Z ∈ T}) fun T => Set.Subsingleton.finite ?_).subset ?_
  · rintro _ ⟨g, a, rfl⟩ _ ⟨g', b, rfl⟩; exact e g a.1 g' b.1 fun Z m => (a.2 ⟨Z, m⟩).trans (b.2 _).symm
  · rintro _ ⟨g, a, rfl⟩; exact mem_iUnion.2 ⟨{Z | g ∈ Z.1}, g, ⟨a, fun _ => .rfl⟩, rfl⟩

theorem measurableSet_inter (h : IsStep f) (c : IsCompact C) (s : Z ⊆ C) (m : MeasurableSet Z) (A : Set α) : MeasurableSet (Z ∩ f ⁻¹' A) := by
  obtain ⟨S, n, e⟩ := h C c
  let u (g) (Y : S) := g ∈ Y.1
  have k : Measurable u := measurable_pi_iff.2 fun Y => (n Y Y.2).mem
  convert m.inter (k (toFinite (u '' (Z ∩ f ⁻¹' A))).measurableSet) using 1
  refine Set.ext fun g => and_congr_right fun a => ⟨fun b => ⟨g, ⟨a, b⟩, rfl⟩, fun ⟨g', b, h⟩ => ?_⟩
  rw [mem_preimage, ← e g' (s b.1) g (s a) fun Y m => (congrFun h ⟨Y, m⟩).to_iff]; exact b.2

protected theorem measurableSet [T2Space H] [SigmaCompactSpace H] [OpensMeasurableSpace H] (h : IsStep f) (A : Set α) : MeasurableSet (f ⁻¹' A) := by
  simpa [← iUnion_inter, iUnion_compactCovering] using MeasurableSet.iUnion fun n =>
    have c := isCompact_compactCovering H n; h.measurableSet_inter c le_rfl c.measurableSet A

theorem exists_partition (h : IsStep f) (c : IsCompact C) (s : Z ⊆ C) (m : MeasurableSet Z) :
    ∃ (n : ℕ) (Y : Fin n → Set H) (x : Fin n → H), (∀ k, MeasurableSet (Y k)) ∧ Pairwise (Disjoint on Y) ∧ ⋃ k, Y k = Z ∧ (∀ k, x k ∈ Y k) ∧
      ∀ k, ∀ g ∈ Y k, f g = f (x k) := by
  obtain ⟨n, u, e⟩ := ((h.finite_image c).subset (image_mono s)).fin_embedding
  choose x a b using fun k => e.le (mem_range_self k)
  refine ⟨n, fun k => Z ∩ f ⁻¹' {u k}, x, fun k => h.measurableSet_inter c s m _, fun k l n => disjoint_left.2 fun g a b =>
    n (u.injective (a.2.symm.trans b.2)), subset_antisymm (by simp) fun g m => ?_, fun k => ⟨a k, b k⟩, fun k g m => m.2.trans (b k).symm⟩
  exact mem_iUnion.2 ((e.ge ⟨g, m, rfl⟩).imp fun k e => ⟨m, e.symm⟩)

theorem uniform (h : IsStep f) (c : IsCompact C) (s : Z ⊆ C) {l : Filter ι} {p : ι → H → Prop} (e : ∀ i g g', f g = f g' → p i g → p i g')
    (k : ∀ g ∈ Z, ∀ᶠ i in l, p i g) : ∀ᶠ i in l, ∀ g ∈ Z, p i g := by
  obtain ⟨T, t, b⟩ := exists_subset_bijOn Z f
  have F : T.Finite := b.finite_iff_finite.2 ((h.finite_image c).subset (image_mono s))
  filter_upwards [F.eventually_all.2 fun g m => k g (t m)] with i h g m
  obtain ⟨g', m, q⟩ := b.surjOn ⟨g, m, rfl⟩
  exact e i g' g q (h g' m)

protected theorem eventually (h : IsStep f) (c : IsCompact C) (s : Z ⊆ C) {l : Filter ι} (p : ι → α → Prop) (k : ∀ g ∈ Z, ∀ᶠ i in l, p i (f g)) :
    ∀ᶠ i in l, ∀ g ∈ Z, p i (f g) := h.uniform c s (fun _ _ _ e h => e ▸ h) k

end IsStep

end SteinbergRankThree.Lam
