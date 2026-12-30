import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.Sections
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.Colourings

noncomputable section

namespace SteinbergRankThree.Bundles

open Half Lam Set Filter MeasureTheory Topology Function

section
variable {H : Type} [TopologicalSpace H] [MeasurableSpace H] {α : Type*} {C W : Set H} {p : Set H → Prop}

variable (H) in
def fine : Filter (Set H) where
  sets := {p | ∀ C, IsCompact C → ∃ S : Finset (Set H), (∀ A ∈ S, MeasurableSet A) ∧ ∀ Z ⊆ C, (∀ A ∈ S, ∀ g ∈ Z, g ∈ A → Z ⊆ A) → Z ∈ p}
  univ_sets _ _ := ⟨∅, by simp⟩
  sets_of_superset h l C c := (h C c).imp fun _ k => ⟨k.1, fun Z a b => l (k.2 Z a b)⟩
  inter_sets h k C c := by
    classical
    obtain ⟨S, m, h⟩ := h C c
    obtain ⟨T, n, k⟩ := k C c
    refine ⟨S ∪ T, ?_⟩; simp only [Finset.forall_mem_union]
    exact ⟨⟨m, n⟩, fun Z s e => ⟨h Z s e.1, k Z s e.2⟩⟩

theorem fine_of_compact (h : ∀ C, IsCompact C → ∀ᶠ Z in fine H, Z ⊆ C → p Z) : ∀ᶠ Z in fine H, p Z := fun C c =>
  (h C c C c).imp fun _ k => ⟨k.1, fun Z s e => k.2 Z s e s⟩

theorem fine_subset (m : MeasurableSet W) : ∀ᶠ Z in fine H, ∀ g ∈ Z, g ∈ W → Z ⊆ W := fun _ _ => ⟨{W}, by simpa, fun _ _ h => h _ (by simp)⟩

theorem _root_.SteinbergRankThree.Lam.IsStep.fine {f : H → α} (h : IsStep f) : ∀ᶠ Z in fine H, ∀ g ∈ Z, ∀ g' ∈ Z, f g = f g' := fun C c =>
  (h C c).imp fun _ k => ⟨k.1, fun _ s e g a g' b => k.2 g (s a) g' (s b) fun A m => ⟨(e A m g a · b), (e A m g' b · a)⟩⟩

theorem fine_nhds [OpensMeasurableSpace H] (z : p ∅) (h : ∀ x, ∀ᶠ Z in (𝓝 x).smallSets, p Z) : ∀ᶠ Z in fine H, p Z := fine_of_compact fun C c => by
  choose U m h using fun x => eventually_smallSets.1 (h x)
  obtain ⟨F, -, s⟩ := c.elim_nhds_subcover (interior ∘ U) fun x _ => interior_mem_nhds.2 (m x)
  filter_upwards [F.eventually_all.2 fun x _ => fine_subset (measurableSet_interior (s := U x))] with Z k l
  obtain rfl | ⟨g, n⟩ := Z.eq_empty_or_nonempty
  · exact z
  · obtain ⟨x, a, b⟩ := mem_iUnion₂.1 (s (l n))
    exact h x Z ((k x a g n b).trans interior_subset)

theorem fine_dist [OpensMeasurableSpace H] {f : H → ℝ} (c : Continuous f) {ε} (e : 0 < ε) : ∀ᶠ Z in fine H, ∀ g ∈ Z, ∀ g' ∈ Z, |f g - f g'| ≤ ε :=
  fine_nhds (by simp) fun x => eventually_smallSets.2 ⟨_, c.tendsto x (Metric.closedBall_mem_nhds _ (half_pos e)), fun _ s _ a _ b =>
    (dist_triangle_right (f _) (f _) (f x)).trans ((add_le_add (s a) (s b)).trans (add_halves ε).le)⟩

theorem exists_fine_partition (h : ∀ᶠ Z in fine H, p Z) (c : IsCompact C) (s : W ⊆ C) (m : MeasurableSet W) :
    ∃ (n : ℕ) (Z : Fin n → Set H), Pairwise (Disjoint on Z) ∧ ⋃ k, Z k = W ∧ ∀ k, MeasurableSet (Z k) ∧ (Z k).Nonempty ∧ p (Z k) := by
  obtain ⟨S, k, h⟩ := h C c
  obtain ⟨n, Z, x, o, d, rfl, a, e⟩ := (IsStep.pi fun A : S => isStep_mem (k A A.2)).exists_partition c s m
  exact ⟨n, Z, d, rfl, fun k => ⟨o k, ⟨_, a k⟩, h _ ((subset_iUnion Z k).trans s) fun A m g a i g' b =>
    cast (congrFun ((e k g a).trans (e k g' b).symm) ⟨A, m⟩) i⟩⟩

end

variable [Datum] {P Γ H : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Γ H]

variable (P Γ) in
def Alone (R : ℕ) (Z : Set H) : Prop := ∀ γ : Γ, ∀ g ∈ Z, γ • g ∈ Z → ∀ z ∈ region P R, γ • z ∈ region P R → γ = 1

variable (P Γ H) [IsLamination P Γ H]

theorem fine_alone (R) : ∀ᶠ Z in fine H, Alone P Γ R Z := by
  lamination_instances P Γ H
  refine fine_nhds (by simp [Alone]) fun x => ?_
  obtain ⟨U, o, m, h⟩ := exists_apart P Γ R x
  exact eventually_smallSets.2 ⟨U, o.mem_nhds m, fun Z s γ g a b => h γ g (s a) (s b)⟩

theorem exists_bounded : ∃ (C : Set H) (R : ℕ), IsCompact C ∧ ∀ (g : H) (z : P), ∃ γ : Γ, γ • g ∈ C ∧ γ • z ∈ region P R := by
  have ⟨x, _⟩ := (IsLamination.transversal (P := P) (Γ := Γ) (H := H)).dense
  lamination_instances P Γ H
  obtain ⟨C, c, n⟩ := exists_compact_mem_nhds x
  obtain ⟨R, h⟩ := IsLamination.cocompact (P := P) (Γ := Γ) isOpen_interior ⟨x, mem_interior_iff_mem_nhds.2 n⟩
  exact ⟨C, R, c, fun g z => (h g z).imp fun _ => And.imp_left (interior_subset ·)⟩

variable {P Γ H}

theorem IsVertical.exists_le {δ : H → P → ℝ} (h : IsVertical Γ δ) : ∃ n : ℕ, ∀ g z, |δ g z| ≤ n := by
  obtain ⟨C, R, c, k⟩ := exists_bounded P Γ H
  obtain ⟨T, l⟩ := (vert Γ δ).exists_le R c
  exact ⟨⌈T⌉₊, fun g z => let ⟨γ, a, b⟩ := k g z; by simpa [h, h.smul] using (l _ a _ b).trans (Nat.le_ceil T)⟩

end SteinbergRankThree.Bundles
