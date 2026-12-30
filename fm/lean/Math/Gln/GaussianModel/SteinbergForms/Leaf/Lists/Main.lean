import Gln.GaussianModel.SteinbergForms.Leaf.Lists.Existence

noncomputable section

namespace SteinbergForms.Leaf.Setting

open GaussianFoundations Maass RankTwoForms Filter Topology MeasureTheory Grids
open SteinbergRankThree (AdicField)
open SteinbergRankThree.Datum (ℓ)
open scoped Pointwise MatrixGroups

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] (L : Setting K (m + 1) Γ G)

theorem exists_uniform (two : 2 ≤ m) : ∃ κ > 0, ∀ O ⊆ L.window, IsOpen O → O.Nonempty → ∀ R < 1, ∃ R' < 1, ∀ (v : Vertex m) (V : Finset Rim),
    (V : Set Rim).Pairwise Rim.Apart → (∀ c ∈ V, ∀ᶠ z in (v.over c).generic, ∃ γ : SL(m + 1, ℚ_[ℓ]), ‖(γ • z).entry‖ ≤ R) →
    ∀ U ∈ 𝓝 (1 : G), ∀ r > 0, ∃ᶠ X in L.long v V, X.unit = κ ∧ ∀ j, X.leaves j ⊆ O ∩ (X.point j).1 • U ∧
      ∀ z ∈ X.piece j, ‖z.entry‖ ≤ R' ∧ ‖z.entry - (X.point j).2.entry‖ ≤ r := (L.exists_movable two).imp fun _ => .imp_right fun h O s o n R l =>
  (h O s o n R l).imp fun _ => .imp_right fun h v V a g U u r p => (h v V a g ∅ isCompact_empty U u r p).mono fun _ => And.right

theorem exists_listing (two : 2 ≤ m) : ∃ κ > 0, ∀ (v : Vertex m) (V : Finset Rim), (V : Set Rim).Pairwise Rim.Apart → ∀ O ⊆ L.window, IsOpen O → O.Nonempty →
    ∃ Y, Bounded Y ∧ ∀ U ∈ 𝓝 (1 : G), ∀ r > 0, ∃ᶠ X in L.long v V, X.unit = κ ∧ ∀ j, X.leaves j ⊆ O ∩ (X.point j).1 • U ∧
      ∀ z ∈ X.piece j, z ∈ Y ∧ ‖z.entry - (X.point j).2.entry‖ ≤ r := (L.exists_uniform two).imp fun κ => .imp_right fun h v V a O s o n => by
  obtain ⟨B, ⟨R, l, e, p, b⟩, g⟩ := generic_bounded v V
  obtain ⟨R', l, h⟩ := h O s o n R l
  refine ⟨{z | ‖z.entry‖ ≤ R' ∧ e ≤ ‖z.base.log‖}, ⟨R', l, e, p, fun _ => id⟩, fun U u r p => ((h v V a (fun c i => (g c i).mono fun _ => .imp fun _ j => (b _ j).1) U u r p).and_eventually
    (eventually_generic (p := fun _ z => e ≤ ‖z.base.log‖) fun c i => (g c i).mono fun _ ⟨_, j⟩ => by simpa using (b _ j).2)).mono
      fun X ⟨h, k⟩ => ⟨h.1, fun j => (h.2 j).imp_right fun h z i => ⟨⟨(h z i).1, k j z i⟩, (h z i).2⟩⟩⟩

end SteinbergForms.Leaf.Setting
