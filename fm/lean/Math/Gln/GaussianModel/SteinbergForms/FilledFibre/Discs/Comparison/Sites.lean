import Gln.GaussianModel.SteinbergForms.FilledFibre.Discs.Comparison.ListEquation

noncomputable section
namespace SteinbergForms.Filling.Stokes.DiscJoinLifting
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField MeasureTheory MulOpposite Filter Topology Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep IsProj power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt Roots Rim)
open SteinbergForms.Leaf.Potential (lg Slow)
open Stage (Back SectionFractionData Blocks Swap mix)
open Cells (apart CellParameters Shape)
open Limit (Common Outline Level)
open scoped Pointwise NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} {D : Divisor (m + 1)} {Y : Set (Pt (m + 1))}
  {T Z : Set Site} {e u : Bop K} {φ : L.Fun} {c : Rim} {z : Pt (m + 1)} {x r t δ ε μ : ℝ} {Q : ℕ}
  {b : Back L} {V : Set (Pt (m + 1))} {g : Equiv.Perm Site}

theorem tendsto_radius : Tendsto (fun t => (Leaf.pw t : ℝ)) atTop (𝓝[>] 0) := by
  simp only [Limit.coe_power₂]
  exact tendsto_nhdsWithin_iff.2 ⟨(tendsto_rpow_atBot_of_base_gt_one _ Leaf.ell_gt).comp tendsto_neg_atTop_atBot, .of_forall fun _ => Local.p_rpow_pos _⟩

def WeightNearOne (b : Back L) (Y V : Set (Pt (m + 1))) (D : Divisor (m + 1)) (δ r : ℝ) : Prop :=
  ∀ y ∈ Y, ∀ γ ∈ b.moves, ∀ z, apart (γ • y) z ≤ r → z ∈ V ∧ -δ ≤ low z D

theorem WeightNearOne.self {y} (h : WeightNearOne b Y V D δ r) (i : y ∈ Y) (l : apart y z ≤ r) : z ∈ V ∧ -δ ≤ low z D := h y i 1 b.one_mem z (by simpa)

variable (b) in
theorem exists_weightNearOne [Fence W] (p : 0 < μ) (l : t < 1) : ∃ Y V, A.Inner (μ / 2) W V ∧
    (∀ z : Pt (m + 1), ‖z.entry‖ ≤ t → z.base ∈ A.set μ → (∀ l ∈ W, z.wall l.1 l.2 = 1) → z ∈ Y) ∧ ∀ {D δ}, D ∈ poles W → 0 < δ → ∀ᶠ r in 𝓝[>] 0, WeightNearOne b Y V D δ r := by
  let Y := {z : Pt (m + 1) | ‖z.entry‖ ≤ t ∧ z.base ∈ A.set μ ∧ ∀ l ∈ W, z.wall l.1 l.2 = 1}
  have bd : Leaf.Bounded Y := ⟨t, l, A.off.imp fun _ h =>
    ⟨h.1, fun z i => have s := set_anti A p.le i.2.1; ⟨i.1, h.2 _ (by simpa using s.1) (by simpa using s.2)⟩⟩⟩
  have inner : A.Inner μ W (b.moves • Y) := ⟨bd.compact_smul b.isCompact, 1, one_pos, smul_subset_iff.2 fun γ _ z i =>
    ⟨(Limit.base_move γ z).symm ▸ i.2.1, fun l k => by rw [Leaf.Shtuka.wall_sl_smul (bd.log_ne i), i.2.2 l k]⟩⟩
  obtain ⟨V, i, h⟩ := Stage.Making.exists_thick (half_lt_self p) inner
  refine ⟨Y, V, i, fun _ a b c => ⟨a, b, c⟩, fun {D δ} d q => ?_⟩
  filter_upwards [h, Chow.slow_tight ((Interior.slow_low ⟨μ, p, inner⟩ d).map continuous_neg) q] with r h k y i γ j z a
  have := k _ (smul_mem_smul j i) z a
  rw [low_smul (bd.log_ne i), low_eq_zero i.2.2 d] at this
  exact ⟨h _ (smul_mem_smul j i) z a, by linarith⟩

theorem CircleMassSection.low_of_weightNearOne {ρ y B U} (h : CircleMassSection A W T e r Q D c x δ φ) (k : WeightNearOne b Y V D δ ρ) (s : V ⊆ region A W Q) (l : Leaf.pw c.depth ≤ r) (i : y ∈ Y)
    (n : ∀ z ∈ B, apart y z ≤ ρ ∧ ‖z.base - c.centre‖ ≤ Leaf.pw c.depth) : Cells.Low φ U B (-(2 * δ)) :=
  h.low l fun z j => (n z j).imp_left fun a => (k.self i a).imp_left (s ·)

theorem exists_swaps {S F : Set Site} (l : S ⊆ T) (t : T.Countable) (f : F.Countable) (d : Disjoint F T) : ∃ R T' Z' Z g' g, Swap T' Z' g' ∧ Swap (T' ∪ Z') Z g ∧
    S ⊆ R ∧ R ⊆ T' ∧ (R \ S).Infinite ∧ T ⊆ T' ∧ T \ S ⊆ T' \ R ∧ Disjoint F (T' ∪ Z' ∪ Z) := by
  obtain ⟨A, a, i, x⟩ := Stage.exists_room (t.union f)
  obtain ⟨B, b, j, y⟩ := Stage.exists_room ((t.union a).union f)
  obtain ⟨C, c, k, z⟩ := Stage.exists_room (((t.union a).union b).union f)
  simp only [disjoint_left] at d x y z
  obtain ⟨g', h'⟩ := Stage.exists_swap (t.union a) b j (disjoint_left.2 (by grind))
  obtain ⟨g, h⟩ := Stage.exists_swap ((t.union a).union b) c k (disjoint_left.2 (by grind))
  exact ⟨S ∪ A, _, _, _, g', g, h', h, subset_union_left, by gcongr, i.mono (by grind), subset_union_left, by grind, disjoint_left.2 (by grind)⟩

theorem on_copy (h : Swap T Z g) (o : u.On T) : (g • u).On Z := (o.perm g).mono (forall_mem_image.2 h.maps)

theorem small_of_low {α : Type} [Fintype α] {π a c : α → Bop K} {read : α → L.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K} {ψ : L.Fun} {v : Bop K} (s : Swap T Z g) (o : Blocks T π)
    (k : ∀ i φ, π i * read i φ = read i φ) (oφ : ∀ i, (read i φ).On T) (oψ : ∀ i, (read i ψ).On T) (oa : ∀ i, (a i).On T) (oc : ∀ i, (c i).On T)
    (h : ∀ i, Deep t (read i (op (g • (a i * (1 - e))) • φ - op (g • (c i * (u * v))) • ψ))) :
    Bop.Small t e.rank (mix (g • π ·) a * g • ∑ i, read i φ - mix (g • π ·) c * ((g • ∑ i, read i ψ) * u) * v) := by
  have b : Blocks Z (g • π ·) := ⟨⟨fun i => (o.proj i).perm g, fun i j n => by simp only [← smul_mul', o.mul n, smul_zero]⟩, fun i => on_copy s (o.on i)⟩
  have eq {a : α → Bop K} {φ} (x : ∀ i, (a i).On T) (y : ∀ i, (read i φ).On T) : mix (g • π ·) a * g • ∑ i, read i φ = ∑ i, g • read i φ * a i := by
    rw [Finset.smul_sum, mix_sum b (fun i => (x i).mono s.disjoint.subset_compl_right) fun i => by rw [← smul_mul', k]]
    exact Finset.sum_congr rfl fun i _ => (x i).commute (on_copy s (y i)) s.disjoint
  refine ⟨mix (g • π ·) a * (g • ∑ i, read i φ) * e, (Deep.sum (F := .univ) fun i _ => (h i).perm g).of_eq ?_, Bop.rank_mul_le_right ..⟩
  rw [← mul_assoc _ _ u, eq oa oφ, eq oc oψ, sub_right_comm, ← mul_one_sub]
  simp only [_root_.map_sub, _root_.map_smul, op_smul_eq_mul, smul_sub g (_ * _), smul_mul' g (read _ _), s.copy_copy, Finset.sum_mul, mul_assoc, Finset.sum_sub_distrib]

end SteinbergForms.Filling.Stokes.DiscJoinLifting
