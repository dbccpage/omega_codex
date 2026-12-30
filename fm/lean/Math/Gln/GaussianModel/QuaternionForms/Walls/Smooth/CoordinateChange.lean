import Gln.GaussianModel.QuaternionForms.Walls.Smooth.Functions

noncomputable section
namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff

variable {X X' X'' κ : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X''] {H H₁ : Set (X → ℝ≥0∞)} {H' : Set (X' → ℝ≥0∞)}
  {H'' : Set (X'' → ℝ≥0∞)} {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : X} {K U V : Set X} {f g φ ψ : X → ℝ} {u w : X → F} {h : X → ℝ≥0∞} {r : ℝ} {q : Form X} {c c' : Multiset (Form X)} {π : X' → X}

open Elem

theorem Pulls.of_subset (s : H₁ ⊆ H) : Pulls id H H₁ := ⟨continuous_id, (s ·)⟩

theorem Pulls.comp {τ : X'' → X'} (p : Pulls π H' H) (k : Pulls τ H'' H') : Pulls (π ∘ τ) H'' H :=
  ⟨p.continuous.comp k.continuous, fun m => k.mem (p.mem m)⟩

theorem Pulls.tendsto (p : Pulls π H' H) (y) : Tendsto π (boxes H' y) (boxes H (π y)) :=
  tendsto_iInf.2 fun _ => tendsto_iInf.2 fun m => tendsto_iInf.2 fun k => tendsto_comap_iff.2 (tendsto_coord (p.mem m) (k.comp p.continuous))

theorem Pulls.isRegion (p : Pulls π H' H) (o : IsRegion H U) : IsRegion H' (π ⁻¹' U) := fun y m => p.tendsto y (o _ m)

theorem Pulls.linearOn (p : Pulls π H' H) (a : f ∈ linearOn H K) : f ∘ π ∈ linearOn H' (π ⁻¹' K) :=
  linearOn_induction (P := fun f => f ∘ π ∈ Walls.linearOn H' (π ⁻¹' K)) a one_mem_linearOn
    (fun _ m k n => coord_mem_linearOn (p.mem m) (k.comp p.continuous.continuousOn fun _ => id) fun _ => n _) (fun _ _ => add_mem)
    fun r _ => Submodule.smul_mem _ r

theorem Pulls.polyhedralOn (p : Pulls π H' H) (a : PolyhedralOn H f K) : PolyhedralOn H' (f ∘ π) (π ⁻¹' K) :=
  let ⟨n, _, m, e⟩ := a
  ⟨n, _, fun a => p.linearOn (m a), fun _ => e _⟩

theorem Pulls.affineOn (p : Pulls π H' H) (a : AffineOn H f K) : AffineOn H' (f ∘ π) (π ⁻¹' K) := fun ε q =>
  let ⟨_, m, b⟩ := a ε q
  ⟨_, p.linearOn m, fun _ => b _⟩

theorem Pulls.concOn (p : Pulls π H' H) (a : PolyhedralLimitOn H f K) : PolyhedralLimitOn H' (f ∘ π) (π ⁻¹' K) := fun ε q =>
  let ⟨_, m, b⟩ := a ε q
  ⟨_, p.polyhedralOn m, fun _ => b _⟩

theorem Pulls.affineAt {y} (p : Pulls π H' H) (a : AffineAt H f (π y)) : AffineAt H' (f ∘ π) y :=
  let ⟨_, m, a⟩ := a
  ⟨_, p.tendsto y m, p.affineOn a⟩

theorem Pulls.concaveAt {y} (p : Pulls π H' H) (a : ConcaveAt H f (π y)) : ConcaveAt H' (f ∘ π) y :=
  let ⟨_, m, a⟩ := a
  ⟨_, p.tendsto y m, p.concOn a⟩

theorem Pulls.smoothAt {y} (p : Pulls π H' H) (a : SmoothAt H u (π y)) : SmoothAt H' (u ∘ π) y :=
  let ⟨n, _, Φ, d, a, e⟩ := a
  ⟨n, _, Φ, d, fun i => p.affineAt (a i), p.tendsto y e⟩

theorem Form.SmoothAt.comap {y} (a : q.SmoothAt H (π y)) (p : Pulls π H' H) : (q.comap π).SmoothAt H' y := by
  cases q
  exacts [p.smoothAt a, a.imp p.smoothAt p.smoothAt]

theorem Form.PosAt.comap {y} (a : q.PosAt H (π y)) (p : Pulls π H' H) : (q.comap π).PosAt H' y := by
  cases q
  · obtain ⟨n, _, Φ, d, a, e⟩ := a
    exact ⟨n, _, Φ, d, fun i => p.affineAt (a i), p.tendsto y e⟩
  · exact ⟨a.1 ▸ rfl, p.smoothAt a.2⟩

theorem Form.HessianAt.comap {y} (a : q.HessianAt H (π y)) (p : Pulls π H' H) : (q.comap π).HessianAt H' y := by
  cases q
  exacts [p.smoothAt a, a.imp p.affineAt p.affineAt]

theorem Form.PosAt.smoothAt (a : q.PosAt H x) : q.SmoothAt H x := by
  cases q
  · obtain ⟨n, h, Φ, d, a, e⟩ := a
    exact ⟨n, h, Φ, d, a, e.mono fun _ => And.left⟩
  · exact ⟨a.2, a.1 ▸ a.2⟩

theorem Form.HessianAt.smoothAt (a : q.HessianAt H x) : q.SmoothAt H x := by
  cases q
  exacts [a, a.imp AffineAt.smoothAt AffineAt.smoothAt]

theorem Elem.isRegion_forms {P : Form X → X → Prop} (o : ∀ q x, P q x → ∀ᶠ y in boxes H x, P q y) : IsRegion H {x | ∀ q ∈ c, P q x} :=
  fun x m => c.finite_toSet.eventually_all.2 fun q i => o q x (m q i)

theorem isRegion_smoothForms : IsRegion H {x | ∀ q ∈ c, q.SmoothAt H x} := isRegion_forms fun
  | .hess _, x, a => isRegion_smoothAt x a
  | .mul _ _, x, a => isRegion_smoothAt.inter isRegion_smoothAt x a

theorem isRegion_posForms : IsRegion H {x | ∀ q ∈ c, q.PosAt H x} := isRegion_forms fun
  | .hess _, x, ⟨n, h, Φ, d, a, e⟩ => by
    filter_upwards [isRegion_interior x e, eventually_all.2 fun i => isRegion_affineAt x (a i)] with y e a using ⟨n, h, Φ, d, a, e⟩
  | .mul _ _, x, a => mem_of_superset (isRegion_smoothAt x a.2) fun _ => And.intro a.1

theorem isRegion_hessianForms : IsRegion H {x | ∀ q ∈ c, q.HessianAt H x} := isRegion_forms fun
  | .hess _, x, a => isRegion_smoothAt x a
  | .mul _ _, x, a => isRegion_affineAt.inter isRegion_affineAt x a

namespace Elem

abbrev ample (H : Set (X → ℝ≥0∞)) : Filter (Set (X → ℝ≥0∞)) := countableGenerate ((fun h => {S | h ∈ S}) '' H)

omit [TopologicalSpace X] in
theorem ample_mem (m : h ∈ H) : ∀ᶠ S in ample H, h ∈ S := CountableGenerateSets.basic ⟨h, m, rfl⟩

theorem ample_boxes (m : K ∈ boxes H x) : ∀ᶠ S in ample H, K ∈ boxes S x :=
  boxes_induction (P := fun K => ∀ᶠ S in ample H, K ∈ boxes S x) m (by simp) (fun _ _ a s => a.mono fun _ m => mem_of_superset m s)
    (by simp +contextual) (fun _ m k _ l => (ample_mem m).mono fun _ m => (tendsto_coord m k).eventually_const_lt l)
    fun _ m k _ l => (ample_mem m).mono fun _ m => (tendsto_coord m k).eventually_lt_const l

theorem ample_linearOn (m : f ∈ linearOn H K) : ∀ᶠ S in ample H, f ∈ linearOn S K :=
  linearOn_induction m (.of_forall fun _ => one_mem_linearOn) (fun _ m k n => (ample_mem m).mono fun _ m => coord_mem_linearOn m k n)
    (fun _ _ a b => b.mp (a.mono fun _ => add_mem)) fun r _ a => a.mono fun _ => Submodule.smul_mem _ r

theorem ample_affineAt (a : AffineAt H f x) : ∀ᶠ S in ample H, AffineAt S f x := by
  obtain ⟨K, m, a⟩ := a
  choose l n b using fun n : ℕ => a (1 / (n + 1)) (by positivity)
  filter_upwards [ample_boxes m, eventually_countable_forall.2 fun i => ample_linearOn (n i)] with S m n
  exact ⟨K, m, fun ε p => let ⟨i, p⟩ := exists_nat_one_div_lt p; ⟨l i, n i, fun x m => (b i x m).trans p.le⟩⟩

theorem ample_smoothAt (a : SmoothAt H u x) : ∀ᶠ S in ample H, SmoothAt S u x := by
  obtain ⟨n, h, Φ, d, a, e⟩ := a
  filter_upwards [ample_boxes e, eventually_all.2 fun i => ample_affineAt (a i)] with S e a using ⟨n, h, Φ, d, a, e⟩

omit [TopologicalSpace X] in
theorem exists_of_ample {P : Set (X → ℝ≥0∞) → Prop} (a : ∀ᶠ S in ample H, P S) : ∃ S ⊆ H, S.Countable ∧ P S := by
  obtain ⟨T, t, k, p⟩ := mem_countableGenerate_iff.1 a
  obtain ⟨S, s, i, rfl⟩ := SurjOn.exists_subset_injOn_image_eq t
  exact ⟨S, s, countable_of_injective_of_countable_image i k, p (by simp)⟩

end Elem

theorem SmoothOn.exists_countable (a : SmoothOn H u K) (k : IsSigmaCompact K) : ∃ H₁ ⊆ H, H₁.Countable ∧ SmoothOn H₁ u K := by
  choose! S s c b using fun x m => exists_of_ample (ample_smoothAt (a x m))
  obtain ⟨T, t, m, o⟩ := k.isLindelof.elim_nhds_subcover (fun x => {y | SmoothAt (S x) u y}) fun x m => nhds_le_boxes (isRegion_smoothAt x (b x m))
  refine ⟨⋃ x ∈ T, S x, iUnion₂_subset fun x i => s x (m x i), t.biUnion fun x i => c x (m x i), fun y i => ?_⟩
  obtain ⟨x, i, a⟩ := mem_iUnion₂.1 (o i)
  exact (Pulls.of_subset (subset_biUnion_of_mem i)).smoothAt a

end QuaternionForms.Walls
