import Gln.GaussianModel.QuaternionForms.Walls.Smooth.Functions

noncomputable section
namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff

variable {X X' X'' κ : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X''] {H H₁ : Set (X → ℝ≥0∞)} {H' : Set (X' → ℝ≥0∞)}
  {H'' : Set (X'' → ℝ≥0∞)} {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : X} {K U V : Set X} {f g φ ψ : X → ℝ} {u w : X → F} {h : X → ℝ≥0∞} {r : ℝ} {q : Form X} {c c' : Multiset (Form X)} {π : X' → X}

namespace Elem

theorem exists_step (m : h ∈ H) (k : Continuous h) {a b : ℝ≥0∞} (l : a < b) :
    ∃ φ : X → ℝ, (∀ x, SmoothAt H φ x) ∧ (∀ x, h x ≤ a → φ x = 0) ∧ ∀ x, b ≤ h x → φ x = 1 := by
  obtain ⟨R, l, l'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 l
  have p : 0 < R - a.toReal := sub_pos.2 (ENNReal.toReal_strict_mono ENNReal.coe_ne_top l)
  have o (y : ℝ) (b : R ≤ y) : Real.smoothTransition ((y - a.toReal) / (R - a.toReal)) = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div p).2 (by linarith))
  refine ⟨_, fun x => smoothAt_coords (t := fun _ : Unit => h) (R := R) (Φ := fun y => Real.smoothTransition ((y () - a.toReal) / (R - a.toReal)))
    (fun _ => m) (fun _ => k) (by fun_prop) fun y => ?_, fun x b => ?_, fun x b => o _ (by simp [l'.le.trans b])⟩
  · obtain b | b := le_total (y ()) R <;> simp [b, o]
  · exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (ENNReal.toReal_mono l.ne_top (min_le_of_left_le b))) p.le)

theorem exists_plateau (m : U ∈ boxes H x) : ∃ φ : X → ℝ, (∀ x, SmoothAt H φ x) ∧ (∀ y ∉ U, φ y = 0) ∧ ∀ᶠ y in boxes H x, φ y = 1 := by
  refine boxes_induction (P := fun U => ∃ φ : X → ℝ, (∀ x, SmoothAt H φ x) ∧ (∀ y ∉ U, φ y = 0) ∧ ∀ᶠ y in boxes H x, φ y = 1) m
    ⟨fun _ => 1, by simp⟩ (fun U V ⟨φ, a, z, o⟩ s => ⟨φ, a, fun y n => z y (mt (@s y) n), o⟩) ?_ ?_ ?_
  · rintro U V ⟨φ, a, z, o⟩ ⟨ψ, b, z', o'⟩
    exact ⟨_, fun x => (a x).mul (b x), by grind, (o.and o').mono (by grind)⟩
  · intro h m k a l
    obtain ⟨b, l, l'⟩ := exists_between l
    obtain ⟨φ, s, z, o⟩ := exists_step m k l
    exact ⟨φ, s, by simpa, ((tendsto_coord m k).eventually_const_le l').mono o⟩
  · intro h m k a l
    obtain ⟨b, l', l⟩ := exists_between l
    obtain ⟨φ, s, z, o⟩ := exists_step m k l
    exact ⟨fun x => 1 - φ x, fun x => smoothAt_const.sub (s x), by simp +contextual [o],
      ((tendsto_coord m k).eventually_le_const l').mono (by simpa)⟩

theorem isBump_mul (b : IsBump H φ U) (a : ∀ x, SmoothAt H f x) (m : ∀ x, f x ∈ Icc 0 1) : IsBump H (fun x => φ x * f x) U :=
  let ⟨K, s, k, r, t⟩ := b.compact
  ⟨fun x => (b.smooth x).mul (a x), fun x => unitInterval.mul_mem (b.mem x) (m x), K, s, k, r, tsupport_mul_subset_left.trans t⟩

end Elem
open Elem

theorem exists_bump [T2Space X] [Boxed H] (k : IsCompact K) (m : ∀ x ∈ K, U ∈ boxes H x) : ∃ φ, IsBump H φ U ∧ ∀ x ∈ K, φ =ᶠ[boxes H x] 1 := by
  refine k.induction_on (p := fun K => ∃ φ, IsBump H φ U ∧ ∀ x ∈ K, φ =ᶠ[boxes H x] 1) ?_ ?_ ?_ fun x i => ?_
  · exact ⟨0, ⟨fun _ => smoothAt_const, by simp, ∅, by simp⟩, by simp⟩
  · exact fun S T s ⟨φ, b, o⟩ => ⟨φ, b, fun x i => o x (s i)⟩
  · rintro S T ⟨φ, ⟨a, m, K, s, k, r, t⟩, o⟩ ⟨ψ, ⟨a', m', K', s', k', r', t'⟩, o'⟩
    refine ⟨fun x => φ x + ψ x * (1 - φ x), ⟨fun x => by fun_prop, fun x => ?_, K ∪ K', union_subset s s', k.union k', compl_union K K' ▸ r.inter r',
      (tsupport_add ..).trans (union_subset_union t (tsupport_mul_subset_left.trans t'))⟩, ?_⟩
    · constructor <;> nlinarith [(m x).1, (m x).2, (m' x).1, (m' x).2]
    · rintro x (i | i)
      exacts [(o x i).mono (by simp +contextual), (o' x i).mono (by simp +contextual)]
  obtain ⟨C, n, s, k, r⟩ := exists_box (m x i)
  obtain ⟨φ, a, z, o⟩ := exists_plateau n
  exact ⟨_, nhdsWithin_le_nhds (nhds_le_boxes (isRegion_interior x o)), _, ⟨fun x => (a x).comp Real.smoothTransition.contDiff,
    fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, C, s, k, r,
    closure_minimal (Function.support_subset_iff'.2 (by simp +contextual [z])) k.isClosed⟩,
    fun y (o : ∀ᶠ z in boxes H y, φ z = 1) => o.mono (by simp +contextual)⟩

theorem exists_partition [T2Space X] [Boxed H] {B : X → Set X} (k : IsCompact K) (m : ∀ x ∈ K, B x ∈ boxes H x) :
    ∃ (s : Finset X) (φ : X → X → ℝ), (∀ y ∈ s, y ∈ K ∧ IsBump H (φ y) (B y)) ∧ ∀ x ∈ K, ∀ᶠ z in boxes H x, ∑ y ∈ s, φ y z = 1 := by
  choose! φ b o using fun x i => exists_bump (H := H) (U := B x) (isCompact_singleton (x := x)) (by simpa using m x i)
  obtain ⟨s, t, c⟩ := k.elim_nhds_subcover (fun x => {y | φ x =ᶠ[boxes H y] 1}) fun x i => nhds_le_boxes (isRegion_interior x (o x i x rfl))
  let _ : LinearOrder X := IsWellOrder.linearOrder WellOrderingRel
  refine ⟨s, fun y x => φ y x * ∏ z ∈ s with z < y, (1 - φ z x), fun y i => ⟨t y i, isBump_mul (b y (t y i)) (fun x => ?_) fun x => ?_⟩, fun x i => ?_⟩
  · exact .prod fun z i => smoothAt_const.sub ((b z (t z (Finset.mem_filter.1 i).1)).smooth x)
  · exact unitInterval.prod_mem fun z i => Icc.one_sub_mem ((b z (t z (Finset.mem_filter.1 i).1)).mem x)
  obtain ⟨y, i, o⟩ := mem_iUnion₂.1 (c i)
  filter_upwards [o] with z o
  linarith [Finset.prod_one_sub_ordered s (φ · z), Finset.prod_eq_zero (f := fun y => 1 - φ y z) i (by simp [o])]

end QuaternionForms.Walls
