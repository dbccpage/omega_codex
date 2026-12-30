import Gln.GaussianModel.Foundations.CurveSquare.Profile

noncomputable section
namespace GaussianFoundations.Points
open Filter Topology MeasureTheory Set Rules GaussianFoundations.Flow
variable {Z : Flow} {φ ψ χ : Z → ℝ} {t : ℝ}

structure Profile (ψ : Z → ℝ) : Prop where
  nonneg : 0 ≤ ψ
  integrable : Integrable ψ
  integrable_exp : Integrable fun z => Z.exp z * ψ z

theorem _root_.GaussianFoundations.IsProfile.profile (h : IsProfile ψ) : Profile ψ := ⟨h.1, h.2, h.integrable_mul Z.continuous_exp⟩

def cut (n : ℕ) (ψ : Z → ℝ) : Z → ℝ := {z | |Z.pos z| < n}.indicator ψ

theorem isOpen_abs_pos_lt (n : ℕ) : IsOpen {z | |Z.pos z| < n} := isOpen_lt (by fun_prop) continuous_const
theorem cut_add (n) : cut n (φ + ψ) = cut n φ + cut n ψ := indicator_add' ..
theorem cut_sup (n) : cut n (φ ⊔ ψ) = cut n φ ⊔ cut n ψ := by ext; simp only [cut, indicator, Pi.sup_apply]; split <;> simp

theorem eventually_cut (ψ : Z → ℝ) (z : Z) : ∀ᶠ n in atTop, cut n ψ z = ψ z :=
  (tendsto_natCast_atTop_atTop.eventually_gt_atTop |Z.pos z|).mono fun _ h => indicator_of_mem (by exact h) _

theorem _root_.GaussianFoundations.IsProfile.eventually_cut (h : IsProfile ψ) : ∀ᶠ n in atTop, cut n ψ = ψ := by
  obtain ⟨a, l⟩ := h.3.exists_bound_of_continuousOn Z.continuous_pos.continuousOn
  exact (tendsto_natCast_atTop_atTop.eventually_gt_atTop a).mono fun _ k => indicator_eq_self.2 fun z m => (l z (subset_tsupport _ m)).trans_lt k

namespace Profile

theorem isProfile (h : Profile ψ) (k : HasCompactSupport ψ) : IsProfile ψ := ⟨h.1, h.2, k⟩
@[simp] theorem zero : Profile (0 : Z → ℝ) := IsProfile.zero.profile

theorem of_le (h : Profile ψ) (m : AEStronglyMeasurable φ) (p : 0 ≤ φ) (l : φ ≤ ψ) : Profile φ :=
  ⟨p, h.2.mono' m (.of_forall fun z => (Real.norm_of_nonneg (p z)).trans_le (l z)), h.3.mono' (Z.continuous_exp.aestronglyMeasurable.mul m)
    (.of_forall fun z => (Real.norm_of_nonneg (mul_nonneg (Z.exp_pos z).le (p z))).trans_le (mul_le_mul_of_nonneg_left (l z) (Z.exp_pos z).le))⟩

theorem add (h : Profile φ) (k : Profile ψ) : Profile (φ + ψ) := ⟨add_nonneg h.1 k.1, h.2.add k.2, by simpa [mul_add] using h.3.fun_add k.3⟩
theorem sub (h : Profile φ) (k : Profile ψ) (l : ψ ≤ φ) : Profile (φ - ψ) := h.of_le (h.2.sub k.2).1 (sub_nonneg.2 l) (sub_le_self _ k.1)
theorem sup (h : Profile φ) (k : Profile ψ) : Profile (φ ⊔ ψ) :=
  (h.add k).of_le (h.2.sup k.2).1 (le_sup_of_le_left h.1) (sup_le (le_add_of_nonneg_right k.1) (le_add_of_nonneg_left h.1))
theorem inf (h : Profile φ) (k : Profile ψ) : Profile (φ ⊓ ψ) := h.of_le (h.2.inf k.2).1 (le_inf h.1 k.1) inf_le_left
theorem smul (h : Profile ψ) (p : 0 ≤ t) : Profile (t • ψ) := ⟨smul_nonneg p h.1, h.2.smul t, by simpa [mul_left_comm] using h.3.const_mul t⟩
theorem sum {α : Type*} {s : Finset α} {f : α → Z → ℝ} (h : ∀ i ∈ s, Profile (f i)) : Profile (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem indicator (h : Profile ψ) {S : Set Z} (m : MeasurableSet S) : Profile (S.indicator ψ) :=
  h.of_le (h.2.indicator m).1 (indicator_nonneg fun z _ => h.1 z) (indicator_le_self' fun z _ => h.1 z)

theorem shift (h : Profile ψ) (u : Z) : Profile (Z.shift u ψ) := by
  refine ⟨fun z => h.1 (z * u⁻¹), h.2.comp_mul_right _, ((h.3.comp_mul_right u⁻¹).const_mul (Z.exp u)).congr (.of_forall fun z => ?_)⟩
  have := Z.exp_pos u
  simp only [Flow.shift, exp_mul, exp_inv]; field_simp

theorem adj (h : Profile ψ) : Profile (Z.adj ψ) :=
  ⟨fun z => mul_nonneg (inv_nonneg.2 (Z.exp_pos z).le) (h.1 _), h.3.comp_inv.congr (.of_forall (by simp [Flow.adj])),
    h.2.comp_inv.congr (.of_forall fun z => by simp [Flow.adj, (Z.exp_pos z).ne'])⟩

theorem mass_nonneg (h : Profile ψ) : 0 ≤ mass ψ := integral_nonneg h.1
theorem mass_add (h : Profile φ) (k : Profile ψ) : mass (φ + ψ) = mass φ + mass ψ := integral_add h.2 k.2
theorem mass_sub (h : Profile φ) (k : Profile ψ) : mass (φ - ψ) = mass φ - mass ψ := integral_sub h.2 k.2
theorem mass_mono (h : Profile φ) (k : Profile ψ) (l : φ ≤ ψ) : mass φ ≤ mass ψ := integral_mono h.2 k.2 l
theorem mass_sup_add_inf (h : Profile φ) (k : Profile ψ) : mass (φ ⊔ ψ) + mass (φ ⊓ ψ) = mass φ + mass ψ := by
  rw [← (h.sup k).mass_add (h.inf k), add_comm, inf_add_sup, h.mass_add k]
theorem comass_nonneg (h : Profile ψ) : 0 ≤ comass ψ := by simpa using h.adj.mass_nonneg
theorem comass_add (h : Profile φ) (k : Profile ψ) : comass (φ + ψ) = comass φ + comass ψ := by simpa [← adj_add] using h.adj.mass_add k.adj
theorem comass_mono (h : Profile φ) (k : Profile ψ) (l : φ ≤ ψ) : comass φ ≤ comass ψ := by simpa using h.adj.mass_mono k.adj (adj_mono l)

theorem dist₁_of_le (h : Profile φ) (k : Profile ψ) (l : φ ≤ ψ) : Z.dist₁ φ ψ = mass ψ - mass φ := by
  rw [dist₁_eq h.2 k.2, sup_eq_right.2 l, inf_eq_left.2 l]; rfl

theorem cut_le (h : Profile ψ) (n) : cut n ψ ≤ ψ := indicator_le_self' fun z _ => h.1 z
theorem cut_mono (h : Profile ψ) : Monotone (cut · ψ) := fun _ _ l =>
  indicator_le_indicator_of_subset (ofPred_subset_ofPred.2 fun _ m => m.trans_le (Nat.cast_le.2 l)) h.1

protected theorem cut (h : Profile ψ) (n) : IsProfile (cut n ψ) :=
  (h.indicator (isOpen_abs_pos_lt n).measurableSet).isProfile (.intro (Z.isCompact_setOf_pos_mem_Icc (-n) n) fun _ m =>
    indicator_of_notMem (s := {z | |Z.pos z| < n}) (fun k => m (abs_le.1 (le_of_lt k))) _)

theorem tendsto_mass (h : Profile ψ) : Tendsto (fun n => mass (cut n ψ)) atTop (𝓝 (mass ψ)) :=
  integral_tendsto_of_tendsto_of_monotone (fun n => (h.cut n).2) h.2 (.of_forall fun z _ _ l => h.cut_mono l z)
    (.of_forall fun z => tendsto_nhds_of_eventually_eq (eventually_cut ψ z))

theorem tendsto_comass (h : Profile ψ) : Tendsto (fun n => comass (cut n ψ)) atTop (𝓝 (comass ψ)) :=
  integral_tendsto_of_tendsto_of_monotone (fun n => (h.cut n).profile.3) h.3
    (.of_forall fun z _ _ l => mul_le_mul_of_nonneg_left (h.cut_mono l z) (Z.exp_pos z).le)
    (.of_forall fun z => (tendsto_nhds_of_eventually_eq (eventually_cut ψ z)).const_mul _)

theorem tendsto_dist₁ (h : Profile ψ) : Tendsto (fun n => Z.dist₁ (cut n ψ) ψ) atTop (𝓝 0) := by
  simpa [fun n => (h.cut n).profile.dist₁_of_le h (h.cut_le n)] using h.tendsto_mass.const_sub (mass ψ)

end Profile

theorem adj_cut (n) : Z.adj (cut n ψ) = cut n (Z.adj ψ) := by ext; simp [Flow.adj, cut, indicator]

structure OpenProfile (ψ : Z → ℝ) : Prop where
  profile : Profile ψ
  cut (n) : IsOpenProfile (cut n ψ)

theorem Profile.openProfile_of_lowerSemicontinuous (h : Profile ψ) (l : LowerSemicontinuous ψ) (b : ∀ S, IsCompact S → BddAbove (ψ '' S)) : OpenProfile ψ := by
  refine ⟨h, fun n => ⟨(h.cut n).1, fun z y (k : y < _) => ?_, ?_, (h.cut n).3⟩⟩
  · by_cases m : z ∈ {z | |Z.pos z| < n}
    · filter_upwards [(isOpen_abs_pos_lt n).mem_nhds m, l z y (k.trans_eq (indicator_of_mem m _))] with x m l
      exact lt_of_lt_of_eq l (indicator_of_mem (s := {z | |Z.pos z| < n}) m _).symm
    · exact .of_forall fun x => (k.trans_eq (indicator_of_notMem m _)).trans_le ((h.cut n).1 x)
  · refine ((b _ (Z.isCompact_setOf_pos_mem_Icc (-n) n)).insert 0).mono (range_subset_iff.2 fun z => ?_)
    by_cases m : z ∈ {z | |Z.pos z| < n}
    exacts [.inr ⟨z, abs_le.1 (le_of_lt m), (indicator_of_mem m _).symm⟩, .inl (indicator_of_notMem m _)]

theorem Profile.isOpen (h : Profile ψ) (c : Continuous ψ) : OpenProfile ψ := h.openProfile_of_lowerSemicontinuous c.lowerSemicontinuous fun _ k => (k.image c).bddAbove
theorem _root_.GaussianFoundations.Rules.IsOpenProfile.isOpen (h : IsOpenProfile ψ) : OpenProfile ψ :=
  h.profile.profile.openProfile_of_lowerSemicontinuous h.lsc fun _ _ => h.bdd.mono (image_subset_range ..)

namespace OpenProfile
theorem zero : OpenProfile (0 : Z → ℝ) := IsOpenProfile.zero.isOpen
theorem add (h : OpenProfile φ) (k : OpenProfile ψ) : OpenProfile (φ + ψ) := ⟨h.1.add k.1, fun n => cut_add n ▸ (h.2 n).add (k.2 n)⟩
theorem sup (h : OpenProfile φ) (k : OpenProfile ψ) : OpenProfile (φ ⊔ ψ) := ⟨h.1.sup k.1, fun n => cut_sup n ▸ (h.2 n).sup (k.2 n)⟩
theorem adj (h : OpenProfile ψ) : OpenProfile (Z.adj ψ) := ⟨h.1.adj, fun n => adj_cut n ▸ (h.2 n).adj⟩
end OpenProfile

variable {α : Type*} [MetricSpace α] {f : (Z → ℝ) → α} {a : ℝ}

open Classical in
def extended (f : (Z → ℝ) → α) (ψ : Z → ℝ) : α := if h : ∃ x, Profile ψ ∧ Tendsto (fun n => f (cut n ψ)) atTop (𝓝 x) then h.choose else f 0

theorem extended_mem {S : Set α} (c : IsClosed S) (h : ∀ φ, IsProfile φ → f φ ∈ S) (ψ) : extended f ψ ∈ S := by
  unfold extended; split_ifs with k
  exacts [c.mem_of_tendsto k.choose_spec.2 (.of_forall fun n => h _ (k.choose_spec.1.cut n)), h 0 .zero]

structure Extends (f : (Z → ℝ) → α) (a : ℝ) : Prop where
  pos : 0 < a
  le {φ ψ : Z → ℝ} : IsProfile φ → IsProfile ψ → a * dist (f φ) (f ψ) ≤ Z.dist₁ φ ψ

namespace Extends
variable [CompleteSpace α] (e : Extends f a)
include e

theorem tendsto (h : Profile ψ) : Tendsto (fun n => f (cut n ψ)) atTop (𝓝 (extended f ψ)) := by
  have k : ∃ x, Profile ψ ∧ Tendsto (fun n => f (cut n ψ)) atTop (𝓝 x) := by
    simp only [h, true_and]
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (fun n => (mass ψ - mass (cut n ψ)) / a) (fun m n l => ?_)
      (by simpa using (h.tendsto_mass.const_sub (mass ψ)).div_const a))
    grw [le_div_iff₀' e.pos, e.le (h.cut m) (h.cut n), (h.cut m).profile.dist₁_of_le (h.cut n).profile (h.cut_mono l),
      (h.cut n).profile.mass_mono h (h.cut_le n)]
  rw [extended, dite_eq_left k]; exact k.choose_spec.2

theorem eq (h : IsProfile ψ) : extended f ψ = f ψ :=
  tendsto_nhds_unique (e.tendsto h.profile) (tendsto_nhds_of_eventually_eq (h.eventually_cut.mono fun _ => congrArg f))

theorem dist_le (h : Profile φ) (k : Profile ψ) : a * dist (extended f φ) (extended f ψ) ≤ Z.dist₁ φ ψ := by
  refine le_of_tendsto_of_tendsto' (((e.tendsto h).dist (e.tendsto k)).const_mul a)
    (by simpa using (h.tendsto_dist₁.add_const (Z.dist₁ φ ψ)).add k.tendsto_dist₁) fun n => ?_
  grw [e.le (h.cut n) (k.cut n), dist₁_triangle (h.cut n).2 k.2 (k.cut n).2, dist₁_triangle (h.cut n).2 h.2 k.2, dist₁_comm ψ]

theorem tendsto_of {β : Type*} {l : Filter β} {φ : β → Z → ℝ} (h : ∀ i, Profile (φ i)) (k : Profile ψ)
    (t : Tendsto (fun i => Z.dist₁ (φ i) ψ) l (𝓝 0)) : Tendsto (fun i => extended f (φ i)) l (𝓝 (extended f ψ)) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => (le_div_iff₀' e.pos).2 (e.dist_le (h i) k))
    (by simpa using t.div_const a))

end Extends
end GaussianFoundations.Points
