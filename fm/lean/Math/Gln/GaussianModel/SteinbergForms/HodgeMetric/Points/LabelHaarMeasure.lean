import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.LabelForms

noncomputable section

namespace SteinbergForms.Cover.Points

open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling MeasureTheory Set
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Leaf (Roots)
open scoped MatrixGroups Pointwise

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I} {K : Lin} [Tensor K] [ValuedField K]
  {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O} {y : O → Roots Cl} {Y : Filled Γ V out y} {J : Finset ℕ}
  {A C : Set (G × SL(n, ℚ_[ℓ]))} {r : Fin 2 → ℝ}

variable (Y J) in
def label (x : Y.Pt) : G × SL(n, ℚ_[ℓ]) := Classical.epsilon (At Y J x)

theorem OfLabels.comp {α β : Type*} {f : _ → α} (h : OfLabels Γ J f) (g : α → β) : OfLabels Γ J fun w => g (f w) := fun γ a k b w => congrArg g (h γ a k b w)

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]

set_option linter.unusedSectionVars false

theorem OfLabels.left {α : Type*} {f : _ → α} (h : OfLabels Γ J f) {γ} (m : γ ∈ Γ) (w) : f (γ * w) = f w := by simpa [Prod.mk_one_one] using h γ m 1 (one_mem _) w

protected theorem OfLabels.frontier (i : OfLabels Γ J (· ∈ A)) : OfLabels Γ J (· ∈ frontier A) := fun γ a k b w => congr($(i.closure γ a k b w) ∧ ¬$(i.interior γ a k b w))

theorem Tubular.at_label (h : Tubular Y J) {x} (c : Core Y J x) : At Y J x (label Y J x) := Classical.epsilon_spec (h.exists_at c)

theorem Tubular.prob_move (h : Tubular Y J) (p : r = 0 ∨ ∀ k, 0 < r k) (i : OfLabels Γ J (· ∈ A)) (o : IsOpen A) (g : G) :
    (deep Y.toric r).mean.prob (label Y J ⁻¹' A) ≤ (deep Y.toric r).mean.prob {x | label Y J x * (g, 1) ∈ closure A} := by
  obtain ⟨e, m, -, v⟩ := h.exists_label i o countable_empty
  have c := inv_pos.2 Leaf.ell_gt_zero
  have E := Y.toric.length_move (g, 1) 1 (fun k i => if i = 0 then 0 else r k) 0 (ℓ : ℝ)⁻¹ m.1
  rw [mul_one] at E
  rw [← mul_le_mul_iff_left₀ c, ← Weight.indicator_const, ← Weight.indicator_const]
  refine le_trans (Weight.mono_ae _ ?_) (E.ge.trans (Weight.mono_ae _ ?_))
  · filter_upwards [h.core p, (deep Y.toric r).ae_le v] with x k v
    exact indicator_apply_le' (fun m => by simp [lenIn, ((v k).2 _ (h.at_label k)).1 m, len_ball_ball c.le]) fun _ => len_nonneg ..
  filter_upwards [h.core p, (deep Y.toric r).ae_le (Y.toric.tendsto_move (g, 1) v)] with x k v
  exact le_indicator_apply (fun _ => (len_mono_left inf_le_right _).trans (by simp [len_ball_ball c.le]))
    fun m => (len_of_le (inf_le_left.trans (((v (k.move g)).2 _ ((h.at_label k).move g)).2 m))).le

def thicken (C : Set (G × SL(n, ℚ_[ℓ]))) (U : Set G) : Set (G × SL(n, ℚ_[ℓ])) := {w | ∃ g ∈ U, w * (g, 1) ∈ C}

theorem OfLabels.thicken (i : OfLabels Γ J (· ∈ C)) (U) : OfLabels Γ J (· ∈ thicken C U) := fun γ a k b w => propext <|
  exists_congr fun g => and_congr_right' (Eq.to_iff (.trans (congrArg (· ∈ C) (by ext1 <;> simp [mul_assoc])) (i γ a k b _)))

theorem OfLabels.mem_thicken (i : OfLabels Γ J (· ∈ C)) {U : Set G} {w z} (m : z ∈ C) (h : w⁻¹ * z ∈ U ×ˢ level n J) : w ∈ Points.thicken C U :=
  ⟨_, h.1, (i 1 (one_mem _) _ h.2 _).mp (mem_of_eq_of_mem (by ext1 <;> simp) m)⟩

theorem OfLabels.isOpen_thicken (i : OfLabels Γ J (· ∈ C)) {U} (o : IsOpen U) : IsOpen (Points.thicken C U) := isOpen_iff_mem_nhds.2 fun w ⟨g, a, b⟩ =>
  mem_of_superset (((o.prod isOpen_level).preimage (continuous_inv.mul_const (w * (g, 1)))).mem_nhds (by simpa)) fun _ => i.mem_thicken b

variable [MeasurableSpace (G × SL(n, ℚ_[ℓ]))] {μ : Measure (G × SL(n, ℚ_[ℓ]))}

variable (Γ μ) in
def Spreads : Prop := ∀ U ∈ 𝓝 1, ∀ ε > 0, ∃ (S : Finset G) (p : G → ℝ), 0 ≤ p ∧ ∑ g ∈ S, p g = 1 ∧ ∀ A C : Set _, IsOpen A → (∀ γ ∈ Γ, ∀ w, γ * w ∈ A ↔ w ∈ A) →
  (∀ w ∈ C, ∀ u ∈ U, w * u ∈ A) → ∀ w, ∑ g ∈ S, p g * C.indicator (fun _ => 1) (w * (g, 1)) ≤ μ.real A + ε

variable [FirstCountableTopology G] [OpensMeasurableSpace (G × SL(n, ℚ_[ℓ]))] [IsProbabilityMeasure μ]

theorem OfLabels.exists_open (i : OfLabels Γ J (· ∈ C)) (c : IsClosed C) {ε : ℝ} (e : 0 < ε) : ∃ M A, OfLabels Γ J (· ∈ M) ∧ IsOpen M ∧ C ⊆ M ∧
    μ.real A ≤ μ.real C + ε ∧ _root_.closure M ⊆ A ∧ OfLabels Γ J (· ∈ A) ∧ IsOpen A ∧ ∃ U ∈ 𝓝 1, ∀ w ∈ _root_.closure M, ∀ u ∈ U, w * u ∈ A := by
  obtain ⟨U, o, b⟩ := (nhds_basis_opens (1 : G)).exists_antitone_subbasis
  have self {U} (m : 1 ∈ U) : C ⊆ Points.thicken C U := fun w k => ⟨1, m, by simpa [Prod.mk_one_one]⟩
  have t := tendsto_measure_iInter_atTop (μ := μ) (fun k => (i.isOpen_thicken (o k).2).nullMeasurableSet)
    (fun _ _ l _ ⟨g, m, k⟩ => ⟨g, b.antitone l m, k⟩) ⟨0, by simp⟩
  rw [show ⋂ k, Points.thicken C (U k) = C from (subset_iInter fun k => self (o k).1).antisymm' fun w m => c.mem_of_frequently_of_tendsto
    (b.1.frequently_iff.2 fun k _ => mem_iInter.1 m k) (Continuous.tendsto' (by fun_prop) _ _ (mul_one w))] at t
  obtain ⟨k, small⟩ := (((ENNReal.tendsto_toReal (by simp)).comp t).eventually_le_const (lt_add_of_pos_right _ e)).exists
  obtain ⟨_, m, W4⟩ := exists_nhds_one_split4 (b.mem k)
  obtain ⟨W, l, op, one⟩ := mem_nhds_iff.1 m
  have N := (op.prod (isOpen_level (n := n) (J := J))).mem_nhds (x := 1) ⟨one, one_mem _⟩
  have key : ∀ w ∈ _root_.closure (Points.thicken C W), ∀ u ∈ (W ×ˢ level n J)⁻¹, w * u ∈ Points.thicken C (U k) := fun w m u v => by
    obtain ⟨g, a, m⟩ := (i.thicken W).closure.mem_thicken (w := w * u) (U := W) m (by simpa using v)
    obtain ⟨z, x, y⟩ := mem_closure_iff_nhds.1 m _ ((continuous_const_mul (w * u * (g, 1))⁻¹).tendsto' _ _ (inv_mul_cancel _) N)
    obtain ⟨_, b, _, c, m⟩ := (i.thicken W).mem_thicken y x
    exact ⟨_, W4 (l a) (l b) (l c) (l one), by simpa [mul_assoc] using m⟩
  exact ⟨_, _, i.thicken W, i.isOpen_thicken op, self one, small, fun w m => mul_one w ▸ key w m 1 (by simpa), i.thicken _, i.isOpen_thicken (o k).2,
    _, inv_mem_nhds_one _ N, key⟩

namespace Tubular

variable (h : Tubular Y J) (s : Spreads Γ μ)
include h s

theorem prob_le (p : r = 0 ∨ ∀ k, 0 < r k) (i : OfLabels Γ J (· ∈ C)) (c : IsClosed C) : (deep Y.toric r).mean.prob (label Y J ⁻¹' C) ≤ μ.real C := by
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨M, A, i, o, l, small, -, j, a, U, u, key⟩ := i.exists_open (μ := μ) c (half_pos e)
  obtain ⟨S, q, q0, q1, s⟩ := s U u _ (half_pos e)
  specialize s A _ a (fun γ m w => (j.left m w).to_iff) key
  refine le_trans ?_ ((deep Y.toric r).mean.le_const (fun x => (s (label Y J x)).trans (by linarith)) (.sum _ fun _ => .mul (.const _) (((Bdd.const 1).indicator _).comp _)))
  rw [Weight.map_sum, ← one_mul (Weight.prob ..)]
  nth_rw 1 [← q1, Finset.sum_mul]
  refine Finset.sum_le_sum fun g _ => ?_
  rw [Weight.const_mul]
  exact mul_le_mul_of_nonneg_left ((Weight.prob_mono _ (preimage_mono l)).trans (h.prob_move p i o g)) (q0 g)

theorem prob_eq (p : r = 0 ∨ ∀ k, 0 < r k) (i : OfLabels Γ J (· ∈ A)) (z : μ (frontier A) = 0) : (deep Y.toric r).mean.prob (label Y J ⁻¹' A) = μ.real A := by
  have {A} (i : OfLabels Γ J (· ∈ A)) (z : μ (frontier A) = 0) : (deep Y.toric r).mean.prob (label Y J ⁻¹' A) ≤ μ.real A :=
    (Weight.prob_mono _ (preimage_mono subset_closure)).trans ((h.prob_le s p i.closure isClosed_closure).trans_eq (congrArg ENNReal.toReal (measure_closure_of_null_frontier z)))
  refine (this i z).antisymm ?_
  have := this (A := Aᶜ) (i.comp Not) (by simpa)
  rwa [preimage_compl, Weight.prob_compl, probReal_compl_eq_one_sub₀ (nullMeasurableSet_of_null_frontier z), Weight.IsMean.mass_eq, sub_le_sub_iff_left] at this

theorem mean_eq (p : r = 0 ∨ ∀ k, 0 < r k) {f : _ → ℝ} (i : OfLabels Γ J f) (c : Continuous f) : ((deep Y.toric r).mean fun x => f (label Y J x)) = ∫ w, f w ∂μ := by
  suffices ∀ {f : _ → ℝ}, OfLabels Γ J f → Continuous f → (deep Y.toric r).mean.map (label Y J) f ≤ ∫ w, f w ∂μ from
    (this i c).antisymm (by simpa [integral_neg] using this (i.comp (-·)) c.neg)
  refine fun {f} i c => le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨Q, q, co⟩ := h.lattice.cocompact
  obtain ⟨B, b⟩ := q.exists_bound_of_continuousOn c.continuousOn
  replace b (w) : |f w| ≤ B := (co w).elim fun γ m => i.left γ.2 w ▸ b _ m
  let C (k : ℕ) := {w | k ≤ (f w + B) / ε}
  have cl (k) : IsClosed (C k) := isClosed_le continuous_const (by fun_prop)
  have pos (w) : 0 ≤ (f w + B) / ε := div_nonneg (by linarith [abs_le.1 (b w)]) e.le
  have E (w) : ∑ k ∈ .Iic ⌊(B + B) / ε⌋₊, (C k).indicator (fun _ => ε) w = (⌊(f w + B) / ε⌋₊ + 1) * ε := by
    have : ⌊(f w + B) / ε⌋₊ ≤ ⌊(B + B) / ε⌋₊ := by grw [le_abs_self (f w), b]
    simp only [indicator_apply, C, mem_ofPred_eq, ← Nat.le_floor_iff (pos w), ← Finset.sum_filter]
    rw [show Finset.filter _ _ = .Iic ⌊(f w + B) / ε⌋₊ by grind]; simp
  have int (k) := (integrable_const (μ := μ) ε).indicator (cl k).measurableSet
  have If : Integrable f μ := .of_bound c.aestronglyMeasurable B (.of_forall b)
  have u := ((deep Y.toric r).mean.map (label Y J)).mono (f := (f · + B)) (fun w => ((div_le_iff₀ e).1 (Nat.lt_floor_add_one _).le).trans (E w).ge) (.add ⟨B, b⟩ (.const _))
  have v := integral_mono (integrable_finsetSum _ fun k _ => int k) (If.add (integrable_const (B + ε))) fun w => (E w).trans_le (by
    grw [Nat.floor_le (pos w), add_mul, div_mul_cancel₀ _ e.ne']; simp [add_assoc])
  simp only [Weight.map_add, Weight.map_sum, Weight.indicator_const, Weight.const, Weight.IsMean.mass_eq, Weight.prob_map] at u
  simp only [integral_finsetSum _ fun k _ => int k, integral_add' If (integrable_const _), integral_indicator_const _ (cl _).measurableSet, integral_const,
    probReal_univ, smul_eq_mul] at v
  linarith [Finset.sum_le_sum (s := .Iic ⌊(B + B) / ε⌋₊) fun k _ =>
    mul_le_mul_of_nonneg_right (h.prob_le s p (C := C k) (i.comp fun t => k ≤ (t + B) / ε) (cl k)) e.le]

theorem exists_isLabel (i : OfLabels Γ J (· ∈ A)) (z : μ (frontier A) = 0) {S : Set Site} (c : S.Countable) :
    ∃ e, Y.Integral (poles n J 1) e ∧ Off S e ∧ IsLabel Y.toric (label Y J ⁻¹' A) e ![∑ j ∈ J, (ℓ : ℝ) ^ j, J.card] (ℓ : ℝ)⁻¹ := by
  obtain ⟨e, m, o, v⟩ := h.exists_label i.interior isOpen_interior (c.union Y.countable)
  refine ⟨e, m, o.left, ⟨by simpa [poles] using m.1, o.right⟩, Fin.forall_fin_two.2 ⟨Finset.sum_nonneg (by simp), by simp⟩, inv_pos.2 Leaf.ell_gt_zero, fun {r} p => ?_⟩
  replace p : (fun _ : Fin 2 => r) = 0 ∨ ∀ _ : Fin 2, 0 < r := p.eq_or_lt.imp (fun h => funext fun _ => h.symm) fun h _ => h
  have := h.prob_le s p i.frontier isClosed_frontier
  filter_upwards [h.core p, (ray Y.toric r).ae_le v, (ray Y.toric r).mean.ae_iff (p := (label Y J · ∉ frontier A)) |>.2
    ((Weight.prob_nonneg ..).antisymm' (by simpa [measureReal_def, z] using! this))] with x k v f
  have u := (v k).2 _ (h.at_label k)
  exact ⟨fun m => (v k).1.antisymm (u.1 (not_not.1 fun o => f ⟨subset_closure m, o⟩)),
    fun m => u.2 fun c => f ⟨closure_mono interior_subset c, mt (interior_subset ·) m⟩⟩

end Tubular

end SteinbergForms.Cover.Points
