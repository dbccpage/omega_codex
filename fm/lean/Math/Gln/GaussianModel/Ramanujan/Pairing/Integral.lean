import Gln.GaussianModel.Ramanujan.Averaging.Coefficients

noncomputable section
namespace RamanujanBound.Colours
open Function Filter Topology

variable {Ω : Type} [MeasurableSpace Ω] {𝒞 : Colours Ω} {α Γ : Type*} [Group Γ] [MulAction Γ Ω] [𝒞.Invariant Γ]

def IsCharge (ν : 𝒞 → ℝ) : Prop := ∀ ⦃c d : 𝒞⦄, Disjoint c d → ν (c ⊔ d) = ν c + ν d

structure IsBoundedChargeSeq (ν : ℕ → 𝒞 → ℝ) : Prop where
  sup (n) {c d : 𝒞} : Disjoint c d → ν n (c ⊔ d) = ν n c + ν n d
  bounded : ∃ b, ∀ n c, |ν n c| ≤ b

open Classical in
def stepSum (ν : 𝒞 → ℝ) (f : Ω → ℂ) : ℂ := ∑ᶠ z, if h : f ⁻¹' {z} ∈ 𝒞.sets then ν ⟨_, h⟩ * z else 0

def IsStep.colour {g : Ω → α} (h : 𝒞.IsStep g) (s : Set α) : 𝒞 := ⟨_, h.mem s⟩

@[simp] theorem IsStep.coe_colour {g : Ω → α} (h : 𝒞.IsStep g) (s : Set α) : (h.colour s : Set Ω) = g ⁻¹' s := rfl

theorem IsStep.stepSum_eq {f : Ω → ℂ} (s : 𝒞.IsStep f) (ν : 𝒞 → ℝ) : stepSum ν f = ∑ᶠ z, ν (s.colour {z}) * z :=
  finsum_congr fun _ => dite_eq_left (s.mem _)

namespace IsCharge
variable {ν : 𝒞 → ℝ} (h : IsCharge ν) {g : Ω → α} {f f' : Ω → ℂ}
include h

theorem bot : ν ⊥ = 0 := by simpa using h (disjoint_bot_left (a := ⊥))

theorem sum_colour (s : 𝒞.IsStep g) (t : Finset α) : ∑ a ∈ t, ν (s.colour {a}) = ν (s.colour t) := by
  induction t using Finset.cons_induction with
  | empty => rw [Finset.coe_empty]; exact h.bot.symm
  | cons a t n ih =>
    rw [Finset.sum_cons, ih, Finset.coe_cons, ← h (disjoint_iff.2 (Subtype.ext (by ext; simp; grind)))]
    rfl

theorem stepSum_comp (s : 𝒞.IsStep g) (u : α → ℂ) : stepSum ν (fun ω => u (g ω)) = ∑ a ∈ s.finite.toFinset, ν (s.colour {a}) * u a := by
  classical
  have e (z) : (s.comp u).colour {z} = s.colour (s.finite.toFinset.filter (u · = z)) := Subtype.ext (by ext; simp)
  simp only [(s.comp u).stepSum_eq, e, ← h.sum_colour, Complex.ofReal_sum, Finset.sum_mul]
  simp only [Finset.sum_filter]
  rw [finsum_sum_comm _ _ fun a _ => (Set.finite_singleton (u a)).subset fun z => by simp; grind]
  exact Finset.sum_congr rfl fun a _ => (finsum_eq_single _ (u a) fun z n => by simp [n.symm]).trans (by simp)

theorem stepSum_eq (s : 𝒞.IsStep f) : stepSum ν f = ∑ z ∈ s.finite.toFinset, ν (s.colour {z}) * z := h.stepSum_comp s id

theorem stepSum_linear (s : 𝒞.IsStep f) (s' : 𝒞.IsStep f') (a b : ℂ) :
    stepSum ν (fun ω => a * f ω + b * f' ω) = a * stepSum ν f + b * stepSum ν f' := by
  have e := h.stepSum_comp (s.pair s')
  rw [show stepSum ν f = _ from e Prod.fst, show stepSum ν f' = _ from e Prod.snd, e fun z => a * z.1 + b * z.2, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem norm_stepSum_le (s : 𝒞.IsStep f) {b r : ℝ} (hb : ∀ c, |ν c| ≤ b) (hr : ∀ ω, ‖f ω‖ ≤ r) : ‖stepSum ν f‖ ≤ 2 * b * r := by
  obtain ⟨ω⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure 𝒞.μ
  have var (t : Finset ℂ) : ∑ z ∈ t, |ν (s.colour {z})| ≤ 2 * b := by
    have e (x : ℝ) : |x| = if 0 ≤ x then x else -x := by grind
    simp only [e, Finset.sum_ite, Finset.sum_neg_distrib, h.sum_colour, two_mul]
    exact add_le_add ((le_abs_self _).trans (hb _)) ((neg_le_abs _).trans (hb _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (var s.finite.toFinset) ((norm_nonneg _).trans (hr ω)))
  rw [h.stepSum_eq s, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun z m => ?_
  obtain ⟨ω, rfl⟩ := s.finite.mem_toFinset.1 m
  exact norm_mul_le_of_le (by simp) (hr ω)

end IsCharge

@[irreducible] def integ (ν : ℕ → 𝒞 → ℝ) : 𝒞.Coeff →ₗ[ℂ] ℂ := Classical.epsilon fun m =>
  ∀ f : 𝒞.seqs, (∀ n, 𝒞.IsStep (f.1 n)) → Tendsto (fun n => stepSum (ν n) (f.1 n)) (hyperfilter ℕ) (𝓝 (m (𝒞.toCoeff f)))

namespace IsBoundedChargeSeq
variable {ν ν' : ℕ → 𝒞 → ℝ} (h : IsBoundedChargeSeq ν) (h' : IsBoundedChargeSeq ν')

theorem zero : IsBoundedChargeSeq (0 : ℕ → 𝒞 → ℝ) := ⟨by simp, 0, by simp⟩

include h

theorem isCharge (n) : IsCharge (ν n) := fun _ _ => h.sup n

include h' in
theorem add : IsBoundedChargeSeq (ν + ν') :=
  let ⟨b, l⟩ := h.bounded
  let ⟨b', l'⟩ := h'.bounded
  ⟨fun n _ _ d => by simp only [Pi.add_apply, h.sup n d, h'.sup n d]; ring, b + b', fun n c => (abs_add_le ..).trans (add_le_add (l n c) (l' n c))⟩

theorem smul (a : ℝ) : IsBoundedChargeSeq (a • ν) :=
  let ⟨b, l⟩ := h.bounded
  ⟨fun n _ _ d => by simp only [Pi.smul_apply, h.sup n d, smul_add], |a| * b, fun n c => norm_mul_le_of_le (a₁ := a) le_rfl (l n c)⟩

private theorem exists_limit (x : 𝒞.Coeff) : ∃ z, ∀ f : 𝒞.seqs, (∀ n, 𝒞.IsStep (f.1 n)) → 𝒞.toCoeff f = x →
    Tendsto (fun n => stepSum (ν n) (f.1 n)) (hyperfilter ℕ) (𝓝 z) := by
  obtain ⟨b, hb⟩ := h.bounded
  obtain ⟨g, s, rfl⟩ := exists_steps x
  obtain ⟨r, hr⟩ := g.2.2
  obtain ⟨z, -, t⟩ := (isCompact_closedBall (0 : ℂ) (2 * b * r)).ultrafilter_le_nhds' ((hyperfilter ℕ).map fun n => stepSum (ν n) (g.1 n))
    (Ultrafilter.mem_map.2 (univ_mem' fun n => mem_closedBall_zero_iff.2 ((h.isCharge n).norm_stepSum_le (s n) (hb n) (hr n))))
  refine ⟨z, fun f s' e => ?_⟩
  have : Tendsto (fun n => 1 * stepSum (ν n) (f.1 n) + -1 * stepSum (ν n) (g.1 n)) atTop (𝓝 0) := by
    refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε pos => (toCoeff_eq_iff.1 e (ε / (2 * (|b| + 1))) (by positivity)).mono fun n l => ?_
    rw [mem_closedBall_zero_iff, ← (h.isCharge n).stepSum_linear (s' n) (s n)]
    refine ((h.isCharge n).norm_stepSum_le (b := |b| + 1) ((s' n).comp₂ (s n) (1 * · + -1 * ·)) (fun c => by linarith [hb n c, le_abs_self b])
      fun ω => le_of_eq_of_le (by ring_nf) (l ω)).trans (by field_simp; rfl)
  simpa using (this.mono_left Nat.hyperfilter_le_atTop).add t

theorem tendsto (f : 𝒞.seqs) (s : ∀ n, 𝒞.IsStep (f.1 n)) :
    Tendsto (fun n => stepSum (ν n) (f.1 n)) (hyperfilter ℕ) (𝓝 (integ ν (𝒞.toCoeff f))) := by
  choose m t using exists_limit h
  have lin (a b : ℂ) (x y) : m (a • x + b • y) = a * m x + b * m y := by
    obtain ⟨f, s, rfl⟩ := exists_steps x
    obtain ⟨g, s', rfl⟩ := exists_steps y
    exact tendsto_nhds_unique (t _ (a • f + b • g) (fun n => (s n).comp₂ (s' n) (a * · + b * ·)) (by simp))
      ((((t _ f s rfl).const_mul a).add ((t _ g s' rfl).const_mul b)).congr fun n => ((h.isCharge n).stepSum_linear (s n) (s' n) a b).symm)
  unfold integ
  exact Classical.epsilon_spec (p := fun m : 𝒞.Coeff →ₗ[ℂ] ℂ => ∀ f : 𝒞.seqs, (∀ n, 𝒞.IsStep (f.1 n)) →
    Tendsto (fun n => stepSum (ν n) (f.1 n)) (hyperfilter ℕ) (𝓝 (m (𝒞.toCoeff f))))
    ⟨⟨⟨m, by simpa using lin 1 1⟩, fun a x => by simpa using lin a 0 x 0⟩, fun f s => t _ f s rfl⟩ f s

include h' in
theorem integ_add : integ (ν + ν') = integ ν + integ ν' := LinearMap.ext fun x => by
  obtain ⟨f, s, rfl⟩ := exists_steps x
  refine tendsto_nhds_unique ((h.add h').tendsto f s) (((h.tendsto f s).add (h'.tendsto f s)).congr fun n => ?_)
  rw [((h.add h').isCharge n).stepSum_eq (s n), (h.isCharge n).stepSum_eq (s n), (h'.isCharge n).stepSum_eq (s n)]
  simp [add_mul, Finset.sum_add_distrib]

theorem integ_smul (a : ℝ) : integ (a • ν) = (a : ℂ) • integ ν := LinearMap.ext fun x => by
  obtain ⟨f, s, rfl⟩ := exists_steps x
  refine tendsto_nhds_unique ((h.smul a).tendsto f s) (((h.tendsto f s).const_mul (a : ℂ)).congr fun n => ?_)
  simp [(s n).stepSum_eq, mul_finsum, mul_assoc]

include h' in
theorem integ_rep {γ : Γ} (e : ∀ n c, ν n (γ • c) = ν' n c) (x) : integ ν (𝒞.rep Γ γ x) = integ ν' x := by
  obtain ⟨f, s, rfl⟩ := exists_steps x
  have s' (n) : 𝒞.IsStep ((comapSeq _ (preimage_smul_mem (𝒞 := 𝒞) γ⁻¹) f).1 n) :=
    ⟨(s n).finite.subset (Set.range_comp_subset_range _ (f.1 n)), fun t => preimage_smul_mem γ⁻¹ _ ((s n).mem t)⟩
  refine tendsto_nhds_unique (h.tendsto _ s') ((h'.tendsto f s).congr fun n => ?_)
  have c (t) : (s' n).colour t = γ • (s n).colour t := Subtype.ext (Set.preimage_smul_inv γ (f.1 n ⁻¹' t))
  exact .trans (by simp only [(s n).stepSum_eq, c, e]) ((s' n).stepSum_eq _).symm

end IsBoundedChargeSeq

@[simp] theorem integ_zero : integ (0 : ℕ → 𝒞 → ℝ) = 0 := by simpa using IsBoundedChargeSeq.zero.integ_smul (𝒞 := 𝒞) 0

theorem exists_integ_le (x : 𝒞.Coeff) : ∃ K, ∀ (ν : ℕ → 𝒞 → ℝ) b, (∀ n, IsCharge (ν n)) → (∀ n c, |ν n c| ≤ b) → ‖integ ν x‖ ≤ K * b := by
  obtain ⟨f, s, rfl⟩ := exists_steps x
  obtain ⟨r, hr⟩ := f.2.2
  exact ⟨2 * r, fun ν b h l => le_of_tendsto' (IsBoundedChargeSeq.tendsto ⟨h, b, l⟩ f s).norm fun n => ((h n).norm_stepSum_le (s n) (l n) (hr n)).trans_eq (by ring)⟩

theorem isCharges_mass : IsBoundedChargeSeq fun _ => 𝒞.mass :=
  ⟨fun _ _ d h => MeasureTheory.measureReal_union (disjoint_iff.2 (congrArg Subtype.val h.eq_bot)) (𝒞.measurable _ d.2), 1,
    fun _ _ => (abs_of_nonneg MeasureTheory.measureReal_nonneg).trans_le MeasureTheory.measureReal_le_one⟩

theorem integ_mass : integ (fun _ => 𝒞.mass) = 𝒞.mean := LinearMap.ext fun x => by
  obtain ⟨f, s, rfl⟩ := exists_steps x
  refine tendsto_nhds_unique (isCharges_mass.tendsto f s) ((tendsto_mean f).congr fun n => ?_)
  rw [(isCharges_mass.isCharge n).stepSum_eq (s n), (s n).integral_eq (s := (s n).finite.toFinset) (by simp)]
  rfl

end RamanujanBound.Colours
