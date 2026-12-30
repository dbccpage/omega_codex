import Gln.GaussianModel.QuaternionForms.Position.Nahm.Defs

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

variable {D C : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {P : Profile D} {K N : Set ℝ} {ε d x y : ℝ} {σ τ : D}

theorem mem_tsupport_adj : σ ∈ tsupport P.adj ↔ σ⁻¹ ∈ tsupport P := by
  rw [tsupport, show support P.adj = (support P)⁻¹ by ext; simp, ← inv_closure]; rfl

theorem mem_tsupport_shift : σ ∈ tsupport (P.shift τ) ↔ σ * τ⁻¹ ∈ tsupport P :=
  (Set.ext_iff.1 ((Homeomorph.mulRight τ⁻¹).preimage_closure (support P)) σ).symm

theorem Off.adj (h : Off P (x - y)) : Off P.adj (y - x) := fun σ m e => h _ (mem_tsupport_adj.1 m) (by simp [e])
theorem Off.shift (h : Off P (x - (pos τ + y))) : Off (P.shift τ) (x - y) := fun σ m e => h _ (mem_tsupport_shift.1 m) (by simp [e]; ring)

theorem isOpen_off (P : Profile D) : IsOpen {d | Off P d} := by
  convert (P.compact.isCompact.image continuous_pos).isClosed.isOpen_compl; ext; simp [Off]

theorem isOpen_forall_compact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {K : Set Y} (k : IsCompact K) {p : X → Y → Prop}
    (o : IsOpen {z : X × Y | p z.1 z.2}) : IsOpen {x | ∀ y ∈ K, p x y} :=
  isOpen_iff_mem_nhds.2 fun _ h => k.eventually_forall_of_forall_eventually fun y m => o.mem_nhds (h y m)

def far (ε : ℝ) (P : Profile D) (K : Set ℝ) : Set ℝ := {y | ∀ x ∈ K, ∀ σ ∈ tsupport P, 0 < ε * (x - y - pos σ)}

theorem far_anti (h : K ⊆ N) : far ε P N ⊆ far ε P K := fun _ m _ k => m _ (h k)
theorem far_off (h : y ∈ far ε P K) (m : x ∈ K) : Off P (x - y) := fun σ s e => by simpa [e] using h x m σ s

theorem isOpen_far (k : IsCompact K) : IsOpen (far ε P K) :=
  isOpen_forall_compact k (isOpen_forall_compact P.compact (isOpen_lt continuous_const (by fun_prop)))

theorem far_adj (h : N ⊆ far ε P K) : K ⊆ far (-ε) P.adj N := fun x k y n σ m => by
  have := h n x k _ (mem_tsupport_adj.1 m); rw [pos_inv] at this; linarith

theorem ordConnected_far : (far ε P K).OrdConnected := ⟨fun a h b k y i x m σ s => by
  have := h x m σ s; have := k x m σ s; rcases le_total 0 ε with l | l <;> nlinarith [i.1, i.2]⟩

theorem sub_mem_far (h : y ∈ far ε P K) (p : 0 ≤ x) : y - ε * x ∈ far ε P K := fun z m σ s => by
  nlinarith [h z m σ s, mul_nonneg (mul_self_nonneg ε) p]

theorem eventually_far (e : ε * ε = 1) (k : IsCompact K) (P : Profile D) (y) : ∀ᶠ x in atTop, y - ε * x ∈ far ε P K := by
  obtain ⟨M, m⟩ := (k.prod P.compact).bddBelow_image (f := fun z => ε * (z.1 - y - pos z.2)) (by fun_prop)
  filter_upwards [eventually_gt_atTop (-M)] with x l z h σ s
  have : M ≤ ε * (z - y - pos σ) := m ⟨(z, σ), ⟨h, s⟩, rfl⟩
  linarith [congr($e * x)]

theorem exists_cutoff_eq {α : ℝ → ℝ} (s : ContDiff ℝ ∞ α) (h : N ∈ 𝓝 y) : ∃ χ, Cutoff χ ∧ tsupport χ ⊆ N ∧ χ =ᶠ[𝓝 y] α := by
  obtain ⟨ε, p, n⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h
  let b : ContDiffBump y := ⟨ε / 2, ε, by positivity, by linarith⟩
  exact ⟨_, Cutoff.mul ⟨b.contDiff, b.hasCompactSupport⟩ s, tsupport_mul_subset_left.trans (b.tsupport_eq ▸ n),
    b.eventuallyEq_one.mono (by simp +contextual)⟩

variable [TopologicalSpace C] [MeasurableSpace C] [Layered C] {φ : C → ℝ} {α : ℝ → ℝ} {b : C}

theorem Supp.compact (h : Supp K φ) (k : IsCompact K) : HasCompactSupport φ := .intro (isCompact_level k) h
theorem Supp.mono (h : Supp K φ) (s : K ⊆ N) : Supp N φ := fun a n => h a fun m => n (s m)
theorem supp_level_mul (α : ℝ → ℝ) (φ : C → ℝ) : Supp (tsupport α) fun a => α (level a) * φ a := fun a n => by simp [image_eq_zero_of_notMem_tsupport n]

variable [Cylinder D C]

theorem continuous_ker_mul (a : Continuous α) (c : Continuous φ) (k : IsClosed K) (s : Supp K φ) (o : ∀ x ∈ K, ∀ y ∈ tsupport α, Off P (x - y)) :
    Continuous fun z : C × C => α (level z.2) * (ker P z.1 z.2 * φ z.1) := by
  refine continuous_of_tsupport fun z m => ?_
  have : z ∈ (level ⁻¹' K) ×ˢ (level ⁻¹' tsupport α) := by
    refine closure_minimal (fun z n => ?_) ((k.preimage continuous_level).prod (isClosed_closure.preimage continuous_level)) m
    exact ⟨by_contra fun h => n (by simp [s _ h]), subset_closure (left_ne_zero_of_mul n)⟩
  exact .mul (by fun_prop) (.mul (Cylinder.continuousAt_ker (o _ this.1 _ this.2)) (by fun_prop))

theorem continuousOn_ker (o : ∀ x ∈ K, Off P (x - level b)) : ContinuousOn (ker P · b) (level ⁻¹' K) := fun _ m =>
  ((Cylinder.continuousAt_ker (o _ m)).comp (f := (·, b)) (by fun_prop)).continuousWithinAt

theorem Supp.U_eq (s : Supp K φ) : U P φ b = ∫ a in level ⁻¹' K, ker P a b * φ a ∂vol C :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun a n => by simp [s a n]).symm

theorem ker_bound (P : Profile D) : ∃ M d, ∀ a b : C, d ≤ |level a - level b| → Off P (level a - level b) → |ker P a b| ≤ M := by
  have h (P : Profile D) : ∃ M d, ∀ a b : C, d ≤ level a - level b → |ker P a b| ≤ M := by
    obtain ⟨d, h⟩ := Cylinder.origin (C := C) P one_pos
    refine ⟨1 + |∫ σ, P σ * expo σ ∂haar D|, max d 0, fun a b l => ?_⟩
    have := (abs_sub_abs_le_abs_sub ..).trans (h a b (le_of_max_le_left l))
    rw [abs_mul, Real.abs_exp] at this
    nlinarith [Real.one_le_exp (div_nonneg (le_of_max_le_right l) zero_le_two), abs_nonneg (ker P a b)]
  obtain ⟨M, d, k⟩ := h P
  obtain ⟨M', d', k'⟩ := h P.adj
  refine ⟨max M M', max d d', fun a b l o => (le_abs.1 l).elim (fun l => le_max_of_le_left (k a b (le_of_max_le_left l))) fun l => ?_⟩
  exact Cylinder.ker_adj o ▸ le_max_of_le_right (k' b a (by linarith [le_of_max_le_right l]))

theorem U_bound (e : ε * ε = 1) (c : Continuous φ) (k : IsCompact K) (s : Supp K φ) (P : Profile D) (y) :
    ∃ M, ∀ᶠ x in atTop, ∀ b, level b = y - ε * x → |U P φ b| ≤ M := by
  obtain ⟨M, d, h⟩ := ker_bound (C := C) P
  obtain ⟨r, l⟩ := k.isBounded.subset_closedBall y
  refine ⟨∫ a, M * ‖φ a‖ ∂vol C, ?_⟩
  filter_upwards [eventually_far e k P y, eventually_ge_atTop (d + r)] with x f g b z
  refine norm_integral_le_of_norm_le (f := fun a => ker P a b * φ a) ((c.integrable_of_hasCompactSupport (s.compact k)).norm.const_mul M) (.of_forall fun a => ?_)
  by_cases m : level a ∈ K
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_right (h a b ?_ (far_off (z ▸ f) m)) (norm_nonneg _)
    have := abs_le.1 (mem_closedBall_iff_norm.1 (l m))
    rcases mul_self_eq_one_iff.1 e with rfl | rfl
    exacts [le_abs.2 (.inl (by linarith [this.1])), le_abs.2 (.inr (by linarith [this.2]))]
  · simp [s a m]

end QuaternionForms.Position
