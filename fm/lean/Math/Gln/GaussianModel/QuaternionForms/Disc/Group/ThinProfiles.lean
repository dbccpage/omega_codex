import Gln.GaussianModel.QuaternionForms.Disc.Group.Convolution

noncomputable section
namespace QuaternionForms
open Set Function Filter Topology MeasureTheory
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false

variable {D D' : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D'] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {σ τ : D} {a b c ℓ ε : ℝ} {K U V : Set D} {μ ν : Measure D} {A B B' C C' P P' Q Q' : Profile D}

namespace Profile

theorem thin_ne_zero (σ : D) : ∀ᶠ β in thin σ, β ≠ 0 := mem_inf_of_right (mem_principal_self _)

theorem thin_subset (h : V ∈ 𝓝 σ) : ∀ᶠ β : Profile D in thin σ, tsupport β ⊆ V :=
  mem_inf_of_left (mem_inf_of_left (preimage_mem_comap (eventually_smallSets_subset.2 h)))

theorem thin_lt (σ : D) (h : 0 < ε) : ∀ᶠ β : Profile D in thin σ, ∀ τ, β τ < ε :=
  mem_inf_of_left (mem_inf_of_right (((eventually_smallSets_subset.2 (Iio_mem_nhds h)).comap _).mono fun _ => range_subset_iff.1))

theorem tendsto_thin {ι : Type*} {l : Filter ι} {F : ι → Profile D} (n : ∀ᶠ i in l, F i ≠ 0) (s : ∀ V ∈ 𝓝 σ, ∀ᶠ i in l, tsupport (F i) ⊆ V)
    (h : ∀ ε > 0, ∀ᶠ i in l, ∀ τ, F i τ < ε) : Tendsto F l (thin σ) := by
  simp only [thin, tendsto_inf, tendsto_comap_iff, tendsto_smallSets_iff, tendsto_principal]
  refine ⟨⟨s, fun t m => ?_⟩, n⟩
  obtain ⟨ε, p, k⟩ := Metric.mem_nhds_iff.1 m
  exact (h ε p).mono fun i h => range_subset_iff.2 fun τ => k (by simpa [abs_of_nonneg] using h τ)

theorem hasBasis_thin (σ : D) : (thin σ).HasBasis (fun p : Set D × ℝ => p.1 ∈ 𝓝 σ ∧ 0 < p.2)
    fun p => {β : Profile D | β ≠ 0 ∧ tsupport β ⊆ p.1 ∧ ∀ τ, β τ < p.2} := by
  have b := hasBasis_biInf_principal' (p := fun p : Set D × ℝ => p.1 ∈ 𝓝 σ ∧ 0 < p.2)
    (s := fun p => {β : Profile D | β ≠ 0 ∧ tsupport β ⊆ p.1 ∧ ∀ τ, β τ < p.2})
    (fun p a q b => ⟨(p.1 ∩ q.1, min p.2 q.2), by simp [a, b], by simp +contextual⟩) ⟨(univ, 1), by simp⟩
  convert b
  exact (b.ge_iff.2 fun p h => (thin_ne_zero σ).and ((thin_subset h.1).and (thin_lt σ h.2))).antisymm <| tendsto_thin (F := id)
    (b.eventually_iff.2 ⟨(univ, 1), by simp, fun _ k => k.1⟩) (fun V v => b.eventually_iff.2 ⟨(V, 1), by simpa, fun _ k => k.2.1⟩)
    fun ε p => b.eventually_iff.2 ⟨(univ, ε), by simpa, fun _ k => k.2.2⟩

instance thin_isCountablyGenerated (σ : D) : (thin σ).IsCountablyGenerated := by
  have {X : Type} (l : Filter X) [l.IsCountablyGenerated] : l.smallSets.IsCountablyGenerated :=
    let ⟨_, b⟩ := l.exists_antitone_basis; b.1.smallSets.isCountablyGenerated
  unfold thin; infer_instance

theorem thin_inside (h : 0 < P σ) : ∀ᶠ β in thin σ, β ⋐ P := by
  obtain ⟨ε, p, l⟩ := exists_between h
  filter_upwards [thin_lt σ p, thin_subset ((P.continuous.tendsto σ).eventually_const_lt l)] with β a s τ m using (a τ).trans (s m)

theorem eventually_thin {p : Profile D → Prop} : (∀ᶠ β in thin σ, p β) ↔ ∃ P : Profile D, 0 < P σ ∧ ∀ β ≠ 0, β ≤ P → p β := by
  refine ⟨fun h => ?_, fun ⟨P, h, k⟩ => ((thin_ne_zero σ).and (thin_inside h)).mono fun β h => k β h.1 h.2.le⟩
  obtain ⟨⟨V, ε⟩, ⟨v, e⟩, h⟩ := (hasBasis_thin σ).eventually_iff.1 h
  obtain ⟨δ, d, e⟩ := exists_between (show 0 < ε from e)
  obtain ⟨P, a, s, l⟩ := exists_bump isCompact_singleton isOpen_interior (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 v))
  exact ⟨δ • P, by simpa [a σ rfl], fun β n k => h ⟨n, fun τ m => interior_subset (s (tsupport_smul_subset (tsupport_mono k m))),
    fun τ => ((k τ).trans (by simpa [d, d.le] using l τ)).trans_lt e⟩⟩

theorem frequently_thin_pos (σ : D) : ∃ᶠ β : Profile D in thin σ, 0 < β σ := fun h =>
  let ⟨P, p, k⟩ := eventually_thin.1 h
  k P (ne_zero_iff.2 ⟨σ, p⟩) le_rfl p

instance thin_neBot (σ : D) : (thin σ).NeBot := ⟨fun h => by simpa [h] using frequently_thin_pos σ⟩

theorem thin_room {p : Profile D → Prop} (h : ∀ᶠ β in thin σ, p β) : ∀ᶠ β in thin σ, ∃ γ, β ⋐ γ ∧ 0 < γ σ ∧ ∀ α ≠ 0, α ≤ γ → p α :=
  let ⟨P, k⟩ := eventually_thin.1 h
  (thin_inside k.1).mono fun _ i => ⟨P, i, k⟩

theorem tendsto_mass_thin (σ : D) : Tendsto mass (thin σ) (𝓝[>] 0) := (nhdsGT_basis 0).tendsto_right_iff.2 fun ε e => by
  obtain ⟨P, p⟩ := (frequently_thin_pos σ).exists
  obtain ⟨c, d, l⟩ := exists_pos_mul_lt e P.mass
  exact eventually_thin.2 ⟨c • P, by simp [p, d], fun β n k => ⟨mass_pos.2 n, (mass_mono k).trans_lt (by simpa [d.le, mul_comm] using l)⟩⟩

theorem tendsto_thin_of {F G : Profile D → Profile D} (m : Monotone F) (z : ∀ P, P ≠ 0 → F P ≠ 0) (e : ∀ P, F (G P) = P)
    (p : ∀ P : Profile D, 0 < P τ → 0 < G P σ) : Tendsto F (thin σ) (thin τ) := fun s h =>
  let ⟨P, a, k⟩ := (eventually_thin (p := (· ∈ s))).1 h
  eventually_thin.2 ⟨G P, p P a, fun β n l => k _ (z β n) ((m l).trans_eq (e P))⟩

theorem tendsto_adj_thin (σ : D) : Tendsto adj (thin σ) (thin σ⁻¹) := tendsto_thin_of (G := adj) (fun _ _ => adj_mono) (by simp) (by simp) (by simp)
theorem tendsto_adj_thin_one : Tendsto adj (thin (1 : D)) (thin 1) := by simpa using tendsto_adj_thin (1 : D)

theorem tendsto_shift_thin (σ τ : D) : Tendsto (shift · τ) (thin σ) (thin (σ * τ)) :=
  tendsto_thin_of (G := (shift · τ⁻¹)) (fun _ _ h => shift_mono h τ) (by simp) (by simp) (by simp)

theorem tendsto_sharp_thin (σ τ : D) : Tendsto (sharp · τ) (thin σ) (thin (τ⁻¹ * σ)) :=
  tendsto_thin_of (G := (sharp · τ⁻¹)) (fun _ _ h => sharp_mono h τ) (by simp) (by simp) (by simp)

theorem tendsto_smul_thin (σ : D) (h : 0 < c) : Tendsto (c • ·) (thin σ) (thin σ) :=
  tendsto_thin_of (G := (c⁻¹ • ·)) (fun _ _ => smul_mono le_rfl) (fun _ => Profile.smul_ne_zero h) (by simp [Profile.smul_smul h.le, h.ne']) (by simp [h])

theorem Inside.thin_sharp (h : P ⋐ Q.sharp σ) : ∀ᶠ β in thin σ, FitsInside β P Q := by
  have e : ∀ᶠ p : ℝ × D in 𝓝 (0, σ), ∀ τ ∈ tsupport P, p.1 + P τ / expo p.2 < Q (p.2 * τ) :=
    P.isCompact_tsupport.eventually_forall_of_forall_eventually fun τ m =>
      ContinuousAt.eventually_lt (by fun_prop (disch := simp)) (by fun_prop) (by simpa [div_lt_iff₀'] using h τ m)
  obtain ⟨ε, p, e⟩ := e.curry_nhds.exists_gt
  filter_upwards [thin_lt σ p, thin_subset e] with β l s ρ m τ n using lt_trans (by simpa using l ρ) (s m τ n)

theorem Inside.thin_left (h : P ⋐ Q) : ∀ᶠ β in thin 1, FitsInside β P Q := Inside.thin_sharp (by simpa)

theorem Inside.thin_shift (h : P ⋐ Q) (σ : D) : ∀ᶠ β in thin σ, FitsInside P β (Q.shift σ) :=
  ((tendsto_adj_thin σ).eventually (Inside.thin_sharp (P := P.adj) (Q := Q.adj.sharp σ) (by simpa using h.adj))).mono fun _ k => by simpa using k.adj

theorem Inside.thin_right (h : P ⋐ Q) : ∀ᶠ β in thin 1, FitsInside P β Q := by simpa using h.thin_shift 1

theorem thin_fitsInside (h : 0 < P (σ * τ)) : ∀ᶠ p in thin σ ×ˢ thin τ, FitsInside p.1 p.2 P := by
  obtain ⟨C, c, i⟩ := ((frequently_thin_pos τ).and_eventually (thin_inside (P := P.sharp σ) (by simpa))).exists
  obtain ⟨B, b, f⟩ := ((frequently_thin_pos σ).and_eventually i.thin_sharp).exists
  exact ((thin_inside b).prod_mk (thin_inside c)).mono fun _ k => f.mono k.1.le k.2.le le_rfl

theorem tendsto_integral_thin [CompleteSpace E] {f : D → E} (h : V ∈ 𝓝 σ) (c : ContinuousOn f V) :
    Tendsto (fun β : Profile D => β.mass⁻¹ • ∫ τ, f τ ∂β.measure) (thin σ) (𝓝 (f σ)) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_
  filter_upwards [thin_ne_zero σ, thin_subset h, thin_subset (c.continuousAt h (Metric.closedBall_mem_nhds _ p))] with β n s t
  have : NeZero β.measure := ⟨by simpa using measure_injective.ne n⟩
  simpa only [average_eq, measure_real_univ] using (convex_closedBall (f σ) ε).average_mem Metric.isClosed_closedBall
    (β.ae_pos.mono fun _ m => t (mem_tsupport m)) (β.integrable_measure (c.mono s))

theorem tendsto_mass_adj_thin (σ : D) : Tendsto (fun β : Profile D => β.adj.mass / β.mass) (thin σ) (𝓝 (expo σ)) := by
  simpa [mass_adj, integral_measure, div_eq_inv_mul, mul_comm] using tendsto_integral_thin (σ := σ) univ_mem continuous_expMap₂.continuousOn

theorem tendsto_mean {F : D → Profile D} {G : Profile D → Profile D} (c : Continuous F) (h : ∀ β ρ, G β ρ = ∫ τ, F τ ρ ∂β.measure) (σ : D) :
    Tendsto (fun β : Profile D => β.mass⁻¹ • G β) (thin σ) (𝓝 (F σ)) := fun s m => by
  obtain ⟨A, B, a, b, k⟩ := exists_interval m
  refine ((thin_ne_zero σ).and (thin_subset ((c.tendsto σ).eventually (a.eventually_right.and b.eventually_left)))).mono fun β ⟨n, t⟩ => ?_
  have : NeZero β.measure := ⟨by simpa using measure_injective.ne n⟩
  have e (ρ : D) : (β.mass⁻¹ • G β) ρ ∈ Icc (A ρ) (B ρ) := by
    simpa [average_eq, h] using (convex_Icc (A ρ) (B ρ)).average_mem (f := (F · ρ)) isClosed_Icc
      (β.ae_pos.mono fun _ m => And.imp (·.le ρ) (·.le ρ) (t (mem_tsupport m))) (β.integrable_measure (by fun_prop))
  exact k _ (fun ρ => (e ρ).1) fun ρ => (e ρ).2

theorem tendsto_conv_thin (P : Profile D) (σ : D) : Tendsto (fun β : Profile D => β.mass⁻¹ • P.conv β) (thin σ) (𝓝 (P.shift σ)) :=
  tendsto_mean (by fun_prop) P.conv_eq σ

theorem tendsto_thin_adj_conv (P : Profile D) : Tendsto (fun β : Profile D => β.mass⁻¹ • β.adj.conv P) (thin 1) (𝓝 P) := by
  simpa using tendsto_mean (F := P.sharp) (by fun_prop) (adj_conv_eq · P) 1

theorem tendsto_thin_conv (P : Profile D) : Tendsto (fun β : Profile D => β.mass⁻¹ • β.conv P) (thin 1) (𝓝 P) := by
  have t := tendsto_smul (expPosition_pos 1) (tendsto_mass_adj_thin (1 : D)) (P.tendsto_thin_adj_conv.comp tendsto_adj_thin_one)
  rw [expPosition_one, Profile.one_smul] at t
  refine t.congr' ((thin_ne_zero 1).mono fun β n => ?_)
  simp only [comp_apply, adj_adj, Profile.smul_smul (div_nonneg (mass_nonneg _) (mass_nonneg _))]
  congr 1
  field [show β.adj.mass ≠ 0 by simpa]

theorem thin_induction (P : Profile D) {p : Profile D → Prop} (zero : p 0)
    (step : ∀ σ ∈ tsupport P, ∀ᶠ β in thin σ, ∀ A, A + β ≤ P → p A → p (A + β)) : p P := by
  let S := {Q : Profile D // ∀ β ≤ Q, ∀ A, A + β ≤ P → p A → p (A + β)}
  let o : S := ⟨0, by simp +contextual⟩
  have : Nonempty S := ⟨o⟩
  have add (Q R : S) : ∃ T : S, T.1 = Q.1 + R.1 := ⟨⟨_, fun β l A m h => by
    have e : A + β = A + β ⊓ Q.1 + (β - Q.1) := by ext; simp only [add_apply, inf_apply, sub_apply]; grind
    rw [e] at m ⊢
    exact R.2 _ (tsub_le_iff_left.2 l) _ m (Q.2 _ inf_le_right A (le_self_add.trans m) h)⟩, rfl⟩
  have mul (Q : S) (n : ℕ) : ∃ T : S, T.1 = n • Q.1 := n.rec ⟨o, rfl⟩ fun n ⟨T, e⟩ => by rw [succ_nsmul, ← e]; exact add T Q
  obtain ⟨Q, i⟩ := exists_inside_of_directed (P := P) (A := fun Q : S => Q.1) (fun Q R => (add Q R).imp fun T e => by simp [e]) fun σ m => by
    obtain ⟨Q, q, k⟩ := eventually_thin.1 (step σ m)
    obtain ⟨n, l⟩ := exists_lt_nsmul q (P σ)
    exact (mul ⟨Q, fun β l => (eq_or_ne β 0).elim (by simp +contextual) (k β · l)⟩ n).imp fun T e => by simpa [e, ← natCast_smul] using l
  simpa using Q.2 P i.le 0 (by simp) zero

theorem exists_sum_thin (P : Profile D) {p : D → Profile D → Prop} (h : ∀ σ ∈ tsupport P, ∀ᶠ β in thin σ, p σ β) :
    ∃ (n : ℕ) (σ : ℕ → D) (β : ℕ → Profile D), ∑ i ∈ .range n, β i = P ∧ ∀ i < n, σ i ∈ tsupport P ∧ p (σ i) (β i) := by
  refine P.thin_induction (p := fun A => ∃ (n : ℕ) (σ : ℕ → D) (β : ℕ → Profile D), ∑ i ∈ .range n, β i = A ∧ ∀ i < n, σ i ∈ tsupport P ∧ p (σ i) (β i))
    ⟨0, 1, 0, by simp⟩ fun τ m => (h τ m).mono fun γ k A _ ⟨n, σ, β, e, l⟩ => ?_
  exact ⟨n + 1, (·.casesOn τ σ), (·.casesOn γ β), by simp [Finset.sum_range_succ', e], Nat.forall_lt_succ_left.2 ⟨⟨m, k⟩, l⟩⟩

theorem haar_preimage_pos_Ico_eq_mul (p : 0 < pos τ) (k : ℤ) (n : ℕ) :
    haar D (pos ⁻¹' Ico (k * pos τ) ((k + n) * pos τ)) = n * haar D (pos ⁻¹' Ico 0 (pos τ)) := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [← Ico_union_Ico_eq_Ico (b := (k + n) * pos τ) (by simp [p]) (by simp [p]), preimage_union,
      measure_union (Ico_disjoint_Ico_same.preimage _) (measurable_pos measurableSet_Ico), h, Nat.cast_succ (R := ℝ≥0∞), add_one_mul]
    congr 1
    rw [← measure_preimage_mul _ (τ ^ (k + n))]
    congr 1; ext; simp [add_mul, add_assoc]

theorem exists_fitsInside_mass (h : ∀ σ ∈ tsupport B, c < expo σ) : ∃ A P, FitsInside B A P ∧ A ≠ 0 ∧ P ≠ 0 ∧ c * P.mass < A.mass := by
  obtain ⟨m, l, h⟩ := B.isCompact_tsupport.exists_forall_le' (a := max c 0) continuous_expMap₂.continuousOn (by simpa using h)
  have m0 := (le_max_right ..).trans_lt l
  obtain ⟨b, b0, b1⟩ := B.exists_bound
  obtain ⟨r, k⟩ := B.isCompact_tsupport.exists_bound_of_continuousOn continuous_pos.continuousOn
  obtain ⟨θ, t⟩ := exists_lt_pos (D := D) (max r 0)
  obtain ⟨t, p⟩ := max_lt_iff.1 t
  obtain ⟨v, v0, e⟩ : ∃ v > 0, haar D (pos ⁻¹' Ico 0 (pos θ)) = .ofReal v := by
    have f : haar D (pos ⁻¹' Ico 0 (pos θ)) ≠ ⊤ := measure_ne_top_of_subset (preimage_mono Ico_subset_Icc_self) (Scaled.isCompact_pos _ _).measure_ne_top
    refine ⟨_, ENNReal.toReal_pos (right_ne_zero_of_mul ((haar_preimage_pos_Ico_eq_mul p (-1) 2).symm.trans_ne ?_)) f, (ENNReal.ofReal_toReal f).symm⟩
    exact (Measure.measure_pos_of_mem_nhds (x := 1) _ (continuous_pos.continuousAt (Ico_mem_nhds (by simpa) (by norm_num [p])))).ne'
  have w : Tendsto (fun n : ℕ => max c 0 * ((m⁻¹ + (b + 1) * (n : ℝ)⁻¹) * (1 + 6 * (n : ℝ)⁻¹))) atTop (𝓝 (max c 0 * ((m⁻¹ + (b + 1) * 0) * (1 + 6 * 0)))) :=
    (Continuous.tendsto (f := fun x : ℝ => max c 0 * ((m⁻¹ + (b + 1) * x) * (1 + 6 * x))) (by fun_prop) 0).comp tendsto_inv_atTop_nhds_zero_nat
  obtain ⟨n, n0, w⟩ := ((tendsto_natCast_atTop_atTop.eventually_gt_atTop (0 : ℝ)).and
    (w.eventually_lt_const (u := 1) (by simpa [mul_inv_lt_iff₀ m0] using l))).exists
  have bump (i : ℤ) (j : ℕ) : ∃ A : Profile D, (∀ σ, pos σ ∈ Icc (i * pos θ) ((i + j) * pos θ) → A σ = 1) ∧
      tsupport A ⊆ pos ⁻¹' Ioo ((i - 1 : ℤ) * pos θ) (((i - 1 : ℤ) + (j + 2 : ℕ)) * pos θ) ∧ (∀ σ, A σ ≤ 1) ∧ j * v ≤ A.mass ∧ A.mass ≤ (j + 2 : ℕ) * v := by
    refine (exists_bump (Scaled.isCompact_pos _ _) (isOpen_Ioo.preimage continuous_pos) (preimage_mono (Icc_subset_Ioo ?_ ?_))).imp
      fun A ⟨a, s, l⟩ => ⟨a, s, l, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
    · have := measure_le_lintegral (K := pos ⁻¹' Ico _ _) (haar D) fun σ m => a σ (Ico_subset_Icc_self m)
      rwa [haar_preimage_pos_Ico_eq_mul p, e, lintegral_haar, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul' v0.le, ENNReal.ofReal_le_ofReal_iff A.mass_nonneg] at this
    · have := lintegral_le_measure (haar D) (s.trans (preimage_mono Ioo_subset_Ico_self)) l
      rwa [haar_preimage_pos_Ico_eq_mul p, e, lintegral_haar, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul' v0.le, ENNReal.ofReal_one, one_mul,
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  obtain ⟨A, -, s, a1, a2, -⟩ := bump 0 n
  obtain ⟨P, p1, -, -, p2, p3⟩ := bump (-2) (n + 4)
  have q : 0 < n / m + (b + 1) := by positivity
  refine ⟨(n : ℝ) • A, (n / m + (b + 1)) • P, fun σ x τ y => ?_, Profile.smul_ne_zero n0 (mass_pos.1 (lt_of_lt_of_le (by positivity) a2)),
    Profile.smul_ne_zero q (mass_pos.1 (lt_of_lt_of_le (by positivity) p2)), ?_⟩
  · obtain ⟨_, _⟩ := abs_le.1 (k σ x)
    obtain ⟨y, z⟩ := s (tsupport_smul_subset y)
    push_cast at y z
    rw [smul_apply_of_nonneg q.le, smul_apply_of_nonneg n0.le, p1 _ (by constructor <;> push_cast [pos_mul] <;> linarith)]
    linarith [b1 σ, div_le_div₀ n0.le (mul_le_of_le_one_right n0.le (a1 τ)) m0 (h σ x)]
  · rw [mass_smul, mass_smul, max_eq_left q.le, max_eq_left n0.le]
    calc _ ≤ max c 0 * ((n / m + (b + 1)) * ((n + 4 + 2 : ℕ) * v)) := by have := P.mass_nonneg; gcongr; simp
      _ = n * (n * v) * (max c 0 * ((m⁻¹ + (b + 1) * (n : ℝ)⁻¹) * (1 + 6 * (n : ℝ)⁻¹))) := by push_cast; field
      _ < n * (n * v) := mul_lt_of_lt_one_right (by positivity) w
      _ ≤ _ := by gcongr

end Profile
end QuaternionForms
