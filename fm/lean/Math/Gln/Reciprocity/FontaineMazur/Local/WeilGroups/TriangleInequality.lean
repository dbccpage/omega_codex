import Gln.Reciprocity.FontaineMazur.Local.Defs

noncomputable section

open MeasureTheory Set Real Filter Topology Metric
open scoped Pointwise

namespace FontaineMazurTheory.Local

variable {K : Type} [Group K] [TowerGroup K] {κ : Measure (Pt K)} {A B C O : Set (Pt K)} {f D E : Pt K → ℝ}
  {φ : Pt K}

structure IsAway (C : Set (Pt K)) : Prop where
  isCompact : IsCompact C
  one_notMem : 1 ∉ C

theorem IsAway.measurableSet (h : IsAway C) : MeasurableSet C := h.isCompact.measurableSet

theorem IsAway.inter (h : IsAway C) (closed : IsClosed B) : IsAway (C ∩ B) :=
  ⟨h.isCompact.inter_right closed, fun m => h.one_notMem m.1⟩

theorem isAway_empty : IsAway (∅ : Set (Pt K)) := ⟨isCompact_empty, notMem_empty _⟩

theorem isAway_preimage {s : Set ℝ} (h : IsCompact s) (zero : 0 ∉ s) : IsAway (Pt.u ⁻¹' s : Set (Pt K)) := by
  refine ⟨?_, zero⟩
  convert (TowerGroup.isometryProd (K := K)).toHomeomorph.isCompact_preimage.2 (h.prod isCompact_univ)
  ext x
  exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩

theorem exists_isAway_nhds (ne : φ ≠ 1) (hO : O ∈ 𝓝 φ) : ∃ C ∈ 𝓝 φ, C ⊆ O ∧ IsAway C := by
  obtain ⟨C, mem, le, compact⟩ := local_compact_nhds (inter_mem hO (isOpen_ne.mem_nhds ne))
  exact ⟨C, mem, fun _ h => (le h).1, compact, fun h => (le h).2 rfl⟩

namespace Groups

def lipschitzCutoff (m : ℕ) (C : Set (Pt K)) (f : Pt K → ℝ) (x : Pt K) : ℝ :=
  thickenedIndicator (Nat.one_div_pos_of_nat (n := m)) C x * f x

variable {m : ℕ}

theorem lipschitzCutoff_of_mem (h : φ ∈ C) : lipschitzCutoff m C f φ = f φ := by
  rw [lipschitzCutoff, thickenedIndicator_one _ _ h, NNReal.coe_one, one_mul]

theorem lipschitzCutoff_nonneg (h : 0 ≤ f) : 0 ≤ lipschitzCutoff m C f := fun x => mul_nonneg (NNReal.coe_nonneg _) (h x)

theorem lipschitzCutoff_le (h : 0 ≤ f) (x : Pt K) : lipschitzCutoff m C f x ≤ f x :=
  mul_le_of_le_one_left (h x) (thickenedIndicator_le_one _ _ _)

theorem lipschitzCutoff_mono (h : 0 ≤ f) (le : B ⊆ C) : lipschitzCutoff m B f ≤ lipschitzCutoff m C f := fun x =>
  mul_le_mul_of_nonneg_right (thickenedIndicator_subset _ le x) (h x)

theorem tsupport_lipschitzCutoff : tsupport (lipschitzCutoff m C f) ⊆ cthickening (1 / (m + 1)) C := by
  refine (closure_mono fun x hx => ?_).trans (closure_thickening_subset_cthickening _ _)
  by_contra h
  exact hx (by rw [lipschitzCutoff, thickenedIndicator_zero _ _ h, NNReal.coe_zero, zero_mul])

@[simp] theorem lipschitzCutoff_empty : lipschitzCutoff m ∅ f = 0 :=
  tsupport_eq_empty_iff.1 (subset_empty_iff.1 (tsupport_lipschitzCutoff.trans (by simp)))

theorem continuous_lipschitzCutoff (h : Continuous f) : Continuous (lipschitzCutoff m C f) :=
  (NNReal.continuous_coe.comp (BoundedContinuousFunction.continuous _)).mul h

theorem eventually_tsupport_lipschitzCutoff (hC : IsCompact C) (hO : IsOpen O) (le : C ⊆ O) :
    ∀ᶠ m in atTop, ∀ f, tsupport (lipschitzCutoff m C f) ⊆ O := by
  obtain ⟨δ, pos, sub⟩ := hC.exists_cthickening_subset_open hO le
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds pos)] with m hm f
  exact tsupport_lipschitzCutoff.trans ((cthickening_mono hm _).trans sub)

theorem eventually_isOff_lipschitzCutoff (hC : IsAway C) :
    ∀ᶠ m in atTop, ∀ {f}, Continuous f → 0 ≤ f → IsOff (lipschitzCutoff m C f) := by
  filter_upwards [eventually_tsupport_lipschitzCutoff hC.isCompact isOpen_compl_singleton
    (subset_compl_singleton_iff.2 hC.one_notMem)] with m hm f hf nonneg
  exact ⟨lipschitzCutoff_nonneg nonneg, continuous_lipschitzCutoff hf,
    hC.isCompact.cthickening.of_isClosed_subset (isClosed_tsupport _) tsupport_lipschitzCutoff, fun h => hm f h rfl⟩

theorem eventually_swallows (hC : IsCompact C) (hB : IsCompact B) (cE : Continuous E) (cf : Continuous f)
    (cD : Continuous D) (f0 : 0 ≤ f) (D0 : 0 ≤ D) (lt : ∀ φ ∈ C, ∀ x ∈ B, D x + f φ / x.freq < E (φ * x)) :
    ∀ᶠ m in atTop, Swallows E (lipschitzCutoff m C f) (lipschitzCutoff m B D) := by
  have : IsOpen {p : Pt K × Pt K | D p.2 + f p.1 / p.2.freq < E (p.1 * p.2)} :=
    isOpen_lt ((cD.comp continuous_snd).add ((cf.comp continuous_fst).div
      (TowerGroup.continuous_frequency₂.comp continuous_snd) fun p => p.2.frequency_pos₂.ne')) (cE.comp continuous_mul)
  obtain ⟨U, V, oU, oV, hU, hV, sub⟩ := generalized_tube_lemma hC hB this fun p hp => lt _ hp.1 _ hp.2
  filter_upwards [eventually_tsupport_lipschitzCutoff hC oU hU, eventually_tsupport_lipschitzCutoff hB oV hV] with m h h' φ hφ x hx
  have := x.frequency_pos₂
  grw [lipschitzCutoff_le f0, lipschitzCutoff_le D0]
  exact sub (a := (φ, x)) ⟨h f hφ, h' D hx⟩

end Groups

open Groups

namespace IsLocalKernel

variable (h : IsLocalKernel κ)
include h

theorem ne_top_of_isAway (hC : IsAway C) : κ C ≠ ⊤ := (h.finite hC.1 hC.2).ne

theorem integrableOn_of_isAway {X : Type*} [NormedAddCommGroup X] {f : Pt K → X} (hC : IsAway C) (hf : Continuous f) :
    IntegrableOn f C κ :=
  hf.continuousOn.integrableOn_of_subset_isCompact hC.1 hC.measurableSet subset_rfl (h.ne_top_of_isAway hC)

theorem integrable_of_isOff (hf : IsOff f) : Integrable f κ :=
  (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).1
    (h.integrableOn_of_isAway ⟨hf.hasCompactSupport, hf.one_notMem⟩ hf.continuous)

theorem setIntegral_le_lipschitzCutoff {m : ℕ} (hC : IsAway C) (off : IsOff (lipschitzCutoff m C f)) :
    ∫ x in C, f x ∂κ ≤ ∫ x, lipschitzCutoff m C f x ∂κ := by
  rw [← setIntegral_congr_fun hC.measurableSet fun x hx => lipschitzCutoff_of_mem (m := m) (f := f) hx]
  exact setIntegral_le_integral (h.integrable_of_isOff off) (.of_forall off.nonneg)

theorem tendsto_integral_lipschitzCutoff (hC : IsAway C) (hf : Continuous f) (nonneg : 0 ≤ f) :
    Tendsto (fun m => ∫ x, lipschitzCutoff m C f x ∂κ) atTop (𝓝 (∫ x in C, f x ∂κ)) := by
  obtain ⟨n, off⟩ := (eventually_isOff_lipschitzCutoff hC).exists
  rw [← integral_indicator hC.measurableSet]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun _ => (continuous_lipschitzCutoff hf).aestronglyMeasurable) ?_ (h.integrable_of_isOff (off hf nonneg))
    (.of_forall fun x => ?_)
  · filter_upwards [eventually_ge_atTop n] with m le
    refine .of_forall fun x => ?_
    rw [norm_of_nonneg (lipschitzCutoff_nonneg nonneg x)]
    exact mul_le_mul_of_nonneg_right (thickenedIndicator_mono _ _ (Nat.one_div_le_one_div le) _ x) (nonneg x)
  · by_cases mem : x ∈ C
    · simp [lipschitzCutoff_of_mem mem, mem]
    · refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [eventually_tsupport_lipschitzCutoff hC.1 isOpen_compl_singleton (subset_compl_singleton_iff.2 mem)] with m hm
      rw [indicator_of_notMem mem, image_eq_zero_of_notMem_tsupport fun k => hm f k rfl]

theorem setIntegral_triangle (n : ℕ) {C B : ℕ → Set (Pt K)} (hA : IsAway A) (hC : ∀ i, IsAway (C i))
    (hB : ∀ i, IsAway (B i)) (anti : Antitone C) (mono : Monotone B) (last : C (n + 1) = ∅) (first : B 0 = ∅)
    (cE : Continuous E) (cf : Continuous f) (cD : Continuous D) (E0 : 0 ≤ E) (f0 : 0 ≤ f) (D0 : 0 ≤ D)
    (le : ∀ i, ∀ φ ∈ C i, ∀ x ∈ B i, φ * x ∈ A ∧ D x + f φ / x.freq ≤ E (φ * x)) :
    ∃ i ≤ n, ∫ x in B i, D x ∂κ + ∫ x in C (i + 1), f x ∂κ ≤ ∫ x in A, E x ∂κ := by
  by_contra! lt
  have room : ∀ᶠ y in 𝓝 (∫ x in A, E x ∂κ), ∀ i ∈ Iic n, y < ∫ x in B i, D x ∂κ + ∫ x in C (i + 1), f x ∂κ :=
    (finite_Iic n).eventually_all.2 fun i hi => gt_mem_nhds (lt i hi)
  have raise : Tendsto (fun ε => ∫ x in A, E x + ε ∂κ) (𝓝 0) (𝓝 (∫ x in A, E x ∂κ)) := by
    simp only [integral_add (h.integrableOn_of_isAway hA cE) (h.integrableOn_of_isAway hA continuous_const),
      setIntegral_const]
    exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨ε, pos, room⟩ := (raise.eventually room.eventually_nhds).exists_gt
  have cE' : Continuous fun x => E x + ε := by fun_prop
  have E0' : 0 ≤ fun x => E x + ε := fun x => add_nonneg (E0 x) pos.le
  obtain ⟨k, room, off⟩ := (((h.tendsto_integral_lipschitzCutoff hA cE' E0').eventually room).and (eventually_isOff_lipschitzCutoff hA)).exists
  obtain ⟨m, hm⟩ := ((finite_Iic (n + 1)).eventually_all.2 fun i _ =>
    (eventually_isOff_lipschitzCutoff (hC i)).and <| (eventually_isOff_lipschitzCutoff (hB i)).and <|
      eventually_swallows (hC i).1 (hB i).1 (off cE' E0').continuous cf cD f0 D0 fun φ hφ x hx => by
        rw [lipschitzCutoff_of_mem (le i φ hφ x hx).1]
        linarith [(le i φ hφ x hx).2]).exists
  have each (i : ℕ) := hm (min i (n + 1)) (mem_Iic.2 (min_le_right ..))
  obtain ⟨i, hi, key⟩ := h.triangle n (f := fun i => lipschitzCutoff m (C (min i (n + 1))) f)
    (D := fun i => lipschitzCutoff m (B (min i (n + 1))) D) (off cE' E0') (fun i => (each i).1 cf f0)
    (fun i => (each i).2.1 cD D0) (fun _ _ le => lipschitzCutoff_mono f0 (anti (by omega)))
    (fun _ _ le => lipschitzCutoff_mono D0 (mono (by omega))) (by simp [last]) (by simp [first]) fun i => (each i).2.2
  grw [← h.setIntegral_le_lipschitzCutoff (hB _) ((each i).2.1 cD D0), ← h.setIntegral_le_lipschitzCutoff (hC _) ((each _).1 cf f0),
    min_eq_left (by omega), min_eq_left (by omega)] at key
  exact key.not_gt (room i hi)

theorem min_le_setIntegral {t : ℝ} (hA : IsAway A) (hC : IsAway C) (hB : IsAway B) (cE : Continuous E)
    (cD : Continuous D) (E0 : 0 ≤ E) (t0 : 0 ≤ t) (D0 : 0 ≤ D)
    (le : ∀ φ ∈ C, ∀ x ∈ B, φ * x ∈ A ∧ D x + t / x.freq ≤ E (φ * x)) :
    min (∫ x in B, D x ∂κ) (κ.real C * t) ≤ ∫ x in A, E x ∂κ := by
  obtain ⟨i, hi, key⟩ := h.setIntegral_triangle 1 (C := fun i => C ∩ {_x | i ≤ 1}) (B := fun i => B ∩ {_x | 1 ≤ i})
    (f := fun _ => t) hA (fun _ => hC.inter isClosed_const) (fun _ => hB.inter isClosed_const)
    (fun _ _ le _ m => ⟨m.1, le.trans m.2⟩) (fun _ _ le _ m => ⟨m.1, m.2.trans le⟩) (by simp) (by simp) cE
    continuous_const cD E0 (fun _ => t0) D0 fun _ φ hφ x hx => le φ hφ.1 x hx.1
  interval_cases i
  · exact min_le_of_right_le (by simpa using key)
  · exact min_le_of_left_le (by simpa using key)

theorem min_le_measure {ε R : ℝ} (hA : IsAway A) (hC : IsAway C) (hB : IsAway B) (pos : 0 ≤ ε)
    (far : ∀ x ∈ B, R ≤ x.u) (sub : ∀ φ ∈ C, ∀ x ∈ B, φ * x ∈ A) :
    min (κ.real B) (κ.real C * (ε * exp R)) ≤ κ.real A * (1 + ε) := by
  simpa only [setIntegral_const, smul_eq_mul, mul_one] using h.min_le_setIntegral (E := fun _ => 1 + ε) (D := fun _ => 1)
    (t := ε * exp R) hA hC hB continuous_const continuous_const (fun _ => by dsimp; positivity) (by positivity)
    (fun _ => zero_le_one) fun φ hφ x hx => ⟨sub φ hφ x hx, by
      grw [far x hx, Pt.freq, mul_div_cancel_right₀ _ (exp_pos _).ne']⟩

theorem real_pos_of_mem (mem : φ ∈ localSet κ) (hC : IsAway C) (near : C ∈ 𝓝 φ) : 0 < κ.real C :=
  ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).1
    (mem.resolve_left fun e => hC.2 (e ▸ mem_of_mem_nhds near)) _ near).ne' (h.ne_top_of_isAway hC)

omit h in
theorem _root_.FontaineMazurTheory.Local.mem_localSet_of_pos (pos : ∀ C ∈ 𝓝 φ, IsAway C → κ C ≠ 0) : φ ∈ localSet κ := by
  refine or_iff_not_imp_left.2 fun ne => (Measure.mem_support_iff_forall _).2 fun U hU => ?_
  obtain ⟨C, near, sub, away⟩ := exists_isAway_nhds ne hU
  exact (pos C near away).bot_lt.trans_le (measure_mono sub)

theorem mul_mem {ψ : Pt K} (hφ : φ ∈ localSet κ) (hψ : ψ ∈ localSet κ) : φ * ψ ∈ localSet κ := by
  obtain rfl | ne := eq_or_ne φ 1
  · simpa using hψ
  obtain rfl | ne' := eq_or_ne ψ 1
  · simpa using hφ
  refine mem_localSet_of_pos fun A near hA zero => ?_
  obtain ⟨U, hU, V, hV, sub⟩ := mem_nhds_prod_iff.1 (tendsto_mul near)
  obtain ⟨C, nC, sC, hC⟩ := exists_isAway_nhds ne hU
  obtain ⟨B, nB, sB, hB⟩ := exists_isAway_nhds ne' hV
  obtain ⟨R, hR⟩ := (hB.1.image TowerGroup.continuous_u).bddBelow
  have := h.min_le_measure hA hC hB zero_le_one (fun x hx => hR ⟨x, hx, rfl⟩)
    fun a ha b hb => sub (a := (a, b)) ⟨sC ha, sB hb⟩
  rw [show κ.real A = 0 by simp [Measure.real, zero], zero_mul] at this
  exact this.not_gt (lt_min (h.real_pos_of_mem hψ hB nB) (mul_pos (h.real_pos_of_mem hφ hC nC) (by positivity)))

theorem setIntegral_inv_le (hC : IsAway C) : ∫ x in C⁻¹, x.freq⁻¹ ∂κ ≤ κ.real C := by
  have lim := h.tendsto_integral_lipschitzCutoff hC (f := fun _ => 1) continuous_const fun _ => zero_le_one
  rw [setIntegral_const, smul_eq_mul, mul_one] at lim
  refine ge_of_tendsto lim ((eventually_isOff_lipschitzCutoff hC).mono fun m off => ?_)
  have off := off (f := fun _ => 1) continuous_const fun _ => zero_le_one
  have cont : Continuous (Cover.reflect (lipschitzCutoff m C fun _ => 1)) :=
    (TowerGroup.continuous_frequency₂.inv₀ fun x => x.frequency_pos₂.ne').mul (off.continuous.comp continuous_inv)
  have int : Integrable (Cover.reflect (lipschitzCutoff m C fun _ => 1)) κ :=
    (integrableOn_iff_integrable_of_support_subset (s := (tsupport (lipschitzCutoff m C fun _ => 1))⁻¹)
      fun x hx => subset_tsupport _ (right_ne_zero_of_mul hx)).1
      (h.integrableOn_of_isAway ⟨IsCompact.inv off.hasCompactSupport, by simpa using off.one_notMem⟩ cont)
  rw [← h.symm off]
  refine le_of_eq_of_le (setIntegral_congr_fun hC.1.inv.measurableSet fun x hx => ?_)
    (setIntegral_le_integral int (.of_forall fun x => mul_nonneg (inv_nonneg.2 x.frequency_pos₂.le) (off.nonneg _)))
  rw [Cover.reflect, lipschitzCutoff_of_mem (φ := x⁻¹) hx, mul_one]

theorem exp_mul_le_inv {R : ℝ} (hC : IsAway C) (le : ∀ x ∈ C, x.u ≤ R) : exp (-R) * κ.real C ≤ κ.real C⁻¹ := by
  grw [← h.setIntegral_inv_le (C := C⁻¹) ⟨hC.1.inv, by simpa using hC.2⟩, inv_inv]
  exact setIntegral_ge_of_const_le_real hC.measurableSet (h.ne_top_of_isAway hC)
    (fun x hx => by rw [Pt.freq, ← exp_neg]; gcongr; exact le x hx)
    (h.integrableOn_of_isAway hC (TowerGroup.continuous_frequency₂.inv₀ fun x => x.frequency_pos₂.ne'))

theorem inv_mem (hφ : φ ∈ localSet κ) : φ⁻¹ ∈ localSet κ := by
  refine mem_localSet_of_pos fun A near hA zero => ?_
  have hC : IsAway A⁻¹ := ⟨hA.1.inv, by simpa using hA.2⟩
  obtain ⟨R, hR⟩ := (hC.1.image TowerGroup.continuous_u).bddAbove
  have := h.exp_mul_le_inv hC fun x hx => hR ⟨x, hx, rfl⟩
  rw [inv_inv, show κ.real A = 0 by simp [Measure.real, zero]] at this
  exact this.not_gt (mul_pos (exp_pos _) (h.real_pos_of_mem hφ hC (tendsto_inv φ near)))

def group : Subgroup (Pt K) where
  carrier := localSet κ
  one_mem' := .inl rfl
  mul_mem' := h.mul_mem
  inv_mem' := h.inv_mem

@[simp] theorem mem_group : φ ∈ h.group ↔ φ ∈ localSet κ := .rfl

theorem pow_mem (hφ : φ ∈ localSet κ) (n : ℕ) : φ ^ n ∈ localSet κ := h.group.pow_mem hφ n

theorem zpow_mem (hφ : φ ∈ localSet κ) (n : ℤ) : φ ^ n ∈ localSet κ := h.group.zpow_mem hφ n

end IsLocalKernel

theorem isClosed_localSet (κ : Measure (Pt K)) : IsClosed (localSet κ) :=
  isClosed_singleton.union Measure.isClosed_support

theorem ae_mem_localSet (κ : Measure (Pt K)) : ∀ᵐ φ ∂κ, φ ∈ localSet κ :=
  mem_of_superset Measure.support_mem_ae (subset_insert _ _)

@[simp] theorem measure_inter_localSet (κ : Measure (Pt K)) (A : Set (Pt K)) : κ (A ∩ localSet κ) = κ A :=
  measure_inter_conull (ae_mem_localSet κ)

@[simp] theorem real_inter_localSet (κ : Measure (Pt K)) (A : Set (Pt K)) : κ.real (A ∩ localSet κ) = κ.real A :=
  congrArg ENNReal.toReal (measure_inter_localSet κ A)

theorem exists_mem_localSet (pos : κ A ≠ 0) : ∃ φ ∈ A, φ ∈ localSet κ :=
  nonempty_of_measure_ne_zero (μ := κ) (s := A ∩ localSet κ) (by simpa)

theorem mem_of_mem_localSet (closed : IsClosed A) (ae : ∀ᵐ φ ∂κ, φ ∈ A) (mem : φ ∈ localSet κ) (ne : φ ≠ 1) : φ ∈ A :=
  Measure.support_subset_of_isClosed closed ae (mem.resolve_left ne)

theorem IsLocalKernel.eventually_min_le (h : IsLocalKernel κ) (mem : φ ∈ localSet κ) (near : O ∈ 𝓝 φ) {ε : ℝ}
    (pos : 0 < ε) (M : ℝ) : ∀ᶠ R in atTop, ∀ {A B D E}, IsAway A → IsAway B → Continuous E → Continuous D →
      0 ≤ E → 0 ≤ D → (∀ x ∈ B, R ≤ x.u) → (∀ ψ ∈ O ∩ localSet κ, ∀ x ∈ B, ψ * x ∈ A ∧ D x + ε ≤ E (ψ * x)) →
      min (∫ x in B, D x ∂κ) M ≤ ∫ x in A, E x ∂κ := by
  obtain rfl | ne := eq_or_ne φ 1
  · refine .of_forall fun R A B D E hA hB cE cD E0 _ _ le => min_le_of_left_le ?_
    have le := le 1 ⟨mem_of_mem_nhds near, mem⟩
    simp only [one_mul] at le
    exact (setIntegral_mono_on (h.integrableOn_of_isAway hB cD) (h.integrableOn_of_isAway hB cE) hB.measurableSet
      fun x hx => by linarith [(le x hx).2]).trans (setIntegral_mono_set (h.integrableOn_of_isAway hA cE)
        (.of_forall E0) (.of_forall fun x hx => (le x hx).1))
  obtain ⟨C, nC, sC, hC⟩ := exists_isAway_nhds ne near
  filter_upwards [((tendsto_exp_atTop.const_mul_atTop pos).const_mul_atTop
    (h.real_pos_of_mem mem hC nC)).eventually_ge_atTop M] with R hR A B D E hA hB cE cD E0 D0 far le
  grw [hR, ← real_inter_localSet]
  refine h.min_le_setIntegral hA (hC.inter (isClosed_localSet κ)) hB cE cD E0 (by positivity) D0 fun ψ hψ x hx =>
    (le ψ ⟨sC hψ.1, hψ.2⟩ x hx).imp_right (le_trans ?_)
  grw [far x hx, Pt.freq, mul_div_cancel_right₀ _ (exp_pos _).ne']

theorem IsLocalKernel.eventually_min_le_measure (h : IsLocalKernel κ) (mem : φ ∈ localSet κ) (near : O ∈ 𝓝 φ) {c : ℝ}
    (one : 1 < c) (M : ℝ) : ∀ᶠ R in atTop, ∀ {A A' B}, IsAway A' → A ⊆ A' → IsAway B → (∀ x ∈ B, R ≤ x.u) →
      (∀ ψ ∈ O ∩ localSet κ, ∀ x ∈ B, ψ * x ∈ A) → min (κ.real B) M ≤ κ.real A * c := by
  obtain ⟨C, near, sC, hC⟩ := local_compact_nhds near
  filter_upwards [h.eventually_min_le mem near (sub_pos.2 one) M] with R hR A A' B hA sA hB far sub
  have le : (C ∩ localSet κ) * B ⊆ A := mul_subset_iff.2 fun ψ hψ => sub ψ ⟨sC hψ.1, hψ.2⟩
  grw [← measureReal_mono le (measure_ne_top_of_subset sA (h.ne_top_of_isAway hA))]
  simpa only [setIntegral_const, smul_eq_mul, mul_one] using hR (D := fun _ => 1) (E := fun _ => c)
    ⟨(hC.inter_right (isClosed_localSet κ)).mul hB.1, fun m => hA.2 (sA (le m))⟩ hB
    continuous_const continuous_const (fun _ => zero_le_one.trans one.le) (fun _ => zero_le_one) far
    fun ψ hψ x hx => ⟨mul_mem_mul hψ hx, by simp⟩

end FontaineMazurTheory.Local
