import Mathlib

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory Module
open scoped BoundedContinuousFunction RealInnerProductSpace

theorem integral_mem_submodule {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {V : Submodule ℝ E}
    (c : IsClosed (V : Set E)) {f : X → E} (h : ∀ x, f x ∈ V) (μ : Measure X) : ∫ x, f x ∂μ ∈ V := by
  have := c.completeSpace_coe
  have := V.subtypeₗᵢ.integral_comp_comm (μ := μ) fun x => ⟨f x, h x⟩
  exact (show ∫ x, f x ∂μ = _ from this) ▸ Subtype.prop _

variable {C : Type} [TopologicalSpace C] {κ : C → C → ℝ}

theorem exists_bounded_family [T2Space C] (c : Continuous (uncurry κ)) (s : HasCompactSupport (uncurry κ)) :
    ∃ v : C → C →ᵇ ℝ, Continuous v ∧ HasCompactSupport v ∧ ∀ a b, v b a = κ a b := by
  obtain ⟨M, m⟩ := c.bounded_above_of_compact_support s
  refine ⟨fun b => .ofNormedAddCommGroup (κ · b) (c.comp (.prodMk_left b)) M fun a => m (a, b), ?_,
    .intro (s.isCompact.image continuous_snd) fun b n => ?_, fun _ _ => rfl⟩
  · refine continuous_iff_continuousAt.2 fun b => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_
    obtain ⟨N, n, h⟩ := (s.isCompact.image continuous_fst).mem_uniformity_of_prod (f := fun b a => κ a b) (s := univ) (q := b)
      (c.comp continuous_swap).continuousOn trivial (Metric.dist_mem_uniformity p)
    filter_upwards [nhdsWithin_univ b ▸ n] with b' n
    refine (BoundedContinuousFunction.dist_le p.le).2 fun a => ?_
    by_cases k : a ∈ Prod.fst '' tsupport (uncurry κ)
    · exact le_of_lt (h b' n a k)
    · have this (b) : κ a b = 0 := image_eq_zero_of_notMem_tsupport (f := uncurry κ) (x := (a, b)) fun t => k ⟨_, t, rfl⟩
      change dist (κ a b') (κ a b) ≤ ε
      simp [this, p.le]
  · ext a; exact image_eq_zero_of_notMem_tsupport (f := uncurry κ) (x := (a, b)) fun t => n ⟨_, t, rfl⟩

variable [MeasurableSpace C]

def IsEigen (μ : Measure C) (κ : C → C → ℝ) (c : ℝ) (f : C → ℝ) : Prop :=
  Continuous f ∧ ∀ a, f a = c * ∫ b, κ a b * ∫ a', κ a' b * f a' ∂μ ∂μ

variable [T2Space C] [BorelSpace C]

theorem exists_gram {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : E →L[ℝ] H) {v : C → E} (c : Continuous v) (s : HasCompactSupport v) (μ : Measure C) [IsFiniteMeasure μ] :
    ∃ T : H →L[ℝ] E, IsCompactOperator T ∧ ∀ (Λ : E →L[ℝ] ℝ) h, Λ (T h) = ∫ b, Λ (v b) * ⟪ι (v b), h⟫ ∂μ := by
  let r (b) : H →L[ℝ] E := (innerSL ℝ (ι (v b))).smulRight (v b)
  have k : Continuous r := (ContinuousLinearMap.smulRightL ℝ H E).continuous₂.comp₂ ((innerSL ℝ).continuous.comp (ι.continuous.comp c)) c
  have int : Integrable r μ := k.integrable_of_hasCompactSupport (s.mono fun b n z => n (by simp [r, z]))
  refine ⟨∫ b, r b ∂μ, integral_mem_submodule (V := compactOperator (.id ℝ) H E) isClosed_setOfPred_isCompactOperator (f := r)
      (fun b => (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ (ι (v b)))).clm_comp (.toSpanSingleton ℝ (v b))) μ, fun Λ h => ?_⟩
  rw [ContinuousLinearMap.integral_apply int, ← Λ.integral_comp_comm (int.apply_continuousLinearMap h)]; simp [r, mul_comm]

theorem eigen_finite (μ : Measure C) [IsFiniteMeasure μ] (c : Continuous (uncurry κ)) (s : HasCompactSupport (uncurry κ)) :
    (∀ c, ∃ V : Submodule ℝ (C → ℝ), FiniteDimensional ℝ V ∧ ∀ f : C →ᵇ ℝ, IsEigen μ κ c f → ⇑f ∈ V) ∧
    ∀ g : C →ᵇ ℝ, (∀ c f, IsEigen μ κ c f → ∫ a, g a * f a ∂μ = 0) → ∫ b, (∫ a, κ a b * g a ∂μ) * ∫ a, κ a b * g a ∂μ ∂μ = 0 := by
  obtain ⟨v, c, s, e⟩ := exists_bounded_family c s
  let ι : (C →ᵇ ℝ) →L[ℝ] Lp ℝ 2 μ := BoundedContinuousFunction.toLp 2 μ ℝ
  have inn (f g : C →ᵇ ℝ) : ⟪ι f, ι g⟫ = ∫ a, f a * g a ∂μ := by simp [ι, BoundedContinuousFunction.inner_toLp, mul_comm]
  obtain ⟨T, com, ev⟩ := exists_gram ι c s μ
  have val (h a) : T h a = ∫ b, κ a b * ⟪ι (v b), h⟫ ∂μ := by simpa [e] using ev (BoundedContinuousFunction.evalCLM ℝ a) h
  have two (g h) : ⟪g, ι (T h)⟫ = ∫ b, ⟪ι (v b), g⟫ * ⟪ι (v b), h⟫ ∂μ := by simpa [real_inner_comm g] using ev (innerSL ℝ g ∘L ι) h
  have sym : (ι ∘L T).toLinearMap.IsSymmetric := fun g h => by rw [real_inner_comm]; simp [two, mul_comm]
  have com : IsCompactOperator (ι ∘L T) := com.clm_comp ι
  refine ⟨fun c => ?_, fun g h => ?_⟩
  · rcases eq_or_ne c 0 with rfl | n
    · exact ⟨⊥, inferInstance, fun f h => funext fun a => by simpa using h.2 a⟩
    have := ContinuousLinearMap.finite_dimensional_eigenspace com c⁻¹ (inv_ne_zero n)
    let L : Lp ℝ 2 μ →ₗ[ℝ] C → ℝ := .pi fun a => c • (BoundedContinuousFunction.evalCLM ℝ a ∘L T).toLinearMap
    refine ⟨(End.eigenspace (ι ∘L T).toLinearMap c⁻¹).map L, inferInstance, fun f h => ?_⟩
    have : T (ι f) = c⁻¹ • f := by ext a; simp [val, inn, e, h.2 a, n]
    exact ⟨ι f, by simp [this], by ext; simp [L, this, n]⟩
  have : ι (T (ι g)) ∈ (⨆ c, End.eigenspace (ι ∘L T).toLinearMap c)ᗮ := by
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro c f m
    have m : ι (T f) = c • f := by simpa using m
    refine (sym f (ι g)).symm.trans (show ⟪ι (T f), ι g⟫ = 0 from ?_)
    rcases eq_or_ne c 0 with rfl | n
    · simp [m]
    rw [real_inner_comm, inn]
    refine h c⁻¹ _ ⟨(T f).continuous, fun a => ?_⟩
    have := val (ι (T f)) a
    simp only [inn, e] at this
    rw [← this, m]; simp [n]
  rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot com sym, Submodule.mem_bot] at this
  simpa [this, inn, e] using (two (ι g) (ι g)).symm

theorem eigen (μ : Measure C) [IsFiniteMeasureOnCompacts μ] (c : Continuous (uncurry κ)) (s : HasCompactSupport (uncurry κ)) :
    (∀ c, ∃ V : Submodule ℝ (C → ℝ), FiniteDimensional ℝ V ∧ ∀ f, IsEigen μ κ c f → f ∈ V) ∧
    ∀ g, Continuous g → HasCompactSupport g → (∀ c f, IsEigen μ κ c f → ∫ a, g a * f a ∂μ = 0) →
      ∫ b, (∫ a, κ a b * g a ∂μ) * ∫ a, κ a b * g a ∂μ ∂μ = 0 := by
  obtain ⟨K, k, z⟩ : ∃ K, IsCompact K ∧ ∀ a b, a ∉ K ∨ b ∉ K → κ a b = 0 :=
    ⟨_, (s.isCompact.image continuous_fst).union (s.isCompact.image continuous_snd), fun a b h =>
      image_eq_zero_of_notMem_tsupport (f := uncurry κ) (x := (a, b)) fun t => h.elim (· (.inl ⟨_, t, rfl⟩)) (· (.inr ⟨_, t, rfl⟩))⟩
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 k.measure_ne_top
  have l (f : C → ℝ) (b) : ∫ a in K, κ a b * f a ∂μ = ∫ a, κ a b * f a ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun a n => by simp [z a b (.inl n)]
  have r (f : C → ℝ) (a) : ∫ b in K, κ a b * f b ∂μ = ∫ b, κ a b * f b ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun b n => by simp [z a b (.inr n)]
  have e (c f) : IsEigen (μ.restrict K) κ c f ↔ IsEigen μ κ c f := by simp only [IsEigen, l, r]
  have o {c f} (h : IsEigen μ κ c f) (a) (n : a ∉ K) : f a = 0 := by simp [h.2 a, z a _ (.inl n)]
  have bd {f : C → ℝ} (c : Continuous f) (s : HasCompactSupport f) : ∃ g : C →ᵇ ℝ, ⇑g = f := ⟨ofCompactSupport f c s, rfl⟩
  obtain ⟨fin, tot⟩ := eigen_finite (μ.restrict K) c s
  refine ⟨fun c => (fin c).imp fun V h => ⟨h.1, fun f i => ?_⟩, fun g c s h => ?_⟩
  · obtain ⟨f, rfl⟩ := bd i.1 (.intro k (o i)); exact h.2 f ((e ..).2 i)
  obtain ⟨g, rfl⟩ := bd c s
  have := tot g fun c f i => (setIntegral_eq_integral_of_forall_compl_eq_zero fun a n => by simp [o ((e ..).1 i) a n]).trans (h c f ((e ..).1 i))
  simp only [l] at this
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero fun b n => by simp [z _ b (.inr n)]] at this

end QuaternionForms.Position
