import Gln.Reciprocity.FontaineMazur.Automorphy.Spectral.Banach

noncomputable section

open Filter Topology MeasureTheory
open scoped ComplexConjugate BoundedContinuousFunction InnerProductSpace

namespace FontaineMazurTheory.Automorphy.Spectral

variable {H : Type} [TopologicalSpace H] {F F' : H → ℂ} {C C' M : ℝ}

structure Bounded (F : H → ℂ) : Prop where
  continuous : Continuous F
  bound : ∃ M, ∀ g, ‖F g‖ ≤ M

namespace Bounded

theorem comp {X : Type} [TopologicalSpace X] (h : Bounded F) {φ : X → H} (hφ : Continuous φ) : Bounded fun x => F (φ x) :=
  ⟨h.1.comp hφ, h.2.imp fun _ h _ => h _⟩

theorem const (c : ℂ) : Bounded fun _ : H => c := ⟨continuous_const, _, fun _ => le_rfl⟩

theorem mul (h : Bounded F) (h' : Bounded F') : Bounded fun g => F g * F' g :=
  ⟨h.1.mul h'.1, _, fun g => norm_mul_le_of_le (h.2.choose_spec g) (h'.2.choose_spec g)⟩

theorem sub (h : Bounded F) (h' : Bounded F') : Bounded fun g => F g - F' g :=
  ⟨h.1.sub h'.1, _, fun g => norm_sub_le_of_le (h.2.choose_spec g) (h'.2.choose_spec g)⟩

theorem star (h : Bounded F) : Bounded fun g => conj (F g) := ⟨h.1.star, by simpa using h.2⟩

theorem eq_zero (h : Bounded F) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1)
    (better : ∀ M, (∀ g, ‖F g‖ ≤ M) → ∀ g, ‖F g‖ ≤ θ * M) : F = 0 := by
  obtain ⟨M, hM⟩ := h.2
  have le (n : ℕ) : ∀ g, ‖F g‖ ≤ θ ^ n * M := by
    induction n with
    | zero => simpa
    | succ n ih => simpa only [pow_succ', mul_assoc] using better _ ih
  ext g
  simpa using ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const M) (le · g)

variable [MeasurableSpace H] [BorelSpace H] {Ω : Type} [MeasurableSpace Ω]

theorem integrable_comp (h : Bounded F) (μ : Measure Ω) [IsFiniteMeasure μ] {φ : Ω → H} (hφ : Measurable φ) :
    Integrable (fun x => F (φ x)) μ :=
  .of_bound (h.1.measurable.comp hφ).aestronglyMeasurable _ (.of_forall fun _ => h.2.choose_spec _)

theorem integrable (h : Bounded F) (μ : Measure H) [IsFiniteMeasure μ] : Integrable F μ :=
  h.integrable_comp μ measurable_id

theorem integral [FirstCountableTopology H] (h : Bounded F) (μ : Measure Ω) [IsFiniteMeasure μ] {φ : H → Ω → H}
    (meas : ∀ g, Measurable (φ g)) (cont : ∀ x, Continuous (φ · x)) : Bounded fun g => ∫ x, F (φ g x) ∂μ :=
  ⟨continuous_of_dominated (fun g => (h.integrable_comp μ (meas g)).1) (fun _ => .of_forall fun _ => h.2.choose_spec _)
    (integrable_const _) (.of_forall fun x => h.1.comp (cont x)),
    _, fun _ => norm_integral_le_of_norm_le_const (.of_forall fun _ => h.2.choose_spec _)⟩

end Bounded

variable [Group H] [MeasurableSpace H] {T T' : (H → ℂ) → H → ℂ}

structure IsConvolution (C : ℝ) (T : (H → ℂ) → H → ℂ) : Prop where
  continuous : ∀ {F}, Bounded F → Continuous (T F)
  bound : ∀ {F M}, (∀ g, ‖F g‖ ≤ M) → ∀ g, ‖T F g‖ ≤ C * M
  add : ∀ {F F'}, Bounded F → Bounded F' → T (F + F') = T F + T F'
  smul : ∀ (c : ℂ) F, T (c • F) = c • T F
  left : ∀ γ F g, T (fun y => F (γ * y)) g = T F (γ * g)
  integral : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {φ : Ω → H}, Measurable φ →
    ∀ {F}, Bounded F → T (fun y => ∫ x, F (φ x * y) ∂μ) = fun g => ∫ x, T F (φ x * g) ∂μ

def mean (σ : Measure H) (F : H → ℂ) (g : H) : ℂ := ∫ u, F (g * u) ∂σ

def IsCombination (S : Set H) (C : ℝ) (T : (H → ℂ) → H → ℂ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (w : ι → ℂ) (r : ι → H), (∀ i ∈ s, r i ∈ S) ∧ ∑ i ∈ s, ‖w i‖ ≤ C ∧
    T = fun F g => ∑ i ∈ s, w i * F (g * r i)

namespace IsConvolution

theorem bounded (h : IsConvolution C T) (hF : Bounded F) : Bounded (T F) := ⟨h.continuous hF, _, h.bound hF.2.choose_spec⟩

theorem nonneg (h : IsConvolution C T) : 0 ≤ C := by
  simpa using (norm_nonneg _).trans (h.bound (F := 1) (M := 1) (by simp) 1)

theorem invariant (h : IsConvolution C T) {γ : H} (hF : ∀ g, F (γ * g) = F g) (g : H) : T F (γ * g) = T F g := by
  simp only [← h.left, hF]

theorem comp (h : IsConvolution C T) (h' : IsConvolution C' T') : IsConvolution (C * C') fun F => T (T' F) where
  continuous hF := h.continuous (h'.bounded hF)
  bound hF := mul_assoc C C' _ ▸ h.bound (h'.bound hF)
  add hF hF' := by rw [h'.add hF hF', h.add (h'.bounded hF) (h'.bounded hF')]
  smul c F := by rw [h'.smul, h.smul]
  left γ F g := by rw [funext (h'.left γ F), h.left]
  integral μ _ _ hφ _ hF := by rw [h'.integral μ hφ hF, h.integral μ hφ (h'.bounded hF)]

end IsConvolution

variable [BorelSpace H]

theorem IsConvolution.norm_integral_le {ι : Type} {A : (H → ℂ) → H → ℂ} (hA : IsConvolution C A)
    (V : Submodule ℂ (H → ℂ)) (closed : IsClosed (V : Set (H → ℂ))) (ν : Measure H) [IsProbabilityMeasure ν]
    (mapsA : ∀ F ∈ V, Bounded F → A F ∈ V) (T : ι → (H → ℂ) → H → ℂ) (hT : ∀ i, ∃ C, IsConvolution C (T i))
    (maps : ∀ i, ∀ F ∈ V, Bounded F → T i F ∈ V) (comm : ∀ i j, ∀ F ∈ V, T i (T j F) = T j (T i F))
    (commA : ∀ i, ∀ F ∈ V, Bounded F → A (T i F) = T i (A F))
    (symm : ∀ F ∈ V, ∀ F' ∈ V, Bounded F → Bounded F' → ∫ g, F' g * conj (A F g) ∂ν = ∫ g, A F' g * conj (F g) ∂ν)
    {ε ρ : ℝ} (hε : 0 ≤ ε) (lt : ε < ρ) (s : Finset H)
    (small : ∀ F ∈ V, Continuous F → ∀ M, (∀ g, ‖F g‖ ≤ M) → ∀ g, ∃ y ∈ s, ‖A F g‖ ≤ ε * M + ‖A F y‖)
    (none : ∀ z : ℂ, ∀ F ∈ V, Bounded F → ρ ≤ ‖z‖ → A F = z • F → (∀ i, ∃ c : ℂ, T i F = c • F) → F = 0)
    (mem : F ∈ V) (cont : Continuous F) (le : ∀ g, ‖F g‖ ≤ 1) (cont' : Continuous F') (le' : ∀ g, ‖F' g‖ ≤ 1) :
    ‖∫ g, F' g * conj (A F g) ∂ν‖ ≤ ρ := by
  let E : Submodule ℂ (H →ᵇ ℂ) := V.comap (⟨⟨fun f => ⇑f, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : (H →ᵇ ℂ) →ₗ[ℂ] H → ℂ)
  have : CompleteSpace E := (closed.preimage BoundedContinuousFunction.continuous_coe).completeSpace_coe
  have bdd (f : E) : Bounded ⇑f.1 := ⟨f.1.continuous, _, f.1.norm_coe_le_norm⟩
  have ext {f f' : E} (h : ⇑f.1 = f'.1) : f = f' := Subtype.ext (DFunLike.coe_injective h)
  have lift {C} {T : (H → ℂ) → H → ℂ} (h : IsConvolution C T) (maps : ∀ F ∈ V, Bounded F → T F ∈ V) :
      ∃ L : E →L[ℂ] E, ∀ f, ⇑(L f).1 = T f.1 := by
    let L (f : E) : E := ⟨.ofNormedAddCommGroup _ (h.continuous (bdd f)) _ (h.bound f.1.norm_coe_le_norm), maps _ f.2 (bdd f)⟩
    exact ⟨LinearMap.mkContinuous ⟨⟨L, fun f f' => ext (h.add (bdd f) (bdd f'))⟩, fun c f => ext (h.smul c f.1)⟩ C
      fun f => BoundedContinuousFunction.norm_le_of_nonempty.2 (h.bound f.1.norm_coe_le_norm), fun _ => rfl⟩
  obtain ⟨A', eA⟩ := lift hA mapsA
  choose T' eT using fun i => lift (hT i).choose_spec (maps i)
  let P : E →L[ℂ] s → ℂ := .pi fun y => BoundedContinuousFunction.evalCLM ℂ y.1 ∘L E.subtypeL ∘L A'
  have powers := eventually_norm_pow_le (A := A') P (hε.trans_lt lt) lt
    (fun f => BoundedContinuousFunction.norm_le_of_nonempty.2 fun g => by
      obtain ⟨y, hy, h⟩ := small f.1 f.2 f.1.continuous _ f.1.norm_coe_le_norm g
      rw [← eA] at h
      exact h.trans (add_le_add le_rfl (norm_le_pi_norm (P f) ⟨y, hy⟩))) T'
    (fun i j f => ext (by simpa only [eT] using comm i j f.1 f.2))
    (fun i f => ext (by simpa only [eT, eA] using commA i f.1 f.2 (bdd f)))
    fun z f hz e eigen => ext <| none z f.1 f.2 (bdd f) hz (by rw [← eA, e]; rfl)
      fun i => (eigen i).imp fun c e => by rw [← eT, e]; rfl
  let J := BoundedContinuousFunction.toLp (E := ℂ) 2 ν ℂ
  have hJ (f) : ‖J f‖ ≤ ‖f‖ := by
    simpa [measureUnivNNReal] using J.le_of_opNorm_le (BoundedContinuousFunction.toLp_norm_le ν) f
  have inner (f f') : ⟪J f, J f'⟫_ℂ = ∫ g, f' g * conj (f g) ∂ν := BoundedContinuousFunction.inner_toLp ν f f'
  let f : E := ⟨.ofNormedAddCommGroup F cont 1 le, mem⟩
  have h := norm_le_of_powers (fun f : E => J f) (fun f => hJ f) (A := A')
    (fun f f' => by simpa only [inner, eA] using symm f.1 f.2 f'.1 f'.2 (bdd f) (bdd f')) (hε.trans lt.le) powers
    (x := f) (BoundedContinuousFunction.norm_le_of_nonempty.2 le)
  have h' := norm_inner_le_norm (𝕜 := ℂ) (J (A' f)) (J (.ofNormedAddCommGroup F' cont' 1 le'))
  rw [inner, eA] at h'
  exact h'.trans ((mul_le_of_le_one_right (norm_nonneg _)
    ((hJ _).trans (BoundedContinuousFunction.norm_le_of_nonempty.2 le'))).trans h)

variable [IsTopologicalGroup H] {S : Set H}

namespace IsCombination

omit [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] [IsTopologicalGroup H] in
theorem mono {S' : Set H} (h : IsCombination S C T) (sub : S ⊆ S') (le : C ≤ C') : IsCombination S' C' T :=
  let ⟨ι, s, w, r, mem, mass, e⟩ := h
  ⟨ι, s, w, r, fun i hi => sub (mem i hi), mass.trans le, e⟩

omit [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] [IsTopologicalGroup H] in
theorem norm_le (h : IsCombination S C T) {g : H} (hM : 0 ≤ M) (le : ∀ r ∈ S, ‖F (g * r)‖ ≤ M) : ‖T F g‖ ≤ C * M := by
  obtain ⟨ι, s, w, r, mem, mass, rfl⟩ := h
  grw [← mass, Finset.sum_mul]
  exact norm_sum_le_of_le _ fun i hi => norm_mul_le_of_le le_rfl (le _ (mem i hi))

omit [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] [IsTopologicalGroup H] in
theorem congr (h : IsCombination S C T) {g g' : H} (e : ∀ r ∈ S, F (g * r) = F' (g' * r)) : T F g = T F' g' := by
  obtain ⟨ι, s, w, r, mem, -, rfl⟩ := h
  exact Finset.sum_congr rfl fun i hi => by rw [e _ (mem i hi)]

theorem isConvolution (h : IsCombination S C T) : IsConvolution C T := by
  have bound {F M} (le : ∀ g, ‖F g‖ ≤ M) (g) : ‖T F g‖ ≤ C * M := h.norm_le ((norm_nonneg _).trans (le 1)) fun _ _ => le _
  obtain ⟨ι, s, w, r, -, -, rfl⟩ := h
  refine ⟨fun hF => by have := hF.1; fun_prop, bound, fun _ _ => ?_, fun c F => ?_, fun γ F g => ?_, fun μ _ φ hφ F hF => ?_⟩
  · ext g; simp [mul_add, Finset.sum_add_distrib]
  · ext g; simp [Finset.mul_sum, mul_left_comm]
  · simp only [mul_assoc]
  · ext g
    rw [integral_finsetSum _ fun i _ => (hF.integrable_comp μ ((hφ.mul_const g).mul_const _)).const_mul _]
    simp only [integral_const_mul, mul_assoc]

theorem mean_comm (h : IsCombination S C T) {σ : Measure H} [IsFiniteMeasure σ] (comm : ∀ᵐ u ∂σ, ∀ r ∈ S, r * u = u * r)
    (hF : Bounded F) : mean σ (T F) = T (mean σ F) := by
  obtain ⟨ι, s, w, r, mem, -, rfl⟩ := h
  ext g
  rw [mean, integral_finsetSum _ fun i _ => (hF.integrable_comp σ ((measurable_const_mul g).mul_const _)).const_mul _]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mean, ← integral_const_mul]
  exact integral_congr_ae (comm.mono fun u hu => by simp only [mul_assoc, hu _ (mem i hi)])

end IsCombination

variable [SecondCountableTopology H] (σ : Measure H) [IsProbabilityMeasure σ]

theorem isConvolution_mean : IsConvolution 1 (mean σ) where
  continuous hF := (hF.integral σ measurable_const_mul fun _ => by fun_prop).1
  bound le g := (norm_integral_le_of_norm_le_const (.of_forall fun _ => le _)).trans (by simp)
  add hF hF' := funext fun g =>
    integral_add (hF.integrable_comp σ (measurable_const_mul g)) (hF'.integrable_comp σ (measurable_const_mul g))
  smul c _ := funext fun _ => integral_const_mul c _
  left γ F g := by simp only [mean, mul_assoc]
  integral μ _ φ hφ F hF := funext fun g => by
    simp only [mean, mul_assoc]
    exact integral_integral_swap (hF.integrable_comp _ (by fun_prop))

theorem integral_mean_symm [σ.IsInvInvariant] (ν : Measure H) [IsFiniteMeasure ν] (hF : Bounded F) (hF' : Bounded F')
    (inv : ∀ u, ∫ g, F' g * conj (F (g * u⁻¹)) ∂ν = ∫ g, F' (g * u) * conj (F g) ∂ν) :
    ∫ g, F' g * conj (mean σ F g) ∂ν = ∫ g, mean σ F' g * conj (F g) ∂ν := by
  simp only [mean, ← integral_conj, ← integral_const_mul, ← integral_mul_const]
  rw [integral_integral_swap (((hF'.comp continuous_fst).mul (hF.star.comp continuous_mul)).integrable _),
    integral_integral_swap (μ := ν) (((hF'.comp continuous_mul).mul (hF.star.comp continuous_fst)).integrable _),
    ← integral_inv_eq_self]
  simp only [inv]

end FontaineMazurTheory.Automorphy.Spectral
