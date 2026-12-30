import Gln.GaussianModel.SteinbergRankThree.Labels.NormalBasis.NegligibleFunctionsPrice

namespace SteinbergRankThree.NormalBasis
open GaussianFoundations GaussianFoundations.Galois Maass MeasureTheory Set

variable {Γ H : Type} [Group Γ] [MulAction Γ H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] {Ω : Lin} [Tensor Ω] [Complete Ω]
  {k : SubField Ω} {ρ : Γ → SitedFieldEmbedding Ω Ω} (μ : Measure H) [IsProbabilityMeasure μ]

theorem Equivariant.Splits.le_excess_stack_restrict {A : Equivariant H ρ} {C C' Z : Set H} {η : ℝ} {n : ℕ} (h : A.Splits C C' η η) (p : 0 < n) (e : 0 ≤ η)
    (m : MeasurableSet C) (m' : MeasurableSet C') (s : C ⊆ Z) (s' : C' ⊆ Zᶜ) :
    n * A.q * (μ.real C + μ.real C' - μ.real Zᶜ - 2 * (η * (1 + Real.log n))) - 2 ≤ exc (A.stack (μ.restrict Zᶜ) n) (A.stack (μ.restrict Z) n) := by
  obtain ⟨R, R', -, -, t, a, b⟩ := h
  have q := A.pos
  let N (Z) := A.stack (μ.restrict Z) n
  have c (Z) := A.corank_stack (μ.restrict Z) p (by simp)
  simp only [measureReal_restrict_apply_univ, excess_of_ge₂ le_top] at c
  have small {R C} (m : MeasurableSet C) (a : ∀ g ∈ C, exc R (A.K g) ≤ η * A.q) : exc (R.right (Fin n)) (N C) ≤ n * (η * A.q) * (1 + Real.log n) := by
    grw [A.excess_stack_le _ R p]; gcongr
    refine (setIntegral_mono_on (A.integrable ..) (integrable_const _) m a).trans ?_
    simpa using mul_le_of_le_one_left (by positivity) measureReal_le_one
  have anti {C Z} (s : C ⊆ Z) : N Z ≤ N C := A.stack_anti _ n (Measure.restrict_mono s le_rfl)
  have x := excess_sup_le₂ (R.right (Fin n)) (R'.right (Fin n)) (N C)
  rw [← Lin.Sub.right_sup, t, show (⊤ : Ω.Sub Unit).right (Fin n) = ⊤ by ext; simp, excess_of_ge₂ le_top] at x
  grw [small m a, excess_triangle₄ _ (N C'), small m' b, excess_triangle₄ _ (N Zᶜ), excess_of_ge₂ (anti s'), excess_mono₃ le_rfl (anti s)] at x
  linarith [(c C).1, (c C').1, (c Zᶜ).2]

variable [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] [ContinuousConstSMul Γ H]

theorem exists_kernels (h : Separates H k ρ) (d : ∃ g : H, Dense (MulAction.orbit Γ g)) {α : Type} [Finite α] {Z : α → Set H}
    (m : ∀ a, MeasurableSet (Z a)) {ε : ℝ} (p : 0 < ε) : ∃ (n : ℕ) (N : Set H → Ω.Sub (Fin n × Unit)), Antitone N ∧
      (∀ γ Z Z', μ.restrict Z' ≤ (μ.restrict Z).map (γ • ·) → N Z ≤ ρ γ (N Z')) ∧ (∀ Z, exc ⊤ (N Z) ≤ μ.real Z) ∧
        ∀ a, μ.real (Z a) - ε ≤ exc (N (Z a)ᶜ) (N (Z a)) := by
  obtain ⟨δ, rfl⟩ : ∃ δ, ε = 6 * δ := ⟨ε / 6, by ring⟩
  replace p : 0 < δ := by linarith
  have inner {Z} (m : MeasurableSet Z) : ∃ C ⊆ Z, IsCompact C ∧ μ.real Z ≤ μ.real C + δ := by
    obtain ⟨C, s, c, l⟩ := m.exists_isCompact_lt_add (measure_ne_top μ _) (ENNReal.ofReal_pos.2 p).ne'
    exact ⟨C, s, c, by simpa [p.le, Measure.real] using ENNReal.toReal_le_add l.le (by simp) (by simp)⟩
  choose C s c l using fun a => inner (m a)
  choose C' s' c' l' using fun a => inner (m a).compl
  obtain ⟨A, η, e, cost, sp⟩ := exists_equivariant h d c c' (fun a => disjoint_compl_right.mono (s a) (s' a)) (1 + Real.log (δ⁻¹ + 2)) p
  have q := A.pos
  have q1 : A.q ≤ 1 := A.corank d.choose ▸ (excess_le_rk₂ ..).trans (rk_le_one _)
  obtain ⟨n, pos, lo, hi⟩ : ∃ n : ℕ, 0 < n ∧ δ⁻¹ + 1 ≤ n * A.q ∧ n * A.q ≤ δ⁻¹ + 2 :=
    ⟨⌈(δ⁻¹ + 1) / A.q⌉₊, by positivity, (div_le_iff₀ q).1 (Nat.le_ceil _), by
      grw [(Nat.ceil_lt_add_one (by positivity)).le, add_mul, div_mul_cancel₀ _ q.ne']; linarith⟩
  have D : 0 < n * A.q := by positivity
  have lg : η * (1 + Real.log n) ≤ δ := by
    grw [← cost, ← hi, Real.log_mul (by positivity) q.ne', Equivariant.cost]; linarith
  obtain ⟨Q, kQ, o, r⟩ := (⟨k.copious, h.packings⟩ : k.toClass.Ample).exists_rk (t := 1 - (n * A.q)⁻¹) A.countable
    (sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith [inv_pos.2 p]))) (sub_le_self _ (by positivity))
  have scale {X Y : Ω.Sub (Fin n × Unit)} (x : On A.sites X) (y : On A.sites Y) : exc (X ⊔ Q.pow _) (Y ⊔ Q.pow _) = exc X Y / (n * A.q) := by
    rw [excess_sup_pow₂ (On.indep_compl x o) (On.indep_compl y o), r]; ring
  refine ⟨n, fun Z => A.stack (μ.restrict Z) n ⊔ Q.pow _, fun _ _ s => sup_le_sup_right (A.stack_anti _ n (Measure.restrict_mono s le_rfl)) _,
    fun γ Z Z' l => ?_, fun Z => ?_, fun a => ?_⟩
  · simp only [Hom.map_sup, Lax.map_pow, h.fix γ kQ]
    grw [← A.stack_anti _ n l, ← A.stack_le_map _ n h]
  · rw [← top_sup_eq (Q.pow _), scale (On _).top (A.on_stack ..), div_le_iff₀' D]
    simpa using (A.corank_stack (μ.restrict Z) pos (by simp)).2
  · rw [scale (A.on_stack ..) (A.on_stack ..), le_div_iff₀' D]
    grw [← (sp a).le_excess_stack_restrict μ pos e (c a).measurableSet (c' a).measurableSet (s a) (s' a), lg, l a, l' a]
    nlinarith [mul_inv_cancel₀ p.ne']

end SteinbergRankThree.NormalBasis
