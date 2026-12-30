import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.VectorMeasure.AddContent
import Mathlib.MeasureTheory.Function.Floor

noncomputable section
namespace GaussianFoundations.Points.Construction.Poincare
open MeasureTheory Filter Topology Set
variable {Ω T : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {B : Set Ω} {F : Set Ω → ℝ} {f : Ω → ℝ}

theorem le_integral_of_local [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T] {τ : Ω → T} (m : Measurable τ) (b : MeasurableSet B)
    {C : Set T} (c : IsCompact C) (mem : ∀ᵐ ω ∂μ, ω ∈ B → τ ω ∈ C) (i : IntegrableOn f B μ)
    (add : ∀ A A', MeasurableSet A → MeasurableSet A' → Disjoint A A' → F (A ∪ A') ≤ F A + F A') (null : ∀ A, MeasurableSet A → μ A = 0 → F A ≤ 0)
    (loc : ∀ ε > 0, ∀ x, ∃ U ∈ 𝓝 x, ∀ A, MeasurableSet A → A ⊆ B → A ⊆ τ ⁻¹' U → F A ≤ ∫ ω in A, f ω + ε ∂μ) : F B ≤ ∫ ω in B, f ω ∂μ := by
  refine le_of_forall_pos_le_add fun δ p => ?_
  obtain ⟨ε, p, l⟩ := exists_pos_mul_lt p (μ.real B)
  have j : IntegrableOn (fun ω => f ω + ε) B μ := i.add (integrable_const ε)
  obtain ⟨U, u, s, h⟩ : ∃ U, MeasurableSet U ∧ C ⊆ U ∧ ∀ A, MeasurableSet A → A ⊆ B → A ⊆ τ ⁻¹' U → F A ≤ ∫ ω in A, f ω + ε ∂μ := by
    refine c.induction_on ⟨∅, by simp +contextual [null]⟩ (fun _ _ l ⟨U, u, s, h⟩ => ⟨U, u, l.trans s, h⟩) ?_ fun x _ => ?_
    · rintro _ _ ⟨U, u, s, h⟩ ⟨V, v, t, k⟩
      refine ⟨U ∪ V, u.union v, union_subset_union s t, fun A a l e => ?_⟩
      have := add _ _ (a.inter (m u)) (a.diff (m u)) disjoint_sdiff_inter.symm
      rw [← integral_inter_add_sdiff (m u) (j.mono_set l)]; rw [inter_union_sdiff] at this
      exact this.trans (add_le_add (h _ (a.inter (m u)) (fun _ x => l x.1) inter_subset_right)
        (k _ (a.diff (m u)) (fun _ x => l x.1) fun _ x => (e x.1).resolve_left x.2))
    · obtain ⟨U, n, h⟩ := loc ε p x
      exact ⟨interior U, nhdsWithin_le_nhds (interior_mem_nhds.2 n), _, measurableSet_interior, subset_rfl,
        fun A a l e => h A a l fun _ x => interior_subset (s := U) (e x)⟩
  have z : μ (B \ τ ⁻¹' U) = 0 := measure_eq_zero_iff_ae_notMem.2 (mem.mono fun _ k x => x.2 (s (k x.1)))
  have h₁ := add _ _ (b.inter (m u)) (b.diff (m u)) disjoint_sdiff_inter.symm
  have h₂ := integral_inter_add_sdiff (m u) j
  rw [inter_union_sdiff] at h₁; rw [setIntegral_measure_zero _ z, integral_add i (integrable_const ε), setIntegral_const, smul_eq_mul] at h₂
  linarith [h _ (b.inter (m u)) inter_subset_left inter_subset_right, null _ (b.diff (m u)) z]

theorem exists_bounded_density {C : ℝ} (add : ∀ A A', MeasurableSet A → MeasurableSet A' → Disjoint A A' → F (A ∪ A') = F A + F A')
    (le : ∀ A, MeasurableSet A → |F A| ≤ C * μ.real A) : ∃ d, Measurable d ∧ (∀ᵐ ω ∂μ, |d ω| ≤ C) ∧ ∀ A, MeasurableSet A → F A = ∫ ω in A, d ω ∂μ := by
  classical
  let v : SignedMeasure Ω := VectorMeasure.of_additive_of_le_measure (μ := C.toNNReal • μ) (fun A => if MeasurableSet A then F A else 0)
    (fun A => by
      split_ifs with a
      · grw [Real.enorm_eq_ofReal_abs, le A a, ENNReal.ofReal_mul' measureReal_nonneg, ofReal_measureReal]; rfl
      · simp)
    (fun A A' a b d => by simp [a, b, add A A' a b d]) (by simp +contextual)
  have e {A} (a : MeasurableSet A) : v A = F A := if_pos a
  have i := v.integrable_rnDeriv μ
  have key A (a : MeasurableSet A) : F A = ∫ ω in A, v.rnDeriv μ ω ∂μ := by
    rw [← withDensityᵥ_apply i a, v.withDensityᵥ_rnDeriv_eq, e a]
    refine .mk fun A a z => ?_
    rw [Measure.toENNRealVectorMeasure_apply_measurable a] at z
    simpa [e a, Measure.real, z] using le A a
  refine ⟨_, v.measurable_rnDeriv μ, ?_, key⟩
  simp only [abs_le, eventually_and]
  exact ⟨ae_le_of_forall_setIntegral_le (integrable_const (-C)) i fun A a _ => by simpa [← key A a, mul_comm] using (abs_le.1 (le A a)).1,
    ae_le_of_forall_setIntegral_le i (integrable_const C) fun A a _ => by simpa [← key A a, mul_comm] using (abs_le.1 (le A a)).2⟩

theorem exists_density (m : Measurable f) (i : Integrable f μ) {C : ℝ}
    (add : ∀ A A' s, MeasurableSet A → MeasurableSet A' → Disjoint A A' → (∀ ω ∈ A ∪ A', f ω ≤ s) → F (A ∪ A') = F A + F A')
    (le : ∀ A, MeasurableSet A → ∀ s > 0, (∀ ω ∈ A, f ω ≤ s) → |F A| ≤ C * s * μ.real A) :
    ∃ d, Integrable d μ ∧ ∀ A s, MeasurableSet A → (∀ ω ∈ A, f ω ≤ s) → F A = ∫ ω in A, d ω ∂μ := by
  let R (n : ℕ) := {ω | ⌊f ω⌋₊ = n}
  have r n : MeasurableSet (R n) := m.nat_floor (measurableSet_singleton n)
  have b {n ω} (h : ω ∈ R n) : f ω ≤ n + 1 := h ▸ (Nat.lt_floor_add_one _).le
  choose d md bd e using fun n => exists_bounded_density (μ := μ) (F := fun A => F (A ∩ R n)) (C := |C| * (n + 1))
    (fun A A' a a' d => by
      rw [union_inter_distrib_right]
      exact add _ _ (n + 1) (a.inter (r n)) (a'.inter (r n)) (d.mono inf_le_left inf_le_left) fun _ h => h.elim (b ·.2) (b ·.2))
    fun A a => (le _ (a.inter (r n)) (n + 1) (by positivity) fun _ h => b h.2).trans <|
      mul_le_mul (by grw [← le_abs_self]) (measureReal_mono inter_subset_left) measureReal_nonneg (by positivity)
  have j : Integrable (fun ω => d ⌊f ω⌋₊ ω) μ := by
    refine ((i.abs.add (integrable_const 1)).const_mul |C|).mono'
      ((measurable_from_prod_countable_left (f := fun p : Ω × ℕ => d p.2 p.1) md).comp (measurable_id.prodMk m.nat_floor)).aestronglyMeasurable
      ((ae_all_iff.2 bd).mono fun ω h => (h _).trans ?_)
    dsimp; gcongr
    exact (Nat.cast_le.2 (Nat.floor_le_floor (le_abs_self _))).trans (Nat.floor_le (abs_nonneg _))
  have key (n : ℕ) : ∀ A, MeasurableSet A → (∀ ω ∈ A, ⌊f ω⌋₊ < n) → F A = ∫ ω in A, d ⌊f ω⌋₊ ω ∂μ := by
    induction n with intro A a h
    | zero => obtain rfl : A = ∅ := eq_empty_of_forall_notMem (by simpa using h)
              simpa using le ∅ a 1
    | succ n ih =>
      have := add _ _ (n + 1) (a.inter (r n)) (a.diff (r n)) disjoint_sdiff_inter.symm
      rw [inter_union_sdiff] at this
      rw [this fun ω k => mod_cast (Nat.lt_of_floor_lt (h ω k)).le, (by simpa [inter_assoc] using e n _ (a.inter (r n)) : F (A ∩ R n) = ∫ ω in A ∩ R n, d n ω ∂μ),
        ih _ (a.diff (r n)) fun ω k => (Nat.le_of_lt_succ (h ω k.1)).lt_of_ne k.2,
        ← integral_inter_add_sdiff (s := A) (r n) j.integrableOn]
      congr 1; exact setIntegral_congr_fun (a.inter (r n)) fun ω k => congrArg (d · ω) k.2.symm
  exact ⟨_, j, fun A s a h => key (⌊s⌋₊ + 1) A a fun ω k => Nat.lt_succ_of_le (Nat.floor_le_floor (h ω k))⟩

end GaussianFoundations.Points.Construction.Poincare
