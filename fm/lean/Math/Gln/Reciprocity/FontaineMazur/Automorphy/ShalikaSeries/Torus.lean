import Gln.Reciprocity.FontaineMazur.Automorphy.Adeles
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.PoissonSummation

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal

namespace FontaineMazurTheory.Automorphy

theorem measurePreserving_triangular {ι X Y : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X] [Nonempty X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν] {T : (ι → X) → ι → Y}
    (ρ : ι → ℕ) (hT : Measurable T) (dep : ∀ i j, i ≠ j → ρ i ≤ ρ j → ∀ x t, T (update x j t) i = T x i)
    (keep : ∀ i x, MeasurePreserving (fun t => T (update x i t) i) μ ν) :
    MeasurePreserving T (.pi fun _ => μ) (.pi fun _ => ν) := by
  refine ⟨hT, (Measure.pi_eq fun A hA => ?_).symm⟩
  have m (i) : Measurable ((A i).indicator (1 : Y → ℝ≥0∞)) := measurable_one.indicator (hA i)
  have key (s : Finset ι) : ∀ c x, lmarginal (fun _ => μ) s (fun x => (∏ i ∈ s, (A i).indicator 1 (T x i)) * c) x =
      (∏ i ∈ s, ν (A i)) * c := by
    refine Finset.induction_on_max_value ρ s (by simp) fun a s ha le ih c x => ?_
    rw [lmarginal_insert' _ (by exact (Finset.measurable_prod _ fun i _ => (m i).comp hT.eval).mul_const c) ha,
      Finset.prod_insert ha, mul_comm (ν _), mul_assoc, ← ih _ x]
    congr 1; ext y
    have same (t : X) : ∏ i ∈ s, (A i).indicator (1 : Y → ℝ≥0∞) (T (update y a t) i) = ∏ i ∈ s, (A i).indicator 1 (T y i) :=
      Finset.prod_congr rfl fun i hi => by rw [dep i a (ne_of_mem_of_not_mem hi ha) (le i hi)]
    simp only [Finset.prod_insert ha, same, mul_assoc]
    rw [(keep a y).lintegral_comp ((m a).mul_const _), lintegral_mul_const _ (m a), lintegral_indicator_one (hA a)]
    ring
  have h := key Finset.univ 1 (Classical.arbitrary _)
  simp only [lmarginal_univ, mul_one] at h
  rw [← h, ← lintegral_indicator_one (.univ_pi hA), lintegral_map (measurable_one.indicator (.univ_pi hA)) hT]
  simp only [← Finset.coe_univ, Set.indicator_pi_one_apply]

section

variable {Q Q' A A' : Type} [AddCommGroup Q] [AddCommGroup Q'] [AddCommGroup A] [AddCommGroup A']
  [TopologicalSpace A] [TopologicalSpace A'] [MeasurableSpace A] [MeasurableSpace A']

structure IsTorus (r : Q → A) (ν μ : Measure A) : Prop where
  map_add : ∀ p q, r (p + q) = r p + r q
  countable : Countable Q
  sigmaFinite : SigmaFinite ν
  invariant : ν.IsAddLeftInvariant
  probability : IsProbabilityMeasure μ
  domain : ∃ D, MeasurableSet D ∧ μ = ν.restrict D ∧ (∀ x, ∃! q, r q + x ∈ D) ∧ ∃ C, IsCompact C ∧ D ⊆ C

namespace IsTorus

variable {r : Q → A} {r' : Q' → A'} {ν μ : Measure A} {ν' μ' : Measure A'}
  {E : Type*} [NormedAddCommGroup E] (h : IsTorus r ν μ)
include h

theorem exists_isCompact : ∃ C, IsCompact C ∧ ∀ᵐ x ∂μ, x ∈ C := by
  obtain ⟨D, m, rfl, -, C, c, le⟩ := h.domain
  exact ⟨C, c, (ae_restrict_mem m).mono le⟩

variable [IsTopologicalAddGroup A] [BorelSpace A]

theorem pi (ι : Type) [Fintype ι] :
    IsTorus (fun (q : ι → Q) i => r (q i)) (.pi fun _ => ν) (.pi fun _ => μ) := by
  obtain ⟨add, _, _, _, _, D, m, eq, one, C, c, le⟩ := h
  refine ⟨fun p q => funext fun i => add _ _, inferInstance, inferInstance, inferInstance, inferInstance,
    univ.pi fun _ => D, .univ_pi fun _ => m, by rw [Measure.restrict_pi_pi, eq], fun x => ?_,
    univ.pi fun _ => C, isCompact_univ_pi fun _ => c, pi_mono fun _ _ => le⟩
  choose q mem uniq using one
  exact ⟨fun i => q (x i), fun i _ => mem _, fun p hp => funext fun i => uniq _ _ (hp i trivial)⟩

theorem sum_map : (Measure.sum fun q => μ.map (r q + ·)) = ν := by
  obtain ⟨add, _, _, _, -, D, m, rfl, one, -⟩ := h
  let := AddAction.compHom A (AddMonoidHom.mk' r add)
  have : MeasurableConstVAdd Q A := ⟨fun q => measurable_const_add (r q)⟩
  have : VAddInvariantMeasure Q A ν := ⟨fun q s _ => measure_preimage_add ν (r q) s⟩
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_sum_measure, (IsAddFundamentalDomain.mk' (G := Q) (μ := ν) m.nullMeasurableSet one).lintegral_eq_tsum'']
  exact tsum_congr fun q => lintegral_map hf (measurable_const_add _)

variable [NormedSpace ℝ E]

theorem integral_add {f : A → E} (hf : ∀ q x, f (r q + x) = f x) (a : A) : ∫ x, f (x + a) ∂μ = ∫ x, f x ∂μ := by
  obtain ⟨add, _, _, _, -, D, m, rfl, one, -⟩ := h
  let := AddAction.compHom A (AddMonoidHom.mk' r add)
  have : MeasurableConstVAdd Q A := ⟨fun q => measurable_const_add (r q)⟩
  have : VAddInvariantMeasure Q A ν := ⟨fun q s _ => measure_preimage_add ν (r q) s⟩
  rw [← (measurePreserving_add_right ν a).setIntegral_preimage_emb (measurableEmbedding_addRight a) f D]
  refine (IsAddFundamentalDomain.mk' (G := Q) m.nullMeasurableSet one).setIntegral_eq
    (.mk' (measurable_add_const a m).nullMeasurableSet fun x => ?_) fun q x => ?_
  · change ∃! q, r q + x + a ∈ D
    simpa only [add_assoc] using one (x + a)
  · change f (r q + x + a) = _
    rw [add_assoc, hf]

theorem hasSum_integral {f : A → E} (hf : Integrable f ν) : HasSum (fun q => ∫ x, f (r q + x) ∂μ) (∫ x, f x ∂ν) := by
  have := hasSum_integral_measure (h.sum_map.symm ▸ hf)
  simpa only [h.sum_map, (measurableEmbedding_addLeft _).integral_map] using this

theorem integral_tsum [CompleteSpace E] {f : A → E} (hf : Integrable f ν) : ∫ x, ∑' q, f (r q + x) ∂μ = ∫ x, f x ∂ν := by
  have := h.countable
  refine (hasSum_integral_of_summable_integral_norm (fun q => ?_) (h.hasSum_integral hf.norm).summable).unique
    (h.hasSum_integral hf)
  exact (measurableEmbedding_addLeft _).integrable_map_iff.1
    (hf.mono_measure ((Measure.le_sum (fun q => μ.map (r q + ·)) q).trans h.sum_map.le))

variable [T2Space A] [SecondCountableTopology A]

omit [NormedSpace ℝ E] in
theorem integrable {f : A → E} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, c, ae⟩ := h.exists_isCompact
  have := h.probability
  rw [← Measure.restrict_eq_self_of_ae_mem ae]
  exact hf.continuousOn.integrableOn_compact c

theorem continuous_integral {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    {f : X → A → E} (hf : Continuous fun p : X × A => f p.1 p.2) : Continuous fun y => ∫ x, f y x ∂μ := by
  obtain ⟨C, c, ae⟩ := h.exists_isCompact
  have := h.probability
  rw [← Measure.restrict_eq_self_of_ae_mem ae]
  exact continuous_parametric_integral_of_continuous hf c

variable [BorelSpace A'] [T2Space A'] (h' : IsTorus r' ν' μ')
include h'

omit [NormedSpace ℝ E] in
theorem integrable_prod {f : A × A' → E} (hf : Continuous f) : Integrable f (μ.prod μ') := by
  obtain ⟨C, c, ae⟩ := h.exists_isCompact
  obtain ⟨C', c', ae'⟩ := h'.exists_isCompact
  have := h.probability; have := h'.probability
  rw [← Measure.restrict_eq_self_of_ae_mem ae, ← Measure.restrict_eq_self_of_ae_mem ae', Measure.prod_restrict]
  exact hf.continuousOn.integrableOn_compact (c.prod c')

theorem integral_comm {f : A → A' → E} (hf : Continuous fun p : A × A' => f p.1 p.2) :
    ∫ x, ∫ y, f x y ∂μ' ∂μ = ∫ y, ∫ x, f x y ∂μ ∂μ' :=
  have := h.probability; have := h'.probability
  integral_integral_swap (h.integrable_prod h' hf)

variable [IsTopologicalAddGroup A'] [CompleteSpace E]

theorem integral_eq_of_range {H : Type*} [Monoid H] [TopologicalSpace H] [ContinuousMul H] {φ : A → H} {φ' : A' → H}
    {f : H → E} (c : Continuous φ) (c' : Continuous φ') (hf : Continuous f)
    (add : ∀ x y, φ (x + y) = φ x * φ y) (add' : ∀ x y, φ' (x + y) = φ' x * φ' y)
    (le : ∀ x, ∃ y, φ x = φ' y) (ge : ∀ y, ∃ x, φ' y = φ x)
    (per : ∀ q x, f (φ (r q) * φ x) = f (φ x)) (per' : ∀ q x, f (φ' (r' q) * φ' x) = f (φ' x)) :
    ∫ x, f (φ x) ∂μ = ∫ y, f (φ' y) ∂μ' := by
  have := h.probability; have := h'.probability
  have h1 (y) : ∫ x, f (φ x * φ' y) ∂μ = ∫ x, f (φ x) ∂μ := by
    obtain ⟨a, e⟩ := ge y
    simpa only [e, add] using h.integral_add (f := fun x => f (φ x)) (by simpa only [add] using per) a
  have h2 (x) : ∫ y, f (φ x * φ' y) ∂μ' = ∫ y, f (φ' y) ∂μ' := by
    obtain ⟨a, e⟩ := le x
    simpa only [e, ← add', add_comm a] using h'.integral_add (f := fun x => f (φ' x)) (by simpa only [add'] using per') a
  simpa [h1, h2] using (h.integral_comm h' (f := fun x y => f (φ x * φ' y)) (by fun_prop)).symm

theorem integral_comp {φ : A → A'} {f : A' → E} (c : Continuous φ) (add : ∀ x y, φ (x + y) = φ x + φ y)
    (onto : Surjective φ) (lattice : ∀ q, ∃ q', φ (r q) = r' q') (hf : Continuous f) (per : ∀ q x, f (r' q + x) = f x) :
    ∫ x, f (φ x) ∂μ = ∫ y, f y ∂μ' :=
  h.integral_eq_of_range h' (H := Multiplicative A') (φ := fun x => .ofAdd (φ x)) (φ' := .ofAdd)
    (f := fun y => f y.toAdd) c continuous_id hf add (fun _ _ => rfl) (fun _ => ⟨_, rfl⟩)
    (fun y => (onto y).imp fun _ => Eq.symm) (fun q x => let ⟨_, e⟩ := lattice q; e ▸ per _ _) per

end IsTorus

end

open LocalHarmonicAnalysis.FlathNumberField (φK)

variable (K : Type) [Field K] [NumberField K] (n : ℕ)

abbrev adeleMeasure : Measure (Adele K) := (RankinSelbergTheory.μR K).prod (RankinSelbergTheory.μF K)

abbrev vectorMeasure : Measure (Fin n → Adele K) := .pi fun _ => torusMeasure K

theorem torusMeasure_eq : torusMeasure K = (adeleMeasure K).restrict (RankinSelbergTheory.AdeleFundamentalDomain K) := rfl

instance isProbabilityMeasure_torusMeasure : IsProbabilityMeasure (torusMeasure K) :=
  ⟨by rw [torusMeasure_eq, Measure.restrict_apply_univ, RankinSelbergTheory.AdeleFundamentalDomain, Measure.prod_prod, RankinSelbergTheory.μR_one, RankinSelbergTheory.μF_one, mul_one]⟩

instance isProbabilityMeasure_matrixMeasure : IsProbabilityMeasure (matrixMeasure K n) := by
  unfold matrixMeasure; infer_instance

theorem isTorus_adele : IsTorus (φK K) (adeleMeasure K) (torusMeasure K) :=
  ⟨map_add _, inferInstance, inferInstance, inferInstance, inferInstance, RankinSelbergTheory.AdeleFundamentalDomain K,
    (ZSpan.fundamentalDomain_measurableSet _).prod AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.measurableSet, rfl, RankinSelbergTheory.existsUnique_add_mem_DA, _,
    (ZSpan.fundamentalDomain_isBounded (RankinSelbergTheory.bR K)).isCompact_closure.prod AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄,
    prod_mono subset_closure subset_rfl⟩

theorem isTorus_vector :
    IsTorus (fun (q : Fin n → K) i => φK K (q i)) (.pi fun _ => adeleMeasure K) (vectorMeasure K n) :=
  (isTorus_adele K).pi _

theorem isTorus_matrix : IsTorus (fun (q : Fin n → Fin n → K) i j => φK K (q i j))
    (.pi fun _ => .pi fun _ => adeleMeasure K) (matrixMeasure K n) :=
  (isTorus_vector K n).pi _

variable {K n}

@[fun_prop] theorem continuous_psi : Continuous (psi K) := LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_cont

@[simp] theorem norm_psi (x : Adele K) : ‖psi K x‖ = 1 := LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_nrm x

@[simp] theorem psi_rat (q : K) : psi K (φK K q) = 1 := LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_rat q

theorem psi_neg (x : Adele K) : psi K (-x) = starRingEnd ℂ (psi K x) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (norm_psi x)]

theorem psi_mul_conj (x : Adele K) : psi K x * starRingEnd ℂ (psi K x) = 1 := by
  rw [← psi_neg, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

open scoped Classical in
theorem integral_psi_dotProduct (ξ : Fin n → K) :
    ∫ x, psi K ((fun i => φK K (ξ i)) ⬝ᵥ x) ∂vectorMeasure K n = if ξ = 0 then 1 else 0 := by
  have h := RankinSelbergTheory.orth ξ
  rw [RankinSelbergTheory.μV, RankinSelbergTheory.AdelicVectorFundamentalDomain, Measure.restrict_pi_pi] at h
  exact h.trans (by congr)

end FontaineMazurTheory.Automorphy
