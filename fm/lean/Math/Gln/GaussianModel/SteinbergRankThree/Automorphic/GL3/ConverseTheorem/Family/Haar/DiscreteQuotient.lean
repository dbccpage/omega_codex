import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar.QuotientMeasure

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory
open scoped ENNReal NNReal Pointwise

variable {k : Type} [Field k] [NumberField k] {n n' r s : ℕ} {H H' H'' S : Set (G k n)} {μ μ' ν : Measure (G k n)}
  {E : Type*} [NormedAddCommGroup E] {a : G k n}
  [IsImaginaryQuadratic k] {Γ Γ' : Subgroup (G k n)} {ι : Type*} {ρ : ι → G k n}

namespace Haar

omit [IsImaginaryQuadratic k] in
theorem countable_of_le (hΓ : Γ ≤ global k n) : Countable Γ := (Subgroup.inclusion_injective hΓ).countable

theorem isClosed_of_subset (h : S ⊆ global k n) : IsClosed S := by
  have cl : Topology.IsClosedEmbedding (Subtype.val : global k n → G k n) := isClosed_global.isClosedEmbedding_subtypeVal
  have := cl.isClosedMap _ (isClosed_discrete (Subtype.val ⁻¹' S))
  rwa [Set.image_preimage_eq_of_subset fun g hg => ⟨⟨g, h hg⟩, rfl⟩] at this

def counting (Γ : Subgroup (G k n)) : Measure (G k n) := .sum fun γ : Γ => .dirac γ.1

omit [IsImaginaryQuadratic k] in
theorem lintegral_counting (F : G k n → ℝ≥0∞) : ∫⁻ g, F g ∂counting Γ = ∑' γ : Γ, F γ := by
  simp only [counting, lintegral_sum_measure, lintegral_dirac]

theorem isHaar_counting (hΓ : Γ ≤ global k n) : IsHaar Γ (counting Γ) := by
  have := countable_of_le hΓ
  have e (S) : counting Γ S = ∑' γ : Γ, S.indicator 1 γ.1 := by
    simp only [counting, Measure.sum_apply_of_countable, Measure.dirac_apply]
  refine ⟨fun z => ?_, (e _).trans (by simp), ⟨fun C hC => ?_⟩, fun a ha => Measure.ext_of_lintegral _ fun F hF => ?_⟩
  · have := e .univ
    rw [z] at this
    simpa using ENNReal.tsum_eq_zero.1 this.symm 1
  · have fin := (finite_global_inter hC).preimage (f := (Subtype.val : Γ → G k n)) Subtype.val_injective.injOn
    rw [e, tsum_eq_sum (s := fin.toFinset) fun γ h => Set.indicator_of_notMem (fun m => h (fin.mem_toFinset.2 ⟨hΓ γ.2, m⟩)) _]
    exact ENNReal.sum_lt_top.2 fun γ _ => (Set.indicator_le_self _ _ _).trans_lt ENNReal.one_lt_top
  · rw [lintegral_map hF (measurable_const_mul a), lintegral_counting, lintegral_counting]
    exact (Equiv.mulLeft (⟨a, ha⟩ : Γ)).tsum_eq fun γ : Γ => F γ

theorem exists_domain (hΓ : Γ ≤ global k n) : ∃ S : Set (G k n), MeasurableSet S ∧ ∀ g, ∃! γ : Γ, γ.1 * g ∈ S := by
  classical
  have := countable_of_le hΓ
  have cl : IsClosed ((Γ : Set (G k n)) \ {1}) := isClosed_of_subset fun g h => hΓ h.1
  obtain ⟨V, hV, small⟩ := exists_nhds_split_inv (cl.compl_mem_nhds (x := 1) fun h => h.2 rfl)
  obtain ⟨x, dense⟩ := TopologicalSpace.exists_dense_seq (G k n)
  let W (i : ℕ) : Set (G k n) := (· * x i) ⁻¹' interior V
  have mW (i) : MeasurableSet (W i) := measurable_mul_const _ isOpen_interior.measurableSet
  refine ⟨⋃ i, W i ∩ ⋂ j < i, ⋂ γ : Γ, (γ.1 * ·) ⁻¹' (W j)ᶜ, .iUnion fun i => (mW i).inter
    (.iInter fun j => .iInter fun _ => .iInter fun γ => measurable_const_mul _ (mW j).compl), fun g => ?_⟩
  have ex : ∃ i, ∃ γ : Γ, γ.1 * g ∈ W i := by
    obtain ⟨i, hi⟩ := dense.exists_mem_open (isOpen_interior.preimage (continuous_const_mul g) : IsOpen (_ ⁻¹' interior V))
      ⟨g⁻¹, by simpa using mem_interior_iff_mem_nhds.2 hV⟩
    exact ⟨i, 1, by simpa [W] using hi⟩
  obtain ⟨γ, hγ⟩ := Nat.find_spec ex
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]
  refine ⟨γ, ⟨_, hγ, fun j hj δ h => Nat.find_min ex hj ⟨δ * γ, by simpa [mul_assoc] using h⟩⟩, ?_⟩
  rintro δ ⟨i, hi, min⟩
  obtain rfl : i = Nat.find ex :=
    le_antisymm (not_lt.1 fun l => min _ l (γ * δ⁻¹) (by simpa [mul_assoc] using hγ)) (Nat.find_min' ex ⟨δ, hi⟩)
  have := small _ (interior_subset hi) _ (interior_subset hγ)
  simp only [mul_div_mul_right_eq_div] at this
  by_contra ne
  exact this ⟨Γ.div_mem δ.2 γ.2, fun e => ne (Subtype.ext (div_eq_one.1 e))⟩

omit [IsImaginaryQuadratic k] in
theorem lintegral_restrict_tsum (hΓ : Γ ≤ global k n) (sub : ↑Γ ⊆ H) (h : IsHaar H μ) (hS : MeasurableSet S)
    (dom : ∀ g ∈ H, ∃! γ : Γ, γ.1 * g ∈ S) {F : G k n → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g in S, ∑' γ : Γ, F (γ.1 * g) ∂μ = ∫⁻ g, F g ∂μ := by
  have := countable_of_le hΓ
  have e (γ : Γ) : ∫⁻ g in S, F (γ⁻¹.1 * g) ∂μ = ∫⁻ g, ((γ.1 * ·) ⁻¹' S).indicator F g ∂μ := by
    rw [← lintegral_indicator hS, ← isHaar_lintegral_mul_left h (sub γ.2)]
    exact lintegral_congr fun g => by by_cases m : γ.1 * g ∈ S <;> simp [m]
  rw [lintegral_tsum fun γ => by fun_prop, ← (Equiv.inv Γ).tsum_eq]
  simp only [Equiv.inv_apply, e]
  rw [← lintegral_tsum fun γ => (hF.indicator (measurable_const_mul _ hS)).aemeasurable]
  refine lintegral_congr_ae ((isHaar_ae_mem h).mono fun g hg => ?_)
  obtain ⟨γ, m, u⟩ := dom g hg
  refine (tsum_eq_single γ fun δ ne => ?_).trans (by simp [m])
  simp [mt (u δ) ne]

end Haar

theorem unimodular_of_le_global (hΓ : Γ ≤ global k n) : Unimodular (Γ : Set (G k n)) := by
  have cl := IsClosedSub.of Γ (Haar.isClosed_of_subset hΓ)
  refine ⟨cl, fun h a ha => Measure.ext_of_lintegral _ fun F hF => ?_⟩
  obtain ⟨c, -, rfl⟩ := cl.unique h (Haar.isHaar_counting hΓ)
  simp only [lintegral_map hF (measurable_mul_const a), lintegral_smul_measure, Haar.lintegral_counting]
  exact congrArg _ ((Equiv.mulRight (⟨a, ha⟩ : Γ)).tsum_eq fun γ : Γ => F γ)

theorem IsClosedSub.unimodular_global_inter (hH : IsClosedSub H) : Unimodular (global k n ∩ H) :=
  unimodular_of_le_global (Γ := global k n ⊓ hH.subgroup) inf_le_left

theorem IsClosedSub.isQuot_global (hH : IsClosedSub H) : IsQuot (global k n ∩ H) H (quot (global k n ∩ H) H) :=
  hH.unimodular_global_inter.isQuot hH Set.inter_subset_right

theorem measurableSet_domain (hΓ : Γ ≤ global k n) : MeasurableSet (domain Γ) :=
  (Classical.epsilon_spec (Haar.exists_domain hΓ)).1

theorem existsUnique_domain (hΓ : Γ ≤ global k n) (g : G k n) : ∃! γ : Γ, γ.1 * g ∈ domain Γ :=
  (Classical.epsilon_spec (Haar.exists_domain hΓ)).2 g

theorem isQuot_restrict (hΓ : Γ ≤ global k n) (hH : IsClosedSub H) (sub : ↑Γ ⊆ H) (h : IsHaar H μ) (hS : MeasurableSet S)
    (dom : ∀ g ∈ H, ∃! γ : Γ, γ.1 * g ∈ S) : IsQuot Γ H (μ.restrict S) := by
  have := isHaar_sigmaFinite h
  have := isHaar_sigmaFinite (Haar.isHaar_counting hΓ)
  have e : Haar.counting Γ ∗ₘ μ.restrict S = μ := Measure.ext_of_lintegral _ fun F hF => by
    simp only [Haar.lintegral_mconv_symm hF, Haar.lintegral_counting, Haar.lintegral_restrict_tsum hΓ sub h hS dom hF]
  exact ⟨unimodular_of_le_global hΓ, hH, sub, inferInstance, _, Haar.isHaar_counting hΓ, e.symm ▸ h⟩

theorem isQuot_dquot (hΓ : Γ ≤ global k n) (hH : IsClosedSub H) (sub : ↑Γ ⊆ H) : IsQuot Γ H (dquot Γ H) :=
  isQuot_restrict hΓ hH sub hH.isHaar (measurableSet_domain hΓ) fun g _ => existsUnique_domain hΓ g

theorem lintegral_dquot_tsum (hΓ : Γ ≤ global k n) (hH : IsClosedSub H) (sub : ↑Γ ⊆ H) {F : G k n → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ g, ∑' γ : Γ, F (γ.1 * g) ∂dquot Γ H = ∫⁻ g, F g ∂haarOn H :=
  Haar.lintegral_restrict_tsum hΓ sub hH.isHaar (measurableSet_domain hΓ) (fun g _ => existsUnique_domain hΓ g) hF

theorem IsTransversal.countable (h : IsTransversal Γ' Γ ρ) (hΓ : Γ ≤ global k n) : Countable ι := by
  refine Function.Injective.countable (f := fun i => (⟨ρ i, hΓ (h.mem i)⟩ : global k n)) fun i j e => ?_
  have e : ρ i = ρ j := congrArg Subtype.val e
  exact (h.unique _ (h.mem i)).unique (by simp) (by simp [e])

theorem IsTransversal.lintegral (h : IsTransversal Γ' Γ ρ) (hΓ : Γ ≤ global k n) (hH : IsClosedSub H) (sub : ↑Γ ⊆ H)
    {F : G k n → ℝ≥0∞} (hF : Measurable F) (inv : LeftInv Γ' F) :
    ∫⁻ g, ∑' i, F (ρ i * g) ∂dquot Γ H = ∫⁻ g, F g ∂dquot Γ' H := by
  have m := measurableSet_domain (h.le.trans hΓ)
  refine Eq.trans ?_ (lintegral_indicator m F)
  rw [← lintegral_dquot_tsum hΓ hH sub (hF.indicator m)]
  refine lintegral_congr fun g => ?_
  have bij : Function.Bijective fun p : ι × Γ' => (⟨p.2.1 * ρ p.1, Γ.mul_mem (h.le p.2.2) (h.mem _)⟩ : Γ) := by
    refine ⟨?_, fun γ => ?_⟩
    · rintro ⟨i, a⟩ ⟨j, b⟩ e
      have e : a.1 * ρ i = b.1 * ρ j := congrArg Subtype.val e
      obtain rfl : i = j := (h.unique _ (Γ.mul_mem (h.le a.2) (h.mem i))).unique (by simp) (by simp [e])
      rw [Subtype.ext (mul_right_cancel e)]
    · obtain ⟨i, hi, -⟩ := h.unique γ γ.2
      exact ⟨(i, ⟨_, hi⟩), by simp⟩
  rw [← (Equiv.ofBijective _ bij).tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun i => ?_
  simp only [Equiv.ofBijective_apply, mul_assoc]
  obtain ⟨γ, mem, u⟩ := existsUnique_domain (h.le.trans hΓ) (ρ i * g)
  rw [tsum_eq_single γ fun δ ne => Set.indicator_of_notMem (fun m => ne (u δ m)) _, Set.indicator_of_mem mem, inv _ γ.2]

theorem IsTransversal.integral (h : IsTransversal Γ' Γ ρ) (hΓ : Γ ≤ global k n) (hH : IsClosedSub H) (sub : ↑Γ ⊆ H)
    {F : G k n → ℂ} (hF : Measurable F) (inv : LeftInv Γ' F) (int : Integrable F (dquot Γ' H)) :
    Integrable (fun g => ∑' i, F (ρ i * g)) (dquot Γ H) ∧ ∫ g, ∑' i, F (ρ i * g) ∂dquot Γ H = ∫ g, F g ∂dquot Γ' H := by
  have := h.countable hΓ
  have mi (i) : Measurable fun g => F (ρ i * g) := by fun_prop
  have fin := (h.lintegral hΓ hH sub hF.enorm fun a ha g => congrArg _ (inv a ha g)).trans_lt int.2
  have same : SameOn Γ' (.sum fun i => (dquot Γ H).map (ρ i * ·)) (dquot Γ' H) := fun S hS iS => by
    have m : Measurable (S.indicator (1 : G k n → ℝ≥0∞)) := measurable_one.indicator hS
    rw [← lintegral_indicator_one hS, ← lintegral_indicator_one hS, ← h.lintegral hΓ hH sub m, lintegral_sum_measure,
      lintegral_tsum fun i => by exact (m.comp (measurable_const_mul (ρ i))).aemeasurable]
    · exact tsum_congr fun i => lintegral_map m (measurable_const_mul _)
    · intro a ha g
      have : (a * g ∈ S) = (g ∈ S) := iS a ha g
      by_cases m : g ∈ S <;> simp [this, m]
  refine ⟨⟨(Measurable.tsum mi).aestronglyMeasurable, (lintegral_mono fun g => enorm_tsum_le_tsum_enorm).trans_lt fin⟩, ?_⟩
  rw [lintegral_tsum fun i => (mi i).enorm.aemeasurable] at fin
  rw [← same.integral hF inv, integral_sum_measure ((same.integrable hF inv).2 int),
    integral_tsum (fun i => (mi i).aestronglyMeasurable) fin.ne]
  exact tsum_congr fun i => ((measurableEmbedding_mulLeft _).integral_map _).symm

omit [IsImaginaryQuadratic k] in
theorem isTransversal_cosets (P : Subgroup (G k n)) :
    IsTransversal (global k n ⊓ P ⊓ Uni k n) (global k n ⊓ P) fun c : Cosets P => c.out.1 := by
  refine ⟨inf_le_left, fun c => c.out.2, fun γ hγ => ⟨⟦⟨γ, hγ⟩⟧, ⟨Subgroup.mul_mem _ hγ (Subgroup.inv_mem _ (Subtype.prop _)), ?_⟩, fun c hc => ?_⟩⟩
  · exact (cosets_eq (H := P) (b := ⟨γ, hγ⟩)).1 (Quotient.out_eq _)
  · exact c.out_eq.symm.trans (cosets_eq.2 hc.2)

end AutomorphicGLn.Family
