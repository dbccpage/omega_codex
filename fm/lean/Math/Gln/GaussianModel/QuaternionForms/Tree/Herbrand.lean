import Gln.GaussianModel.QuaternionForms.Tree.MeasuresAsFunctionals
import Gln.GaussianModel.QuaternionForms.Ramification.Herbrand

noncomputable section
namespace QuaternionForms.Ram
open MeasureTheory Set Filter Topology Function Local
open scoped ENNReal Pointwise

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [MeasurableSpace D] [BorelSpace D] [T2Space D]
  [SecondCountableTopology D] {I J K : Subgroup D} {L L' R R' : ℝ → Subgroup D} {s s' : ℝ} {σ : D}

theorem exists_energy [CompactSpace D] [J.Normal] (j : IsClosed (J : Set D)) (k : IsClosed (K : Set D)) (n : ¬K ≤ J) :
    ∃ (f : C(D, ℝ)) (c : ℝ), 0 < c ∧ (∀ σ, 0 ≤ f σ) ∧ (∀ σ ∈ J, f σ = 0) ∧
      ∀ A : Subgroup D, IsClosed (A : Set D) → ∫ σ, f σ ∂prob A ≤ c ∧ (K ≤ A → ∫ σ, f σ ∂prob A = c) := by
  obtain ⟨φ, i, z, n⟩ : ∃ φ, Inv J φ ∧ (∀ μ, K ≤ stab μ → μ φ = 0) ∧ φ ≠ 0 := by
    contrapose! n
    refine fun τ m => mem_of_inv j fun φ i => ?_
    have := n _ (i.sub (ψ := avg K φ) fun τ m => by rw [map_avg]; simp only [i.rt _ τ m]; rfl) fun μ l => by simp [apply_avg k.isCompact l]
    rw [sub_eq_zero.1 this]; simpa using congr($(inv_avg k.isCompact φ τ m) 1).ge
  let m : Dual D := fn .haar ∘L iv
  have r (τ ψ) : m (rt τ ψ) = m ψ := by simpa [m, fn_apply] using integral_mul_left_eq_self (μ := .haar) (fun σ => ψ σ⁻¹) τ⁻¹
  have p (ψ) : 0 ≤ m (ψ * ψ) := by simpa [m, fn_apply] using integral_nonneg fun σ => mul_self_nonneg (ψ σ⁻¹)
  let B (ψ) : Dual D := m ∘L .mul ℝ C(D, ℝ) ψ
  have b (τ χ ψ) : B (rt τ χ) (rt τ ψ) = B χ ψ := r τ (χ * ψ)
  have c : Continuous fun τ => B φ (rt τ φ) := (B φ).continuous.comp (continuous_rightTranslate φ)
  refine ⟨⟨fun τ => B φ φ - B φ (rt τ φ), continuous_const.sub c⟩, B φ φ, ?_, fun τ => ?_, fun τ h => by simp [i τ h], fun A a => ?_⟩
  · obtain ⟨σ, n⟩ := DFunLike.ne_iff.1 n
    simpa [B, m, fn_apply] using Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := .haar) (f := fun σ => φ σ⁻¹ * φ σ⁻¹) (x := σ⁻¹)
      (by fun_prop) (.of_compactSpace _) (fun _ => mul_self_nonneg _) (by simpa using n)
  · have x := p (φ - rt τ φ); have y := b τ φ φ
    simp [B, sub_mul, mul_sub, mul_comm _ φ] at x y ⊢; linarith
  have l : A ≤ stab (B (avg A φ)) := fun τ h ψ => by rw [← b τ _ ψ, inv_avg a.isCompact φ τ h]
  have e : ∫ τ, B φ φ - B φ (rt τ φ) ∂prob A = B φ φ - B (avg A φ) φ := by
    rw [integral_sub (integrable_const _) (integrable_cont c), ← map_avg]; simp [B, mul_comm]
  exact ⟨e.trans_le (sub_le_self _ ((p _).trans_eq (apply_avg a.isCompact l))), fun h => by simpa [z _ (h.trans l)] using e⟩

theorem map_prob_subgroupOf (i : IsClosed (I : Set D)) (j : IsCompact (J : Set D)) (l : J ≤ I) :
    haveI : BorelSpace I := Subtype.borelSpace _; (prob (J.subgroupOf I)).map Subtype.val = prob J := by
  have : BorelSpace I := Subtype.borelSpace _
  have : SecondCountableTopology I := TopologicalSpace.Subtype.secondCountableTopology _
  simpa [l] using map_prob (J := J.subgroupOf I) (i.isClosedEmbedding_subtypeVal.isCompact_preimage j) I.subtype continuous_subtype_val

theorem Descends.le_of_lt (h : Descends L) (h' : Descends L') (i : IsCompact (I : Set D)) (l : ∀ r, L r ≤ I) (l' : ∀ r, L' r ≤ I)
    (n : I ≤ Subgroup.normalizer (L s : Set D)) {m m' : Measure ℝ} (lt : m (Iic s) < m' (Iic s'))
    (e : ∀ f : D → ℝ≥0∞, Measurable f → f 1 = 0 → ∫⁻ r, ∫⁻ σ, f σ ∂prob (L' r) ∂m' = ∫⁻ r, ∫⁻ σ, f σ ∂prob (L r) ∂m) : L' s' ≤ L s := by
  have : BorelSpace I := Subtype.borelSpace _
  have : SecondCountableTopology I := TopologicalSpace.Subtype.secondCountableTopology _
  have : CompactSpace I := isCompact_iff_compactSpace.1 i
  have := (Subgroup.normal_subgroupOf_iff_le_normalizer (l s)).2 n
  have k {A : Subgroup D} (a : IsCompact (A : Set D)) : IsClosed (A.subgroupOf I : Set I) := a.isClosed.preimage continuous_subtype_val
  by_contra n
  obtain ⟨f, c, pos, p, z, b⟩ := exists_energy (k (h.compact s)) (k (h'.compact s')) fun u => n fun σ m => u (x := ⟨σ, l' _ m⟩) m
  have v := i.isClosed.isClosedEmbedding_subtypeVal.measurableEmbedding
  obtain ⟨g, mg, eg⟩ := v.exists_measurable_extend f.continuous.measurable.ennreal_ofReal fun _ => inferInstance
  have eg (σ : I) : g σ = .ofReal (f σ) := congr($eg σ)
  have z (σ) (m : σ ∈ L s) : g σ = 0 := by simp [eg ⟨σ, l s m⟩, z ⟨σ, l s m⟩ m]
  have a {A : Subgroup D} (a : IsCompact (A : Set D)) (l : A ≤ I) : ∫⁻ σ, g σ ∂prob A = .ofReal (∫ σ, f σ ∂prob (A.subgroupOf I)) := by
    rw [← map_prob_subgroupOf i.isClosed a l, lintegral_map mg measurable_subtype_coe, ofReal_integral_eq_lintegral_ofReal integrable_cont (ae_of_all _ p)]
    simp [eg]
  refine lt.not_ge ((ENNReal.mul_le_mul_iff_right (a := .ofReal c) (by simpa) (by simp)).1 ?_)
  rw [← lintegral_indicator_const measurableSet_Iic, ← lintegral_indicator_const measurableSet_Iic]
  refine le_trans (lintegral_mono (indicator_le fun r u => ?_)) ((e g mg (z 1 (one_mem _))).trans_le (lintegral_mono fun r => ?_))
  · rw [a (h'.compact r) (l' r), (b _ (k (h'.compact r))).2 (Subgroup.comap_mono (h'.anti u))]
  obtain u | u := le_total r s
  · rw [indicator_of_mem (mem_Iic.2 u), a (h.compact r) (l r)]; exact ENNReal.ofReal_le_ofReal (b _ (k (h.compact r))).1
  · simp [lintegral_congr_ae ((ae_prob (h.compact r)).mono fun σ m => z σ (h.anti u m))]

omit [IsTopologicalGroup D] [MeasurableSpace D] [BorelSpace D] [T2Space D] [SecondCountableTopology D] in
theorem _root_.QuaternionForms.Local.IsFiltration.descends (h : IsFiltration R) : Descends R := ⟨h.compact, h.anti, h.left⟩

omit [IsTopologicalGroup D] [SecondCountableTopology D] [TopologicalSpace D] [BorelSpace D] [T2Space D] in
theorem lintegral_off_one {μ ν : Measure D} (e : μ.restrict {1}ᶜ = ν.restrict {1}ᶜ) {f : D → ℝ≥0∞} (z : f 1 = 0) : ∫⁻ σ, f σ ∂μ = ∫⁻ σ, f σ ∂ν := by
  have : support f ⊆ {1}ᶜ := by simpa using z
  rw [← setLIntegral_eq_of_support_subset this, e, setLIntegral_eq_of_support_subset this]

variable [LocallyCompactSpace D]

theorem Descends.map_spread {D' : Type} [Group D'] [TopologicalSpace D'] [IsTopologicalGroup D'] [MeasurableSpace D'] [BorelSpace D'] [T2Space D']
    [SecondCountableTopology D'] [LocallyCompactSpace D'] (h : Descends L) (p : D →* D') (c : Continuous p) (S : Set ℝ) :
    (spread L S).map p = spread (fun s => (L s).map p) S := by
  ext A a
  simp [Measure.map_apply c.measurable a, h.spread_apply (c.measurable a), (h.map p c).spread_apply a, ← map_prob (h.compact _) p c]

theorem Descends.le_of_spread (h : Descends L) (h' : Descends L') (i : IsCompact (I : Set D)) (l : ∀ r, L r ≤ I) (l' : ∀ r, L' r ≤ I)
    (n : ∀ r, I ≤ Subgroup.normalizer (L r : Set D)) {a : ℝ} (e : (spread L' (Ioi a)).restrict {1}ᶜ = (spread L (Ioi a)).restrict {1}ᶜ)
    (p : a < s) : L' s ≤ L s := fun _ m => h.left fun r u => h.anti (le_max_left r a) <|
  h.le_of_lt h' i l l' (n _) (m := volume.restrict (Ioi a)) (m' := volume.restrict (Ioi a))
    (by simp [Iic_inter_Ioi, ENNReal.ofReal_lt_ofReal_iff, p, u]) (fun f m z => by rw [← h.lintegral_spread m, ← h'.lintegral_spread m, lintegral_off_one e z]) m

def herbrandDerivative (R : ℝ → Subgroup D) (J : Subgroup D) : Measure ℝ := (volume.restrict (Ioi 0)).withDensity fun r => (R r ⊔ J).relIndex (R 0)

def lower (R : ℝ → Subgroup D) (J : Subgroup D) (σ : D) : ℝ≥0∞ := J.relIndex (R 0) * spread R (Ioi 0) (σ • (J : Set D))

section
variable (h : IsFiltration R) (o : IsOpen (J : Set D))
include h o
set_option linter.unusedSectionVars false

theorem dpsi_Iic_eq_ofReal_psi (s) : herbrandDerivative R J (Iic s) = .ofReal (psi R J s) := by
  rw [herbrandDerivative, withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
  obtain p | p := le_total s 0
  · simp [p, h.psi_start (p.trans zero_le_one), ENNReal.ofReal_of_nonpos]
  rw [psi, intervalIntegral.integral_of_le p, ofReal_integral_eq_lintegral_ofReal (h.slope_mono o).intervalIntegrable.1 (ae_of_all _ (by simp))]
  simp

theorem psi_pos (p : 0 < s) : 0 < psi R J s := p.trans_le (h.le_psi o p.le)

variable (l : J ≤ R 0)
include l

theorem smul_restrict_prob (r) : (J.relIndex (R 0) : ℝ≥0∞) • (prob (R r)).restrict J = ((R r ⊔ J).relIndex (R 0) : ℝ≥0∞) • prob (J ⊓ R r) := by
  rw [← restrict_prob (h.compact r) (J.isClosed_of_isOpen o) (h.index_ne o r), ← h.index_mul l r, smul_smul, mul_comm]; simp

theorem eq_up (h' : IsFiltration R') (z : R' 0 = J)
    (e : (spread R' (Ioi 0)).restrict {1}ᶜ = ((J.relIndex (R 0) : ℝ≥0∞) • (spread R (Ioi 0)).restrict J).restrict {1}ᶜ) : R' = up R J := by
  have c := J.isClosed_of_isOpen o
  have d : Descends (J ⊓ R ·) := ⟨fun s => (h.compact s).inter_left c, fun _ _ u => inf_le_inf_left _ (h.anti u),
    fun {s _} m => ⟨(m (s - 1) (by simp)).1, h.left fun r u => (m r u).2⟩⟩
  have k (f) (m : Measurable f) (z : f 1 = 0) : ∫⁻ r in Ioi 0, ∫⁻ σ, f σ ∂prob (R' r) = ∫⁻ r, ∫⁻ σ, f σ ∂prob (J ⊓ R r) ∂herbrandDerivative R J := by
    rw [← h'.descends.lintegral_spread m, lintegral_off_one e z, lintegral_smul_measure, ← lintegral_indicator c.measurableSet,
      h.descends.lintegral_spread (m.indicator c.measurableSet), smul_eq_mul, ← lintegral_const_mul' _ _ (by simp), herbrandDerivative,
      lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by simpa using (h.slope_mono o).measurable.ennreal_ofReal) (by simp)]
    refine lintegral_congr fun r => ?_
    simpa [lintegral_indicator c.measurableSet] using congr(∫⁻ σ, f σ ∂$(smul_restrict_prob h o l r))
  funext t
  obtain ⟨s, rfl⟩ := h.psi_surjective o t
  rw [h.up_psi o]
  obtain p | p := le_or_gt s 0
  · simp [h.psi_start (p.trans zero_le_one), h.start (p.trans zero_le_one), h'.start (p.trans zero_le_one), z, l]
  subst z
  refine le_antisymm (fun σ m => d.left fun r u => ?_) fun σ m => h'.left fun r u => ?_
  · refine d.le_of_lt h'.descends (h'.compact 0) (fun _ => inf_le_left) h'.le
      (le_normalizer_of_conj fun g m a k => ⟨conj_mem (Subgroup.le_normalizer m) k.1, conj_mem (h.normal r (l m)) k.2⟩) ?_ k m
    simpa [dpsi_Iic_eq_ofReal_psi h o, Iic_inter_Ioi, ENNReal.ofReal_lt_ofReal_iff, psi_pos h o p] using h.psi_strictMono o u
  · refine h'.descends.le_of_lt d (h'.compact 0) h'.le (fun _ => inf_le_left) (h'.normal r) ?_ (fun f m z => (k f m z).symm) m
    simpa [dpsi_Iic_eq_ofReal_psi h o, Iic_inter_Ioi, ENNReal.ofReal_lt_ofReal_iff, psi_pos h o p]

omit o l in
theorem isLowerSet_mem (σ) : IsLowerSet {r | σ ∈ R r ⊔ J} := fun _ _ u m => sup_le_sup_right (h.anti u) J m

theorem spread_coset (σ) {S : Set ℝ} (m : MeasurableSet S) :
    J.relIndex (R 0) * spread R (S ∩ Ioi 0) (σ • (J : Set D)) = herbrandDerivative R J ({r | σ ∈ R r ⊔ J} ∩ S) := by
  have k := (isLowerSet_mem (J := J) h σ).ordConnected.measurableSet
  rw [herbrandDerivative, withDensity_apply _ (k.inter m), ← Measure.restrict_restrict k, Measure.restrict_restrict m, ← lintegral_indicator k,
    h.descends.spread_apply (o.smul σ).measurableSet, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun r => ?_
  by_cases u : σ ∈ R r ⊔ J
  · obtain ⟨a, x, b, y, rfl⟩ := (h.mem_sup l).1 u
    rw [← map_mul_left_prob (h.compact r) x, Measure.map_apply (by fun_prop) (o.smul _).measurableSet,
      show (a * ·) ⁻¹' ((a * b) • (J : Set D)) = J by ext; simp [mem_smul_set_iff_inv_smul_mem, mul_assoc, J.mul_mem_cancel_left, y]]
    simpa [u] using congr($(smul_restrict_prob h o l r) univ)
  · rw [measure_mono_null (s := σ • (J : Set D)) ?_ (ae_iff.1 (ae_prob (h.compact r)))]
    · simp [u]
    rintro _ ⟨b, y, rfl⟩ x; exact u ((h.mem_sup l).2 ⟨_, x, _, J.inv_mem y, by simp⟩)

theorem lower_eq (σ) : lower R J σ = herbrandDerivative R J {r | σ ∈ R r ⊔ J} := by simpa using! spread_coset h o l σ .univ

theorem mem_iff_le_lower (m : σ ∈ R 0) : σ ∈ R s ⊔ J ↔ .ofReal (psi R J s) ≤ lower R J σ := by
  rw [lower_eq h o l]
  refine ⟨fun u => dpsi_Iic_eq_ofReal_psi h o s ▸ measure_mono ((isLowerSet_mem h σ).Iic_subset u), fun u => h.left_sup (J.isClosed_of_isOpen o) l fun r k => ?_⟩
  obtain p | p := le_or_gt r 0
  · exact Subgroup.mem_sup_left (h.anti p m)
  by_contra n
  have := u.trans (measure_mono (t := Iic r) fun t x => le_of_not_ge fun y => n (isLowerSet_mem h σ y x))
  rw [dpsi_Iic_eq_ofReal_psi h o, ENNReal.ofReal_le_ofReal_iff (psi_pos h o p).le] at this
  exact this.not_gt (h.psi_strictMono o k)

theorem min_lower (σ s) : min (.ofReal (psi R J s)) (lower R J σ) = J.relIndex (R 0) * spread R (Ioc 0 s) (σ • (J : Set D)) := by
  rw [← Iic_inter_Ioi, spread_coset h o l σ measurableSet_Iic, lower_eq h o l, ← dpsi_Iic_eq_ofReal_psi h o]
  obtain u | u := (isLowerSet_mem (J := J) h σ).total (isLowerSet_Iic s)
  · rw [inter_eq_left.2 u, min_eq_right (measure_mono u)]
  · rw [inter_eq_right.2 u, min_eq_left (measure_mono u)]
end

theorem sum_min_lower (h : IsFiltration R) (f : (R 0 : Set D).Finite) (s : ℝ) :
    ∑ σ ∈ f.toFinset, min (.ofReal (psi R ⊥ s)) (lower R ⊥ σ) = Nat.card (R 0) * .ofReal s := by
  have o : IsOpen ((⊥ : Subgroup D) : Set D) := isOpen_singleton_of_finite_mem_nhds 1 (h.isOpen.mem_nhds (one_mem _)) f
  simp [min_lower h o bot_le, ← Finset.mul_sum]
  simp [h.descends.spread_apply f.measurableSet, fun r => prob_of_subset (h.compact r) (h.le r)]

end QuaternionForms.Ram
