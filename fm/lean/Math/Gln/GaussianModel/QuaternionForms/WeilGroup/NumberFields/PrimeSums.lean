import Gln.GaussianModel.QuaternionForms.WeilGroup.NumberFields.Conductor
import Gln.GaussianModel.QuaternionForms.WeilGroup.NumberFields.Different
import Gln.GaussianModel.QuaternionForms.WeilGroup.NumberFields.Frobenius

noncomputable section
namespace QuaternionForms.Weil.Numbers
open GaussianFoundations (Flow)
open GaussianFoundations.Motives Conductors Set MeasureTheory WeilGroup MulAction
open scoped ENNReal
variable {T T' : Set GalQ} {V : Subgroup GalQ} {g : GalQ}

scoped instance instMeasurableSpaceGalQ_gaussianModel : MeasurableSpace GalQ := borel _
scoped instance instBorelSpaceGalQ_gaussianModel : BorelSpace GalQ := ⟨rfl⟩

def outside (T : Set GalQ) (g : GalQ) : ℝ≥0∞ := Measure.haarMeasure ⊤ {x | x⁻¹ * (g * x) ∉ T}

theorem measurable_outside (o : IsOpen T) : Measurable (outside T) :=
  measurable_measure_prodMk_left (o.preimage (f := fun x : GalQ × GalQ => x.2⁻¹ * (x.1 * x.2)) (by fun_prop)).measurableSet.compl

theorem outside_comm (a b : GalQ) : outside T (a * b) = outside T (b * a) := by
  rw [outside, ← measure_preimage_mul _ a]; simp [outside, mul_assoc]

theorem outside_add (o : IsOpen T') (g) : outside (T ∪ T') g + outside (T ∩ T') g = outside T g + outside T' g := by
  simp only [outside, mem_union, mem_inter_iff, not_or, not_and_or]
  exact (add_comm ..).trans (measure_union_add_inter _ (o.preimage (f := fun x => x⁻¹ * (g * x)) (by fun_prop)).measurableSet.compl)

theorem moved_eq [Fintype (GalQ ⧸ V)] : (moved V g : ℝ≥0∞) = ∑ x : GalQ ⧸ V, (stabilizer GalQ x : Set GalQ)ᶜ.indicator 1 g := by
  classical
  simp only [indicator, Pi.one_apply, Finset.sum_boole, moved, ← ncard_coe_finset]; congr; ext; simp

theorem outside_eq (o : IsOpen (V : Set GalQ)) (g) : outside V g = (V.index : ℝ≥0∞)⁻¹ * moved V g := by
  have := V.quotient_finite_of_isOpen o
  have := V.finiteIndex_of_finite_quotient
  have coset (x : GalQ ⧸ V) : QuotientGroup.mk ⁻¹' {x} = (x.out⁻¹ * ·) ⁻¹' V := by ext; simp [← QuotientGroup.eq, eq_comm]
  have vol := ENNReal.eq_inv_of_mul_eq_one_left ((mul_comm ..).trans ((V.index_mul_measure o.measurableSet (.haarMeasure ⊤)).trans Measure.haarMeasure_self))
  refine Eq.trans (congrArg (Measure.haarMeasure (G := GalQ) ⊤) ?_) ((sum_measure_preimage_singleton (toFinite (fixedBy (GalQ ⧸ V) g)ᶜ).toFinset (f := QuotientGroup.mk)
    fun x _ => coset x ▸ (o.preimage (continuous_const_mul _)).measurableSet).symm.trans ?_)
  · ext; simp [← QuotientGroup.eq, eq_comm]
  · simp only [coset, measure_preimage_mul, vol, Finset.sum_const, nsmul_eq_mul', moved, ← ncard_eq_toFinset_card]

structure IsTerm (p : ℕ) (I : Subgroup GalQ) (ν : ℝ → Measure GalQ) : Prop where
  closed : IsClosed (I : Set GalQ)
  le : I ≤ GaussianFoundations.Motives.inertia p
  finite (r) : IsFiniteMeasure (ν r)
  mem (r) : ∀ᵐ g ∂ν r, g ∈ I
  measurable {V : Subgroup GalQ} : IsOpen (V : Set GalQ) → Measurable fun r => ∫⁻ g, moved V g ∂ν r
  discr (F : IntermediateField ℚ Qbar) [NumberField F] : ∫⁻ r in Ioi 0, ∫⁻ g, moved F.fixingSubgroup g ∂ν r = (NumberField.discr F).natAbs.factorization p

theorem exists_term {p : ℕ} [Fact p.Prime] (ι : Qbar →ₐ[ℚ] PadicAlgCl p) : ∃ ν, IsTerm p ((ramificationGroup p 0).map (res ι)) ν ∧
    ∀ r (U : Subgroup (WeilGroup p)) X, IsOpen (U : Set (WeilGroup p)) → IsClosed X → (∀ w ∈ ramificationGroup p 0, res ι w ∈ X ↔ w ∉ U) →
      ν r X = 1 - (U.relIndex (ramificationGroup p r) : ℝ≥0∞)⁻¹ := by
  have f := Local.isFiltration_ram p
  choose ν fin e using fun r => show ∃ ν : Measure GalQ, IsFiniteMeasure ν ∧ ∀ (U : Subgroup (WeilGroup p)) X, IsOpen (U : Set (WeilGroup p)) → MeasurableSet X →
      (∀ w ∈ ramificationGroup p 0, res ι w ∈ X ↔ w ∉ U) → ν X = 1 - (U.relIndex (ramificationGroup p r) : ℝ≥0∞)⁻¹ by
    borelize ↥(ramificationGroup p r)
    have : CompactSpace (ramificationGroup p r) := isCompact_iff_compactSpace.1 (f.compact r)
    have : IsProbabilityMeasure (.haarMeasure ⊤ : Measure (ramificationGroup p r)) := ⟨Measure.haarMeasure_self⟩
    refine ⟨.map (fun w : ramificationGroup p r => res ι w) (.haarMeasure ⊤), inferInstance, fun U X o m e => ?_⟩
    have : (U.subgroupOf (ramificationGroup p r)).FiniteIndex := ⟨f.index_ne o r⟩
    have k := (Subgroup.subgroupOf_isOpen (ramificationGroup p r) U o).measurableSet
    rw [Measure.map_apply (Continuous.measurable (by fun_prop)) m, Subgroup.relIndex,
      ← ENNReal.eq_inv_of_mul_eq_one_left ((mul_comm ..).trans ((Subgroup.index_mul_measure _ k (.haarMeasure ⊤)).trans measure_univ)), ← prob_compl_eq_one_sub k]
    exact congrArg _ (Set.ext fun w => e w (f.le r w.2))
  have c : IsClosed ((ramificationGroup p 0).map (res ι) : Set GalQ) := ((f.compact 0).image (continuous_res ι)).isClosed
  have stab {V : Subgroup GalQ} (o : IsOpen (V : Set GalQ)) (x : GalQ ⧸ V) := have := QuotientGroup.discreteTopology o; stabilizer_isOpen GalQ x
  have sum {V : Subgroup GalQ} (o : IsOpen (V : Set GalQ)) : ∃ _ : Fintype (GalQ ⧸ V), ∀ r, ∫⁻ g, moved V g ∂ν r =
      ∑ x : GalQ ⧸ V, (1 - (((stabilizer GalQ x).comap (res ι)).relIndex (ramificationGroup p r) : ℝ≥0∞)⁻¹) := by
    let _ := @Fintype.ofFinite _ (V.quotient_finite_of_isOpen o)
    refine ⟨‹_›, fun r => ?_⟩
    have m x := (stab o x).measurableSet.compl
    simp only [moved_eq]
    rw [lintegral_finsetSum _ fun x _ => measurable_one.indicator (m x)]
    exact Finset.sum_congr rfl fun x _ => (lintegral_indicator_one (m x)).trans (e r _ _ ((stab o x).preimage (continuous_res ι)) (m x) fun _ _ => .rfl)
  have meas {V : Subgroup GalQ} (o : IsOpen (V : Set GalQ)) : Measurable fun r => 1 - ((V.comap (res ι)).relIndex (ramificationGroup p r) : ℝ≥0∞)⁻¹ := by
    have := (relIndex_ram (U := V.comap (res ι)) (o.preimage (continuous_res ι))).measurable; fun_prop
  refine ⟨ν, ⟨c, ?_, fin, fun r => ?_, fun o => ?_, fun F _ => ?_⟩, fun r U X o c => e r U X o c.measurableSet⟩
  · exact Subgroup.map_le_iff_le_comap.2 fun w m => res_mem_inertia ι m.1
  · exact (e r ⊤ _ isOpen_univ c.measurableSet.compl fun w m => iff_of_false (not_not.2 ⟨w, m, rfl⟩) (by simp)).trans (by simp)
  · obtain ⟨_, e⟩ := sum o
    simpa only [e] using Finset.measurable_sum _ fun x _ => meas (stab o x)
  · obtain ⟨_, e⟩ := sum F.fixingSubgroup_isOpen
    simpa only [e, discr_eq ι F] using lintegral_finsetSum _ fun x _ => meas (stab F.fixingSubgroup_isOpen x)

variable {Z : Flow} (κ : Measure Z) (γ : Z →ₜ* GalQ) (ν : Nat.Primes → ℝ → Measure GalQ)

structure Agree (T : Set GalQ) : Prop where
  isOpen : IsOpen T
  measurable (p) : Measurable fun r => ∫⁻ g, outside T g ∂ν p r
  finite : ∫⁻ z in Z.pos ⁻¹' {0}, outside T (γ z) ∂κ ≠ ⊤
  eq : ∫⁻ z in Z.pos ⁻¹' {0}, outside T (γ z) ∂κ = ∑' p : Nat.Primes, .ofReal (Real.log p) * ∫⁻ r in Ioi 0, ∫⁻ g, outside T g ∂ν p r

variable {κ γ ν}

theorem Agree.union [∀ p r, IsFiniteMeasure (ν p r)] (a : Agree κ γ ν T) (b : Agree κ γ ν T') (c : Agree κ γ ν (T ∩ T')) : Agree κ γ ν (T ∪ T') := by
  have add {X : Type} [MeasurableSpace X] (μ : Measure X) {f : X → GalQ} (m : Measurable f) :
      ∫⁻ x, outside (T ∪ T') (f x) ∂μ + ∫⁻ x, outside (T ∩ T') (f x) ∂μ = ∫⁻ x, outside T (f x) ∂μ + ∫⁻ x, outside T' (f x) ∂μ := by
    simp only [← lintegral_add_right _ ((measurable_outside c.isOpen).fun_comp m), ← lintegral_add_right _ ((measurable_outside b.isOpen).fun_comp m), outside_add b.isOpen]
  have ours := add (κ.restrict (Z.pos ⁻¹' {0})) (map_continuous γ).measurable
  replace add p r := add (ν p r) measurable_id'
  refine ⟨a.isOpen.union b.isOpen, fun p => ?_, (ENNReal.add_ne_top.1 (ours ▸ ENNReal.add_ne_top.2 ⟨a.finite, b.finite⟩)).1, (ENNReal.add_left_inj c.finite).1 ?_⟩
  · convert ((a.measurable p).add (b.measurable p)).sub (c.measurable p) using 2 with r
    exact ENNReal.eq_sub_of_add_eq (IsFiniteMeasure.lintegral_lt_top_of_bounded_to_ennreal _
      ⟨1, fun _ => (measure_mono (subset_univ _)).trans Measure.haarMeasure_self.le⟩).ne (add p r)
  rw [ours, a.eq, b.eq, c.eq]
  simp only [← ENNReal.tsum_add, ← mul_add, ← lintegral_add_right _ (b.measurable _), ← lintegral_add_right _ (c.measurable _), add]

theorem agree_subgroup {𝓔 S} (h : Setting 𝓔 κ S γ) {I : Nat.Primes → _} (t : ∀ p : Nat.Primes, IsTerm p (I p) (ν p)) (o : IsOpen (V : Set GalQ)) : Agree κ γ ν V := by
  have := V.quotient_finite_of_isOpen o
  have ne : (V.index : ℝ≥0∞)⁻¹ ≠ ⊤ := by simpa using V.index_ne_zero_of_finite
  obtain ⟨F, _, rfl⟩ := exists_fixed o
  refine ⟨o, fun p => ?_, ?_, ?_⟩ <;> simp only [outside_eq o, lintegral_const_mul' _ _ ne, lintegral_moved h, (t _).discr]
  · exact ((t p).measurable o).const_mul _
  · finiteness
  simp only [mul_left_comm (ENNReal.ofReal _), ENNReal.tsum_mul_left]
  generalize Int.natAbs _ = n
  rw [Real.log_nat_eq_sum_factorization n, Finsupp.sum, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine congrArg _ (Eq.trans ?_ (Nat.Primes.coe_nat_injective.tsum_eq (f := fun p : ℕ => ENNReal.ofReal (Real.log p) * n.factorization p) fun p m =>
    ⟨⟨p, by_contra fun k => by simp [k] at m⟩, rfl⟩).symm)
  rw [tsum_eq_sum (s := n.factorization.support) fun p m => by simp [Finsupp.notMem_support_iff.1 m]]
  simp [ENNReal.ofReal_mul, Nat.cast_comm (α := ℝ≥0∞)]

end QuaternionForms.Weil.Numbers
