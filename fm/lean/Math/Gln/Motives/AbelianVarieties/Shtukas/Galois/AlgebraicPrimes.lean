import Gln.Motives.AbelianVarieties.Shtukas.PrimesAndReadings.AlgebraicPrimes

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory
open MeasureTheory

instance : haar.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
instance : IsProbabilityMeasure haar := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩

instance : haar.IsMulRightInvariant := by
  refine ⟨fun g => ?_⟩
  have : IsProbabilityMeasure (haar.map (· * g)) := ⟨by rw [Measure.map_apply (measurable_mul_const g) .univ]; simp⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

instance : haar.IsInvInvariant := by
  have : IsProbabilityMeasure haar.inv := ⟨by simp⟩
  have : haar.inv.IsHaarMeasure := {}
  exact ⟨Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

theorem finiteIndex_of_isOpen {H : Subgroup GalQ} (h : IsOpen (H : Set GalQ)) : H.FiniteIndex :=
  have := H.quotient_finite_of_isOpen h
  Subgroup.finiteIndex_of_finite_quotient

theorem haar_subgroup {H : Subgroup GalQ} (h : IsOpen (H : Set GalQ)) : haar.real H = (H.index : ℝ)⁻¹ := by
  have := finiteIndex_of_isOpen h
  have := congrArg ENNReal.toReal (H.index_mul_measure h.measurableSet haar)
  exact eq_inv_of_mul_eq_one_right (by simpa [Measure.real] using this)

theorem exists_gal_comp {M : Type*} [Field M] [CharZero M] (σ τ : Qbar →+* M) : ∃ g : GalQ, ∀ x, σ (g x) = τ x := by
  let := σ.toAlgebra
  have : IsScalarTower ℚ Qbar M := .of_algebraMap_eq' (Subsingleton.elim _ _)
  let τ' : Qbar →ₐ[ℚ] M := ⟨τ, fun q => by simp⟩
  exact ⟨τ'.restrictNormal' Qbar, fun x => τ'.restrictNormal_commutes Qbar x⟩

namespace AlgebraicPrime
variable {v w : AlgebraicPrime} {p : ℕ}

theorem zero_or_prime (v : AlgebraicPrime) : v.p = 0 ∨ v.p.Prime := v.spec.imp And.left fun ⟨h, _⟩ => h.out

theorem base_p_eq (p : ℕ) : (base p).p = if p.Prime then p else 0 := (exists_over p).choose_spec

theorem base_p (h : p = 0 ∨ p.Prime) : (base p).p = p := by
  rw [base_p_eq]; rcases h with h | h <;> simp [h]

@[simp] theorem base_p_p (v : AlgebraicPrime) : (base v.p).p = v.p := base_p v.zero_or_prime

theorem exists_complex (h : v.p = 0) : ∃ σ : Qbar →+* ℂ, ∀ x, v.abs x = ‖σ x‖ :=
  (v.spec.resolve_right fun ⟨h', _⟩ => h'.out.ne_zero h).2

theorem exists_padic [hp : Fact p.Prime] (h : v.p = p) : ∃ σ : Qbar →+* ℂ_[p], ∀ x, v.abs x = ‖σ x‖ := by
  subst h
  obtain ⟨_, h⟩ := v.spec.resolve_left fun h => hp.out.ne_zero h.1
  exact h

theorem exists_smul_eq (h : v.p = w.p) : ∃ g : GalQ, g • v = w := by
  have key {M : Type} [NormedField M] [CharZero M] (a : ∃ σ : Qbar →+* M, ∀ x, v.abs x = ‖σ x‖)
      (b : ∃ σ : Qbar →+* M, ∀ x, w.abs x = ‖σ x‖) : ∃ g : GalQ, g • v = w := by
    obtain ⟨σ, hσ⟩ := a
    obtain ⟨τ, hτ⟩ := b
    obtain ⟨g, hg⟩ := exists_gal_comp σ τ
    exact ⟨g.symm, AlgebraicPrime.ext h (AbsoluteValue.ext fun x => by rw [smul_abs, hσ, hτ, ← hg]; rfl)⟩
  rcases w.zero_or_prime with e | e
  · exact key (exists_complex (h.trans e)) (exists_complex e)
  · have := Fact.mk e
    exact key (exists_padic h) (exists_padic rfl)

theorem exists_smul_base (v : AlgebraicPrime) : ∃ g : GalQ, g • base v.p = v := exists_smul_eq v.base_p_p

theorem isNonarchimedean (h : v.p.Prime) : IsNonarchimedean v.abs := fun x y => by
  have := Fact.mk h
  obtain ⟨σ, e⟩ := exists_padic (v := v) rfl
  simp only [e, map_add]
  exact IsUltrametricDist.norm_add_le_max _ _

theorem abs_sub_le_max (h : v.p.Prime) (x y : Qbar) : v.abs (x - y) ≤ max (v.abs x) (v.abs y) := by
  simpa [sub_eq_add_neg] using isNonarchimedean h x (-y)

theorem abs_ratCast (h : v.p.Prime) (q : ℚ) : v.abs q = padicNorm v.p q := by
  have := Fact.mk h
  obtain ⟨σ, e⟩ := exists_padic (v := v) rfl
  rw [e, map_ratCast, ← map_ratCast (algebraMap ℚ_[v.p] ℂ_[v.p]), norm_algebraMap', Padic.eq_padicNorm]

theorem abs_ratCast_infinite (h : v.p = 0) (q : ℚ) : v.abs q = |(q : ℝ)| := by
  obtain ⟨σ, e⟩ := exists_complex h
  rw [e, map_ratCast, Complex.norm_ratCast]

theorem abs_p (h : v.p.Prime) : v.abs v.p = (v.p : ℝ)⁻¹ := by
  simpa [padicNorm.padicNorm_p h.one_lt] using abs_ratCast h v.p

theorem abs_intCast_le (h : v.p.Prime) (n : ℤ) : v.abs n ≤ 1 := by
  have := Fact.mk h
  rw [← Rat.cast_intCast, abs_ratCast h]
  exact mod_cast padicNorm.of_int n

theorem abs_natCast_le (h : v.p.Prime) (n : ℕ) : v.abs n ≤ 1 := by simpa using abs_intCast_le h n

theorem abs_intCast_lt_iff (h : v.p.Prime) (n : ℤ) : v.abs n < 1 ↔ (v.p : ℤ) ∣ n := by
  have := Fact.mk h
  rw [← Rat.cast_intCast, abs_ratCast h, ← padicNorm.int_lt_one_iff]
  norm_cast

theorem abs_intCast_eq_one (h : v.p.Prime) {n : ℤ} (hn : ¬ (v.p : ℤ) ∣ n) : v.abs n = 1 :=
  (abs_intCast_le h n).antisymm (not_lt.1 (mt (abs_intCast_lt_iff h n).1 hn))

theorem abs_natCast_eq_one (h : v.p.Prime) {n : ℕ} (hn : ¬ v.p ∣ n) : v.abs n = 1 := by
  simpa using abs_intCast_eq_one h (n := n) (mod_cast hn)

def valuationRingAtPrime (v : AlgebraicPrime) (h : v.p.Prime) : ValuationSubring Qbar where
  carrier := {x | v.abs x ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' a b := (isNonarchimedean h _ _).trans (max_le a b)
  mul_mem' {x y} a b := (v.abs.map_mul x y).trans_le ((mul_le_of_le_one_left (v.abs.nonneg _) a).trans b)
  neg_mem' := by simp
  mem_or_inv_mem' x := (le_total (v.abs x) 1).imp_right fun h => by simpa using inv_le_one_of_one_le₀ h

@[simp] theorem mem_valuationRingAtPrime {h : v.p.Prime} {x : Qbar} : x ∈ v.valuationRingAtPrime h ↔ v.abs x ≤ 1 := Iff.rfl

theorem abs_le_one (h : v.p.Prime) {x : Qbar} (hx : IsIntegral ℤ x) : v.abs x ≤ 1 := by
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := v.valuationRingAtPrime h) (K := Qbar)).1 hx.tower_top
  exact y.2

theorem measurable_param : Measurable fun x : ℕ × GalQ => x.2 • base x.1 := fun _ h => h

theorem measurable_iff {α : Type*} [MeasurableSpace α] {f : AlgebraicPrime → α} :
    Measurable f ↔ ∀ p, Measurable fun g : GalQ => f (g • base p) :=
  ⟨fun h _ => h.comp (measurable_param.comp measurable_prodMk_left),
    fun h _ hs => measurable_from_prod_countable_right (f := fun x : ℕ × GalQ => f (x.2 • base x.1)) h hs⟩

@[fun_prop] theorem measurable_p : Measurable AlgebraicPrime.p := measurable_iff.2 fun p => measurable_const (a := (base p).p)

theorem measurableSet_p (P : ℕ → Prop) : MeasurableSet {v : AlgebraicPrime | P v.p} := measurable_p (t := {n | P n}) trivial

@[fun_prop] theorem measurable_smul_const (v : AlgebraicPrime) : Measurable fun g : GalQ => g • v := by
  obtain ⟨k, e⟩ := v.exists_smul_base
  rw [← e]
  exact (measurable_iff.1 measurable_id v.p).comp (measurable_mul_const k)

instance : MeasurableConstSMul GalQ AlgebraicPrime :=
  ⟨fun k => measurable_iff.2 fun p => (measurable_smul_const (base p)).comp (measurable_const_mul k)⟩

instance : MeasurableSMul GalQ AlgebraicPrime where
  measurable_smul_const := measurable_smul_const

section LocConst
variable {α β γ : Type*} {f : AlgebraicPrime → α} {f' : AlgebraicPrime → β}

theorem locConst_p (φ : ℕ → α) : LocConst fun v => φ v.p := ⟨⊤, fun _ _ _ => rfl⟩

theorem locConst_const (a : α) : LocConst fun _ => a := ⟨⊤, fun _ _ _ => rfl⟩

theorem locConst_abs (x : Qbar) : LocConst fun v => v.abs x :=
  ⟨⟨MulAction.stabilizer GalQ x, stabilizer_isOpen_of_isIntegral x⟩, fun g hg v =>
    congrArg v.abs (g.symm_apply_eq.2 (Eq.symm hg))⟩

theorem LocConst.map (h : LocConst f) (φ : α → β) : LocConst fun v => φ (f v) :=
  h.imp fun _ h g hg v => congrArg φ (h g hg v)

theorem LocConst.map₂ (h : LocConst f) (h' : LocConst f') (φ : α → β → γ) : LocConst fun v => φ (f v) (f' v) := by
  obtain ⟨H, h⟩ := h
  obtain ⟨H', h'⟩ := h'
  exact ⟨H ⊓ H', fun g hg v => congrArg₂ φ (h g hg.1 v) (h' g hg.2 v)⟩

theorem LocConst.isLocallyConstant (h : LocConst f) (v : AlgebraicPrime) : IsLocallyConstant fun g : GalQ => f (g • v) := by
  obtain ⟨H, h⟩ := h
  refine (IsLocallyConstant.iff_exists_open _).2 fun g => ⟨(· * g⁻¹) ⁻¹' H, H.isOpen.preimage (by fun_prop),
    by simp, fun k hk => ?_⟩
  simpa [mul_smul] using h _ hk (g • v)

theorem LocConst.measurable [MeasurableSpace α] (h : LocConst f) : Measurable f :=
  measurable_iff.2 fun _ s _ => (h.isLocallyConstant _ s).measurableSet

theorem LocConst.measurableSet {P : AlgebraicPrime → Prop} (h : LocConst P) : MeasurableSet {v | P v} :=
  h.measurable.setOf

theorem LocConst.finite_image (h : LocConst f) (S : Finset ℕ) : (f '' {v | v.p ∈ S}).Finite := by
  refine (S.finite_toSet.biUnion fun p _ => (h.isLocallyConstant (base p)).range_finite).subset ?_
  rintro _ ⟨v, hv, rfl⟩
  exact Set.mem_biUnion hv (v.exists_smul_base.imp fun _ => congrArg f)

end LocConst

instance : SigmaFinite countPrimes := by unfold countPrimes; infer_instance

def lawAt (p : ℕ) : Measure AlgebraicPrime := haar.map fun g : GalQ => g • base p

theorem lawAt_apply (p : ℕ) {s : Set AlgebraicPrime} (hs : MeasurableSet s) : lawAt p s = haar {g | g • base p ∈ s} :=
  Measure.map_apply (measurable_smul_const _) hs

instance : IsProbabilityMeasure (lawAt p) := ⟨by simp [lawAt_apply p .univ]⟩

theorem map_haar (v : AlgebraicPrime) : (haar.map fun g : GalQ => g • v) = lawAt v.p := by
  obtain ⟨k, e⟩ := v.exists_smul_base
  conv_rhs => rw [lawAt, ← map_mul_right_eq_self haar k,
    Measure.map_map (measurable_smul_const _) (measurable_mul_const k)]
  simp only [Function.comp_def, mul_smul, e]

theorem ae_lawAt (h : p = 0 ∨ p.Prime) : ∀ᵐ v ∂lawAt p, v.p = p :=
  (ae_map_iff (measurable_smul_const _).aemeasurable (measurableSet_p (· = p))).2 (.of_forall fun _ => base_p h)

open Classical in
theorem volume_apply {s : Set AlgebraicPrime} (hs : MeasurableSet s) :
    volume s = ∑' p : ℕ, if p = 0 ∨ p.Prime then lawAt p s else 0 := by
  refine (Measure.map_apply measurable_param hs).trans ?_
  rw [Measure.prod_apply (measurable_param hs), countPrimes, ← lintegral_indicator .of_discrete, lintegral_count]
  refine tsum_congr fun p => ?_
  rw [lawAt_apply p hs, Set.indicator_apply]
  rfl

theorem volume_restrict (h : p = 0 ∨ p.Prime) : volume.restrict {v : AlgebraicPrime | v.p = p} = lawAt p := by
  ext s hs
  have m := hs.inter (measurableSet_p (· = p))
  rw [Measure.restrict_apply hs, volume_apply m, tsum_eq_single p]
  · simp [h, lawAt_apply _ m, lawAt_apply _ hs, base_p h]
  · intro q ne
    split_ifs with hq
    · simp [lawAt_apply _ m, base_p hq, ne]
    · rfl

theorem volume_over (h : p = 0 ∨ p.Prime) : volume {v : AlgebraicPrime | v.p = p} = 1 := by
  rw [← Measure.restrict_apply_univ, volume_restrict h, measure_univ]

theorem over_eq_empty (h : ¬ (p = 0 ∨ p.Prime)) : {v : AlgebraicPrime | v.p = p} = ∅ :=
  Set.eq_empty_of_forall_notMem fun v (e : v.p = p) => h (e ▸ v.zero_or_prime)

theorem volume_over_le (p : ℕ) : volume {v : AlgebraicPrime | v.p = p} ≤ 1 := by
  by_cases h : p = 0 ∨ p.Prime
  · exact (volume_over h).le
  · simp [over_eq_empty h]

theorem over_finset (S : Finset ℕ) : {v : AlgebraicPrime | v.p ∈ S} = ⋃ p ∈ S, {v : AlgebraicPrime | v.p = p} := by ext; simp

theorem volume_over_finset_le (S : Finset ℕ) : volume {v : AlgebraicPrime | v.p ∈ S} ≤ S.card := by
  rw [over_finset]
  exact (measure_biUnion_finset_le _ _).trans (by simpa using Finset.sum_le_sum (s := S) fun p _ => volume_over_le p)

instance : SigmaFinite (volume : Measure AlgebraicPrime) :=
  ⟨⟨⟨fun p => {v | v.p = p}, fun _ => trivial, fun p => (volume_over_le p).trans_lt ENNReal.one_lt_top,
    by ext; simp⟩⟩⟩

instance : SMulInvariantMeasure GalQ AlgebraicPrime (lawAt p) := by
  refine ⟨fun g s hs => ?_⟩
  rw [lawAt_apply _ hs, lawAt_apply _ (measurable_const_smul g hs)]
  exact measure_preimage_mul haar g {k | k • base p ∈ s}

instance : SMulInvariantMeasure GalQ AlgebraicPrime volume := by
  refine ⟨fun g s hs => ?_⟩
  simp only [volume_apply hs, volume_apply (measurable_const_smul g hs), measure_preimage_smul]

theorem setIntegral_over (v : AlgebraicPrime) {f : AlgebraicPrime → ℝ} (hf : Measurable f) :
    ∫ w in {w | w.p = v.p}, f w = ∫ g, f (g • v) ∂haar := by
  rw [volume_restrict v.zero_or_prime, ← map_haar,
    integral_map (measurable_smul_const v).aemeasurable hf.aestronglyMeasurable]

theorem LocConst.integrableOn {f : AlgebraicPrime → ℝ} (h : LocConst f) (S : Finset ℕ) : IntegrableOn f {v | v.p ∈ S} := by
  obtain ⟨M, hM⟩ := (h.finite_image S).isBounded.exists_norm_le
  exact Measure.integrableOn_of_bounded (M := M) (ne_top_of_le_ne_top (by simp) (volume_over_finset_le S))
    h.measurable.aestronglyMeasurable (ae_restrict_of_forall_mem (measurableSet_p _) fun v hv => hM _ ⟨v, hv, rfl⟩)

theorem Simple.integrable {f : AlgebraicPrime → ℝ} (h : Simple f) : Integrable f := by
  obtain ⟨S, hS⟩ := h.supp
  exact (h.loc.integrableOn S).integrable_of_forall_notMem_eq_zero hS

theorem LocConst.integral_eq_sum {f : AlgebraicPrime → ℝ} (h : LocConst f) {S : Finset ℕ} (hS : ∀ p ∈ S, p = 0 ∨ p.Prime)
    (supp : ∀ v, v.p ∉ S → f v = 0) : ∫ v, f v = ∑ p ∈ S, ∫ g, f (g • base p) ∂haar := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {v | v.p ∈ S}) supp, over_finset,
    integral_biUnion_finset S (fun p _ => measurableSet_p (· = p))]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [← setIntegral_over _ h.measurable, base_p (hS p hp)]
  · exact fun p _ q _ ne => Set.disjoint_left.2 fun v a b => ne (Eq.trans (Eq.symm a) b)
  · exact fun p _ => by simpa using h.integrableOn {p}

end AlgebraicPrime

instance (w : Weight) : IsProbabilityMeasure w.law := by
  refine ⟨?_⟩
  rw [Weight.law, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal w.simple.integrable (.of_forall w.nonneg), w.total, ENNReal.ofReal_one]

end ShtukaTheory
