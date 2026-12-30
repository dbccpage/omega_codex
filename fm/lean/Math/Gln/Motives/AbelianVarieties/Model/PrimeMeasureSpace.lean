import Gln.Motives.AbelianVarieties.Shtukas.Galois.AlgebraicPrimes

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.ModelOverPrimes
open MeasureTheory Filter

theorem exists_finset {α : Type*} {f : AlgebraicPrime → α} (h : AlgebraicPrime.LocConst f) (p : ℕ) :
    ∃ s : Finset Qbar, ∀ v w : AlgebraicPrime, v.p = p → w.p = p → (∀ x ∈ s, v.abs x = w.abs x) → f v = f w := by
  let b := AlgebraicPrime.base p
  have cl : IsClosed {g : GalQ × GalQ | f (g.1 • b) ≠ f (g.2 • b)} := by
    have l := h.isLocallyConstant b
    have := ((l.comp_continuous continuous_fst).prodMk (l.comp_continuous continuous_snd)) {x | x.1 = x.2}
    exact this.isClosed_compl
  obtain ⟨s, hs⟩ := cl.isCompact.elim_finite_subcover (fun x : Qbar => {g : GalQ × GalQ | (g.1 • b).abs x ≠ (g.2 • b).abs x})
    (fun x => by
      have l := ((AlgebraicPrime.locConst_abs x).isLocallyConstant b).continuous
      exact isOpen_ne_fun (l.comp continuous_fst) (l.comp continuous_snd))
    fun g n => by
      by_contra c
      simp only [Set.mem_iUnion, not_exists] at c
      exact n (congrArg f (AlgebraicPrime.ext rfl (AbsoluteValue.ext fun x => not_not.1 (c x))))
  refine ⟨s, fun v w hv hw e => by_contra fun n => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g : GalQ, g • b = v := by subst hv; exact v.exists_smul_base
  obtain ⟨g', rfl⟩ : ∃ g : GalQ, g • b = w := by subst hw; exact w.exists_smul_base
  obtain ⟨x, m, c⟩ := Set.mem_iUnion₂.1 (hs (a := (g, g')) n)
  exact c (e x m)

instance : Countable Qbar := Set.countable_univ_iff.1 <|
  (Algebraic.countable ℚ Qbar).mono fun x _ => Algebra.IsAlgebraic.isAlgebraic x

instance : PolishSpace GalQ := by
  obtain ⟨e, he⟩ := exists_injective_nat Qbar
  have c : Continuous fun (g : GalQ) (x : Qbar) => e (g x) := continuous_pi fun x => by
    let _ : TopologicalSpace Qbar := ⊥
    have : DiscreteTopology Qbar := ⟨rfl⟩
    have : ContinuousSMul GalQ Qbar := continuousSMul_iff_stabilizer_isOpen.2 fun x => stabilizer_isOpen_of_isIntegral x
    exact continuous_of_discreteTopology.comp (continuous_id.smul (continuous_const (y := x)))
  exact (c.isClosedEmbedding fun g h q => AlgEquiv.ext fun x => he (congrFun q x)).polishSpace

theorem measurableSpace_eq : (inferInstance : MeasurableSpace AlgebraicPrime) = .generateFrom {s | AlgebraicPrime.LocConst (· ∈ s)} := by
  have le : MeasurableSpace.generateFrom {s : Set AlgebraicPrime | AlgebraicPrime.LocConst (· ∈ s)} ≤ (inferInstance : MeasurableSpace AlgebraicPrime) :=
    MeasurableSpace.generateFrom_le fun s h => AlgebraicPrime.LocConst.measurableSet h
  have m := AlgebraicPrime.measurable_param.mono le_rfl le
  let M : MeasurableSpace AlgebraicPrime := .generateFrom {s | AlgebraicPrime.LocConst (· ∈ s)}
  have k {α : Type} [MeasurableSpace α] {f : AlgebraicPrime → α} (h : AlgebraicPrime.LocConst f) : Measurable[M] f :=
    fun s _ => MeasurableSpace.measurableSet_generateFrom (h.map (· ∈ s))
  have φ : Measurable[M] fun v : AlgebraicPrime => (v.p, fun x => v.abs x) :=
    (k (AlgebraicPrime.locConst_p id)).prodMk (measurable_pi_iff.2 fun x => k (AlgebraicPrime.locConst_abs x))
  have : MeasurableSpace.CountablySeparated AlgebraicPrime := by
    obtain ⟨S, c, ms, sep⟩ := exists_countable_separating (ℕ × (Qbar → ℝ)) MeasurableSet Set.univ
    refine ⟨⟨_, c.image ((fun v : AlgebraicPrime => (v.p, fun x => v.abs x)) ⁻¹' ·), by rintro _ ⟨s, h, rfl⟩; exact φ (ms s h), fun v _ w _ h => ?_⟩⟩
    have := sep _ trivial _ trivial fun s m => h _ ⟨s, m, rfl⟩
    exact AlgebraicPrime.ext (congrArg Prod.fst this) (AbsoluteValue.ext (congrFun (congrArg Prod.snd this)))
  exact Measurable.map_measurableSpace_eq m fun v => v.exists_smul_base.elim fun g e => ⟨(v.p, g), e⟩

theorem exists_section : ∃ s : AlgebraicPrime → GalQ, Measurable s ∧ ∀ v, s v • AlgebraicPrime.base v.p = v := by
  classical
  obtain ⟨e, ce, ie⟩ : ∃ e : GalQ → ℝ, Continuous e ∧ Function.Injective e := by
    obtain ⟨n, hn⟩ := exists_surjective_nat (Qbar × Qbar)
    let _ : TopologicalSpace Qbar := ⊥
    have : DiscreteTopology Qbar := ⟨rfl⟩
    have : ContinuousSMul GalQ Qbar := continuousSMul_iff_stabilizer_isOpen.2 fun x => stabilizer_isOpen_of_isIntegral x
    refine ⟨fun g => cantorSetHomeomorphNatToBool.symm fun k => decide (g (n k).1 = (n k).2), ?_, fun g h q => ?_⟩
    · exact continuous_subtype_val.comp (Homeomorph.continuous _ |>.comp (continuous_pi fun k =>
        (continuous_of_discreteTopology (f := fun x : Qbar => decide (x = (n k).2))).comp
          (continuous_id.smul (continuous_const (y := (n k).1)))))
    · refine AlgEquiv.ext fun x => ?_
      obtain ⟨k, hk⟩ := hn (x, h x)
      simpa [hk] using congrFun (Homeomorph.injective _ (Subtype.ext q)) k
  let K (v : AlgebraicPrime) := {g : GalQ | g • AlgebraicPrime.base v.p = v}
  have cp (v) : IsCompact (K v) := IsClosed.isCompact <| by
    have : K v = ⋂ x, {g : GalQ | (g • AlgebraicPrime.base v.p).abs x = v.abs x} := Set.ext fun g =>
      ⟨fun (h : _ = _) => Set.mem_iInter.2 fun x => congrArg (fun u : AlgebraicPrime => u.abs x) h,
        fun h => AlgebraicPrime.ext v.base_p_p (AbsoluteValue.ext (Set.mem_iInter.1 h))⟩
    exact this ▸ isClosed_iInter fun x => ((AlgebraicPrime.locConst_abs x).isLocallyConstant _).isClosed_fiber _
  choose s m eq using fun v => ((cp v).image ce).sInf_mem (Set.Nonempty.image _ v.exists_smul_base)
  refine ⟨s, (ce.isClosedEmbedding ie).measurableEmbedding.measurable_comp_iff.1 ?_, m⟩
  have : Measurable fun x : ℕ × GalQ => e (s (x.2 • AlgebraicPrime.base x.1)) := measurable_from_prod_countable_right fun p => by
    refine Continuous.measurable (((cp (AlgebraicPrime.base p)).continuous_sInf (f := fun g h : GalQ => e (g * h))
      (ce.comp continuous_mul)).congr fun g => ?_)
    rw [eq, ← Set.image_image e (g * ·), Set.image_mul_left]
    congr 2
    ext h
    change (g⁻¹ * h) • _ = _ ↔ h • AlgebraicPrime.base (AlgebraicPrime.base p).p = _
    rw [mul_smul, inv_smul_eq_iff]
  exact fun _ h => this h

def sec : AlgebraicPrime → GalQ := exists_section.choose
theorem measurable_sec : Measurable sec := exists_section.choose_spec.1
theorem sec_smul (v : AlgebraicPrime) : sec v • AlgebraicPrime.base v.p = v := exists_section.choose_spec.2 v

def anchorOf (v : AlgebraicPrime) (h : GalQ) : GalQ := sec v * h⁻¹ * sec (h • AlgebraicPrime.base v.p)

theorem anchorOf_smul (v : AlgebraicPrime) (h : GalQ) : anchorOf v h • AlgebraicPrime.base v.p = v := by
  have := sec_smul (h • AlgebraicPrime.base v.p)
  rw [AlgebraicPrime.smul_p, v.base_p_p] at this
  rw [anchorOf, mul_smul, this, mul_smul, inv_smul_smul, sec_smul]

theorem measurePreserving_anchorOf : MeasurePreserving (fun x : AlgebraicPrime × GalQ => (x.1.p, anchorOf x.1 x.2))
    (volume.prod haar) (countPrimes.prod haar) := by
  have mp : Measurable fun x : AlgebraicPrime × GalQ => x.1.p := AlgebraicPrime.measurable_p.comp measurable_fst
  have m : Measurable fun x : AlgebraicPrime × GalQ => (x.1.p, anchorOf x.1 x.2) := mp.prodMk <|
    ((measurable_sec.comp measurable_fst).mul measurable_snd.inv).mul
      (measurable_sec.comp (AlgebraicPrime.measurable_param.comp (mp.prodMk measurable_snd)))
  have a := ((AlgebraicPrime.measurable_param.measurePreserving (countPrimes.prod haar)).prod (.id haar)).comp
    (measurePreserving_prodAssoc countPrimes haar haar).symm
  let t (p : ℕ) (g : GalQ) := sec (g • AlgebraicPrime.base p)
  have mt : Measurable fun x : ℕ × GalQ => t x.1 x.2 := measurable_sec.comp AlgebraicPrime.measurable_param
  have good : ∀ᵐ p ∂countPrimes, (AlgebraicPrime.base p).p = p := (ae_restrict_mem .of_discrete).mono fun _ => AlgebraicPrime.base_p
  have b : MeasurePreserving (fun x : ℕ × GalQ × GalQ => (x.1, t x.1 x.2.1 * x.2.2⁻¹ * t x.1 x.2.2))
      (countPrimes.prod (haar.prod haar)) (countPrimes.prod haar) := by
    refine (MeasurePreserving.id countPrimes).skew_product (g := fun p (x : GalQ × GalQ) => t p x.1 * x.2⁻¹ * t p x.2)
      (((mt.comp (measurable_fst.prodMk measurable_snd.fst)).mul measurable_snd.snd.inv).mul
        (mt.comp (measurable_fst.prodMk measurable_snd.snd))) (good.mono fun p hp => ?_)
    have mt : Measurable (t p) := mt.comp measurable_prodMk_left
    have skew {d : GalQ → GalQ} (md : Measurable d) :
        MeasurePreserving (fun x : GalQ × GalQ => (x.1, x.2 * d x.1)) (haar.prod haar) (haar.prod haar) :=
      (MeasurePreserving.id haar).skew_product (g := fun g h => h * d g) (measurable_snd.mul (md.comp measurable_fst))
        (.of_forall fun g => map_mul_right_eq_self _ _)
    refine Eq.trans (congrArg (Measure.map · _) (funext fun x => ?_)) (((measurePreserving_snd.comp
      (skew (measurable_inv.mul mt))).comp Measure.measurePreserving_swap).comp (skew (mt.inv.mul measurable_id))).map_eq
    have : t p (x.2 * ((t p x.1)⁻¹ * x.1)) = t p x.2 := congrArg sec <| by
      have := sec_smul (x.1 • AlgebraicPrime.base p)
      rw [AlgebraicPrime.smul_p, hp] at this
      rw [mul_smul, mul_smul, inv_smul_eq_iff.2 this.symm]
    change _ = x.1 * ((x.2 * ((t p x.1)⁻¹ * x.1))⁻¹ * t p (x.2 * ((t p x.1)⁻¹ * x.1)))
    rw [this]; group
  refine ⟨m, ?_⟩
  rw [← b.map_eq, ← show _ = (volume : Measure AlgebraicPrime).prod haar from a.map_eq, Measure.map_map m a.1]
  refine Measure.map_congr ((Measure.quasiMeasurePreserving_fst.ae good).mono fun x h => ?_)
  change ((AlgebraicPrime.base x.1).p, _ * _ * sec (_ • AlgebraicPrime.base (AlgebraicPrime.base x.1).p)) = _
  rw [h]; rfl

end ShtukaTheory.ModelOverPrimes
