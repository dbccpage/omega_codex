import Gln.Reciprocity.FontaineMazur.Local.Kernel.TameDivisors
import Gln.Reciprocity.FontaineMazur.Zeros.Spectrum.Projector

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice

namespace FontaineMazurTheory.Local.Kernel

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {G : Ground Λ} {V : Places P law} {Q Q' : Form K} {d : ℝ} {S : (Pt K → ℝ) → G.Sub} {n p : ℕ}

def lawFrom (law : FrobeniusLaw K) (n : ℕ) : FrobeniusLaw K where
  bad := law.bad ∪ .range n
  measure p := if n ≤ p then law.measure p else 0
  measure_univ p := by by_cases h : n ≤ p <;> simp [h, law.measure_univ]
  equidistributed := by
    obtain ⟨X, top, h⟩ := law.equidistributed
    refine ⟨X, top, fun D cont cpt => (h D cont cpt).congr' ?_⟩
    obtain ⟨R, -, near⟩ := exists_livesNear cpt
    filter_upwards [(eventually_all_finset (.range n)).2 fun p _ => top.eventually_gt_atTop (R + log (p : ℕ))] with i hi
    refine tsum_congr fun p => ?_
    by_cases h : n ≤ p
    · simp [h]
    have (g : K) : D ((Pt.frob p g)⁻¹ * .central (X i)) = 0 :=
      near.eq_zero (lt_of_lt_of_le (by simp; linarith [hi p (by simpa using h)]) (le_abs_self _))
    simp [this]

theorem good_lawFrom : (lawFrom law n).Good p ↔ law.Good p ∧ n ≤ p := by simp [FrobeniusLaw.Good, lawFrom, and_assoc]

theorem exists_placesFrom (V : Places P law) (n : ℕ) : ∃ W : Places P (lawFrom law n), ∀ p, n ≤ p → W.above p = V.above p := by
  have key p : ∃ c : Chart Λ ((lawFrom law n).weighted p), n ≤ p → c.toFun = (V.chart p).toFun := by
    by_cases h : n ≤ p
    · rw [show (lawFrom law n).weighted p = law.weighted p by simp [FrobeniusLaw.weighted, lawFrom, h]]
      exact ⟨_, fun _ => rfl⟩
    · exact ⟨⟨0, by simp, by simp, by simp, by simp [FrobeniusLaw.weighted, lawFrom, h]⟩, fun h' => (h h').elim⟩
  choose c hc using key
  exact ⟨⟨c, fun h => by rw [hc _ (good_lawFrom.1 h).2, V.chart_one (good_lawFrom.1 h).1]⟩,
    fun p h => funext fun _ => congrFun (hc p h) _⟩

theorem isCurve_from {W : Places P (lawFrom law n)} (e : ∀ p, n ≤ p → W.above p = V.above p) (h : IsCurve V Q d S) :
    IsCurve W Q d S :=
  ⟨⟨h.pos, h.dim_eq, h.isBaseCurve, h.map_sup, h.val_sub_le, fun good => by
    rw [e _ (good_lawFrom.1 good).2]; exact h.fermat (good_lawFrom.1 good).1⟩, h.deg_eq, h.slopesLE⟩

variable {K' : Type} [Group K'] [SheetGroup K'] {D E f : Pt K' → ℝ}

variable (K K') in
structure Onto where
  hom : K →* K'
  continuous : Continuous hom
  surjective : Function.Surjective hom

namespace Onto

variable (ϖ : Onto K K')

def lower : Pt K →* Pt K' := .mk' (fun x => ⟨x.u, ϖ.hom x.sheet⟩) fun _ _ => by ext <;> simp

def up (D : Pt K' → ℝ) (x : Pt K) : ℝ := D (ϖ.lower x)

@[simp] theorem frequency_lower (x : Pt K) : (ϖ.lower x).freq = x.freq := rfl

theorem continuous_lower : Continuous ϖ.lower := Pt.continuous_mk Pt.continuous_u (ϖ.continuous.comp Pt.continuous_sheet)

theorem surjective_lower : Function.Surjective ϖ.lower := fun x =>
  have ⟨k, h⟩ := ϖ.surjective x.sheet
  ⟨⟨x.u, k⟩, Pt.ext rfl h⟩

theorem isQuotientMap : IsQuotientMap ϖ.lower :=
  (ϖ.lower.isOpenMap_of_sigmaCompact ϖ.surjective_lower ϖ.continuous_lower).isQuotientMap ϖ.continuous_lower ϖ.surjective_lower

theorem measurePreserving : MeasurePreserving ϖ.lower :=
  have h : MeasurePreserving ϖ.hom := MonoidHom.measurePreserving ϖ.continuous ϖ.surjective (by simp)
  (Pt.measurePreserving.comp ((MeasurePreserving.id volume).prod h)).comp (Pt.measurePreserving.symm Pt.measurableProd)

theorem deg_up (h : Integrable D) : deg (ϖ.up D) = deg D := by
  have := integral_map (μ := volume) (f := D) ϖ.continuous_lower.aemeasurable (by rw [ϖ.measurePreserving.map_eq]; exact h.1)
  rw [ϖ.measurePreserving.map_eq] at this
  exact this.symm

theorem isDivisor (h : IsDivisor D) : IsDivisor (ϖ.up D) :=
  ⟨fun _ => h.nonneg _, ϖ.measurePreserving.integrable_comp_of_integrable h.integrable⟩

theorem hasCompactSupport (h : HasCompactSupport D) : HasCompactSupport (ϖ.up D) :=
  have ⟨R, _, near⟩ := exists_livesNear h
  LivesNear.hasCompactSupport (u := 0) (R := R) fun x => near (ϖ.lower x)

theorem isBump (h : IsBump D) : IsBump (ϖ.up D) :=
  ⟨fun _ => h.nonneg _, h.continuous.comp ϖ.continuous_lower, ϖ.hasCompactSupport h.hasCompactSupport⟩

theorem mem_tsupport {x : Pt K} (h : x ∈ tsupport (ϖ.up D)) : ϖ.lower x ∈ tsupport D :=
  ϖ.continuous_lower.closure_preimage_subset (Function.support D) h

theorem off (h : Off D) : Off (ϖ.up D) := ⟨ϖ.isBump h.1, fun mem => h.one_notMem (by simpa using ϖ.mem_tsupport mem)⟩

theorem exceeds (h : Exceeds E f D) : Exceeds (ϖ.up E) (ϖ.up f) (ϖ.up D) := fun φ hφ x hx => by
  simpa [up] using h _ (ϖ.mem_tsupport hφ) _ (ϖ.mem_tsupport hx)

theorem admissible (h : Admissible d D) : Admissible d (ϖ.up D) := h.imp fun _ ⟨i, le, lt⟩ => ⟨i, fun x => le (ϖ.lower x), lt⟩

open scoped Matrix.Norms.Operator in
theorem smooth_entry (i j) : Smooth fun x : Pt K => SheetGroup.rep (ϖ.hom x.sheet) i j := by
  obtain ⟨g, hg, e⟩ := Zeros.Spectrum.isSmoothInEntries_hom (SheetGroup.rep.comp ϖ.hom) (SheetGroup.continuous_rep.comp ϖ.continuous)
  exact ⟨fun a => g a.2 i j, (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff.comp (hg.comp contDiff_snd),
    fun x => congrFun₂ (e x.sheet) i j⟩

theorem isTest (h : IsTest D) : IsTest (ϖ.up D) := by
  obtain ⟨F, hF, e⟩ := h.smooth
  choose g hg eg using ϖ.smooth_entry
  exact ⟨⟨fun a => F (a.1, fun i j => g i j a), hF.comp (contDiff_fst.prodMk (contDiff_pi.2 fun i => contDiff_pi.2 (hg i))),
    fun x => (e _).trans (congrArg F (Prod.ext rfl (funext₂ fun i j => eg i j x)))⟩, ϖ.hasCompactSupport h.hasCompactSupport⟩

theorem isTestDivisor (h : IsTestDivisor D) : IsTestDivisor (ϖ.up D) := ⟨ϖ.isTest h.1, fun _ => h.nonneg _⟩

theorem up_left (g : Pt K) (D : Pt K' → ℝ) : ϖ.up (left (ϖ.lower g) D) = left g (ϖ.up D) := by ext; simp [up]

theorem up_right (g : Pt K) (D : Pt K' → ℝ) : ϖ.up (right (ϖ.lower g) D) = right g (ϖ.up D) := by ext; simp [up]

theorem exists_form (Q : Form K) : ∃ R : Form K', ∀ {D}, IsTest D → ∀ x, R D (ϖ.lower x) = Q (ϖ.up D) x := by
  obtain ⟨R, e⟩ : ∃ R : (Pt K' → ℝ) → Pt K' → ℝ, ∀ {D}, IsTest D → ∀ x, R D (ϖ.lower x) = Q (ϖ.up D) x :=
    ⟨fun D x => Q (ϖ.up (right x D)) 1, fun h x => by simp only [up_right, Q.map_right (ϖ.isTest h), one_mul]⟩
  have all {p : Pt K' → Prop} := (ϖ.surjective_lower.forall (p := p)).2
  have cont {D} (h : IsTest D) : Continuous (R D) :=
    ϖ.isQuotientMap.continuous_iff.2 ((Q.continuous (ϖ.isTest h)).congr fun x => (e h x).symm)
  have prod {D D'} (h : IsTest D) (h' : IsTest D') : ∫ x, R D x * D' x = ∫ x, Q (ϖ.up D) x * ϖ.up D' x := by
    simp only [← e h]; exact (ϖ.deg_up (h'.integrable_mul (cont h))).symm
  refine ⟨⟨R, fun h h' => all fun x => ?_, fun h a => all fun x => ?_, cont, fun h => all fun g => all fun x => ?_,
    fun h => all fun g => all fun x => ?_, fun h h' => ?_, fun h => all fun x => ?_⟩, e⟩
  · rw [e h, e h', e (h.add h')]; exact Q.map_add (ϖ.isTest h) (ϖ.isTest h') x
  · rw [e h, e (h.smul a)]; exact Q.map_smul (ϖ.isTest h) a x
  · rw [← map_mul, e h, e (h.left _), up_left, Q.map_left (ϖ.isTest h), frequency_lower]
  · rw [← map_mul, e h, e (h.right _), up_right, Q.map_right (ϖ.isTest h)]
  · rw [prod h h', prod h' h, Q.symm (ϖ.isTest h) (ϖ.isTest h')]
  · rw [e (isTest_base h)]; exact Q.map_base h x

theorem isCurve {law' : FrobeniusLaw K'} {W : Places P law'} {R : Form K'}
    (e : ∀ {D}, IsTest D → ∀ x, R D (ϖ.lower x) = Q (ϖ.up D) x)
    (agree : ∀ {p}, law'.Good p → law.Good p ∧ ∀ A, MeasurableSet A → W.above p A = V.above p (ϖ.hom ⁻¹' A))
    (h : IsCurve V Q d S) : IsCurve W R d fun D => S (ϖ.up D) where
  pos := h.pos
  dim_eq := h.dim_eq
  isBaseCurve := h.isBaseCurve
  map_sup hD hD' := h.map_sup (ϖ.isDivisor hD) (ϖ.isDivisor hD')
  val_sub_le hD hD' le := by
    rw [← ϖ.deg_up hD.integrable, ← ϖ.deg_up hD'.integrable]
    exact h.val_sub_le (ϖ.isDivisor hD) (ϖ.isDivisor hD') fun _ => le _
  fermat {p j _ A _ _ _} good hj hδ hA hL hD hD' adm dom := by
    rw [(agree good).2 A hA]
    refine h.fermat (agree good).1 hj hδ (ϖ.continuous.measurable hA) (ϖ.isDivisor hL) (ϖ.isDivisor hD) (ϖ.isDivisor hD')
      (ϖ.admissible adm) fun g hg x hx => ?_
    have := dom _ hg _ hx
    rwa [show Pt.frob p (ϖ.hom g) = ϖ.lower (Pt.frob p g) from rfl, ← map_zpow, ← map_mul] at this
  deg_eq {D} hD adm := by
    have weight : wt (ϖ.up D) = wt D := ϖ.deg_up hD.integrable_wt
    have prod : Q.prod (ϖ.up D) (ϖ.up D) = R.prod D D := by
      simp only [Form.prod, ← e hD.1]; exact ϖ.deg_up (hD.integrable_mul (R.continuous hD.1))
    rw [h.deg_eq (ϖ.isTestDivisor hD) (ϖ.admissible adm), weight, prod]
  slopesLE hL hD adm le := h.slopesLE (ϖ.isTestDivisor hL) (ϖ.isTestDivisor hD) (ϖ.admissible adm) fun t ht x hx => by
    have := le t ht _ hx
    rwa [e hL.1, e hD.1] at this

end Onto

end FontaineMazurTheory.Local.Kernel
