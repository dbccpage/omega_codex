import Gln.Reciprocity.FontaineMazur.Local.Parameters.Archimedean.Tempered
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.InfinitePlaces

noncomputable section

open MeasureTheory Set Filter Topology FontaineMazurTheory.Character
open FontaineMazurTheory.Automorphy.Completion (archMeasure archDensity integral_archMeasure integrable_archMeasure_iff archDensity_pos)

namespace FontaineMazurTheory.Local.Parameters.Arch

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} {T : Tower K Ω G} {D b b' : ℝ → ℂ} {F F' : Pt K → ℂ}

structure IsWeight (D : ℝ → ℂ) : Prop where
  continuous : Continuous D
  compact : HasCompactSupport D
  sub : tsupport D ⊆ Ioi 0

theorem isWeight_ofReal {d : ℝ → ℝ} (c : Continuous d) (s : HasCompactSupport d) (sub : tsupport d ⊆ Ioi 0) : IsWeight fun u => d u :=
  ⟨by fun_prop, s.comp_left Complex.ofReal_zero, (tsupport_comp_subset Complex.ofReal_zero d).trans sub⟩

theorem IsWeight.mul (h : IsWeight D) (hb : Continuous b) : IsWeight fun u => D u * b u :=
  ⟨h.1.mul hb, h.2.mul_right, tsupport_mul_subset_left.trans h.3⟩

theorem IsWeight.eq_zero (h : IsWeight D) {u : ℝ} (le : ¬0 < u) : D u = 0 := image_eq_zero_of_notMem_tsupport fun m => le (h.3 m)

theorem continuousOn_archDensity : ContinuousOn archDensity (Ioi 0) :=
  .inv₀ (by fun_prop) fun _ pos => (inv_pos.1 (archDensity_pos pos)).ne'

theorem IsWeight.integrable (h : IsWeight D) : Integrable D archMeasure :=
  integrable_archMeasure_iff.2 <| Integrable.integrableOn <|
    (((continuousOn_archDensity.mono h.3).smul h.1.continuousOn).integrableOn_compact h.2).integrable_of_forall_notMem_eq_zero
      fun u m => by simp [image_eq_zero_of_notMem_tsupport m]

theorem IsWeight.integrable_total (h : IsWeight D) (hF : Continuous F) : Integrable (fun x => D x.u * F x) T.archTotal := by
  have compact : IsCompact {x : Pt K | x.u ∈ tsupport D} :=
    (isProperMap_fst_of_compactSpace.comp (TowerGroup.isometryProd (K := K)).toHomeomorph.isProperMap).isCompact_preimage h.2
  exact (((h.1.comp TowerGroup.continuous_u).mul hF).continuousOn.integrableOn_of_subset_isCompact compact compact.measurableSet
    subset_rfl (T.archTotal_ne_top ⟨compact, fun m => lt_irrefl (0 : ℝ) (h.3 m)⟩)).integrable_of_forall_notMem_eq_zero
    fun x m => by simp [image_eq_zero_of_notMem_tsupport (f := D) m]

variable (T) in
structure HasTerm (F : Pt K → ℂ) (b : ℝ → ℂ) : Prop where
  left : Continuous F
  right : Continuous b
  eq : ∀ D, IsWeight D → ∫ x, D x.u * F x ∂T.archTotal = ∫ u, D u * b u ∂archMeasure

theorem HasTerm.add (h : HasTerm T F b) (k : HasTerm T F' b') : HasTerm T (fun x => F x + F' x) fun u => b u + b' u :=
  ⟨h.1.add k.1, h.2.add k.2, fun D w => by
    simp only [mul_add]
    rw [integral_add (w.integrable_total h.1) (w.integrable_total k.1), integral_add (w.mul h.2).integrable (w.mul k.2).integrable,
      h.3 D w, k.3 D w]⟩

theorem HasTerm.mul (h : HasTerm T F b) {s : ℝ → ℂ} (hs : Continuous s) : HasTerm T (fun x => s x.u * F x) fun u => s u * b u :=
  ⟨(hs.comp TowerGroup.continuous_u).mul h.1, hs.mul h.2, fun D w => by simpa only [mul_assoc] using h.3 _ (w.mul hs)⟩

theorem HasTerm.unique (h : HasTerm T F b) (k : HasTerm T F b') {u : ℝ} (pos : 0 < u) : b u = b' u := by
  have cont := continuousOn_archDensity.smul (h.2.sub k.2).continuousOn
  have ae := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero (cont.locallyIntegrableOn (μ := volume) measurableSet_Ioi)
    fun d smooth supp sub => by
      have w := isWeight_ofReal smooth.continuous supp sub
      have e := sub_eq_zero.2 ((h.3 _ w).symm.trans (k.3 _ w))
      rw [← integral_sub (w.mul h.2).integrable (w.mul k.2).integrable, integral_archMeasure,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun u m => by simp [w.eq_zero m]] at e
      rw [← e]; congr 1; ext u; simp; ring
  simpa [(archDensity_pos pos).ne', sub_eq_zero] using
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_Ioi).2 ae) isOpen_Ioi cont continuousOn_const pos

theorem HasTerm.eq_zero (h : HasTerm T (F * star F) 0) {x : Pt K} (mem : x ∈ T.archTotal.support) (pos : 0 < x.u) : F x = 0 := by
  obtain ⟨d, one, supp, sub, range⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton isOpen_Ioi
    (singleton_subset_iff.2 (mem_Ioi.2 pos))
  have w := isWeight_ofReal d.continuous supp sub
  have e (y : Pt K) : (d y.u * (F * star F) y).re = d y.u * Complex.normSq (F y) := by
    rw [Complex.re_ofReal_mul]; simp [Complex.normSq_apply]
  have int := w.integrable_total (T := T) h.1
  have ae := (integral_eq_zero_iff_of_nonneg (fun y => (mul_nonneg (range _).1 (Complex.normSq_nonneg _)).trans (e y).ge) int.re).1
    ((integral_re int).trans (by rw [h.3 _ w]; simp))
  have : d x.u * Complex.normSq (F x) = 0 := (e x).symm.trans <| Measure.support_subset_of_isClosed (isClosed_eq (Complex.continuous_re.comp
    ((w.1.comp TowerGroup.continuous_u).mul h.1)) continuous_const) ae mem
  simpa [one rfl] using this

theorem hasTerm_indicator {S : Set K} (hS : IsClopen S) {d : ℝ → ℝ} (cont : Continuous d) (nonneg : ∀ u, 0 ≤ d u)
    (h : ∀ s, MeasurableSet s → s ⊆ Ioi 0 → T.archTotal (rectangle s S) = ∫⁻ u in s, .ofReal (archDensity u * d u)) :
    HasTerm T (fun x => S.indicator 1 x.sheet) fun u => d u := by
  refine ⟨(hS.continuous_indicator continuous_const).comp TowerGroup.continuous_sheet, by fun_prop, fun D w => ?_⟩
  have mu := (TowerGroup.continuous_u (K := K)).measurable
  have set : MeasurableSet (rectangle (Ioi 0) S) := (mu measurableSet_Ioi).inter (TowerGroup.continuous_sheet.measurable hS.1.measurableSet)
  have map : (T.archTotal.restrict (rectangle (Ioi 0) S)).map Pt.u =
      (volume.restrict (Ioi 0)).withDensity fun u => .ofReal (archDensity u * d u) := Measure.ext fun s hs => by
    rw [Measure.map_apply mu hs, Measure.restrict_apply' set, withDensity_apply _ hs, Measure.restrict_restrict hs,
      ← h _ (hs.inter measurableSet_Ioi) inter_subset_right]
    exact congrArg _ (Set.ext fun _ => and_assoc.symm)
  have := congrArg (∫ u, D u ∂·) map
  beta_reduce at this
  rw [integral_map mu.aemeasurable w.1.aestronglyMeasurable, ← integral_indicator set, Automorphy.Completion.integral_withDensity_ofReal
    (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun u m => mul_nonneg (archDensity_pos m).le (nonneg u))] at this
  rw [integral_archMeasure]
  refine .trans (congrArg _ (funext fun x => ?_)) (this.trans (congrArg _ (funext fun u => by simp; ring)))
  by_cases pos : 0 < x.u
  · by_cases m : x.sheet ∈ S <;> simp [rectangle, pos, m]
  · simp [rectangle, pos, w.eq_zero pos]

variable [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ →+* ℂ} {w : ℕ} {τ Ψ : Gal(Ω/ℚ) → PadicAlgCl ℓ} {χ χ' : K → ℂ}
  {bad : Finset ℕ} {𝔔 : ∀ p, PrimeAbove Ω p} {𝒮 : Set (Parameter 𝔔)} {c c' : ℝ → Class}

variable (T σ 𝒮) in
def HasClass (χ : K → ℂ) (c : ℝ → Class) : Prop := ∃ w τ P, T.HasCharacter σ w τ χ ∧ Belongs σ 𝒮 w τ P ∧ classOf P.real = c

variable (T σ 𝒮) in
def pairs : Subalgebra ℂ ((Pt K → ℂ) × (ℝ → Class)) :=
  Algebra.adjoin ℂ {y | ∃ (s : ℝ → ℂ) (χ : K → ℂ) (c : ℝ → Class), Continuous s ∧ HasClass T σ 𝒮 χ c ∧
    y = (fun x => s x.u * χ x.sheet, fun u => s u • c u)}

omit [IsAlgClosed Ω] in
theorem HasClass.mem (h : HasClass T σ 𝒮 χ c) : (fun x => χ x.sheet, c) ∈ pairs T σ 𝒮 :=
  Algebra.subset_adjoin ⟨1, χ, c, continuous_const, h, by simp⟩

theorem conjugation_notMem {g : Gal(Ω/ℚ)} (h : g ∈ Groups.conjugations Ω) : g ∉ gaussian Ω := Groups.conjugation_moves h (root_sq Ω)

variable (T) in
theorem isClopen_gaussian : IsClopen (T.gal ⁻¹' gaussian Ω) :=
  .preimage ⟨Subgroup.isClosed_of_isOpen _ (isOpen_gaussian Ω), isOpen_gaussian Ω⟩ T.continuous_gal

variable (sys : IsComplete σ 𝒮)
include sys

theorem exists_hasClass (h : T.HasCharacter σ w τ χ) : ∃ c, HasClass T σ 𝒮 χ c :=
  have ⟨P, b⟩ := sys.exists_belongs h.isArithmetic.choose_spec
  ⟨_, w, τ, P, h, b, rfl⟩

theorem HasClass.hasTerm (h : HasClass T σ 𝒮 χ c) (hT : T.CarriesInfinity) : HasTerm T (fun x => χ x.sheet) fun u => term u (c u) := by
  obtain ⟨w, τ, P, h, b, rfl⟩ := h
  simp only [term_classOf]
  refine ⟨h.continuous.comp TowerGroup.continuous_sheet, continuous_expSum _, fun D w => ?_⟩
  rw [h.integral_archTotal sys.toIsSystem b hT w.1 w.2 w.3]
  simp [Parameter.realTerm, expSum, gammaOf, Parameter.gamma]

variable (hΨ : IsGaussian bad Ψ)
include hΨ

theorem HasClass.mul (h : HasClass T σ 𝒮 χ c) (k : HasClass T σ 𝒮 χ' c') : HasClass T σ 𝒮 (χ * χ') (c * c') := by
  obtain ⟨w, τ, P, h, a, rfl⟩ := h
  obtain ⟨w', τ', Q, k, b, rfl⟩ := k
  obtain ⟨R, r⟩ := sys.exists_belongs (h.mul k).isArithmetic.choose_spec
  exact ⟨_, _, R, h.mul k, r, (sys.classOf_mul a b r (sys.tempered hΨ h.isArithmetic.choose_spec a)
    (sys.tempered hΨ k.isArithmetic.choose_spec b)).2⟩

variable (hT : T.CarriesInfinity)
include hT

theorem hasClass_of_hasTerm (h : T.HasCharacter σ w τ χ) {A : RealType} (k : HasTerm T (fun x => χ x.sheet) (expSum A.gamma)) :
    HasClass T σ 𝒮 χ fun _ => typeClass A := by
  obtain ⟨P, b⟩ := sys.exists_belongs h.isArithmetic.choose_spec
  refine ⟨w, τ, P, h, b, ((sys.tempered hΨ h.isArithmetic.choose_spec b).classOf_eq (tempered_singleton A)
    (eq_of_expSum fun u pos => ?_)).trans (classOf_singleton A)⟩
  rw [← term_classOf, (HasClass.hasTerm sys ⟨w, τ, P, h, b, rfl⟩ hT).unique k pos]
  simp [gammaOf]

theorem hasClass_one : HasClass T σ 𝒮 1 1 := by
  have := hasTerm_indicator (T := T) isClopen_univ (d := 1) continuous_const (fun _ => zero_le_one) fun s hs sub => by
    simpa [Groups.archDensity, archDensity] using hT.archTotal_base hs sub
  convert hasClass_of_hasTerm sys hΨ hT (T.hasCharacter_one σ) (A := .character false)
    (by unfold expSum; simpa [RealType.gamma] using this)
  simp; rfl

theorem hasClass_gaussian : HasClass T σ 𝒮 (fun k => 2 * (T.gal ⁻¹' gaussian Ω).indicator 1 k) fun _ => typeClass (.induced 0) := by
  have ar := (isArithmetic_trivial hΨ.ell_mem).restrict le_top (isOpen_gaussian Ω) hΨ.inertia_le
  obtain ⟨c, out⟩ := exists_notMem_gaussian Ω
  have eq : ind (gaussian Ω) (res (gaussian Ω) 1) = (gaussian Ω : Set Gal(Ω/ℚ)).indicator fun _ => (2 : PadicAlgCl ℓ) := funext fun g => by
    rw [ind_eq_add (index_gaussian Ω) ar.isTrace out]
    by_cases m : g ∈ gaussian Ω <;> simp [res, Subgroup.mul_mem_iff_of_index_two (index_gaussian Ω), m, out, one_add_one_eq_two]
  have h := T.hasCharacter_of_isLocallyConstant σ (τ := (gaussian Ω : Set Gal(Ω/ℚ)).indicator fun _ => 2) (eq ▸ ar.induce)
    ((LocallyConstant.const _ (2 : PadicAlgCl ℓ)).indicator
    ⟨Subgroup.isClosed_of_isOpen _ (isOpen_gaussian Ω), isOpen_gaussian Ω⟩).isLocallyConstant
  have e k : σ ((gaussian Ω : Set Gal(Ω/ℚ)).indicator (fun _ => 2) (T.gal k)) = 2 * (T.gal ⁻¹' gaussian Ω).indicator 1 k := by
    by_cases m : T.gal k ∈ gaussian Ω <;> simp [m, map_ofNat]
  simp only [e] at h
  refine hasClass_of_hasTerm sys hΨ hT h ?_
  have := hasTerm_indicator (T := T) (isClopen_gaussian T) (d := fun u => (1 + Real.exp (-u)) / 2) (by fun_prop) (fun _ => by positivity)
    fun s hs sub => (hT.archTotal_level (N := ⟨⟨gaussian Ω, isOpen_gaussian Ω⟩, inferInstanceAs (gaussian Ω).Normal⟩)
      (fun _ => conjugation_notMem) hs sub).trans <| lintegral_congr fun u => by
        rw [archDensity, show 1 - Real.exp (-2 * u) = (1 - Real.exp (-u)) * (1 + Real.exp (-u)) by
          rw [show -2 * u = -u + -u by ring, Real.exp_add]; ring]
        congr 1; field_simp
  convert this.mul (s := fun _ => 2) continuous_const using 2
  simp [expSum, RealType.gamma]; ring

theorem hasTerm_of_mem {y} (m : y ∈ pairs T σ 𝒮) : HasTerm T y.1 fun u => term u (y.2 u) := by
  rw [pairs, ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at m
  induction m using Submodule.span_induction with
  | zero => exact ⟨continuous_const, by simpa using continuous_const, by simp⟩
  | add _ _ _ _ a b => simpa only [← map_add] using! a.add b
  | smul z _ _ a => simpa only [← smul_eq_mul, ← map_smul] using! a.mul (s := fun _ => z) continuous_const
  | mem y m =>
    obtain ⟨s, χ, c, cont, h, rfl⟩ : ∃ (s : ℝ → ℂ) (χ : K → ℂ) (c : ℝ → Class), Continuous s ∧ HasClass T σ 𝒮 χ c ∧
        y = (fun x => s x.u * χ x.sheet, fun u => s u • c u) := by
      induction m using Submonoid.closure_induction with
      | mem _ h => exact h
      | one => exact ⟨1, 1, 1, continuous_const, hasClass_one sys hΨ hT, by simp; rfl⟩
      | mul _ _ _ _ a b =>
        obtain ⟨s, χ, c, cs, h, rfl⟩ := a
        obtain ⟨s', χ', c', cs', k, rfl⟩ := b
        exact ⟨s * s', _, _, cs.mul cs', h.mul sys hΨ k,
          Prod.ext (funext fun _ => mul_mul_mul_comm ..) (funext fun _ => smul_mul_smul_comm ..)⟩
    simpa only [map_smul, smul_eq_mul] using (h.hasTerm sys hT).mul cont

end FontaineMazurTheory.Local.Parameters.Arch
