import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.Defs
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.LawsStatement
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.DihedralLacunary

set_option autoImplicit false

noncomputable section

open NumberField MeasureTheory Filter FontaineMazurTheory.SatoTate FontaineMazurTheory.Elliptic Matrix Set Polynomial Topology
open GeneralLinearForms.MainStatements₂ (AllFieldsComplements ComplexUnitaryGroup₂ unitaryMatrixEigenvalues CuspidalRep Equidistributed)
open GeneralLinearForms.MainStatements₂.Classical2 (two)
open GeneralLinearForms.MainStatements₂.Sato2
open scoped Kronecker

namespace MainClauses.ArithmeticGeometry.Joint
open Law Law.Forms

variable {K : Type} [Field K] [NumberField K] {J : Type} [Fintype J]

section
open NaturalPrimeMeans
variable {x : RamanujanSelberg.Pl K → J → ℝ} {μ : Measure (J → ℝ)} [IsProbabilityMeasure μ] (h : ∀ f : (J → ℝ) → ℂ, Continuous f → HasNaturalMean (fun v => f (x v)) (∫ t, f t ∂μ))
include h

theorem upper {F : Set (J → ℝ)} (hF : IsClosed F) {c : ℝ} (hc : μ.real F < c) : ∀ᶠ X in atTop, share (x ⁻¹' F) X < c := by
  obtain ⟨n, hn⟩ := ((tendsto_integral_thickenedIndicator_of_isClosed μ hF (δs := fun n => 1 / ((n : ℝ) + 1))
    (fun n => Nat.one_div_pos_of_nat) tendsto_one_div_add_atTop_nhds_zero_nat).eventually_lt_const hc).exists
  have h1 := h (fun t => ((thickenedIndicator (Nat.one_div_pos_of_nat (n := n)) F t : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp (BoundedContinuousFunction.continuous _)))
  rw [integral_complex_ofReal, avg_iff] at h1
  filter_upwards [h1.eventually_lt_const hn] with X hX
  refine lt_of_le_of_lt (avg_mono (fun v => ?_) X) hX
  by_cases hv : v ∈ x ⁻¹' F
  · rw [indicator_of_mem hv, thickenedIndicator_one _ F hv]
    exact le_rfl
  · rw [indicator_of_notMem hv]
    exact NNReal.coe_nonneg _

theorem density_of {F G : Set (J → ℝ)} (hF : IsClosed F) (hG : IsOpen G) (sub : G ⊆ F) (e : μ.real G = μ.real F) : HasDensity (x ⁻¹' F) (μ.real F) := by
  refine share_iff.2 (tendsto_order.2 ⟨fun c hc => ?_, fun c hc => upper h hF hc⟩)
  have h1 : μ.real Gᶜ < 1 - (μ.real G + c) / 2 := by
    rw [probReal_compl_eq_one_sub hG.measurableSet]
    linarith
  filter_upwards [upper h hG.isClosed_compl h1, (share_univ (K := K)).eventually_const_lt (show 1 - (μ.real G - c) / 2 < 1 by linarith)] with X h2 h3
  rw [← union_compl_self (x ⁻¹' G), share_union disjoint_compl_right] at h3
  rw [preimage_compl] at h2
  linarith [share_mono (preimage_mono (f := x) sub) X]
end

section
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ]
  (ν : Measure Γ) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] {g : RamanujanSelberg.Pl K → Γ} (h : Equidistributed g) (T : J → Γ →* Matrix (Fin 2) (Fin 2) ℂ) (hT : ∀ i, Continuous (T i))
include h hT

omit [Fintype J] [CompactSpace Γ] [IsTopologicalGroup Γ] in
theorem mean_family (F : (J → ℂ × ℂ) → ℂ) (hF : Continuous F) :
    HasNaturalMean (fun v => F fun i => ((T i (g v)).trace, (T i (g v)).det)) (∫ y, F (fun i => ((T i y).trace, (T i y).det)) ∂ν) :=
  hasMean_iff.1 (h.1 ν (fun y => F fun i => ((T i y).trace, (T i y).det)) (hF.comp (continuous_pi fun i => (hT i).matrix_trace.prodMk (hT i).matrix_det)) fun x y => by
    have e (i) : T i x⁻¹ * T i (x * y) = T i y := by rw [← map_mul, inv_mul_cancel_left]
    simp only [map_mul (T _) _ x⁻¹, trace_mul_comm _ (T _ x⁻¹), det_mul_comm _ (T _ x⁻¹), e])

omit [Fintype J] in
theorem good_family (P : MvPolynomial J ℂ) (S : J → ℂ[X]) : Good ν g fun y => P.eval fun i => (S i).eval (T i y).det * (T i y).trace := by
  let C : Submonoid (Γ → ℂ) :=
    { carrier := {F | ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (R : Γ →* Matrix n n ℂ), Continuous R ∧ F = fun y => (R y).trace}
      one_mem' := ⟨Unit, _, _, 1, continuous_const, funext fun y => by simp⟩
      mul_mem' := by
        rintro _ _ ⟨n, _, _, R, c, rfl⟩ ⟨n', _, _, R', c', rfl⟩
        exact ⟨n × n', _, _, ⟨⟨fun y => R y ⊗ₖ R' y, by simp⟩, fun a b => by simp only [map_mul, mul_kronecker_mul]⟩,
          continuous_matrix fun a b => (c.matrix_elem a.1 b.1).mul (c'.matrix_elem a.2 b.2), funext fun y => (trace_kronecker _ _).symm⟩ }
  have good (F) (m : F ∈ Algebra.adjoin ℂ (C : Set (Γ → ℂ))) : Good ν g F := by
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at m
    have one := good_trace ν h (n := Unit) 1 continuous_const
    have zero : Good ν g fun _ => 0 := by simpa using one.linear one (-1)
    induction m using Submodule.span_induction with
    | mem F m =>
      obtain ⟨n, _, _, R, c, rfl⟩ := m
      exact good_trace ν h R c
    | zero => exact zero
    | add F G _ _ a b => simpa only [one_mul] using! a.linear b 1
    | smul c F _ a => simpa only [add_zero] using! a.linear zero c
  have det (i) (S : ℂ[X]) : (fun y => S.eval (T i y).det) ∈ Algebra.adjoin ℂ (C : Set (Γ → ℂ)) := by
    have d : (fun y => (T i y).det) ∈ Algebra.adjoin ℂ (C : Set (Γ → ℂ)) := Algebra.subset_adjoin
      ⟨Unit, _, _, (scalar Unit).toMonoidHom.comp (detMonoidHom.comp (T i)), (continuous_pi fun _ => (hT i).matrix_det).matrix_diagonal, funext fun y => by simp⟩
    induction S using Polynomial.induction_on' with
    | add p q a b => simpa only [eval_add] using! add_mem a b
    | monomial k c => simpa only [eval_monomial] using! Subalgebra.smul_mem _ (pow_mem d k) c
  refine good _ ?_
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using! Subalgebra.algebraMap_mem _ c
  | add p q a b => simpa only [map_add] using! add_mem a b
  | mul_X p i a => simpa only [map_mul, MvPolynomial.eval_X] using! mul_mem a (mul_mem (det i (S i)) (Algebra.subset_adjoin ⟨_, _, _, T i, hT i, rfl⟩))
end

def entry (Γ : Subgroup (UnitaryGroupProduct₃ fun _ : J => 2)) (i : J) : Γ →* Matrix (Fin 2) (Fin 2) ℂ := (Submonoid.subtype _).comp ((Pi.evalMonoidHom (fun _ : J => ComplexUnitaryGroup₂ 2) i).comp Γ.subtype)

omit [Fintype J] in
theorem continuous_entry (Γ : Subgroup (UnitaryGroupProduct₃ fun _ : J => 2)) (i : J) : Continuous (entry Γ i) := continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)

variable {α β : J → RamanujanSelberg.Pl K → Multiset ℂ} {Γ : Subgroup (UnitaryGroupProduct₃ fun _ : J => 2)}

omit [Fintype J] in
theorem lawIn_congr (e : ∀ᶠ v in cofinite, ∀ i, α i v = β i v) : LawIn _ α Γ ↔ LawIn _ β Γ :=
  and_congr_right' (exists_congr fun _ => and_congr_left' (eventually_congr (e.mono fun v m => by simp only [m])))

omit [Fintype J] [NumberField K] in
theorem lawIn_val {g : RamanujanSelberg.Pl K → Γ} (h : ∀ᶠ v in cofinite, ∀ i, unitaryMatrixEigenvalues ((g v).val i) = α i v) :
    ∀ᶠ v in cofinite, ∀ i, (entry Γ i (g v)).trace = (α i v).sum ∧ (entry Γ i (g v)).det = (α i v).prod :=
  h.mono fun _ m i => m i ▸ ⟨(eig_spec _).2.1.symm, (eig_spec _).2.2.1.symm⟩

theorem two_sum_prod {a : Multiset ℂ} (h : a.card = 2) : two a.sum a.prod = a := by
  obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.1 h
  rw [two, show (X ^ 2 - C ({x, y} : Multiset ℂ).sum * X + C ({x, y} : Multiset ℂ).prod : ℂ[X]) = (X - C x) * (X - C y) by simp; ring,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero x) (X_sub_C_ne_zero y)), roots_X_sub_C, roots_X_sub_C]
  rfl

theorem group_eq (law : LawIn _ α Γ) (full : ∀ s : UnitaryGroupProduct₃ fun _ : J => 2, (∀ i, (s i).val.det = 1) → s ∈ Γ) {D : Set (J → ℂ)} (cl : IsClosed D) (ne : D.Nonempty)
    (mem : ∀ᶠ v in cofinite, (fun i => (α i v).prod) ∈ D) (occ : ∀ d ∈ D, (∀ i, d i ≠ 0) → ∃ᶠ v in cofinite, ∀ i, (α i v).prod = d i) (U : UnitaryGroupProduct₃ fun _ : J => 2) :
    U ∈ Γ ↔ (fun i => (U i).val.det) ∈ D := by
  obtain ⟨_, g, root, law⟩ := law
  have val := lawIn_val root
  have nz (U : ComplexUnitaryGroup₂ 2) : U.val.det ≠ 0 := norm_ne_zero_iff.1 ((eig_spec U).2.2.2.trans_ne one_ne_zero)
  refine ⟨fun m => ?_, fun m => ?_⟩
  · let _ := borel Γ
    have : BorelSpace Γ := ⟨rfl⟩
    obtain ⟨ν, _, _⟩ := Indep.exists_haar Γ
    have d : Continuous fun y => Metric.infDist (fun i => (entry Γ i y).det) D :=
      (Metric.continuous_infDist_pt D).comp (continuous_pi fun i => (continuous_entry Γ i).matrix_det)
    have a := (mean_family ν law _ (continuous_entry Γ) (fun c => (Metric.infDist (fun i => (c i).2) D : ℝ))
      (Complex.continuous_ofReal.comp ((Metric.continuous_infDist_pt D).comp (by fun_prop)))).congr (b := fun _ => 0) ((val.and mem).mono fun v e => by
        simp only [fun i => (e.1 i).2, Metric.infDist_zero_of_mem e.2, Complex.ofReal_zero])
    have z := tendsto_nhds_unique a (HasNaturalMean.const (F := K) 0)
    rw [integral_complex_ofReal, Complex.ofReal_eq_zero, integral_eq_zero_iff_of_nonneg (fun _ => Metric.infDist_nonneg) (d.integrable_of_hasCompactSupport (.of_compactSpace _)),
      d.ae_eq_iff_eq ν continuous_zero] at z
    exact (cl.mem_iff_infDist_zero ne).2 (congrFun z ⟨U, m⟩)
  · obtain ⟨v, e, e'⟩ := ((occ _ m fun i => nz _).and_eventually val).exists
    rw [← inv_mul_cancel_right U (g v).val]
    refine Γ.mul_mem (full _ fun i => mul_right_cancel₀ (nz ((g v).val i)) ?_) (g v).2
    rw [← det_mul, one_mul, ← Submonoid.coe_mul, ← Pi.mul_apply, inv_mul_cancel_right]
    exact (e i).symm.trans (e' i).2.symm

theorem Independent.apart {x : J → RamanujanSelberg.Pl K → ℝ} (h : Independent x semicircle) : Pairwise fun i j => ¬∀ᶠ v in cofinite, |x i v| = |x j v| := fun i j ne e => by
  classical
  obtain ⟨-, ⟨_, -⟩, -, -, -, -, -, pos, -⟩ := st_measure
  have a := (h.density (fun k => if k = i then 1 / 2 else 0) fun k => if k = i then 1 else 1 / 4).congr (T := ∅) (e.mono fun v e => iff_of_false (fun m => ?_) id)
  · rw [hasDensity_iff, indicator_empty] at a
    refine Finset.prod_ne_zero_iff.2 (fun k _ z => ?_) (Complex.ofReal_eq_zero.1 (tendsto_nhds_unique a (HasNaturalMean.const (F := K) 0)))
    rw [measureReal_eq_zero_iff] at z
    refine (pos _ _ ?_ ?_ ?_).1 (measure_mono_null Ioo_subset_Icc_self z) <;> split_ifs <;> norm_num
  · have a := m i
    have b := m j
    simp only [ite_true, ite_eq_right ne.symm] at a b
    rw [abs_of_nonneg b.1] at e
    linarith [a.1, b.2, le_abs_self (x i v)]

theorem exists_haar_special : ∃ ν : Measure (specialUnitaryGroup (Fin 2) ℂ), ν.IsHaarMeasure ∧ IsProbabilityMeasure ν := by
  have : IsTopologicalGroup (specialUnitaryGroup (Fin 2) ℂ) := { continuous_inv := continuous_subtype_val.star.subtype_mk _ }
  have cl : IsClosed (specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) := ((isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
    (isClosed_eq (continuous_id.mul continuous_star) continuous_const)).inter (isClosed_eq (f := fun A : Matrix (Fin 2) (Fin 2) ℂ => A.det) (g := fun _ => (1 : ℂ)) continuous_id.matrix_det continuous_const)
  have : CompactSpace (specialUnitaryGroup (Fin 2) ℂ) := isCompact_iff_compactSpace.1 ((isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset cl fun A m i _ j _ => mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary m.1 i j))
  exact Indep.exists_haar _

theorem independent_of (law : LawIn _ α Γ) (haar : Haar (fun _ => 2) α) {x : J → RamanujanSelberg.Pl K → ℝ} (S : J → ℂ[X])
    (root : ∀ᶠ v in cofinite, ∀ i, (2 * (S i).eval (α i v).prod) ^ 2 * (α i v).prod = 1 ∧ (S i).eval (α i v).prod * (α i v).sum = x i v)
    (one : ∀ i (f : ℝ → ℂ), Continuous f → HasNaturalMean (fun v => f (x i v)) (∫ t, f t ∂semicircle)) : Independent x semicircle := by
  obtain ⟨-, ⟨_, -⟩, -, ⟨atom, -⟩, -⟩ := st_measure
  obtain ⟨ν, _, _⟩ := exists_haar_special
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) := inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  have : SecondCountableTopology (specialUnitaryGroup (Fin 2) ℂ) := IsEmbedding.subtypeVal.secondCountableTopology
  have : BorelSpace (SpecialUnitaryProduct₂ fun _ : J => 2) := Pi.borelSpace
  let c (u : specialUnitaryGroup (Fin 2) ℂ) : ℝ := (u.val.trace / 2).re
  have hc : Continuous c := Complex.continuous_re.comp (continuous_subtype_val.matrix_trace.div_const 2)
  have key (f : (J → ℝ) → ℂ) (hf : Continuous f) : HasNaturalMean (fun v => f (x · v)) (∫ u, f (fun i => c (u i)) ∂Measure.pi fun _ : J => ν) := by
    have sq {s d : ℂ} (e : (2 * s) ^ 2 * d = 1) : (2 * s)⁻¹ ^ 2 = d := by rw [inv_pow, inv_eq_of_mul_eq_one_right e]
    have := (hasMean_iff.1 (haar (Measure.pi fun _ => ν) (fun a => f fun i => ((S i).eval (a i).prod * (a i).sum).re) ?_ (fun i v => (2 * (S i).eval (α i v).prod)⁻¹)
      (root.mono fun v m i => sq (m i).1))).add (.const (∫ u, f (fun i => c (u i)) ∂Measure.pi fun _ : J => ν))
    · rw [zero_add] at this
      refine this.congr (root.mono fun v m => ?_)
      have p (i) (u : SpecialUnitaryProduct₂ fun _ : J => 2) : ((u i).val.charpoly.roots.map ((2 * (S i).eval (α i v).prod)⁻¹ * ·)).prod = (α i v).prod := by
        rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, IsAlgClosed.card_roots_eq_natDegree, Indep.degree_eq, sq (m i).1, Multiset.map_id',
          ← det_eq_prod_roots_charpoly, show (u i).val.det = 1 from (u i).2.2, mul_one]
      have q (i) (u : SpecialUnitaryProduct₂ fun _ : J => 2) : (S i).eval (α i v).prod * ((u i).val.charpoly.roots.map ((2 * (S i).eval (α i v).prod)⁻¹ * ·)).sum = (u i).val.trace / 2 := by
        have : (S i).eval (α i v).prod ≠ 0 := fun z => by simpa [z] using (m i).1
        rw [Multiset.sum_map_mul_left (f := fun x => x), Multiset.map_id', ← trace_eq_sum_roots_charpoly]
        field_simp
      simp only [p, q, fun i => (m i).2, Complex.ofReal_re]
      exact sub_add_cancel _ _
    · refine hf.comp (continuous_pi fun i => ?_)
      have p : Continuous fun x : J → Fin 2 → ℂ => ∏ k, x i k := by fun_prop
      have a : Continuous fun x : J → Fin 2 → ℂ => ∑ k, x i k := by fun_prop
      exact Complex.continuous_re.comp (((S i).continuous.comp p).mul a)
  have map (i : J) : ν.map c = semicircle := ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => Complex.ofReal_injective (by
    have hf : Continuous fun t => (f t : ℂ) := Complex.continuous_ofReal.comp f.continuous
    rw [← integral_complex_ofReal, ← integral_complex_ofReal, integral_map hc.aemeasurable hf.aestronglyMeasurable,
      ← tendsto_nhds_unique (key _ (hf.comp (continuous_apply i))) (one i _ hf), ← (measurePreserving_eval (fun _ : J => ν) i).map_eq,
      integral_map (measurable_pi_apply i).aemeasurable (hf.comp hc).aestronglyMeasurable, (measurePreserving_eval (fun _ : J => ν) i).map_eq]
    rfl)
  have mean (f : (J → ℝ) → ℂ) (hf : Continuous f) : HasNaturalMean (fun v => f (x · v)) (∫ t, f t ∂Measure.pi fun _ => semicircle) := by
    have p := measurePreserving_pi (fun _ : J => ν) (fun _ => semicircle) fun i => ⟨hc.measurable, map i⟩
    rw [← p.map_eq, integral_map p.aemeasurable hf.aestronglyMeasurable]
    exact key f hf
  refine ⟨mean, fun a b => ?_, fun P => ?_⟩
  · have e (s : J → Set ℝ) : (Measure.pi fun _ => semicircle).real (univ.pi s) = ∏ i, semicircle.real (s i) := by
      simp only [Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
    rw [← e]
    refine (density_of mean (isClosed_set_pi fun i _ => isClosed_Icc) (isOpen_set_pi finite_univ fun i _ => isOpen_Ioo (a := a i) (b := b i))
      (pi_mono fun i _ => Ioo_subset_Icc_self) ?_).congr (.of_forall fun v => mem_univ_pi)
    rw [e, e]
    exact Finset.prod_congr rfl fun i _ => measureReal_congr Ioo_ae_eq_Icc
  · obtain ⟨_, g, eigen, law⟩ := law
    let _ := borel Γ
    have : BorelSpace Γ := ⟨rfl⟩
    obtain ⟨μ, _, _⟩ := Indep.exists_haar Γ
    have ev : ∀ᶠ v in cofinite, (P.eval fun i => (S i).eval (entry Γ i (g v)).det * (entry Γ i (g v)).trace) = P.eval fun i => (x i v : ℂ) :=
      ((lawIn_val eigen).and root).mono fun v m => by simp only [fun i => (m.1 i).1, fun i => (m.1 i).2, fun i => (m.2 i).2]
    rw [tendsto_nhds_unique (mean (fun t => P.eval fun i => (t i : ℂ)) (P.continuous_eval.comp (by fun_prop)))
      ((mean_family μ law _ (continuous_entry Γ) (fun c => P.eval fun i => (S i).eval (c i).2 * (c i).1) (P.continuous_eval.comp (continuous_pi fun i =>
        ((S i).continuous.comp (by fun_prop)).mul (by fun_prop)))).congr ev)]
    exact Three.primeSum_congr (good_family μ law _ (continuous_entry Γ) P S).2 (ev.mono fun _ => Eq.symm)

end MainClauses.ArithmeticGeometry.Joint
