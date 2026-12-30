import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Constituents
import Gln.GaussianModel.Foundations.Flow.Constructions
import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.PeterWeyl

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open Systems Filter Topology MeasureTheory Set Matrix Zeros ComplexConjugate
variable {G : Type} [Group G] [TopologicalSpace G] {H : Subgroup G} {φ χ : G → ℂ}

def IsUnitary (H : Subgroup G) (χ : G → ℂ) : Prop :=
  ∃ (n : ℕ) (π : H →ₜ* unitaryGroup (Fin n) ℂ), IsIrreducible (fun g => (π g).1) ∧ char (fun g => (π g).1) = χ

abbrev matrices {H : Type} [Group H] [TopologicalSpace H] {n : ℕ} (π : H →ₜ* unitaryGroup (Fin n) ℂ) : H →* Matrix (Fin n) (Fin n) ℂ :=
  ⟨⟨fun g => (π g).1, by simp⟩, by simp⟩

theorem IsUnitary.isIrr : IsUnitary H χ → IsIrr H χ := fun ⟨n, π, h⟩ => ⟨n, matrices π, h⟩

variable (G) in
def bounded : Submodule ℂ (G → ℂ) where
  carrier := {φ | Continuous φ ∧ ∃ C, ∀ g, ‖φ g‖ ≤ C}
  zero_mem' := ⟨continuous_const, 0, by simp⟩
  add_mem' := fun ⟨a, _, b⟩ ⟨c, _, d⟩ => ⟨a.add c, _, fun g => norm_add_le_of_le (b g) (d g)⟩
  smul_mem' := fun c _ ⟨a, _, b⟩ => ⟨a.const_smul c, _, fun g => norm_mul_le_of_le le_rfl (b g)⟩

variable [IsTopologicalGroup G]

theorem bounded_translate (h : φ ∈ bounded G) (a b : G) : (fun g => φ (a * g * b)) ∈ bounded G :=
  ⟨h.1.comp (by fun_prop), h.2.imp fun _ h _ => h _⟩

theorem translates_le_bounded (h : φ ∈ bounded G) : translates H φ ≤ bounded G :=
  translates_le.2 fun g _ => by simpa using bounded_translate h 1 g

theorem exists_bounded_rep (b : φ ∈ bounded G) (fin : FiniteDimensional ℂ (translates ⊤ φ)) :
    ∃ (n : ℕ) (ρ : G →ₜ* Matrix (Fin n) (Fin n) ℂ) (M : _) (C : _), IsCompact C ∧ (∀ g, ρ g ∈ C) ∧ ∀ g, φ g = (M * ρ g).trace := by
  set V := translates ⊤ φ
  let R : G →* Module.End ℂ V := ⟨⟨fun g => (LinearMap.funLeft ℂ ℂ (· * g)).restrict fun _ m => translate_mem_of_mem m (Subgroup.mem_top g),
    by ext f x; exact congrArg f.1 (mul_one x)⟩, fun _ _ => by ext f x; exact congrArg f.1 (mul_assoc ..).symm⟩
  let ev (x : G) : Module.Dual ℂ V := .proj x ∘ₗ V.subtype
  have all (l : Module.Dual ℂ V) (f : V) : (fun g => l (R g f)) ∈ bounded G := by
    induction FiniteDimensional.mem_span_of_iInf_ker_le_ker (L := ev) (K := l) (fun f m => by
      simp [show f = 0 from Subtype.ext (funext ((Submodule.mem_iInf _).1 m))]) using Submodule.span_induction with
    | mem _ m => obtain ⟨x, rfl⟩ := m; simpa using! bounded_translate (translates_le_bounded b f.2) x 1
    | zero => exact zero_mem _
    | add _ _ _ _ a b => exact add_mem a b
    | smul c _ _ a => exact Submodule.smul_mem _ c a
  let e := Module.finBasis ℂ V
  let m := LinearMap.toMatrixAlgEquiv e
  have entry (i j) : (fun g => m (R g) i j) ∈ bounded G := by simpa [m, LinearMap.toMatrixAlgEquiv_apply] using all (e.coord i) (e j)
  choose c C le using entry
  refine ⟨_, ⟨(m : _ →* _).comp R, continuous_matrix c⟩, m ((ev 1).smulRight ⟨φ, self_mem_translates⟩), _,
    isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_closedBall 0 (C i j), fun g i _ j _ => mem_closedBall_zero_iff.2 (le i j g), fun g => ?_⟩
  change _ = (m _ * m (R g)).trace
  rw [← map_mul]
  exact (congrArg φ (one_mul g).symm).trans ((LinearMap.trace_smulRight (ev 1 ∘ₗ R g) ⟨φ, self_mem_translates⟩).symm.trans (LinearMap.trace_eq_matrix_trace ℂ e _))

theorem exists_hull (H : Subgroup G) (b : φ ∈ bounded G) (fin : FiniteDimensional ℂ (translates ⊤ φ)) :
    ∃ (K : Flow) (j : H →ₜ* K.ker), DenseRange j ∧ ∃ p ∈ polys K, ∀ g : H, φ g = p (j g) := by
  obtain ⟨n, ρ, M, C, compact, mem, eq⟩ := exists_bounded_rep b fin
  let u := (ρ.toMonoidHom.comp H.subtype).toHomUnits
  let K := u.range.topologicalClosure
  have : CompactSpace K := isCompact_iff_compactSpace.1 <| (Submonoid.units_isCompact (S := (MonoidHom.mrange ρ).topologicalClosure)
    (compact.closure_of_subset (range_subset_iff.2 mem))).closure_of_subset
      (range_subset_iff.2 fun g => ⟨subset_closure ⟨g, rfl⟩, subset_closure ⟨g⁻¹, rfl⟩⟩)
  have val : Continuous fun g : K => g.1.1 := Units.continuous_val.comp continuous_subtype_val
  have : TopologicalSpace.MetrizableSpace K :=
    have : TopologicalSpace.MetrizableSpace (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (TopologicalSpace.MetrizableSpace (_ → _ → ℂ))
    (val.isClosedEmbedding (Units.val_injective.comp Subtype.val_injective)).metrizableSpace
  let i : H →ₜ* K := ⟨u.codRestrict K fun g => subset_closure ⟨g, rfl⟩,
    (Continuous.of_coeHom_comp (f := u) (ρ.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  let e : K →ₜ* (Flow.prod K).ker := ⟨(Flow.inr K).toMonoidHom.codRestrict _ Flow.pos_inr, (Flow.inr K).continuous.subtype_mk _⟩
  obtain ⟨B, σ, unit, sim⟩ := exists_conj_unitary (Z := Flow.prod K) ⟨⟨⟨fun g => (Flow.snd K g).1.1, rfl⟩, fun _ _ => rfl⟩, val.comp (by fun_prop)⟩
  have dense : DenseRange i := Subtype.dense_iff.2 (by rw [← range_comp]; rfl)
  refine ⟨_, e.comp i, .comp (g := e) (Function.Surjective.denseRange fun z => ⟨Flow.snd K z, Subtype.ext (Flow.prod_ext z.2.symm rfl)⟩) dense e.continuous,
    _, (URep.ofKer σ unit).coeff_mem (B * M * B⁻¹.1), fun g => ?_⟩
  change _ = (_ * σ (toKer _ (e (i g)))).trace
  rw [toKer_coe, sim, ← mul_assoc, trace_mul_comm]
  simpa only [mul_assoc, Units.inv_mul_cancel_left] using! eq g

omit [IsTopologicalGroup G] in
theorem isUnitary_of_dense {K : Flow} {j : H →ₜ* K.ker} (dense : DenseRange j) {p} (m : p ∈ Irr K) (o : ∀ g ∉ H, χ g = 0) (eq : ∀ g : H, χ g = p (j g)) :
    IsUnitary H χ := by
  obtain ⟨σ, irr, rfl⟩ := m
  let e := (Fintype.equivFin σ.ι).symm
  refine ⟨_, ⟨.mk' (fun g => ⟨(σ.hom (j g)).submatrix e e, mem_unitaryGroup_iff.2 (by simp [star_eq_conjTranspose, σ.conjTranspose_hom])⟩) (by simp),
    Continuous.subtype_mk ((σ.continuous.comp j.continuous.subtype_val).matrix_submatrix ..) _⟩, ⟨irr.dim_pos, fun V st => ?_⟩,
    char_eq o fun g => (trace_reindex ..).trans (eq g).symm⟩
  by_contra! no
  obtain ⟨v, m, nv⟩ := V.ne_bot_iff.1 no.1
  obtain ⟨l, nl, ker⟩ := V.exists_le_ker_of_lt_top no.2.lt_top
  obtain ⟨w, rfl⟩ := (dotProductEquiv ℂ _).surjective l
  obtain ⟨⟨a, wa⟩, b, vb⟩ := And.intro (Function.ne_iff.1 ((LinearEquiv.map_ne_zero_iff _).1 nl)) (Function.ne_iff.1 nv)
  have zero (g : K.ker) : ∑ x : _ × _, w x.1 * v x.2 * σ.hom g (e x.1) (e x.2) = 0 :=
    dense.induction_on g (isClosed_eq (by fun_prop) continuous_const) fun g => by
      simpa [Fintype.sum_prod_type, dotProduct, mulVec, Finset.mul_sum, mul_assoc, mul_comm (v _)] using! ker (st g v m)
  have : ∫ g, (∑ x : _ × _, w x.1 * v x.2 * σ.hom g (e x.1) (e x.2)) * conj (σ.hom g (e a) (e b)) ∂haar K = 0 := by simp [zero]
  simp only [Finset.sum_mul, mul_assoc] at this
  rw [integral_finsetSum _ fun _ _ => integrable_haar (by fun_prop)] at this
  simp [integral_const_mul, irr.schur, Fintype.sum_prod_type, ite_and, irr.dim_pos.ne', show w a ≠ 0 from wa, show v b ≠ 0 from vb] at this

variable [Characters G]

variable (H) in
def coefs : (G → ℂ) →ₗ[ℂ] (G → ℂ) →₀ ℂ := (Module.Basis.extend (Characters.independent H)).constr ℂ fun χ => .single χ.1 1

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem coefs_irr (h : IsIrr H χ) : coefs H χ = .single χ 1 := by
  simpa only [Module.Basis.extend_apply_self] using! (Module.Basis.extend (Characters.independent H)).constr_basis ℂ
    (fun χ => Finsupp.single χ.1 (1 : ℂ)) ⟨χ, LinearIndepOn.subset_extend _ _ h⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
open Classical in
theorem coefs_sum {X : Finset (G → ℂ)} (h : ∀ χ ∈ X, IsIrr H χ) (a : (G → ℂ) → ℂ) : coefs H (∑ χ ∈ X, a χ • χ) χ = if χ ∈ X then a χ else 0 := by
  simp +contextual [coefs_irr, h, Finsupp.single_apply]

variable [MeasurableSpace G] [BorelSpace G]

def HasNorm (H : Subgroup G) (φ : G → ℂ) (m : ℝ) : Prop := ∀ (ν : Measure G) [IsFiniteMeasure ν] (c : ℝ), (∀ g ∈ H, ∫ x, ‖φ (x * g)‖ ^ 2 ∂ν ≤ c) →
  ν.real H * m ≤ c ∧ (c ≤ ν.real H * m → ∀ g ∈ H, ∫ x, ‖φ (x * g)‖ ^ 2 ∂ν = c)

omit [Characters G] [IsTopologicalGroup G] in
theorem hasNorm_of_dense {K : Flow} {j : H →ₜ* K.ker} (o : IsOpen (H : Set G)) (dense : DenseRange j) {p : K.ker → ℂ} (cont : Continuous p)
    (zero : ∀ g ∉ H, φ g = 0) (eq : ∀ g : H, φ g = p (j g)) : HasNorm H φ (∫ g, ‖p g‖ ^ 2 ∂haar K) := by
  intro ν _ c le
  let μ := (ν.comap (Subtype.val : H → G)).map j
  let Q (g : K.ker) := ∫ x, ‖p (x * g)‖ ^ 2 ∂μ
  have cQ : Continuous Q := by
    simpa using continuous_parametric_integral_of_continuous (μ := μ) (f := fun g x => ‖p (x * g)‖ ^ 2) (by fun_prop) isCompact_univ
  have e (g : H) : Q (j g) = ∫ x, ‖φ (x * g)‖ ^ 2 ∂ν := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (H : Set G)) fun x n => by simp [zero _ (mt (H.mul_mem_cancel_right g.2).1 n)],
      ← integral_subtype_comap o.measurableSet]
    exact (integral_map j.continuous.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))).trans (by simp [← map_mul, ← eq]; rfl)
  have total : ∫ g, c - Q g ∂haar K = c - ν.real H * ∫ g, ‖p g‖ ^ 2 ∂haar K := by
    have : μ.real univ = ν.real H := congrArg ENNReal.toReal <| (Measure.map_apply j.continuous.measurable .univ).trans <|
      (comap_subtype_coe_apply o.measurableSet ν univ).trans (by simp)
    rw [integral_sub (integrable_const _) (integrable_haar cQ),
      integral_integral_swap (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))]
    simp [integral_mul_left_eq_self fun g => ‖p g‖ ^ 2, this]
  have pos (g) : 0 ≤ c - Q g := dense.induction_on g (isClosed_le continuous_const (by fun_prop)) fun g => sub_nonneg.2 ((e g).trans_le (le g g.2))
  refine ⟨sub_nonneg.1 (total ▸ integral_nonneg pos), fun l g m => by_contra fun no => l.not_gt (sub_pos.1 (total ▸ ?_))⟩
  exact (continuous_const.sub cQ).integral_pos_of_hasCompactSupport_nonneg_nonzero (.of_compactSpace _) pos (x := j ⟨g, m⟩)
    (sub_ne_zero.2 (e _ ▸ Ne.symm no))

theorem expansion (o : IsOpen (H : Set G)) (b : φ ∈ bounded G) (fin : FiniteDimensional ℂ (translates ⊤ φ)) (cls : φ ∈ classes ℂ H) :
    ∃ (X : Finset (G → ℂ)) (a : (G → ℂ) → ℂ), (∀ χ ∈ X, IsUnitary H χ) ∧ φ = ∑ χ ∈ X, a χ • χ ∧ HasNorm H φ (∑ χ ∈ X, ‖a χ‖ ^ 2) := by
  classical
  obtain ⟨K, j, dense, p, poly, eq⟩ := exists_hull H b fin
  have cont := polys.continuous poly
  have inv (g z : K.ker) : p (g * z * (g : K)⁻¹) = p z := dense.induction_on₂ (p := fun g z : K.ker => p (g.1 * z * g.1⁻¹) = p z)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun g z => by
      have := eq (g * z * g⁻¹)
      simpa [← eq, mul_assoc, cls.2 g g.2] using this.symm) g z
  obtain ⟨a, X, sub, -, sum⟩ := Submodule.mem_span_iff_exists_finset_subset.1 (polys.mean_conj poly)
  have sum (g : K.ker) : p g = ∑ χ ∈ X, a χ * χ g := by simpa [inv] using (congrFun sum g).symm
  let pull (χ : K → ℂ) (g : G) := if h : g ∈ H then χ (j ⟨g, h⟩) else 0
  have inj : InjOn pull X := fun χ m ψ n e => funext fun z => by
    have c := Irr.continuous (sub m)
    have d := Irr.continuous (sub n)
    rw [← K.real_mul_phase z, Irr.real_mul (sub m), Irr.real_mul (sub n)]
    exact dense.induction_on (p := fun g : K.ker => χ g.1 = ψ g) (toKer K z) (isClosed_eq (by fun_prop) (by fun_prop)) fun g => by simpa [pull] using congrFun e g
  have left (χ) (m : χ ∈ X) : Function.invFunOn pull X (pull χ) = χ := inj.leftInvOn_invFunOn m
  refine ⟨X.image pull, a ∘ Function.invFunOn pull X, Finset.forall_mem_image.2 fun χ m =>
    isUnitary_of_dense dense (sub m) (fun _ n => dite_eq_right n) fun g => dite_eq_left g.2, funext fun g => ?_, ?_⟩ <;> rw [Finset.sum_image inj]
  · simp +contextual only [Function.comp, left]
    by_cases m : g ∈ H
    · simpa [pull, m] using (eq ⟨g, m⟩).trans (sum _)
    · simp [pull, m, cls.1 g m]
  convert hasNorm_of_dense o dense (p := fun g => p g) (by fun_prop) cls.1 eq
  refine Complex.ofReal_injective (.trans ?_ integral_complex_ofReal)
  simp only [Complex.ofReal_pow, Complex.ofReal_sum, ← Complex.mul_conj', sum, map_sum, map_mul, Finset.sum_mul_sum, ← Finset.sum_product',
    show ∀ (χ) (x y z : ℂ), a χ * x * (conj y * conj z) = (conj y * a χ) * (x * conj z) by intros; ring]
  rw [integral_finsetSum, Finset.sum_product]
  · refine Finset.sum_congr rfl fun χ m => ?_
    rw [Finset.sum_congr rfl fun ψ n => by rw [integral_const_mul, Irr.orthonormal (sub m) (sub n)]]
    simp [m, left, mul_comm]
  intro x m
  have c := Irr.continuous (sub (Finset.mem_product.1 m).1)
  have d := Irr.continuous (sub (Finset.mem_product.1 m).2)
  exact integrable_haar (by fun_prop)

end GaussianFoundations.SlidingFunctions.Packets
