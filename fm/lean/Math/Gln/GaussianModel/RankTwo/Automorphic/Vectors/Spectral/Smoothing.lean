import Gln.GaussianModel.RankTwo.Automorphic.Vectors.DifferentiationUnderIntegral
import Gln.GaussianModel.RankTwo.Automorphic.Vectors.Spectral.Compactness
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Petersson

noncomputable section
namespace Automorphic.Vectors
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement ComplexConjugate
open Matrix.GeneralLinearGroup (map upperRightHom continuous_upperRightHom)
open mixedEmbedding (mixedSpace)
open scoped ContDiff Matrix.Norms.Operator Classical
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {𝔫 : Ideal (𝓞 F)} {φ φ' : Fn F}

def core : (F →+* ℂ) ⊕ (F →+* ℂ) → Module.End ℂ (Fn F) := Sum.elim casimir (lie · 1)

theorem smooth_core (φ : Fn F) : ∀ i, Smooth (core i φ)
  | .inl σ => have s (X φ) : lie σ X φ ∈ smooth F := smooth_lie σ X φ
    (smooth F).add_mem ((smooth F).sub_mem (s _ _) ((smooth F).smul_mem _ (s _ _))) ((smooth F).smul_mem _ (s _ _))
  | .inr σ => smooth_lie σ _ _

structure Commuting (f : Eigenform F) (T : Fn F →L[ℂ] Fn F) : Prop where
  eigen {𝔫 : Ideal (𝓞 F)} (φ : Fn F) : Eigen f 𝔫 φ → Eigen f 𝔫 (T φ)
  finite (v : Place F) (k : GAt v) (φ : Fn F) : T (rightBy (localGL v k) φ) = rightBy (localGL v k) (T φ)
  smooth {φ : Fn F} : Smooth φ → Smooth (T φ) ∧ ∀ i, T (core i φ) = core i (T φ)

theorem Commuting.comp {S T} (s : Commuting f S) (t : Commuting f T) : Commuting f (S ∘L T) :=
  ⟨fun _ e => s.1 _ (t.1 _ e), by simp [s.2, t.2], fun h => (s.3 (t.3 h).1).imp_right fun e i => (congrArg S ((t.3 h).2 i)).trans (e i)⟩

theorem Eigen.isAutomorphic (e : Eigen f 𝔫 φ) : IsAutomorphic f.ω φ := ⟨φ.continuous, ⟨_, φ.norm_coe_le_norm⟩, e.left, e.central⟩

section Smear
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  (h : C(X, (Mat F)ˣ)) (k : C(X, ℂ))

omit [SecondCountableTopology X] in
theorem integrable_compact {E : Type} [NormedAddCommGroup E] {u : X → E} (c : Continuous u) : Integrable u μ :=
  c.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem swap_compact {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasure ν] (u : Y → X → ℂ)
    (c : Continuous fun p : Y × X => u p.1 p.2) {C} (b : ∀ y x, ‖u y x‖ ≤ C) : ∫ y, ∫ x, k x * u y x ∂μ ∂ν = ∫ x, k x * ∫ y, u y x ∂ν ∂μ := by
  simp only [← integral_const_mul]
  exact integral_integral_swap (.of_bound (k.2.snd'.mul c).aestronglyMeasurable _ (.of_forall fun p => norm_mul_le_of_le (k.norm_coe_le_norm _) (b ..)))

omit [SecondCountableTopology X] in
theorem exists_smear : ∃ Λ : C(X, ℂ) →L[ℂ] Fn F →L[ℂ] Fn F, ∀ k φ g, Λ k φ g = ∫ x, k x * φ (g * archGL (h x)) ∂μ := by
  have i (k : C(X, ℂ)) (φ : Fn F) (g) : Integrable (fun x => k x * φ (g * archGL (h x))) μ := integrable_compact μ (by fun_prop)
  have b (k : C(X, ℂ)) (φ : Fn F) (g) : ‖∫ x, k x * φ (g * archGL (h x)) ∂μ‖ ≤ μ.real .univ * ‖k‖ * ‖φ‖ :=
    (norm_integral_le_of_norm_le_const (.of_forall fun _ => norm_mul_le_of_le (k.norm_coe_le_norm _) (φ.norm_coe_le_norm _))).trans_eq (by ring)
  obtain ⟨Λ, e⟩ : ∃ Λ : C(X, ℂ) → Fn F → Fn F, ∀ k φ g, Λ k φ g = ∫ x, k x * φ (g * archGL (h x)) ∂μ :=
    ⟨fun k φ => .ofNormedAddCommGroup _ (continuousOn_univ.1 (continuousOn_integral_of_compact_support (f := fun g x => k x * φ (g * archGL (h x)))
      isCompact_univ (Continuous.continuousOn (by fun_prop)) (by simp))) _ (b k φ), fun _ _ _ => rfl⟩
  refine ⟨LinearMap.mkContinuous₂ (.mk₂ ℂ Λ ?_ ?_ ?_ ?_) (μ.real .univ) fun k φ =>
    (BoundedContinuousFunction.norm_le (by positivity)).2 fun g => (congrArg norm (e ..)).trans_le (b ..), e⟩ <;> intros <;> ext1 <;>
    simp [e, add_mul, mul_add, ← integral_add, i, ← integral_const_mul, mul_assoc, mul_left_comm]

def smear : C(X, ℂ) →L[ℂ] Fn F →L[ℂ] Fn F := (exists_smear μ h).choose

omit [SecondCountableTopology X] in
theorem smear_apply (g) : smear μ h k φ g = ∫ x, k x * φ (g * archGL (h x)) ∂μ := (exists_smear μ h).choose_spec ..

theorem Eigen.smear (e : Eigen f 𝔫 φ) : Eigen f 𝔫 (smear μ h k φ) where
  left := by simp [smear_apply, mul_assoc, e.left]
  central z g := by simp only [smear_apply, mul_assoc, e.central, mul_left_comm (k _), integral_const_mul]
  cuspidal g := by
    have := e.cuspidal
    simp only [constTerm, smear_apply, mul_assoc] at this ⊢
    rw [swap_compact μ k _ (fun y x => φ (upperRightHom y * (g * archGL (h x))))
      (φ.continuous.comp' (continuous_upperRightHom.fst'.mul ((continuous_archGL.comp h.2).snd'.const_mul g))) fun _ _ => φ.norm_coe_le_norm _]
    simp only [this, mul_zero, integral_zero]
  right g a m := by simp only [smear_apply, ← rightBy_apply (φ := φ), (e.translate_arch _).right g m]
  hecke v ϖ n u g := by
    have := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
    have i (g) : Integrable (fun x => k x * φ (g * archGL (h x))) μ := integrable_compact μ (by fun_prop)
    simp only [smear_apply, finsum_eq_sum_of_fintype]
    rw [← integral_finsetSum _ fun _ _ => i _, ← integral_add (integrable_finsetSum _ fun _ _ => i _) (i _), ← integral_const_mul]
    refine congrArg _ (funext fun x => ?_)
    rw [← Finset.mul_sum, ← mul_add, mul_left_comm, ← finsum_eq_sum_of_fintype]
    exact congrArg _ ((e.translate_arch (h x)).hecke v ϖ n u g)

theorem commuting_smear : Commuting f (smear μ h k) := by
  have t {φ : Fn F} (s : Smooth φ) := s.tame (k := k) (h := h) h.2 k.2.aestronglyMeasurable fun n => integrable_compact μ (by fun_prop)
  have e {φ : Fn F} (s : Smooth φ) : smear μ h k φ = ∫ x, k x • rightBy (archGL (h x)) φ ∂μ := DFunLike.ext _ _ fun g =>
    (smear_apply ..).trans ((BoundedContinuousFunction.evalCLM ℂ g).integral_comp_comm ((t s).2 []))
  refine ⟨fun _ e => e.smear μ h k, fun v a φ => ?_, fun {φ} s => ⟨e s ▸ (t s).smooth_integral, fun i => ?_⟩⟩
  · ext1 g; simp only [smear_apply, rightBy_apply, mul_assoc, localGL_comm (ev_archGL _)]
  rw [e s, e (smooth_core φ i), ((t s).operator (D := core i) (by cases i; exacts [casimir_mem_operators _, lie_mem_operators _ _])).2]
  cases i <;> simp only [core, Sum.elim_inl, Sum.elim_inr, map_smul, s.rightBy_casimir, s.rightBy_centre]

theorem petersson_smear : petersson (smear μ h k φ) φ' = ∫ x, k x * petersson (fun g => φ (g * archGL (h x))) φ' ∂μ := by
  simp only [petersson, smear_apply, ← integral_mul_const, mul_assoc]
  exact swap_compact μ k _ (fun g x => φ (g * archGL (h x)) * conj (φ' g)) (by fun_prop) fun g _ =>
    norm_mul_le_of_le (φ.norm_coe_le_norm _) ((star φ').norm_coe_le_norm g)

theorem Eigen.adjoint (e : Eigen f 𝔫 φ) (e' : Eigen f 𝔫 φ') : petersson (Vectors.smear μ h k φ) φ' = petersson φ (Vectors.smear μ h⁻¹ (star k) φ') := by
  rw [← conj_petersson _ φ, petersson_smear, petersson_smear, ← integral_conj]
  refine congrArg _ (funext fun x => ?_)
  rw [map_mul, conj_petersson, ← e.isAutomorphic.petersson_mul (e'.isAutomorphic.mul _) (archGL (h x))]; simp

end Smear

theorem contDiff_comp_const {B C : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup C] [NormedSpace ℂ C] (Λ : C →L[ℂ] B →L[ℂ] B)
    (T : B →L[ℂ] B) : ContDiff ℂ ∞ fun k => Λ k ∘L T := by fun_prop

theorem steady_of_contDiffAt {S : Mat F → Fn F →L[ℂ] Fn F} (s : ContDiffAt ℝ ∞ S 1) (near : ∀ᶠ y in 𝓝 1, ∀ φ, rightBy (archGL y) (S 1 φ) = S y φ) :
    Steady (S 1) ∧ ∀ φ, Smooth (S 1 φ) := by
  refine ⟨fun ε pos => ?_, fun φ => (((ContinuousLinearMap.apply ℂ (Fn F) φ).restrictScalars ℝ).contDiff.comp_contDiffAt 1 s).congr_of_eventuallyEq ?_⟩
  · filter_upwards [near, Metric.tendsto_nhds.1 (s.continuousAt.tendsto.comp (Units.continuous_val.tendsto (1 : (Mat F)ˣ))) ε pos] with y e l φ
    rw [e]; exact (S y - S 1).le_of_opNorm_le (dist_eq_norm (S y) (S 1) ▸ l.le) φ
  · filter_upwards [(Units.isOpenMap_val (R := Mat F)).image_mem_nhds near]
    rintro _ ⟨y, e, rfl⟩; exact (orbit_unit y).trans (e φ)

theorem Eigen.exists_smoothing (e : Eigen f 𝔫 φ) {g} (n : φ g ≠ 0) : ∃ S, Commuting f S ∧ (Steady S ∧ ∀ φ, Smooth (S φ)) ∧ petersson (S φ) φ ≠ 0 ∧
    ∀ φ φ', Eigen f 𝔫 φ → Eigen f 𝔫 φ' → petersson φ (S φ') = petersson (S φ) φ' := by
  obtain ⟨K, (_ : CompactSpace K), _, (_ : BorelSpace K), μ, _, (κ : Mat F → C(K, ℂ)), s, ne, move⟩ :=
    Spectral.exists_kernel (A := Mat F) (φ.continuous.comp' ((continuous_archGL.comp' continuous_inv).const_mul g)) (by simpa)
  let h : C(K, (Mat F)ˣ) := ⟨_, continuous_subtype_val⟩
  obtain ⟨T, c, ne, adj⟩ : ∃ T, Commuting f T ∧ T φ g ≠ 0 ∧
      ∀ {φ φ'}, Eigen f 𝔫 φ → Eigen f 𝔫 φ' → petersson (Vectors.smear μ h (κ 1) φ) φ' = petersson φ (T φ') :=
    ⟨_, commuting_smear μ h⁻¹ (star (κ 1)), (smear_apply ..).trans_ne ne, Eigen.adjoint μ h (κ 1)⟩
  refine ⟨_, (commuting_smear μ h (κ 1)).comp c, steady_of_contDiffAt (S := fun A => Vectors.smear μ h (κ A) ∘L T) ?_ (move.mono fun y e φ => ?_),
    fun z => ne (congrFun ((c.eigen _ e).isAutomorphic.eq_zero ((adj (c.eigen _ e) e).symm.trans z)) g), fun φ φ' e e' => ?_⟩
  · exact ((contDiff_comp_const (B := Fn F) (C := C(K, ℂ)) (Vectors.smear μ h) T).restrict_scalars ℝ).comp_contDiffAt 1 s
  · ext1 g
    simpa only [rightBy_apply, ContinuousLinearMap.comp_apply, smear_apply, map_mul, mul_assoc] using! (e fun x => T φ (g * archGL x)).symm
  · simp only [ContinuousLinearMap.comp_apply]
    rw [← conj_petersson, adj (c.eigen _ e') e, adj (c.eigen _ e) e', conj_petersson]

end Automorphic.Vectors
