import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.ClassicalForms.TopologicalInstances
import Gln.Results.AllFields.RestrictedTensorProducts.LocalGroups
import Gln.Functoriality.Statements.CentreFiniteness.LieDerivativeCoordinates
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.IntegralClopen
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.MatrixEntries

set_option autoImplicit false

open NumberField Filter Matrix Topology
open scoped Classical ContDiff

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.Basics
open RamanujanSelberg (G Pl Ad lie finitePlaceEmbedding emb)
open AutomorphicRepresentation (InfiniteAdeleSpace FiniteAdeleRingOf jArch finiteAdelicInclusion SmFin UnitaryMatrices rt AtInf IsSmoothAtInfinity)
open AutomorphicRepComparison.Z.P (iR iC iJ realPlaceInclusion_apply₂ iC_eq_zero_single iJ_eq_zero_single_conj)
open GeneralLinearForms.MainStatements₂ (FiniteLevel)
open GeneralLinearForms.MainStatements₂.Spectrum (infPart IsSmooth)
open RamanujanSelberg.AdelicModelIsomorphism (map_emb_one map_emb_self)
open GeneralLinearForms.Proofs₂.AdelicGroupComponents (cont_map cont_emb)
open GeneralLinearForms.Proofs₂.AdeleNormBasics (cont_mix cont_mix_symm)
open FlathDecomposition.Groups
attribute [local instance] ring_inf

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def finPart : G F n →* GL (Fin n) (FiniteAdeleRingOf F) := GeneralLinearGroup.map (RingHom.snd _ _)

theorem ext {g h : G F n} (a : infPart g = infPart h) (b : finPart g = finPart h) : g = h :=
  Units.ext (Matrix.ext fun i j => Prod.ext ((InfiniteAdeleRing.ringEquiv_mixedSpace F).injective (congrArg (fun x : GL (Fin n) (InfiniteAdeleSpace F) => x.val i j) a))
    (congrArg (fun x : GL (Fin n) (FiniteAdeleRingOf F) => x.val i j) b))
theorem inf_arch (h : GL (Fin n) (InfiniteAdeleSpace F)) : infPart (jArch h) = h := AutomorphicRepComparison.Z.L.proj_archimedeanInclusion h
theorem fin_arch (h : GL (Fin n) (InfiniteAdeleSpace F)) : finPart (jArch h) = 1 := map_emb_one _ _ (fun _ => rfl) h
theorem infPart_finiteAdelicEmbedding (y : GL (Fin n) (FiniteAdeleRingOf F)) : infPart (finiteAdelicInclusion y) = 1 := map_emb_one _ _ (fun _ => map_zero (InfiniteAdeleRing.ringEquiv_mixedSpace F)) y
theorem finPart_finiteAdelicEmbedding (y : GL (Fin n) (FiniteAdeleRingOf F)) : finPart (finiteAdelicInclusion y) = y := map_emb_self _ _ (fun _ => rfl) y
theorem inf_mul (h : GL (Fin n) (InfiniteAdeleSpace F)) (y : GL (Fin n) (FiniteAdeleRingOf F)) : infPart (jArch h * finiteAdelicInclusion y) = h := by rw [map_mul, inf_arch, infPart_finiteAdelicEmbedding, mul_one]
theorem fin_mul (h : GL (Fin n) (InfiniteAdeleSpace F)) (y : GL (Fin n) (FiniteAdeleRingOf F)) : finPart (jArch h * finiteAdelicInclusion y) = y := by rw [map_mul, fin_arch, finPart_finiteAdelicEmbedding, one_mul]
theorem split (g : G F n) : jArch (infPart g) * finiteAdelicInclusion (finPart g) = g := ext (inf_mul _ _) (fin_mul _ _)
theorem comm (h : GL (Fin n) (InfiniteAdeleSpace F)) (y : GL (Fin n) (FiniteAdeleRingOf F)) : jArch h * finiteAdelicInclusion y = finiteAdelicInclusion y * jArch h :=
  ext (by rw [inf_mul, map_mul, inf_arch, infPart_finiteAdelicEmbedding, one_mul]) (by rw [fin_mul, map_mul, fin_arch, finPart_finiteAdelicEmbedding, mul_one])
theorem rational (γ : GL (Fin n) F) :
    GeneralLinearGroup.map (algebraMap F (Ad F)) γ = jArch (arch γ) * finiteAdelicInclusion (GeneralLinearGroup.map (algebraMap F (FiniteAdeleRingOf F)) γ) :=
  ext ((Units.ext (Matrix.ext fun _ _ => (InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp F).symm)).trans (inf_mul _ _).symm)
    ((Units.ext (Matrix.ext fun _ _ => rfl)).trans (fin_mul _ _).symm)
theorem cont_arch : Continuous (jArch : _ → G F n) := cont_emb _ (cont_mix_symm.prodMk continuous_const)
theorem continuous_finiteAdelicEmbedding : Continuous (finiteAdelicInclusion : _ → G F n) := cont_emb _ (continuous_const.prodMk continuous_id)
theorem cont_inf : Continuous (infPart : G F n → _) := cont_map _ (cont_mix.comp continuous_fst)
theorem cont_fin : Continuous (finPart : G F n → _) := cont_map _ continuous_snd
theorem slice_mul (φ : G F n → ℂ) (y g h) : up (slice φ y) (g * jArch h) = φ (jArch (infPart g) * finiteAdelicInclusion y * jArch h) := by
  show φ (jArch (infPart (g * jArch h)) * finiteAdelicInclusion y) = _
  rw [map_mul, inf_arch, map_mul, mul_assoc, comm h, mul_assoc]

theorem inf_one {y : G F n} : (∀ a b, ((y.val - 1) a b).1 = 0) ↔ infPart y = 1 := by
  let f : Ad F →+* InfiniteAdeleSpace F := (InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom.comp (RingHom.fst _ _)
  have e : (infPart y).val - 1 = f.mapMatrix (y.val - 1) := by rw [map_sub, map_one]; rfl
  rw [Units.ext_iff, Units.val_one, ← sub_eq_zero, e, ← Matrix.ext_iff]
  exact forall₂_congr fun a b => (map_eq_zero_iff _ (InfiniteAdeleRing.ringEquiv_mixedSpace F).injective).symm

theorem level_iff (φ : G F n → ℂ) : OpenLevel φ ↔ FiniteLevel φ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have m : ∀ᶠ y : G F n in 𝓝 1, finPart y ∈ stab φ := (IsOpen.preimage cont_fin h).mem_nhds (by
      show finPart 1 ∈ stab φ
      rw [map_one]; exact one_mem _)
    refine m.mono fun y a b g => ?_
    rw [← split y, inf_one.1 b, map_one, one_mul]
    exact congrFun a g
  · refine (stab φ).isOpen_of_mem_nhds (g := 1) ?_
    exact ((continuous_finiteAdelicEmbedding.tendsto' 1 1 (map_one _)).eventually h).mono fun y a => funext (a (inf_one.2 (infPart_finiteAdelicEmbedding y)))

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
theorem smooth_iff (φ : G F n → ℂ) : IsSmooth φ ↔ IsSmoothAtInfinity φ := by
  let a : Matrix (Fin n) (Fin n) (InfiniteAdeleSpace F) →L[ℝ] (Fin n → Fin n → InfiniteAdeleSpace F) := ⟨⟨⟨fun M a b => M a b, fun _ _ => rfl⟩, fun _ _ => rfl⟩, continuous_id⟩
  let b : (Fin n → Fin n → InfiniteAdeleSpace F) →L[ℝ] Matrix (Fin n) (Fin n) (InfiniteAdeleSpace F) := ⟨⟨⟨fun M => Matrix.of M, fun _ _ => rfl⟩, fun _ _ => rfl⟩, continuous_id⟩
  refine forall_congr' fun g => ⟨fun ⟨Φ, s, e⟩ => ⟨Φ ∘ b, ?_, e⟩, fun ⟨Φ, s, e⟩ => ⟨Φ ∘ a, ?_, e⟩⟩
  · exact s.comp b.contDiff.contDiffOn fun x h => (Matrix.isUnit_iff_isUnit_det _).2 h
  · exact s.comp a.contDiff.contDiffOn fun x h => (Matrix.isUnit_iff_isUnit_det _).1 h

theorem cont {φ : G F n → ℂ} (s : IsSmoothAtInfinity φ) (l : OpenLevel φ) : Continuous φ := continuous_iff_continuousAt.2 fun g => by
  obtain ⟨Φ, h, e⟩ := s g
  have c0 : Continuous fun z : G F n => ((infPart (g⁻¹ * z)).val : Fin n → Fin n → InfiniteAdeleSpace F) := Units.continuous_val.comp (cont_inf.comp (continuous_const_mul _))
  have c1 : ContinuousAt (fun z : G F n => Φ (infPart (g⁻¹ * z)).val) g :=
    ContinuousAt.comp (f := fun z : G F n => ((infPart (g⁻¹ * z)).val : Fin n → Fin n → InfiniteAdeleSpace F))
      (h.contDiffAt (AutomorphicRepComparison.Z.L.isOpen_units.mem_nhds (AutomorphicRepComparison.Z.L.mem_units _))).continuousAt c0.continuousAt
  have c2 : ∀ᶠ z : G F n in 𝓝 g, finPart (g⁻¹ * z) ∈ stab φ := (IsOpen.preimage (cont_fin.comp (continuous_const_mul g⁻¹)) l).mem_nhds (by
    show finPart (g⁻¹ * g) ∈ stab φ
    rw [inv_mul_cancel, map_one]; exact one_mem _)
  refine c1.congr (c2.mono fun z hz => ?_)
  have t : φ (g * jArch (infPart (g⁻¹ * z)) * finiteAdelicInclusion (finPart (g⁻¹ * z))) = φ (g * jArch (infPart (g⁻¹ * z))) := congrFun hz _
  rw [mul_assoc, split, mul_inv_cancel_left, e] at t
  exact t.symm

theorem slices_iff (φ : G F n → ℂ) : IsSmoothAtInfinity φ ↔ ∀ y, IsSmoothAtInfinity (up (slice φ y)) := by
  refine ⟨fun s y g => ?_, fun s g => ?_⟩
  · obtain ⟨Φ, h, e⟩ := s (jArch (infPart g) * finiteAdelicInclusion y)
    exact ⟨Φ, h, fun x => (slice_mul φ y g x).trans (e x)⟩
  · obtain ⟨Φ, h, e⟩ := s (finPart g) g
    exact ⟨Φ, h, fun x => by rw [← e, slice_mul, split]⟩

theorem smooth_rightTranslation₂ {φ : G F n → ℂ} (s : IsSmoothAtInfinity φ) (y : G F n) : IsSmoothAtInfinity (rt y φ) := by
  rw [← split y, rightTranslate_mul]
  refine AutomorphicRepComparison.Z.L.smoothAtInfinity_rightTranslate (fun g => ?_) _
  obtain ⟨Φ, h, e⟩ := s (g * finiteAdelicInclusion (finPart y))
  refine ⟨Φ, h, fun x => Eq.trans (congrArg φ ?_) (e x)⟩
  rw [mul_assoc, comm, mul_assoc]

theorem smooth_leftTranslation₂ {φ : G F n → ℂ} (s : IsSmoothAtInfinity φ) (y : G F n) : IsSmoothAtInfinity fun g => φ (y * g) := fun g => by
  obtain ⟨Φ, h, e⟩ := s (y * g)
  exact ⟨Φ, h, fun x => (congrArg φ (mul_assoc y g _).symm).trans (e x)⟩

structure Factor {𝕜 : Type} [RCLike 𝕜] (j : GL (Fin n) 𝕜 →* G F n) (ι : 𝕜 →ₙ+* InfiniteAdeleSpace F) (p : InfiniteAdeleSpace F →+* 𝕜) : Prop where
  eq (x) : j x = jArch (emb ι x)
  smul (r : ℝ) (x) : ι (r • x) = r • ι x
  cont : Continuous ι
  star (x) : ι (star x) = star (ι x)
  mul (a x) : a * ι x = ι (p a * x)

theorem factor : AtInf (F := F) (n := n) fun _ _ j => ∃ ι p, Factor j ι p := by
  refine atInf_of (fun w => ⟨iR w, pR w, jRe_eq w, AutomorphicRepComparison.Z.P.iR_map_smul w, AutomorphicRepComparison.Z.P.continuous_realPlaceInclusion₂ w, iR_map_star w, fun a x => ?_⟩)
    (fun w => ⟨iC w, complexPlaceProjection₂ w, jCo_eq w, AutomorphicRepComparison.Z.P.iC_map_smul w, AutomorphicRepComparison.Z.P.continuous_complexPlaceInclusion₂ w, iC_map_star w, fun a x => ?_⟩)
    fun w => ⟨iJ w, (starRingEnd ℂ).comp (complexPlaceProjection₂ w), AutomorphicRepComparison.Z.P.jInf_eq _ _ _ (AutomorphicRepComparison.Z.P.single_complex_conj_place_eq w), AutomorphicRepComparison.Z.P.iJ_map_smul w, AutomorphicRepComparison.Z.P.continuous_iJ w, iJ_map_star w, fun a x => ?_⟩
  · refine Prod.ext (funext fun v => ?_) (mul_zero _)
    by_cases c : v = w <;> simp [realPlaceInclusion_apply₂, pR_apply_eq_fst, c]
  · refine Prod.ext (mul_zero _) (funext fun v => ?_)
    by_cases c : v = w <;> simp [iC_eq_zero_single, complexPlaceProjection_apply, c]
  · refine Prod.ext (mul_zero _) (funext fun v => ?_)
    by_cases c : v = w <;> simp [iJ_eq_zero_single_conj, complexPlaceProjection_apply, c]

theorem of_factor {P : ∀ (𝕜 : Type) [RCLike 𝕜], (GL (Fin n) 𝕜 →* G F n) → Prop} (h : ∀ (𝕜 : Type) [RCLike 𝕜] j ι p, Factor j ι p → P 𝕜 j) : AtInf P := fun w =>
  ⟨fun e => let ⟨ι, p, f⟩ := (factor w).1 e; h _ _ ι p f, fun e c => let ⟨ι, p, f⟩ := (factor w).2 e c; h _ _ ι p f⟩

namespace Factor
variable {𝕜 : Type} [RCLike 𝕜] {j : GL (Fin n) 𝕜 →* G F n} {ι : 𝕜 →ₙ+* InfiniteAdeleSpace F} {p : InfiniteAdeleSpace F →+* 𝕜} (f : Factor j ι p)
include f

theorem inf (x) : infPart (j x) = emb ι x := by rw [f.eq, inf_arch]

theorem left (A : Matrix (Fin n) (Fin n) (InfiniteAdeleSpace F)) (X : Matrix (Fin n) (Fin n) 𝕜) : A * X.map ι = (A.map p * X).map ι := Matrix.ext fun a b => by
  simp only [mul_apply, map_apply, map_sum, f.mul]
theorem right (A : Matrix (Fin n) (Fin n) (InfiniteAdeleSpace F)) (X : Matrix (Fin n) (Fin n) 𝕜) : X.map ι * A = (X * A.map p).map ι := Matrix.ext fun a b => by
  simp only [mul_apply, map_apply, map_sum, mul_comm (ι _), f.mul, mul_comm (X _ _)]

theorem swap (y : G F n) : ∃ q : GL (Fin n) 𝕜, ∀ x, j x * y = y * j (q⁻¹ * x * q) := by
  refine ⟨GeneralLinearGroup.map p (infPart y), fun x => ext ?_ ?_⟩
  · rw [map_mul infPart, map_mul infPart, f.inf, f.inf]
    generalize infPart y = h
    set q := GeneralLinearGroup.map p h
    have e : h.val.map p = q.val := rfl
    refine Units.ext ?_
    show (1 + (x.val - 1).map ι) * h.val = h.val * (1 + ((q⁻¹).val * x.val * q.val - 1).map ι)
    rw [add_mul, mul_add, one_mul, mul_one, f.left, f.right, e, mul_sub, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, sub_mul, one_mul, mul_one]
  · rw [map_mul finPart, map_mul finPart, f.eq, f.eq, fin_arch, fin_arch, one_mul, mul_one]

theorem lieDerivative_rightTranslation (y : G F n) : ∃ q : GL (Fin n) 𝕜, ∀ X φ, lie j X (rt y φ) = rt y (lie j ((q⁻¹).val * X * q.val) φ) := by
  obtain ⟨q, h⟩ := f.swap y
  refine ⟨q, fun X φ => funext fun g => congrArg (deriv · (0 : ℝ)) (funext fun t : ℝ => congrArg φ ?_)⟩
  rw [mul_assoc, h, ← mul_assoc g]
  exact congrArg (fun z => g * y * j z) (exp_conj q X t)

theorem lie_slice (φ : G F n → ℂ) (y X) : lie j X (up (slice φ y)) = up (slice (lie j X φ) y) :=
  funext fun g => congrArg (deriv · (0 : ℝ)) (funext fun t : ℝ => by rw [f.eq, slice_mul])

theorem laplacian_slice (φ : G F n → ℂ) (y) : laplacian j (up (slice φ y)) = up (slice (laplacian j φ) y) := funext fun g => by
  simp only [laplacian, f.lie_slice]
  rfl

theorem lie_eq {φ : G F n → ℂ} (s : IsSmoothAtInfinity φ) (X) : lie j X φ = AutomorphicRepresentation.D (X.map ι) φ :=
  funext (AutomorphicRepComparison.Z.P.lie_eq AutomorphicRepComparison.Z.zL0 ι f.smul f.cont j f.eq φ s X)

theorem smooth_lieDerivative₃ {φ : G F n → ℂ} (s : IsSmoothAtInfinity φ) (X) : IsSmoothAtInfinity (lie j X φ) := f.lie_eq s X ▸ AutomorphicRepComparison.Z.L.smoothAtInfinity_lieDeriv s _

theorem smoothAt {φ : G F n → ℂ} (s : IsSmoothAtInfinity φ) : RamanujanSelberg.SmoothAt j φ := fun g => by
  obtain ⟨Φ, h, e⟩ := s g
  let l : 𝕜 →L[ℝ] InfiniteAdeleSpace F := ⟨⟨⟨ι, map_add ι⟩, f.smul⟩, f.cont⟩
  refine ⟨fun x => Φ fun a b => (1 : Matrix _ _ (InfiniteAdeleSpace F)) a b + l (x a b - (1 : Matrix _ _ 𝕜) a b), h.comp (ContDiff.contDiffOn ?_) fun x m => ?_, fun x => ?_⟩
  · exact contDiff_pi.2 fun a => contDiff_pi.2 fun b => contDiff_const.add (l.contDiff.comp ((contDiff_apply_apply ℝ 𝕜 a b).sub contDiff_const))
  · exact AutomorphicRepComparison.Z.L.mem_units (emb ι (GeneralLinearGroup.mkOfDetNeZero (Matrix.of x) m))
  · rw [f.eq, e]
    rfl
end Factor

end MainClauses.ArithmeticGeometry.Congruence.Basics
