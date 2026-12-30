import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.ContinuousRepresentatives
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.BasicForms
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.FirstOrderOperators
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Duality
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange LocallySymmetricDeRham.ContinuousRepresentative
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.KernelReproducedVectors
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (g : Glob G Gf) {S : Sym G A ι κ}
  {σ : Type} [Fintype σ] [DecidableEq σ]
structure IsSmoothCompactKernelMatrix (S : Sym G A ι κ) (ker : σ → σ → G → ℂ) : Prop where
  cont : ∀ p q, Continuous (ker p q)
  cs : ∀ p q, HasCompactSupport (ker p q)
  sm : ∀ p q x, ∃ F : A → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ᶠ y in 𝓝 x, ker p q y = F (S.r y)
theorem IsSmoothCompactKernelMatrix.int {ker : σ → σ → G → ℂ} (hK : IsSmoothCompactKernelMatrix S ker) (p q) : Integrable (ker p q) g.μG := by
  have := g.hG; exact (hK.cont p q).integrable_of_hasCompactSupport (hK.cs p q)
variable {ker : σ → σ → G → ℂ} (hK : IsSmoothCompactKernelMatrix S ker)
include hK
variable {U : Subgroup Gf} (ho : IsOpen (U : Set Gf)) (hc : IsCompact (U : Set Gf))
include ho hc
theorem rep_ex (hSmt : g.SmoothedCuspFormsBounded₃ S) {c : σ → g.π.E} (hfix : ∀ P, c P ∈ HarmonicModuleAction.LevelFixedVectors₄ g U)
    (hT : ∀ P, c P = ∑ Q, Op g.π1 g.μG (ker P Q) (c Q)) :
    ∃ ψ : σ → ContinuousL2Functions g, (∀ P, ContinuousToL2 g (ψ P) = c P) ∧ (∃ C, ∀ P x, ‖(ψ P).1 x‖ ≤ C) ∧
      ∀ P x, (ψ P).1 x = ∑ Q, ∫ z, g.tensorTestFunction₂ (ker P Q) (fU g U) z * (ψ Q).1 (x * z) ∂g.μ := by
  obtain ⟨-, hcv, -, -, hcc, -, -⟩ := SimpleTraceFormula.adm g.H g.Γ g.μ g.D g.𝒩 g.hD g.vol g.disc
  have lc := lcc_fU_of_isOpen_of_isCompact g U ho hc
  set a : σ → σ → g.H → ℂ := fun P Q => g.tensorTestFunction₂ (ker P Q) (fU g U) with ha
  have tc := fun P Q => continuous_and_hasCompactSupport_ten g (hK.cont P Q) (hK.cs P Q) lc
  have ia : ∀ P Q, Integrable (a P Q) g.μ := fun P Q => (tc P Q).1.integrable_of_hasCompactSupport (tc P Q).2
  have smo : ∀ P Q R, IsSmoothingFunction g.𝒩 g.hD (cv g.μ (a P Q) (a Q R)) := fun P Q R =>
    hcc _ _ (tc P Q).1 (tc P Q).2 (tc Q R).1 (tc Q R).2 fun f hf =>
      hSmt _ _ (hK.cs P Q) (hK.sm P Q) lc f hf
  have t1 : ∀ P, c P = ∑ Q, Op g.π g.μ (a P Q) (c Q) := fun P => by
    rw [hT P]
    exact Finset.sum_congr rfl fun Q _ => (op_ten_fU_eq_op_of_mem g ho hc (hK.int g P Q) (hfix Q)).symm
  have t2 : ∀ P Q, Op g.π g.μ (a P Q) (c Q) = ∑ R, Op g.π g.μ (cv g.μ (a P Q) (a Q R)) (c R) := fun P Q => by
    conv_lhs => rw [t1 Q]
    rw [map_sum]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [((hcv _ _ (ia P Q) (ia Q R)).2.2 g.π).1]; rfl
  choose f hf C hC using fun (P Q R : σ) => (smo P Q R).2 (c R)
  let ψ' : σ → σ → ContinuousL2Functions g := fun P Q => ∑ R, f P Q R
  have j' : ∀ P Q, ContinuousToL2 g (ψ' P Q) = Op g.π g.μ (a P Q) (c Q) := fun P Q => by
    rw [map_sum, t2]; exact Finset.sum_congr rfl fun R _ => hf P Q R
  let ψ : σ → ContinuousL2Functions g := fun P => ∑ Q, ψ' P Q
  have j : ∀ P, ContinuousToL2 g (ψ P) = c P := fun P => by
    rw [map_sum, t1 P]; exact Finset.sum_congr rfl fun Q _ => j' P Q
  have v : ∀ P x, (ψ P).1 x = ∑ Q, ∑ R, (f P Q R).1 x := fun P x => by
    simp [ψ, ψ', Submodule.coe_sum, Finset.sum_apply]
  have b : ∃ B, ∀ P x, ‖(ψ P).1 x‖ ≤ B := ⟨∑ P, ∑ Q, ∑ R, ‖C P Q R‖, fun P x => by
    rw [v]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun Q _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun R _ => (hC P Q R x).trans (le_abs_self _))) ?_
    exact Finset.single_le_sum (f := fun P => ∑ Q, ∑ R, ‖C P Q R‖) (fun P _ => by positivity) (Finset.mem_univ P)⟩
  refine ⟨ψ, j, b, fun P x => ?_⟩
  obtain ⟨B, hB⟩ := b
  have : (ψ P).1 x = ∑ Q, (ψ' P Q).1 x := by simp [ψ, Submodule.coe_sum, Finset.sum_apply]
  rw [this]
  refine Finset.sum_congr rfl fun Q _ => ?_
  exact op_all g (tc P Q).1 (tc P Q).2 (ψ Q) (ψ' P Q) (hB Q) (by rw [j', j]) x
theorem ptG {ψ : σ → ContinuousL2Functions g} {C : ℝ} (hC : ∀ P x, ‖(ψ P).1 x‖ ≤ C) (hfix : ∀ P, ContinuousToL2 g (ψ P) ∈ HarmonicModuleAction.LevelFixedVectors₄ g U)
    (P Q x) : ∫ z, g.tensorTestFunction₂ (ker P Q) (fU g U) z * (ψ Q).1 (x * z) ∂g.μ = ∫ z, ker P Q z * (ψ Q).1 (x * g.j1 z) ∂g.μG :=
  integral_ten_fU_mul_eq_integral_of_invariant g ho hc (hK.int g P Q) (ψ Q).2.1 (hC Q) (fun u hu y => apply_mul_eq_of_continuousToL2_fixed g (hfix Q u hu) y) x

theorem rep_test (hSmt : g.SmoothedCuspFormsBounded₃ S) {c : σ → g.π.E} (hfix : ∀ P, c P ∈ HarmonicModuleAction.LevelFixedVectors₄ g U)
    (hT : ∀ P, c P = ∑ Q, Op g.π1 g.μG (ker P Q) (c Q)) {b : A → ℂ} (hb : S.Test b) (Q) :
    ∃ φ : ContinuousL2Functions g, ContinuousToL2 g φ = Op g.π1 g.μG (fun x => b (S.r x)) (c Q) ∧ ∃ C, ∀ x, ‖φ.1 x‖ ≤ C := by
  have := g.hG
  obtain ⟨-, hcv, -, -, hcc, -, -⟩ := SimpleTraceFormula.adm g.H g.Γ g.μ g.D g.𝒩 g.hD g.vol g.disc
  have lc := lcc_fU_of_isOpen_of_isCompact g U ho hc
  have ib : Integrable (fun x => b (S.r x)) g.μG := hb.cont.integrable_of_hasCompactSupport hb.2
  have tb := continuous_and_hasCompactSupport_ten g hb.cont hb.2 lc
  have tc := fun P Q => continuous_and_hasCompactSupport_ten g (hK.cont P Q) (hK.cs P Q) lc
  have ia : ∀ P Q, Integrable (g.tensorTestFunction₂ (ker P Q) (fU g U)) g.μ := fun P Q => (tc P Q).1.integrable_of_hasCompactSupport (tc P Q).2
  have iab : Integrable (g.tensorTestFunction₂ (fun x => b (S.r x)) (fU g U)) g.μ := tb.1.integrable_of_hasCompactSupport tb.2
  have smo : ∀ R, IsSmoothingFunction g.𝒩 g.hD (cv g.μ (g.tensorTestFunction₂ (fun x => b (S.r x)) (fU g U)) (g.tensorTestFunction₂ (ker Q R) (fU g U))) := fun R =>
    hcc _ _ tb.1 tb.2 (tc Q R).1 (tc Q R).2 fun f hf =>
      hSmt _ _ hb.2 (fun x => ⟨b, hb.1, .of_forall fun _ => rfl⟩) lc f hf
  choose f hf C hC using fun R => (smo R).2 (c R)
  refine ⟨∑ R, f R, ?_, ∑ R, ‖C R‖, fun x => ?_⟩
  · rw [map_sum, ← op_ten_fU_eq_op_of_mem g ho hc ib (hfix Q)]
    conv_rhs => rw [hT Q, map_sum]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [hf R, ((hcv _ _ iab (ia Q R)).2.2 g.π).1, ← op_ten_fU_eq_op_of_mem g ho hc (hK.int g Q R) (hfix R)]; rfl
  · have : (∑ R, f R).1 x = ∑ R, (f R).1 x := by simp [Finset.sum_apply]
    rw [this]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun R _ => (hC R x).trans (le_abs_self _))
theorem rep_der (hSmt : g.SmoothedCuspFormsBounded₃ S) {c : σ → g.π.E} (hfix : ∀ P, c P ∈ HarmonicModuleAction.LevelFixedVectors₄ g U)
    (hT : ∀ P, c P = ∑ Q, Op g.π1 g.μG (ker P Q) (c Q)) (Z : S.g) :
    ∃ θ : σ → ContinuousL2Functions g, (∀ P, HasDerivAt (fun t => g.π1.ρ (S.ex Z t) (c P)) (ContinuousToL2 g (θ P)) 0) ∧ ∃ C, ∀ P x, ‖(θ P).1 x‖ ≤ C := by
  have hLS : ∀ P Q, SmoothVectorEstimates.IsLocallySmooth S.toLG (ker P Q) := fun P Q x => hK.sm P Q x
  choose a ha ea using fun P Q => SmoothVectorEstimates.IsLocallySmooth.test (hLS P Q) (hK.cs P Q)
  have key : ∀ P Q, ∃ φ : ContinuousL2Functions g, ContinuousToL2 g φ = Op g.π1 g.μG (fun x => S.dv (-Z) 0 (a P Q) (S.r x)) (c Q) ∧ ∃ C, ∀ x, ‖φ.1 x‖ ≤ C :=
    fun P Q => rep_test g hK ho hc hSmt hfix hT ((ha P Q).dv _ _) Q
  choose f hf C hC using key
  refine ⟨fun P => ∑ Q, f P Q, fun P => ?_, ∑ P, ∑ Q, ‖C P Q‖, fun P x => ?_⟩
  · have e : (fun t => g.π1.ρ (S.ex Z t) (c P)) = fun t => ∑ Q, g.π1.ρ (S.ex Z t) (Op g.π1 g.μG (ker P Q) (c Q)) :=
      funext fun t => by conv_lhs => rw [hT P, map_sum]
    rw [e, map_sum]
    refine (HasDerivAt.fun_sum fun Q _ => ?_)
    rw [hf, ea P Q]
    exact op_test_d g (ha P Q) Z (c Q)
  · have : (∑ Q, f P Q).1 x = ∑ Q, (f P Q).1 x := by simp [Finset.sum_apply]
    rw [this]
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun Q _ => (hC P Q x).trans (le_abs_self _)) ?_)
    exact Finset.single_le_sum (f := fun P => ∑ Q, ‖C P Q‖) (fun P _ => by positivity) (Finset.mem_univ P)

end AutomorphicCohomology.KernelReproducedVectors
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange LocallySymmetricDeRham.ContinuousRepresentative
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.CoefficientReproducingKernel
open AutomorphicCohomology.KernelReproducedVectors
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (g : Glob G Gf) {S : Sym G A ι κ}
  {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
def fw (ψ : Finset ι × δ → ContinuousL2Functions g) : Frm G Gf ι δ := fun x p => (ψ p).1 (g.e.symm x)
def cK (Φ : G → Matrix (Finset ι) (Finset ι) ℝ) (p q : Finset ι × δ) (z : G) : ℂ := (complexify₂ (Φ z) ⊗ₖ w.W z) p q
theorem cK_apply₂ (Φ : G → Matrix (Finset ι) (Finset ι) ℝ) (p q : Finset ι × δ) :
    cK w Φ p q = fun z => (Φ z p.1 q.1 : ℂ) * w.W z p.2 q.2 := funext fun z => by
  simp [cK, complexify₂, Matrix.kroneckerMap_apply]
theorem kn_cK_of_eulerPoincareKernel {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} (hΦ : EulerPoincareKernel S g.μG Φ) : IsSmoothCompactKernelMatrix S (cK w Φ) where
  cont p q := by
    rw [cK_apply₂]
    exact (Complex.continuous_ofReal.comp (hΦ.cont p.1 q.1)).mul (SmoothVectorEstimates.IsLocallySmooth.cont (L := S.toLG) (w.sm p.2 q.2))
  cs p q := by
    rw [cK_apply₂]
    exact ((hΦ.cs p.1 q.1).comp_left (g := Complex.ofReal) rfl).mul_right
  sm p q x := by
    rw [cK_apply₂]
    obtain ⟨F, a, b⟩ := hΦ.sm p.1 q.1 x
    obtain ⟨F', a', b'⟩ := w.sm p.2 q.2 x
    exact ⟨fun y => (F y : ℂ) * F' y, (Complex.ofRealCLM.contDiff.comp a).mul a', (b.and b').mono fun y e => by
      simp only [e.1, e.2]⟩
theorem continuous_fw₂ (ψ : Finset ι × δ → ContinuousL2Functions g) (y) : Continuous fun x => fw g ψ (x, y) :=
  continuous_pi fun P => (ψ P).2.1.comp (g.e.symm.continuous.comp (continuous_id.prodMk continuous_const))
theorem fw_lattice_invariant (ψ : Finset ι × δ → ContinuousL2Functions g) : ∀ γ ∈ latticeImage g, ∀ x, fw g ψ (γ * x) = fw g ψ x := by
  rintro _ ⟨γ', hγ, rfl⟩ x
  funext P
  show (ψ P).1 (g.e.symm (g.e γ' * x)) = _
  rw [map_mul, g.e.symm_apply_apply]
  exact (ψ P).2.2.1 γ' hγ _
theorem fw_mul_right_of_fixed {ψ : Finset ι × δ → ContinuousL2Functions g} {u : Gf} (h : ∀ P, g.π.ρ (g.j2 u) (ContinuousToL2 g (ψ P)) = ContinuousToL2 g (ψ P)) (x) :
    fw g ψ (x.1, x.2 * u) = fw g ψ x := funext fun P => by
  show (ψ P).1 _ = _
  rw [e_symm_mul_snd, apply_mul_eq_of_continuousToL2_fixed g (h P)]; rfl
variable {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} (hΦ : EulerPoincareKernel S g.μG Φ) {U : Subgroup Gf} (ho : IsOpen (U : Set Gf))
  (hc : IsCompact (U : Set Gf))
include hΦ ho hc in
theorem smoothing_fw_eq_self {ψ : Finset ι × δ → ContinuousL2Functions g} {C : ℝ} (hC : ∀ P x, ‖(ψ P).1 x‖ ≤ C) (hfix : ∀ P, ContinuousToL2 g (ψ P) ∈ HarmonicModuleAction.LevelFixedVectors₄ g U)
    (pt : ∀ P x, (ψ P).1 x = ∑ Q, ∫ z, g.tensorTestFunction₂ (cK w Φ P Q) (fU g U) z * (ψ Q).1 (x * z) ∂g.μ) :
    formSmoothing w g.μG Φ (fw g ψ) = fw g ψ := by
  have := g.hG
  have hK := kn_cK_of_eulerPoincareKernel g w hΦ
  funext x; funext P
  have ci : ∀ Q R, Integrable (fun z => cK w Φ Q R z * (ψ R).1 (g.e.symm x * g.j1 z)) g.μG := fun Q R =>
    ((hK.cont Q R).mul ((ψ R).2.1.comp (continuous_const.mul (HarmonicModuleAction.cont_j1 g)))).integrable_of_hasCompactSupport
      (hK.cs Q R).mul_right
  have ev : ∀ z Q, ((complexify₂ (Φ z) ⊗ₖ w.W z) *ᵥ fw g ψ (x.1 * z, x.2)) Q = ∑ R, cK w Φ Q R z * (ψ R).1 (g.e.symm x * g.j1 z) := fun z Q => by
    simp only [Matrix.mulVec, dotProduct, fw, e_symm_mul_fst, cK]
  have e : formSmoothing w g.μG Φ (fw g ψ) x P = ∫ z, ((complexify₂ (Φ z) ⊗ₖ w.W z) *ᵥ fw g ψ (x.1 * z, x.2)) P ∂g.μG :=
    eval_integral (fun Q => by simp only [ev]; exact integrable_finsetSum _ fun R _ => ci Q R) P
  rw [e]
  simp only [ev]
  rw [integral_finsetSum _ fun R _ => ci P R]
  show _ = (ψ P).1 (g.e.symm x)
  rw [pt P]
  exact Finset.sum_congr rfl fun Q _ => (ptG g hK ho hc hC hfix P Q _).symm
include hΦ ho hc in
theorem fw_decays_of_reproducing {Kf : Subgroup Gf} {m : ℕ} (C : Cusps S (latticeImage g) Kf m) (hDA : SmoothedCuspFormRapidDecay g C) {ψ : Finset ι × δ → ContinuousL2Functions g}
    (pt : ∀ P x, (ψ P).1 x = ∑ Q, ∫ z, g.tensorTestFunction₂ (cK w Φ P Q) (fU g U) z * (ψ Q).1 (x * z) ∂g.μ) : Dec C (fw g ψ) := by
  intro N hN
  have hK := kn_cK_of_eulerPoincareKernel g w hΦ
  choose B hb using fun P Q => hDA (cK w Φ P Q) (fU g U) (hK.cs P Q) (hK.sm P Q) (lcc_fU_of_isOpen_of_isCompact g U ho hc) N hN
  let T : Finset ι × δ → Finset ι × δ → ℝ := fun P Q => |B P Q| * ‖ContinuousToL2 g (ψ Q)‖
  have T0 : ∀ P Q, 0 ≤ T P Q := fun P Q => by positivity
  let I : G × Gf → Finset ι × δ → Finset ι × δ → ℂ := fun x P Q => ∫ z, g.tensorTestFunction₂ (cK w Φ P Q) (fU g U) z * (ψ Q).1 (g.e.symm x * z) ∂g.μ
  have hv : ∀ x P, fw g ψ x P = ∑ Q, I x P Q := fun x P => pt P _
  have b1 : ∀ x P Q, ‖I x P Q‖ ≤ T P Q := fun x P Q =>
    ((hb P Q (ψ Q) (g.e.symm x)).1).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  have b2 : ∀ x P Q j, ‖I x P Q‖ ≤ T P Q * Real.exp (-N * C.b j x) := fun x P Q j => by
    have h2 := (hb P Q (ψ Q) (g.e.symm x)).2 j
    rw [g.e.apply_symm_apply] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)) (Real.exp_pos _).le)
  have S0 : ∀ P, ∑ Q, T P Q ≤ ∑ P, ∑ Q, T P Q := fun P =>
    Finset.single_le_sum (f := fun P => ∑ Q, T P Q) (fun P _ => Finset.sum_nonneg fun Q _ => T0 P Q) (Finset.mem_univ P)
  have B0 : 0 ≤ ∑ P, ∑ Q, T P Q := Finset.sum_nonneg fun P _ => Finset.sum_nonneg fun Q _ => T0 P Q
  refine ⟨∑ P, ∑ Q, T P Q, fun x => ⟨(pi_norm_le_iff_of_nonneg B0).2 fun P => ?_, fun j =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun P => ?_⟩⟩
  · rw [hv]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun Q _ => b1 x P Q).trans (S0 P))
  · rw [hv]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun Q _ => b2 x P Q j).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (S0 P) (Real.exp_pos _).le
include ho in
theorem rightDerivative_fw {ψ θ : Finset ι × δ → ContinuousL2Functions g} (hfix : ∀ P, ContinuousToL2 g (ψ P) ∈ HarmonicModuleAction.LevelFixedVectors₄ g U) (hsm : IsSmoothForm S (fw g ψ)) {Z : S.g}
    (hd : ∀ P, HasDerivAt (fun t => g.π1.ρ (S.ex Z t) (ContinuousToL2 g (ψ P))) (ContinuousToL2 g (θ P)) 0) (x P) :
    rightDerivative S Z (fw g ψ) x P = (θ P).1 (g.e.symm x) := by
  have hr : ∀ y, SmoothVectorEstimates.IsLocallySmooth S.toLG fun x => fw g ψ (x, y) := hsm
  have hder : ∀ x : G × Gf, HasDerivAt (fun t => fw g ψ (x.1 * S.ex Z t, x.2)) (rightDerivative S Z (fw g ψ) x) 0 :=
    fun x => (hr x.2).hR Z x.1
  let d : g.H → ℂ := fun xH => rightDerivative S Z (fw g ψ) (g.e xH) P
  have hp : ∀ xH, HasDerivAt (fun t => (ψ P).1 (xH * g.j1 (S.ex Z t))) (d xH) 0 := fun xH => by
    have := hasDerivAt_pi.1 (hder (g.e xH)) P
    simpa only [fw, e_symm_mul_fst, g.e.symm_apply_apply] using this
  have a := der_pt g (hd P) hp
  have c2 : Continuous fun p : G × Gf => rightDerivative S Z (fw g ψ) p P := by
    refine cont_U ho (fun y => (continuous_apply P).comp ((hr y).rd Z).cont) fun x y u hu => ?_
    have : (fun t => fw g ψ ((x, y * u).1 * S.ex Z t, (x, y * u).2)) = fun t => fw g ψ ((x, y).1 * S.ex Z t, (x, y).2) :=
      funext fun t => fw_mul_right_of_fixed g (fun P => hfix P u hu) (x * S.ex Z t, y)
    show (deriv (fun t => fw g ψ ((x, y * u).1 * S.ex Z t, (x, y * u).2)) 0) P = (deriv (fun t => fw g ψ ((x, y).1 * S.ex Z t, (x, y).2)) 0) P
    rw [this]
  have di : ∀ γ ∈ g.Γ, ∀ xH, d (γ * xH) = d xH := fun γ hγ xH => by
    have : (fun t => fw g ψ ((g.e (γ * xH)).1 * S.ex Z t, (g.e (γ * xH)).2)) = fun t => fw g ψ ((g.e xH).1 * S.ex Z t, (g.e xH).2) :=
      funext fun t => by
        have := fw_lattice_invariant g ψ (g.e γ) ⟨γ, hγ, rfl⟩ ((g.e xH).1 * S.ex Z t, (g.e xH).2)
        exact Eq.trans (congrArg (fw g ψ) (Prod.ext (by simp [map_mul, mul_assoc]) (by simp [map_mul]))) this
    show (deriv (fun t => fw g ψ ((g.e (γ * xH)).1 * S.ex Z t, (g.e (γ * xH)).2)) 0) P = (deriv (fun t => fw g ψ ((g.e xH).1 * S.ex Z t, (g.e xH).2)) 0) P
    rw [this]
  have e := eq_inv g (c2.comp g.e.continuous) (θ P).2.1 di (θ P).2.2.1 (a.mono fun x hx => sub_eq_zero.1 hx)
  have h2 : rightDerivative S Z (fw g ψ) (g.e (g.e.symm x)) P = (θ P).1 (g.e.symm x) := congrFun e _
  rwa [g.e.apply_symm_apply] at h2

theorem sum_deriv_add_mulVec_eq_zero {σ : Type} [Fintype σ] {F : G × Gf → σ → ℂ} {ψ : σ → ContinuousL2Functions g} {θ : ι → σ → ContinuousL2Functions g}
    (hF0 : ∀ x P, F x P = (ψ P).1 (g.e.symm x))
    (hF : ∀ i x P, (deriv (fun t => F (x.1 * S.ex (S.Y i) t, x.2)) 0) P = (θ i P).1 (g.e.symm x))
    (B B' : ι → Matrix σ σ ℂ) (P) (h0 : ∑ i, (∑ Q, B i P Q • ContinuousToL2 g (θ i Q) + ∑ Q, B' i P Q • ContinuousToL2 g (ψ Q)) = 0) (x) :
    ∑ i, ((B i *ᵥ deriv (fun t => F (x.1 * S.ex (S.Y i) t, x.2)) 0) P + (B' i *ᵥ F x) P) = 0 := by
  have e : (∑ i, (∑ Q, B i P Q • θ i Q + ∑ Q, B' i P Q • ψ Q)) = 0 := J_inj g (by simpa [map_sum] using h0)
  have := congrFun (congrArg Subtype.val e) (g.e.symm x)
  simp only [Matrix.mulVec, dotProduct, hF, hF0]
  simpa [Finset.sum_apply] using this
end AutomorphicCohomology.CoefficientReproducingKernel
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange LocallySymmetricDeRham.ContinuousRepresentative
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.SmoothCochainCodifferential
open AutomorphicCohomology.KernelReproducedVectors AutomorphicCohomology.CoefficientReproducingKernel UnitaryBaseChange.SmoothVectorEstimates
section gen
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  {S : Sym G A ι κ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ) {π : UnitaryContinuousRep G}
def dS (π : UnitaryContinuousRep G) (c : Finset ι × δ → π.E) : Finset ι × δ → π.E :=
  ∑ j, (-matrixTensorOperator ((eps ℂ j)ᵀ ⊗ₖ (1 : Matrix δ δ ℂ)) 1 (fun q => S.DL π (S.Y j) (c q)) + matrixTensorOperator ((eps ℂ j)ᵀ ⊗ₖ w.dW (S.Y j)) 1 c)
theorem val_codifferential (x) : val (ds π w x) =
    ∑ i, LeftKroneckerOperator _ _ (eps ℂ i)ᵀ (WW _ _ (w.dW (S.Y i)) (val x) - (fun p => S.DL π (S.Y i) (val x p))) := by
  simp only [ds, bb, LinearMap.sum_apply, map_sum, Module.End.mul_apply, leftKroneckerOperator_eq, rightKroneckerOperator_eq, LinearMap.sub_apply,
    val_matrixTensorOperator (π := π) (S := S) (M := 1) (M' := 1) _ fun _ => rfl, map_sub val]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2; exact funext fun p => congrArg Subtype.val (PP_apply₂ (D S π (S.Y i)) x p)
theorem dS_val_eq_val_ds (x) : dS w π (val x) = val (ds π w x) := by
  simp only [val_codifferential, map_sub, ← Module.End.mul_apply (LeftKroneckerOperator _ _ _) (WW _ _ _), dS]
  simp only [leftKroneckerOperator_eq, rightKroneckerOperator_eq, matrixTensorOperator_mul₂, ← Matrix.mul_kronecker_mul, mul_one, one_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_eq_neg_add]
theorem exists_ip_casimir_eq_inner (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (u : SmoothVectorEstimates.SmoothVectors₄ S π) (p0 : Finset ι × δ) {c} (hc : c ∈ w.RelativeLieCochains π) :
    ∃ x ∈ SmoothVectorEstimates.SmoothInvariantCochains π w, ip c (val (PP _ _ (CasimirOnSmoothVectors S π) x)) = ⟪c p0, (CasimirOnSmoothVectors S π u).1⟫_ℂ ∧ ip c (val x) = ⟪c p0, u.1⟫_ℂ := by
  have : CompactSpace S.K := isCompact_iff_compactSpace.1 S.cpt
  let ν : Measure S.K := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  let R : S.K → Module.End ℂ (Finset ι × δ → π.E) := fun k => matrixTensorOperator (LC S k ⊗ₖ w.W k) (rE π k)
  have i0 : ∀ {f : S.K → π.E}, Continuous f → Integrable f ν := fun h =>
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have c1 : ∀ v p q, Continuous fun k : S.K => (LC S k ⊗ₖ w.W k) p q • π.ρ k v := fun v p q =>
    (tau_cont w p q).smul ((π.cont v).comp continuous_subtype_val)
  have c2 : ∀ y p, Continuous fun k => R k y p := fun y p => continuous_finsetSum _ fun q _ => c1 _ p q
  have hR : ∀ (k : S.K) t p, R k (Pi.single p0 t) p = (LC S k ⊗ₖ w.W k) p p0 • π.ρ k t := fun k t p => by
    simp only [R, matrixTensorOperator_apply]
    rw [Finset.sum_eq_single p0 (fun q _ hq => by simp [hq]) (by simp)]
    simp [rE_apply₂]
  have sm : ∀ t ∈ SmoothVectorEstimates.SmoothVectors₄ S π, ∀ p, ∫ k, R k (Pi.single p0 t) p ∂ν ∈ SmoothVectorEstimates.SmoothVectors₄ S π := fun t ht p => by
    simp only [hR]
    have := IsLocallySmooth.avg (show IsLocallySmooth S.toLG fun y => π.ρ y t from ht) ν continuous_subtype_val (tau_cont w p p0)
    show IsLocallySmooth _ _
    convert this using 2 with z
    refine ((π.L z).integral_comp_comm (i0 (c1 t p p0))).symm.trans ?_
    simp only [map_smul, π.L_apply, π.mul]
  have co : ∀ y, (fun p => ∫ k, R k y p ∂ν) ∈ w.RelativeLieCochains π := fun y => (mem_Co w).2 fun k hk => funext fun p => by
    refine Eq.trans ?_ (integral_mul_left_eq_self (fun k => R k y p) (⟨k, hk⟩ : S.K))
    have : ∀ k', R (⟨k, hk⟩ * k') y p = ∑ q, (LC S k ⊗ₖ w.W k) p q • π.L k (R k' y q) := fun k' => by
      simp only [R, Subgroup.coe_mul, LC_mul hk k'.2, map_mul, Matrix.mul_kronecker_mul, rE_mul, ← matrixTensorOperator_mul_apply]; rfl
    simp only [this]
    refine Eq.trans ?_ (integral_finsetSum _ fun q _ => i0 (((π.L k).continuous.comp (c2 y q)).fun_const_smul _)).symm
    simp only [integral_smul, Function.comp, (π.L k).integral_comp_comm (i0 (c2 y _))]; rfl
  set z := (CasimirOnSmoothVectors S π u).1 with hz
  let x : Finset ι × δ → SmoothVectorEstimates.SmoothVectors₄ S π := fun p => ⟨_, sm u.1 u.2 p⟩
  have rl : ∀ p, CasimirAdjointGraph S π (x p) (∫ k, R k (Pi.single p0 z) p ∂ν) := fun p u' => by
    show ⟪_, ∫ k, R k (Pi.single p0 u.1) p ∂ν⟫_ℂ = ⟪_, ∫ k, R k (Pi.single p0 z) p ∂ν⟫_ℂ
    simp only [hR]
    rw [← integral_inner (i0 (c1 _ p p0)), ← integral_inner (i0 (c1 _ p p0))]
    simp only [inner_smul_right]
    refine integral_congr_ae (.of_forall fun k => ?_)
    have := ((CasimirAdjointGraph.sm u).rho k.1) u'
    show _ * ⟪_, π.ρ k.1 u.1⟫_ℂ = _ * ⟪_, π.ρ k.1 z⟫_ℂ
    rw [this]
  have cas : ∀ p, (CasimirOnSmoothVectors S π (x p)).1 = ∫ k, R k (Pi.single p0 z) p ∂ν := fun p => (CasimirAdjointGraph.sm (x p)).uniq μ (rl p)
  have ad : ∀ (t : π.E) (k : S.K), ip c (R k (Pi.single p0 t)) = ip c (Pi.single p0 t) := fun t k => by
    have a1 : ip c (R k (Pi.single p0 t)) = ip (matrixTensorOperator (LC S k ⊗ₖ w.W k)ᴴ (rE π k.1⁻¹) c) (Pi.single p0 t) :=
      ip_tenC_adjoint (M' := rE π k.1⁻¹) _ (fun u v => by
        have := π.adj k.1⁻¹ u v
        rw [inv_inv] at this; exact this.symm) _ _
    rw [a1, Matrix.conjTranspose_kronecker, LC_conjTranspose k.2, W_inv w k.2, (mem_Co w).1 hc _ (inv_mem k.2)]
  have gen : ∀ t : π.E, ip c (fun p => ∫ k, R k (Pi.single p0 t) p ∂ν) = ⟪c p0, t⟫_ℂ := fun t => by
    have i1 : ∀ p, Integrable (fun k => R k (Pi.single p0 t) p) ν := fun p => i0 (c2 _ p)
    have e1 : ip c (fun p => ∫ k, R k (Pi.single p0 t) p ∂ν) = ∫ k, ip c (R k (Pi.single p0 t)) ∂ν := by
      simp only [ip_eq_sum_inner]
      rw [integral_finsetSum _ fun p _ => (i1 p).const_inner (c p)]
      exact Finset.sum_congr rfl fun p _ => (integral_inner (i1 p) (c p)).symm
    rw [e1]
    simp only [ad]
    rw [integral_const, ip_eq_sum_inner, Finset.sum_eq_single p0 (fun q _ hq => by simp [hq]) (by simp)]
    simp
  refine ⟨x, co _, ?_, gen u.1⟩
  have e2 : val (PP _ _ (CasimirOnSmoothVectors S π) x) = fun p => ∫ k, R k (Pi.single p0 z) p ∂ν := funext fun p => by
    simp only [val_ap, PP_apply₂, cas]
  rw [e2]; exact gen z

end gen
end AutomorphicCohomology.SmoothCochainCodifferential
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange LocallySymmetricDeRham.ContinuousRepresentative
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.HarmonicFormReproduction
open AutomorphicCohomology.KernelReproducedVectors AutomorphicCohomology.CoefficientReproducingKernel AutomorphicCohomology.SmoothCochainCodifferential UnitaryBaseChange.SmoothVectorEstimates
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (g : Glob G Gf) {S : Sym G A ι κ}
  {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
theorem coe_formOperator_subrep {W : Submodule ℂ g.π.E} (hW : g.π1.IsClosedInvariant W) (c : Finset ι × δ → (g.π1.sub hW).E)
    (hs : ∀ q, c q ∈ SmoothVectorEstimates.SmoothVectors₄ S (g.π1.sub hW)) (p) :
    ((dS w (g.π1.sub hW) c p : W) : g.π.E) = dS w g.π1 (fun q => (c q : g.π.E)) p := by
  simp only [dS, Finset.sum_apply, Pi.add_apply, Pi.neg_apply, Submodule.coe_sum, Submodule.coe_add, NegMemClass.coe_neg]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [matrixTensorOperator, LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply, Submodule.coe_sum, Submodule.coe_smul,
    HarmonicModuleAction.coe_DL_pi1_subrep g hW _ (hs _)]
theorem exists_reproducing_kernel_harmonic (hEx : EulerPoincareExists) (hSp : EulerPoincareCasimirEigenvalue) (hId : EulerPoincareHomotopicToIdentity) :
    ∃ V, IsOpen V ∧ (S.K : Set G) ⊆ V ∧ ∀ Φ, EulerPoincareKernel S g.μG Φ → (∀ x ∉ V, Φ x = 0) → ∀ (U : Subgroup Gf), IsOpen (U : Set Gf) →
      ∀ c ∈ w.RelativeLieCochains g.π1, (∀ p, c p ∈ HarmonicModuleAction.FixedWeakEigenspace g w U) → ∀ p, c p = ∑ q, Op g.π1 g.μG (cK w Φ p q) (c q) := by
  have := g.hG
  obtain ⟨V, V1, V2, V3⟩ := hId G A ι κ S g.μG inferInstance inferInstance
  refine ⟨V, V1, V2, fun Φ hΦ hV U hUo c hc hv p => ?_⟩
  obtain ⟨fd, -, -⟩ := HarmonicModuleAction.spec g w hEx hSp hId U hUo
  have cs := HarmonicModuleAction.casSc g w (HarmonicModuleAction.CI_WU g w U) inf_le_left
  have hX := HarmonicModuleAction.lift_mem g w (HarmonicModuleAction.CI_WU g w U) hc hv
  have e := congrArg Subtype.val (congrFun (TT_id w g.μG hΦ (V3 Φ hΦ hV) cs hX) p)
  refine e.symm.trans ?_
  simp only [TT, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.coe_sum,
    ContinuousLinearMap.coe_coe]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [HarmonicModuleAction.opW g (HarmonicModuleAction.CI_WU g w U), op_eq]
  rfl
theorem harmCW (hEx : EulerPoincareExists) (hSp : EulerPoincareCasimirEigenvalue) (hId : EulerPoincareHomotopicToIdentity) {U : Subgroup Gf} (hUo : IsOpen (U : Set Gf))
    {c} (hc : c ∈ w.RelativeLieCochains g.π1) (hv : ∀ p, c p ∈ HarmonicModuleAction.FixedWeakEigenspace g w U) : w.d g.π1 c = 0 ∧ dS w g.π1 c = 0 := by
  have := g.hG
  obtain ⟨fd, sm, -⟩ := HarmonicModuleAction.spec g w hEx hSp hId U hUo
  have cs := HarmonicModuleAction.casSc g w (HarmonicModuleAction.CI_WU g w U) inf_le_left
  have hX := HarmonicModuleAction.lift_mem g w (HarmonicModuleAction.CI_WU g w U) hc hv
  let x : Finset ι × δ → SmoothVectorEstimates.SmoothVectors₄ S (g.π1.sub (HarmonicModuleAction.CI_WU g w U)) := fun p => ⟨⟨c p, hv p⟩, sm _ hX p⟩
  have hx : x ∈ SmoothVectorEstimates.SmoothInvariantCochains (g.π1.sub (HarmonicModuleAction.CI_WU g w U)) w := hX
  obtain ⟨d0, s0⟩ := z0 w g.μG cs hx
  refine ⟨(HarmonicModuleAction.char g w hEx hSp hId U hUo hc hv).2, funext fun p => ?_⟩
  have := coe_formOperator_subrep g w (HarmonicModuleAction.CI_WU g w U) (val x) (fun q => (x q).2) p
  rw [dS_val_eq_val_ds, s0] at this
  refine Eq.trans this.symm ?_
  simp
theorem exists_harmonic_preimage_of_orthogonal (hEx : EulerPoincareExists) (hSp : EulerPoincareCasimirEigenvalue) (hId : EulerPoincareHomotopicToIdentity) (lg : HasCompactOpenSubgroupBasis Gf) {M : AutomorphicComparison.Rp Gf}
    {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} (H : Harm w g M i)
    (v : Finset ι × δ → g.π.E) (hv : ∀ p, v p ∈ LocalHarmonicAnalysis.OpenFixedVectors g.π g.j2) (hCo : v ∈ w.RelativeLieCochains g.π1)
    (ho : ∀ u ∈ w.RelativeLieCochains g.π1, (∀ p, S.SmV g.π1 (u p)) → ∑ p, inner ℂ (v p) (w.d g.π1 u p) = 0 ∧
      ∑ p, inner ℂ (v p) (dS w g.π1 u p) = 0) : ∃ y, i y = v := by
  have := g.hG
  obtain ⟨U, hUo, hUc, hU⟩ := HarmonicModuleAction.exists_level_fixing_of_smooth g lg v hv
  have oo : ∀ x' ∈ SmoothVectorEstimates.SmoothInvariantCochains g.π1 w, ip v (val (S := S) (π := g.π1) (dd g.π1 w x')) = 0 ∧ ip v (val (S := S) (π := g.π1) (ds g.π1 w x')) = 0 := fun x' hx' => by
    obtain ⟨o1, o2⟩ := ho (val x') hx' (fun p => (x' p).2)
    rw [d_val] at o1
    rw [dS_val_eq_val_ds] at o2
    exact ⟨o1, o2⟩
  have cz : ∀ x ∈ SmoothVectorEstimates.SmoothInvariantCochains g.π1 w, ip v (val (S := S) (π := g.π1) (PP _ _ (CasimirOnSmoothVectors S g.π1) x)) = (w.cas : ℂ) * ip v (val (S := S) (π := g.π1) x) := fun x hx => by
    have e := congrArg (fun y => ip v (val (S := S) (π := g.π1) y)) (kuga_identity_casimir_operator w hx)
    simp only [map_add, map_sub, map_smul, (oo _ (ds_mem_smoothInvariantCochains w hx)).1, (oo _ (dd_mem_smoothInvariantCochains w hx)).2, add_zero, smul_eq_mul] at e
    exact (sub_eq_zero.1 e.symm).symm
  have hY : ∀ p, v p ∈ HarmonicModuleAction.Y g w := fun p u => by
    obtain ⟨x, hx, e, e'⟩ := exists_ip_casimir_eq_inner w g.μG u p hCo
    have h1 : ⟪v p, (CasimirOnSmoothVectors S g.π1 u).1⟫_ℂ = (w.cas : ℂ) * ⟪v p, u.1⟫_ℂ := by rw [← e, ← e', cz x hx]
    rw [← inner_conj_symm, h1, inner_smul_right, map_mul, Complex.conj_ofReal, inner_conj_symm]
  have hc := (HarmonicModuleAction.char g w hEx hSp hId U hUo hCo fun p => ⟨hY p, hU p⟩).1
  obtain ⟨y, hy⟩ := (H.range v).2 ⟨hCo, fun p => ⟨(hc.2 p).1, (hc.2 p).2.1, (hc.2 p).2.2⟩⟩
  exact ⟨y, hy⟩
structure HarmonicCochainProperties (V : Set G) (U : Subgroup Gf) (c : Finset ι × δ → g.π.E) : Prop where
  ho : IsOpen (U : Set Gf)
  hc : IsCompact (U : Set Gf)
  fix : ∀ p, c p ∈ HarmonicModuleAction.LevelFixedVectors₄ g U
  T : ∀ Φ, EulerPoincareKernel S g.μG Φ → (∀ x ∉ V, Φ x = 0) → ∀ p, c p = ∑ q, Op g.π1 g.μG (cK w Φ p q) (c q)
  K : c ∈ w.RelativeLieCochains g.π1
  cl : w.d g.π1 c = 0 ∧ dS w g.π1 c = 0
theorem exists_harmonicCochainProperties (hEx : EulerPoincareExists) (hSp : EulerPoincareCasimirEigenvalue) (hId : EulerPoincareHomotopicToIdentity) (lg : HasCompactOpenSubgroupBasis Gf) {M : AutomorphicComparison.Rp Gf}
    {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} (H : Harm w g M i) :
    ∃ V, IsOpen V ∧ (S.K : Set G) ⊆ V ∧ ∀ y, ∃ U : Subgroup Gf, HarmonicCochainProperties g w V U (i y) := by
  obtain ⟨V, V1, V2, V3⟩ := exists_reproducing_kernel_harmonic g w hEx hSp hId
  refine ⟨V, V1, V2, fun y => ?_⟩
  obtain ⟨hCo, hp⟩ := (H.range (i y)).1 ⟨y, rfl⟩
  have hHm : i y ∈ HarmonicModuleAction.HarmonicCochains g w := ⟨hCo, fun p => ⟨(hp p).1, (hp p).2.1, (hp p).2.2⟩⟩
  have hm := (HarmonicModuleAction.mem_harmonicCochains g w).1 hHm
  obtain ⟨U, hUo, hUc, hU⟩ := HarmonicModuleAction.exists_level_fixing_of_smooth g lg (i y) fun p => (hp p).1
  have hWU : ∀ p, i y p ∈ HarmonicModuleAction.FixedWeakEigenspace g w U := fun p => ⟨(hm.2 p).2.2, hU p⟩
  exact ⟨U, ⟨hUo, hUc, hU, fun Φ hΦ hV p => V3 Φ hΦ hV U hUo _ hCo hWU p, hCo, harmCW g w hEx hSp hId hUo hCo hWU⟩⟩
end AutomorphicCohomology.HarmonicFormReproduction
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange LocallySymmetricDeRham.ContinuousRepresentative
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.NiceHarmonicRepresentative
open AutomorphicCohomology.KernelReproducedVectors AutomorphicCohomology.CoefficientReproducingKernel AutomorphicCohomology.SmoothCochainCodifferential AutomorphicCohomology.HarmonicFormReproduction UnitaryBaseChange.SmoothVectorEstimates
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (g : Glob G Gf) {S : Sym G A ι κ}
  {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
structure HarmonicCochainFormProperties (V : Set G) (U : Subgroup Gf) (ψ : Finset ι × δ → ContinuousL2Functions g) : Prop where
  bd : ∃ C, ∀ P x, ‖(ψ P).1 x‖ ≤ C
  form : Form w (latticeImage g) (TrivialCharacterLevel U) (fw g ψ)
  fix : ∀ Φ, EulerPoincareKernel S g.μG Φ → (∀ x ∉ V, Φ x = 0) → formSmoothing w g.μG Φ (fw g ψ) = fw g ψ
  dec : ∀ Kf m (C : Cusps S (latticeImage g) Kf m), SmoothedCuspFormRapidDecay g C → Dec C (fw g ψ)
  der : ∀ Z, IsBoundedForm (rightDerivative S Z (fw g ψ))
  ext : dExt w (fw g ψ) = 0
  cod : dCod w (fw g ψ) = 0
theorem exists_harmonicCochainFormProperties (hSm : AutomorphicCohomology.SmoothingProperties) (lg : HasCompactOpenSubgroupBasis Gf) (hSmt : g.SmoothedCuspFormsBounded₃ S) {V : Set G} {Φ₀ : G → Matrix (Finset ι) (Finset ι) ℝ}
    (h₀ : EulerPoincareKernel S g.μG Φ₀) (s₀ : ∀ x ∉ V, Φ₀ x = 0) {U : Subgroup Gf} {c : Finset ι × δ → g.π.E} (d : HarmonicCochainProperties g w V U c) :
    ∃ ψ, (∀ P, ContinuousToL2 g (ψ P) = c P) ∧ HarmonicCochainFormProperties g w V U ψ := by
  have := g.hG
  obtain ⟨ho, hc, hfix, hT, hK, hcl⟩ := d
  obtain ⟨ψ, j, ⟨C, hC⟩, pt⟩ := AutomorphicCohomology.KernelReproducedVectors.rep_ex g (kn_cK_of_eulerPoincareKernel g w h₀) ho hc hSmt hfix (hT Φ₀ h₀ s₀)
  have hJ : ∀ P, ContinuousToL2 g (ψ P) ∈ HarmonicModuleAction.LevelFixedVectors₄ g U := fun P => by rw [j]; exact hfix P
  have ptΦ : ∀ Φ, EulerPoincareKernel S g.μG Φ → (∀ x ∉ V, Φ x = 0) →
      ∀ P x, (ψ P).1 x = ∑ Q, ∫ z, g.tensorTestFunction₂ (cK w Φ P Q) (fU g U) z * (ψ Q).1 (x * z) ∂g.μ := fun Φ hΦ hs => by
    obtain ⟨ψ', j', ⟨C', hC'⟩, pt'⟩ := AutomorphicCohomology.KernelReproducedVectors.rep_ex g (kn_cK_of_eulerPoincareKernel g w hΦ) ho hc hSmt hfix (hT Φ hΦ hs)
    have : ψ' = ψ := funext fun P => J_inj g ((j' P).trans (j P).symm)
    rwa [this] at pt'
  have eqK : ∀ k ∈ S.K, ∀ x : G × Gf, (complexify₂ (Lam (S.adp k)) ⊗ₖ w.W k) *ᵥ fw g ψ (x.1 * k, x.2) = fw g ψ x := fun k hk x => funext fun P => by
    have e : (∑ Q, (complexify₂ (Lam (S.adp k)) ⊗ₖ w.W k) P Q • EisensteinContinuation.N.rtL (cuspidalL2Space_closed_invariant g.hD) (g.j1 k) (ψ Q)) = ψ P := J_inj g (by
      rw [map_sum, j]
      refine Eq.trans (Finset.sum_congr rfl fun Q _ => ?_) (congrFun ((SmoothVectorEstimates.mem_Co w).1 hK k hk) P)
      rw [map_smul, ← rho_J, j]; rfl)
    have := congrFun (congrArg Subtype.val e) (g.e.symm x)
    simp only [Matrix.mulVec, dotProduct, fw, e_symm_mul_fst]
    simpa [Finset.sum_apply, rightTranslate_continuousL2_apply] using this
  have lev : ∀ (u : (TrivialCharacterLevel U).K) (x : G × Gf), fw g ψ (x.1, x.2 * u) = ((TrivialCharacterLevel U).χ u : ℂ) • fw g ψ x := fun u x => by
    have : ((TrivialCharacterLevel U).χ u : ℂ) = 1 := by
      show ((1 : ℂˣ) : ℂ) = 1
      simp
    rw [this, one_smul]
    exact fw_mul_right_of_fixed g (fun P => hJ P u u.2) x
  have f0 : IsContinuousEquivariantForm w (latticeImage g) (TrivialCharacterLevel U) (fw g ψ) := ⟨⟨eqK, fw_lattice_invariant g ψ, lev⟩, continuous_fw₂ g ψ⟩
  have hS := hSm G A ι κ Gf δ S w lg g.μG
  have sf := smoothing_fw_eq_self g w h₀ ho hc hC hJ (ptΦ _ h₀ s₀)
  have sm : Form w (latticeImage g) (TrivialCharacterLevel U) (fw g ψ) := by
    have := (((hS.1 Φ₀ h₀ (latticeImage g) (TrivialCharacterLevel U)).1 _ f0).1)
    rwa [sf] at this
  have rd : ∀ Z, ∃ θ : Finset ι × δ → ContinuousL2Functions g, (∀ P, S.DL g.π1 Z (c P) = ContinuousToL2 g (θ P)) ∧ (∀ x P, rightDerivative S Z (fw g ψ) x P = (θ P).1 (g.e.symm x)) ∧
      ∃ C, ∀ P x, ‖(θ P).1 x‖ ≤ C := fun Z => by
    obtain ⟨θ, hd, b⟩ := AutomorphicCohomology.KernelReproducedVectors.rep_der g (kn_cK_of_eulerPoincareKernel g w h₀) ho hc hSmt hfix (hT Φ₀ h₀ s₀) Z
    exact ⟨θ, fun P => (hd P).deriv, rightDerivative_fw g ho hJ sm.2 (fun P => by rw [j]; exact hd P), b⟩
  choose θ t1 t2 t3 using rd
  have cb : ∀ i x P, (deriv (fun t => fw g ψ (x.1 * S.ex (S.Y i) t, x.2)) 0) P = (θ (S.Y i) P).1 (g.e.symm x) := fun i => t2 _
  refine ⟨ψ, j, ⟨C, hC⟩, sm, fun Φ hΦ hs => smoothing_fw_eq_self g w hΦ ho hc hC hJ (ptΦ Φ hΦ hs), fun Kf m Cu hD => fw_decays_of_reproducing g w h₀ ho hc Cu hD (ptΦ _ h₀ s₀), fun Z => ?_, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := t3 Z
    exact ⟨|B|, fun x => (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun P => by
      rw [t2]; exact (hB P _).trans (le_abs_self _)⟩
  · funext x; funext P
    have h0 : ∑ i, (∑ Q, (eps ℂ i ⊗ₖ (1 : Matrix δ δ ℂ)) P Q • ContinuousToL2 g (θ (S.Y i) Q) + ∑ Q, (eps ℂ i ⊗ₖ w.dW (S.Y i)) P Q • ContinuousToL2 g (ψ Q)) = 0 := by
      have := congrFun hcl.1 P
      simpa only [Sym.CoefficientSystem.d, Finset.sum_apply, Pi.add_apply, matrixTensorOperator_apply, Module.End.one_apply, t1, j, Pi.zero_apply] using this
    have := sum_deriv_add_mulVec_eq_zero g (F := fw g ψ) (ψ := ψ) (θ := fun i => θ (S.Y i)) (fun _ _ => rfl) cb
      (fun i => eps ℂ i ⊗ₖ (1 : Matrix δ δ ℂ)) (fun i => eps ℂ i ⊗ₖ w.dW (S.Y i)) P h0 x
    simpa only [dExt, rightDerivative, Finset.sum_apply, Pi.add_apply, Pi.zero_apply] using this
  · funext x; funext P
    have h0 : ∑ i, (∑ Q, (-((eps ℂ i)ᵀ ⊗ₖ (1 : Matrix δ δ ℂ))) P Q • ContinuousToL2 g (θ (S.Y i) Q) + ∑ Q, ((eps ℂ i)ᵀ ⊗ₖ w.dW (S.Y i)) P Q • ContinuousToL2 g (ψ Q)) = 0 := by
      have := congrFun hcl.2 P
      simpa only [dS, Finset.sum_apply, Pi.add_apply, Pi.neg_apply, matrixTensorOperator_apply, Module.End.one_apply, t1, j, Pi.zero_apply, Matrix.neg_apply,
        neg_smul, Finset.sum_neg_distrib] using this
    have := sum_deriv_add_mulVec_eq_zero g (F := fw g ψ) (ψ := ψ) (θ := fun i => θ (S.Y i)) (fun _ _ => rfl) cb
      (fun i => -((eps ℂ i)ᵀ ⊗ₖ (1 : Matrix δ δ ℂ))) (fun i => (eps ℂ i)ᵀ ⊗ₖ w.dW (S.Y i)) P h0 x
    simpa only [dCod, rightDerivative, Finset.sum_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Matrix.neg_mulVec] using this
end AutomorphicCohomology.NiceHarmonicRepresentative
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange LocallySymmetricDeRham.ContinuousRepresentative
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.HarmonicRepresentativeHecke
open AutomorphicCohomology.KernelReproducedVectors AutomorphicCohomology.CoefficientReproducingKernel AutomorphicCohomology.SmoothCochainCodifferential AutomorphicCohomology.HarmonicFormReproduction AutomorphicCohomology.NiceHarmonicRepresentative UnitaryBaseChange.SmoothVectorEstimates
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (g : Glob G Gf) {S : Sym G A ι κ}
  {δ : Type} [Fintype δ] [DecidableEq δ] {w : S.CoefficientSystem δ}
variable {M : AutomorphicComparison.Rp Gf} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)}
def hLW (R : ∀ y p, ∃ φ : ContinuousL2Functions g, ContinuousToL2 g φ = i y p) : M.Y →ₗ[ℂ] Frm G Gf ι δ where
  toFun y := fw g fun p => cr g (i y p)
  map_add' a b := by
    funext x p
    have e : cr g (i (a + b) p) = cr g (i a p) + cr g (i b p) := J_inj g (by
      rw [Jm_cr_eq_self g (R _ p), map_add (ContinuousToL2 g), Jm_cr_eq_self g (R _ p), Jm_cr_eq_self g (R _ p), map_add]; rfl)
    show (cr g _).1 _ = _
    rw [e]; rfl
  map_smul' s a := by
    funext x p
    have e : cr g (i (s • a) p) = s • cr g (i a p) := J_inj g (by
      rw [Jm_cr_eq_self g (R _ p), map_smul (ContinuousToL2 g), Jm_cr_eq_self g (R _ p), map_smul]; rfl)
    show (cr g _).1 _ = _
    rw [e]; rfl
theorem truncW (H : Harm w g M i) (y : M.Y) (k : ℕ) :
    ∃ y', ∀ p, i y' p = if p.1.card = k then i y p else 0 := by
  have := g.hG
  obtain ⟨hCo, hp⟩ := (H.range (i y)).1 ⟨y, rfl⟩
  let c : Finset ι × δ → g.π1.E := fun p => if p.1.card = k then i y p else 0
  have cs : ∀ p, p.1.card = k → c p = i y p := fun p h => if_pos h
  have cn : ∀ p, p.1.card ≠ k → c p = 0 := fun p h => if_neg h
  have hc : c ∈ w.RelativeLieCochains g.π1 := (mem_Co w).2 fun kk hk => funext fun p => by
    have e := congrFun ((mem_Co w).1 hCo kk hk) p
    rw [matrixTensorOperator_apply] at e ⊢
    have B0 : ∀ q : Finset ι × δ, p.1.card ≠ q.1.card → (LC S kk ⊗ₖ w.W kk) p q = 0 := fun q h => by
      simp [Matrix.kroneckerMap_apply, exteriorAction_entry_eq_zero_of_card_ne h]
    by_cases h : p.1.card = k
    · rw [cs p h]
      refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) e
      by_cases hq : q.1.card = k
      · rw [cs q hq]
      · rw [B0 q (by omega), zero_smul, zero_smul]
    · rw [cn p h]
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases hq : q.1.card = k
      · rw [B0 q (by omega), zero_smul]
      · rw [cn q hq, map_zero, smul_zero]
  obtain ⟨y', hy'⟩ := (H.range c).2 ⟨hc, fun p => by
    by_cases h : p.1.card = k
    · rw [cs p h]; exact hp p
    · rw [cn p h]
      have z := ((HarmonicModuleAction.HarmonicCochains g w).zero_mem).2 p
      exact ⟨z.1, z.2.1, z.2.2⟩⟩
  exact ⟨y', fun p => congrFun hy' p⟩
theorem heckeActionForm_add_left {Gf' G' ι' δ' : Type} [Group Gf'] (a b : MonoidAlgebra ℂ Gf') (c : Frm G' Gf' ι' δ') : heckeActionForm (a + b) c = heckeActionForm a c + heckeActionForm b c := by
  funext x
  simp only [heckeActionForm, map_add]; rfl
theorem heckeActionForm_smul_left {Gf' G' ι' δ' : Type} [Group Gf'] (s : ℂ) (a : MonoidAlgebra ℂ Gf') (c : Frm G' Gf' ι' δ') : heckeActionForm (s • a) c = s • heckeActionForm a c := by
  funext x
  simp only [heckeActionForm, map_smul]; rfl
end AutomorphicCohomology.HarmonicRepresentativeHecke
namespace AutomorphicCohomology
open AutomorphicCohomology.KernelReproducedVectors AutomorphicCohomology.CoefficientReproducingKernel AutomorphicCohomology.SmoothCochainCodifferential AutomorphicCohomology.HarmonicFormReproduction AutomorphicCohomology.NiceHarmonicRepresentative AutomorphicCohomology.HarmonicRepresentativeHecke
theorem harmonicCochainsSmoothDecaying_holds : HarmonicCochainsSmoothDecaying := by
  rintro ⟨hEx, hId, hSp, hDec⟩ hCalc hSm G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w lg g M i hSmt H
  have := g.hG
  obtain ⟨V, V1, V2, F⟩ := exists_harmonicCochainProperties g w hEx hSp hId lg H
  obtain ⟨Φ₀, h₀, z₀⟩ := (hEx G A ι κ S g.μG inferInstance inferInstance).1 V V1 V2
  have N : ∀ y, ∃ U, ∃ ψ, (∀ p, ContinuousToL2 g (ψ p) = i y p) ∧ HarmonicCochainFormProperties g w V U ψ := fun y =>
    let ⟨U, d⟩ := F y; ⟨U, exists_harmonicCochainFormProperties g w hSm lg hSmt h₀ z₀ d⟩
  have R : ∀ y p, ∃ φ : ContinuousL2Functions g, ContinuousToL2 g φ = i y p := fun y p => let ⟨U, ψ, j, _⟩ := N y; ⟨ψ p, j p⟩
  have N' : ∀ y, ∃ U, HarmonicCochainFormProperties g w V U (fun p => cr g (i y p)) := fun y => by
    obtain ⟨U, ψ, j, n⟩ := N y
    have : (fun p => cr g (i y p)) = ψ := funext fun p => by rw [← j p, continuousRep_continuousToL2]
    exact ⟨U, this ▸ n⟩
  let h := hLW g R
  have eqv : ∀ u y (x : G × Gf), h (M.π u y) x = h y (x.1, x.2 * u) := fun u y x => funext fun p => by
    have e : cr g (i (M.π u y) p) = EisensteinContinuation.N.rtL (cuspidalL2Space_closed_invariant g.hD) (g.j2 u) (cr g (i y p)) := J_inj g (by
      rw [Jm_cr_eq_self g (R _ p), ← rho_J, Jm_cr_eq_self g (R _ p)]; exact H.eqv u y _)
    show (cr g _).1 (g.e.symm x) = (cr g _).1 (g.e.symm (x.1, x.2 * u))
    rw [e, rightTranslate_continuousL2_apply, e_symm_mul_snd]
  have inj : Function.Injective h := fun a b e => H.inj (by
    funext p
    have : cr g (i a p) = cr g (i b p) := Subtype.ext (funext fun xH => by
      have := congrFun (congrFun e (g.e xH)) p
      simpa [h, hLW, fw] using this)
    rw [← Jm_cr_eq_self g (R a p), this, Jm_cr_eq_self g (R b p)])
  have sm : ∀ y, IsSmoothForm S (h y) := fun y => let ⟨U, n⟩ := N' y; n.form.2
  have eqK : ∀ y, ∀ k ∈ S.K, ∀ x : G × Gf, (complexify₂ (Lam (S.adp k)) ⊗ₖ w.W k) *ᵥ h y (x.1 * k, x.2) = h y x := fun y =>
    let ⟨U, n⟩ := N' y; n.form.1.eqK
  refine ⟨h, ⟨fun y p => ⟨cr g _, Jm_cr_eq_self g (R y p), fun x => ?_⟩, sm, eqK, eqv, inj, fun y => let ⟨U, n⟩ := N' y; ⟨n.ext, n.cod⟩⟩,
    fun y => ?_, fun y Z => let ⟨U, n⟩ := N' y; n.der Z, ⟨V, V1, V2, fun Φ hΦ hs y => let ⟨U, n⟩ := N' y; n.fix Φ hΦ hs⟩,
    fun y k => ?_, fun L y => ⟨fun hI => ?_, fun f u => inj ?_⟩, fun t y => ?_, fun v hv hCo ho => exists_harmonic_preimage_of_orthogonal g w hEx hSp hId lg H v hv hCo ho⟩
  · show _ = (cr g _).1 (g.e.symm (g.e x))
    rw [g.e.symm_apply_apply]
  · obtain ⟨U, n⟩ := N' y
    obtain ⟨C, hC⟩ := n.bd
    exact ⟨⟨|C|, fun x => (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun p => (hC p _).trans (le_abs_self _)⟩, fun Kf m Cu hD => n.dec Kf m Cu hD⟩
  · obtain ⟨y', hy'⟩ := truncW g H y k
    refine ⟨y', funext fun x => funext fun p => ?_⟩
    show (cr g (i y' p)).1 (g.e.symm x) = if p.1.card = k then (cr g (i y p)).1 (g.e.symm x) else 0
    rw [hy']
    by_cases hk : p.1.card = k
    · simp [hk]
    · simp [hk, continuousRep_zero]
  · refine ⟨⟨eqK y, fw_lattice_invariant g _, fun u x => ?_⟩, sm y⟩
    rw [← eqv u.1 y x, hI u, map_smul]; rfl
  · funext x
    rw [eqv, f.1.lev u x, map_smul]; rfl
  · refine MonoidAlgebra.induction_on (motive := fun t => h (M.π.asAlgebraHom t y) = heckeActionForm t (h y)) t (fun u => ?_) (fun a b ea eb => ?_) (fun s a ea => ?_)
    · funext x
      simp only [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, one_smul, heckeActionForm]
      rw [ArithmeticGroupCohomology.transl_single, one_smul, eqv]
    · rw [map_add, LinearMap.add_apply, map_add, ea, eb, AutomorphicCohomology.HarmonicRepresentativeHecke.heckeActionForm_add_left]
    · rw [map_smul, LinearMap.smul_apply, map_smul, ea, AutomorphicCohomology.HarmonicRepresentativeHecke.heckeActionForm_smul_left]
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter Function
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector IsStarShapedChart Disc)
open LocallySymmetricDeRham.BasicFormResolution (BasicForms dG tl pw const0 dGl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace PointwiseExactness
section cent
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
def z0 (S : Sym G A ι κ) : LocallySymmetricDeRham.CentralDirections S 0 where
  z := Fin.elim0
  orth := fun i => i.elim0
  Z := Fin.elim0
  hZ := fun j => j.elim0
  comm := fun j => j.elim0
  l := fun _ => 0
  l_mul := fun _ _ => by simp
  l_smooth := smooth_const_lieGroup 0
  l_K := fun _ _ => rfl
  l_Y := fun _ _ j => j.elim0
theorem eq_one_of_mem_Zc_z0 (S : Sym G A ι κ) {s : G} (h : s ∈ (z0 S).CentralFlowSubgroup) : s = 1 := by
  have e : {x | ∃ (j : Fin 0) (t : ℝ), x = S.ex ((z0 S).Z j) t} = ∅ := by
    ext x; simp
  unfold LocallySymmetricDeRham.CentralDirections.CentralFlowSubgroup at h
  rw [e, Subgroup.closure_empty] at h
  exact Subgroup.mem_bot.1 h
variable {Gf : Type} [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ)
  {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf}
theorem quot_id (hD : Disc Γ) (hO : OpenLev L) (hC : IsCompact (L.K : Set Gf)) :
    LocallySymmetricDeRham.Quot Γ (z0 S) ((MonoidHom.snd G Gf).comp Γ.subtype) (MonoidHom.id Gf) (MonoidHom.id Γ) L where
  ps := fun y => ⟨y, rfl⟩
  πs := fun y => ⟨y, rfl⟩
  cmp := fun γ => rfl
  kerLeCenter := fun x hx => by
    have : x = 1 := hx
    rw [this]; exact one_mem _
  ker := fun γ h => by
    have : γ = 1 := h
    subst this
    exact ⟨1, one_mem _, 1, S.K.one_mem, by simp, one_mem _⟩
  opn := by
    obtain ⟨h1, J, hJo, hJc, h, hχ⟩ := hO
    exact ⟨fun u => h1 _, J, hJo, hJc, h, fun u hu => hχ u hu⟩
  cpt := ⟨L.K, hC, fun u hu => ⟨u, hu, rfl⟩⟩
  prop := fun Q hQ => by
    have hc : IsCompact ((fun p : (G × Gf) × (G × Gf) => p.1 * p.2⁻¹) '' (Q ×ˢ Q)) :=
      (hQ.prod hQ).image (by fun_prop)
    refine ((hD _ hc).preimage (f := fun γ : Γ => (γ : G × Gf)) Subtype.val_injective.injOn).subset ?_
    rintro γ₀ ⟨γ, rfl, q, hq, q', hq', s, hs, e1, e2⟩
    have hs1 := eq_one_of_mem_Zc_z0 S hs
    subst hs1
    refine ⟨⟨(q', q), ⟨hq', hq⟩, ?_⟩, γ.2⟩
    have : (γ : G × Gf) * q = q' := Prod.ext (by simpa using e1) e2
    show q' * q⁻¹ = γ
    rw [← this]; simp
end cent
section pwx
variable {𝒢 T : Type} [Group 𝒢] [CommRing T] [Algebra ℂ T] {L : ArithmeticGroupCohomology.Level ℂ 𝒢} (a : L.Act T)
  {N N' N'' : Type} [AddCommGroup N] [Module ℂ N] [AddCommGroup N'] [Module ℂ N'] [AddCommGroup N''] [Module ℂ N'']
theorem exists_pw_eq_of_exact (u : N →ₗ[ℂ] N') (v' : N' →ₗ[ℂ] N'') (hex : ∀ n, v' n = 0 → ∃ m, u m = n) (v : ArithmeticGroupCohomology.Fn a N')
    (h : pw a v' v = 0) : ∃ m, pw a u m = v := by
  have hc : ∀ g, v' (v.val g) = 0 := fun g => congrArg (fun w : ArithmeticGroupCohomology.Fn a N'' => w.val g) h
  choose β hβ using fun g => hex _ (hc g)
  let o : 𝒢 → 𝒢 := fun g => Quotient.out (QuotientGroup.mk g : 𝒢 ⧸ L.K)
  refine ⟨⟨fun g => (L.χ (LocallySymmetricDeRham.BasicFormResolution.cK g)).val • β (o g), fun q g => ?_⟩, ArithmeticGroupCohomology.Fn.ext fun g => ?_⟩
  · show (L.χ (LocallySymmetricDeRham.BasicFormResolution.cK (g * q))).val • β (o (g * q)) = (L.χ q).val • (L.χ (LocallySymmetricDeRham.BasicFormResolution.cK g)).val • β (o g)
    have e := LocallySymmetricDeRham.BasicFormResolution.quotient_out_mk_mul_level (L₀ := L) g q
    simp only [o, e.1, e.2, map_mul, Units.val_mul, mul_comm, mul_smul]
  · show u ((L.χ (LocallySymmetricDeRham.BasicFormResolution.cK g)).val • β (o g)) = v.val g
    have e : g = o g * (LocallySymmetricDeRham.BasicFormResolution.cK (L₀ := L) g : 𝒢) := by simp [o, LocallySymmetricDeRham.BasicFormResolution.cK]
    rw [map_smul, hβ]
    conv_rhs => rw [e, show v.val (o g * _) = _ from v.2 (LocallySymmetricDeRham.BasicFormResolution.cK g) (o g)]
    rfl
theorem pw_injective (u : N →ₗ[ℂ] N') (hu : Injective u) : Injective (pw a u) := fun Φ Ψ h => ArithmeticGroupCohomology.Fn.ext fun g =>
  hu (congrArg (fun w : ArithmeticGroupCohomology.Fn a N' => w.val g) h)
end pwx
end PointwiseExactness
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter Function
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector IsStarShapedChart Disc)
open LocallySymmetricDeRham.BasicFormResolution (BasicForms dG tl pw const0 dGl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CoefficientDeRhamExactness
open PointwiseExactness
section gen
variable {𝒢 T Γ : Type} [Group 𝒢] [CommRing T] [Algebra ℂ T] [Group Γ] {L : ArithmeticGroupCohomology.Level ℂ 𝒢} (a : L.Act T) (i : Γ →* 𝒢)
  {N N' : Type} [AddCommGroup N] [Module ℂ N] [AddCommGroup N'] [Module ℂ N']
  (ρ : Representation ℂ Γ N) (ρ' : Representation ℂ Γ N')
def coefficientModuleMap (u : N →ₗ[ℂ] N') (hu : ∀ γ n, u (ρ γ n) = ρ' γ (u n)) : coefficientModule a ρ i ⟶ coefficientModule a ρ' i :=
  Rep.ofHom ⟨pw a u, fun γ => LinearMap.ext fun Φ => ArithmeticGroupCohomology.Fn.ext fun g => hu _ _⟩
end gen
section forms
variable {G A ι κ δ Γ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} [Group Γ] (V : Γ →* Matrix δ δ ℂ) (h : Γ →* G)
def TwistedTranslationRep (k : ℕ) : Representation ℂ Γ (δ → BasicForms S (z0 S) k) where
  toFun γ := matrixTensorOperator (V γ) (tl (h γ))
  map_one' := LinearMap.ext fun n => funext fun p => by
    show ∑ q, (V 1) p q • tl (h 1) (n q) = n p
    simp [Matrix.one_apply, LocallySymmetricDeRham.BasicFormResolution.leftTranslate_one]
  map_mul' γ γ' := LinearMap.ext fun n => funext fun p => by
    show ∑ q, (V (γ * γ')) p q • tl (h (γ * γ')) (n q) =
      ∑ r, V γ p r • tl (h γ) (∑ q, V γ' r q • tl (h γ') (n q))
    simp only [map_mul, Matrix.mul_apply, LocallySymmetricDeRham.BasicFormResolution.leftTranslate_mul₂, Finset.sum_smul, Finset.smul_sum, map_sum, map_smul, smul_smul]
    exact Finset.sum_comm
theorem Th_apply {k : ℕ} (γ : Γ) (n : δ → BasicForms S (z0 S) k) (p : δ) :
    TwistedTranslationRep V h k γ n p = ∑ q, V γ p q • tl (h γ) (n q) := rfl
variable (hD : ∀ k n, n ∈ BasicForms S (z0 S) k → dG S n ∈ BasicForms S (z0 S) (k + 1))
def dV (k : ℕ) : (δ → BasicForms S (z0 S) k) →ₗ[ℂ] (δ → BasicForms S (z0 S) (k + 1)) := (dGl (hD k)).compLeft δ
def e₀ : (δ → ℂ) →ₗ[ℂ] (δ → BasicForms S (z0 S) 0) := (const0 (S := S) (z := z0 S)).compLeft δ
theorem dV_Th_comm (k : ℕ) (γ : Γ) (n : δ → BasicForms S (z0 S) k) : dV hD k (TwistedTranslationRep V h k γ n) = TwistedTranslationRep V h (k + 1) γ (dV hD k n) :=
  funext fun b => by
    show dGl (hD k) (∑ q, V γ b q • tl (h γ) (n q)) = ∑ q, V γ b q • tl (h γ) (dGl (hD k) (n q))
    simp only [map_sum, map_smul, LocallySymmetricDeRham.BasicFormResolution.dGl_leftTranslate]
theorem e₀_th (γ : Γ) (v : δ → ℂ) : e₀ (matRep V γ v) = TwistedTranslationRep (S := S) V h 0 γ (e₀ v) := funext fun b => by
  show const0 ((matRep V γ v) b) = ∑ q, V γ b q • tl (h γ) (const0 (v q))
  have e : (matRep V γ v) b = ∑ q, V γ b q * v q := rfl
  rw [e, map_sum]
  simp only [LocallySymmetricDeRham.BasicFormResolution.translate_const₂, ← map_smul, smul_eq_mul]
variable {𝒢 T : Type} [Group 𝒢] [CommRing T] [Algebra ℂ T] {L : ArithmeticGroupCohomology.Level ℂ 𝒢} (a : L.Act T) (i : Γ →* 𝒢)
def TwistedDeRhamComplex (hDD : ∀ k n, n ∈ BasicForms S (z0 S) k → dG S (dG S n) = 0) : LocallySymmetricDeRham.RepComplex T Γ :=
  ⟨fun k => coefficientModule a (TwistedTranslationRep (S := S) V h k) i, fun k => coefficientModuleMap a i _ _ (dV hD k) (dV_Th_comm V h hD k), fun k v => by
    refine ArithmeticGroupCohomology.Fn.ext (a := a) (N := δ → BasicForms S (z0 S) (k + 1 + 1)) fun g => funext fun b => Subtype.ext ?_
    exact hDD _ _ (ArithmeticGroupCohomology.Fn.val (a := a) (N := δ → BasicForms S (z0 S) k) v g b).2⟩
def eR : coefficientModule a (matRep V) i ⟶ coefficientModule a (TwistedTranslationRep (S := S) V h 0) i := coefficientModuleMap a i _ _ e₀ (e₀_th V h)
theorem e₀_inj : Injective (e₀ (S := S) (δ := δ)) := fun v v' e => funext fun c => by
  have := congrArg (fun n : δ → BasicForms S (z0 S) 0 => (n c).1 1 ∅) e
  simpa [e₀, const0] using this
theorem eR_injective : Injective (eR (S := S) V h a i).hom := pw_injective a _ e₀_inj
variable (hDD : ∀ k n, n ∈ BasicForms S (z0 S) k → dG S (dG S n) = 0)
theorem d0_iff (hE0 : ∀ n, n ∈ BasicForms S (z0 S) 0 → dG S n = 0 → ∀ x x', n x = n x')
    (v : (TwistedDeRhamComplex V h hD a i hDD).X 0) : ((TwistedDeRhamComplex V h hD a i hDD).d 0).hom v = 0 ↔ v ∈ Set.range (eR (S := S) V h a i).hom := by
  constructor
  · intro hv
    refine exists_pw_eq_of_exact a e₀ (dV hD 0) (fun n hn => ?_) v hv
    exact ⟨fun c => (n c).1 1 ∅, funext fun c => (LocallySymmetricDeRham.BasicFormResolution.const0_eq (n c) (hE0 _ (n c).2
      (congrArg (fun u : δ → BasicForms S (z0 S) 1 => (u c).1) hn))).symm⟩
  · rintro ⟨φ, rfl⟩
    exact ArithmeticGroupCohomology.Fn.ext (a := a) (N := δ → BasicForms S (z0 S) 1) fun g => funext fun b => Subtype.ext (LocallySymmetricDeRham.BasicFormResolution.const0_closed _)
theorem twistedDeRhamComplex_exact (hE : ∀ k n, n ∈ BasicForms S (z0 S) (k + 1) → dG S n = 0 → ∃ m ∈ BasicForms S (z0 S) k, dG S m = n) (k : ℕ)
    (v : (TwistedDeRhamComplex V h hD a i hDD).X (k + 1)) (hv : ((TwistedDeRhamComplex V h hD a i hDD).d (k + 1)).hom v = 0) :
    v ∈ Set.range ((TwistedDeRhamComplex V h hD a i hDD).d k).hom := by
  refine exists_pw_eq_of_exact a (dV hD k) (dV hD (k + 1)) (fun n hn => ?_) v hv
  choose m hm hdm using fun c => hE k _ (n c).2 (congrArg (fun u : δ → BasicForms S (z0 S) (k + 2) => (u c).1) hn)
  exact ⟨fun c => ⟨m c, hm c⟩, funext fun c => Subtype.ext (hdm c)⟩
end forms
end CoefficientDeRhamExactness
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter Function
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector IsStarShapedChart Disc)
open LocallySymmetricDeRham.BasicFormResolution (BasicForms dG tl pw const0 dGl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CoefficientFormAcyclicity
open PointwiseExactness CoefficientDeRhamExactness
theorem fin_lem {J E δ : Type} [Fintype δ] [AddCommGroup E] [Module ℂ E] (w : J → ℂ) (V : δ → ℂ) (t : δ → J → E)
    (h : ∀ c, HasFiniteSupport fun j => w j • t c j) :
    ∑ᶠ j, w j • ∑ c, V c • t c j = ∑ c, V c • ∑ᶠ j, w j • t c j := by
  have e : ∀ j, w j • ∑ c, V c • t c j = ∑ c, V c • (w j • t c j) := fun j => by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun c _ => smul_comm _ _ _
  simp only [e]
  rw [finsum_sum_comm _ _ (fun c _ => ?_)]
  · exact Finset.sum_congr rfl fun c _ => (smul_finsum' _ (h c)).symm
  · exact (h c).subset fun j hj e => hj (by simp [e])
variable {G A ι κ δ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Fintype δ] [DecidableEq δ] [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
  {Γ : Subgroup (G × Gf)} {T : Type} [CommRing T] [Algebra ℂ T] {L : ArithmeticGroupCohomology.Level ℂ Gf}
abbrev hh (Γ : Subgroup (G × Gf)) : Γ →* G := (MonoidHom.fst G Gf).comp Γ.subtype
abbrev ii (Γ : Subgroup (G × Gf)) : Γ →* Gf := (MonoidHom.snd G Gf).comp Γ.subtype
theorem coe_sum {k : ℕ} (s : δ → ℂ) (n : δ → BasicForms S (z0 S) k) (x : G) :
    (∑ q, s q • n q).1 x = ∑ q, s q • (n q).1 x := by
  rw [Submodule.coe_sum (BasicForms S (z0 S) k) (fun q => s q • n q), Finset.sum_apply]; rfl
theorem lift_id (hs : Surjective (MonoidHom.id Γ)) (γ : Γ) : LocallySymmetricDeRham.BasicFormResolution.lift hs γ = hh Γ γ :=
  congrArg (fun x : Γ => (x : G × Gf).1) (surjInv_eq hs γ)
variable (a : L.Act T) {k : ℕ}
abbrev cp (b : δ) : ArithmeticGroupCohomology.Fn a (δ → BasicForms S (z0 S) k) →ₗ[T] ArithmeticGroupCohomology.Fn a (BasicForms S (z0 S) k) := pw a (LinearMap.proj b)
variable (hs : Surjective (MonoidHom.id Γ)) (hps : Surjective (MonoidHom.id Gf)) {f : G × Gf → ℝ}
  (hfS : ∀ y, UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun x => f (x, y)) (hfK : ∀ q ∈ S.K, ∀ x : G × Gf, f (x.1 * q, x.2) = f x)
  (hfZ : ∀ j t, ∀ x : G × Gf, f (x.1 * S.ex ((z0 S).Z j) t, x.2) = f x)
  (hfU : ∀ u, MonoidHom.id Gf u ∈ L.K → ∀ x : G × Gf, f (x.1, x.2 * u) = f x)
  (hLF : ∀ x : G × Gf, ∃ W ∈ 𝓝 x.1, {γ₀ : Γ | ∃ γ : Γ, MonoidHom.id Γ γ = γ₀ ∧ ∃ w ∈ W, f ((γ : G × Gf)⁻¹ * (w, x.2)) ≠ 0}.Finite)
def sgV : (Γ → ArithmeticGroupCohomology.Fn a (δ → BasicForms S (z0 S) k)) →+ ArithmeticGroupCohomology.Fn a (δ → BasicForms S (z0 S) k) where
  toFun F := ⟨fun g b => (LocallySymmetricDeRham.BasicFormResolution.sg hs hps hfS hfK hfZ hfU hLF a (fun γ => cp a b (F γ))).val g, fun q g => funext fun b =>
    (LocallySymmetricDeRham.BasicFormResolution.sg hs hps hfS hfK hfZ hfU hLF a (fun γ => cp a b (F γ))).2 q g⟩
  map_zero' := ArithmeticGroupCohomology.Fn.ext fun g => funext fun b => by
    have e : (fun γ : Γ => cp (S := S) (k := k) a b ((0 : Γ → ArithmeticGroupCohomology.Fn a (δ → BasicForms S (z0 S) k)) γ)) = 0 := funext fun γ => map_zero _
    show (LocallySymmetricDeRham.BasicFormResolution.sg hs hps hfS hfK hfZ hfU hLF a (fun γ => cp a b ((0 : Γ → ArithmeticGroupCohomology.Fn a (δ → BasicForms S (z0 S) k)) γ))).val g = 0
    rw [e, map_zero]; rfl
  map_add' F F' := ArithmeticGroupCohomology.Fn.ext fun g => funext fun b => by
    have e : (fun γ : Γ => cp (S := S) (k := k) a b ((F + F') γ)) = (fun γ => cp a b (F γ)) + fun γ => cp a b (F' γ) :=
      funext fun γ => map_add _ _ _
    show (LocallySymmetricDeRham.BasicFormResolution.sg hs hps hfS hfK hfZ hfU hLF a (fun γ => cp a b ((F + F') γ))).val g = _
    rw [e, map_add]; rfl
variable (V : Γ →* Matrix δ δ ℂ)
theorem sgV_equivariant (hq : LocallySymmetricDeRham.Quot Γ (z0 S) (ii Γ) (MonoidHom.id Gf) (MonoidHom.id Γ) L)
    (hK : LocallySymmetricDeRham.BasicFormResolution.KernelActsTriviallyOnBasicForms S (z0 S) (MonoidHom.id Γ)) (F : Γ → ArithmeticGroupCohomology.Fn a (δ → BasicForms S (z0 S) k)) (γ₀ : Γ) :
    sgV a hs hps hfS hfK hfZ hfU hLF (fun γ => coefficientRepresentation a (CoefficientDeRhamExactness.TwistedTranslationRep V (hh Γ) k) (ii Γ) γ₀ (F (γ₀⁻¹ * γ))) =
      coefficientRepresentation a (CoefficientDeRhamExactness.TwistedTranslationRep V (hh Γ) k) (ii Γ) γ₀ (sgV a hs hps hfS hfK hfZ hfU hLF F) :=
  ArithmeticGroupCohomology.Fn.ext fun g => funext fun b => Subtype.ext (funext fun x => by
    let H : δ → Γ → ArithmeticGroupCohomology.Fn a (BasicForms S (z0 S) k) := fun c γ => cp a c (F γ)
    let t : δ → Γ → Finset ι → ℂ := fun c γ => ((LocallySymmetricDeRham.BasicFormResolution.rho (ii Γ) a hs hK k γ₀ (H c (γ₀⁻¹ * γ))).val g).1 x
    have key : ∀ c, ∑ᶠ γ, ((LocallySymmetricDeRham.BasicFormResolution.wt hs hps f γ x g : ℝ) : ℂ) • t c γ =
        ((LocallySymmetricDeRham.BasicFormResolution.rho (ii Γ) a hs hK k γ₀ (LocallySymmetricDeRham.BasicFormResolution.sg hs hps hfS hfK hfZ hfU hLF a (H c))).val g).1 x := fun c =>
      congrArg (fun w : ArithmeticGroupCohomology.Fn a (BasicForms S (z0 S) k) => (w.val g).1 x) (LocallySymmetricDeRham.BasicFormResolution.sg_equivariant hs hps hfS hfK hfZ hfU hLF a hq hK (H c) γ₀)
    have e1 : ∀ γ, ((cp (S := S) a b (coefficientRepresentation a (CoefficientDeRhamExactness.TwistedTranslationRep V (hh Γ) k) (ii Γ) γ₀ (F (γ₀⁻¹ * γ)))).val g).1 x =
        ∑ q, V γ₀ b q • t q γ := fun γ => by
      show (CoefficientDeRhamExactness.TwistedTranslationRep V (hh Γ) k γ₀ ((F (γ₀⁻¹ * γ)).val ((ii Γ γ₀)⁻¹ * g)) b).1 x = _
      rw [CoefficientDeRhamExactness.Th_apply, coe_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [t, LocallySymmetricDeRham.BasicFormResolution.rho_val, lift_id]; rfl
    show ∑ᶠ γ, ((LocallySymmetricDeRham.BasicFormResolution.wt hs hps f γ x g : ℝ) : ℂ) •
        ((cp (S := S) a b (coefficientRepresentation a (CoefficientDeRhamExactness.TwistedTranslationRep V (hh Γ) k) (ii Γ) γ₀ (F (γ₀⁻¹ * γ)))).val g).1 x =
      (CoefficientDeRhamExactness.TwistedTranslationRep V (hh Γ) k γ₀ ((sgV a hs hps hfS hfK hfZ hfU hLF F).val ((ii Γ γ₀)⁻¹ * g)) b).1 x
    simp only [e1]
    rw [fin_lem _ _ t (fun c => LocallySymmetricDeRham.BasicFormResolution.wt_fs hs hps hLF a _ g x), CoefficientDeRhamExactness.Th_apply, coe_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [key]
    simp only [LocallySymmetricDeRham.BasicFormResolution.rho_val, lift_id]; rfl)
theorem sgV_const (hsum : ∀ σ : Γ → Γ, (∀ γ₀, MonoidHom.id Γ (σ γ₀) = γ₀) → ∀ x, ∑ᶠ γ₀, f ((σ γ₀ : G × Gf)⁻¹ * x) = 1)
    (v : ArithmeticGroupCohomology.Fn a (δ → BasicForms S (z0 S) k)) : sgV a hs hps hfS hfK hfZ hfU hLF (fun _ => v) = v :=
  ArithmeticGroupCohomology.Fn.ext fun g => funext fun b => by
    show (LocallySymmetricDeRham.BasicFormResolution.sg hs hps hfS hfK hfZ hfU hLF a (fun _ => cp a b v)).val g = v.val g b
    rw [LocallySymmetricDeRham.BasicFormResolution.weightedSum_const_basicForms hs hps hfS hfK hfZ hfU hLF a hsum]; rfl
include hs hps hfS hfK hfZ hfU hLF in
theorem acyclic_coefficientModule (hq : LocallySymmetricDeRham.Quot Γ (z0 S) (ii Γ) (MonoidHom.id Gf) (MonoidHom.id Γ) L)
    (hK : LocallySymmetricDeRham.BasicFormResolution.KernelActsTriviallyOnBasicForms S (z0 S) (MonoidHom.id Γ))
    (hsum : ∀ σ : Γ → Γ, (∀ γ₀, MonoidHom.id Γ (σ γ₀) = γ₀) → ∀ x, ∑ᶠ γ₀, f ((σ γ₀ : G × Gf)⁻¹ * x) = 1) (k : ℕ) :
    LocallySymmetricDeRham.Acyc (coefficientModule a (CoefficientDeRhamExactness.TwistedTranslationRep (S := S) V (hh Γ) k) (ii Γ)) :=
  LocallySymmetricDeRham.retractAcyclic_holds T Γ _ (sgV a hs hps hfS hfK hfZ hfU hLF) (fun F γ₀ => sgV_equivariant a hs hps hfS hfK hfZ hfU hLF V hq hK F γ₀)
    (fun v => sgV_const a hs hps hfS hfK hfZ hfU hLF hsum v)
end CoefficientFormAcyclicity
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter Function
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector IsStarShapedChart Disc)
open LocallySymmetricDeRham.BasicFormResolution (BasicForms dG tl pw const0 dGl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace DeRhamHeckeComparison
open PointwiseExactness CoefficientDeRhamExactness CoefficientFormAcyclicity
variable {G A ι κ δ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Fintype δ] [DecidableEq δ] [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
  (w : S.CoefficientSystem δ) {Γ : Subgroup (G × Gf)} {T : Type} [CommRing T] [Algebra ℂ T] {L : ArithmeticGroupCohomology.Level ℂ Gf}
variable (Gf) in
structure FlatFrameProperties : Prop where
  sm : ∀ c : Frm G Gf ι δ, IsSmoothForm S c ↔ ∀ a, LocallySymmetricDeRham.IsSmoothForm₂ S (flt w c a)
  de : ∀ c : Frm G Gf ι δ, IsSmoothForm S c → ∀ a, flt w (dExt w c) a = LocallySymmetricDeRham.dExt S (flt w c a)
  eq : ∀ (L : ArithmeticGroupCohomology.Level ℂ Gf) (c : Frm G Gf ι δ), IsEquivariantForm w ⊥ L c ↔ ∀ a, LocallySymmetricDeRham.IsEquivariantForm₃ S ⊥ L (flt w c a)
  un : ∀ F : δ → LocallySymmetricDeRham.Frm G Gf ι, ∃! c : Frm G Gf ι δ, flt w c = F
theorem fp (hF : Flat) (hLG : HasCompactOpenSubgroupBasis Gf) : FlatFrameProperties Gf w := by
  obtain ⟨-, h, hu, -⟩ := hF G A ι κ Gf δ S w hLG
  exact ⟨fun c => (h c).1, fun c hc a => ((h c).2.2.1 hc a).1, fun L c => ((h c).2.2.2.1 L).1, fun F => (hu F).1⟩
theorem flt_vec (c : Frm G Gf ι δ) (x : G × Gf) (P : Finset ι) :
    (fun a => flt w c a x P) = w.W x.1 *ᵥ (fun b => c x (P, b)) := rfl
theorem W_inj (y : G) {u u' : δ → ℂ} (h : w.W y *ᵥ u = w.W y *ᵥ u') : u = u' := by
  have := congrArg (fun v => w.W y⁻¹ *ᵥ v) h
  simpa [Matrix.mulVec_mulVec, ← map_mul] using this
theorem flt_ext {c c' : Frm G Gf ι δ} (h : ∀ a, flt w c a = flt w c' a) : c = c' := funext fun x => funext fun p => by
  have e : (fun b => c x (p.1, b)) = fun b => c' x (p.1, b) := W_inj w x.1 (by
    rw [← flt_vec, ← flt_vec]; funext a; rw [h a])
  exact congrFun e p.2
theorem flt_zero (a : δ) : flt w (0 : Frm G Gf ι δ) a = 0 := funext fun x => funext fun P => by simp [flt]
theorem flt_lin (c c' : Frm G Gf ι δ) (s : ℂ) (a : δ) : flt w (s • c + c') a = s • flt w c a + flt w c' a :=
  funext fun x => funext fun P => by
    simp [flt, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
variable {k : ℕ}
theorem deg_flt {c : Frm G Gf ι δ} (h : HasFormDegree k c) (a : δ) : LocallySymmetricDeRham.HasDegree₂ k (flt w c a) := fun x P hP => by
  simp [flt, h x (P, _) hP]
theorem deg_of {c : Frm G Gf ι δ} (h : ∀ a, LocallySymmetricDeRham.HasDegree₂ k (flt w c a)) : HasFormDegree k c := fun x p hp => by
  have e : (fun b => c x (p.1, b)) = 0 := W_inj w x.1 (by
    rw [← flt_vec]; funext a; simp [h a x p.1 hp])
  exact congrFun e p.2
theorem eqv_bot {c : Frm G Gf ι δ} (h : IsEquivariantForm w Γ L c) : IsEquivariantForm w ⊥ L c :=
  ⟨h.eqK, fun γ hγ x => by rw [Subgroup.mem_bot.1 hγ, one_mul], h.lev⟩
theorem flt_form (hf : FlatFrameProperties Gf w) {c : Frm G Gf ι δ} (h : Form w Γ L c) (b : δ) : LocallySymmetricDeRham.Form S ⊥ L (flt w c b) :=
  ⟨(hf.eq L c).1 (eqv_bot w h.1) b, (hf.sm c).1 h.2 b⟩
theorem flt_inv {c : Frm G Gf ι δ} {γ : G × Gf} (h : ∀ x, c (γ * x) = c x) (x : G × Gf) (P : Finset ι) :
    (fun a => flt w c a (γ * x) P) = w.W γ.1 *ᵥ (fun a => flt w c a x P) := by
  rw [flt_vec, flt_vec, Matrix.mulVec_mulVec, Prod.fst_mul, map_mul, h]
variable (a : L.Act T)
def mkF (hf : FlatFrameProperties Gf w) (c : Frm G Gf ι δ) (hc : Form w Γ L c ∧ HasFormDegree k c) : ArithmeticGroupCohomology.Fn a (δ → BasicForms S (z0 S) k) :=
  ⟨fun g b => ⟨fun x => flt w c b (x, g), (flt_form w hf hc.1 b).2 g, fun q hq x => (flt_form w hf hc.1 b).1.eqK q hq (x, g),
      fun j => j.elim0, fun x P h => deg_flt w hc.2 b (x, g) P h⟩,
    fun q g => funext fun b => Subtype.ext (funext fun x => (flt_form w hf hc.1 b).1.lev q (x, g))⟩
def FlatComponents (v : ArithmeticGroupCohomology.Fn a (δ → BasicForms S (z0 S) k)) : δ → LocallySymmetricDeRham.Frm G Gf ι := fun b x => (v.val x.2 b).1 x.1
def formOf (hf : FlatFrameProperties Gf w) (v : ArithmeticGroupCohomology.Fn a (δ → BasicForms S (z0 S) k)) : Frm G Gf ι δ := (hf.un (FlatComponents a v)).exists.choose
theorem flt_formOf (hf : FlatFrameProperties Gf w) (v : ArithmeticGroupCohomology.Fn a (δ → BasicForms S (z0 S) k)) : flt w (formOf w a hf v) = FlatComponents a v :=
  (hf.un (FlatComponents a v)).exists.choose_spec
theorem form_Fv (v : ArithmeticGroupCohomology.Fn a (δ → BasicForms S (z0 S) k)) (b : δ) : LocallySymmetricDeRham.Form S ⊥ L (FlatComponents a v b) :=
  ⟨⟨fun q hq x => (v.val x.2 b).2.2.1 q hq x.1, fun γ hγ x => by rw [Subgroup.mem_bot.1 hγ, one_mul],
    fun u x => by
      show (v.val (x.2 * u) b).1 x.1 = (L.χ u : ℂ) • (v.val x.2 b).1 x.1
      rw [show v.val (x.2 * u) = _ from v.2 u x.2]; rfl⟩, fun y => (v.val y b).2.1⟩
theorem isSmoothForm_formOf (hf : FlatFrameProperties Gf w) (v : ArithmeticGroupCohomology.Fn a (δ → BasicForms S (z0 S) k)) : IsSmoothForm S (formOf w a hf v) :=
  (hf.sm _).2 fun b => by rw [flt_formOf]; exact (form_Fv a v b).2
theorem formOf_bot (hf : FlatFrameProperties Gf w) (v : ArithmeticGroupCohomology.Fn a (δ → BasicForms S (z0 S) k)) : IsEquivariantForm w ⊥ L (formOf w a hf v) :=
  (hf.eq L _).2 fun b => by rw [flt_formOf]; exact (form_Fv a v b).1
theorem formOf_deg (hf : FlatFrameProperties Gf w) (v : ArithmeticGroupCohomology.Fn a (δ → BasicForms S (z0 S) k)) : HasFormDegree k (formOf w a hf v) :=
  deg_of w fun b => by rw [flt_formOf]; exact fun x P h => (v.val x.2 b).2.2.2.2 x.1 P h
abbrev TwistedCoefficientAction (w : S.CoefficientSystem δ) (Γ : Subgroup (G × Gf)) : Γ →* Matrix δ δ ℂ := w.W.comp (hh Γ)
abbrev rw' (w : S.CoefficientSystem δ) (a : L.Act T) (Γ : Subgroup (G × Gf)) (k : ℕ) :=
  coefficientRepresentation a (CoefficientDeRhamExactness.TwistedTranslationRep (S := S) (TwistedCoefficientAction w Γ) (hh Γ) k) (ii Γ)
theorem formOf_form (hf : FlatFrameProperties Gf w) (v : ArithmeticGroupCohomology.Fn a (δ → BasicForms S (z0 S) k)) (hv : ∀ γ, rw' w a Γ k γ v = v) :
    Form w Γ L (formOf w a hf v) ∧ HasFormDegree k (formOf w a hf v) := by
  refine ⟨⟨⟨(formOf_bot w a hf v).eqK, fun γ hγ x => ?_, (formOf_bot w a hf v).lev⟩, isSmoothForm_formOf w a hf v⟩, formOf_deg w a hf v⟩
  funext P'
  obtain ⟨P, e⟩ := P'
  have hx : ∀ P, (fun b => formOf w a hf v (γ * x) (P, b)) = fun b => formOf w a hf v x (P, b) := fun P => by
    refine W_inj w (γ * x).1 ?_
    rw [← flt_vec, Prod.fst_mul, map_mul, ← Matrix.mulVec_mulVec, ← flt_vec]
    funext b
    have e1 := congrArg (fun u : ArithmeticGroupCohomology.Fn a (δ → BasicForms S (z0 S) k) => ((u.val (γ * x).2 b).1 (γ * x).1) P) (hv ⟨γ, hγ⟩)
    simp only [flt_formOf]
    show (v.val (γ * x).2 b).1 (γ * x).1 P = ∑ q, w.W γ.1 b q * (v.val x.2 q).1 x.1 P
    rw [← e1]
    show ((CoefficientDeRhamExactness.TwistedTranslationRep (S := S) (TwistedCoefficientAction w Γ) (hh Γ) k ⟨γ, hγ⟩ (v.val (γ.2⁻¹ * (γ * x).2)) b).1 (γ * x).1) P = _
    rw [CoefficientDeRhamExactness.Th_apply, CoefficientFormAcyclicity.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    have e2 : γ.2⁻¹ * (γ * x).2 = x.2 := by simp
    have e3 : (hh Γ ⟨γ, hγ⟩)⁻¹ * (γ * x).1 = x.1 := by simp
    rw [e2]
    show w.W γ.1 b q • ((v.val x.2 q).1 ((hh Γ ⟨γ, hγ⟩)⁻¹ * (γ * x).1)) P = _
    rw [e3]; rfl
  exact congrFun (hx P) e
theorem mk_inv (hf : FlatFrameProperties Gf w) (c : Frm G Gf ι δ) (hc : Form w Γ L c ∧ HasFormDegree k c) (γ : Γ) :
    rw' w a Γ k γ (mkF w a hf c hc) = mkF w a hf c hc :=
  ArithmeticGroupCohomology.Fn.ext fun g => funext fun b => Subtype.ext (funext fun x => funext fun P => by
    have hi : ∀ y, c ((γ : G × Gf) * y) = c y := hc.1.1.inv _ γ.2
    have e := congrFun (flt_inv w hi ((γ : G × Gf)⁻¹ * (x, g)) P) b
    simp only [mul_inv_cancel_left] at e
    show ((CoefficientDeRhamExactness.TwistedTranslationRep (S := S) (TwistedCoefficientAction w Γ) (hh Γ) k γ ((mkF w a hf c hc).val ((ii Γ γ)⁻¹ * g)) b).1 x) P = flt w c b (x, g) P
    rw [e, CoefficientDeRhamExactness.Th_apply, CoefficientFormAcyclicity.coe_sum, Finset.sum_apply]
    rfl)
theorem formOf_mk (hf : FlatFrameProperties Gf w) (c : Frm G Gf ι δ) (hc : Form w Γ L c ∧ HasFormDegree k c) :
    formOf w a hf (mkF w a hf c hc) = c :=
  flt_ext w fun b => by rw [flt_formOf]; rfl
theorem mk_formOf (hf : FlatFrameProperties Gf w) (v : ArithmeticGroupCohomology.Fn a (δ → BasicForms S (z0 S) k)) (hc : Form w Γ L (formOf w a hf v) ∧ HasFormDegree k (formOf w a hf v)) :
    mkF w a hf _ hc = v := ArithmeticGroupCohomology.Fn.ext fun g => funext fun b => Subtype.ext (funext fun x => by
  show flt w (formOf w a hf v) b (x, g) = (v.val g b).1 x
  rw [flt_formOf]; rfl)
theorem mk_lin (hf : FlatFrameProperties Gf w) (c c' : Frm G Gf ι δ) (hc : Form w Γ L c ∧ HasFormDegree k c) (hc' : Form w Γ L c' ∧ HasFormDegree k c') (s : ℂ)
    (h : Form w Γ L (s • c + c') ∧ HasFormDegree k (s • c + c')) :
    mkF w a hf (s • c + c') h = s • mkF w a hf c hc + mkF w a hf c' hc' :=
  ArithmeticGroupCohomology.Fn.ext fun g => funext fun b => Subtype.ext (funext fun x => by
    show flt w (s • c + c') b (x, g) = s • flt w c b (x, g) + flt w c' b (x, g)
    rw [flt_lin]; rfl)
variable (hD : ∀ k n, n ∈ BasicForms S (z0 S) k → dG S n ∈ BasicForms S (z0 S) (k + 1))
theorem mk_d (hf : FlatFrameProperties Gf w) (c c' : Frm G Gf ι δ) (hc : Form w Γ L c ∧ HasFormDegree k c) (hc' : Form w Γ L c' ∧ HasFormDegree (k + 1) c')
    (h : dExt w c = c') : pw a (dV hD k) (mkF w a hf c hc) = mkF w a hf c' hc' :=
  ArithmeticGroupCohomology.Fn.ext fun g => funext fun b => Subtype.ext (funext fun x => by
    show LocallySymmetricDeRham.dExt S (flt w c b) (x, g) = flt w c' b (x, g)
    rw [← hf.de c hc.1.2, h])
theorem d_formOf (hf : FlatFrameProperties Gf w) (v : ArithmeticGroupCohomology.Fn a (δ → BasicForms S (z0 S) k)) :
    dExt w (formOf w a hf v) = formOf w a hf (pw a (dV hD k) v) :=
  flt_ext w fun b => by
    rw [hf.de _ (isSmoothForm_formOf w a hf v), flt_formOf, flt_formOf]; rfl
theorem formOf_zero (hf : FlatFrameProperties Gf w) : formOf w a hf (0 : ArithmeticGroupCohomology.Fn a (δ → BasicForms S (z0 S) k)) = 0 :=
  flt_ext w fun b => by rw [flt_formOf, flt_zero]; rfl
def evF (x : G) (b : δ) : (Finset ι × δ → ℂ) →ₗ[ℂ] (Finset ι → ℂ) where
  toFun u := fun P => ∑ e, w.W x b e * u (P, e)
  map_add' u u' := funext fun P => by simp [mul_add, Finset.sum_add_distrib]
  map_smul' s u := funext fun P => by simp [Finset.mul_sum, mul_left_comm]
def evN (x : G) (b : δ) : (δ → BasicForms S (z0 S) k) →ₗ[ℂ] (Finset ι → ℂ) where
  toFun n := (n b).1 x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem heckeActionForm_eq_formOf_smul (hf : FlatFrameProperties Gf w) (c : Frm G Gf ι δ) (hc : Form w Γ L c ∧ HasFormDegree k c) (t : T) :
    heckeActionForm (a.op t) c = formOf w a hf (t • mkF w a hf c hc) :=
  flt_ext w fun b => by
    rw [flt_formOf]
    funext x
    show evF w x.1 b (ArithmeticGroupCohomology.transl _ (a.op t) (fun y => c (x.1, y)) x.2) =
      evN x.1 b (ArithmeticGroupCohomology.transl _ (a.op t) (mkF w a hf c hc).val x.2)
    rw [← LocallySymmetricDeRham.BasicFormResolution.transl_lin, ← LocallySymmetricDeRham.BasicFormResolution.transl_lin]
    rfl
end DeRhamHeckeComparison
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter Function
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector IsStarShapedChart Disc)
open LocallySymmetricDeRham.BasicFormResolution (BasicForms dG tl pw const0 dGl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
open PointwiseExactness CoefficientDeRhamExactness CoefficientFormAcyclicity DeRhamHeckeComparison
theorem deRhamIsomorphism_holds : DeRhamIsomorphism := by
  intro hFlatFrameAtMovingPoint hCalc G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w hLG hStar Γ T _ _ L a hDisc hO hC k
  have hf := fp (S := S) w hFlatFrameAtMovingPoint hLG
  have hDG := LocallySymmetricDeRham.BasicFormResolution.basicFormResolution_dG_holds LocallySymmetricDeRham.calc_holds G A ι κ Gf S hLG 0 (z0 S)
  have hD : ∀ k n, n ∈ BasicForms S (z0 S) k → dG S n ∈ BasicForms S (z0 S) (k + 1) := fun k n hn => (hDG k n hn).1
  have hDD : ∀ k n, n ∈ BasicForms S (z0 S) k → dG S (dG S n) = 0 := fun k n hn => (hDG k n hn).2
  obtain ⟨hE0, hE⟩ := LocallySymmetricDeRham.BasicFormResolution.exG_holds LocallySymmetricDeRham.calc_holds LocallySymmetricDeRham.poincareLemmaSymmetricSpace_holds G A ι κ Gf S hLG hStar 0 (z0 S)
  have hq := quot_id (Γ := Γ) S hDisc hO hC
  obtain ⟨f, -, hfS, hfK, hfZ, hfU, hLF, hsum⟩ := LocallySymmetricDeRham.BasicFormResolution.invariantPartitionOfUnity_holds G A ι κ Gf S hLG Γ 0 (z0 S) Γ Gf (ii Γ)
    (MonoidHom.id Gf) (MonoidHom.id Γ) L hq
  have hA := LocallySymmetricDeRham.BasicFormResolution.adC_holds G A ι κ Gf S hLG
  have hK := LocallySymmetricDeRham.BasicFormResolution.kernelActsTriviallyOnBasicForms_of_quot hq hA
  have hs := hq.πs
  have hps := hq.ps
  obtain ⟨cl', hsurj, hlin, hinj0, hker⟩ := LocallySymmetricDeRham.res_holds T Γ (coefficientModule a (matRep (TwistedCoefficientAction w Γ)) (ii Γ))
    (TwistedDeRhamComplex (TwistedCoefficientAction w Γ) (hh Γ) hD a (ii Γ) hDD) (eR (TwistedCoefficientAction w Γ) (hh Γ) a (ii Γ)) (eR_injective _ _ a _)
    (d0_iff _ _ hD a _ hDD hE0) (twistedDeRhamComplex_exact _ _ hD a _ hDD hE)
    (fun k => acyclic_coefficientModule a hs hps hfS hfK hfZ hfU hLF (TwistedCoefficientAction w Γ) hq hK hsum k)
  have hcalc := hCalc G A ι κ Gf δ S w hLG Γ L
  have cl0 : ∀ k, cl' k 0 = 0 := fun k => by
    have := hlin k 0 0 1 (fun γ => map_zero _) (map_zero _) (fun γ => map_zero _) (map_zero _)
    simpa using this
  let P : Frm G Gf ι δ → Prop := fun c => Form w Γ L c ∧ HasFormDegree k c
  have mkC : ∀ c (hc : P c), dExt w c = 0 → ((TwistedDeRhamComplex (TwistedCoefficientAction w Γ) (hh Γ) hD a (ii Γ) hDD).d k).hom (mkF w a hf c hc) = 0 :=
    fun c hc h => ArithmeticGroupCohomology.Fn.ext (a := a) (N := δ → BasicForms S (z0 S) (k + 1)) fun g => funext fun b => Subtype.ext (funext fun x => by
      show LocallySymmetricDeRham.dExt S (flt w c b) (x, g) = 0
      rw [← hf.de c hc.1.2, h, flt_zero]; rfl)
  have minv : ∀ c (hc : P c) γ, rw' w a Γ k γ (mkF w a hf c hc) = mkF w a hf c hc := fun c hc γ => mk_inv w a hf c hc γ
  refine ⟨fun c => if h : P c then cl' k (mkF w a hf c h) else 0, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro c c' s hcF hcD hcc hc'F hc'D hc'c
    have h'' : P (s • c + c') := ⟨(hcalc.1 c c' s hcF hc'F).1, fun x p hp => by simp [hcD x p hp, hc'D x p hp]⟩
    simp only [dif_pos h'', dif_pos (show P c from ⟨hcF, hcD⟩), dif_pos (show P c' from ⟨hc'F, hc'D⟩)]
    rw [mk_lin w a hf c c' ⟨hcF, hcD⟩ ⟨hc'F, hc'D⟩ s h'', ← algebraMap_smul T s]
    exact hlin k _ _ _ (minv c _) (mkC c _ hcc) (minv c' _) (mkC c' _ hc'c)
  · intro x
    obtain ⟨v, hv, hvc, rfl⟩ := hsurj k x
    have hP := formOf_form w a hf v hv
    refine ⟨formOf w a hf v, hP.1, hP.2, ?_, ?_⟩
    · rw [d_formOf w a hD hf v]
      exact (congrArg (formOf w a hf) hvc).trans (formOf_zero w a hf)
    · exact (dif_pos hP).trans (congrArg (cl' k) (mk_formOf w a hf v hP))
  · intro c hcF hcD hcc
    have hc : P c := ⟨hcF, hcD⟩
    have hzF : Form w Γ L (0 : Frm G Gf ι δ) := by
      have := (hcalc.1 c c (-1) hcF hcF).1
      rwa [show (-1 : ℂ) • c + c = 0 by funext x; simp] at this
    have hzd : dExt w (0 : Frm G Gf ι δ) = 0 := by
      have := (hcalc.1 c c (-1) hcF hcF).2.1
      rw [show (-1 : ℂ) • c + c = 0 by funext x; simp] at this
      rw [this]; funext x; simp
    simp only [dif_pos hc]
    rcases k with _ | k'
    · constructor
      · intro h0
        have hm := hinj0 _ (minv c hc) (mkC c hc hcc) h0
        have c0 : c = 0 := by
          rw [← formOf_mk w a hf c hc]
          exact (congrArg (formOf w a hf) hm).trans (formOf_zero w a hf)
        exact ⟨0, hzF, by rw [hzd, c0]⟩
      · rintro ⟨β, hβF, hβ⟩
        have c0 : c = 0 := flt_ext w fun b => by
          rw [flt_zero]
          exact LocallySymmetricDeRham.BasicFormResolution.eq_zero_of_hasDegree_zero_of_exact (deg_flt w hcD b) (by rw [← hβ]; exact (hf.de β hβF.2 b).symm)
        have : mkF w a hf c hc = 0 := ArithmeticGroupCohomology.Fn.ext (a := a) (N := δ → BasicForms S (z0 S) 0) fun g => funext fun b => Subtype.ext (funext fun x => by
          show flt w c b (x, g) = 0
          rw [c0, flt_zero]; rfl)
        rw [this]; exact cl0 0
    · rw [hker k' _ (minv c hc) (mkC c hc hcc)]
      constructor
      · rintro ⟨u, hu, hdu⟩
        have hP := formOf_form w a hf u hu
        refine ⟨formOf w a hf u, hP.1, ?_⟩
        rw [d_formOf w a hD hf u]
        exact (congrArg (formOf w a hf) hdu).trans (formOf_mk w a hf c hc)
      · rintro ⟨β, hβF, hβ⟩
        have hpd := (hcalc.2.1 β hβF).2.2.2.2.2.2.1 k'
        have hP : Form w Γ L (degreePart₂ k' β) ∧ HasFormDegree k' (degreePart₂ k' β) := ⟨hpd.1, fun x p h => if_neg h⟩
        have hdc : dExt w (degreePart₂ k' β) = c := by
          rw [hpd.2.1, hβ]; funext x p
          unfold degreePart₂; split_ifs with h
          · rfl
          · exact (hcD x p h).symm
        exact ⟨mkF w a hf _ hP, fun γ => mk_inv w a hf _ hP γ, mk_d w a hD hf _ c hP hc hdc⟩
  · intro c t hcF hcD hcc
    have hc : P c := ⟨hcF, hcD⟩
    have hv : ∀ γ, rw' w a Γ k γ (t • mkF w a hf c hc) = t • mkF w a hf c hc := fun γ => by
      rw [map_smul, minv c hc]
    have hP := formOf_form w a hf _ hv
    rw [heckeActionForm_eq_formOf_smul w a hf c hc t]
    show (if h : P (formOf w a hf (t • mkF w a hf c hc)) then cl' k (mkF w a hf _ h) else 0) =
      t • (if h : P c then cl' k (mkF w a hf c h) else 0)
    rw [dif_pos hP, dif_pos hc]
    have := hlin k _ 0 t (minv c hc) (mkC c hc hcc) (fun γ => map_zero _) (map_zero _)
    simp only [add_zero, cl0] at this
    exact (congrArg (cl' k) (mk_formOf w a hf _ hP)).trans this
end AutomorphicCohomology
end
end
