import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.GroupCohomology.TwistedComplex
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Duality
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.SmoothLocalSections
import Gln.Functoriality.SmallRank.HarmonicAnalysis.BumpFunctions.InvariantCutoff
section
open scoped Matrix Topology
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace TwistedModuleAcyclicity
open LocallySymmetricDeRham LocallySymmetricDeRham.CentrelessPartitionOfUnity LocallySymmetricDeRham.FormTranslation LocallySymmetricDeRham.FormComplexRepresentation LocallySymmetricDeRham.CompactSupportCodifferential LocallySymmetricDeRham.DualFormComplex LocallySymmetricDeRham.FormPairingChainMap TwistedComplexByRepresentation
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {Γ : Subgroup (G × Gf)}
  {L : ArithmeticGroupCohomology.Level ℂ Gf} {f : G × Gf → ℝ}
theorem acyclic_twist_rho (hA : RetractAcyclic) (h : SmoothPartitionOfUnityMod S Γ L f) (k : ℕ) (U : Γ →* Matrix δ δ ℂ) : Acyc (twX (Rep.of (rho S L Γ (ι := ι) k)) U) := by
  refine acyc_tw hA (Rep.of (rho S L Γ k)) U (FormResolutionAcyclic.partitionSumHom L h k) (fun s F => ?_) (fun F γ₀ => ?_) fun v => ?_
  · refine Subtype.ext (funext fun x => ?_)
    show FormResolutionAcyclic.sg f (fun γ => s • (F γ : sp S L (ι := ι) k).1) x = s • FormResolutionAcyclic.sg f (fun γ => (F γ : sp S L (ι := ι) k).1) x
    rw [FormResolutionAcyclic.weightedSum_eq_finset_sum (FormResolutionAcyclic.mem_at h x), FormResolutionAcyclic.weightedSum_eq_finset_sum (FormResolutionAcyclic.mem_at h x), Finset.smul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp only [Pi.smul_apply]; rw [smul_comm]
  · refine Subtype.ext (funext fun x => ?_)
    exact FormResolutionAcyclic.weightedSum_translate (fun γ => (F γ : sp S L (ι := ι) k).1) γ₀ x
  · exact Subtype.ext (FormResolutionAcyclic.weightedSum_const h _)
theorem acyclic_twist_rho_prime (hA : RetractAcyclic) (h : SmoothPartitionOfUnityMod S Γ L f) (k : ℕ) (U : Γ →* Matrix δ δ ℂ) : Acyc (twX (Rep.of (rho' S L Γ (ι := ι) k)) U) := by
  refine acyc_tw hA (Rep.of (rho' S L Γ k)) U (DualResolutionAcyclic.partitionSumDualHom L h k) (fun s F => ?_) (fun F γ₀ => ?_) fun v => DualResolutionAcyclic.sgm_of_const h v
  · apply Subtype.ext; funext y; ext φ
    show ∑ᶠ γ, s * (F γ : sp' S L (ι := ι) k).1 y (DualResolutionAcyclic.tF h y φ γ) = s * ∑ᶠ γ, (F γ : sp' S L (ι := ι) k).1 y (DualResolutionAcyclic.tF h y φ γ)
    rw [mul_finsum]
  · apply Subtype.ext; funext y; ext φ
    change ∑ᶠ γ, _ = (DualResolutionAcyclic.partitionSumDualHom L h k F).1 _ _
    rw [DualResolutionAcyclic.partitionSumDualHom_apply, ← finsum_comp_equiv (Equiv.mulLeft γ₀)]
    refine finsum_congr fun δ' => ?_
    change ((F (γ₀⁻¹ * (γ₀ * δ'))).1 _ _) = _
    rw [inv_mul_cancel_left]
    congr 1
    apply Subtype.ext; funext x
    have e : (((γ₀ * δ' : Γ) : G × Gf))⁻¹ * ((γ₀ : G × Gf).1 * x, y) = (δ' : G × Gf)⁻¹ * (x, (γ₀ : G × Gf).2⁻¹ * y) :=
      Prod.ext (by simp [mul_assoc]) (by simp [mul_assoc])
    change f (((γ₀ * δ' : Γ) : G × Gf)⁻¹ * ((γ₀ : G × Gf).1 * x, y)) • φ.1 ((γ₀ : G × Gf).1 * x) =
      f ((δ' : G × Gf)⁻¹ * (x, (γ₀ : G × Gf).2⁻¹ * y)) • φ.1 ((γ₀ : G × Gf).1 * x)
    rw [e]
end TwistedModuleAcyclicity
end AutomorphicCohomology
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates UnitaryBaseChange.HarmonicModuleAction LocallySymmetricDeRham.NearUniformOrthogonality
open scoped Kronecker InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace WeakDifferentialPrimitive
variable {G A : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {δ : Type} [Fintype δ] [DecidableEq δ]
  {S : Sym G A ι κ} (w : S.CoefficientSystem δ) (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {σ : UnitaryContinuousRep G}
def weakDifferential (σ : UnitaryContinuousRep G) (a : G → ℂ) (x : Finset ι × δ → σ.E) : Finset ι × δ → σ.E := fun p =>
  ∑ i, ∑ q, (-((eps ℂ i ⊗ₖ (1 : Matrix δ δ ℂ)) p q • opE μ σ (RightDerivative₂ S.toLG (S.Y i) a) (x q)) +
    (eps ℂ i ⊗ₖ w.dW (S.Y i)) p q • opE μ σ a (x q))
theorem differential_apply₃ (x : Finset ι × δ → SmoothVectors₄ S σ) (p) : (dd σ w x p).1 =
    ∑ i, ∑ q, ((eps ℂ i ⊗ₖ (1 : Matrix δ δ ℂ)) p q • S.DL σ (S.Y i) (x q).1 + (eps ℂ i ⊗ₖ w.dW (S.Y i)) p q • (x q).1) := by
  have := congrFun (d_val w x) p
  rw [val_ap] at this
  rw [← this]
  simp [Sym.CoefficientSystem.d, matrixTensorOperator_apply, val_ap, Finset.sum_apply, Finset.sum_add_distrib]
theorem dWc_sub {W : Submodule ℂ σ.E} (hW : σ.IsClosedInvariant W) {a : G → ℂ} (h : IsLocallySmooth S.toLG a) (hc : HasCompactSupport a)
    (x : Finset ι × δ → W) (p) : ((weakDifferential w μ (σ.sub hW) a x p : W) : σ.E) = weakDifferential w μ σ a (fun q => (x q).1) p := by
  have ia : Integrable a μ := h.cont.integrable_of_hasCompactSupport hc
  have ib : ∀ i, Integrable (RightDerivative₂ S.toLG (S.Y i) a) μ := fun i => (h.integral_rightDeriv_eq_zero μ hc _).1
  simp only [weakDifferential, Submodule.coe_neg, Submodule.coe_sum, Submodule.coe_add, Submodule.coe_smul, coe_opE_subrepresentation μ hW (ib _), coe_opE_subrepresentation μ hW ia]
theorem dWc_P (W : Submodule ℂ σ.E) [W.HasOrthogonalProjection] (hW : σ.IsClosedInvariant W) {a : G → ℂ} (h : IsLocallySmooth S.toLG a)
    (hc : HasCompactSupport a) (x : Finset ι × δ → σ.E) (p) :
    weakDifferential w μ σ a (fun q => W.starProjection (x q)) p = W.starProjection (weakDifferential w μ σ a x p) := by
  have ia : Integrable a μ := h.cont.integrable_of_hasCompactSupport hc
  have ib : ∀ i, Integrable (RightDerivative₂ S.toLG (S.Y i) a) μ := fun i => (h.integral_rightDeriv_eq_zero μ hc _).1
  simp only [weakDifferential, map_neg, map_add, map_sum, map_smul, opE_starProjection μ W hW (ib _), opE_starProjection μ W hW ia]
theorem weakDifferential_eq_op_differential {a : G → ℂ} (h : IsLocallySmooth S.toLG a) (hc : HasCompactSupport a)
    (x : Finset ι × δ → SmoothVectors₄ S σ) (p) : weakDifferential w μ σ a (fun q => (x q).1) p = opE μ σ a (dd σ w x p).1 := by
  have ia : Integrable a μ := h.cont.integrable_of_hasCompactSupport hc
  rw [differential_apply₃ w x p, opE_eq_op_of_integrable μ ia]
  simp only [weakDifferential, map_sum, map_add, map_smul, ibp μ h hc _ (x _).2, smul_neg, neg_neg, opE_eq_op_of_integrable μ ia]
theorem codifferential_apply_eq_zero_of_card_ne {π : UnitaryContinuousRep G} (x : Finset ι × δ → SmoothVectors₄ S π) {k : ℕ} (hk : ∀ p : Finset ι × δ, p.1.card ≠ k + 1 → x p = 0)
    (p : Finset ι × δ) (hp : p.1.card ≠ k) : ds π w x p = 0 := by
  have e : ds π w x p = ∑ i, ∑ q, ((eps ℂ i)ᵀ ⊗ₖ (1 : Matrix δ δ ℂ)) p q • bb π w (S.Y i) x q := by
    simp [ds, LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply, leftKroneckerOperator_eq, matrixTensorOperator_apply]
  rw [e]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun q _ => ?_
  by_cases hq : q.1.card = k + 1
  · have : eps ℂ i q.1 p.1 = 0 := by
      by_contra h
      have := eps_deg i _ _ h
      omega
    simp [kroneckerMap_apply, this]
  · have : bb π w (S.Y i) x q = 0 := by
      simp only [bb, LinearMap.sub_apply, Pi.sub_apply, PP_apply₂, rightKroneckerOperator_eq, matrixTensorOperator_apply]
      rw [hk q hq, map_zero, sub_zero]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases e : q.1 = r.1
      · rw [show x r = 0 from hk r (e ▸ hq)]; simp
      · simp [kroneckerMap_apply, Matrix.one_apply_ne e]
    rw [this, smul_zero]
theorem absPrim (hcomp : ∀ (a : G → ℂ) (h : Integrable a μ), Continuous a → HasCompactSupport a →
      IsCompactOperator (σ.op μ h)) {Z : ℕ → Submodule ℂ σ.E} (hZ : ∀ m, σ.IsClosedInvariant (Z m)) [∀ m, (Z m).HasOrthogonalProjection]
    (c : ℕ → ℝ) (ho : ∀ m m', m ≠ m' → Z m ⟂ Z m') (hd : (⨆ m, Z m).topologicalClosure = ⊤)
    (hc : ∀ m, S.CasimirActsByScalar (σ.sub (hZ m)) (c m))
    (hspec : ∀ m, (∀ x ∈ w.RelativeLieCochains (σ.sub (hZ m)), ∀ p, S.SmV (σ.sub (hZ m)) (x p)) ∧ (w.RelativeLieCochains (σ.sub (hZ m)) ≠ ⊥ → c m ≤ w.cas))
    {x : Finset ι × δ → σ.E} (hx : x ∈ w.RelativeLieCochains σ)
    (hcl : ∀ a : G → ℂ, IsLocallySmooth S.toLG a → HasCompactSupport a → ∀ p, weakDifferential w μ σ a x p = 0)
    (horth : ∀ y ∈ w.RelativeLieCochains σ, (∀ p, y p ∈ WeakCasimirEigenspace S σ w.cas) → ∑ p, ⟪x p, y p⟫_ℂ = 0) (k : ℕ)
    (hk : ∀ p : Finset ι × δ, p.1.card ≠ k + 1 → x p = 0) :
    ∃ u ∈ w.RelativeLieCochains σ, (∀ p : Finset ι × δ, p.1.card ≠ k → u p = 0) ∧
      ∀ a : G → ℂ, IsLocallySmooth S.toLG a → HasCompactSupport a → ∀ p, weakDifferential w μ σ a u p = opE μ σ a (x p) := by
  let xm : ∀ m, Finset ι × δ → (σ.sub (hZ m)).E := fun m p => (Z m).orthogonalProjectionOnto (x p)
  have xmC : ∀ m, xm m ∈ w.RelativeLieCochains (σ.sub (hZ m)) := fun m => lift_P w (hZ m) hx
  let X : ∀ m, Finset ι × δ → SmoothVectors₄ S (σ.sub (hZ m)) := fun m p => ⟨xm m p, (hspec m).1 _ (xmC m) p⟩
  have XC : ∀ m, X m ∈ SmoothInvariantCochains (σ.sub (hZ m)) w := xmC
  have Xc : ∀ m p, (((X m p).1 : Z m) : σ.E) = (Z m).starProjection (x p) := fun m p => rfl
  have Xn : ∀ m p, ‖X m p‖ = ‖(Z m).starProjection (x p)‖ := fun m p => rfl
  have ddX : ∀ m, dd (σ.sub (hZ m)) w (X m) = 0 := fun m => funext fun p => Subtype.ext (by
    refine op_zero (S := S) μ fun a ha hac => ?_
    rw [← weakDifferential_eq_op_differential w μ ha hac (X m) p]
    refine Subtype.ext ?_
    rw [dWc_sub w μ (hZ m) ha hac]
    have := dWc_P w μ (Z m) (hZ m) ha hac x p
    rw [hcl a ha hac p, map_zero] at this
    exact this)
  have lamP : ∀ m, c m = w.cas → X m = 0 := fun m hm => by
    have := horth _ (coe_Co w (hZ m) (xmC m)) fun p => coe_mem_Zc_of_subrep (hZ m) (by rw [← hm]; exact mem_Zc_of_casimirActsByScalar (hc m) _)
    have e : ∀ p, ⟪x p, ((xm m p : Z m) : σ.E)⟫_ℂ = ((‖(Z m).starProjection (x p)‖ ^ 2 : ℝ) : ℂ) := fun p => inner_P _ _
    simp only [e] at this
    have h2 : ∑ p, ‖(Z m).starProjection (x p)‖ ^ 2 = 0 := by exact_mod_cast this
    refine funext fun p => ?_
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).1 h2 p (Finset.mem_univ p)
    have h4 : (Z m).starProjection (x p) = 0 := by simpa using h3
    exact Subtype.ext (Subtype.ext h4)
  obtain ⟨gp, gp0, gp1, hgp⟩ : ∃ gp : ℝ, 0 < gp ∧ gp ≤ 1 ∧ ∀ m, X m ≠ 0 → gp ≤ w.cas - c m := by
    have hF := gap_fin w μ hcomp hZ c ho hc (w.cas - 1) fun m => (hspec m).1
    obtain ⟨gp, g0, g1, hg⟩ := fin_pos (hF.subset (t := {m | w.cas - 1 ≤ c m ∧ w.RelativeLieCochains (σ.sub (hZ m)) ≠ ⊥ ∧ c m ≠ w.cas})
      fun m hm => ⟨hm.1, hm.2.1⟩) (fun m => w.cas - c m) fun m hm =>
        sub_pos.2 (lt_of_le_of_ne ((hspec m).2 hm.2.1) hm.2.2)
    refine ⟨gp, g0, g1, fun m hm => ?_⟩
    have hne : w.RelativeLieCochains (σ.sub (hZ m)) ≠ ⊥ := fun hb => hm (funext fun p => Subtype.ext (by
      have : xm m ∈ (⊥ : Submodule ℂ _) := hb ▸ xmC m
      exact congrFun ((Submodule.mem_bot ℂ).1 this) p))
    have hcm : c m ≠ w.cas := fun h => hm (lamP m h)
    by_cases h : w.cas - 1 ≤ c m
    · exact hg m ⟨h, hne, hcm⟩
    · push Not at h; linarith
  let um : ∀ m, Finset ι × δ → SmoothVectors₄ S (σ.sub (hZ m)) := fun m => ((w.cas - c m : ℝ) : ℂ)⁻¹ • ds _ w (X m)
  have UC : ∀ m, um m ∈ SmoothInvariantCochains (σ.sub (hZ m)) w := fun m => Submodule.smul_mem _ _ (ds_mem_smoothInvariantCochains w (XC m))
  have key : ∀ m, dd _ w (um m) = X m ∧ ∑ p, ‖um m p‖ ^ 2 ≤ (∑ p, ‖X m p‖ ^ 2) / gp := fun m => by
    by_cases hm : X m = 0
    · have : um m = 0 := by simp only [um, hm, map_zero, smul_zero]
      simp [this, hm]
    have hl : 0 < w.cas - c m := gp0.trans_le (hgp m hm)
    have hl0 : ((w.cas - c m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    obtain ⟨k1, k2⟩ := kuga_cl w (hc m) (XC m) (ddX m)
    refine ⟨by simp only [um]; rw [map_smul, k1, smul_smul, inv_mul_cancel₀ hl0, one_smul], ?_⟩
    have e : ∑ p, ‖um m p‖ ^ 2 = (∑ p, ‖X m p‖ ^ 2) / (w.cas - c m) := by
      have : ∀ p, ‖um m p‖ ^ 2 = ((w.cas - c m)⁻¹) ^ 2 * ‖ds _ w (X m) p‖ ^ 2 := fun p => by
        simp only [um, Pi.smul_apply, norm_smul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]
      simp only [this, ← Finset.mul_sum, k2]
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => by positivity) gp0 (hgp m hm)
  let f : ℕ → Finset ι × δ → σ.E := fun m p => (((um m p).1 : Z m) : σ.E)
  have fZ : ∀ m p, f m p ∈ Z m := fun m p => ((um m p).1).2
  have fo : ∀ p m m', m ≠ m' → ⟪f m p, f m' p⟫_ℂ = 0 := fun p m m' h =>
    Submodule.isOrtho_iff_inner_eq.1 (ho m m' h) _ (fZ m p) _ (fZ m' p)
  have sA : Summable fun m => ∑ p, ‖X m p‖ ^ 2 := summable_sum fun p _ =>
    (LocallySymmetricDeRham.SmoothRepresentativeWeakClosed.hasSum_sq _ (orth_P ho (x p)) (hs_proj ho hd (x p))).summable
  have fs : ∀ p, Summable fun m => ‖f m p‖ ^ 2 := fun p => by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) (sA.div_const gp)
    exact (Finset.single_le_sum (f := fun p => ‖um m p‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ p)).trans (key m).2
  have hu : ∀ p, HasSum (fun m => f m p) (∑' m, f m p) := fun p => (LocallySymmetricDeRham.SmoothRepresentativeWeakClosed.summable_of_sq _ (fo p) (fs p)).hasSum
  refine ⟨fun p => ∑' m, f m p, (mem_Co w).2 fun k hk => funext fun p => ?_, fun p hp => ?_, fun a ha hac p => ?_⟩
  · have h1 : HasSum (fun m => matrixTensorOperator (LC S k ⊗ₖ w.W k) (rE σ k) (f m) p)
        (matrixTensorOperator (LC S k ⊗ₖ w.W k) (rE σ k) (fun p => ∑' m, f m p) p) := by
      simp only [matrixTensorOperator_apply]
      exact hasSum_sum fun q _ => ((σ.L k).hasSum (hu q)).const_smul _
    have h2 : ∀ m, matrixTensorOperator (LC S k ⊗ₖ w.W k) (rE σ k) (f m) p = f m p := fun m =>
      congrFun ((mem_Co w).1 (coe_Co w (hZ m) (y := fun q => (um m q).1) (UC m)) k hk) p
    simp only [h2] at h1
    exact h1.unique (hu p)
  · have h1 : ∀ m, f m p = 0 := fun m => by
      have : ds _ w (X m) p = 0 := codifferential_apply_eq_zero_of_card_ne w (X m) (fun q hq => Subtype.ext (Subtype.ext (by
        show (Z m).starProjection (x q) = 0
        rw [hk q hq, map_zero]))) p hp
      simp only [f, um, Pi.smul_apply, this, smul_zero]; rfl
    simp only [h1, tsum_zero]
  · have ia : Integrable a μ := ha.cont.integrable_of_hasCompactSupport hac
    have ib : ∀ i, Integrable (RightDerivative₂ S.toLG (S.Y i) a) μ := fun i => (ha.integral_rightDeriv_eq_zero μ hac _).1
    have h1 : HasSum (fun m => weakDifferential w μ σ a (f m) p) (weakDifferential w μ σ a (fun p => ∑' m, f m p) p) := by
      simp only [weakDifferential]
      exact hasSum_sum fun i _ => hasSum_sum fun q _ => (((σ.op μ (ib i)).hasSum (hu q)).const_smul _).neg.add
        (((σ.op μ ia).hasSum (hu q)).const_smul _)
    have h2 : HasSum (fun m => opE μ σ a ((Z m).starProjection (x p))) (opE μ σ a (x p)) :=
      (σ.op μ ia).hasSum (hs_proj ho hd (x p))
    have h3 : ∀ m, weakDifferential w μ σ a (f m) p = opE μ σ a ((Z m).starProjection (x p)) := fun m => by
      have e := congrArg Subtype.val (weakDifferential_eq_op_differential w μ ha hac (um m) p)
      rw [dWc_sub w μ (hZ m) ha hac, coe_opE_subrepresentation μ (hZ m) ia, (key m).1] at e
      exact e
    simp only [h3] at h1
    exact h1.unique h2
end WeakDifferentialPrimitive
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace ContDiff
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace SmallBumpFunction
section Q
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  (S : Sym G A ι κ)
def ell (i : Fin (Module.finrank ℝ A)) : A →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ((Module.finBasis ℝ A).coord i)
def cj (y : G) (v : A) : A := S.r y * v * S.r y⁻¹
theorem conjAction_conjAction₂ (y k : G) (v : A) : cj S y (cj S k v) = cj S (y * k) v := by
  simp only [cj, map_mul, mul_inv_rev, mul_assoc]
theorem r_cont : Continuous (S.r : G → A) := S.toLG.emb.continuous
theorem ell_repr (v : A) : ∑ j, ell (A := A) j v • (Module.finBasis ℝ A) j = v := (Module.finBasis ℝ A).sum_repr v
def tt (i j : Fin (Module.finrank ℝ A)) (y : G) : ℝ := ell i (cj S y ((Module.finBasis ℝ A) j))
theorem continuous_conjAction (v : A) : Continuous fun y => cj S y v :=
  ((r_cont S).mul continuous_const).mul ((r_cont S).comp continuous_inv)
theorem tt_cont (i j) : Continuous (tt S i j) := (ell i).continuous.comp (continuous_conjAction S _)
theorem coord_conjAction_eq_sum (i) (y : G) (v : A) : ell i (cj S y v) = ∑ j, ell j v * tt S i j y := by
  conv_lhs => rw [← ell_repr v]
  simp only [cj, Finset.mul_sum, Finset.sum_mul, map_sum, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, tt]
def pp (x : G) : ι → ℝ := S.act (S.r x) 0
theorem continuous_projection₂ : Continuous (pp S) := continuous_iff_continuousAt.2 fun x => by
  have h := (S.actionSmooth x 0 S.U_zero).continuousAt
  exact ContinuousAt.comp (f := fun x => (S.r x, (0 : ι → ℝ))) (g := fun p : A × (ι → ℝ) => S.act p.1 p.2) h
    ((r_cont S).continuousAt.prodMk continuousAt_const)
theorem projection_mul_of_mem_compact {k : G} (hk : k ∈ S.K) (x : G) : pp S (x * k) = pp S x := by
  simp only [pp]
  rw [S.act_mul _ _ _ S.U_zero, S.act_K k hk _ S.U_zero, Matrix.mulVec_zero]
theorem projection_one_eq_zero : pp S 1 = 0 := S.act_one 0 S.U_zero
theorem exists_wt : ∃ m : G → ℝ, Continuous m ∧ HasCompactSupport m ∧ (∀ x, 0 ≤ m x) ∧ 0 < m 1 ∧ ∀ k ∈ S.K, ∀ x, m (x * k) = m x := by
  obtain ⟨ε, εp, hε⟩ := Metric.isOpen_iff.1 S.U_open 0 S.U_zero
  have hsub : Metric.closedBall (0 : ι → ℝ) (ε / 2) ⊆ S.U := (Metric.closedBall_subset_ball (by linarith)).trans hε
  have hQ := S.proper _ hsub (isCompact_closedBall _ _)
  refine ⟨fun x => max 0 (ε / 2 - ‖pp S x‖), continuous_const.max (continuous_const.sub (continuous_projection₂ S).norm),
    HasCompactSupport.intro hQ fun x hx => ?_, fun x => le_max_left _ _, ?_, fun k hk x => by simp only [projection_mul_of_mem_compact S hk]⟩
  · have : ¬ ‖pp S x‖ ≤ ε / 2 := fun h => hx (by simpa [pp] using h)
    exact max_eq_left (by linarith [not_le.1 this])
  · simp only [projection_one_eq_zero, norm_zero, sub_zero]
    exact lt_max_of_lt_right (by linarith)
variable (μ : Measure G) [IsTwoSidedHaarMeasure μ] (m : G → ℝ)
def gq (v : A) (y : G) : ℝ := (∑ i, ell i (cj S y v) ^ 2) * m y
def cc (j j' : Fin (Module.finrank ℝ A)) : ℝ := ∫ y, (∑ i, tt S i j y * tt S i j' y) * m y ∂μ
def CoordinateQuadraticForm (v : A) : ℝ := ∑ j, ∑ j', ell j v * ell j' v * cc S μ m j j'
theorem contDiff_Qf : ContDiff ℝ ∞ (CoordinateQuadraticForm S μ m) :=
  ContDiff.sum fun j _ => ContDiff.sum fun j' _ => ((ell j).contDiff.mul (ell j').contDiff).mul contDiff_const
variable {m}
theorem integrable_sum_matrixCoeff_mul (mc : Continuous m) (ms : HasCompactSupport m) (j j') : Integrable (fun y => (∑ i, tt S i j y * tt S i j' y) * m y) μ :=
  (((continuous_finsetSum _ fun i _ => (tt_cont S i j).mul (tt_cont S i j'))).mul mc).integrable_of_hasCompactSupport ms.mul_left
theorem continuous_gq (mc : Continuous m) (v : A) : Continuous (gq S m v) :=
  (continuous_finsetSum _ fun i _ => ((ell i).continuous.comp (continuous_conjAction S v)).pow 2).mul mc
theorem coordinateQuadraticForm_eq_integral (mc : Continuous m) (ms : HasCompactSupport m) (v : A) : CoordinateQuadraticForm S μ m v = ∫ y, gq S m v y ∂μ := by
  have e : ∀ y, gq S m v y = ∑ j, ∑ j', ell j v * ell j' v * ((∑ i, tt S i j y * tt S i j' y) * m y) := fun y => by
    simp only [gq, coord_conjAction_eq_sum, sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun i _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun j' _ => (integrable_sum_matrixCoeff_mul S μ mc ms j j').const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun j' _ => (integrable_sum_matrixCoeff_mul S μ mc ms j j').const_mul _]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [integral_const_mul]
  rfl
theorem Qf_cj_eq (mc : Continuous m) (ms : HasCompactSupport m) (mk : ∀ k ∈ S.K, ∀ x, m (x * k) = m x) {k : G} (hk : k ∈ S.K) (v : A) :
    CoordinateQuadraticForm S μ m (cj S k v) = CoordinateQuadraticForm S μ m v := by
  rw [coordinateQuadraticForm_eq_integral S μ mc ms, coordinateQuadraticForm_eq_integral S μ mc ms, ← integral_mul_right_eq_self (gq S m v) k]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [gq, conjAction_conjAction₂, mk k hk]
theorem gq_nonneg₂ (mn : ∀ x, 0 ≤ m x) (v y) : 0 ≤ gq S m v y :=
  mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mn y)
theorem Qf_pos_of_ne_zero (mc : Continuous m) (ms : HasCompactSupport m) (mn : ∀ x, 0 ≤ m x) (m1 : 0 < m 1) {v : A} (hv : v ≠ 0) : 0 < CoordinateQuadraticForm S μ m v := by
  rw [coordinateQuadraticForm_eq_integral S μ mc ms]
  refine (continuous_gq S mc v).integral_pos_of_hasCompactSupport_nonneg_nonzero ?_ (gq_nonneg₂ S mn v) (x := 1) ?_
  · exact ms.mul_left
  · have e : cj S (1 : G) v = v := by simp [cj]
    simp only [gq, e]
    refine mul_ne_zero ?_ m1.ne'
    intro h
    have z := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h
    refine hv ?_
    rw [← ell_repr v]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [pow_eq_zero_iff two_ne_zero |>.1 (z j (Finset.mem_univ _)), zero_smul]
theorem Qf_smul_eq_sq_mul (t : ℝ) (v : A) : CoordinateQuadraticForm S μ m (t • v) = t ^ 2 * CoordinateQuadraticForm S μ m v := by
  simp only [CoordinateQuadraticForm, map_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem exists_mul_norm_sq_le_Qf (mc : Continuous m) (ms : HasCompactSupport m) (mn : ∀ x, 0 ≤ m x) (m1 : 0 < m 1) :
    ∃ c > 0, ∀ v : A, c * ‖v‖ ^ 2 ≤ CoordinateQuadraticForm S μ m v := by
  have := FiniteDimensional.proper_real A
  have hz : CoordinateQuadraticForm S μ m 0 = 0 := by simp [CoordinateQuadraticForm]
  by_cases hne : (Metric.sphere (0 : A) 1).Nonempty
  · obtain ⟨v₀, h₀, hmin⟩ := (isCompact_sphere (0 : A) 1).exists_isMinOn hne (contDiff_Qf S μ m).continuous.continuousOn
    have v0 : v₀ ≠ 0 := fun h => by simp [h] at h₀
    refine ⟨_, Qf_pos_of_ne_zero S μ mc ms mn m1 v0, fun v => ?_⟩
    by_cases hv : v = 0
    · simp [hv, hz]
    have np : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hs : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : A) 1 := by
      simp [norm_smul, np.ne']
    have h : CoordinateQuadraticForm S μ m v₀ ≤ CoordinateQuadraticForm S μ m (‖v‖⁻¹ • v) := hmin hs
    rw [Qf_smul_eq_sq_mul] at h
    have e : CoordinateQuadraticForm S μ m v = ‖v‖ ^ 2 * (‖v‖⁻¹ ^ 2 * CoordinateQuadraticForm S μ m v) := by field_simp
    rw [e, mul_comm]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  · refine ⟨1, one_pos, fun v => ?_⟩
    have : v = 0 := by
      by_contra hv
      have np : 0 < ‖v‖ := norm_pos_iff.2 hv
      exact hne ⟨‖v‖⁻¹ • v, by simp [norm_smul, np.ne']⟩
    simp [this, hz]
theorem small (mc : Continuous m) (ms : HasCompactSupport m) (mn : ∀ x, 0 ≤ m x) (m1 : 0 < m 1) {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ ε > 0, ∀ x, CoordinateQuadraticForm S μ m (S.r x - 1) < ε → x ∈ U := by
  obtain ⟨c, cp, hc⟩ := exists_mul_norm_sq_le_Qf S μ mc ms mn m1
  rw [S.toLG.emb.nhds_eq_comap, mem_comap] at hU
  obtain ⟨t, ht, hs⟩ := hU
  obtain ⟨d, dp, hb⟩ := Metric.mem_nhds_iff.1 ht
  refine ⟨c * d ^ 2, by positivity, fun x hx => hs (hb ?_)⟩
  have h1 := (hc (S.r x - 1)).trans_lt hx
  have h2 : ‖S.r x - 1‖ ^ 2 < d ^ 2 := lt_of_mul_lt_mul_left h1 cp.le
  have h3 := lt_of_pow_lt_pow_left₀ 2 dp.le h2
  rw [Metric.mem_ball, dist_eq_norm]
  show ‖S.r x - S.toLG.r 1‖ < d
  rw [map_one]
  exact h3
theorem bump_all : LocallySymmetricDeRham.CodifferentialOrthogonal.Bump S μ := fun U hU => by
  obtain ⟨m, mc, ms, mn, m1, mk⟩ := exists_wt S
  obtain ⟨C, cstC', hC⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨ε, εp, hε⟩ := small S μ mc ms mn m1 (inter_mem hU hC)
  set ρ : ℝ → ℝ := fun t => Real.smoothTransition (1 - t / ε) with hρ
  have ρc : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const ε))
  have ρ0 : ∀ t, ε ≤ t → ρ t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (by
    have : 1 ≤ t / ε := (one_le_div εp).2 ht
    linarith)
  have ρ1 : ρ 0 = 1 := by simp [hρ, Real.smoothTransition.one]
  set a₀ : G → ℝ := fun x => ρ (CoordinateQuadraticForm S μ m (S.r x - 1)) with ha₀
  have sm : IsLocallySmoothRestriction S.toLG a₀ := (smooth_r₂ (L := S.toLG)).comp (ρc.comp ((contDiff_Qf S μ m).comp (contDiff_id.sub contDiff_const)))
  have sup : ∀ x, a₀ x ≠ 0 → x ∈ U ∩ C := fun x hx => hε x (lt_of_not_ge fun h => hx (ρ0 _ h))
  have cs : HasCompactSupport a₀ := HasCompactSupport.intro cstC' fun x hx => by
    by_contra h
    exact hx (sup x h).2
  have nn : ∀ x, 0 ≤ a₀ x := fun x => Real.smoothTransition.nonneg _
  have one : a₀ 1 = 1 := by
    have hz : CoordinateQuadraticForm S μ m 0 = 0 := by simp [CoordinateQuadraticForm]
    simp only [ha₀, map_one, sub_self, hz, ρ1]
  have pos : 0 < ∫ x, a₀ x ∂μ :=
    sm.cont.integral_pos_of_hasCompactSupport_nonneg_nonzero cs nn (x := 1) (by rw [one]; exact one_ne_zero)
  refine ⟨fun x => (∫ x, a₀ x ∂μ)⁻¹ * a₀ x, (smooth_const_lieGroup _).mul sm, cs.mul_left, fun x => mul_nonneg (inv_nonneg.2 pos.le) (nn x),
    by rw [integral_const_mul, inv_mul_cancel₀ pos.ne'], fun x hx => (sup x (right_ne_zero_of_mul hx)).1, fun k hk x => ?_⟩
  have e : S.r (k * x * k⁻¹) - 1 = cj S k (S.r x - 1) := by
    simp only [cj, map_mul, mul_sub, sub_mul, mul_one]
    rw [← map_mul S.toLG.r k k⁻¹]
    simp
  simp only [ha₀, e, Qf_cj_eq S μ mc ms mk hk]
end Q
end SmallBumpFunction
end AutomorphicCohomology
end
end
