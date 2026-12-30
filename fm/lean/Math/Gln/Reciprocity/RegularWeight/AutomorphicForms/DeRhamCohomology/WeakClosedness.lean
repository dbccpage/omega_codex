import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.ParametricIntegrals
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.GroupCohomology.TwistedAcyclicity
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.SmoothLocalSections
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AutomorphicCohomology
namespace WeakClosednessCoefficients
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} {δ : Type} [Fintype δ] [DecidableEq δ]
  (w : S.CoefficientSystem δ) (g : Glob G Gf)
abbrev mE (i : ι) : Matrix (Finset ι × δ) (Finset ι × δ) ℂ := eps ℂ i ⊗ₖ (1 : Matrix δ δ ℂ)
abbrev mF (i : ι) : Matrix (Finset ι × δ) (Finset ι × δ) ℂ := eps ℂ i ⊗ₖ w.dW (S.Y i)
theorem dRt_ent {c : Frm G Gf ι δ} (hc : IsSmoothForm S c) (y : G × Gf) (Z) (z : G) (q) :
    rightLieDerivative₂ S.toLG Z (fun z => c (y.1 * z, y.2) q) z = rightDerivative S Z c (y.1 * z, y.2) q := by
  have hU : IsLocallySmoothRestriction S.toLG fun z => c (y.1 * z, y.2) := (hc y.2).shL y.1
  have h1 := (hasDerivAt_pi.1 (hU.hR Z z) q).deriv
  have h2 : rightDerivative S Z c (y.1 * z, y.2) = rightLieDerivative₂ S.toLG Z (fun z => c (y.1 * z, y.2)) z := by
    simp only [rightDerivative, rightLieDerivative₂, mul_assoc]
  rw [h2]
  simpa [rightLieDerivative₂, mul_assoc] using h1
theorem dExt_comp {c : Frm G Gf ι δ} (hc : IsSmoothForm S c) (y : G × Gf) (z : G) (p) :
    ∑ i, ∑ q, (mE (δ := δ) i p q * rightLieDerivative₂ S.toLG (S.Y i) (fun z => c (y.1 * z, y.2) q) z + mF w i p q * c (y.1 * z, y.2) q) =
      dExt w c (y.1 * z, y.2) p := by
  simp only [dRt_ent hc, dExt, Finset.sum_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
theorem sum_zero (μ : Measure G) [IsTwoSidedHaarMeasure μ] {c : Frm G Gf ι δ} (hc : IsSmoothForm S c) (hd : dExt w c = 0) {a : G → ℂ} (ha : IsLocallySmoothRestriction S.toLG a)
    (ca : HasCompactSupport a) (y : G × Gf) (p) :
    ∑ i, ∑ q, (-mE (δ := δ) i p q * ∫ z, rightLieDerivative₂ S.toLG (S.Y i) a z * c (y.1 * z, y.2) q ∂μ +
      mF w i p q * ∫ z, a z * c (y.1 * z, y.2) q ∂μ) = 0 := by
  have hU : IsLocallySmoothRestriction S.toLG fun z => c (y.1 * z, y.2) := (hc y.2).shL y.1
  have hQ := fun q => hU.app q
  have i1 : ∀ i q, Integrable (fun z => a z * rightLieDerivative₂ S.toLG (S.Y i) (fun z => c (y.1 * z, y.2) q) z) μ := fun i q =>
    (ha.cont.mul ((hQ q).smooth_rightLieDerivative _).cont).integrable_of_hasCompactSupport ca.mul_right
  have i2 : ∀ q, Integrable (fun z => a z * c (y.1 * z, y.2) q) μ := fun q =>
    (ha.cont.mul (hQ q).cont).integrable_of_hasCompactSupport ca.mul_right
  have i3 : ∀ i q, Integrable (fun z => a z * (mE (δ := δ) i p q * rightLieDerivative₂ S.toLG (S.Y i) (fun z => c (y.1 * z, y.2) q) z +
      mF w i p q * c (y.1 * z, y.2) q)) μ := fun i q => by
    have := ((i1 i q).const_mul (mE (δ := δ) i p q)).add ((i2 q).const_mul (mF w i p q))
    refine this.congr (.of_forall fun z => ?_)
    simp only [Pi.add_apply]
    ring
  have key : ∀ i q, -mE (δ := δ) i p q * ∫ z, rightLieDerivative₂ S.toLG (S.Y i) a z * c (y.1 * z, y.2) q ∂μ +
      mF w i p q * ∫ z, a z * c (y.1 * z, y.2) q ∂μ =
      ∫ z, a z * (mE (δ := δ) i p q * rightLieDerivative₂ S.toLG (S.Y i) (fun z => c (y.1 * z, y.2) q) z + mF w i p q * c (y.1 * z, y.2) q) ∂μ := fun i q => by
    have e : ∫ z, a z * (mE (δ := δ) i p q * rightLieDerivative₂ S.toLG (S.Y i) (fun z => c (y.1 * z, y.2) q) z + mF w i p q * c (y.1 * z, y.2) q) ∂μ =
        mE (δ := δ) i p q * (∫ z, a z * rightLieDerivative₂ S.toLG (S.Y i) (fun z => c (y.1 * z, y.2) q) z ∂μ) + mF w i p q * ∫ z, a z * c (y.1 * z, y.2) q ∂μ := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((i1 i q).const_mul _) ((i2 q).const_mul _)]
      exact integral_congr_ae (.of_forall fun z => by ring)
    rw [e, integral_dR_mul_eq_neg S μ ha ca (hQ q) (S.Y i)]
    ring
  simp only [key]
  simp only [← integral_finsetSum _ fun q _ => i3 _ q]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun q _ => i3 i q]
  have e2 : ∀ z, ∑ i, ∑ q, a z * (mE (δ := δ) i p q * rightLieDerivative₂ S.toLG (S.Y i) (fun z => c (y.1 * z, y.2) q) z + mF w i p q * c (y.1 * z, y.2) q) = 0 := fun z => by
    simp only [← Finset.mul_sum]
    rw [dExt_comp w hc y z p, hd]
    simp
  simp only [e2, integral_zero]
variable {g}
theorem weak_zero {I J : Type} [Fintype J] {c : G × Gf → I → ℂ} {v : I → g.π.E} (hv : ∀ P, Repr g (v P) fun x => c x P)
    (s : J → ℂ) (b : J → G → ℂ) (q : J → I) (hb : ∀ j, Continuous (b j)) (cb : ∀ j, HasCompactSupport (b j))
    (h : ∀ y : G × Gf, ∑ j, s j * ∫ z, b j z * c (y.1 * z, y.2) (q j) ∂g.μG = 0) : ∑ j, s j • opI g (b j) (v (q j)) = 0 := by
  have := g.hG
  choose φ h1 h2 using hv
  have key : ∀ ψ : C2S g.Γ g.μ g.D g.𝒩, ⟪jH (hSig g) ψ, ∑ j, s j • opI g (b j) (v (q j))⟫_ℂ = 0 := fun ψ => by
    have e : ∀ j, ⟪jH (hSig g) ψ, opI g (b j) (v (q j))⟫_ℂ = _ := fun j =>
      (h1 (q j) ▸ (inner_integratedOperator_eq_integral g (hb j) (cb j) ψ (φ (q j))).1)
    have ii : ∀ j, Integrable _ _ := fun j => (inner_integratedOperator_eq_integral g (hb j) (cb j) ψ (φ (q j))).2
    simp only [inner_sum, inner_smul_right, e, ← integral_const_mul]
    rw [← integral_finsetSum _ fun j _ => (ii j).const_mul _]
    have e2 : ∀ x, ∑ j, s j * ((∫ z, b j z * (φ (q j)).1 (x * g.j1 z) ∂g.μG) * conj (ψ.1 x)) = 0 := fun x => by
      have h0 := h (g.e x)
      have e3 : ∀ j, ∫ z, b j z * (φ (q j)).1 (x * g.j1 z) ∂g.μG = ∫ z, b j z * c ((g.e x).1 * z, (g.e x).2) (q j) ∂g.μG := fun j =>
        integral_congr_ae (.of_forall fun z => by
          show b j z * (φ (q j)).1 (x * g.j1 z) = _
          rw [h2, e_j1])
      simp only [e3, ← mul_assoc, ← Finset.sum_mul, h0, zero_mul]
    simp only [e2, integral_zero]
  have hz := (denseRange_jH (hSig g)).induction_on (p := fun u => ⟪u, ∑ j, s j • opI g (b j) (v (q j))⟫_ℂ = 0) (∑ j, s j • opI g (b j) (v (q j)))
    (isClosed_eq (by fun_prop) continuous_const) key
  exact inner_self_eq_zero.1 hz
def globalWeakDifferential (a : G → ℂ) (v : Finset ι × δ → g.π.E) (p : Finset ι × δ) : g.π.E :=
  ∑ i, ∑ q, (-(mE (δ := δ) i p q • opI g (frameRightDeriv S i a) (v q)) + mF w i p q • opI g a (v q))
theorem weak_core {c : Frm G Gf ι δ} {v : Finset ι × δ → g.π.E} (hc : IsSmoothForm S c) (hd : dExt w c = 0)
    (hv : ∀ p, Repr g (v p) fun x => c x p) {a : G → ℂ} (ha : IsLocallySmoothRestriction S.toLG a) (ca : HasCompactSupport a) (p) :
    globalWeakDifferential w a v p = 0 := by
  have := g.hG
  have hb : ∀ i, Continuous (frameRightDeriv S i a) := fun i => (ha.smooth_rightLieDerivative (S.Y i)).cont
  have cb : ∀ i, HasCompactSupport (frameRightDeriv S i a) := fun i => cs_R ca (S.Y i)
  have := weak_zero (J := (ι × (Finset ι × δ)) ⊕ (ι × (Finset ι × δ))) hv
    (Sum.elim (fun j => -mE (δ := δ) j.1 p j.2) fun j => mF w j.1 p j.2) (Sum.elim (fun j => frameRightDeriv S j.1 a) fun _ => a)
    (Sum.elim Prod.snd Prod.snd) (by rintro (j | j); exacts [hb _, ha.cont]) (by rintro (j | j); exacts [cb _, ca]) fun y => by
      have h0 := sum_zero w g.μG hc hd ha ca y p
      simp only [Finset.sum_add_distrib, Fintype.sum_prod_type] at h0
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]
      exact h0
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, neg_smul] at this
  simp only [globalWeakDifferential, Finset.sum_add_distrib, Fintype.sum_prod_type]
  exact this
end WeakClosednessCoefficients
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates UnitaryBaseChange.HarmonicModuleAction LocallySymmetricDeRham.NearUniformOrthogonality AutomorphicCohomology.WeakDifferentialPrimitive AutomorphicCohomology.WeakClosednessCoefficients
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AutomorphicCohomology
namespace WeakPrimitiveOrthogonality
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} {δ : Type} [Fintype δ] [DecidableEq δ]
  (w : S.CoefficientSystem δ) {g : Glob G Gf} {L : ArithmeticGroupCohomology.Level ℂ Gf} {c : Frm G Gf ι δ} {v : Finset ι × δ → g.π.E}
theorem v_lev (hc : IsEquivariantForm w (latticeImage g) L c) (hv : ∀ p, Repr g (v p) fun x => c x p) (p) : v p ∈ LevelVectors g L := fun t => by
  have h1 := repr_rho (hv p) (g.j2 t)
  have h2 := repr_sum {()} (fun _ => (L.χ t : ℂ)) (fun _ => hv p)
  simp only [Finset.sum_singleton] at h2
  have e : (fun y => c (g.e (g.e.symm y * g.j2 t)) p) = fun y => (L.χ t : ℂ) * c y p := funext fun y => by
    rw [LocallySymmetricDeRham.NearUniformOrthogonality.e_j2, hc.lev t y]; simp
  simp only [] at h1
  rw [e] at h1
  exact repr_inj h1 h2
theorem v_deg {k : ℕ} (hk : HasFormDegree k c) (hv : ∀ p, Repr g (v p) fun x => c x p) {p : Finset ι × δ} (hp : p.1.card ≠ k) : v p = 0 :=
  repr_inj (hv p) (by
    have e : (fun x => c x p) = fun _ => 0 := funext fun y => hk y p hp
    rw [e]
    exact repr_zero)
theorem v_Co (hc : IsEquivariantForm w (latticeImage g) L c) (hv : ∀ p, Repr g (v p) fun x => c x p) : v ∈ w.RelativeLieCochains g.π1 :=
  (mem_Co w).2 fun k hk => funext fun p => by
    have h2 := repr_sum Finset.univ (fun q => (LC S k ⊗ₖ w.W k) p q) fun q => repr_rho (hv q) (g.j1 k)
    rw [matrixTensorOperator_apply]
    refine repr_inj (f := fun x => c x p) ?_ (hv p)
    have e : (fun x => c x p) = fun y => ∑ q, (LC S k ⊗ₖ w.W k) p q * c (g.e (g.e.symm y * g.j1 k)) q := funext fun y => by
      have := congrFun (hc.eqK k hk y) p
      simp only [LocallySymmetricDeRham.NearUniformOrthogonality.e_j1]
      rw [← this]
      simp only [Matrix.mulVec, dotProduct]
      rfl
    rw [e]
    exact h2
variable {w}
theorem orth_all (hEx : EulerPoincareExists) (hSp : EulerPoincareCasimirEigenvalue) (hId : EulerPoincareHomotopicToIdentity) {M : AutomorphicComparison.Rp Gf}
    {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} (hH : Harm w g M i)
    {h : M.Y →ₗ[ℂ] Frm G Gf ι δ} (hh : HarmonicRepresentatives w g i h) (hv : ∀ p, Repr g (v p) fun x => c x p) (hor : ∀ y, formInnerProduct g c (h y) = 0)
    {U : Subgroup Gf} (hUo : IsOpen (U : Set Gf)) {yc : Finset ι × δ → g.π.E} (hC : yc ∈ w.RelativeLieCochains g.π1)
    (hy : ∀ p, yc p ∈ FixedWeakEigenspace g w U) : ∑ p, ⟪v p, yc p⟫_ℂ = 0 := by
  obtain ⟨hm, -⟩ := char g w hEx hSp hId U hUo hC hy
  obtain ⟨y', e⟩ := (hH.range yc).2 ⟨hm.1, fun p => ⟨(hm.2 p).1, (hm.2 p).2.1, (hm.2 p).2.2⟩⟩
  have r : ∀ p, Repr g (yc p) fun x => h y' x p := fun p => by
    rw [← e]; exact hh.rep y' p
  have h1 : ∑ p, ⟪yc p, v p⟫_ℂ = 0 := by
    have := hor y'
    rw [formInnerProduct, integral_finsetSum _ fun p _ => (repr_inner (hv p) (r p)).2] at this
    simpa only [fun p => (repr_inner (hv p) (r p)).1] using this
  have h2 := congrArg (starRingEnd ℂ) h1
  simpa only [map_sum, inner_conj_symm, map_zero] using h2
theorem core (hEx : EulerPoincareExists) (hId : EulerPoincareHomotopicToIdentity) (hSp : EulerPoincareCasimirEigenvalue) (hDec : EulerPoincareDecomposition) {M : AutomorphicComparison.Rp Gf}
    {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} (hH : Harm w g M i)
    {h : M.Y →ₗ[ℂ] Frm G Gf ι δ} (hh : HarmonicRepresentatives w g i h) (hOL : OpenLev L) {k : ℕ}
    (hc : Form w (latticeImage g) L c) (hk : HasFormDegree (k + 1) c) (hv : ∀ p, Repr g (v p) fun x => c x p)
    (hwk : ∀ a : G → ℂ, HasCompactSupport a → UnitaryBaseChange.IsLocallySmoothRestriction S.toLG a → ∀ p, globalWeakDifferential w a v p = 0) (hor : ∀ y, formInnerProduct g c (h y) = 0) :
    ∃ u : Finset ι × δ → g.π.E, (∀ p : Finset ι × δ, p.1.card ≠ k → u p = 0) ∧
      (∀ (t : L.K) p, g.π.ρ (g.j2 t) (u p) = (L.χ t : ℂ) • u p) ∧
      ∀ a : G → ℂ, HasCompactSupport a → UnitaryBaseChange.IsLocallySmoothRestriction S.toLG a → ∀ p, globalWeakDifferential w a u p = LocallySymmetricDeRham.SmoothRepresentativeWeakClosed.opI g a (v p) := by
  have := g.hG
  obtain ⟨-, U, hUo, -, hUL, hU1⟩ := hOL
  have hW := ci_LW g L
  have hWU : LevelVectors g L ≤ LevelFixedVectors₄ g U := fun v hv u hu => by
    have := hv ⟨u, hUL hu⟩
    rw [hU1 u hu] at this
    simpa using this
  have vW := v_lev w hc.1 hv
  have hcomp : ∀ (a : G → ℂ) (h : Integrable a g.μG), Continuous a → HasCompactSupport a →
      IsCompactOperator ((g.π1.sub hW).op g.μG h) := fun a ha h1 h2 => isCompactOperator_sub_op g U hUo hW hWU ha h1 h2
  obtain ⟨Z, hZ, cc, -, ho, hd, hcs, hfd, -, -⟩ := (hDec G A ι κ S g.μG inferInstance inferInstance).1 (g.π1.sub hW) hcomp
  obtain ⟨V, hVo, hKV, hV⟩ := hSp hId G A ι κ S g.μG inferInstance inferInstance
  obtain ⟨Φ, hΦ, hsupp⟩ := (hEx G A ι κ S g.μG inferInstance inferInstance).1 V hVo hKV
  have hspec : ∀ m, (∀ x ∈ w.RelativeLieCochains ((g.π1.sub hW).sub (hZ m)), ∀ p, S.SmV ((g.π1.sub hW).sub (hZ m)) (x p)) ∧
      (w.RelativeLieCochains ((g.π1.sub hW).sub (hZ m)) ≠ ⊥ → cc m ≤ w.cas) := fun m => by
    obtain ⟨a, -, b, -⟩ := hV Φ hΦ hsupp δ w _ (cc m) (hcs m) (hfd m δ w)
    exact ⟨a, b⟩
  have : ∀ m, (Z m).HasOrthogonalProjection := fun m => (hZ m).hop
  let x : Finset ι × δ → (g.π1.sub hW).E := fun p => ⟨v p, vW _⟩
  have hx : x ∈ w.RelativeLieCochains (g.π1.sub hW) := (mem_Co w).2 fun k' hk' => funext fun p => Subtype.ext (by
    have e := congrFun ((mem_Co w).1 (v_Co w hc.1 hv) k' hk') p
    rw [matrixTensorOperator_apply] at e ⊢
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    exact e)
  have hcl : ∀ a : G → ℂ, IsLocallySmooth S.toLG a → HasCompactSupport a → ∀ p, weakDifferential w g.μG (g.π1.sub hW) a x p = 0 := fun a ha hac p =>
    Subtype.ext ((dWc_sub w g.μG hW ha hac x p).trans (hwk a hac ha p))
  have horth : ∀ y ∈ w.RelativeLieCochains (g.π1.sub hW), (∀ p, y p ∈ WeakCasimirEigenspace S (g.π1.sub hW) w.cas) → ∑ p, ⟪x p, y p⟫_ℂ = 0 := fun y hy hz =>
    orth_all hEx hSp hId hH hh hv hor hUo (coe_Co w hW hy) fun p => ⟨coe_mem_Zc_of_subrep hW (hz p), hWU (y p).2⟩
  obtain ⟨u', hu1, hu2, hu3⟩ := absPrim w g.μG hcomp hZ cc ho hd hcs hspec hx hcl horth k
    fun p hp => Subtype.ext (v_deg hk hv hp)
  refine ⟨fun p => (u' p).1, fun p hP => congrArg Subtype.val (hu2 p hP), fun t p => (u' p).2 t, fun a hac ha p => ?_⟩
  have ia : Integrable a g.μG := IsLocallySmooth.cont (L := S.toLG) ha |>.integrable_of_hasCompactSupport hac
  have e := congrArg Subtype.val (hu3 a ha hac p)
  rw [dWc_sub w g.μG hW ha hac, coe_opE_subrepresentation g.μG hW ia] at e
  exact e
end WeakPrimitiveOrthogonality
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Pointwise Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals AutomorphicCohomology.WeakClosednessCoefficients
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AutomorphicCohomology
namespace SmoothedPrimitiveDecay
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} {δ : Type} [Fintype δ] [DecidableEq δ]
  (w : S.CoefficientSystem δ) (g : Glob G Gf) (Φ : G → Matrix (Finset ι) (Finset ι) ℝ) (f : Gf → ℂ) (u : Finset ι × δ → g.π.E)
def aE (p q : Finset ι × δ) : G → ℂ := fun z => (complexify₂ (Φ z) ⊗ₖ w.W z) p q
def SmoothedVector (p : Finset ι × δ) : g.π.E := ∑ q, opI g (aE w Φ p q) (u q)
def Br (y : g.H) (p : Finset ι × δ) : ℂ := ∑ q, ConvolutionEval g (aE w Φ p q) f y (u q)
def SmoothedRepresentativeForm : Frm G Gf ι δ := fun x p => Br w g Φ f u (g.e.symm x) p
variable {w g Φ f u} {J : Subgroup Gf}
theorem smooth_W_entry (a b : δ) : UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun z => w.W z a b := fun x => w.sm a b x
theorem smooth_aE (hΦ : EulerPoincareKernel S g.μG Φ) (p q : Finset ι × δ) : UnitaryBaseChange.IsLocallySmoothRestriction S.toLG (aE w Φ p q) :=
  (smooth_eulerPoincareKernel_entry hΦ p.1 q.1).mul (smooth_W_entry p.2 q.2)
theorem hasCompactSupport_aE (hΦ : EulerPoincareKernel S g.μG Φ) (p q : Finset ι × δ) : HasCompactSupport (aE w Φ p q) :=
  (aC_cs hΦ p.1 q.1).mul_right
variable (hΦ : EulerPoincareKernel S g.μG Φ)
include hΦ
theorem kK {k : G} (hk : k ∈ S.K) (z : G) :
    (complexify₂ (Lam (S.adp k)) ⊗ₖ w.W k) * (complexify₂ (Φ (k⁻¹ * z)) ⊗ₖ w.W (k⁻¹ * z)) = complexify₂ (Φ z) ⊗ₖ w.W z := by
  rw [← Matrix.mul_kronecker_mul, ← map_mul w.W, mul_inv_cancel_left]
  congr 1
  have h := hΦ.eqL k hk (k⁻¹ * z)
  rw [mul_inv_cancel_left] at h
  rw [h]
  exact (Matrix.map_mul (f := Complex.ofRealHom)).symm
theorem isRep_smoothedVector (hf : LocallySymmetricDeRham.SmoothParametricIntegrals.Cut g J f) (hu : ∀ R, ∀ k ∈ J, g.π.ρ (g.j2 k) (u R) = u R) (p : Finset ι × δ) :
    IsRep g (SmoothedVector w g Φ u p) fun y => Br w g Φ f u y p := by
  have := IsRep.sum (g := g) Finset.univ (fun _ => (1 : ℂ)) (X := fun q => opI g (aE w Φ p q) (u q))
    (F := fun q y => ConvolutionEval g (aE w Φ p q) f y (u q)) fun q _ => isRep_integratedOperator_convolutionEval g (smooth_aE hΦ p q).cont (hasCompactSupport_aE hΦ p q) hf (hu q)
  have h2 : IsRep g (∑ q, opI g (aE w Φ p q) (u q)) fun y => ∑ q, ConvolutionEval g (aE w Φ p q) f y (u q) := by
    simpa only [one_smul, one_mul] using this
  exact h2
theorem smoothedVector_K_equivariant {k : G} (hk : k ∈ S.K) (p : Finset ι × δ) :
    ∑ q, ((complexify₂ (Lam (S.adp k)) ⊗ₖ w.W k) p q) • g.π1.ρ k (SmoothedVector w g Φ u q) = SmoothedVector w g Φ u p := by
  have e : ∀ q, g.π1.ρ k (SmoothedVector w g Φ u q) = ∑ r, opI g (fun z => aE w Φ q r (k⁻¹ * z)) (u r) := fun q => by
    rw [SmoothedVector, map_sum]
    exact Finset.sum_congr rfl fun r _ => translate_integratedOperator g (smooth_aE hΦ q r).cont (hasCompactSupport_aE hΦ q r) k _
  simp only [e, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sum_smul_integratedOperator g Finset.univ _ (b := fun q z => aE w Φ q r (k⁻¹ * z))
    (fun q => (smooth_aE hΦ q r).cont.comp (continuous_const.mul continuous_id))
    (fun q => (hasCompactSupport_aE hΦ q r).comp_homeomorph (Homeomorph.mulLeft k⁻¹))]
  congr 1
  funext z
  have e2 := congrFun (congrFun (kK (w := w) hΦ hk z) p) r
  rw [Matrix.mul_apply] at e2
  exact e2
theorem smoothedVector_eigen_of_eigen {t : Gf} {s : ℂ} (h : ∀ p, g.π.ρ (g.j2 t) (u p) = s • u p) (p : Finset ι × δ) :
    g.π.ρ (g.j2 t) (SmoothedVector w g Φ u p) = s • SmoothedVector w g Φ u p := by
  rw [SmoothedVector, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [finite_translate_integratedOperator_comm g (smooth_aE hΦ p r).cont (hasCompactSupport_aE hΦ p r), h, integratedOperator_smul]
theorem smoothedRepresentativeForm_K_equivariant (hf : LocallySymmetricDeRham.SmoothParametricIntegrals.Cut g J f) (hu : ∀ R, ∀ k ∈ J, g.π.ρ (g.j2 k) (u R) = u R) {k : G} (hk : k ∈ S.K) (x : G × Gf) :
    (complexify₂ (Lam (S.adp k)) ⊗ₖ w.W k) *ᵥ SmoothedRepresentativeForm w g Φ f u (x.1 * k, x.2) = SmoothedRepresentativeForm w g Φ f u x := by
  funext p
  have r1 := IsRep.sum (g := g) Finset.univ (fun q => (complexify₂ (Lam (S.adp k)) ⊗ₖ w.W k) p q) (X := fun q => g.π1.ρ k (SmoothedVector w g Φ u q))
    (F := fun q y => Br w g Φ f u (y * g.j1 k) q) fun q _ => (isRep_smoothedVector hΦ hf hu q).rt (g.j1 k)
  rw [smoothedVector_K_equivariant hΦ hk] at r1
  have := congrFun (r1.uniq (isRep_smoothedVector hΦ hf hu p)) (g.e.symm x)
  simp only [SmoothedRepresentativeForm, Matrix.mulVec, dotProduct, symm_j1]
  exact this
theorem smoothedRepresentativeForm_lattice_invariant (hf : LocallySymmetricDeRham.SmoothParametricIntegrals.Cut g J f) (hu : ∀ R, ∀ k ∈ J, g.π.ρ (g.j2 k) (u R) = u R) {γ : G × Gf} (hγ : γ ∈ latticeImage g) (x : G × Gf) :
    SmoothedRepresentativeForm w g Φ f u (γ * x) = SmoothedRepresentativeForm w g Φ f u x := by
  obtain ⟨γ₀, h, rfl⟩ := hγ
  funext p
  obtain ⟨φ, -, r⟩ := isRep_smoothedVector (w := w) hΦ hf hu p
  have e : g.e.symm (g.e γ₀ * x) = γ₀ * g.e.symm x := by
    apply g.e.injective
    rw [g.e.apply_symm_apply, map_mul, g.e.apply_symm_apply]
  show Br w g Φ f u (g.e.symm (g.e γ₀ * x)) p = _
  rw [e]
  have := φ.2.2.1 γ₀ h (g.e.symm x)
  rw [r] at this
  exact this
theorem smoothedRepresentativeForm_mul_right (hf : LocallySymmetricDeRham.SmoothParametricIntegrals.Cut g J f) (hu : ∀ R, ∀ k ∈ J, g.π.ρ (g.j2 k) (u R) = u R) {t : Gf} {s : ℂ}
    (h : ∀ p, g.π.ρ (g.j2 t) (u p) = s • u p) (x : G × Gf) :
    SmoothedRepresentativeForm w g Φ f u (x.1, x.2 * t) = s • SmoothedRepresentativeForm w g Φ f u x := by
  funext p
  have r1 := (isRep_smoothedVector (w := w) hΦ hf hu p).rt (g.j2 t)
  rw [smoothedVector_eigen_of_eigen hΦ h] at r1
  have := congrFun (r1.uniq ((isRep_smoothedVector hΦ hf hu p).smul' s)) (g.e.symm x)
  simp only [SmoothedRepresentativeForm, symm_j2]
  exact this
theorem isSmoothForm_smoothedRepresentativeForm (hf : IsLocallyConstantCompactSupport₂ f) : IsSmoothForm S (SmoothedRepresentativeForm w g Φ f u) := fun y₂ =>
  IsLocallySmoothRestriction.pi fun p => IsLocallySmoothRestriction.sum _ fun q => smooth_convolutionEval S g (smooth_aE hΦ p q) (hasCompactSupport_aE hΦ p q) hf y₂ (u q)
theorem hasFormDegree_smoothedRepresentativeForm (hf : LocallySymmetricDeRham.SmoothParametricIntegrals.Cut g J f) (hu : ∀ R, ∀ k ∈ J, g.π.ρ (g.j2 k) (u R) = u R) {k : ℕ}
    (h0 : ∀ p : Finset ι × δ, p.1.card ≠ k → u p = 0) : HasFormDegree k (SmoothedRepresentativeForm w g Φ f u) := fun x p hp => by
  have z : SmoothedVector w g Φ u p = 0 := Finset.sum_eq_zero fun q _ => by
    by_cases e : p.1.card = q.1.card
    · rw [h0 q (e ▸ hp)]; simp [opI]
    · have : aE w Φ p q = fun _ => 0 := by
        funext z; simp [aE, Matrix.kroneckerMap_apply, hΦ.deg z p.1 q.1 e]
      simp [this, opI]
  have r := isRep_smoothedVector (w := w) hΦ hf hu p
  rw [z] at r
  exact congrFun (r.uniq ⟨0, map_zero _, rfl⟩) (g.e.symm x)
theorem smoothedRepresentativeForm_decays {Kf : Subgroup Gf} {m : ℕ} {C : Cusps S (latticeImage g) Kf m} (hDec : SmoothedCuspFormRapidDecay g C) (hf : IsLocallyConstantCompactSupport₂ f) :
    Dec C (SmoothedRepresentativeForm w g Φ f u) := fun N hN => by
  have one : ∀ p q, ∃ B : ℝ, ∀ y, ‖ConvolutionEval g (aE w Φ p q) f y (u q)‖ ≤ B ∧
      ∀ j, ‖ConvolutionEval g (aE w Φ p q) f y (u q)‖ ≤ B * Real.exp (-N * C.b j (g.e y)) := fun p q => by
    obtain ⟨B, h⟩ := hDec (aE w Φ p q) f (hasCompactSupport_aE hΦ p q) (smooth_aE hΦ p q) hf N hN
    have hα := continuous_tensor_testFunction g (smooth_aE (w := w) hΦ p q).cont hf.1.continuous
    have hs := hasCompactSupport_ten g (hasCompactSupport_aE (w := w) hΦ p q) hf.2
    refine ⟨B * ‖u q‖, fun y => ⟨?_, fun j => ?_⟩⟩
    · refine (denseRange_jH (hSig g)).induction_on (p := fun v => ‖ConvolutionEval g (aE w Φ p q) f y v‖ ≤ B * ‖v‖) (u q)
        (isClosed_le (by fun_prop) (by fun_prop)) fun φ => ?_
      rw [convolutionEval_jH_eq_integral g hα hs]
      exact (h φ y).1
    · refine (denseRange_jH (hSig g)).induction_on (p := fun v => ‖ConvolutionEval g (aE w Φ p q) f y v‖ ≤
        B * ‖v‖ * Real.exp (-N * C.b j (g.e y))) (u q) (isClosed_le (by fun_prop) (by fun_prop)) fun φ => ?_
      rw [convolutionEval_jH_eq_integral g hα hs]
      exact (h φ y).2 j
  choose B hB using one
  have le : ∀ x, ‖SmoothedRepresentativeForm w g Φ f u x‖ ≤ ∑ p, ∑ q, ‖ConvolutionEval g (aE w Φ p q) f (g.e.symm x) (u q)‖ := fun x => by
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)).2 fun p => ?_
    refine (norm_sum_le _ _).trans ?_
    exact Finset.single_le_sum (f := fun p => ∑ q, ‖ConvolutionEval g (aE w Φ p q) f (g.e.symm x) (u q)‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ p)
  refine ⟨∑ p, ∑ q, B p q, fun x => ⟨(le x).trans (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => (hB p q _).1), fun j => ?_⟩⟩
  refine (le x).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun q _ => ?_
  have := (hB p q (g.e.symm x)).2 j
  rwa [g.e.apply_symm_apply] at this
end SmoothedPrimitiveDecay
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Pointwise Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals AutomorphicCohomology.WeakClosednessCoefficients AutomorphicCohomology.SmoothedPrimitiveDecay
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AutomorphicCohomology
namespace ChainOperatorIdentity
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} {δ : Type} [Fintype δ] [DecidableEq δ]
  (w : S.CoefficientSystem δ) {g : Glob G Gf} {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} {f : Gf → ℂ} {u v : Finset ι × δ → g.π.E} {J : Subgroup Gf}
variable (S Φ) in
def KernelLeftDerivative (Z : S.g) (z : G) : Matrix (Finset ι) (Finset ι) ℂ := complexify₂ (Matrix.of fun P Q => deriv (fun t => Φ (S.ex Z t * z) P Q) 0)
variable (S Φ) in
def KernelRightDerivative (Z : S.g) (z : G) : Matrix (Finset ι) (Finset ι) ℂ := complexify₂ (Matrix.of fun P Q => deriv (fun t => Φ (z * S.ex Z t) P Q) 0)
variable (Φ) in
def KernelTensorCoefficient (z : G) : Matrix (Finset ι × δ) (Finset ι × δ) ℂ := complexify₂ (Φ z) ⊗ₖ w.W z
variable (Φ) in
def TensorKernelLeftDerivative (Z : S.g) (z : G) : Matrix (Finset ι × δ) (Finset ι × δ) ℂ := KernelLeftDerivative S Φ Z z ⊗ₖ w.W z + complexify₂ (Φ z) ⊗ₖ (w.dW Z * w.W z)
variable (Φ) in
def TensorKernelRightDerivative (Z : S.g) (z : G) : Matrix (Finset ι × δ) (Finset ι × δ) ℂ := KernelRightDerivative S Φ Z z ⊗ₖ w.W z + complexify₂ (Φ z) ⊗ₖ (w.W z * w.dW Z)
theorem hasDerivAt_W_ex_mul (Z) (z : G) (a b : δ) : HasDerivAt (fun t => w.W (S.ex Z t * z) a b) ((w.dW Z * w.W z) a b) 0 := by
  have e : (fun t => w.W (S.ex Z t * z) a b) = fun t => ∑ c, w.W (S.ex Z t) a c * w.W z c b := funext fun t => by
    rw [map_mul, Matrix.mul_apply]
  rw [e, Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun c _ => (w.hasDerivAtCoefficient Z a c).mul_const _
theorem hasDerivAt_W_mul_ex (Z) (z : G) (a b : δ) : HasDerivAt (fun t => w.W (z * S.ex Z t) a b) ((w.W z * w.dW Z) a b) 0 := by
  have e : (fun t => w.W (z * S.ex Z t) a b) = fun t => ∑ c, w.W z a c * w.W (S.ex Z t) c b := funext fun t => by
    rw [map_mul, Matrix.mul_apply]
  rw [e, Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun c _ => (w.hasDerivAtCoefficient Z c b).const_mul _
theorem sum_kronecker_left {I : Type} (s : Finset I) (X : I → Matrix (Finset ι) (Finset ι) ℂ) (C : Matrix δ δ ℂ) :
    ∑ i ∈ s, (X i ⊗ₖ C) = (∑ i ∈ s, X i) ⊗ₖ C := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
variable (hΦ : EulerPoincareKernel S g.μG Φ)
include hΦ
theorem dL_aE_eq_Lm (Z) (z : G) (p q : Finset ι × δ) : dL S.toLG Z (aE w Φ p q) z = TensorKernelLeftDerivative w Φ Z z p q := by
  have d1 := (smooth_eulerPoincareKernel_entry hΦ p.1 q.1).hL Z z
  rw [leftDeriv_eulerPoincareKernel_entry hΦ] at d1
  have d3 := d1.fun_mul (hasDerivAt_W_ex_mul w Z z p.2 q.2)
  have e0 : S.toLG.ex Z 0 * z = z := by rw [S.toLG.ex_zero, one_mul]
  simp only [show S.ex Z 0 * z = z from e0, e0] at d3
  exact d3.deriv
theorem dR_aE_eq_Rm (Z) (z : G) (p q : Finset ι × δ) : rightLieDerivative₂ S.toLG Z (aE w Φ p q) z = TensorKernelRightDerivative w Φ Z z p q := by
  have d1 := (smooth_eulerPoincareKernel_entry hΦ p.1 q.1).hR Z z
  rw [rightDeriv_eulerPoincareKernel_entry hΦ] at d1
  have d3 := d1.fun_mul (hasDerivAt_W_mul_ex w Z z p.2 q.2)
  have e0 : z * S.toLG.ex Z 0 = z := by rw [S.toLG.ex_zero, mul_one]
  simp only [show z * S.ex Z 0 = z from e0, e0] at d3
  exact d3.deriv
theorem chain_m (z : G) : ∑ i, (-(mE (δ := δ) i * TensorKernelLeftDerivative w Φ (S.Y i) z) + mF w i * KernelTensorCoefficient w Φ z) =
    ∑ i, (-(TensorKernelRightDerivative w Φ (S.Y i) z * mE (δ := δ) i) + KernelTensorCoefficient w Φ z * mF w i) := by
  have c := congrArg Complex.ofRealHom.mapMatrix (hΦ.chain z)
  simp only [map_sum, map_mul, RingHom.mapMatrix_apply, eps_map] at c
  have c' : ∑ i, UnitaryBaseChange.eps ℂ i * KernelLeftDerivative S Φ (S.Y i) z = ∑ i, KernelRightDerivative S Φ (S.Y i) z * UnitaryBaseChange.eps ℂ i := c
  have e1 : ∀ i, -(mE (δ := δ) i * TensorKernelLeftDerivative w Φ (S.Y i) z) + mF w i * KernelTensorCoefficient w Φ z = -((UnitaryBaseChange.eps ℂ i * KernelLeftDerivative S Φ (S.Y i) z) ⊗ₖ w.W z) := fun i => by
    simp only [mE, mF, TensorKernelLeftDerivative, KernelTensorCoefficient, mul_add, ← Matrix.mul_kronecker_mul, one_mul]
    abel
  have e2 : ∀ i, -(TensorKernelRightDerivative w Φ (S.Y i) z * mE (δ := δ) i) + KernelTensorCoefficient w Φ z * mF w i = -((KernelRightDerivative S Φ (S.Y i) z * UnitaryBaseChange.eps ℂ i) ⊗ₖ w.W z) := fun i => by
    simp only [mE, mF, TensorKernelRightDerivative, KernelTensorCoefficient, add_mul, ← Matrix.mul_kronecker_mul, mul_one]
    abel
  simp only [e1, e2, Finset.sum_neg_distrib, sum_kronecker_left, c']
theorem chain_ent (p r : Finset ι × δ) (z : G) :
    ∑ i, ∑ q, (-mE (δ := δ) i p q * dL S.toLG (S.Y i) (aE w Φ q r) z + mF w i p q * aE w Φ q r z) =
      ∑ i, ∑ q, (-mE (δ := δ) i q r * frameRightDeriv S i (aE w Φ p q) z + mF w i q r * aE w Φ p q z) := by
  have M := congrFun (congrFun (chain_m (w := w) hΦ z) p) r
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply] at M
  have eL : ∀ i q, -mE (δ := δ) i p q * dL S.toLG (S.Y i) (aE w Φ q r) z + mF w i p q * aE w Φ q r z =
      -(mE (δ := δ) i p q * TensorKernelLeftDerivative w Φ (S.Y i) z q r) + mF w i p q * KernelTensorCoefficient w Φ z q r := fun i q => by
    rw [dL_aE_eq_Lm w hΦ, show aE w Φ q r z = KernelTensorCoefficient w Φ z q r from rfl]
    ring
  have eR : ∀ i q, -mE (δ := δ) i q r * frameRightDeriv S i (aE w Φ p q) z + mF w i q r * aE w Φ p q z =
      -(TensorKernelRightDerivative w Φ (S.Y i) z p q * mE (δ := δ) i q r) + KernelTensorCoefficient w Φ z p q * mF w i q r := fun i q => by
    rw [show frameRightDeriv S i (aE w Φ p q) z = rightLieDerivative₂ S.toLG (S.Y i) (aE w Φ p q) z from rfl, dR_aE_eq_Rm w hΦ,
      show aE w Φ p q z = KernelTensorCoefficient w Φ z p q from rfl]
    ring
  simp only [eL, eR, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  simpa only [Finset.sum_add_distrib, Finset.sum_neg_distrib] using M
omit hΦ in
theorem opI_add {a b : G → ℂ} (ha : Continuous a) (ca : HasCompactSupport a) (hb : Continuous b) (cb : HasCompactSupport b)
    (x : g.π.E) : opI g a x + opI g b x = opI g (fun z => a z + b z) x := by
  have := g.hG
  unfold opI
  rw [← integral_add (integrable_smul_translate g ha ca x) (integrable_smul_translate g hb cb x)]
  exact integral_congr_ae (.of_forall fun z => (add_smul _ _ _).symm)
omit hΦ in
theorem sum_sum_smul_opI_add {I Q : Type} [Fintype I] [Fintype Q] (s s' : I → Q → ℂ) {b b' : I → Q → G → ℂ}
    (hb : ∀ i q, Continuous (b i q)) (cb : ∀ i q, HasCompactSupport (b i q))
    (hb' : ∀ i q, Continuous (b' i q)) (cb' : ∀ i q, HasCompactSupport (b' i q)) (x : g.π.E) :
    ∑ i, ∑ q, (s i q • opI g (b i q) x + s' i q • opI g (b' i q) x) =
      opI g (fun z => ∑ i, ∑ q, (s i q * b i q z + s' i q * b' i q z)) x := by
  have := g.hG
  have h1 := sum_smul_integratedOperator g (Finset.univ : Finset (I × Q)) (fun j => s j.1 j.2) (b := fun j => b j.1 j.2) (fun j => hb _ _) (fun j => cb _ _) x
  have h2 := sum_smul_integratedOperator g (Finset.univ : Finset (I × Q)) (fun j => s' j.1 j.2) (b := fun j => b' j.1 j.2) (fun j => hb' _ _) (fun j => cb' _ _) x
  have c1 : Continuous fun z => ∑ j : I × Q, s j.1 j.2 * b j.1 j.2 z := continuous_finset_sum _ fun j _ => continuous_const.mul (hb _ _)
  have c2 : Continuous fun z => ∑ j : I × Q, s' j.1 j.2 * b' j.1 j.2 z := continuous_finset_sum _ fun j _ => continuous_const.mul (hb' _ _)
  have s1 : HasCompactSupport fun z => ∑ j : I × Q, s j.1 j.2 * b j.1 j.2 z :=
    HasCompactSupport.intro (isCompact_iUnion fun j : I × Q => (cb j.1 j.2).isCompact) fun z hz => Finset.sum_eq_zero fun j _ => by
      rw [image_eq_zero_of_notMem_tsupport fun e => hz (Set.mem_iUnion.2 ⟨j, e⟩), mul_zero]
  have s2 : HasCompactSupport fun z => ∑ j : I × Q, s' j.1 j.2 * b' j.1 j.2 z :=
    HasCompactSupport.intro (isCompact_iUnion fun j : I × Q => (cb' j.1 j.2).isCompact) fun z hz => Finset.sum_eq_zero fun j _ => by
      rw [image_eq_zero_of_notMem_tsupport fun e => hz (Set.mem_iUnion.2 ⟨j, e⟩), mul_zero]
  have h3 := opI_add c1 s1 c2 s2 x
  rw [← h1, ← h2] at h3
  simp only [Finset.sum_add_distrib]
  rw [← Fintype.sum_prod_type' (f := fun i q => s i q • opI g (b i q) x),
    ← Fintype.sum_prod_type' (f := fun i q => s' i q • opI g (b' i q) x), h3]
  congr 1
  funext z
  rw [Fintype.sum_prod_type' (f := fun i q => s i q * b i q z), Fintype.sum_prod_type' (f := fun i q => s' i q * b' i q z)]
theorem chain_op (p r : Finset ι × δ) (x : g.π.E) :
    ∑ i, ∑ q, (-mE (δ := δ) i p q • opI g (dL S.toLG (S.Y i) (aE w Φ q r)) x + mF w i p q • opI g (aE w Φ q r) x) =
      ∑ i, ∑ q, (-mE (δ := δ) i q r • opI g (frameRightDeriv S i (aE w Φ p q)) x + mF w i q r • opI g (aE w Φ p q) x) := by
  rw [sum_sum_smul_opI_add (b := fun i q => dL S.toLG (S.Y i) (aE w Φ q r)) (b' := fun i q => aE w Φ q r) _ _
      (fun i q => ((smooth_aE hΦ q r).dL _).cont) (fun i q => cs_L (hasCompactSupport_aE hΦ q r) _)
      (fun i q => (smooth_aE hΦ q r).cont) (fun i q => hasCompactSupport_aE hΦ q r),
    sum_sum_smul_opI_add (b := fun i q => frameRightDeriv S i (aE w Φ p q)) (b' := fun i q => aE w Φ p q) _ _
      (fun i q => ((smooth_aE hΦ p q).smooth_rightLieDerivative _).cont) (fun i q => cs_R (hasCompactSupport_aE hΦ p q) _)
      (fun i q => (smooth_aE hΦ p q).cont) (fun i q => hasCompactSupport_aE hΦ p q)]
  congr 1
  funext z
  exact chain_ent w hΦ p r z
theorem E_eq (hW : ∀ a : G → ℂ, HasCompactSupport a → UnitaryBaseChange.IsLocallySmoothRestriction S.toLG a → ∀ q, globalWeakDifferential w a u q = opI g a (v q)) (p : Finset ι × δ) :
    ∑ r, ∑ i, ∑ q, (-mE (δ := δ) i p q • opI g (dL S.toLG (S.Y i) (aE w Φ q r)) (u r) + mF w i p q • opI g (aE w Φ q r) (u r)) =
      ∑ q, opI g (aE w Φ p q) (v q) := by
  have e : ∀ q, opI g (aE w Φ p q) (v q) = ∑ i, ∑ r, (-(mE (δ := δ) i q r • opI g (frameRightDeriv S i (aE w Φ p q)) (u r)) +
      mF w i q r • opI g (aE w Φ p q) (u r)) := fun q => (hW _ (hasCompactSupport_aE hΦ p q) (smooth_aE hΦ p q) q).symm
  simp only [e]
  calc _ = ∑ r, ∑ i, ∑ q, (-mE (δ := δ) i q r • opI g (frameRightDeriv S i (aE w Φ p q)) (u r) + mF w i q r • opI g (aE w Φ p q) (u r)) :=
        Finset.sum_congr rfl fun r _ => chain_op w hΦ p r (u r)
    _ = ∑ r, ∑ q, ∑ i, (-mE (δ := δ) i q r • opI g (frameRightDeriv S i (aE w Φ p q)) (u r) + mF w i q r • opI g (aE w Φ p q) (u r)) :=
        Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ q, ∑ r, ∑ i, (-mE (δ := δ) i q r • opI g (frameRightDeriv S i (aE w Φ p q)) (u r) + mF w i q r • opI g (aE w Φ p q) (u r)) := Finset.sum_comm
    _ = ∑ q, ∑ i, ∑ r, (-mE (δ := δ) i q r • opI g (frameRightDeriv S i (aE w Φ p q)) (u r) + mF w i q r • opI g (aE w Φ p q) (u r)) :=
        Finset.sum_congr rfl fun q _ => Finset.sum_comm
    _ = _ := by simp only [neg_smul]
end ChainOperatorIdentity
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Pointwise Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals AutomorphicCohomology.WeakClosednessCoefficients AutomorphicCohomology.SmoothedPrimitiveDecay AutomorphicCohomology.ChainOperatorIdentity
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AutomorphicCohomology
namespace SmoothedPrimitiveRepresentative
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} {δ : Type} [Fintype δ] [DecidableEq δ]
  {w : S.CoefficientSystem δ} {g : Glob G Gf} {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} {f : Gf → ℂ} {u v : Finset ι × δ → g.π.E} {J : Subgroup Gf}
theorem IsRep.add' {X X' : g.π.E} {F F' : g.H → ℂ} (h : IsRep g X F) (h' : IsRep g X' F') :
    IsRep g (X + X') fun y => F y + F' y := by
  obtain ⟨φ, rfl, rfl⟩ := h
  obtain ⟨φ', rfl, rfl⟩ := h'
  exact ⟨φ + φ', map_add _ _ _, rfl⟩
theorem IsRep.isRep_sum {I : Type} [Fintype I] {X : I → g.π.E} {F : I → g.H → ℂ} (h : ∀ i, IsRep g (X i) (F i)) :
    IsRep g (∑ i, X i) fun y => ∑ i, F i y := by
  simpa only [one_smul, one_mul] using IsRep.sum (g := g) Finset.univ (fun _ => (1 : ℂ)) fun i _ => h i
variable (hΦ : EulerPoincareKernel S g.μG Φ)
include hΦ
theorem dR_smoothedRepresentativeForm_eq_neg_sum (hf : IsLocallyConstantCompactSupport₂ f) (Z) (y₂ : Gf) (x0 : G) (q : Finset ι × δ) :
    _root_.UnitaryBaseChange.rightLieDerivative₂ S.toLG Z (fun x => SmoothedRepresentativeForm w g Φ f u (x, y₂) q) x0 = -∑ r, ConvolutionEval g (dL S.toLG Z (aE w Φ q r)) f (g.e.symm (x0, y₂)) (u r) := by
  have : _root_.UnitaryBaseChange.rightLieDerivative₂ S.toLG Z (fun x => SmoothedRepresentativeForm w g Φ f u (x, y₂) q) x0 =
      ∑ r, _root_.UnitaryBaseChange.rightLieDerivative₂ S.toLG Z (fun x => ConvolutionEval g (aE w Φ q r) f (g.e.symm (x, y₂)) (u r)) x0 :=
    dR_finset_sum Finset.univ (fun r => smooth_convolutionEval S g (smooth_aE hΦ q r) (hasCompactSupport_aE hΦ q r) hf y₂ (u r)) Z x0
  rw [this, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun r _ => dR_convolutionEval_eq_neg S g (smooth_aE hΦ q r) (hasCompactSupport_aE hΦ q r) hf y₂ (u r) Z x0
theorem formSmoothing_eq_sum_convolutionEval {c : Frm G Gf ι δ} (hf : LocallySymmetricDeRham.SmoothParametricIntegrals.Cut g J f) (hc : IsSmoothForm S c) (φ : Finset ι × δ → C2S g.Γ g.μ g.D g.𝒩)
    (h1 : ∀ q, jH (hSig g) (φ q) = v q) (h2 : ∀ q x, (φ q).1 x = c (g.e x) q)
    (hinv : ∀ q, ∀ k ∈ J, ∀ y, (φ q).1 (y * g.j2 k) = (φ q).1 y) (x : G × Gf) (p : Finset ι × δ) :
    formSmoothing w g.μG Φ c x p = ∑ q, ConvolutionEval g (aE w Φ p q) f (g.e.symm x) (v q) := by
  have := g.hG
  have hU : Continuous fun z => c (x.1 * z, x.2) := ((hc x.2).shL x.1).cont
  have ct : ∀ p q, Continuous fun z => aE w Φ p q z * c (x.1 * z, x.2) q := fun p q =>
    (smooth_aE hΦ p q).cont.mul ((continuous_apply q).comp hU)
  have hI : Integrable (fun z => (complexify₂ (Φ z) ⊗ₖ w.W z) *ᵥ c (x.1 * z, x.2)) g.μG := by
    refine Continuous.integrable_of_hasCompactSupport (continuous_pi fun p => continuous_finset_sum _ fun q _ => ct p q) ?_
    exact HasCompactSupport.intro hΦ.cs'.isCompact fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport hz]
      funext p
      simp [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply]
  have e0 := (_root_.ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Finset ι × δ => ℂ) p).integral_comp_comm hI
  have e1 : ∀ q, ConvolutionEval g (aE w Φ p q) f (g.e.symm x) (v q) = ∫ z, aE w Φ p q z * c (x.1 * z, x.2) q ∂g.μG := fun q => by
    rw [← h1 q, convolutionEval_toL2_eq_integral g (smooth_aE hΦ p q).cont (hasCompactSupport_aE hΦ p q) hf (φ q) (hinv q)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    show aE w Φ p q z * (φ q).1 (g.e.symm x * g.j1 z) = _
    rw [h2, _root_.LocallySymmetricDeRham.SmoothParametricIntegrals.e_j1, g.e.apply_symm_apply]
  simp only [e1]
  rw [← integral_finsetSum _ fun q _ => (ct p q).integrable_of_hasCompactSupport (hasCompactSupport_aE hΦ p q).mul_right]
  exact e0.symm
theorem dExt_smoothedRepresentativeForm_eq_formSmoothing {c : Frm G Gf ι δ} (hf : LocallySymmetricDeRham.SmoothParametricIntegrals.Cut g J f) (hu : ∀ R, ∀ k ∈ J, g.π.ρ (g.j2 k) (u R) = u R)
    (hvJ : ∀ R, ∀ k ∈ J, g.π.ρ (g.j2 k) (v R) = v R) (hc : IsSmoothForm S c) (φ : Finset ι × δ → C2S g.Γ g.μ g.D g.𝒩)
    (h1 : ∀ q, jH (hSig g) (φ q) = v q) (h2 : ∀ q x, (φ q).1 x = c (g.e x) q)
    (hinv : ∀ q, ∀ k ∈ J, ∀ y, (φ q).1 (y * g.j2 k) = (φ q).1 y)
    (hW : ∀ a : G → ℂ, HasCompactSupport a → UnitaryBaseChange.IsLocallySmoothRestriction S.toLG a → ∀ q, globalWeakDifferential w a u q = opI g a (v q)) :
    _root_.AutomorphicCohomology.dExt w (SmoothedRepresentativeForm w g Φ f u) = formSmoothing w g.μG Φ c := by
  funext x
  funext p
  have hSm := isSmoothForm_smoothedRepresentativeForm (w := w) (u := u) hΦ hf.cutoffProperty
  have h0 := dExt_comp w hSm (1, x.2) x.1 p
  simp only [one_mul, Prod.mk.eta] at h0
  rw [← h0, formSmoothing_eq_sum_convolutionEval hΦ hf hc φ h1 h2 hinv]
  have hdr : ∀ i q, _root_.UnitaryBaseChange.rightLieDerivative₂ S.toLG (S.Y i) (fun z => SmoothedRepresentativeForm w g Φ f u (z, x.2) q) x.1 =
      -∑ r, ConvolutionEval g (dL S.toLG (S.Y i) (aE w Φ q r)) f (g.e.symm x) (u r) := fun i q => dR_smoothedRepresentativeForm_eq_neg_sum hΦ hf.cutoffProperty _ _ _ q
  simp only [hdr]
  have r1 : IsRep g (∑ r, ∑ i, ∑ q, (-mE (δ := δ) i p q • opI g (dL S.toLG (S.Y i) (aE w Φ q r)) (u r) + mF w i p q • opI g (aE w Φ q r) (u r)))
      fun y => ∑ r, ∑ i, ∑ q, (-mE (δ := δ) i p q * ConvolutionEval g (dL S.toLG (S.Y i) (aE w Φ q r)) f y (u r) + mF w i p q * ConvolutionEval g (aE w Φ q r) f y (u r)) :=
    IsRep.isRep_sum fun r => IsRep.isRep_sum fun i => IsRep.isRep_sum fun q =>
      IsRep.add' ((isRep_integratedOperator_convolutionEval g ((smooth_aE hΦ q r).dL _).cont (cs_L (hasCompactSupport_aE hΦ q r) _) hf (hu r)).smul' _)
        ((isRep_integratedOperator_convolutionEval g (smooth_aE hΦ q r).cont (hasCompactSupport_aE hΦ q r) hf (hu r)).smul' _)
  have r2 : IsRep g (∑ q, opI g (aE w Φ p q) (v q)) fun y => ∑ q, ConvolutionEval g (aE w Φ p q) f y (v q) :=
    IsRep.isRep_sum fun q => isRep_integratedOperator_convolutionEval g (smooth_aE hΦ p q).cont (hasCompactSupport_aE hΦ p q) hf (hvJ q)
  rw [E_eq w hΦ hW p] at r1
  have h3 := congrFun (r1.uniq r2) (g.e.symm x)
  refine Eq.trans ?_ h3
  have e3 : ∀ i q, mE (δ := δ) i p q * -∑ r, ConvolutionEval g (dL S.toLG (S.Y i) (aE w Φ q r)) f (g.e.symm x) (u r) + mF w i p q * SmoothedRepresentativeForm w g Φ f u x q =
      ∑ r, (-mE (δ := δ) i p q * ConvolutionEval g (dL S.toLG (S.Y i) (aE w Φ q r)) f (g.e.symm x) (u r) + mF w i p q * ConvolutionEval g (aE w Φ q r) f (g.e.symm x) (u r)) := fun i q => by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [SmoothedRepresentativeForm, _root_.AutomorphicCohomology.SmoothedPrimitiveDecay.Br, neg_mul, mul_neg]
  simp only [e3]
  calc _ = ∑ i, ∑ r, ∑ q, (-mE (δ := δ) i p q * ConvolutionEval g (dL S.toLG (S.Y i) (aE w Φ q r)) f (g.e.symm x) (u r) + mF w i p q * ConvolutionEval g (aE w Φ q r) f (g.e.symm x) (u r)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_comm
theorem rep_core {L : ArithmeticGroupCohomology.Level ℂ Gf} {Kf : Subgroup Gf} {m : ℕ} {C : Cusps S (latticeImage g) Kf m} (hDec : SmoothedCuspFormRapidDecay g C) (hOL : OpenLev L)
    {c : Frm G Gf ι δ} {k : ℕ} (hc : Form w (latticeImage g) L c) (hv : ∀ p, Repr g (v p) fun x => c x p)
    (h0 : ∀ p : Finset ι × δ, p.1.card ≠ k → u p = 0) (hlev : ∀ (t : L.K) p, g.π.ρ (g.j2 t) (u p) = (L.χ t : ℂ) • u p)
    (hW : ∀ a : G → ℂ, HasCompactSupport a → UnitaryBaseChange.IsLocallySmoothRestriction S.toLG a → ∀ q, globalWeakDifferential w a u q = opI g a (v q)) :
    ∃ β, Form w (latticeImage g) L β ∧ HasFormDegree k β ∧ Dec C β ∧ _root_.AutomorphicCohomology.dExt w β = formSmoothing w g.μG Φ c := by
  obtain ⟨-, J, Jo, Jc, hJ, hχ⟩ := hOL
  obtain ⟨f, hf⟩ := exists_cut g Jo Jc
  have hu : ∀ R, ∀ k ∈ J, g.π.ρ (g.j2 k) (u R) = u R := fun R k hk => by
    rw [hlev ⟨k, hJ hk⟩ R, hχ k hk]; simp
  choose φ h1 h2 using hv
  have hinv : ∀ q, ∀ k ∈ J, ∀ y, (φ q).1 (y * g.j2 k) = (φ q).1 y := fun q k hk y => by
    have e := congrArg g.e (symm_j2 (g := g) (g.e y) k)
    rw [g.e.apply_symm_apply, g.e.symm_apply_apply] at e
    have l := hc.1.lev ⟨k, hJ hk⟩ (g.e y)
    rw [hχ k hk] at l
    rw [h2, h2, ← e]
    simpa using congrFun l q
  have hvJ : ∀ R, ∀ k ∈ J, g.π.ρ (g.j2 k) (v R) = v R := fun R k hk => by
    rw [← h1 R]
    refine (EisensteinContinuation.N.π0_j (hSig g) g.hD _ _).trans (congrArg _ (_root_.Subtype.ext (funext fun y => hinv R k hk y)))
  refine ⟨SmoothedRepresentativeForm w g Φ f u, ⟨⟨fun k hk x => smoothedRepresentativeForm_K_equivariant hΦ hf hu hk x, fun γ hγ x => smoothedRepresentativeForm_lattice_invariant hΦ hf hu hγ x,
    fun t x => smoothedRepresentativeForm_mul_right hΦ hf hu (fun p => hlev t p) x⟩, isSmoothForm_smoothedRepresentativeForm hΦ hf.cutoffProperty⟩, hasFormDegree_smoothedRepresentativeForm hΦ hf hu h0, smoothedRepresentativeForm_decays hΦ hDec hf.cutoffProperty,
    dExt_smoothedRepresentativeForm_eq_formSmoothing hΦ hf hu hvJ hc.2 φ h1 h2 hinv hW⟩
end SmoothedPrimitiveRepresentative
end AutomorphicCohomology
end
end
section
set_option linter.unusedVariables false
namespace AutomorphicCohomology
theorem hodge_holds : Hodge := by
  intro hE hCa hSm hHR G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w hLG g M i hSmt hH h hh L Kf m C hDec hOL Φ hΦ c k hc hk hB hd
    hrep horth
  choose v hv using hrep
  obtain ⟨u, h1, h2, h3⟩ := WeakPrimitiveOrthogonality.core hE.1 hE.2.1 hE.2.2.1 hE.2.2.2 hH hh hOL hc hk hv
    (fun a ca ha p => WeakClosednessCoefficients.weak_core w hc.2 hd hv ha ca p) horth
  exact SmoothedPrimitiveRepresentative.rep_core hΦ hDec hOL hc hv h1 h2 h3
end AutomorphicCohomology
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace HeckeCutoffForms
section basic
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {w : S.CoefficientSystem δ}
  {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf} {Kf : Subgroup Gf}
theorem hecke_smul_add (t : MonoidAlgebra ℂ Gf) (s : ℂ) (c c' : Frm G Gf ι δ) :
    heckeActionForm t (s • c + c') = s • heckeActionForm t c + heckeActionForm t c' := by
  funext x
  show ArithmeticGroupCohomology.transl _ t (s • (fun y => c (x.1, y)) + fun y => c' (x.1, y)) x.2 = _
  rw [map_add, map_smul]; rfl
theorem lev_mem {c : Frm G Gf ι δ} (hc : Form w Γ L c) (x : G) : (fun y => c (x, y)) ∈ L.sub (Finset ι × δ → ℂ) :=
  fun k g => hc.1.lev k (x, g)
variable {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T)
theorem heckeActionForm_op_mul (s t : T) {c : Frm G Gf ι δ} (hc : Form w Γ L c) :
    heckeActionForm (a.op (s * t)) c = heckeActionForm (a.op s) (heckeActionForm (a.op t) c) := by
  funext x
  have := ArithmeticGroupCohomology.Level.Act.congr (Finset ι × δ → ℂ) (a.mul s t) (lev_mem hc x.1)
  show ArithmeticGroupCohomology.transl _ (a.op (s * t)) (fun y => c (x.1, y)) x.2 = _
  rw [this, map_mul]; rfl
theorem heckeActionForm_op_comm (s t : T) {c : Frm G Gf ι δ} (hc : Form w Γ L c) :
    heckeActionForm (a.op s) (heckeActionForm (a.op t) c) = heckeActionForm (a.op t) (heckeActionForm (a.op s) c) := by
  rw [← heckeActionForm_op_mul a s t hc, ← heckeActionForm_op_mul a t s hc, mul_comm]
theorem hecke_congr_bounded_height {R : ℝ → G × Gf → Prop} (hR : InvariantRegionFamily Γ S.K Kf R) (t : MonoidAlgebra ℂ Gf) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ T (c c' : Frm G Gf ι δ), (∀ x, R T x → c x = c' x) → ∀ x, R (T + b) x → heckeActionForm t c x = heckeActionForm t c' x := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, le_rfl, fun T c c' _ x _ => by simp [heckeActionForm]⟩
  | add s t hs ht =>
    obtain ⟨b, b0, hb⟩ := hs
    obtain ⟨b', b0', hb'⟩ := ht
    refine ⟨b + b', by positivity, fun T c c' h x hx => ?_⟩
    have e1 := hb T c c' h x (hR.anti _ _ x (by linarith) hx)
    have e2 := hb' T c c' h x (hR.anti _ _ x (by linarith) hx)
    simp only [heckeActionForm, map_add, LinearMap.add_apply] at e1 e2 ⊢
    simp only [Pi.add_apply] at *
    rw [e1, e2]
  | single u z =>
    obtain ⟨b, b0, hb⟩ := hR.lip {((1 : G), u)} isCompact_singleton
    refine ⟨b, b0, fun T c c' h x hx => ?_⟩
    have := h _ (hb T x _ rfl hx)
    have e : x * ((1 : G), u) = (x.1, x.2 * u) := by ext <;> simp
    rw [e] at this
    simp only [heckeActionForm, ArithmeticGroupCohomology.transl_single, this]
theorem form_cut {f : G × Gf → ℝ} (h1 : ∀ y, UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun x => f (x, y)) (h2 : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x)
    (h3 : ∀ k ∈ S.K, ∀ u ∈ Kf, ∀ x : G × Gf, f (x.1 * k, x.2 * u) = f x) (hK : L.K ≤ Kf) {c : Frm G Gf ι δ}
    (hc : Form w Γ L c) : Form w Γ L fun x => (f x : ℂ) • c x := by
  refine ⟨⟨fun k hk x => ?_, fun γ hγ x => ?_, fun u x => ?_⟩, fun y => ?_⟩
  · have := h3 k hk 1 (one_mem _) x
    simp only [mul_one] at this
    show _ *ᵥ ((f (x.1 * k, x.2) : ℂ) • c (x.1 * k, x.2)) = _
    rw [this, Matrix.mulVec_smul, hc.1.eqK k hk x]
  · show (f (γ * x) : ℂ) • c (γ * x) = _
    rw [h2 γ hγ, hc.1.inv γ hγ]
  · have := h3 1 (one_mem _) u (hK u.2) x
    simp only [mul_one] at this
    show (f (x.1, x.2 * u) : ℂ) • c (x.1, x.2 * u) = _
    rw [this, hc.1.lev u x, smul_comm]
  · have : (fun x => (fun x => (f x : ℂ) • c x) (x, y)) = fun x => f (x, y) • c (x, y) := by
      funext x p; simp
    show UnitaryBaseChange.IsLocallySmoothRestriction S.toLG (fun x => (fun x => (f x : ℂ) • c x) (x, y))
    rw [this]
    exact (h1 y).smul (hc.2 y)
theorem deriv_ext {f : G × Gf → ℝ} (h0 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : G × Gf) (hx : f x = 0 ∨ f x = 1) (Z : S.g) :
    deriv (fun t => f (x.1 * S.ex Z t, x.2)) 0 = 0 := by
  have e : (x.1 * S.ex Z 0, x.2) = x := by ext <;> simp [S.ex_zero]
  rcases hx with hx | hx
  · refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun t => ?_)
    show f (x.1 * S.ex Z 0, x.2) ≤ _
    rw [e, hx]; exact (h0 _).1
  · refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun t => ?_)
    show _ ≤ f (x.1 * S.ex Z 0, x.2)
    rw [e, hx]; exact (h0 _).2
end basic
end HeckeCutoffForms
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace MayerVietorisForms
open HeckeCutoffForms
section mv
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {w : S.CoefficientSystem δ}
  {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf} {Kf : Subgroup Gf}
theorem form_smul_add_and_dExt_linear (CA : Calc) (hLG : HasCompactOpenSubgroupBasis Gf) {c c' : Frm G Gf ι δ} (s : ℂ) (h : Form w Γ L c) (h' : Form w Γ L c') :
    Form w Γ L (s • c + c') ∧ dExt w (s • c + c') = s • dExt w c + dExt w c' :=
  have := (CA G A ι κ Gf δ S w hLG Γ L).1 c c' s h h'
  ⟨this.1, this.2.1⟩
theorem form_dExt_and_dExt_dExt (CA : Calc) (hLG : HasCompactOpenSubgroupBasis Gf) {c : Frm G Gf ι δ} (h : Form w Γ L c) :
    Form w Γ L (dExt w c) ∧ dExt w (dExt w c) = 0 :=
  have := (CA G A ι κ Gf δ S w hLG Γ L).2.1 c h
  ⟨this.1, this.2.2.1⟩
theorem form_hecke_and_dExt_comm (CA : Calc) (hLG : HasCompactOpenSubgroupBasis Gf) {c : Frm G Gf ι δ} (h : Form w Γ L c) {t} (ht : t ∈ L.hecke) :
    Form w Γ L (heckeActionForm t c) ∧ dExt w (heckeActionForm t c) = heckeActionForm t (dExt w c) :=
  have := ((CA G A ι κ Gf δ S w hLG Γ L).2.1 c h).2.2.2.2.2.2.2.1 t ht
  ⟨this.1, this.2.1⟩
theorem dExt_leibniz_smul (CA : Calc) (hLG : HasCompactOpenSubgroupBasis Gf) {c : Frm G Gf ι δ} (h : Form w Γ L c) (f : G × Gf → ℝ)
    (h1 : ∀ y, UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun x => f (x, y)) (h2 : ∀ k ∈ S.K, ∀ x : G × Gf, f (x.1 * k, x.2) = f x) :
    dExt w (fun x => (f x : ℂ) • c x) = fun x => (f x : ℂ) • dExt w c x +
        ∑ i, ((deriv (fun t => f (x.1 * S.ex (S.Y i) t, x.2)) 0 : ℝ) : ℂ) • (eps ℂ i ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ c x :=
  ((CA G A ι κ Gf δ S w hLG Γ L).2.1 c h).2.2.2.2.2.2.2.2.2 f h1 h2
theorem glue (CA : Calc) (CU : Cut) (hLG : HasCompactOpenSubgroupBasis Gf) (hKf : IsOpen (Kf : Set Gf)) (hK : L.K ≤ Kf)
    {R1 R2 : ℝ → G × Gf → Prop} (hR1 : InvariantRegionFamily Γ S.K Kf R1) (hR2 : InvariantRegionFamily Γ S.K Kf R2) {P Q ζ : Frm G Gf ι δ}
    (hP : Form w Γ L P) (hQ : Form w Γ L Q) (Ta : ℝ) (eP : ∀ x, R1 Ta x → dExt w P x = ζ x)
    (eQ : ∀ x, R2 Ta x → dExt w Q x = ζ x) (ePQ : ∀ x, R1 Ta x → R2 Ta x → P x = Q x) :
    ∃ η T', Form w Γ L η ∧ ∀ x, (R1 T' x ∨ R2 T' x) → ζ x = dExt w η x := by
  obtain ⟨b, b0, hb⟩ := (CU G A ι κ Gf δ S w hLG Γ Kf).1 R1 hKf hR1
  obtain ⟨f, f1, f2, f3, f0, fs, fo⟩ := hb Ta
  have f3' : ∀ k ∈ S.K, ∀ x : G × Gf, f (x.1 * k, x.2) = f x := fun k hk x => by
    have := f3 k hk 1 (one_mem _) x
    simpa using this
  obtain ⟨hD, dD⟩ := form_smul_add_and_dExt_linear CA hLG (-1 : ℂ) hQ hP
  have hE := form_cut (Kf := Kf) f1 f2 f3 hK hD
  have dE := dExt_leibniz_smul CA hLG hD f f1 f3'
  obtain ⟨hη, dη⟩ := form_smul_add_and_dExt_linear CA hLG (1 : ℂ) hE hQ
  refine ⟨_, Ta + b, hη, fun x hx => ?_⟩
  rw [dη, dE, dD]
  simp only [Pi.add_apply, Pi.smul_apply, one_smul]
  have sum0 : (f x = 0 ∨ f x = 1) → ∑ i, ((deriv (fun t => f (x.1 * S.ex (S.Y i) t, x.2)) 0 : ℝ) : ℂ) •
      (eps ℂ i ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ ((-1 : ℂ) • Q x + P x) = 0 := fun h =>
    Finset.sum_eq_zero fun i _ => by rw [deriv_ext f0 x h]; simp
  rcases hx with hx | hx
  · have h1 := fo x hx
    have a1 := eP x (hR1.anti _ _ x (by linarith) hx)
    rw [sum0 (Or.inr h1), h1, a1]
    simp
  · have q1 := eQ x (hR2.anti _ _ x (by linarith) hx)
    by_cases hr : R1 Ta x
    · have a1 := eP x hr
      have e := ePQ x hr (hR2.anti _ _ x (by linarith) hx)
      have d0 : (-1 : ℂ) • Q x + P x = 0 := by simp [e]
      rw [d0, a1, q1]
      simp
    · have h0 : f x = 0 := by
        by_contra h
        exact hr (fs x h)
      rw [sum0 (Or.inl h0), h0, q1]
      simp
variable {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T)
theorem mv (CA : Calc) (CU : Cut) (hLG : HasCompactOpenSubgroupBasis Gf) (hKf : IsOpen (Kf : Set Gf)) (hK : L.K ≤ Kf)
    {R1 R2 : ℝ → G × Gf → Prop} (hR1 : InvariantRegionFamily Γ S.K Kf R1) (hR2 : InvariantRegionFamily Γ S.K Kf R2) (s1 s2 s3 : T)
    (K1 : Kill w Γ L R1 (a.op s1)) (K2 : Kill w Γ L R2 (a.op s2)) (K3 : Kill w Γ L (fun T x => R1 T x ∧ R2 T x) (a.op s3)) :
    Kill w Γ L (fun T x => R1 T x ∨ R2 T x) (a.op (s1 * s2 * s3)) := by
  intro β T0 hβ hd
  obtain ⟨η1, T1, f1, e1⟩ := K1 β T0 hβ fun x h => hd x (Or.inl h)
  obtain ⟨η2, T2, f2, e2⟩ := K2 β T0 hβ fun x h => hd x (Or.inr h)
  obtain ⟨hA0, dA0⟩ := form_hecke_and_dExt_comm CA hLG f1 (a.mem s2)
  obtain ⟨hB0, dB0⟩ := form_hecke_and_dExt_comm CA hLG f2 (a.mem s1)
  obtain ⟨b2, b20, hb2⟩ := hecke_congr_bounded_height (δ := δ) hR1 (a.op s2)
  obtain ⟨b1, b10, hb1⟩ := hecke_congr_bounded_height (δ := δ) hR2 (a.op s1)
  have zA : ∀ x, R1 (T1 + b2) x → dExt w (heckeActionForm (a.op s2) η1) x = heckeActionForm (a.op s2) (heckeActionForm (a.op s1) β) x := fun x h => by
    rw [dA0]; exact (hb2 T1 _ _ e1 x h).symm
  have zB : ∀ x, R2 (T2 + b1) x → dExt w (heckeActionForm (a.op s1) η2) x = heckeActionForm (a.op s2) (heckeActionForm (a.op s1) β) x := fun x h => by
    rw [dB0, heckeActionForm_op_comm a s2 s1 hβ]; exact (hb1 T2 _ _ e2 x h).symm
  obtain ⟨hθ, dθ⟩ := form_smul_add_and_dExt_linear CA hLG (-1 : ℂ) hB0 hA0
  obtain ⟨ε, T4, fε, e3⟩ := K3 _ (max (T1 + b2) (T2 + b1)) hθ fun x h => by
    have u := zA x (hR1.anti _ _ x (le_max_left _ _) h.1)
    have v := zB x (hR2.anti _ _ x (le_max_right _ _) h.2)
    rw [dθ]
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [u, v]
    simp
  obtain ⟨hε, ddε⟩ := form_dExt_and_dExt_dExt CA hLG fε
  obtain ⟨hA, dA⟩ := form_hecke_and_dExt_comm CA hLG hA0 (a.mem s3)
  obtain ⟨hB, dB⟩ := form_hecke_and_dExt_comm CA hLG hB0 (a.mem s3)
  obtain ⟨hP, dP⟩ := form_smul_add_and_dExt_linear CA hLG (-1 : ℂ) hε hA
  obtain ⟨b3, b30, hb3⟩ := hecke_congr_bounded_height (δ := δ) hR1 (a.op s3)
  obtain ⟨b4, b40, hb4⟩ := hecke_congr_bounded_height (δ := δ) hR2 (a.op s3)
  have ζe : heckeActionForm (a.op (s1 * s2 * s3)) β = heckeActionForm (a.op s3) (heckeActionForm (a.op s2) (heckeActionForm (a.op s1) β)) := by
    rw [show s1 * s2 * s3 = s3 * (s2 * s1) by ring, heckeActionForm_op_mul a s3 (s2 * s1) hβ, heckeActionForm_op_mul a s2 s1 hβ]
  have l1 : T1 + b2 + b3 ≤ max (max (T1 + b2 + b3) (T2 + b1 + b4)) T4 := le_max_of_le_left (le_max_left _ _)
  have l2 : T2 + b1 + b4 ≤ max (max (T1 + b2 + b3) (T2 + b1 + b4)) T4 := le_max_of_le_left (le_max_right _ _)
  have l3 : T4 ≤ max (max (T1 + b2 + b3) (T2 + b1 + b4)) T4 := le_max_right _ _
  obtain ⟨η, T', hη, e⟩ := glue CA CU hLG hKf hK hR1 hR2 hP hB (ζ := heckeActionForm (a.op (s1 * s2 * s3)) β)
    (max (max (T1 + b2 + b3) (T2 + b1 + b4)) T4) (fun x h => by
      have := hb3 _ _ _ zA x (hR1.anti _ _ x l1 h)
      rw [dP, ddε, dA, ζe]
      simp [this]) (fun x h => by
      rw [dB, ζe]
      exact hb4 _ _ _ zB x (hR2.anti _ _ x l2 h)) (fun x h h' => by
      have := e3 x ⟨hR1.anti _ _ x l3 h, hR2.anti _ _ x l3 h'⟩
      rw [hecke_smul_add] at this
      simp only [Pi.add_apply, Pi.smul_apply] at this ⊢
      rw [← this]
      module)
  exact ⟨η, T', hη, e⟩
end mv
end MayerVietorisForms
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace MayerVietorisBaseCases
open HeckeCutoffForms MayerVietorisForms
section main
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {w : S.CoefficientSystem δ}
  {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf} {Kf : Subgroup Gf}
variable {m : ℕ} (C : Cusps S Γ Kf m)
theorem reg_true : InvariantRegionFamily Γ S.K Kf fun _ _ => True :=
  ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ => Iff.rfl,
    fun _ _ => ⟨0, le_rfl, fun _ _ _ _ _ => trivial⟩⟩
theorem reg_false : InvariantRegionFamily Γ S.K Kf fun _ _ => False :=
  ⟨fun _ _ _ _ h => h, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ => Iff.rfl,
    fun _ _ => ⟨0, le_rfl, fun _ _ _ _ h => h⟩⟩
include w in
theorem reg_all (CU : Cut) (hLG : HasCompactOpenSubgroupBasis Gf) (σ : Finset (Fin m)) : InvariantRegionFamily Γ S.K Kf fun T x => ∀ j ∈ σ, IsHighInCusp C j T x := by
  have cu := CU G A ι κ Gf δ S w hLG Γ Kf
  induction σ using Finset.induction_on with
  | empty => simpa using reg_true
  | insert j s _ ih =>
    have := (cu.2.1 _ _ ((cu.2.2 m C).1 j) ih).1
    simpa only [Finset.forall_mem_insert] using this
include w in
theorem reg_ex (CU : Cut) (hLG : HasCompactOpenSubgroupBasis Gf) (s : Finset (Fin m)) : InvariantRegionFamily Γ S.K Kf fun T x => ∃ j ∈ s, IsHighInCusp C j T x := by
  have cu := CU G A ι κ Gf δ S w hLG Γ Kf
  induction s using Finset.induction_on with
  | empty => simpa using reg_false
  | insert j s _ ih =>
    have := (cu.2.1 _ _ ((cu.2.2 m C).1 j) ih).2
    simpa only [Finset.exists_mem_insert] using this
variable {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T)
theorem kill_fin (CA : Calc) (CU : Cut) (hLG : HasCompactOpenSubgroupBasis Gf) (hKf : IsOpen (Kf : Set Gf)) (hK : L.K ≤ Kf) (t : T)
    (hk : ∀ σ : Finset (Fin m), σ.Nonempty → Kill w Γ L (fun T x => ∀ j ∈ σ, IsHighInCusp C j T x) (a.op t)) (s : Finset (Fin m)) :
    ∃ N : ℕ, ∀ σ : Finset (Fin m), Kill w Γ L (fun T x => (∀ j ∈ σ, IsHighInCusp C j T x) ∧ ∃ j ∈ s, IsHighInCusp C j T x) (a.op (t ^ N)) := by
  have cu := CU G A ι κ Gf δ S w hLG Γ Kf
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun σ => ?_⟩
    intro β T hβ _
    exact ⟨_, 0, (form_smul_add_and_dExt_linear CA hLG (-1 : ℂ) hβ hβ).1, fun x h => by simp at h⟩
  | insert j s _ ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨1 + N + N, fun σ => ?_⟩
    have r1 := reg_all (w := w) C CU hLG (insert j σ)
    have r2 := (cu.2.1 _ _ (reg_all (w := w) C CU hLG σ) (reg_ex (w := w) C CU hLG s)).1
    have k3 : Kill w Γ L (fun T x => (∀ i ∈ insert j σ, IsHighInCusp C i T x) ∧ ((∀ i ∈ σ, IsHighInCusp C i T x) ∧ ∃ i ∈ s, IsHighInCusp C i T x))
        (a.op (t ^ N)) := by
      have e : (fun T x => (∀ i ∈ insert j σ, IsHighInCusp C i T x) ∧ ((∀ i ∈ σ, IsHighInCusp C i T x) ∧ ∃ i ∈ s, IsHighInCusp C i T x)) =
          fun T x => (∀ i ∈ insert j σ, IsHighInCusp C i T x) ∧ ∃ i ∈ s, IsHighInCusp C i T x := by
        funext T x
        simp only [Finset.forall_mem_insert, eq_iff_iff]
        tauto
      rw [e]; exact hN _
    have := mv a CA CU hLG hKf hK r1 r2 t (t ^ N) (t ^ N) (hk _ (Finset.insert_nonempty _ _)) (hN σ) k3
    have e : (fun T x => (∀ i ∈ σ, IsHighInCusp C i T x) ∧ ∃ i ∈ insert j s, IsHighInCusp C i T x) =
        fun T x => (∀ i ∈ insert j σ, IsHighInCusp C i T x) ∨ ((∀ i ∈ σ, IsHighInCusp C i T x) ∧ ∃ i ∈ s, IsHighInCusp C i T x) := by
      funext T x
      simp only [Finset.forall_mem_insert, Finset.exists_mem_insert, eq_iff_iff]
      tauto
    rw [e, show t ^ (1 + N + N) = t * t ^ N * t ^ N by ring]
    exact this
theorem transl_deg (t : MonoidAlgebra ℂ Gf) {N : Type} {f : Gf → N → ℂ} {p : N} (h : ∀ y, f y p = 0) (y : Gf) :
    ArithmeticGroupCohomology.transl _ t f y p = 0 := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single u z => simp [ArithmeticGroupCohomology.transl_single, h]
theorem degree_hecke {c : Frm G Gf ι δ} {k} (h : HasFormDegree k c) (t) : HasFormDegree k (heckeActionForm t c) := fun x p hp =>
  transl_deg t (fun y => h _ _ hp) x.2
theorem kron_empty (i : ι) (M : Matrix δ δ ℂ) (v : Finset ι × δ → ℂ) (b : δ) :
    ((eps ℂ i ⊗ₖ M) *ᵥ v) (∅, b) = 0 := by
  refine Finset.sum_eq_zero fun q _ => ?_
  have : eps ℂ i ∅ q.1 = 0 := by
    by_contra h
    have := UnitaryBaseChange.eps_deg i _ _ h
    simp at this
  simp [this]
theorem d_empty (c : Frm G Gf ι δ) (x) (p : Finset ι × δ) (hp : p.1.card = 0) : dExt w c x p = 0 := by
  obtain ⟨P, b⟩ := p
  obtain rfl : P = ∅ := Finset.card_eq_zero.1 hp
  simp only [dExt, Finset.sum_apply, Pi.add_apply, kron_empty, add_zero, Finset.sum_const_zero]
end main
end MayerVietorisBaseCases
open MayerVietorisBaseCases MayerVietorisForms HeckeCutoffForms in
theorem mayerVietorisGermVanishing_holds : MayerVietorisGermVanishing := by
  intro CA CU G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w hLG Γ L Kf m C T _ _ a t hK hL hk
  have hKf : IsOpen (Kf : Set Gf) := by
    obtain ⟨_, J, oJ, _, hJ, _⟩ := hL
    exact Subgroup.isOpen_mono (hJ.trans hK) oJ
  obtain ⟨N, hN⟩ := kill_fin C a CA CU hLG hKf hK t hk Finset.univ
  refine ⟨N, fun β k hβ hd hc => ?_⟩
  have cu := (CU G A ι κ Gf δ S w hLG Γ Kf).2.2 m C
  have cd := (CA G A ι κ Gf δ S w hLG Γ L).2.1 β hβ
  obtain ⟨T0, hT0⟩ := (cu.2.2 _ (cd.1.1.inv)).1 hc
  obtain ⟨η, T', hη, e⟩ := hN ∅ β T0 hβ fun x h => by
    obtain ⟨j, _, hj⟩ := h.2
    exact hT0 j x hj
  have ht := form_hecke_and_dExt_comm (w := w) CA hLG hβ (a.mem (t ^ N))
  have e' : ∀ j x, IsHighInCusp C j T' x → heckeActionForm (a.op (t ^ N)) β x = dExt w η x := fun j x h =>
    e x ⟨by simp, j, Finset.mem_univ _, h⟩
  have hdg := degree_hecke hd (a.op (t ^ N))
  have fin : ∀ η' : Frm G Gf ι δ, Form w Γ L η' → (∀ j x, IsHighInCusp C j T' x → heckeActionForm (a.op (t ^ N)) β x = dExt w η' x) →
      HasCompactSupportModLattice Γ (heckeActionForm (a.op (t ^ N)) β - dExt w η') := fun η' h1 h2 => by
    have h3 := (form_dExt_and_dExt_dExt CA hLG h1).1
    refine (cu.2.2 _ fun γ hγ x => ?_).2 ⟨T', fun j x hx => ?_⟩
    · simp only [Pi.sub_apply, ht.1.1.inv γ hγ, h3.1.inv γ hγ]
    · simp only [Pi.sub_apply, h2 j x hx, sub_self]
  obtain ⟨z0, dz⟩ := form_smul_add_and_dExt_linear CA hLG (-1 : ℂ) hβ hβ
  have z1 : (-1 : ℂ) • β + β = 0 := by simp
  rw [z1] at z0 dz
  have dz0 : dExt w (0 : Frm G Gf ι δ) = 0 := by rw [dz]; simp
  rcases k with _ | k
  · refine ⟨0, z0, fun _ _ _ => rfl, fun _ => rfl, fin 0 z0 fun j x hx => ?_⟩
    rw [dz0]
    funext p
    by_cases hp : p.1.card = 0
    · rw [e' j x hx]; exact d_empty _ _ _ hp
    · exact hdg _ _ hp
  · have cη := ((CA G A ι κ Gf δ S w hLG Γ L).2.1 η hη).2.2.2.2.2.2.1 k
    refine ⟨degreePart₂ k η, cη.1, fun x p h => ?_, fun h => by simp at h, fin _ cη.1 fun j x hx => ?_⟩
    · have h' : p.1.card ≠ k := by simpa using h
      simp [degreePart₂, h']
    · rw [cη.2.1]
      funext p
      by_cases hp : p.1.card = k + 1
      · simp [degreePart₂, hp, e' j x hx]
      · simp only [degreePart₂, hp, if_false]; exact hdg _ _ hp
end AutomorphicCohomology
end
end
