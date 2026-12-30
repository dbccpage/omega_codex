import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.ConjugateStar
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.ContinuousRepresentatives
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Duality
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.HarmonicModules
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
open LocallySymmetricDeRham.ConjugateHodgeStar (StD complexify_mul₅ eps_complex_eq_complexify eps_transpose_eq_cpx dl dualLevel_dualLevel openLev_dl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ConjugateStarOnVectors
section st
variable {ι δ : Type} [Fintype ι] [LinearOrder ι] [Fintype δ] [DecidableEq δ] {st : Matrix (Finset ι) (Finset ι) ℝ} {s : ℝ}
def cj (v : Finset ι × δ → ℂ) : Finset ι × δ → ℂ := fun p => conj (v p)
variable (δ) in
def Tm (st : Matrix (Finset ι) (Finset ι) ℝ) : Matrix (Finset ι × δ) (Finset ι × δ) ℂ := complexify₂ st ⊗ₖ (1 : Matrix δ δ ℂ)
theorem cj_mulVec₂ {J : Type} (M : Matrix (Finset ι × δ) (Finset ι × δ) ℂ) (v : Finset ι × δ → ℂ) :
    cj (M *ᵥ v) = M.map (starRingEnd ℂ) *ᵥ cj v := by
  ext p; simp [cj, Matrix.mulVec, dotProduct, map_sum]
theorem conjVector_conjVector (v : Finset ι × δ → ℂ) : cj (cj v) = v := by ext P; simp [cj]
theorem cpx_map_conj (M : Matrix (Finset ι) (Finset ι) ℝ) : (complexify₂ M).map (starRingEnd ℂ) = complexify₂ M := by
  ext P Q; simp [complexify₂]
theorem kron_conj (M : Matrix (Finset ι) (Finset ι) ℝ) (B : Matrix δ δ ℂ) :
    (complexify₂ M ⊗ₖ B).map (starRingEnd ℂ) = complexify₂ M ⊗ₖ B.map (starRingEnd ℂ) := by
  ext p q; simp [complexify₂, Matrix.kroneckerMap_apply]
theorem one_conj : (1 : Matrix δ δ ℂ).map (starRingEnd ℂ) = 1 := by
  ext a b; by_cases h : a = b <;> simp [h, Matrix.one_apply]
def conjStarLinear (st : Matrix (Finset ι) (Finset ι) ℝ) : (Finset ι × δ → ℂ) →L[ℝ] (Finset ι × δ → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => Tm δ st *ᵥ cj v
      map_add' := fun a b => by
        have : cj (a + b) = cj a + cj b := by ext P; simp [cj]
        rw [this, Matrix.mulVec_add]
      map_smul' := fun r a => by
        have : cj (r • a) = (r : ℂ) • cj a := by ext P; simp [cj]
        rw [this, Matrix.mulVec_smul]
        ext P; simp }
theorem jL_apply₃ (st : Matrix (Finset ι) (Finset ι) ℝ) (v : Finset ι × δ → ℂ) : conjStarLinear st v = Tm δ st *ᵥ cj v := rfl
theorem complexify_smul₃ (r : ℝ) (M : Matrix (Finset ι) (Finset ι) ℝ) : complexify₂ (r • M) = (r : ℂ) • complexify₂ M := by
  ext P Q; simp [complexify₂]
theorem mv_T {E E' : Matrix (Finset ι) (Finset ι) ℝ} (ss : s * s = 1) (h : st * E = s • (E' * st)) (B : Matrix δ δ ℂ)
    (v : Finset ι × δ → ℂ) : (complexify₂ E' ⊗ₖ B) *ᵥ (Tm δ st *ᵥ v) = (s : ℂ) • (Tm δ st *ᵥ ((complexify₂ E ⊗ₖ B) *ᵥ v)) := by
  have ss' : (s : ℂ) * (s : ℂ) = 1 := by exact_mod_cast ss
  have e1 : (complexify₂ E' ⊗ₖ B) * Tm δ st = (complexify₂ E' * complexify₂ st) ⊗ₖ B := by
    rw [Tm, ← Matrix.mul_kronecker_mul, mul_one]
  have e2 : Tm δ st * (complexify₂ E ⊗ₖ B) = (s : ℂ) • ((complexify₂ E' * complexify₂ st) ⊗ₖ B) := by
    rw [Tm, ← Matrix.mul_kronecker_mul, one_mul, ← complexify_mul₅, h, complexify_smul₃, complexify_mul₅, Matrix.smul_kronecker]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e1, e2, Matrix.smul_mulVec, smul_smul, ss', one_smul]
theorem mv_j {E E' : Matrix (Finset ι) (Finset ι) ℝ} (ss : s * s = 1) (h : st * E = s • (E' * st)) (B : Matrix δ δ ℂ)
    (v : Finset ι × δ → ℂ) : (complexify₂ E' ⊗ₖ B.map (starRingEnd ℂ)) *ᵥ conjStarLinear st v = (s : ℂ) • conjStarLinear st ((complexify₂ E ⊗ₖ B) *ᵥ v) := by
  rw [jL_apply₃, jL_apply₃, mv_T ss h, cj_mulVec₂ (J := Unit), kron_conj]
theorem kron_neg (M : Matrix (Finset ι) (Finset ι) ℂ) (B : Matrix δ δ ℂ) : M ⊗ₖ (-B) = -(M ⊗ₖ B) := by
  ext p q; simp [Matrix.kroneckerMap_apply]
theorem Tm_transpose₂ : (Tm δ st)ᵀ = Tm δ stᵀ := by
  ext p q; simp [Tm, complexify₂, Matrix.kroneckerMap_apply, Matrix.one_apply, eq_comm]
theorem jL_transpose_jL (ho : stᵀ * st = 1) (v : Finset ι × δ → ℂ) : conjStarLinear stᵀ (conjStarLinear st v) = v := by
  have e : Tm δ stᵀ * Tm δ st = 1 := by
    rw [Tm, Tm, ← Matrix.mul_kronecker_mul, mul_one]
    have : complexify₂ stᵀ * complexify₂ st = 1 := by rw [← complexify_mul₅, ho]; ext P Q; by_cases h : P = Q <;> simp [complexify₂, h, Matrix.one_apply]
    rw [this]; simp
  have e2 : (Tm δ st).map (starRingEnd ℂ) = Tm δ st := by rw [Tm, kron_conj, one_conj]
  rw [jL_apply₃, jL_apply₃, cj_mulVec₂ (J := Unit), conjVector_conjVector, e2, Matrix.mulVec_mulVec, e, Matrix.one_mulVec]
def pair (v w : Finset ι × δ → ℂ) : ℂ := ∑ P, v P * conj (w P)
theorem pair_conjStarLinear (st : Matrix (Finset ι) (Finset ι) ℝ) (v w : Finset ι × δ → ℂ) :
    pair (conjStarLinear st v) w = conj (pair v (conjStarLinear stᵀ w)) := by
  simp only [pair, jL_apply₃, map_sum, map_mul, Complex.conj_conj, ← Tm_transpose₂, Matrix.mulVec, dotProduct, cj, Finset.sum_mul, Finset.mul_sum,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring
theorem jL_apply_eq_zero_of_card_ne (h : StD st s) {k : ℕ} {v : Finset ι × δ → ℂ}
    (hv : ∀ p : Finset ι × δ, p.1.card ≠ k → v p = 0) (p : Finset ι × δ) (hP : p.1.card ≠ Fintype.card ι - k) : conjStarLinear st v p = 0 := by
  rw [jL_apply₃]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases e : st p.1 q.1 = 0
  · simp [Tm, complexify₂, Matrix.kroneckerMap_apply, e]
  · have : q.1.card ≠ k := fun z => hP (by rw [h.supp _ _ e, Finset.card_compl, z])
    simp [cj, hv q this]
theorem jL_eq_degree_part (hst : StD st s) {k : ℕ} (hk : k ≤ Fintype.card ι) (v : Finset ι × δ → ℂ) {p : Finset ι × δ}
    (hP : p.1.card = Fintype.card ι - k) : conjStarLinear st v p = conjStarLinear st (fun q => if q.1.card = k then v q else 0) p := by
  simp only [jL_apply₃, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases e : st p.1 q.1 = 0
  · simp [Tm, complexify₂, Matrix.kroneckerMap_apply, e]
  · have z : q.1.card = k := by
      have h1 := hst.supp _ _ e
      rw [h1, Finset.card_compl] at hP
      have := Finset.card_le_univ q.1
      omega
    simp [cj, z]
end st
end ConjugateStarOnVectors
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
open LocallySymmetricDeRham.ConjugateHodgeStar (StD complexify_mul₅ eps_complex_eq_complexify eps_transpose_eq_cpx dl dualLevel_dualLevel openLev_dl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ConjugateStarInnerProduct
open ConjugateStarOnVectors
section forms
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {w w' : S.CoefficientSystem δ}
  {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf} {st : Matrix (Finset ι) (Finset ι) ℝ} {s : ℝ}
theorem dual_symm (hD : IsDual w w') : IsDual w' w :=
  ⟨fun x => by rw [hD.1 x⁻¹]; simp, fun Z => by rw [hD.2 Z]; simp⟩
theorem W_conj (hD : IsDual w w') {k : G} (hk : k ∈ S.K) : w'.W k = (w.W k).map (starRingEnd ℂ) := by
  have h1 : w.W k * w.W k⁻¹ = 1 := by rw [← map_mul]; simp
  have h2 := w.unit k hk
  have h3 : w.W k⁻¹ = (w.W k)ᴴ := by
    calc w.W k⁻¹ = ((w.W k)ᴴ * w.W k) * w.W k⁻¹ := by rw [h2, one_mul]
      _ = (w.W k)ᴴ := by rw [mul_assoc, h1, mul_one]
  rw [hD.1 k, h3]
  ext a b; simp [Matrix.conjTranspose_apply]
theorem dW_map_conj_of_isDual (hD : IsDual w w') (i : ι) : (w.dW (S.Y i)).map (starRingEnd ℂ) = -(w'.dW (S.Y i)) := by
  rw [hD.2]
  ext a b
  have := congrFun (congrFun (w.herm i) b) a
  simp only [Matrix.conjTranspose_apply] at this
  simpa using this
def J (st : Matrix (Finset ι) (Finset ι) ℝ) (c : Frm G Gf ι δ) : Frm G Gf ι δ := fun x => conjStarLinear st (c x)
theorem isEquivariantForm_J (hD : IsDual w w') (h : StD st s) (hL : ∀ u, ‖(L.χ u : ℂ)‖ = 1) {c : Frm G Gf ι δ} (hc : IsEquivariantForm w Γ L c) :
    IsEquivariantForm w' Γ (dl L) (J st c) where
  eqK := fun k hk x => by
    have l := h.lam _ (S.adjointP_orthogonal k hk) (S.det_adp_eq_one hk)
    have := mv_j (s := 1) (by norm_num) (st := st) (E := Lam (S.adp k)) (E' := Lam (S.adp k)) (by rw [l, one_smul]) (w.W k)
      (c (x.1 * k, x.2))
    rw [← W_conj hD hk] at this
    simp only [J]
    rw [this, hc.eqK k hk x]
    simp
  inv := fun γ hγ x => by simp only [J, hc.inv γ hγ x]
  lev := fun u x => by
    have e : conj ((L.χ u : ℂˣ) : ℂ) = (((L.χ u)⁻¹ : ℂˣ) : ℂ) := by
      rw [Units.val_inv_eq_inv_val, Complex.inv_eq_conj (hL u)]
    have : cj (c (x.1, x.2 * u)) = (((L.χ u)⁻¹ : ℂˣ) : ℂ) • cj (c x) := by
      rw [hc.lev u x]; ext P; simp [cj, e]
    show Tm δ st *ᵥ cj (c (x.1, x.2 * u)) = (((L.χ u)⁻¹ : ℂˣ) : ℂ) • (Tm δ st *ᵥ cj (c x))
    rw [this, Matrix.mulVec_smul]
theorem isSmoothForm_J {c : Frm G Gf ι δ} (hc : IsSmoothForm S c) : IsSmoothForm S (J st c) := fun y =>
  (hc y).comp (conjStarLinear (δ := δ) st).contDiff
theorem J_form (hD : IsDual w w') (h : StD st s) (hL : ∀ u, ‖(L.χ u : ℂ)‖ = 1) {c : Frm G Gf ι δ} (hc : Form w Γ L c) :
    Form w' Γ (dl L) (J st c) := ⟨isEquivariantForm_J hD h hL hc.1, isSmoothForm_J hc.2⟩
theorem rightDerivative_J {c : Frm G Gf ι δ} (hc : IsSmoothForm S c) (Z x) : rightDerivative S Z (J st c) x = conjStarLinear st (rightDerivative S Z c x) :=
  ((conjStarLinear st).hasFDerivAt.comp_hasDerivAt _ ((hc x.2).hR Z x.1)).deriv
theorem J_ext (hD : IsDual w w') (h : StD st s) {c : Frm G Gf ι δ} (hc : IsSmoothForm S c) (x) :
    dExt w' (J st c) x = (-(s : ℂ)) • conjStarLinear st (dCod w c x) := by
  simp only [dExt, dCod, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rightDerivative_J hc]
  have t1 := mv_j (δ := δ) h.ss (h.e2 i) 1 (rightDerivative S (S.Y i) c x)
  have t2 := mv_j (δ := δ) h.ss (h.e2 i) (w.dW (S.Y i)) (c x)
  rw [one_conj] at t1
  rw [dW_map_conj_of_isDual hD, kron_neg, Matrix.neg_mulVec] at t2
  have e : (eps ℂ i ⊗ₖ w'.dW (S.Y i)) *ᵥ J st c x = -((s : ℂ) • conjStarLinear st ((complexify₂ (eps ℝ i)ᵀ ⊗ₖ w.dW (S.Y i)) *ᵥ c x)) := by
    rw [← t2, neg_neg, eps_complex_eq_complexify]; rfl
  rw [e, eps_transpose_eq_cpx, eps_complex_eq_complexify, t1, map_add, map_neg]
  module
theorem J_cod (hD : IsDual w w') (h : StD st s) {c : Frm G Gf ι δ} (hc : IsSmoothForm S c) (x) :
    dCod w' (J st c) x = (-(s : ℂ)) • conjStarLinear st (dExt w c x) := by
  simp only [dExt, dCod, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rightDerivative_J hc]
  have t1 := mv_j (δ := δ) h.ss (h.e1 i) 1 (rightDerivative S (S.Y i) c x)
  have t2 := mv_j (δ := δ) h.ss (h.e1 i) (w.dW (S.Y i)) (c x)
  rw [one_conj] at t1
  rw [dW_map_conj_of_isDual hD, kron_neg, Matrix.neg_mulVec] at t2
  have e : ((eps ℂ i)ᵀ ⊗ₖ w'.dW (S.Y i)) *ᵥ J st c x = -((s : ℂ) • conjStarLinear st ((complexify₂ (eps ℝ i) ⊗ₖ w.dW (S.Y i)) *ᵥ c x)) := by
    rw [← t2, neg_neg, eps_transpose_eq_cpx]; rfl
  rw [e, eps_transpose_eq_cpx, t1, eps_complex_eq_complexify, map_add]
  module
theorem J_closed (hD : IsDual w w') (h : StD st s) {c : Frm G Gf ι δ} (hc : IsSmoothForm S c) (e : dCod w c = 0) : dExt w' (J st c) = 0 := by
  funext x; rw [J_ext hD h hc, e]; simp
theorem J_coclosed (hD : IsDual w w') (h : StD st s) {c : Frm G Gf ι δ} (hc : IsSmoothForm S c) (e : dExt w c = 0) : dCod w' (J st c) = 0 := by
  funext x; rw [J_cod hD h hc, e]; simp
theorem J_phiModuleDegree (h : StD st s) {k : ℕ} {c : Frm G Gf ι δ} (hc : HasFormDegree k c) : HasFormDegree (Fintype.card ι - k) (J st c) :=
  fun x p hp => jL_apply_eq_zero_of_card_ne h (fun q hq => hc x q hq) p hp
theorem J_cpt {c : Frm G Gf ι δ} (hc : HasCompactSupportModLattice Γ c) : HasCompactSupportModLattice Γ (J st c) := by
  obtain ⟨Q, q, e⟩ := hc
  exact ⟨Q, q, fun x hx => e x fun z => hx (by simp [J, z])⟩
theorem J_bdd {c : Frm G Gf ι δ} (hc : IsBoundedForm c) : IsBoundedForm (J st c) := by
  obtain ⟨C, e⟩ := hc
  exact ⟨‖conjStarLinear (δ := δ) st‖ * C, fun x => ((conjStarLinear st).le_opNorm _).trans (mul_le_mul_of_nonneg_left (e x) (norm_nonneg _))⟩
theorem J_tr (h : StD st s) (c : Frm G Gf ι δ) : J stᵀ (J st c) = c := by
  funext x; exact jL_transpose_jL h.orth _
theorem formInnerProduct_J_left (g : Glob G Gf) (a b : Frm G Gf ι δ) : formInnerProduct g (J st a) b = conj (formInnerProduct g a (J stᵀ b)) := by
  simp only [formInnerProduct]
  rw [← integral_conj]
  exact integral_congr_ae (.of_forall fun x => pair_conjStarLinear st (a (g.e x)) (b (g.e x)))
end forms
end ConjugateStarInnerProduct
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
open LocallySymmetricDeRham.ConjugateHodgeStar (StD complexify_mul₅ eps_complex_eq_complexify eps_transpose_eq_cpx dl dualLevel_dualLevel openLev_dl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CompactSupportRepresentative
open ConjugateStarOnVectors ConjugateStarInnerProduct
section core
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {w w' : S.CoefficientSystem δ}
  {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf} {st : Matrix (Finset ι) (Finset ι) ℝ} {s : ℝ}
variable {g : Glob G Gf}
theorem cont_form (CA : Calc) (hLG : HasCompactOpenSubgroupBasis Gf) (ol : OpenLev L) {c : Frm G Gf ι δ} (hc : Form w Γ L c) : Continuous c :=
  (CA G A ι κ Gf δ S w hLG Γ L).2.2.1 ol c ⟨hc.1, fun y => (hc.2 y).cont⟩
def HasBoundedPairing (g : Glob G Gf) (a b : Frm G Gf ι δ) : Prop := Continuous a ∧ Continuous b ∧ ∃ C, ∀ x, ‖pair (a x) (b x)‖ ≤ C
theorem pi2_int {a b : Frm G Gf ι δ} (h : HasBoundedPairing g a b) :
    Integrable (fun x => ∑ P, a (g.e x) P * conj (b (g.e x) P)) (g.μ.restrict g.D) := by
  obtain ⟨ca, cb, C, hC⟩ := h
  have : IsFiniteMeasure (g.μ.restrict g.D) := ⟨by simpa using g.vol⟩
  refine Integrable.of_bound (Continuous.aestronglyMeasurable ?_) C (.of_forall fun x => hC _)
  refine continuous_finsetSum _ fun P _ => ?_
  exact (((continuous_apply P).comp ca).comp g.e.continuous).mul
    (Complex.continuous_conj.comp (((continuous_apply P).comp cb).comp g.e.continuous))
theorem formInnerProduct_smul_add_left_of_hasBoundedPairing {a a' b : Frm G Gf ι δ} (s : ℂ) (h : HasBoundedPairing g a b) (h' : HasBoundedPairing g a' b) :
    formInnerProduct g (s • a + a') b = s * formInnerProduct g a b + formInnerProduct g a' b := by
  simp only [formInnerProduct]
  rw [← integral_const_mul, ← integral_add ((pi2_int h).const_mul s) (pi2_int h')]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
theorem formInnerProduct_conj_symm₂ (a b : Frm G Gf ι δ) : formInnerProduct g b a = conj (formInnerProduct g a b) := by
  simp only [formInnerProduct]
  rw [← integral_conj]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [map_sum, map_mul, Complex.conj_conj]
  exact Finset.sum_congr rfl fun P _ => mul_comm _ _
theorem pi2_of_bdd {a b : Frm G Gf ι δ} (ca : Continuous a) (cb : Continuous b) (ba : IsBoundedForm a) (bb : IsBoundedForm b) : HasBoundedPairing g a b := by
  obtain ⟨A, hA⟩ := ba
  obtain ⟨B, hB⟩ := bb
  refine ⟨ca, cb, ∑ _P : Finset ι × δ, A * B, fun x => (norm_sum_le _ _).trans (Finset.sum_le_sum fun P _ => ?_)⟩
  rw [norm_mul, RCLike.norm_conj]
  have h1 := (norm_le_pi_norm (a x) P).trans (hA x)
  have h2 := (norm_le_pi_norm (b x) P).trans (hB x)
  exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
theorem formInnerProduct_zero_right (β : Frm G Gf ι δ) : formInnerProduct g β 0 = 0 := by simp [formInnerProduct]
theorem sq_of_bdd {c : Frm G Gf ι δ} (cc : Continuous c) (b : IsBoundedForm c) : SqI g c := by
  obtain ⟨B, hB⟩ := b
  have : IsFiniteMeasure (g.μ.restrict g.D) := ⟨by simpa using g.vol⟩
  exact MemLp.of_bound (cc.comp g.e.continuous).aestronglyMeasurable B (.of_forall fun x => hB _)
theorem J_dec {Kf : Subgroup Gf} {m : ℕ} (C : Cusps S Γ Kf m) {c : Frm G Gf ι δ} (hc : Dec C c) : Dec C (J st c) := fun N hN => by
  obtain ⟨B, e⟩ := hc N hN
  refine ⟨‖conjStarLinear (δ := δ) st‖ * B, fun x => ⟨((conjStarLinear (δ := δ) st).le_opNorm _).trans (mul_le_mul_of_nonneg_left (e x).1 (norm_nonneg _)), fun j => ?_⟩⟩
  refine ((conjStarLinear (δ := δ) st).le_opNorm _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((e x).2 j) (norm_nonneg _)
theorem repr_J (st : Matrix (Finset ι) (Finset ι) ℝ) {c : Frm G Gf ι δ} (r : ∀ q, ∃ v, Repr g v fun x => c x q) (p : Finset ι × δ) :
    ∃ v, Repr g v fun x => J st c x p := by
  choose v hv using r
  choose φ e q using hv
  refine ⟨LocallySymmetricDeRham.ConjugateHodgeStar.continuousL2ToHilbert g (∑ Q, (Tm δ st p Q) • LocallySymmetricDeRham.ConjugateHodgeStar.cjC (φ Q)), _, rfl, fun x => ?_⟩
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, J, jL_apply₃, LocallySymmetricDeRham.ConjugateHodgeStar.cjC,
    q, Matrix.mulVec, dotProduct, cj]
theorem comp_rep (CA : Calc) (FL : GeodesicAction) (SM : AutomorphicCohomology.SmoothingProperties) (CU : Cut) (DE : DecayingFormReduction) (hLG : HasCompactOpenSubgroupBasis Gf) [IsTwoSidedHaarMeasure g.μG] {Φ} (hΦ : EulerPoincareKernel S g.μG Φ)
    {Kf : Subgroup Gf} {m : ℕ} (C : Cusps S (latticeImage g) Kf m) (ol : OpenLev L) (hK : L.K ≤ Kf) {F : Frm G Gf ι δ}
    (hf : Form w (latticeImage g) L F) {k : ℕ} (hd : HasFormDegree k F) (hdec : Dec C F) (bF : IsBoundedForm F) (bd : ∀ Z, IsBoundedForm (rightDerivative S Z F))
    (cl : dExt w F = 0) (co : dCod w F = 0) (fix : formSmoothing w g.μG Φ F = F) :
    ∃ β₀, Form w (latticeImage g) L β₀ ∧ HasFormDegree k β₀ ∧ HasCompactSupportModLattice (latticeImage g) β₀ ∧ dExt w β₀ = 0 ∧ formInnerProduct g β₀ F = formInnerProduct g F F ∧
      IsExactForm w (latticeImage g) L (F - β₀) := by
  obtain ⟨T', hT'⟩ := DE CA FL SM CU G A ι κ Gf δ S w hLG g.μG Φ hΦ (latticeImage g) L Kf m C hK ol 0
  obtain ⟨β₀, γ, fb, db, vb, fγ, bγ, eq⟩ := hT' F k hf hd hdec fun j x _ => by rw [cl]; rfl
  rw [Function.iterate_fixed fix m] at eq
  have s0 := SM G A ι κ Gf δ S w hLG g.μG
  have s1 := s0.1 Φ hΦ (latticeImage g) L
  have hf' := (s1.1 γ fγ).1
  have c0 := CA G A ι κ Gf δ S w hLG (latticeImage g) L
  have c1 := c0.2.1 _ hf'
  have e1 : β₀ = (-1 : ℂ) • dExt w (formSmoothing w g.μG Φ γ) + F := by rw [eq]; simp [sub_eq_add_neg, add_comm]
  have l := c0.1 _ _ (-1) c1.1 hf
  have bd' : IsBoundedForm (dExt w (formSmoothing w g.μG Φ γ)) := by
    obtain ⟨Q, Cn, _, hb⟩ := s1.2
    obtain ⟨B, hB⟩ := bγ
    exact ⟨Cn * B, fun x => (hb γ fγ.2 x B fun q _ => hB _).2⟩
  have cu := ((CU G A ι κ Gf δ S w hLG (latticeImage g) Kf).2.2 m C).2.2 β₀ fb.1.inv
  refine ⟨β₀, fb, db, cu.2 ⟨T', vb⟩, ?_, ?_, formSmoothing w g.μG Φ γ, hf', ?_⟩
  · rw [e1, l.2.1, c1.2.2.1, cl]; simp
  · have ct := cont_form CA hLG ol hf
    have cd := cont_form CA hLG ol c1.1
    rw [e1, formInnerProduct_smul_add_left_of_hasBoundedPairing (-1) (pi2_of_bdd cd ct bd' bF) (pi2_of_bdd ct ct bF bF),
      (s0.2.1 Φ hΦ g L rfl ol γ F fγ bγ hf bF bd co)]
    simp
  · rw [eq]; simp
theorem piece (CA : Calc) (FL : GeodesicAction) (SM : AutomorphicCohomology.SmoothingProperties) (CU : Cut) (DE : DecayingFormReduction) (hLG : HasCompactOpenSubgroupBasis Gf) [IsTwoSidedHaarMeasure g.μG] (hD : IsDual w w')
    (hst : StD st s) {Φ} (hΦ : EulerPoincareKernel S g.μG Φ) {Kf : Subgroup Gf} {m : ℕ} (C : Cusps S (latticeImage g) Kf m) (ol : OpenLev L) (hK : L.K ≤ Kf)
    {F : Frm G Gf ι δ} {k : ℕ} (hk : k ≤ Fintype.card ι) (hE : IsExactForm w (latticeImage g) L F) (fφ : Form w (latticeImage g) L (degreePart₂ k F))
    (bφ : IsBoundedForm (degreePart₂ k F)) (bd : ∀ Z, IsBoundedForm (rightDerivative S Z (degreePart₂ k F))) (cl : dExt w (degreePart₂ k F) = 0) (co : dCod w (degreePart₂ k F) = 0)
    (hdec : Dec C (degreePart₂ k F)) (fix : formSmoothing w' g.μG Φ (J st (degreePart₂ k F)) = J st (degreePart₂ k F)) : degreePart₂ k F = 0 := by
  have ol' := openLev_dl ol
  have f' := J_form (Γ := latticeImage g) hD hst ol.1 fφ
  have dk : HasFormDegree k (degreePart₂ k F) := fun x p hp => by simp [degreePart₂, hp]
  have e' : ∀ Z, rightDerivative S Z (J st (degreePart₂ k F)) = J st (rightDerivative S Z (degreePart₂ k F)) := fun Z => funext (rightDerivative_J fφ.2 Z)
  obtain ⟨β₀, fb, db, cb, clb, ip, -⟩ := comp_rep (w := w') (L := dl L) CA FL SM CU DE hLG hΦ C ol' hK f' (J_phiModuleDegree hst dk) (J_dec C hdec)
    (J_bdd bφ) (fun Z => by rw [e']; exact J_bdd (bd Z)) (J_closed hD hst fφ.2 co) (J_coclosed hD hst fφ.2 cl) fix
  have fφ' : Form w (latticeImage g) L (J stᵀ β₀) := by
    have := J_form (dual_symm hD) hst.tr ol'.1 fb
    rwa [dualLevel_dualLevel] at this
  have z1 : formInnerProduct g F (J stᵀ β₀) = 0 := by
    obtain ⟨β, fβ, dβ⟩ := hE
    have := ((CA G A ι κ Gf δ S w hLG (latticeImage g) L).2.2.2.2 g rfl ol).1 β _ fβ fφ' (Or.inr (J_cpt cb))
    rw [dβ] at this
    rw [this, J_coclosed (dual_symm hD) hst.tr fb.2 clb, formInnerProduct_zero_right]
  have z2 : formInnerProduct g (J st F) β₀ = 0 := by rw [formInnerProduct_J_left, z1, map_zero]
  have z3 : formInnerProduct g (J st F) β₀ = formInnerProduct g (J st (degreePart₂ k F)) β₀ := by
    simp only [formInnerProduct]
    refine integral_congr_ae (.of_forall fun z => Finset.sum_congr rfl fun q _ => ?_)
    by_cases hq : q.1.card = Fintype.card ι - k
    · have := jL_eq_degree_part hst hk (F (g.e z)) hq
      simp only [J]
      rw [this]
      rfl
    · simp [db _ q hq]
  have z4 : formInnerProduct g (J st (degreePart₂ k F)) (J st (degreePart₂ k F)) = 0 := by
    rw [z3, formInnerProduct_conj_symm₂, ip] at z2
    simpa using z2
  have z5 : J st (degreePart₂ k F) = 0 := ((CA G A ι κ Gf δ S w' hLG (latticeImage g) (dl L)).2.2.2.2 g rfl ol').2 _ ⟨f'.1, fun y => (f'.2 y).cont⟩
    (sq_of_bdd (cont_form CA hLG ol' f') (J_bdd bφ)) z4
  have := J_tr hst (degreePart₂ k F)
  rw [z5] at this
  rw [← this]; funext x; simp [J]
end core
end CompactSupportRepresentative
end AutomorphicCohomology
end
end
section
open scoped InnerProductSpace
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
open LocallySymmetricDeRham.ConjugateHodgeStar (ContinuousL2Space continuousL2ToHilbert rC rho_j e_j1 tendsto_jC_zero_of_bounded)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace WeakDerivativeLipschitz
section weak
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {g : Glob G Gf}
theorem lip {F : Frm G Gf ι δ} (sm : IsSmoothForm S F) {Z : S.g} {C : ℝ} (b : ∀ x, ‖rightDerivative S Z F x‖ ≤ C) (x : G × Gf) (t : ℝ) :
    ‖F (x.1 * S.ex Z t, x.2) - F x‖ ≤ C * |t| := by
  have hd : ∀ u, HasDerivAt (fun t => F (x.1 * S.ex Z t, x.2)) (rightDerivative S Z F (x.1 * S.ex Z u, x.2)) u := fun u => by
    have h := (sm x.2).hR Z (x.1 * S.ex Z u)
    have h2 : HasDerivAt (fun s => F (x.1 * S.ex Z u * S.ex Z (s - u), x.2)) (rightDerivative S Z F (x.1 * S.ex Z u, x.2)) u :=
      HasDerivAt.comp_sub_const u u (by simpa using h)
    refine h2.congr_of_eventuallyEq (.of_forall fun s => ?_)
    have : S.ex Z s = S.ex Z u * S.ex Z (s - u) := by rw [← S.toLG.ex_add]; congr 1; ring
    simp only [this, mul_assoc]
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => F (x.1 * S.ex Z t, x.2)) (s := Set.univ)
    (x := 0) (y := t) (C := C) (fun u _ => (hd u).hasDerivWithinAt) (fun u _ => b _) convex_univ trivial trivial
  simpa [S.toLG.ex_zero] using this
theorem sum_inner_DL_add_sum_inner_eq_zero {F : Frm G Gf ι δ} (sm : IsSmoothForm S F) (E D : ι → Matrix (Finset ι × δ) (Finset ι × δ) ℂ) (φ : Finset ι × δ → ContinuousL2Space g)
    (hφ : ∀ p x, (φ p).1 x = F (g.e x) p) (b : ∀ j, IsBoundedForm (rightDerivative S (S.Y j) F)) (bF : IsBoundedForm F)
    (e0 : ∀ x, ∑ j, (-((E j)ᴴ *ᵥ rightDerivative S (S.Y j) F x) + (D j)ᴴ *ᵥ F x) = 0) (u : Finset ι × δ → g.π.E)
    (su : ∀ p, S.SmV g.π1 (u p)) :
    ∑ q, ∑ j, ∑ p, E j p q * inner ℂ (continuousL2ToHilbert g (φ p)) (S.DL g.π1 (S.Y j) (u q)) +
      ∑ q, ∑ j, ∑ p, D j p q * inner ℂ (continuousL2ToHilbert g (φ p)) (u q) = 0 := by
  choose C hC using b
  obtain ⟨C0, hC0⟩ := bF
  let rr : ι → ℝ → g.H := fun j t => g.j1 (S.ex (S.Y j) t)
  have hd : ∀ j q, HasDerivAt (fun t => g.π.ρ (rr j t) (u q)) (S.DL g.π1 (S.Y j) (u q)) 0 := fun j q => by
    have h := UnitaryBaseChange.IsLocallySmoothRestriction.hL (L := S.toLG) (φ := fun x => g.π1.ρ x (u q)) (su q) (S.Y j) 1
    have h' : DifferentiableAt ℝ (fun t => g.π1.ρ (S.ex (S.Y j) t) (u q)) 0 := by simpa using h.differentiableAt
    exact h'.hasDerivAt
  have hi : ∀ j p q, HasDerivAt (fun t => inner ℂ (continuousL2ToHilbert g (φ p)) (g.π.ρ (rr j t) (u q)))
      (inner ℂ (continuousL2ToHilbert g (φ p)) (S.DL g.π1 (S.Y j) (u q))) 0 := fun j p q =>
    ((innerSL ℂ (continuousL2ToHilbert g (φ p))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hd j q)
  let Ψ : ℝ → ℂ := fun t => ∑ q, ∑ j, ∑ p, E j p q * inner ℂ (continuousL2ToHilbert g (φ p)) (g.π.ρ (rr j t) (u q))
  have dΨ : HasDerivAt Ψ (∑ q, ∑ j, ∑ p, E j p q * inner ℂ (continuousL2ToHilbert g (φ p)) (S.DL g.π1 (S.Y j) (u q))) 0 :=
    HasDerivAt.fun_sum fun q _ => HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun p _ => (hi j p q).const_mul _
  rw [hasDerivAt_iff_tendsto_slope_zero] at dΨ
  let f : ℝ → Finset ι × δ → ContinuousL2Space g := fun t q => ∑ j, ∑ p, (conj (E j p q) * ((t⁻¹ : ℝ) : ℂ)) • (rC g (rr j (-t)) (φ p) - φ p) +
    ∑ j, ∑ p, conj (D j p q) • φ p
  have hv : ∀ t q x, (f t q).1 x = ∑ j, ∑ p, (conj (E j p q) * ((t⁻¹ : ℝ) : ℂ)) *
      (F ((g.e x).1 * S.ex (S.Y j) (-t), (g.e x).2) p - F (g.e x) p) + ∑ j, ∑ p, conj (D j p q) * F (g.e x) p := fun t q x => by
    have c1 : ∀ (h : g.H) (ψ : ContinuousL2Space g) x, (rC g h ψ).1 x = ψ.1 (x * h) := fun _ _ _ => rfl
    simp only [f, AddMemClass.coe_add, Pi.add_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      AddSubgroupClass.coe_sub, Pi.sub_apply, c1, hφ, rr, e_j1, smul_eq_mul]
  have hz : ∀ q, Tendsto (fun t => continuousL2ToHilbert g (f t q)) (𝓝[≠] 0) (𝓝 0) := fun q => by
    refine tendsto_jC_zero_of_bounded g (C := ∑ j, ∑ p, ‖E j p q‖ * C j + ∑ j, ∑ p, ‖D j p q‖ * C0) (fun t ht x => ?_) (fun x => ?_)
    · rw [hv]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_))
        have h1 := lip sm (fun x => hC j x) (g.e x) (-t)
        have h2 : ‖F ((g.e x).1 * S.ex (S.Y j) (-t), (g.e x).2) p - F (g.e x) p‖ ≤ C j * |t| := by
          rw [abs_neg] at h1
          exact (norm_le_pi_norm (F ((g.e x).1 * S.ex (S.Y j) (-t), (g.e x).2) - F (g.e x)) p).trans h1
        rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_inv]
        have ht' : 0 < |t| := abs_pos.2 ht
        calc ‖E j p q‖ * |t|⁻¹ * _ ≤ ‖E j p q‖ * |t|⁻¹ * (C j * |t|) := by gcongr
          _ = ‖E j p q‖ * C j := by field_simp
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_))
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ p).trans (hC0 _)) (norm_nonneg _)
    · have hF : ∀ j p, HasDerivAt (fun t => F ((g.e x).1 * S.ex (S.Y j) (-t), (g.e x).2) p)
          (-(rightDerivative S (S.Y j) F (g.e x) p)) 0 := fun j p => by
        have h := ((sm (g.e x).2).app p).hR (S.Y j) (g.e x).1
        have h2 := h.scomp_of_eq 0 (hasDerivAt_neg 0) (by simp)
        have e : UnitaryBaseChange.rightLieDerivative₂ S.toLG (S.Y j) (fun y => F (y, (g.e x).2) p) (g.e x).1 = rightDerivative S (S.Y j) F (g.e x) p := by
          have := ((hasDerivAt_pi.1 ((sm (g.e x).2).hR (S.Y j) (g.e x).1)) p).deriv
          exact this
        rw [e] at h2
        simpa [Function.comp_def] using h2
      have : Tendsto (fun t : ℝ => ∑ j, ∑ p, conj (E j p q) *
          (t⁻¹ • (F ((g.e x).1 * S.ex (S.Y j) (-(0 + t)), (g.e x).2) p - F ((g.e x).1 * S.ex (S.Y j) (-0), (g.e x).2) p)) +
            ∑ j, ∑ p, conj (D j p q) * F (g.e x) p)
          (𝓝[≠] 0) (𝓝 (∑ j, ∑ p, conj (E j p q) * (-(rightDerivative S (S.Y j) F (g.e x) p)) + ∑ j, ∑ p, conj (D j p q) * F (g.e x) p)) :=
        (tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun p _ =>
          ((hasDerivAt_iff_tendsto_slope_zero.1 (hF j p))).const_mul _).add tendsto_const_nhds
      have z : ∑ j, ∑ p, conj (E j p q) * (-(rightDerivative S (S.Y j) F (g.e x) p)) + ∑ j, ∑ p, conj (D j p q) * F (g.e x) p = 0 := by
        have := congrFun (e0 (g.e x)) q
        simp only [Finset.sum_apply, Pi.add_apply, Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.zero_apply,
          Finset.sum_add_distrib, Finset.sum_neg_distrib, ← starRingEnd_apply] at this
        simp only [mul_neg, Finset.sum_neg_distrib]
        exact this
      rw [z] at this
      refine this.congr fun t => ?_
      rw [hv]
      congr 1
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => ?_
      simp only [zero_add, neg_zero, S.toLG.ex_zero, mul_one, Prod.mk.eta, Complex.real_smul]
      push_cast; ring
  have hadj : ∀ j t (a b : g.π.E), inner ℂ (g.π.ρ (rr j (-t)) a) b = inner ℂ a (g.π.ρ (rr j t) b) := fun j t a b => by
    have e : rr j t * rr j (-t) = 1 := by
      simp only [rr, ← map_mul, ← S.toLG.ex_add, add_neg_cancel, S.toLG.ex_zero, map_one]
    have : g.π.ρ (rr j t) (g.π.ρ (rr j (-t)) a) = a := by
      rw [← g.π.mul, e, g.π.one]
    rw [← LinearIsometryEquiv.inner_map_map (g.π.ρ (rr j t)) (g.π.ρ (rr j (-t)) a) b, this]
  have h0 : ∀ j (a : g.π.E), g.π.ρ (rr j 0) a = a := fun j a => by
    simp only [rr, S.toLG.ex_zero, map_one]; rfl
  have hs : ∀ t : ℝ, t⁻¹ • (Ψ (0 + t) - Ψ 0) + ∑ q, ∑ j, ∑ p, D j p q * inner ℂ (continuousL2ToHilbert g (φ p)) (u q) =
      ∑ q, inner ℂ (continuousL2ToHilbert g (f t q)) (u q) := fun t => by
    simp only [Ψ, zero_add, h0, f, continuousL2ToHilbert, map_add, map_sum, map_smul, map_sub, inner_add_left, sum_inner, inner_smul_left, inner_sub_left,
      Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => ?_
    have e1 : EisensteinContinuation.N.jH (cuspidalL2Space_closed_invariant g.hD) (EisensteinContinuation.N.rtL (cuspidalL2Space_closed_invariant g.hD) (rr j (-t)) (φ p)) = g.π.ρ (rr j (-t)) (continuousL2ToHilbert g (φ p)) :=
      (rho_j g _ _).symm
    rw [e1, hadj]
    simp only [Complex.real_smul, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    push_cast; ring
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => ?_
    simp
  have lim : Tendsto (fun t => ∑ q, inner ℂ (continuousL2ToHilbert g (f t q)) (u q)) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun t => ∑ q, inner ℂ (continuousL2ToHilbert g (f t q)) (u q)) (𝓝[≠] 0) (𝓝 (∑ q, inner ℂ (0 : g.π.E) (u q))) :=
      tendsto_finsetSum _ fun q _ => (hz q).inner tendsto_const_nhds
    simpa using this
  exact tendsto_nhds_unique ((dΨ.add tendsto_const_nhds).congr hs) lim
end weak
end WeakDerivativeLipschitz
end AutomorphicCohomology
end
end
section
open scoped InnerProductSpace
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
open LocallySymmetricDeRham.ConjugateHodgeStar (continuousL2ToHilbert rC rho_j e_j1 e_j2 repr_uniq)
open LocallySymmetricDeRham.ContinuousRepresentative
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace WeakSolutionFixedForm
open AutomorphicCohomology.KernelReproducedVectors AutomorphicCohomology.CoefficientReproducingKernel AutomorphicCohomology.SmoothCochainCodifferential AutomorphicCohomology.HarmonicFormReproduction AutomorphicCohomology.NiceHarmonicRepresentative UnitaryBaseChange.SmoothVectorEstimates WeakDerivativeLipschitz
section fix
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} (g : Glob G Gf)
  (w : S.CoefficientSystem δ)
theorem mem_eigenspace_of_orthogonal (hEx : EulerPoincareExists) (hSp : EulerPoincareCasimirEigenvalue) (hId : EulerPoincareHomotopicToIdentity) (lg : HasCompactOpenSubgroupBasis Gf)
    (v : Finset ι × δ → g.π.E) (hv : ∀ p, v p ∈ LocalHarmonicAnalysis.OpenFixedVectors g.π g.j2) (hCo : v ∈ w.RelativeLieCochains g.π1)
    (ho : ∀ u ∈ w.RelativeLieCochains g.π1, (∀ p, S.SmV g.π1 (u p)) → ∑ p, inner ℂ (v p) (w.d g.π1 u p) = 0 ∧
      ∑ p, inner ℂ (v p) (dS w g.π1 u p) = 0) :
    ∃ U : Subgroup Gf, IsOpen (U : Set Gf) ∧ IsCompact (U : Set Gf) ∧ (∀ p, v p ∈ HarmonicModuleAction.LevelFixedVectors₄ g U) ∧ ∀ p, v p ∈ HarmonicModuleAction.FixedWeakEigenspace g w U := by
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
  exact ⟨U, hUo, hUc, hU, fun p => ⟨hY p, hU p⟩⟩
theorem conv_sum (E D : ι → Matrix (Finset ι × δ) (Finset ι × δ) ℂ) (v : Finset ι × δ → g.π.E) (T : ι → Finset ι × δ → g.π.E)
    (u : Finset ι × δ → g.π.E) :
    ∑ p, inner ℂ (v p) ((∑ j, (matrixTensorOperator (E j) 1 (T j) + matrixTensorOperator (D j) 1 u)) p) =
      ∑ q, ∑ j, ∑ p, E j p q * inner ℂ (v p) (T j q) + ∑ q, ∑ j, ∑ p, D j p q * inner ℂ (v p) (u q) := by
  simp only [Finset.sum_apply, Pi.add_apply, matrixTensorOperator, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, inner_add_right, inner_smul_right,
    Module.End.one_apply, Finset.sum_add_distrib]
  congr 1 <;>
  · rw [Finset.sum_congr rfl fun P _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
theorem eps_H (i : ι) (B : Matrix δ δ ℂ) : (eps ℂ i ⊗ₖ B)ᴴ = (eps ℂ i)ᵀ ⊗ₖ Bᴴ := by
  rw [Matrix.conjTranspose_kronecker]
  congr 1
  rw [LocallySymmetricDeRham.ConjugateHodgeStar.eps_complex_eq_complexify]
  ext P Q; simp [complexify₂]
theorem conjTranspose_eps_transpose_kronecker (i : ι) (B : Matrix δ δ ℂ) : ((eps ℂ i)ᵀ ⊗ₖ B)ᴴ = eps ℂ i ⊗ₖ Bᴴ := by
  rw [Matrix.conjTranspose_kronecker]
  congr 1
  rw [LocallySymmetricDeRham.ConjugateHodgeStar.eps_complex_eq_complexify]
  ext P Q; simp [complexify₂]
theorem tensor_neg (B : Matrix (Finset ι × δ) (Finset ι × δ) ℂ) (c : Finset ι × δ → g.π.E) :
    -matrixTensorOperator B (1 : Module.End ℂ g.π.E) c = matrixTensorOperator (-B) 1 c := by
  ext p; simp [matrixTensorOperator]
variable {g w}
theorem weak_both {F : Frm G Gf ι δ} (sm : IsSmoothForm S F) (φ : Finset ι × δ → LocallySymmetricDeRham.ConjugateHodgeStar.ContinuousL2Space g)
    (hφ : ∀ p x, (φ p).1 x = F (g.e x) p) (b : ∀ j, IsBoundedForm (rightDerivative S (S.Y j) F)) (bF : IsBoundedForm F)
    (d : dExt w F = 0) (d' : dCod w F = 0) (u : Finset ι × δ → g.π.E) (su : ∀ p, S.SmV g.π1 (u p)) :
    ∑ p, inner ℂ (continuousL2ToHilbert g (φ p)) (w.d g.π1 u p) = 0 ∧ ∑ p, inner ℂ (continuousL2ToHilbert g (φ p)) (dS w g.π1 u p) = 0 := by
  constructor
  · have h1 := sum_inner_DL_add_sum_inner_eq_zero sm (fun j => eps ℂ j ⊗ₖ (1 : Matrix δ δ ℂ)) (fun j => eps ℂ j ⊗ₖ w.dW (S.Y j)) φ hφ b bF (fun x => ?_) u su
    · have h2 := conv_sum g (fun j => eps ℂ j ⊗ₖ (1 : Matrix δ δ ℂ)) (fun j => eps ℂ j ⊗ₖ w.dW (S.Y j)) (fun p => continuousL2ToHilbert g (φ p))
        (fun j q => S.DL g.π1 (S.Y j) (u q)) u
      rw [← h1, ← h2]; rfl
    · have := congrFun d' x
      simpa only [dCod, Pi.zero_apply, eps_H, Matrix.conjTranspose_one, w.herm, Matrix.neg_mulVec] using this
  · have h1 := sum_inner_DL_add_sum_inner_eq_zero sm (fun j => -((eps ℂ j)ᵀ ⊗ₖ (1 : Matrix δ δ ℂ))) (fun j => (eps ℂ j)ᵀ ⊗ₖ w.dW (S.Y j)) φ hφ b bF (fun x => ?_) u su
    · have h2 := conv_sum g (fun j => -((eps ℂ j)ᵀ ⊗ₖ (1 : Matrix δ δ ℂ))) (fun j => (eps ℂ j)ᵀ ⊗ₖ w.dW (S.Y j)) (fun p => continuousL2ToHilbert g (φ p))
        (fun j q => S.DL g.π1 (S.Y j) (u q)) u
      rw [← h1, ← h2]
      simp only [dS]
      refine Finset.sum_congr rfl fun p _ => congrArg _ (congrFun (Finset.sum_congr rfl fun j _ => ?_) p)
      exact congrArg (· + _) (tensor_neg g _ _)
    · have := congrFun d x
      simpa only [dExt, Pi.zero_apply, conjTranspose_eps_transpose_kronecker, Matrix.conjTranspose_neg, Matrix.conjTranspose_one, w.herm, Matrix.neg_mulVec, neg_neg] using this
theorem fix_form (hEx : EulerPoincareExists) (hSp : EulerPoincareCasimirEigenvalue) (hId : EulerPoincareHomotopicToIdentity) (hSm : AutomorphicCohomology.SmoothingProperties) (lg : HasCompactOpenSubgroupBasis Gf) (hSmt : g.SmoothedCuspFormsBounded₃ S) :
    ∃ V, IsOpen V ∧ (S.K : Set G) ⊆ V ∧ ∀ (L : ArithmeticGroupCohomology.Level ℂ Gf) (F : Frm G Gf ι δ), OpenLev L → Form w (latticeImage g) L F → IsBoundedForm F →
      (∀ Z, IsBoundedForm (rightDerivative S Z F)) → dExt w F = 0 → dCod w F = 0 → (∀ p, ∃ v, Repr g v fun x => F x p) →
      ∀ Φ, EulerPoincareKernel S g.μG Φ → (∀ x ∉ V, Φ x = 0) → formSmoothing w g.μG Φ F = F := by
  obtain ⟨V, V1, V2, V3⟩ := exists_reproducing_kernel_harmonic g w hEx hSp hId
  refine ⟨V, V1, V2, fun L F ol hw bF bd d d' r Φ hΦ hs => ?_⟩
  choose v hv using r
  choose φ e p using hv
  have ev : ∀ P, v P = continuousL2ToHilbert g (φ P) := fun P => (e P).symm
  have hSmv : ∀ P, v P ∈ LocalHarmonicAnalysis.OpenFixedVectors g.π g.j2 := fun P => by
    obtain ⟨_, J₀, o, _, q, c⟩ := ol
    show ∀ᶠ u in 𝓝 (1 : Gf), g.π.ρ (g.j2 u) (v P) = v P
    filter_upwards [o.mem_nhds (one_mem J₀)] with u hu
    rw [ev, rho_j]
    congr 1
    refine Subtype.ext (funext fun x => ?_)
    show (φ P).1 (x * g.j2 u) = (φ P).1 x
    have := hw.1.lev ⟨u, q hu⟩ (g.e x)
    rw [c u hu] at this
    have t2 : F ((g.e x).1, (g.e x).2 * u) = F (g.e x) := by simpa using this
    rw [p, p, e_j2]
    show F ((g.e x).1, (g.e x).2 * u) P = F (g.e x) P
    rw [t2]
  have hCo : v ∈ w.RelativeLieCochains g.π1 := (HarmonicModuleAction.mem_Co_iff g w).2 fun k hk => funext fun P => by
    have h1 : matrixTensorOperator ((Lam (S.adp k)).map Complex.ofReal ⊗ₖ w.W k) (g.π1.ρ k).toLinearEquiv.toLinearMap v P =
        continuousL2ToHilbert g (∑ Q, ((Lam (S.adp k)).map Complex.ofReal ⊗ₖ w.W k) P Q • rC g (g.j1 k) (φ Q)) := by
      simp only [matrixTensorOperator, LinearMap.coe_mk, AddHom.coe_mk, continuousL2ToHilbert, map_sum, map_smul]
      refine Finset.sum_congr rfl fun Q _ => ?_
      rw [ev]
      exact congrArg _ (rho_j g _ _)
    rw [h1, ev]
    congr 1
    refine Subtype.ext (funext fun x => ?_)
    have c1 : ∀ (h : g.H) (ψ : LocallySymmetricDeRham.ConjugateHodgeStar.ContinuousL2Space g) x, (rC g h ψ).1 x = ψ.1 (x * h) := fun _ _ _ => rfl
    have := congrFun (hw.1.eqK k hk (g.e x)) P
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, c1, p, e_j1, smul_eq_mul]
    simpa [Matrix.mulVec, dotProduct] using this
  have ho : ∀ u ∈ w.RelativeLieCochains g.π1, (∀ p, S.SmV g.π1 (u p)) → ∑ p, inner ℂ (v p) (w.d g.π1 u p) = 0 ∧
      ∑ p, inner ℂ (v p) (dS w g.π1 u p) = 0 := fun u _ su => by
    simpa only [ev] using weak_both hw.2 φ p (fun j => bd _) bF d d' u su
  obtain ⟨U, hUo, hUc, hU, hW⟩ := mem_eigenspace_of_orthogonal g w hEx hSp hId lg v hSmv hCo ho
  have gd : HarmonicCochainProperties g w V U v := ⟨hUo, hUc, hU, fun Φ' hΦ' hV' q => V3 Φ' hΦ' hV' U hUo _ hCo hW q, hCo,
    harmCW g w hEx hSp hId hUo hCo hW⟩
  obtain ⟨ψ, j, n⟩ := exists_harmonicCochainFormProperties g w hSm lg hSmt hΦ hs gd
  have hF : fw g ψ = F := by
    funext x P
    have e1 : ψ P = φ P := J_inj g ((j P).trans (ev P))
    show (ψ P).1 (g.e.symm x) = F x P
    rw [e1, p]; simp
  have := n.fix Φ hΦ hs
  rwa [hF] at this
end fix
end WeakSolutionFixedForm
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector IsStarShapedChart Disc CuspLev)
open LocallySymmetricDeRham.ConjugateHodgeStar (StD complexify_mul₅ eps_complex_eq_complexify eps_transpose_eq_cpx dl dualLevel_dualLevel openLev_dl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
open ConjugateStarOnVectors ConjugateStarInnerProduct CompactSupportRepresentative WeakSolutionFixedForm in
theorem harmonicCuspFormsInject_holds : HarmonicCuspFormsInject := by
  intro H G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w hLG g M i hS hH h hh L Kf m C hA ol hK y hy
  obtain ⟨EA, FLT, CA, FL, SM, CU, DE, DU, HR, HO⟩ := H
  obtain ⟨EX, ID, SP, _⟩ := id EA
  obtain ⟨h₀, r0, bd, dR, ⟨V, o, kV, fx⟩, dg, iso, _, _⟩ := HR EA CA SM G A ι κ Gf δ S w hLG g M i hS hH
  have e : h = h₀ := LinearMap.ext fun y => by
    funext x P
    exact congrFun (LocallySymmetricDeRham.ConjugateHodgeStar.repr_uniq g (hh.rep y P) (r0.rep y P)) x
  subst e
  have := g.hG
  obtain ⟨st, s, hst⟩ := LocallySymmetricDeRham.ConjugateHodgeStar.star_of LocallySymmetricDeRham.star_holds ι
  have fy := (iso L y).1 hy
  obtain ⟨⟨w', hD⟩, -⟩ := FLT G A ι κ Gf δ S w hLG
  obtain ⟨V', o', k', fixF⟩ := fix_form (g := g) (w := w') EX SP ID SM hLG hS
  obtain ⟨Φ', hΦ', sΦ'⟩ := (EX G A ι κ S g.μG inferInstance inferInstance).1 V' o' k'
  obtain ⟨Φ, hΦ, sΦ⟩ := (EX G A ι κ S g.μG inferInstance inferInstance).1 V o kV
  refine ⟨fun hx => ?_, fun k hd => ?_⟩
  · have hz : h y = 0 := by
      funext x p
      obtain ⟨yk, hk⟩ := dg y p.1.card
      have c0 := CA G A ι κ Gf δ S w hLG (latticeImage g) L
      have fk : Form w (latticeImage g) L (degreePart₂ p.1.card (h y)) := (c0.2.1 _ fy).2.2.2.2.2.2.1 _ |>.1
      have hfk : Form w (latticeImage g) L (h yk) := by rw [hk]; exact fk
      have e' : ∀ Z, rightDerivative S Z (J st (h yk)) = J st (rightDerivative S Z (h yk)) := fun Z => funext (rightDerivative_J hfk.2 Z)
      have fixJ := fixF (dl L) (J st (h yk)) (openLev_dl ol) (J_form hD hst ol.1 hfk) (J_bdd (bd yk).1)
        (fun Z => by rw [e']; exact J_bdd (dR yk Z)) (J_closed hD hst hfk.2 (r0.cl yk).2) (J_coclosed hD hst hfk.2 (r0.cl yk).1)
        (repr_J st fun q => ⟨_, r0.rep yk q⟩) Φ' hΦ' sΦ'
      have b1 := (bd yk).1
      have b2 := dR yk
      have b3 := r0.cl yk
      have b4 := (bd yk).2 Kf m C hA
      rw [hk] at fixJ b1 b2 b3 b4
      have z := piece CA FL SM CU DE hLG hD hst hΦ' C ol hK (Finset.card_le_univ p.1) hx fk b1 b2 b3.1 b3.2 b4 fixJ
      have := congrFun (congrFun z x) p
      simpa [degreePart₂] using this
    exact r0.inj (by rw [hz, map_zero])
  · obtain ⟨β₀, fb, db, cb, cl, _, ex⟩ := comp_rep CA FL SM CU DE hLG hΦ C ol hK fy hd ((bd y).2 Kf m C hA) (bd y).1 (dR y)
      (r0.cl y).1 (r0.cl y).2 (fx Φ hΦ sΦ y)
    exact ⟨β₀, fb, db, cl, cb, ex⟩
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector IsStarShapedChart Disc CuspLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ExactFormsFiniteness
theorem isExactForm_add (hCa : Calc) {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A]
    [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Group Gf]
    [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] (S : Sym G A ι κ) (w : S.CoefficientSystem δ)
    (hLG : HasCompactOpenSubgroupBasis Gf) {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf} {a b : Frm G Gf ι δ}
    (ha : IsExactForm w Γ L a) (hb : IsExactForm w Γ L b) : IsExactForm w Γ L (a + b) := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  have h := (hCa G A ι κ Gf δ S w hLG Γ L).1 x y 1 hx hy
  exact ⟨1 • x + y, h.1, by rw [h.2.1, one_smul]⟩
theorem interiorCohomologyFinite_of_truncated (hR : FinitenessReductionStatements.Red) (hF : FinitenessReductionStatements.TruncatedClosedFormsFinite) : InteriorCohomologyFinite := by
  intro hE hCa hSm hCu hD hFl hDu hFt G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w hLG hSt g L Kf m C hLK hO hK k
  obtain ⟨T', hT'⟩ := hR hE hCa hSm hCu hD hFl hDu hFt G A ι κ Gf δ S w hLG hSt g L Kf m C hLK hO hK k
  obtain ⟨n, c, hc, hβ⟩ := hF hE hCa hSm hCu hD hFl hDu hFt G A ι κ Gf δ S w hLG hSt g L Kf m C hLK hO hK k T'
  refine ⟨n, c, hc, fun β h1 h2 h3 h4 => ?_⟩
  obtain ⟨β₀, f0, d0, c0, v0, e0⟩ := hT' β h1 h2 h3 h4
  obtain ⟨z, ez⟩ := hβ β₀ f0 d0 c0 v0
  refine ⟨z, ?_⟩
  have := isExactForm_add hCa S w hLG e0 ez
  rwa [sub_add_sub_cancel] at this
end ExactFormsFiniteness
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector IsStarShapedChart Disc CuspLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CompactSupportFiniteness
def CoclosedTestForms {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A]
    [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Group Gf]
    [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} (w : S.CoefficientSystem δ)
    (g : Glob G Gf) (L : ArithmeticGroupCohomology.Level ℂ Gf) (k : ℕ) : Type :=
  {c' : Frm G Gf ι δ // Form w (latticeImage g) L c' ∧ HasFormDegree k c' ∧ HasCompactSupportModLattice (latticeImage g) c' ∧ dCod w c' = 0}
def FinCon : Prop := LocallySymmetricDeRham.EulerPoincareProperties → Calc → SmoothingProperties → Cut → DecayingFormReduction → GeodesicAction → ClosedOrthogonalIsExact → Flat → ForAllCoefficientSystems fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w =>
  IsStarShapedChart S → ∀ (g : Glob G Gf) (L : ArithmeticGroupCohomology.Level ℂ Gf) Kf m (C : Cusps S (latticeImage g) Kf m), L.K ≤ Kf → OpenLev L → IsCompact (L.K : Set Gf) →
  ∀ k (T' : ℝ), ∃ (X Y : Submodule ℂ (BoundedContinuousFunction (G × Gf) (Finset ι × δ → ℂ))) (Tm : X →L[ℂ] Y) (ℓ : CoclosedTestForms w g L k → Y →L[ℂ] ℂ),
    IsClosed (X : Set (BoundedContinuousFunction (G × Gf) (Finset ι × δ → ℂ))) ∧ IsClosed (Y : Set (BoundedContinuousFunction (G × Gf) (Finset ι × δ → ℂ))) ∧
    IsCompactOperator Tm ∧ (∀ y : Y, ∃ x : X, ∀ i, ℓ i (Tm x) = ℓ i y) ∧
    ∀ β, Form w (latticeImage g) L β → HasFormDegree k β → dExt w β = 0 → VanishesHighInCusps C T' β → ∃ y : Y, ∀ i, ℓ i y = formInnerProduct g β i.1
end CompactSupportFiniteness
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector IsStarShapedChart Disc CuspLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace FormSpaceFunctionals
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A]
  [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Group Gf]
  [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {w : S.CoefficientSystem δ}
abbrev BoundedContinuousForms (G Gf ι δ : Type) [TopologicalSpace G] [TopologicalSpace Gf] [Fintype ι] [Fintype δ] : Type :=
  BoundedContinuousFunction (G × Gf) (Finset ι × δ → ℂ)
structure Hy (w : S.CoefficientSystem δ) (g : Glob G Gf) (L : ArithmeticGroupCohomology.Level ℂ Gf) (R : Frm G Gf ι δ → Frm G Gf ι δ) (Q : Set G) (Cn : ℝ) : Prop where
  c0 : 0 ≤ Cn
  cont : ∀ c, IsContinuousEquivariantForm w (latticeImage g) L c → Continuous c
  formLinearity : ∀ c c' (s : ℂ), Form w (latticeImage g) L c → Form w (latticeImage g) L c' →
    Form w (latticeImage g) L (s • c + c') ∧ dExt w (s • c + c') = s • dExt w c + dExt w c'
  fd : ∀ c, Form w (latticeImage g) L c → Form w (latticeImage g) L (dExt w c)
  form : ∀ c, IsContinuousEquivariantForm w (latticeImage g) L c → Form w (latticeImage g) L (R c)
  deg : ∀ c k, IsContinuousEquivariantForm w (latticeImage g) L c → HasFormDegree k c → HasFormDegree k (R c)
  comm : ∀ c, Form w (latticeImage g) L c → dExt w (R c) = R (dExt w c)
  lin : ∀ c c' (s : ℂ), IsContinuousEquivariantForm w (latticeImage g) L c → IsContinuousEquivariantForm w (latticeImage g) L c' → R (s • c + c') = s • R c + R c'
  bd : ∀ c : Frm G Gf ι δ, (∀ y, Continuous fun x => c (x, y)) → ∀ x B, 0 ≤ B → (∀ q ∈ Q, ‖c (x.1 * q, x.2)‖ ≤ B) →
    ‖R c x‖ ≤ Cn * B ∧ ‖dExt w (R c) x‖ ≤ Cn * B
  r0 : R 0 = 0
  h3 : ∀ c c', Form w (latticeImage g) L c → Form w (latticeImage g) L c' → dExt w c = 0 → dCod w c' = 0 → HasCompactSupportModLattice (latticeImage g) c' →
    formInnerProduct g (R c) c' = formInnerProduct g c c'
theorem isContinuousEquivariantForm_smul_add {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf} {c c' : Frm G Gf ι δ} (s : ℂ) (h : IsContinuousEquivariantForm w Γ L c)
    (h' : IsContinuousEquivariantForm w Γ L c') : IsContinuousEquivariantForm w Γ L (s • c + c') :=
  ⟨⟨fun k hk x => by
      have a := h.1.eqK k hk x
      have b := h'.1.eqK k hk x
      simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec_add, Matrix.mulVec_smul, a, b],
    fun γ hγ x => by simp only [Pi.add_apply, Pi.smul_apply, h.1.inv γ hγ x, h'.1.inv γ hγ x],
    fun u x => by simp only [Pi.add_apply, Pi.smul_apply, h.1.lev u x, h'.1.lev u x, smul_add, smul_comm s]⟩,
   fun y => ((h.2 y).const_smul s).add (h'.2 y)⟩
theorem z_closed (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf) {Kf : Subgroup Gf} {m : ℕ} (C : Cusps S Γ Kf m) (k : ℕ) (T : ℝ) :
    IsClosed {f : BoundedContinuousForms G Gf ι δ | IsEquivariantForm w Γ L f ∧ HasFormDegree k f ∧ VanishesHighInCusps C T f} := by
  have ev : ∀ x, Continuous fun f : BoundedContinuousForms G Gf ι δ => f x := fun x => continuous_eval_const x
  have c1 : IsClosed {f : BoundedContinuousForms G Gf ι δ | ∀ k ∈ S.K, ∀ x : G × Gf, (complexify₂ (Lam (S.adp k)) ⊗ₖ w.W k) *ᵥ f (x.1 * k, x.2) = f x} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun hk => isClosed_iInter fun x =>
      isClosed_eq (continuous_const.matrix_mulVec (ev _)) (ev _)
  have c2 : IsClosed {f : BoundedContinuousForms G Gf ι δ | ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun hk => isClosed_iInter fun x => isClosed_eq (ev _) (ev _)
  have c3 : IsClosed {f : BoundedContinuousForms G Gf ι δ | ∀ (u : L.K) (x : G × Gf), f (x.1, x.2 * u) = (L.χ u : ℂ) • f x} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun x => isClosed_eq (ev _) ((continuous_const_smul _).comp (ev x))
  have c4 : IsClosed {f : BoundedContinuousForms G Gf ι δ | HasFormDegree k f} := by
    simp only [HasFormDegree, Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun p => isClosed_iInter fun hp =>
      isClosed_eq ((continuous_apply p).comp (ev x)) continuous_const
  have c5 : IsClosed {f : BoundedContinuousForms G Gf ι δ | VanishesHighInCusps C T f} := by
    simp only [VanishesHighInCusps, Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun x => isClosed_iInter fun hp =>
      isClosed_eq (ev x) continuous_const
  convert (((c1.inter c2).inter c3).inter c4).inter c5 using 1
  ext f
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨⟨⟨⟨a.eqK, a.inv⟩, a.lev⟩, b⟩, c⟩
  · rintro ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩
    exact ⟨⟨a, b, c⟩, d, e⟩
section ell
variable (g : Glob G Gf)
theorem norm_pointwise_pairing_le (f c : BoundedContinuousForms G Gf ι δ) (x : G × Gf) :
    ‖∑ p, f x p * conj (c x p)‖ ≤ (Fintype.card (Finset ι × δ) : ℝ) * (‖c‖ * ‖f‖) := by
  refine (norm_sum_le_of_le (Finset.univ) (n := fun _ => ‖c‖ * ‖f‖) fun p _ => ?_).trans (by simp)
  rw [norm_mul, RCLike.norm_conj, mul_comm]
  exact mul_le_mul ((norm_le_pi_norm _ p).trans (c.norm_coe_le_norm x)) ((norm_le_pi_norm _ p).trans (f.norm_coe_le_norm x))
    (norm_nonneg _) (norm_nonneg _)
theorem integ_e (f c : BoundedContinuousForms G Gf ι δ) :
    Integrable (fun x => ∑ p, f (g.e x) p * conj (c (g.e x) p)) (g.μ.restrict g.D) := by
  have fin : IsFiniteMeasure (g.μ.restrict g.D) := ⟨by simpa using g.vol⟩
  have hu : Continuous fun x : G × Gf => ∑ p, f x p * conj (c x p) :=
    continuous_finsetSum _ fun p _ => ((continuous_apply p).comp f.continuous).mul
      (Complex.continuous_conj.comp ((continuous_apply p).comp c.continuous))
  exact Integrable.of_bound (hu.comp g.e.continuous).aestronglyMeasurable _ (.of_forall fun x => norm_pointwise_pairing_le f c _)
def formInnerProductFunctional (c : BoundedContinuousForms G Gf ι δ) : BoundedContinuousForms G Gf ι δ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => formInnerProduct g f c
      map_add' := fun a b => by
        simp only [formInnerProduct]
        rw [← integral_add (integ_e g a c) (integ_e g b c)]
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun s a => by
        simp only [formInnerProduct, RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp [Finset.mul_sum, mul_assoc] }
    ((Fintype.card (Finset ι × δ) : ℝ) * ‖c‖ * (g.μ.restrict g.D).real Set.univ) fun f => by
      have fin : IsFiniteMeasure (g.μ.restrict g.D) := ⟨by simpa using g.vol⟩
      refine (norm_integral_le_of_norm_le_const (.of_forall fun x => norm_pointwise_pairing_le f c _)).trans (le_of_eq ?_)
      ring
theorem formInnerProductFunctional_apply (c f : BoundedContinuousForms G Gf ι δ) : formInnerProductFunctional g c f = formInnerProduct g f c := rfl
end ell
end FormSpaceFunctionals
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector IsStarShapedChart Disc CuspLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace FormEquicontinuity
open scoped Pointwise
theorem norm_mulVec_le {P : Type} [Fintype P] (A : Matrix P P ℂ) (v : P → ℂ) :
    ‖A *ᵥ v‖ ≤ (∑ p, ∑ q, ‖A p q‖) * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => ?_
  simp only [Matrix.mulVec, dotProduct]
  calc ‖∑ q, A p q * v q‖ ≤ ∑ q, ‖A p q‖ * ‖v‖ := norm_sum_le_of_le _ fun q _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v q) (norm_nonneg _)
    _ = (∑ q, ‖A p q‖) * ‖v‖ := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun p => ∑ q, ‖A p q‖)
        (fun _ _ => by positivity) (Finset.mem_univ p)) (norm_nonneg _)
variable {G P : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [Fintype P]
def translateL1Distance (μ : Measure G) (M : G → Matrix P P ℂ) (g : G) : ℝ := ∫ z, ∑ p, ∑ q, ‖M (g * z) p q - M z p q‖ ∂μ
theorem cont_n {M : G → Matrix P P ℂ} (hM : ∀ p q, Continuous fun z => M z p q) :
    Continuous fun y : G × G => ∑ p, ∑ q, ‖M (y.1 * y.2) p q - M y.2 p q‖ :=
  continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ =>
    (((hM p q).comp (continuous_fst.mul continuous_snd)).sub ((hM p q).comp continuous_snd)).norm
theorem kern (μ : Measure G) [IsTwoSidedHaarMeasure μ] {M : G → Matrix P P ℂ} (hM : ∀ p q, Continuous fun z => M z p q)
    {K₀ : Set G} (hK : IsCompact K₀) (hs : ∀ z, z ∉ K₀ → M z = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : G), ∀ g ∈ U, translateL1Distance μ M g < ε := by
  obtain ⟨U₀, cU, hU⟩ := exists_compact_mem_nhds (1 : G)
  have cs : IsCompact (U₀⁻¹ * K₀ ∪ K₀) := (cU.inv.mul hK).union hK
  have hc : Continuous fun g : G => ∫ z in U₀⁻¹ * K₀ ∪ K₀, ∑ p, ∑ q, ‖M (g * z) p q - M z p q‖ ∂μ :=
    continuous_parametric_integral_of_continuous (f := fun g z => ∑ p, ∑ q, ‖M (g * z) p q - M z p q‖) (cont_n hM) cs
  have h1 : (∫ z in U₀⁻¹ * K₀ ∪ K₀, ∑ p, ∑ q, ‖M ((1 : G) * z) p q - M z p q‖ ∂μ) < ε := by simpa using hε
  refine ⟨U₀ ∩ _, inter_mem hU (hc.continuousAt.eventually (gt_mem_nhds h1)), fun g hg => ?_⟩
  have e := setIntegral_eq_integral_of_forall_compl_eq_zero (s := U₀⁻¹ * K₀ ∪ K₀) (μ := μ)
    (f := fun z => ∑ p, ∑ q, ‖M (g * z) p q - M z p q‖) fun z hz => by
      have a1 : z ∉ K₀ := fun h => hz (Or.inr h)
      have a2 : g * z ∉ K₀ := fun h => hz (Or.inl (Set.mem_mul.2 ⟨g⁻¹, Set.inv_mem_inv.2 hg.1, g * z, h, by simp⟩))
      simp [hs _ a1, hs _ a2]
  rw [translateL1Distance, ← e]; exact hg.2
theorem int_n (μ : Measure G) [IsTwoSidedHaarMeasure μ] {M : G → Matrix P P ℂ} (hM : ∀ p q, Continuous fun z => M z p q)
    {K₀ : Set G} (hK : IsCompact K₀) (hs : ∀ z, z ∉ K₀ → M z = 0) (g : G) :
    Integrable (fun z => ∑ p, ∑ q, ‖M (g * z) p q - M z p q‖) μ := by
  refine ((cont_n hM).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (K := {g⁻¹} * K₀ ∪ K₀) (((isCompact_singleton).mul hK).union hK) fun z hz => ?_)
  have a1 : z ∉ K₀ := fun h => hz (Or.inr h)
  have a2 : g * z ∉ K₀ := fun h => hz (Or.inl (Set.mem_mul.2 ⟨g⁻¹, rfl, g * z, h, by simp⟩))
  simp [hs _ a1, hs _ a2]
theorem int_k (μ : Measure G) [IsTwoSidedHaarMeasure μ] {M : G → Matrix P P ℂ} (hM : ∀ p q, Continuous fun z => M z p q)
    {K₀ : Set G} (hK : IsCompact K₀) (hs : ∀ z, z ∉ K₀ → M z = 0) {f : G → P → ℂ} (hf : Continuous f) :
    Integrable (fun z => M z *ᵥ f z) μ := by
  have c : Continuous M := continuous_matrix hM
  refine (c.matrix_mulVec hf).integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun z hz => ?_)
  simp [hs z hz]
theorem norm_integral_translate_sub_le₂ (μ : Measure G) [IsTwoSidedHaarMeasure μ] {M : G → Matrix P P ℂ} (hM : ∀ p q, Continuous fun z => M z p q)
    {K₀ : Set G} (hK : IsCompact K₀) (hs : ∀ z, z ∉ K₀ → M z = 0) {f : G → P → ℂ} (hf : Continuous f)
    {B : ℝ} (hB : ∀ z, ‖f z‖ ≤ B) (a a' : G) :
    ‖(∫ z, M z *ᵥ f (a' * z) ∂μ) - ∫ z, M z *ᵥ f (a * z) ∂μ‖ ≤ translateL1Distance μ M (a'⁻¹ * a) * B := by
  set g := a'⁻¹ * a with hg
  have i1 := int_k μ hM hK hs (f := fun z => f (a' * z)) (hf.comp (continuous_const.mul continuous_id))
  have i2 := int_k μ hM hK hs (f := fun z => f (a * z)) (hf.comp (continuous_const.mul continuous_id))
  have i3 := i1.comp_mul_left g
  have e1 : ∀ z, a' * (g * z) = a * z := fun z => by simp [hg, mul_assoc]
  simp only [e1] at i3
  have e2 : (∫ z, M z *ᵥ f (a' * z) ∂μ) = ∫ z, M (g * z) *ᵥ f (a * z) ∂μ := by
    rw [← integral_mul_left_eq_self (fun z => M z *ᵥ f (a' * z)) g]
    simp only [e1]
  rw [e2, ← integral_sub i3 i2, translateL1Distance, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((int_n μ hM hK hs g).mul_const B) (.of_forall fun z => ?_)
  rw [← Matrix.sub_mulVec]
  refine (norm_mulVec_le _ _).trans (mul_le_mul ?_ (hB _) (norm_nonneg _) (by positivity))
  simp [Matrix.sub_apply]
end FormEquicontinuity
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector IsStarShapedChart Disc CuspLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CompactKernelOperator
open FormSpaceFunctionals
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A]
  [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Group Gf]
  [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {w : S.CoefficientSystem δ}
theorem ker_cont {μ : Measure G} {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} (hΦ : EulerPoincareKernel S μ Φ) (p q : Finset ι × δ) :
    Continuous fun z => (complexify₂ (Φ z) ⊗ₖ w.W z) p q := by
  have cW : Continuous fun z => w.W z p.2 q.2 := UnitaryBaseChange.IsLocallySmoothRestriction.cont (L := S.toLG) (w.sm p.2 q.2)
  exact (Complex.continuous_ofReal.comp (hΦ.cont p.1 q.1)).mul cW
theorem ker_supp {μ : Measure G} {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} (hΦ : EulerPoincareKernel S μ Φ) :
    ∃ K₀ : Set G, IsCompact K₀ ∧ ∀ z, z ∉ K₀ → (complexify₂ (Φ z) ⊗ₖ w.W z) = 0 := by
  refine ⟨⋃ P, ⋃ Q, tsupport fun x => Φ x P Q, isCompact_iUnion fun P => isCompact_iUnion fun Q => hΦ.cs P Q, fun z hz => ?_⟩
  have e : ∀ P Q, Φ z P Q = 0 := fun P Q => image_eq_zero_of_notMem_tsupport (f := fun x => Φ x P Q) fun h =>
    hz (Set.mem_iUnion₂.2 ⟨P, Q, h⟩)
  ext p q
  show ((Φ z p.1 q.1 : ℝ) : ℂ) * _ = 0
  rw [e]; simp
theorem eq_pt {g : Glob G Gf} {L : ArithmeticGroupCohomology.Level ℂ Gf} {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} (hO : OpenLev L)
    (hΦ : EulerPoincareKernel S g.μG Φ) (p : G × Gf) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 p, ∀ p' ∈ U, ∀ x : BoundedContinuousForms G Gf ι δ, IsContinuousEquivariantForm w (latticeImage g) L x → ‖x‖ ≤ 1 →
      ‖formSmoothing w g.μG Φ x p' - formSmoothing w g.μG Φ x p‖ < ε := by
  have := g.hG
  obtain ⟨K₀, hK₀, hs₀⟩ := ker_supp (w := w) hΦ
  obtain ⟨-, J, Jo, Jc, hJ, hχ⟩ := hO
  obtain ⟨U, hU, hUε⟩ := FormEquicontinuity.kern g.μG (ker_cont (w := w) hΦ) hK₀ hs₀ hε
  refine ⟨{p' : G × Gf | p'.1⁻¹ * p.1 ∈ U ∧ p.2⁻¹ * p'.2 ∈ J}, inter_mem ?_ ?_, ?_⟩
  · exact ((continuous_fst.inv.mul continuous_const)).continuousAt.preimage_mem_nhds (by simpa using hU)
  · exact (continuous_const.mul continuous_snd).continuousAt.preimage_mem_nhds (Jo.mem_nhds (by simp))
  · rintro p' ⟨h1, h2⟩ x h0 hx
    have lev : ∀ u, x (u, p'.2) = x (u, p.2) := fun u => by
      have := h0.1.lev ⟨p.2⁻¹ * p'.2, hJ h2⟩ (u, p.2)
      rw [hχ _ h2] at this
      simpa using this
    have e1 : formSmoothing w g.μG Φ x p' = ∫ z, (complexify₂ (Φ z) ⊗ₖ w.W z) *ᵥ (fun u => x (u, p.2)) (p'.1 * z) ∂g.μG := by
      simp only [formSmoothing, lev]
    have e2 : formSmoothing w g.μG Φ x p = ∫ z, (complexify₂ (Φ z) ⊗ₖ w.W z) *ᵥ (fun u => x (u, p.2)) (p.1 * z) ∂g.μG := rfl
    have := FormEquicontinuity.norm_integral_translate_sub_le₂ g.μG (ker_cont (w := w) hΦ) hK₀ hs₀ (f := fun u => x (u, p.2))
      (x.continuous.comp (continuous_id.prodMk continuous_const)) (fun z => (x.norm_coe_le_norm _).trans hx) p.1 p'.1
    rw [e1, e2]
    rw [mul_one] at this
    exact this.trans_lt (hUε _ h1)
theorem totallyBounded_of_bounded_equicontinuous {α V : Type} [TopologicalSpace α] [CompactSpace α] [NormedAddCommGroup V] [ProperSpace V]
    (AA : Set (BoundedContinuousFunction α V)) {Cn : ℝ} (hin : ∀ f ∈ AA, ∀ p, ‖f p‖ ≤ Cn)
    (heq : ∀ (p : α) (ε : ℝ), 0 < ε → ∃ W ∈ 𝓝 p, ∀ p' ∈ W, ∀ f ∈ AA, ‖f p' - f p‖ < ε) : TotallyBounded AA := by
  have eqc : Equicontinuous ((↑) : AA → α → V) := by
    intro p U hU
    obtain ⟨ε, hε, hd⟩ := Metric.mem_uniformity_dist.1 hU
    obtain ⟨W, hW, hWε⟩ := heq p ε hε
    filter_upwards [hW] with p' hp' f
    refine hd ?_
    rw [dist_comm, dist_eq_norm]
    exact hWε p' hp' f.1 f.2
  exact (BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 Cn) (isCompact_closedBall _ _) AA
    (fun f p hf => by simpa using hin f hf p) eqc).totallyBounded.subset subset_closure
theorem cpt_abs {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {X Y : Submodule ℂ E}
    (hY : IsClosed (Y : Set E)) [MetricSpace Z] (Tm : X →L[ℂ] Y) (rho : Y → Z) (iso : Isometry rho)
    (tb : TotallyBounded (rho '' (Tm '' Metric.closedBall 0 1))) : IsCompactOperator Tm := by
  have cY : CompleteSpace Y := hY.completeSpace_coe
  have tb2 := (totallyBounded_image_iff iso.isUniformInducing).1 tb
  exact (isCompactOperator_iff_isCompact_closure_image_closedBall (Tm : X →ₗ[ℂ] Y) one_pos).2
    (tb2.closure.isCompact_of_isClosed isClosed_closure)
def restrictBoundedForm (Q₁ : Set (G × Gf)) (y : BoundedContinuousForms G Gf ι δ) : BoundedContinuousFunction Q₁ (Finset ι × δ → ℂ) :=
  y.compContinuous ⟨Subtype.val, continuous_subtype_val⟩
theorem norm_rst_eq {Γ : Subgroup (G × Gf)} {Q₁ : Set (G × Gf)} (y : BoundedContinuousForms G Gf ι δ) (hinv : ∀ γ ∈ Γ, ∀ x, y (γ * x) = y x)
    (hs : ∀ x, y x ≠ 0 → ∃ γ ∈ Γ, ∃ q ∈ Q₁, x = γ * q) : ‖restrictBoundedForm Q₁ y‖ = ‖y‖ := by
  refine le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x => y.norm_coe_le_norm _) ?_
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x => ?_
  by_cases h : y x = 0
  · rw [h, norm_zero]; exact norm_nonneg _
  · obtain ⟨γ, hγ, q, hq, rfl⟩ := hs x h
    rw [hinv γ hγ]
    exact (restrictBoundedForm Q₁ y).norm_coe_le_norm ⟨q, hq⟩
theorem isometry_rst {Γ : Subgroup (G × Gf)} {Q₁ : Set (G × Gf)} {Y : Submodule ℂ (BoundedContinuousForms G Gf ι δ)}
    (hinv : ∀ y : Y, ∀ γ ∈ Γ, ∀ x, y.1 (γ * x) = y.1 x)
    (hs : ∀ y : Y, ∀ x, y.1 x ≠ 0 → ∃ γ ∈ Γ, ∃ q ∈ Q₁, x = γ * q) : Isometry fun y : Y => restrictBoundedForm Q₁ y.1 :=
  Isometry.of_dist_eq fun a b => by
    rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    have e : restrictBoundedForm Q₁ a.1 - restrictBoundedForm Q₁ b.1 = restrictBoundedForm Q₁ (a - b).1 := BoundedContinuousFunction.ext fun x => rfl
    rw [e]
    exact norm_rst_eq (a - b).1 (hinv (a - b)) (hs (a - b))
theorem cpt_op {g : Glob G Gf} {L : ArithmeticGroupCohomology.Level ℂ Gf} {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} {Q : Set G} {Cn : ℝ}
    (H : Hy w g L (formSmoothing w g.μG Φ) Q Cn) (hO : OpenLev L) (hΦ : EulerPoincareKernel S g.μG Φ)
    {X Y : Submodule ℂ (BoundedContinuousForms G Gf ι δ)} (hY : IsClosed (Y : Set (BoundedContinuousForms G Gf ι δ)))
    (hX : ∀ x : X, IsContinuousEquivariantForm w (latticeImage g) L x.1) {Q₁ : Set (G × Gf)} (hQ₁ : IsCompact Q₁)
    (hinv : ∀ y : Y, ∀ γ ∈ latticeImage g, ∀ x, y.1 (γ * x) = y.1 x)
    (hs : ∀ y : Y, ∀ x, y.1 x ≠ 0 → ∃ γ ∈ latticeImage g, ∃ q ∈ Q₁, x = γ * q)
    (Tm : X →L[ℂ] Y) (hT : ∀ x, ⇑(Tm x).1 = formSmoothing w g.μG Φ x.1) : IsCompactOperator Tm := by
  have cQ : CompactSpace Q₁ := isCompact_iff_compactSpace.1 hQ₁
  have nb : ∀ x : X, x ∈ Metric.closedBall (0 : X) 1 → ‖x.1‖ ≤ 1 := fun x hx => by
    have h := Metric.mem_closedBall.1 hx
    rw [Subtype.dist_eq] at h
    simpa using h
  have hb : ∀ f ∈ (fun y : Y => restrictBoundedForm Q₁ y.1) '' (Tm '' Metric.closedBall 0 1), ∀ p, ‖f p‖ ≤ Cn := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ p
    have := (H.bd x.1 (hX x).2 p.1 1 zero_le_one fun q _ => (x.1.norm_coe_le_norm _).trans (nb x hx)).1
    rw [mul_one, ← hT x] at this
    exact this
  have he : ∀ (p : Q₁) (ε : ℝ), 0 < ε → ∃ W ∈ 𝓝 p, ∀ p' ∈ W, ∀ f ∈ (fun y : Y => restrictBoundedForm Q₁ y.1) '' (Tm '' Metric.closedBall 0 1),
      ‖f p' - f p‖ < ε := by
    intro p ε hε
    obtain ⟨W, hW, hWε⟩ := eq_pt (w := w) (g := g) hO hΦ p.1 hε
    refine ⟨_, continuous_subtype_val.continuousAt.preimage_mem_nhds hW, ?_⟩
    rintro p' hp' _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    show ‖(Tm x).1 p'.1 - (Tm x).1 p.1‖ < ε
    rw [hT x]
    exact hWε p'.1 hp' x.1 (hX x) (nb x hx)
  exact cpt_abs (E := BoundedContinuousForms G Gf ι δ) (Z := BoundedContinuousFunction Q₁ (Finset ι × δ → ℂ)) hY Tm (fun y : Y => restrictBoundedForm Q₁ y.1)
    (isometry_rst hinv hs) (totallyBounded_of_bounded_equicontinuous _ hb he)
end CompactKernelOperator
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector CuspLev)
open LocallySymmetricDeRham.ConjugateHodgeStar (ContinuousL2Space continuousL2ToHilbert rC rho_j e_j1 e_j2 repr_uniq StD cjC dl dualLevel_dualLevel openLev_dl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace FormInnerProductVanishing
open ConjugateStarOnVectors ConjugateStarInnerProduct
section main
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {g : Glob G Gf}
  {w : S.CoefficientSystem δ} {M : AutomorphicComparison.Rp Gf} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {h : M.Y →ₗ[ℂ] Frm G Gf ι δ} {L : ArithmeticGroupCohomology.Level ℂ Gf}
theorem form_implies_isContinuousEquivariantForm {Γ : Subgroup (G × Gf)} {c : Frm G Gf ι δ} (hc : Form w Γ L c) : IsContinuousEquivariantForm w Γ L c :=
  ⟨hc.1, fun y => (hc.2 y).cont⟩
theorem cont_form (CA : Calc) (hLG : HasCompactOpenSubgroupBasis Gf) {Γ : Subgroup (G × Gf)} (ol : OpenLev L) {c : Frm G Gf ι δ} (hc : Form w Γ L c) :
    Continuous c := (CA G A ι κ Gf δ S w hLG Γ L).2.2.1 ol c (form_implies_isContinuousEquivariantForm hc)
def HasBoundedPointwisePairing (g : Glob G Gf) (a b : Frm G Gf ι δ) : Prop := Continuous a ∧ Continuous b ∧ ∃ C, ∀ x, ‖pair (a x) (b x)‖ ≤ C
theorem pi2_int {a b : Frm G Gf ι δ} (h : HasBoundedPointwisePairing g a b) :
    Integrable (fun x => ∑ P, a (g.e x) P * conj (b (g.e x) P)) (g.μ.restrict g.D) := by
  obtain ⟨ca, cb, C, hC⟩ := h
  have : IsFiniteMeasure (g.μ.restrict g.D) := ⟨by simpa using g.vol⟩
  refine Integrable.of_bound (Continuous.aestronglyMeasurable ?_) C (.of_forall fun x => hC _)
  refine continuous_finsetSum _ fun P _ => ?_
  exact (((continuous_apply P).comp ca).comp g.e.continuous).mul
    (Complex.continuous_conj.comp (((continuous_apply P).comp cb).comp g.e.continuous))
theorem formInnerProduct_smul_add_left_of_pointwisePairing {a a' b : Frm G Gf ι δ} (s : ℂ) (h : HasBoundedPointwisePairing g a b) (h' : HasBoundedPointwisePairing g a' b) :
    formInnerProduct g (s • a + a') b = s * formInnerProduct g a b + formInnerProduct g a' b := by
  simp only [formInnerProduct]
  rw [← integral_const_mul, ← integral_add ((pi2_int h).const_mul s) (pi2_int h')]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
theorem formInnerProduct_swap_eq_conj (a b : Frm G Gf ι δ) : formInnerProduct g b a = conj (formInnerProduct g a b) := by
  simp only [formInnerProduct]
  rw [← integral_conj]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [map_sum, map_mul, Complex.conj_conj]
  exact Finset.sum_congr rfl fun P _ => mul_comm _ _
theorem pi2_of_bdd {a b : Frm G Gf ι δ} (ca : Continuous a) (cb : Continuous b) (ba : IsBoundedForm a) (bb : IsBoundedForm b) : HasBoundedPointwisePairing g a b := by
  obtain ⟨A, hA⟩ := ba
  obtain ⟨B, hB⟩ := bb
  refine ⟨ca, cb, ∑ _P : Finset ι × δ, A * B, fun x => (norm_sum_le _ _).trans (Finset.sum_le_sum fun P _ => ?_)⟩
  rw [norm_mul, RCLike.norm_conj]
  have h1 := (norm_le_pi_norm (a x) P).trans (hA x)
  have h2 := (norm_le_pi_norm (b x) P).trans (hB x)
  exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
theorem pi2_cpt {a b : Frm G Gf ι δ} (ca : Continuous a) (cb : Continuous b) (ia : ∀ γ ∈ latticeImage g, ∀ x, a (γ * x) = a x)
    (ib : ∀ γ ∈ latticeImage g, ∀ x, b (γ * x) = b x) (cs : HasCompactSupportModLattice (latticeImage g) a ∨ HasCompactSupportModLattice (latticeImage g) b) : HasBoundedPointwisePairing g a b := by
  have cf : Continuous fun x => pair (a x) (b x) := by
    refine continuous_finsetSum _ fun P _ => ?_
    exact ((continuous_apply P).comp ca).mul (Complex.continuous_conj.comp ((continuous_apply P).comp cb))
  obtain ⟨Q, hQ, sQ⟩ : ∃ Q, IsCompact Q ∧ ∀ x, pair (a x) (b x) ≠ 0 → ∃ γ ∈ latticeImage g, ∃ q ∈ Q, x = γ * q := by
    rcases cs with ⟨Q, hQ, s⟩ | ⟨Q, hQ, s⟩
    · exact ⟨Q, hQ, fun x hx => s x fun z => hx (by simp [pair, z])⟩
    · exact ⟨Q, hQ, fun x hx => s x fun z => hx (by simp [pair, z])⟩
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn cf.continuousOn
  refine ⟨ca, cb, max C 0, fun x => ?_⟩
  by_cases z : pair (a x) (b x) = 0
  · simp [z]
  · obtain ⟨γ, hγ, q, hq, rfl⟩ := sQ x z
    rw [ia γ hγ, ib γ hγ]
    exact (hC q hq).trans (le_max_left _ _)
theorem formInnerProduct_sum_smul_right {α : Type} (T : Finset α) (ψ : Frm G Gf ι δ) (c : α → Frm G Gf ι δ) (a : α → ℂ) (h2 : ∀ q ∈ T, HasBoundedPointwisePairing g ψ (c q)) :
    formInnerProduct g ψ (∑ q ∈ T, a q • c q) = ∑ q ∈ T, conj (a q) * formInnerProduct g ψ (c q) := by
  simp only [formInnerProduct]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun q hq => (pi2_int (h2 q hq)).const_mul _]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun P _ => by ring
theorem formInnerProduct_translate_right {ψ f : Frm G Gf ι δ} (iψ : ∀ γ ∈ latticeImage g, ∀ x, ψ (γ * x) = ψ x) (iF : ∀ γ ∈ latticeImage g, ∀ x, f (γ * x) = f x)
    (lv : ∀ (u : L.K) (x : G × Gf), ψ (x.1, x.2 * u) = (L.χ u : ℂ) • ψ x) (u : L.K) :
    formInnerProduct g ψ (fun x => f (x.1, x.2 * u)) = ((L.χ u⁻¹ : ℂˣ) : ℂ) * formInnerProduct g ψ f := by
  let F : g.H → ℂ := fun x => ∑ P, ψ ((g.e x).1, (g.e x).2 * (u⁻¹ : L.K)) P * conj (f (g.e x) P)
  have hF : ∀ γ ∈ g.Γ, ∀ x, F (γ * x) = F x := fun γ hγ x => by
    have hm : g.e γ ∈ latticeImage g := ⟨γ, hγ, rfl⟩
    have e1 : ((g.e (γ * x)).1, (g.e (γ * x)).2 * (u⁻¹ : L.K)) = g.e γ * ((g.e x).1, (g.e x).2 * (u⁻¹ : L.K)) := by
      rw [map_mul]; ext <;> simp [mul_assoc]
    simp only [F]
    rw [e1, iψ _ hm, map_mul, iF _ hm]
  have := SymplecticTransfer.WhittakerL2Bounds.setIntegral_fundamentalDomain_mul_right g.hD hF (g.j2 u)
  have l1 : ∀ x, F (x * g.j2 u) = ∑ P, ψ (g.e x) P * conj (f ((g.e x).1, (g.e x).2 * u) P) := fun x => by
    simp only [F, e_j2]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp
  have l2 : ∀ x, F x = ((L.χ u⁻¹ : ℂˣ) : ℂ) * ∑ P, ψ (g.e x) P * conj (f (g.e x) P) := fun x => by
    simp only [F, lv, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc]
  simp only [l1, l2] at this
  rw [integral_const_mul] at this
  exact this
theorem avg (CA : Calc) (hLG : HasCompactOpenSubgroupBasis Gf) (hr : HarmonicRepresentatives w g i h) (iso : ∀ (L : ArithmeticGroupCohomology.Level ℂ Gf) y, IsIsotypicVector L M y ↔ Form w (latticeImage g) L (h y)) (bd : ∀ y, IsBoundedForm (h y)) (ol : OpenLev L) (cK : IsCompact (L.K : Set Gf)) (hM : IsSmoothAdmissibleUnitarisable M)
    {ψ : Frm G Gf ι δ} (fψ : Form w (latticeImage g) L ψ) (bψ : IsBoundedForm ψ) (hz : ∀ y, IsIsotypicVector L M y → formInnerProduct g ψ (h y) = 0) (y : M.Y) :
    formInnerProduct g ψ (h y) = 0 := by
  obtain ⟨nrm, J₀, o, c, q, e⟩ := id ol
  let U : Subgroup Gf :=
    { carrier := {u | M.π u y = y}
      mul_mem' := fun {a b} ha hb => by
        show M.π (a * b) y = y
        rw [map_mul, Module.End.mul_apply, show M.π b y = y from hb, show M.π a y = y from ha]
      one_mem' := by show M.π 1 y = y; rw [map_one]; rfl
      inv_mem' := fun {u} ha => by
        have : M.π u⁻¹ (M.π u y) = y := by rw [← Module.End.mul_apply, ← map_mul]; simp
        rwa [show M.π u y = y from ha] at this }
  have oU : IsOpen (U : Set Gf) := hM.1 y
  let W : Subgroup Gf := J₀ ⊓ U
  have oW : IsOpen (W : Set Gf) := o.inter oU
  have cW : IsCompact (W : Set Gf) :=
    c.of_isClosed_subset (Subgroup.isClosed_of_isOpen W oW) Set.inter_subset_left
  have olW : OpenLev (ArithmeticGroupCohomology.Level.triv ℂ W) := ⟨fun _ => by show ‖((1 : ℂˣ) : ℂ)‖ = 1; simp, W, oW, cW, le_rfl, fun _ _ => rfl⟩
  have isoW : IsIsotypicVector (ArithmeticGroupCohomology.Level.triv ℂ W) M y := fun u => by
    have : M.π u y = y := u.2.2
    show M.π u y = ((1 : ℂˣ) : ℂ) • y
    simpa using this
  have fy := (iso _ y).1 isoW
  have cy := cont_form CA hLG olW fy
  have cψ := cont_form CA hLG ol fψ
  have fh : ∀ u, h (M.π u y) = fun x => h y (x.1, x.2 * u) := fun u => funext fun x => hr.eqv u y x
  have p2 : ∀ u, HasBoundedPointwisePairing g ψ (h (M.π u y)) := fun u => by
    refine pi2_of_bdd cψ ?_ bψ (bd _)
    rw [fh]
    exact cy.comp (continuous_fst.prodMk (continuous_snd.mul continuous_const))
  have : CompactSpace L.K := isCompact_iff_compactSpace.1 cK
  let W' : Subgroup L.K := W.subgroupOf L.K
  have oW' : IsOpen (W' : Set L.K) := by
    rw [Subgroup.coe_subgroupOf]
    exact oW.preimage continuous_subtype_val
  have : Finite (L.K ⧸ W') := Subgroup.quotient_finite_of_isOpen W' oW'
  have := Fintype.ofFinite (L.K ⧸ W')
  let cf : L.K → ℂ := fun u => (((L.χ u)⁻¹ : ℂˣ) : ℂ)
  let a : L.K → M.Y := fun u => cf u • M.π u y
  have aw : ∀ u w : L.K, w ∈ W' → a (u * w) = a u := fun u w hw => by
    have h1 : (w : Gf) ∈ W := Subgroup.mem_subgroupOf.1 hw
    have h2 : L.χ w = 1 := e w.1 h1.1
    have h3 : M.π w y = y := h1.2
    simp only [a, cf, map_mul, h2, mul_one, Subgroup.coe_mul, Module.End.mul_apply, h3]
  have ac : ∀ u u' : L.K, (u : L.K ⧸ W') = u' → a u = a u' := fun u u' hq => by
    have := aw u (u⁻¹ * u') (QuotientGroup.eq.1 hq)
    rw [mul_inv_cancel_left] at this
    exact this.symm
  let z : M.Y := ∑ r : L.K ⧸ W', a r.out
  have iz : IsIsotypicVector L M z := fun v => by
    have s1 : ∀ u, M.π v (a u) = (L.χ v : ℂ) • a (v * u) := fun u => by
      have : ((L.χ v : ℂˣ) : ℂ) * (((L.χ (v * u))⁻¹ : ℂˣ) : ℂ) = (((L.χ u)⁻¹ : ℂˣ) : ℂ) := by
        rw [← Units.val_mul, map_mul, mul_inv, mul_inv_cancel_left]
      show M.π v (cf u • M.π u y) = (L.χ v : ℂ) • (cf (v * u) • M.π (↑(v * u)) y)
      rw [map_smul, smul_smul, show ((L.χ v : ℂˣ) : ℂ) * cf (v * u) = cf u from this, Subgroup.coe_mul, map_mul, Module.End.mul_apply]
    have s2 : ∀ r : L.K ⧸ W', a (v * r.out) = a (v • r).out := fun r => ac _ _ (by
      rw [QuotientGroup.out_eq' (v • r)]
      show v • ((r.out : L.K) : L.K ⧸ W') = v • r
      rw [QuotientGroup.out_eq'])
    simp only [z, map_sum, s1, s2, ← Finset.smul_sum]
    congr 1
    exact Equiv.sum_comp (MulAction.toPerm v) (fun r : L.K ⧸ W' => a r.out)
  have h0 := hz z iz
  have e1 : h z = ∑ r : L.K ⧸ W', cf r.out • h (M.π r.out y) := by simp only [z, a, map_sum, map_smul]
  rw [e1, formInnerProduct_sum_smul_right _ _ _ _ fun r _ => p2 _] at h0
  have e2 : ∀ u : L.K, conj (cf u) * formInnerProduct g ψ (h (M.π u y)) = formInnerProduct g ψ (h y) := fun u => by
    rw [fh, formInnerProduct_translate_right fψ.1.inv ((iso _ y).1 isoW).1.inv fψ.1.lev u]
    have n1 := nrm u
    have hne : ((L.χ u : ℂˣ) : ℂ) ≠ 0 := (L.χ u).ne_zero
    have : conj (cf u) * ((L.χ u⁻¹ : ℂˣ) : ℂ) = 1 := by
      simp only [cf, map_inv, Units.val_inv_eq_inv_val, map_inv₀]
      rw [Complex.inv_eq_conj n1]
      exact inv_mul_cancel₀ ((map_ne_zero _).2 hne)
    rw [← mul_assoc, this, one_mul]
  simp only [e2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h0
  have hc : ((Fintype.card (L.K ⧸ W') : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  exact (mul_eq_zero.1 h0).resolve_left hc
theorem bdd_cpt {a : Frm G Gf ι δ} {Γ : Subgroup (G × Gf)} (ca : Continuous a) (ia : ∀ γ ∈ Γ, ∀ x, a (γ * x) = a x)
    (cs : HasCompactSupportModLattice Γ a) : IsBoundedForm a := by
  obtain ⟨Q, hQ, sQ⟩ := cs
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn ca.continuousOn
  refine ⟨max C 0, fun x => ?_⟩
  by_cases z : a x = 0
  · simp [z]
  · obtain ⟨γ, hγ, q, hq, rfl⟩ := sQ x z
    rw [ia γ hγ]
    exact (hC q hq).trans (le_max_left _ _)
theorem repr_cpt {L : ArithmeticGroupCohomology.Level ℂ Gf} (cl : CuspLev L g) {c : Frm G Gf ι δ} (hc : IsEquivariantForm w (latticeImage g) L c) (ct : Continuous c)
    (b : IsBoundedForm c) (P : Finset ι × δ) : ∃ v, Repr g v fun x => c x P := by
  obtain ⟨B, hB⟩ := b
  have ct' : Continuous fun x => c x P := (continuous_apply P).comp ct
  have iv : ∀ γ ∈ latticeImage g, ∀ x, c (γ * x) = c x := hc.inv
  have m : (fun x => c (g.e x) P) ∈ SymplecticTransfer.C2 g.Γ g.𝒩 g.μ g.D := by
    have : IsFiniteMeasure (g.μ.restrict g.D) := ⟨by simpa using g.vol⟩
    refine ⟨ct'.comp g.e.continuous, fun γ hγ x => ?_, ?_, cl _ ct' (fun γ h x => ?_) (fun u x => ?_)⟩
    · show c (g.e (γ * x)) P = c (g.e x) P
      have hm : g.e γ ∈ latticeImage g := ⟨γ, hγ, rfl⟩
      rw [map_mul, iv _ hm]
    · refine MemLp.of_bound (ct'.comp g.e.continuous).aestronglyMeasurable B (.of_forall fun x => ?_)
      exact (norm_le_pi_norm _ P).trans (hB _)
    · rw [iv γ h]
    · have := congrFun (hc.lev u x) P
      simpa using this
  exact ⟨_, ⟨_, m⟩, rfl, fun x => rfl⟩
theorem repr_J (st : Matrix (Finset ι) (Finset ι) ℝ) {c : Frm G Gf ι δ} (r : ∀ q, ∃ v, Repr g v fun x => c x q) (p : Finset ι × δ) :
    ∃ v, Repr g v fun x => J st c x p := by
  choose v hv using r
  choose φ e e' using hv
  refine ⟨continuousL2ToHilbert g (∑ q, (Tm δ st p q) • cjC (φ q)), _, rfl, fun x => ?_⟩
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, J, jL_apply₃, cjC,
    e', Matrix.mulVec, dotProduct, cj]
theorem zero_left (b : Frm G Gf ι δ) : formInnerProduct g 0 b = 0 := by simp [formInnerProduct]
theorem formInnerProduct_zero_eq_zero (β : Frm G Gf ι δ) : formInnerProduct g β 0 = 0 := by simp [formInnerProduct]
end main
end FormInnerProductVanishing
end AutomorphicCohomology
end
end
section
open scoped InnerProductSpace
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
open LocallySymmetricDeRham.ConjugateHodgeStar (ContinuousL2Space continuousL2ToHilbert rC rho_j e_j1 e_j2 repr_uniq)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace HarmonicFormExistence
open AutomorphicCohomology.SmoothCochainCodifferential WeakDerivativeLipschitz
section main
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {g : Glob G Gf}
  {w : S.CoefficientSystem δ}
theorem conv_sum (g : Glob G Gf) (E D : ι → Matrix (Finset ι × δ) (Finset ι × δ) ℂ) (v : Finset ι × δ → g.π.E) (T : ι → Finset ι × δ → g.π.E)
    (u : Finset ι × δ → g.π.E) :
    ∑ p, inner ℂ (v p) ((∑ j, (matrixTensorOperator (E j) 1 (T j) + matrixTensorOperator (D j) 1 u)) p) =
      ∑ q, ∑ j, ∑ p, E j p q * inner ℂ (v p) (T j q) + ∑ q, ∑ j, ∑ p, D j p q * inner ℂ (v p) (u q) := by
  simp only [Finset.sum_apply, Pi.add_apply, matrixTensorOperator, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, inner_add_right, inner_smul_right,
    Module.End.one_apply, Finset.sum_add_distrib]
  congr 1 <;>
  · rw [Finset.sum_congr rfl fun P _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
theorem eps_H (i : ι) (B : Matrix δ δ ℂ) : (eps ℂ i ⊗ₖ B)ᴴ = (eps ℂ i)ᵀ ⊗ₖ Bᴴ := by
  rw [Matrix.conjTranspose_kronecker]
  congr 1
  rw [LocallySymmetricDeRham.ConjugateHodgeStar.eps_complex_eq_complexify]
  ext P Q; simp [complexify₂]
theorem eps_transpose_kronecker_conjTranspose (i : ι) (B : Matrix δ δ ℂ) : ((eps ℂ i)ᵀ ⊗ₖ B)ᴴ = eps ℂ i ⊗ₖ Bᴴ := by
  rw [Matrix.conjTranspose_kronecker]
  congr 1
  rw [LocallySymmetricDeRham.ConjugateHodgeStar.eps_complex_eq_complexify]
  ext P Q; simp [complexify₂]
theorem tensor_neg (g : Glob G Gf) (B : Matrix (Finset ι × δ) (Finset ι × δ) ℂ) (c : Finset ι × δ → g.π.E) :
    -matrixTensorOperator B (1 : Module.End ℂ g.π.E) c = matrixTensorOperator (-B) 1 c := by
  ext p; simp [matrixTensorOperator]
theorem weak_both {F : Frm G Gf ι δ} (sm : IsSmoothForm S F) (φ : Finset ι × δ → LocallySymmetricDeRham.ConjugateHodgeStar.ContinuousL2Space g)
    (hφ : ∀ p x, (φ p).1 x = F (g.e x) p) (b : ∀ j, IsBoundedForm (rightDerivative S (S.Y j) F)) (bF : IsBoundedForm F)
    (d : dExt w F = 0) (d' : dCod w F = 0) (u : Finset ι × δ → g.π.E) (su : ∀ p, S.SmV g.π1 (u p)) :
    ∑ p, inner ℂ (continuousL2ToHilbert g (φ p)) (w.d g.π1 u p) = 0 ∧ ∑ p, inner ℂ (continuousL2ToHilbert g (φ p)) (dS w g.π1 u p) = 0 := by
  constructor
  · have h1 := sum_inner_DL_add_sum_inner_eq_zero sm (fun j => eps ℂ j ⊗ₖ (1 : Matrix δ δ ℂ)) (fun j => eps ℂ j ⊗ₖ w.dW (S.Y j)) φ hφ b bF (fun x => ?_) u su
    · have h2 := conv_sum g (fun j => eps ℂ j ⊗ₖ (1 : Matrix δ δ ℂ)) (fun j => eps ℂ j ⊗ₖ w.dW (S.Y j)) (fun p => continuousL2ToHilbert g (φ p))
        (fun j q => S.DL g.π1 (S.Y j) (u q)) u
      rw [← h1, ← h2]; rfl
    · have := congrFun d' x
      simpa only [dCod, Pi.zero_apply, eps_H, Matrix.conjTranspose_one, w.herm, Matrix.neg_mulVec] using this
  · have h1 := sum_inner_DL_add_sum_inner_eq_zero sm (fun j => -((eps ℂ j)ᵀ ⊗ₖ (1 : Matrix δ δ ℂ))) (fun j => (eps ℂ j)ᵀ ⊗ₖ w.dW (S.Y j)) φ hφ b bF (fun x => ?_) u su
    · have h2 := conv_sum g (fun j => -((eps ℂ j)ᵀ ⊗ₖ (1 : Matrix δ δ ℂ))) (fun j => (eps ℂ j)ᵀ ⊗ₖ w.dW (S.Y j)) (fun p => continuousL2ToHilbert g (φ p))
        (fun j q => S.DL g.π1 (S.Y j) (u q)) u
      rw [← h1, ← h2]
      simp only [dS]
      refine Finset.sum_congr rfl fun p _ => congrArg _ (congrFun (Finset.sum_congr rfl fun j _ => ?_) p)
      exact congrArg (· + _) (tensor_neg g _ _)
    · have := congrFun d x
      simpa only [dExt, Pi.zero_apply, eps_transpose_kronecker_conjTranspose, Matrix.conjTranspose_neg, Matrix.conjTranspose_one, w.herm, Matrix.neg_mulVec, neg_neg] using this

theorem d0 {ψ : Frm G Gf ι δ} (sm : IsSmoothForm S ψ) (hd : HasFormDegree 0 ψ) (d : dExt w ψ = 0) (bψ : IsBoundedForm ψ) (j : ι) : IsBoundedForm (rightDerivative S (S.Y j) ψ) := by
  have z : ∀ i (p : Finset ι × δ) x, p.1 ≠ ∅ → rightDerivative S (S.Y i) ψ x p = 0 := fun i p x hT => by
    have h1 := (sm x.2).hR (S.Y i) x.1
    have h2 := ((hasDerivAt_pi.1 h1) p).deriv
    have h3 : (fun t => ψ (x.1 * S.ex (S.Y i) t, x.2) p) = fun _ => 0 :=
      funext fun t => hd _ p (by simpa using hT)
    have h4 : rightDerivative S (S.Y i) ψ x = UnitaryBaseChange.rightLieDerivative₂ S.toLG (S.Y i) (fun y => ψ (y, x.2)) x.1 := h1.deriv
    rw [h4, ← h2]
    simp only [h3]; simp
  have zψ : ∀ (p : Finset ι × δ) x, p.1 ≠ ∅ → ψ x p = 0 := fun p x hT => hd x p (by simpa using hT)
  have e2 : ∀ i, eps ℂ i {j} (∅ : Finset ι) = if i = j then 1 else 0 := fun i => by
    by_cases q : i = j
    · subst q; simp [eps]
    · have : ¬ (j = i) := fun r => q r.symm
      simp [eps, q, this]
  have A' : ∀ (B : Matrix δ δ ℂ) (i : ι) (a : δ) (v : Finset ι × δ → ℂ), (∀ p, p.1 ≠ ∅ → v p = 0) →
      ((eps ℂ i ⊗ₖ B) *ᵥ v) ({j}, a) = (if i = j then 1 else 0) * ∑ b, B a b * v (∅, b) := fun B i a v hv => by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
    rw [Finset.sum_eq_single ∅ (fun T _ hT => Finset.sum_eq_zero fun b _ => by rw [hv (T, b) hT, mul_zero]) (by simp)]
    simp only [e2, Finset.mul_sum, mul_assoc]
  have key : ∀ x a, rightDerivative S (S.Y j) ψ x (∅, a) = -∑ b, w.dW (S.Y j) a b * ψ x (∅, b) := fun x a => by
    have e := congrFun (congrFun d x) ({j}, a)
    simp only [dExt, Finset.sum_apply, Pi.add_apply, Pi.zero_apply] at e
    have e' : ∑ i, ((if i = j then (1 : ℂ) else 0) * ∑ b, (1 : Matrix δ δ ℂ) a b * rightDerivative S (S.Y i) ψ x (∅, b) +
        (if i = j then (1 : ℂ) else 0) * ∑ b, w.dW (S.Y i) a b * ψ x (∅, b)) = 0 := by
      refine Eq.trans ?_ e
      exact Finset.sum_congr rfl fun i _ => by
        rw [A' 1 i a _ fun p hp => z i p x hp, A' (w.dW (S.Y i)) i a _ fun p hp => zψ p x hp]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Matrix.one_apply, ite_mul, Finset.sum_ite_eq] at e'
    exact eq_neg_of_add_eq_zero_left e'
  obtain ⟨B, hB⟩ := bψ
  have hB' : ∀ x p, ‖ψ x p‖ ≤ max B 0 := fun x p => ((norm_le_pi_norm (ψ x) p).trans (hB x)).trans (le_max_left _ _)
  have n0 : 0 ≤ max B 0 := le_max_right _ _
  refine ⟨∑ a, ∑ b, ‖w.dW (S.Y j) a b‖ * max B 0, fun x => ?_⟩
  have c0 : 0 ≤ ∑ a, ∑ b, ‖w.dW (S.Y j) a b‖ * max B 0 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (norm_nonneg _) n0
  refine (pi_norm_le_iff_of_nonneg c0).2 fun p => ?_
  obtain ⟨T, a⟩ := p
  by_cases hT : T = ∅
  · subst hT
    rw [key, norm_neg]
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun b _ => ?_)
      (Finset.single_le_sum (f := fun a => ∑ b, ‖w.dW (S.Y j) a b‖ * max B 0)
        (fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (norm_nonneg _) n0) (Finset.mem_univ a)))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB' _ _) (norm_nonneg _)
  · rw [z j (T, a) x hT, norm_zero]; exact c0
variable (w g) in
structure HarmonicModuleProperties {M : AutomorphicComparison.Rp Gf} (i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)) (h : M.Y →ₗ[ℂ] Frm G Gf ι δ) : Prop where
  hr : HarmonicRepresentatives w g i h
  bd : ∀ y, IsBoundedForm (h y)
  dec : ∀ Kf m (C : Cusps S (latticeImage g) Kf m), SmoothedCuspFormRapidDecay g C → ∀ y, Dec C (h y)
  rightDerivativeBounded : ∀ y Z, IsBoundedForm (rightDerivative S Z (h y))
  deg : ∀ y k, ∃ y', h y' = degreePart₂ k (h y)
  iso : ∀ L y, IsIsotypicVector L M y ↔ Form w (latticeImage g) L (h y)
  last : ∀ v : Finset ι × δ → g.π.E, (∀ p, v p ∈ LocalHarmonicAnalysis.OpenFixedVectors g.π g.j2) → v ∈ w.RelativeLieCochains g.π1 →
    (∀ u ∈ w.RelativeLieCochains g.π1, (∀ p, S.SmV g.π1 (u p)) → ∑ p, inner ℂ (v p) (w.d g.π1 u p) = 0 ∧
      ∑ p, inner ℂ (v p) ((∑ j, (-matrixTensorOperator ((eps ℂ j)ᵀ ⊗ₖ (1 : Matrix δ δ ℂ)) 1 (fun q => S.DL g.π1 (S.Y j) (u q)) +
        matrixTensorOperator ((eps ℂ j)ᵀ ⊗ₖ w.dW (S.Y j)) 1 u)) p) = 0) → ∃ y, i y = v
variable {M : AutomorphicComparison.Rp Gf} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {h : M.Y →ₗ[ℂ] Frm G Gf ι δ}
theorem ev_of (EA : LocallySymmetricDeRham.EulerPoincareProperties) (CA : Calc) (SM : SmoothingProperties) (HR : HarmonicCochainsSmoothDecaying) (hLG : HasCompactOpenSubgroupBasis Gf) (hS : g.SmoothedCuspFormsBounded₃ S) (hH : Harm w g M i)
    (hh : HarmonicRepresentatives w g i h) : HarmonicModuleProperties g w i h := by
  obtain ⟨h₀, r0, bd, dR, -, dg, iso, -, lc⟩ := HR EA CA SM G A ι κ Gf δ S w hLG g M i hS hH
  have e : h = h₀ := LinearMap.ext fun y => by
    funext x p
    exact congrFun (repr_uniq g (hh.rep y p) (r0.rep y p)) x
  subst e
  exact ⟨hh, fun y => (bd y).1, fun Kf m C hA y => (bd y).2 Kf m C hA, dR, dg, iso, lc⟩
theorem harm_ex (EA : LocallySymmetricDeRham.EulerPoincareProperties) (hLG : HasCompactOpenSubgroupBasis Gf) (w : S.CoefficientSystem δ) : Harm w g (HarmonicModuleAction.MM g w) (HarmonicModuleAction.HarmonicCochains g w).subtype := by
  obtain ⟨hEx, hId, hSp, -⟩ := EA
  exact
    { inj := Subtype.val_injective
      range := fun c => by
        constructor
        · rintro ⟨y, rfl⟩; exact y.2
        · intro h; exact ⟨⟨c, h⟩, rfl⟩
      eqv := fun x y p => rfl
      hm := ⟨HarmonicModuleAction.smooth g w, HarmonicModuleAction.admis g w hEx hSp hId hLG, HarmonicModuleAction.unitz g w⟩
      span := HarmonicModuleAction.iSup_irreducible_harmonicCochains_eq_top g w hEx hSp hId hLG
      closed := fun Z hZ hy => HarmonicModuleAction.closedH g w hEx hSp hId hLG hZ hy }
theorem harm_of (ev : HarmonicModuleProperties g w i h) {L : ArithmeticGroupCohomology.Level ℂ Gf} (ol : OpenLev L) {F : Frm G Gf ι δ} (hw : Form w (latticeImage g) L F)
    (bF : IsBoundedForm F) (b : ∀ j, IsBoundedForm (rightDerivative S (S.Y j) F)) (d : dExt w F = 0) (d' : dCod w F = 0)
    (r : ∀ p, ∃ v, Repr g v fun x => F x p) : ∃ y, h y = F := by
  choose v hv using r
  choose φ e p using hv
  have evv : ∀ q, v q = continuousL2ToHilbert g (φ q) := fun q => (e q).symm
  have S1 : ∀ q, v q ∈ LocalHarmonicAnalysis.OpenFixedVectors g.π g.j2 := fun q => by
    obtain ⟨_, J₀, o, _, q', c⟩ := ol
    show ∀ᶠ u in 𝓝 (1 : Gf), g.π.ρ (g.j2 u) (v q) = v q
    filter_upwards [o.mem_nhds (one_mem J₀)] with u hu
    rw [evv, rho_j]
    congr 1
    refine Subtype.ext (funext fun x => ?_)
    show (φ q).1 (x * g.j2 u) = (φ q).1 x
    have := hw.1.lev ⟨u, q' hu⟩ (g.e x)
    rw [c u hu] at this
    have t2 : F ((g.e x).1, (g.e x).2 * u) = F (g.e x) := by simpa using this
    rw [p, p, e_j2]
    show F ((g.e x).1, (g.e x).2 * u) q = F (g.e x) q
    rw [t2]
  have S2 : v ∈ w.RelativeLieCochains g.π1 := by
    refine (HarmonicModuleAction.mem_Co_iff g w).2 fun k hk => ?_
    funext q
    have h1 : matrixTensorOperator (complexify₂ (Lam (S.adp k)) ⊗ₖ w.W k) (g.π1.ρ k).toLinearEquiv.toLinearMap v q =
        continuousL2ToHilbert g (∑ r, ((complexify₂ (Lam (S.adp k)) ⊗ₖ w.W k) q r) • rC g (g.j1 k) (φ r)) := by
      simp only [matrixTensorOperator, LinearMap.coe_mk, AddHom.coe_mk, continuousL2ToHilbert, map_sum, map_smul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [evv]
      exact congrArg _ (rho_j g _ _)
    refine Eq.trans h1 ?_
    rw [evv]
    congr 1
    refine Subtype.ext (funext fun x => ?_)
    have c1 : ∀ (h : g.H) (ψ : ContinuousL2Space g) x, (rC g h ψ).1 x = ψ.1 (x * h) := fun _ _ _ => rfl
    have := congrFun (hw.1.eqK k hk (g.e x)) q
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, c1, p, e_j1, smul_eq_mul]
    simpa only [Matrix.mulVec, dotProduct] using this
  obtain ⟨y, hy⟩ := ev.last v S1 S2 fun u _ su => by
    have t := weak_both hw.2 φ p b bF d d' u su
    simp only [evv]
    exact t
  refine ⟨y, ?_⟩
  funext x q
  have a : Repr g (i y q) fun x => F x q := by rw [hy]; exact ⟨φ q, e q, p q⟩
  exact congrFun (repr_uniq g (ev.hr.rep y q) a) x
end main
end HarmonicFormExistence
end AutomorphicCohomology
end
end
