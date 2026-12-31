import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.SquareIntegrableClasses
import Gln.Reciprocity.RegularWeight.AutomorphicForms.HarmonicForms.TorusWeights
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.AutomorphicFunctions
import Gln.Reciprocity.RegularWeight.RealGroups.ComplexPlace.MatrixCoefficients
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.ParabolicSubgroups
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker InnerProductSpace Pointwise
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
open SymplecticTransfer hiding dg LocalDataObligation eps
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
open LocallySymmetricDeRham.CodifferentialOrthogonal LocallySymmetricDeRham.CasimirKillsHarmonicCochain AutomorphicCohomology.ConvolutionKernelAdjoint AutomorphicCohomology.ClassInnerProductCutoff AutomorphicCohomology.KernelOperatorOnForms AutomorphicCohomology.KernelRepresentative AutomorphicCohomology.RegularClassVectors
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AutomorphicCohomology
namespace ConvolutionPairLinearity
section A
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {g : Glob G Gf}
theorem op_add {a b : G → ℂ} (ha : Continuous a) (hb : Continuous b) (sa : HasCompactSupport a) (sb : HasCompactSupport b) (v : QuotientL2Space g) :
    smoothingOp g (fun z => a z + b z) v = smoothingOp g a v + smoothingOp g b v := by
  have := g.hG
  refine ext_inner_left ℂ fun u => ?_
  have fc : Continuous fun z => ⟪u, (piL g).ρ z v⟫_ℂ := continuous_const.inner ((piL g).cont v)
  rw [inner_add_right, inner_smoothingOp_eq_integral (α := fun z => a z + b z) (ha.add hb) (sa.add sb), inner_smoothingOp_eq_integral ha sa, inner_smoothingOp_eq_integral hb sb]
  simp only [add_mul]
  exact integral_add ((ha.mul fc).integrable_of_hasCompactSupport sa.mul_right) ((hb.mul fc).integrable_of_hasCompactSupport sb.mul_right)
theorem op_smul {a : G → ℂ} (ha : Continuous a) (sa : HasCompactSupport a) (s : ℂ) (v : QuotientL2Space g) :
    smoothingOp g (fun z => s * a z) v = s • smoothingOp g a v := by
  have := g.hG
  refine ext_inner_left ℂ fun u => ?_
  rw [inner_smul_right, inner_smoothingOp_eq_integral (α := fun z => s * a z) (continuous_const.mul ha) sa.mul_left, inner_smoothingOp_eq_integral ha sa]
  simp only [mul_assoc]
  exact integral_const_mul _ _
theorem smooth_fun_add {a b : G → ℂ} (ha : IsLocallySmoothRestriction S.toLG a) (hb : IsLocallySmoothRestriction S.toLG b) : IsLocallySmoothRestriction S.toLG fun z => a z + b z :=
  (ha.prod hb).comp (f := fun p : ℂ × ℂ => p.1 + p.2) (contDiff_fst.add contDiff_snd)
theorem smooth_fun_const_mul {a : G → ℂ} (ha : IsLocallySmoothRestriction S.toLG a) (s : ℂ) : IsLocallySmoothRestriction S.toLG fun z => s * a z :=
  ha.comp (f := fun y : ℂ => s * y) (contDiff_const.mul contDiff_id)
variable {X Y Y' : Finset ι × δ → QuotientL2Space g} {c f f' : Frm G Gf ι δ}
theorem regularClass_add (cy : ∀ y, Continuous fun x => c (x, y)) (h : RegularClass S g X c Y f) (h' : RegularClass S g X c Y' f') :
    RegularClass S g X c (fun p => Y p + Y' p) (fun x p => f x p + f' x p) := by
  have := g.hG
  obtain ⟨K, hk, rfl, rfl⟩ := h
  obtain ⟨K', hk', rfl, rfl⟩ := h'
  refine ⟨fun p q z => K p q z + K' p q z, ⟨fun p q => smooth_fun_add (hk.sm p q) (hk'.sm p q), fun p q => (hk.cs p q).add (hk'.cs p q)⟩,
    funext fun p => ?_, funext fun x => funext fun p => ?_⟩
  · simp only [KernelCochainOperator, op_add (hk.cont _ _) (hk'.cont _ _) (hk.cs _ _) (hk'.cs _ _), Finset.sum_add_distrib]
  · simp only [cvK, add_mul, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun q _ => ?_)
    have fc : Continuous fun z => c (x.1 * z, x.2) q :=
      (continuous_apply q).comp ((cy x.2).comp (continuous_const.mul continuous_id))
    exact (integral_add (((hk.cont p q).mul fc).integrable_of_hasCompactSupport (hk.cs p q).mul_right)
      (((hk'.cont p q).mul fc).integrable_of_hasCompactSupport (hk'.cs p q).mul_right)).symm
theorem regularClass_smul (s : ℂ) (h : RegularClass S g X c Y f) : RegularClass S g X c (fun p => s • Y p) (fun x p => s * f x p) := by
  obtain ⟨K, hk, rfl, rfl⟩ := h
  refine ⟨fun p q z => s * K p q z, ⟨fun p q => smooth_fun_const_mul (hk.sm p q) s, fun p q => (hk.cs p q).mul_left⟩,
    funext fun p => ?_, funext fun x => funext fun p => ?_⟩
  · simp only [KernelCochainOperator, op_smul (hk.cont _ _) (hk.cs _ _), Finset.smul_sum]
  · simp only [cvK, mul_assoc, integral_const_mul, Finset.mul_sum]
theorem smth_of_regularClass (cy : ∀ y, Continuous fun x => c (x, y)) (h : RegularClass S g X c Y f) : IsSmoothForm S f := fun y => by
  obtain ⟨K, hk, rfl, rfl⟩ := h
  exact smooth_kernelConvolution hk cy y
end A
end ConvolutionPairLinearity
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev)
open LocallySymmetricDeRham.CodifferentialOrthogonal LocallySymmetricDeRham.CasimirKillsHarmonicCochain AutomorphicCohomology.ConvolutionKernelAdjoint AutomorphicCohomology.ClassInnerProductCutoff AutomorphicCohomology.RegularClassVectors AutomorphicCohomology.SmoothRightDerivative AutomorphicCohomology.ConvolutionPairLinearity AutomorphicCohomology.GelfandInvariantCochain
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
namespace AutomorphicCohomology
namespace EntryPairDerivative
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} [LG (GiN E n)] [LG (GfN E n)] {l : GeneralLinearWeight E (n + 1)}
abbrev πL (u : GeneralLinearDatum l) (i : (A0 E n).I) : LocalHarmonicAnalysis.UnitaryContinuousRep (GL (Fin (n + 1)) ℂ) :=
  (piL u.d.g).comp (MonoidHom.mulSingle (fun _ : (A0 E n).I => GL (Fin (n + 1)) ℂ) i) (continuous_mulSingle (A := fun _ : (A0 E n).I => GL (Fin (n + 1)) ℂ) i)
def zi (i : (A0 E n).I) (Xm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : (SymmetricSpaceGL E n).g :=
  SP.sg (fun _ : (A0 E n).I => (complexGLSymmetricSpace (n + 1)).toLG) i (mt Xm)
theorem ex_zi_eq_mulSingle (i : (A0 E n).I) (Xm) (t : ℝ) :
    (SymmetricSpaceGL E n).ex (zi i Xm) t = Pi.mulSingle (M := fun _ : (A0 E n).I => GL (Fin (n + 1)) ℂ) i (AutomorphicRepresentationsGL.matrixExpGL Xm t) :=
  SP.exp_lieSingle (fun _ : (A0 E n).I => (complexGLSymmetricSpace (n + 1)).toLG) i (mt Xm) t
theorem DL_zi_eq_DL_local (u : GeneralLinearDatum l) (i : (A0 E n).I) (Xm) (v : QuotientL2Space u.d.g) :
    (SymmetricSpaceGL E n).DL (piL u.d.g) (zi i Xm) v = (complexGLSymmetricSpace (n + 1)).DL (πL u i) (mt Xm) v := by
  unfold Sym.DL
  rw [show (fun t => (piL u.d.g).ρ ((SymmetricSpaceGL E n).ex (zi i Xm) t) v) = fun t => (πL u i).ρ ((complexGLSymmetricSpace (n + 1)).ex (mt Xm) t) v from
    funext fun t => by rw [ex_zi_eq_mulSingle]; rfl]
section rel
variable (u : GeneralLinearDatum l) (X : Finset (ιN E n) × l.δN → QuotientL2Space u.d.g) (c : Frm (GiN E n) (GfN E n) (ιN E n) l.δN) (i : (A0 E n).I)
  (p : Finset (ιN E n) × l.δN) (c0 : ℝ)
def IsSmoothedEntryPair (F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ) (v : V (πL u i) c0) : Prop :=
  ∃ Y f, RegularClass (SymmetricSpaceGL E n) u.d.g X c Y f ∧ (F = fun x => f (u.d.g.e x) p) ∧ v.1.1 = Y p
variable {u X c i p c0} {F F' : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ} {v v' : V (πL u i) c0}
theorem IsSmoothedEntryPair.lie (cy : ∀ y, Continuous fun x => c (x, y)) (h : IsSmoothedEntryPair u X c i p c0 F v) (Xm) :
    IsSmoothedEntryPair u X c i p c0 (AutomorphicRepresentationsGL.lieDerivativeAlong (AutomorphicRepresentationsGL.jC i) Xm F) (LieAlgebraAction (πL u i) c0 Xm v) := by
  obtain ⟨Y, f, hr, rfl, hv⟩ := h
  refine ⟨_, _, hr.der cy (zi i Xm), lie_dRt u.d (smth_of_regularClass cy hr) i Xm (zi i Xm) (ex_zi_eq_mulSingle i Xm) p, ?_⟩
  rw [dV_val_eq_dL, hv, DL_zi_eq_DL_local]
theorem IsSmoothedEntryPair.add (cy : ∀ y, Continuous fun x => c (x, y)) (h : IsSmoothedEntryPair u X c i p c0 F v) (h' : IsSmoothedEntryPair u X c i p c0 F' v') :
    IsSmoothedEntryPair u X c i p c0 (F + F') (v + v') := by
  obtain ⟨Y, f, hr, rfl, hv⟩ := h
  obtain ⟨Y', f', hr', rfl, hv'⟩ := h'
  exact ⟨_, _, regularClass_add cy hr hr', rfl, by simp [hv, hv']⟩
theorem IsSmoothedEntryPair.smul (s : ℂ) (h : IsSmoothedEntryPair u X c i p c0 F v) : IsSmoothedEntryPair u X c i p c0 (s • F) (s • v) := by
  obtain ⟨Y, f, hr, rfl, hv⟩ := h
  exact ⟨_, _, regularClass_smul s hr, rfl, by simp [hv]⟩
theorem IsSmoothedEntryPair.zero (h : IsSmoothedEntryPair u X c i p c0 F v) : IsSmoothedEntryPair u X c i p c0 0 0 := by
  simpa using h.smul 0
theorem IsSmoothedEntryPair.sum (cy : ∀ y, Continuous fun x => c (x, y)) (h0 : IsSmoothedEntryPair u X c i p c0 F v) {T : Type} (s : Finset T)
    {Fs : T → AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ} {vs : T → V (πL u i) c0} (h : ∀ t, IsSmoothedEntryPair u X c i p c0 (Fs t) (vs t)) :
    IsSmoothedEntryPair u X c i p c0 (∑ t ∈ s, Fs t) (∑ t ∈ s, vs t) := by
  induction s using Finset.induction_on with
  | empty => simpa using h0.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a).add cy ih
theorem IsSmoothedEntryPair.inj (hX : IsFunctionClass u.d.g X c) (h : IsSmoothedEntryPair u X c i p c0 F v) (h' : IsSmoothedEntryPair u X c i p c0 F' v) : F = F' := by
  obtain ⟨Y, f, hr, rfl, hv⟩ := h
  obtain ⟨Y', f', hr', rfl, hv'⟩ := h'
  obtain ⟨φ, a, b⟩ := hr.cls hX p
  obtain ⟨φ', a', b'⟩ := hr'.cls hX p
  have e : φ = φ' := hilbertEmbedding_injective (hSig0 u.d.g) u.d.g.hD (a.trans (hv.symm.trans (hv'.trans a'.symm)))
  funext x
  rw [← b x, ← b' x, e]
theorem IsSmoothedEntryPair.pw (cy : ∀ y, Continuous fun x => c (x, y)) {M : Matrix (Fin (n + 1)) (Fin (n + 1)) (Module.End ℂ (V (πL u i) c0))}
    {Eo : Fin (n + 1) → Fin (n + 1) → (AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ) → (AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ)}
    (hE : ∀ a b F v, IsSmoothedEntryPair u X c i p c0 F v → IsSmoothedEntryPair u X c i p c0 (Eo a b F) (M a b v)) (m : ℕ) (a b) (h : IsSmoothedEntryPair u X c i p c0 F v) :
    IsSmoothedEntryPair u X c i p c0 (TwistedTraceFormula.S.pw Eo m a b F) ((M ^ m) a b v) := by
  induction m generalizing a b with
  | zero =>
    simp only [TwistedTraceFormula.S.pw, pow_zero, Matrix.one_apply]
    split_ifs
    · exact h
    · exact h.zero
  | succ m ih =>
    simp only [TwistedTraceFormula.S.pw, pow_succ', Matrix.mul_apply, LinearMap.sum_apply, Module.End.mul_apply]
    exact h.sum cy _ fun t => hE _ _ _ _ (ih t b)
theorem IsSmoothedEntryPair.isSmoothedEntryPair_trace_pow (cy : ∀ y, Continuous fun x => c (x, y)) {M : Matrix (Fin (n + 1)) (Fin (n + 1)) (Module.End ℂ (V (πL u i) c0))}
    {Eo : Fin (n + 1) → Fin (n + 1) → (AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ) → (AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ)}
    (hE : ∀ a b F v, IsSmoothedEntryPair u X c i p c0 F v → IsSmoothedEntryPair u X c i p c0 (Eo a b F) (M a b v)) (m : ℕ) (h : IsSmoothedEntryPair u X c i p c0 F v) :
    IsSmoothedEntryPair u X c i p c0 (TwistedTraceFormula.S.gelfandInvariantTrace Eo m F) ((M ^ m).trace v) := by
  simp only [TwistedTraceFormula.S.gelfandInvariantTrace, Matrix.trace, Matrix.diag, LinearMap.sum_apply]
  exact h.sum cy _ fun t => h.pw cy hE m t t
theorem IsSmoothedEntryPair.eH (cy : ∀ y, Continuous fun x => c (x, y)) (s : ℂ) (a b) (h : IsSmoothedEntryPair u X c i p c0 F v) :
    IsSmoothedEntryPair u X c i p c0 (TwistedTraceFormula.S.eH s (AutomorphicRepresentationsGL.jC i) a b F) ((1 / 2 : ℂ) • (LieAlgebraAction (πL u i) c0 (Matrix.single a b 1) v + s • LieAlgebraAction (πL u i) c0 (Complex.I • Matrix.single a b 1) v)) :=
  (((h.lie cy _).add cy ((h.lie cy _).smul s)).smul _)
theorem IsSmoothedEntryPair.hol (cy : ∀ y, Continuous fun x => c (x, y)) (a b F v) (h : IsSmoothedEntryPair u X c i p c0 F v) :
    IsSmoothedEntryPair u X c i p c0 (TwistedTraceFormula.S.eH (-Complex.I) (AutomorphicRepresentationsGL.jC i) a b F) (holomorphicPartMatrix (A := Module.End ℂ (V (πL u i) c0)) (LieAlgebraAction (πL u i) c0) a b v) := by
  have := h.eH cy (-Complex.I) a b
  convert this using 1
  simp [holomorphicPartMatrix, sub_eq_add_neg]
  module
theorem IsSmoothedEntryPair.anti (cy : ∀ y, Continuous fun x => c (x, y)) (a b F v) (h : IsSmoothedEntryPair u X c i p c0 F v) :
    IsSmoothedEntryPair u X c i p c0 (TwistedTraceFormula.S.eH Complex.I (AutomorphicRepresentationsGL.jC i) a b F) (antiholomorphicPartMatrix (A := Module.End ℂ (V (πL u i) c0)) (LieAlgebraAction (πL u i) c0) a b v) := by
  have := h.eH cy Complex.I a b
  convert this using 1
  simp [antiholomorphicPartMatrix]
end rel
end EntryPairDerivative
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev)
open LocallySymmetricDeRham.CodifferentialOrthogonal LocallySymmetricDeRham.CasimirKillsHarmonicCochain AutomorphicCohomology.ConvolutionKernelAdjoint AutomorphicCohomology.ClassInnerProductCutoff AutomorphicCohomology.RegularClassVectors AutomorphicCohomology.SmoothRightDerivative AutomorphicCohomology.ConvolutionPairLinearity AutomorphicCohomology.GelfandInvariantCochain AutomorphicCohomology.EntryPairDerivative
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
namespace AutomorphicCohomology
namespace GelfandConvolutionEigen
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} [LG (GiN E n)] [LG (GfN E n)] {l : GeneralLinearWeight E (n + 1)}
theorem entry_mem_casimir_eigenspace (u : GeneralLinearDatum l) {x : Finset (ιN E n) × l.δN → SmoothVectorEstimates.SmoothVectors₄ (SymmetricSpaceGL E n) (piL u.d.g)} (hx : x ∈ SmoothVectorEstimates.SmoothInvariantCochains (piL u.d.g) u.w)
    (d0 : SmoothVectorEstimates.dd (piL u.d.g) u.w x = 0) (s0 : SmoothVectorEstimates.ds (piL u.d.g) u.w x = 0) (i : (A0 E n).I) (p) :
    (x p).1 ∈ SmoothVectorEstimates.WeakCasimirEigenspace (complexGLSymmetricSpace (n + 1)) (πL u i) (u.c i).cas := by
  have h := LaplacianCasimirEntries.casimir_entry_of_harmonic hx d0 s0 i p
  have r := SmoothVectorEstimates.CasimirAdjointGraph.sm (UnitaryBaseChange.Sw.ent i (x p))
  rw [h] at r
  exact r
theorem rr_congr_of_eq {u : GeneralLinearDatum l} {X : Finset (ιN E n) × l.δN → QuotientL2Space u.d.g} {c : Frm (GiN E n) (GfN E n) (ιN E n) l.δN} {i p} {c0 : ℝ}
    {F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ} {v v' : V (πL u i) c0} (h : IsSmoothedEntryPair u X c i p c0 F v) (e : v = v') : IsSmoothedEntryPair u X c i p c0 F v' := e ▸ h
section G
variable (u : GeneralLinearDatum l) {c : Frm (GiN E n) (GfN E n) (ιN E n) l.δN} {x : Finset (ιN E n) × l.δN → SmoothVectorEstimates.SmoothVectors₄ (SymmetricSpaceGL E n) (piL u.d.g)}
  (hX : IsFunctionClass u.d.g (SmoothVectorEstimates.val x) c) (hR : RegularClass (SymmetricSpaceGL E n) u.d.g (SmoothVectorEstimates.val x) c (SmoothVectorEstimates.val x) c) (cy : ∀ y, Continuous fun z => c (z, y))
  (i : (A0 E n).I) (dW : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ[ℝ] Matrix (l.f i) (l.f i) ℂ) (hw : ∀ Z, (u.c i).dW Z = dW Z.1)
  (hL : IsRealLieHom (A := Matrix _ _ ℂ) dW) (lam lam' : Fin (n + 1) → ℂ)
  (v : ∀ m, ((-(holomorphicPartMatrix (A := Matrix _ _ ℂ) dW)ᵀ) ^ m).trace = UnitaryWhittaker.pp lam m • 1 ∧ ((-(antiholomorphicPartMatrix (A := Matrix _ _ ℂ) dW)ᵀ) ^ m).trace = UnitaryWhittaker.pp lam' m • 1)
include hX hR cy hw hL v in
theorem gelfand_trace_eigen (xV : Finset (Sy.ιP (n + 1)) × l.f i → V (πL u i) (u.c i).cas) (hxs : SmoothCochain (πL u i) (u.c i).cas xV ∈ SmoothVectorEstimates.SmoothInvariantCochains (πL u i) (u.c i))
    (q) (p) (hv : (xV q).1.1 = SmoothVectorEstimates.val x p) (m : ℕ) :
    TwistedTraceFormula.S.gelfandInvariantTrace (TwistedTraceFormula.S.eH (-Complex.I) (AutomorphicRepresentationsGL.jC i)) m (fun z => c (u.d.g.e z) p) = UnitaryWhittaker.pp lam m • (fun z => c (u.d.g.e z) p) ∧
    TwistedTraceFormula.S.gelfandInvariantTrace (TwistedTraceFormula.S.eH Complex.I (AutomorphicRepresentationsGL.jC i)) m (fun z => c (u.d.g.e z) p) = UnitaryWhittaker.pp lam' m • (fun z => c (u.d.g.e z) p) := by
  have r0 : IsSmoothedEntryPair u (SmoothVectorEstimates.val x) c i p (u.c i).cas (fun z => c (u.d.g.e z) p) (xV q) := ⟨_, _, hR, rfl, hv⟩
  obtain ⟨g1, g2⟩ := gelfand_invariants_casimir_eigenspace (πL u i) (u.c i).cas (u.c i) dW hw rfl hL lam lam' v xV hxs m q
  constructor
  · exact (rr_congr_of_eq (r0.isSmoothedEntryPair_trace_pow cy (IsSmoothedEntryPair.hol cy) m) g1).inj hX (r0.smul _)
  · exact (rr_congr_of_eq (r0.isSmoothedEntryPair_trace_pow cy (IsSmoothedEntryPair.anti cy) m) g2).inj hX (r0.smul _)
include hX hR cy hw hL v in
theorem gelfand_invariant_on_entry (hx : x ∈ SmoothVectorEstimates.SmoothInvariantCochains (piL u.d.g) u.w) (d0 : SmoothVectorEstimates.dd (piL u.d.g) u.w x = 0) (s0 : SmoothVectorEstimates.ds (piL u.d.g) u.w x = 0) (p) (m : ℕ) :
    TwistedTraceFormula.S.gelfandInvariantTrace (TwistedTraceFormula.S.eH (-Complex.I) (AutomorphicRepresentationsGL.jC i)) m (fun z => c (u.d.g.e z) p) = UnitaryWhittaker.pp lam m • (fun z => c (u.d.g.e z) p) ∧
    TwistedTraceFormula.S.gelfandInvariantTrace (TwistedTraceFormula.S.eH Complex.I (AutomorphicRepresentationsGL.jC i)) m (fun z => c (u.d.g.e z) p) = UnitaryWhittaker.pp lam' m • (fun z => c (u.d.g.e z) p) := by
  obtain ⟨e0, he⟩ : ∃ e0, UnitaryBaseChange.Sw.eJ e0 = p := ⟨_, Equiv.apply_symm_apply _ _⟩
  have ee : UnitaryBaseChange.Sw.eJ (Function.update e0 i (e0 i)) = p := by rw [Function.update_eq_self]; exact he
  exact gelfand_trace_eigen u hX hR cy i dW hw hL lam lam' v
    (fun q => ⟨UnitaryBaseChange.Sw.slS (S := fun _ : (A0 E n).I => complexGLSymmetricSpace (n + 1)) (s := -1) (hs := Or.inr rfl) (hS := generalLinearSymmetricSpace_sign (n + 1) _) (δ := l.f) x i e0 q,
      entry_mem_casimir_eigenspace u hx d0 s0 i _⟩) (UnitaryBaseChange.Sw.slice_mem_cochains hx i e0) (e0 i) p (congrArg (fun q => (x q).1) ee) m
end G
end GelfandConvolutionEigen
open GelfandConvolutionEigen in
theorem gelfandActionOfCasimir_holds : GelfandActionOfCasimir := by
  intro _ hEP hCalc hSmoo E _ _ n _ _ l u L ψ hL hf h1 h2 hsq hΦ p τ hc k
  have cy : ∀ y, Continuous fun x => ψ (x, y) := fun y => (hf.2 y).cont
  have cc : Continuous ψ := (hCalc _ _ _ _ _ _ (SymmetricSpaceGL E n) u.w u.finiteAdelicGLGroupData u.Γ L).2.2.1 hL ψ ⟨hf.1, cy⟩
  obtain ⟨x, hx, d0, s0, hX, hR⟩ := exists_x (g := u.d.g) u.w hf cc h1 h2 hsq hΦ
  obtain ⟨i, hi⟩ : ∃ i : (A0 E n).I, i = ⟨_, hc⟩ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ := KroneckerCoefficientDerivative.exD (d := l.dN i) (e := l.dN' i) (l.hw i).1 (l.hw' i).1 l.ex
  have G := gelfand_invariant_on_entry u hX hR cy i D (fun Z => (KroneckerCoefficientDerivative.dW_eq_dV (l.hw i).1 (l.hw' i).1 l.ex (u.c i) (u.cW i) Z).trans (hD _).symm)
    (KroneckerCoefficientDerivative.lieD (l.hw i).1 (l.hw' i).1 l.ex hD) _ _ (GelfandInvariantValues.gelfand_invariant_values (l.hw i) (l.hw' i) hD) hx d0 s0 p k
  have hj : AutomorphicRepresentationsGL.jC (K := E) (ι := Fin (n + 1)) i = AutomorphicRepresentationsGL.jC ⟨_, hc⟩ := by rw [hi]
  rw [hj] at G
  by_cases ht : τ = (InfinitePlace.mk τ).embedding
  · rw [if_pos ht]
    have e : AutomorphicRepresentationsGL.coE i = τ := by rw [hi]; exact ht.symm
    rw [e] at G
    exact G.1
  · rw [if_neg ht]
    have e : ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i) = τ := by
      rw [hi]
      rcases InfinitePlace.embedding_mk_eq τ with h | h
      · exact absurd h.symm ht
      · show ComplexEmbedding.conjugate (InfinitePlace.mk τ).embedding = τ
        rw [h]
        exact star_star τ
    rw [e] at G
    exact G.2
end AutomorphicCohomology
end
end
