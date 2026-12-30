import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Functoriality.SmallRank.HarmonicAnalysis.BumpFunctions.InvariantCutoff
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyGL2.ThreeTermRecurrence
import Gln.Functoriality.SmallRank.RealGroups.RelativeLieCohomology.CasimirKillsHarmonic
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.GroupCohomology.TwistedAcyclicity
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.ContinuousRepresentatives
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.FlatFrame
import Gln.Functoriality.SmallRank.HarmonicAnalysis.BumpFunctions.UnitaryConjugationInvariant
import Gln.Reciprocity.RegularWeight.RealGroups.ComplexPlace.MatrixCoefficients
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.ParabolicSubgroups
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker InnerProductSpace Pointwise
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
open LocallySymmetricDeRham.CodifferentialOrthogonal (FiniteHilbertPower QuotientL2Space rightTranslateL2 matOp mOp_apply inner_hc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace SquareIntegrableClasses
section B
variable {G Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (g : Glob G Gf) {J : Type} [Fintype J] [DecidableEq J]
abbrev SquareIntegrableForms (J : Type) [Fintype J] (g : Glob G Gf) : Type := FiniteHilbertPower J (QuotientL2Space g)
def IsFormClass (X : SquareIntegrableForms J g) (c : G × Gf → J → ℂ) : Prop :=
  ∀ P, ∃ φ : C2S g.Γ g.μ g.D ∅, jH (hSig0 g) φ = X P ∧ ∀ x, φ.1 x = c (g.e x) P
theorem exists_cls {c : G × Gf → J → ℂ} (hc : Continuous c) (hi : ∀ γ ∈ latticeImage g, ∀ x, c (γ * x) = c x)
    (hb : ∃ C, ∀ x, ‖c x‖ ≤ C) : ∃ X : SquareIntegrableForms J g, IsFormClass g X c := by
  obtain ⟨C, hC⟩ := hb
  have : IsFiniteMeasure (g.μ.restrict g.D) := ⟨by simpa using g.vol⟩
  have m : ∀ P, (fun x => c (g.e x) P) ∈ C2S g.Γ g.μ g.D ∅ := fun P => by
    have ct : Continuous fun x => c (g.e x) P := (continuous_apply P).comp (hc.comp g.e.continuous)
    refine ⟨ct, fun γ hγ x => ?_, ?_, fun U hU => hU.elim⟩
    · show c (g.e (γ * x)) P = c (g.e x) P
      rw [map_mul, hi _ (LocallySymmetricDeRham.CodifferentialOrthogonal.e_mem g hγ)]
    · exact MemLp.of_bound ct.aestronglyMeasurable C (.of_forall fun x => (norm_le_pi_norm _ P).trans (hC _))
  exact ⟨WithLp.toLp 2 fun P => jH (hSig0 g) ⟨_, m P⟩, fun P => ⟨⟨_, m P⟩, rfl, fun _ => rfl⟩⟩
theorem IsFormClass.uniq {X X' : SquareIntegrableForms J g} {c : G × Gf → J → ℂ} (h : IsFormClass g X c) (h' : IsFormClass g X' c) : X = X' := by
  ext P
  obtain ⟨φ, a, b⟩ := h P
  obtain ⟨φ', a', b'⟩ := h' P
  rw [← a, ← a', show φ = φ' from Subtype.ext (funext fun x => (b x).trans (b' x).symm)]
theorem IsFormClass.inj {X : SquareIntegrableForms J g} {c c' : G × Gf → J → ℂ} (h : IsFormClass g X c) (h' : IsFormClass g X c') : c = c' := by
  funext x
  ext P
  obtain ⟨φ, a, b⟩ := h P
  obtain ⟨φ', a', b'⟩ := h' P
  have := hilbertEmbedding_injective (hSig0 g) g.hD (a.trans a'.symm)
  have e := congrFun (congrArg Subtype.val this) (g.e.symm x)
  rw [b, b'] at e
  simpa using e
theorem inner_cls {X X' : SquareIntegrableForms J g} {c c' : G × Gf → J → ℂ} (h : IsFormClass g X c) (h' : IsFormClass g X' c') :
    ⟪X', X⟫_ℂ = ∫ x in g.D, ∑ p, c (g.e x) p * conj (c' (g.e x) p) ∂g.μ := by
  rw [inner_hc]
  choose φ a b using h
  choose φ' a' b' using h'
  have i : ∀ P, Integrable (fun x => (φ P).1 x * conj ((φ' P).1 x)) (g.μ.restrict g.D) := fun P =>
    ((φ P).2.2.2.1).integrable_mul ((φ' P).2.2.2.1).star
  rw [integral_finsetSum _ fun P _ => ?_]
  · refine Finset.sum_congr rfl fun P _ => ?_
    rw [← a, ← a', inner_toL2_eq_setIntegral]
    simp only [b, b']
  · refine (i P).congr (.of_forall fun x => ?_)
    simp only [b, b']
theorem cls_mOp {X : SquareIntegrableForms J g} {c : G × Gf → J → ℂ} (h : IsFormClass g X c) (M : Matrix J J ℂ) (j : g.H) :
    IsFormClass g (matOp M (rightTranslateL2 g j) X) fun x P => ∑ Q, M P Q * c (x * g.e j) Q := by
  intro P
  choose φ a b using h
  refine ⟨∑ Q, M P Q • rtL (hSig0 g) j (φ Q), ?_, fun x => ?_⟩
  · simp only [map_sum, map_smul, mOp_apply, ← a]
    exact Finset.sum_congr rfl fun Q _ => by rw [π0_j (hSig0 g) g.hD]
  · rw [Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun Q _ => ?_
    show M P Q * (φ Q).1 (x * j) = _
    rw [b, map_mul]
theorem cls_add {X X' : SquareIntegrableForms J g} {c c' : G × Gf → J → ℂ} (h : IsFormClass g X c) (h' : IsFormClass g X' c') : IsFormClass g (X + X') (c + c') := by
  intro P
  obtain ⟨φ, a, b⟩ := h P
  obtain ⟨φ', a', b'⟩ := h' P
  refine ⟨φ + φ', ?_, fun x => ?_⟩
  · rw [map_add, a, a']
    rfl
  · show φ.1 x + φ'.1 x = _
    rw [b, b']
    rfl
theorem cls_smul {X : SquareIntegrableForms J g} {c : G × Gf → J → ℂ} (h : IsFormClass g X c) (s : ℂ) : IsFormClass g (s • X) (s • c) := by
  intro P
  obtain ⟨φ, a, b⟩ := h P
  refine ⟨s • φ, ?_, fun x => ?_⟩
  · rw [map_smul, a]
    rfl
  · show s * φ.1 x = _
    rw [b]
    rfl
theorem cls_zero : IsFormClass g (0 : SquareIntegrableForms J g) 0 := fun P => ⟨0, by simp, fun x => rfl⟩
end B
end SquareIntegrableClasses
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
open LocallySymmetricDeRham.CodifferentialOrthogonal (matOp rightTranslateL2)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace HarmonicProjectionStatements
def HarmonicComponentOfEigenclass : Prop := DeRhamInputs → ForAllCoefficientSystems fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w => ∀ g : Glob G Gf, g.SmoothedCuspFormsBounded₃ S →
  ∀ (L : ArithmeticGroupCohomology.Level ℂ Gf), OpenLev L → IsCompact (L.K : Set Gf) → ∀ (X : Type) (t : X → MonoidAlgebra ℂ Gf) (θ : X → ℂ) k c,
    (∀ x, t x ∈ L.hecke) → Form w (latticeImage g) L c → HasFormDegree k c → dExt w c = 0 → HasCompactSupportModLattice (latticeImage g) c →
    (∀ x, ∃ b, Form w (latticeImage g) L b ∧ HasCompactSupportModLattice (latticeImage g) b ∧ heckeActionForm (t x) c - θ x • c = dExt w b) →
    ∃ ψ, Form w (latticeImage g) L ψ ∧ HasFormDegree k ψ ∧ dExt w ψ = 0 ∧ dCod w ψ = 0 ∧ SqI g ψ ∧ (∀ x, heckeActionForm (t x) ψ = θ x • ψ) ∧
      (∀ V, IsOpen V → (S.K : Set G) ⊆ V → ∃ Φ, EulerPoincareKernel S g.μG Φ ∧ (∀ x ∉ V, Φ x = 0) ∧ formSmoothing w g.μG Φ ψ = ψ) ∧
      ∀ c', Form w (latticeImage g) L c' → HasCompactSupportModLattice (latticeImage g) c' → dCod w c' = 0 → formInnerProduct g ψ c' = formInnerProduct g c c'
def CuspidalPartHarmonic : Prop := DeRhamInputs → ForAllHarmonicModules fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w g M i => ∀ h, HarmonicRepresentatives w g i h →
  ∀ (L : ArithmeticGroupCohomology.Level ℂ Gf), OpenLev L → IsCompact (L.K : Set Gf) → ∀ (X : Type) (t : X → MonoidAlgebra ℂ Gf) (θ : X → ℂ) k ψ,
    (∀ x, t x ∈ L.hecke) → Form w (latticeImage g) L ψ → HasFormDegree k ψ → dExt w ψ = 0 → dCod w ψ = 0 → SqI g ψ →
    (∀ x, heckeActionForm (t x) ψ = θ x • ψ) → (∃ Φ, EulerPoincareKernel S g.μG Φ ∧ formSmoothing w g.μG Φ ψ = ψ) →
    ∃ y, IsIsotypicVector L M y ∧ HasFormDegree k (h y) ∧ SqI g (h y) ∧ IsOrthogonalToCuspForms g (ψ - h y) ∧ ∀ x, M.π.asAlgebraHom (t x) y = θ x • y
def WeakHarmonicRegularity : Prop := DeRhamInputs → ForAllCoefficientSystems fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w => ∀ g : Glob G Gf, g.SmoothedCuspFormsBounded₃ S →
  ∀ (L : ArithmeticGroupCohomology.Level ℂ Gf), OpenLev L → IsCompact (L.K : Set Gf) → ∀ X : SquareIntegrableClasses.SquareIntegrableForms (Finset ι × δ) g,
    (∀ u : L.K, matOp 1 (rightTranslateL2 g (g.j2 u)) X = (L.χ u : ℂ) • X) →
    (∀ k ∈ S.K, matOp (complexify₂ (Lam (S.adp k)) ⊗ₖ w.W k) (rightTranslateL2 g (g.j1 k)) X = X) →
    (∀ b Y, Form w (latticeImage g) L b → HasCompactSupportModLattice (latticeImage g) b → SquareIntegrableClasses.IsFormClass g Y (dExt w b) ∨ SquareIntegrableClasses.IsFormClass g Y (dCod w b) → ⟪Y, X⟫_ℂ = 0) →
    ∃ ψ, SquareIntegrableClasses.IsFormClass g X ψ ∧ Form w (latticeImage g) L ψ ∧ dExt w ψ = 0 ∧ dCod w ψ = 0 ∧
      ∀ V, IsOpen V → (S.K : Set G) ⊆ V → ∃ Φ, EulerPoincareKernel S g.μG Φ ∧ (∀ x ∉ V, Φ x = 0) ∧ formSmoothing w g.μG Φ ψ = ψ
end HarmonicProjectionStatements
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
open LocallySymmetricDeRham.CodifferentialOrthogonal (FiniteHilbertPower QuotientL2Space rightTranslateL2 matOp mOp_apply inner_hc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ClassMapInnerProduct
section H
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {V : Submodule ℂ E}
theorem cl_map (A : E →L[ℂ] E) (hA : ∀ v ∈ V, A v ∈ V) : ∀ v ∈ Vᗮᗮ, A v ∈ Vᗮᗮ := by
  rw [Submodule.orthogonal_orthogonal_eq_closure]
  intro v hv
  have : V.topologicalClosure ≤ (V.topologicalClosure).comap (A : E →ₗ[ℂ] E) :=
    Submodule.topologicalClosure_minimal _ (fun v hv => V.le_topologicalClosure (hA v hv))
      (V.isClosed_topologicalClosure.preimage A.continuous)
  exact this hv
theorem cl_ker (A : E →L[ℂ] E) (hA : ∀ v ∈ V, A v = 0) : ∀ v ∈ Vᗮᗮ, A v = 0 := by
  rw [Submodule.orthogonal_orthogonal_eq_closure]
  intro v hv
  have : V.topologicalClosure ≤ LinearMap.ker (A : E →ₗ[ℂ] E) :=
    Submodule.topologicalClosure_minimal _ (fun v hv => hA v hv) A.isClosed_ker
  exact this hv
theorem perp_zero {v : E} (h1 : v ∈ Vᗮ) (h2 : v ∈ Vᗮᗮ) : v = 0 :=
  inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 h2 v h1)
theorem perp_span {s : Set E} {F : E} (h : ∀ Y ∈ s, ⟪Y, F⟫_ℂ = 0) : F ∈ (Submodule.span ℂ s)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact inner_zero_left _
  | add x y _ _ a b => rw [inner_add_left, a, b, add_zero]
  | smul a x _ b => rw [inner_smul_left, b, mul_zero]
end H
section M
variable {G Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (g : Glob G Gf) {J : Type} [Fintype J] [DecidableEq J]
def mCL (M : Matrix J J ℂ) (T : QuotientL2Space g →L[ℂ] QuotientL2Space g) : SquareIntegrableClasses.SquareIntegrableForms J g →L[ℂ] SquareIntegrableClasses.SquareIntegrableForms J g where
  toFun := matOp M T
  map_add' x y := by ext P; simp [smul_add, Finset.sum_add_distrib]
  map_smul' s x := by ext P; simp [Finset.smul_sum, smul_comm s]
  cont := by
    show Continuous fun x : SquareIntegrableClasses.SquareIntegrableForms J g => WithLp.toLp 2 fun P => ∑ Q, M P Q • T (x Q)
    fun_prop
@[simp] theorem mCL_apply (M : Matrix J J ℂ) (T : QuotientL2Space g →L[ℂ] QuotientL2Space g) (x : SquareIntegrableClasses.SquareIntegrableForms J g) : mCL g M T x = matOp M T x := rfl
end M
section F
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] (g : Glob G Gf)
theorem innr_conj_symm (c c' : Frm G Gf ι δ) : formInnerProduct g c c' = conj (formInnerProduct g c' c) := by
  rw [formInnerProduct, formInnerProduct, ← integral_conj]
  congr 1
  funext x
  simp [map_sum, mul_comm]
theorem formInnerProduct_zero_left (c : Frm G Gf ι δ) : formInnerProduct g 0 c = 0 := by simp [formInnerProduct]
theorem inner_eq_innr_of_clsJ {X X' : SquareIntegrableClasses.SquareIntegrableForms (Finset ι × δ) g} {c c' : Frm G Gf ι δ} (h : SquareIntegrableClasses.IsFormClass g X c) (h' : SquareIntegrableClasses.IsFormClass g X' c') :
    ⟪X', X⟫_ℂ = formInnerProduct g c c' := SquareIntegrableClasses.inner_cls g h h'
theorem cpt_bdd {Γ : Subgroup (G × Gf)} {c : Frm G Gf ι δ} (hc : Continuous c) (hs : HasCompactSupportModLattice Γ c) (hi : ∀ γ ∈ Γ, ∀ x, c (γ * x) = c x) :
    ∃ C, ∀ x, ‖c x‖ ≤ C := by
  obtain ⟨Q, hQ, hQc⟩ := hs
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, fun x => ?_⟩
  by_cases h : c x = 0
  · rw [h, norm_zero]
    exact le_max_right _ _
  · obtain ⟨γ, hγ, q, hq, rfl⟩ := hQc x h
    rw [hi γ hγ]
    exact le_max_of_le_left (hC q hq)
end F
end ClassMapInnerProduct
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
open LocallySymmetricDeRham.CodifferentialOrthogonal (FiniteHilbertPower QuotientL2Space rightTranslateL2 matOp mOp_apply inner_hc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace DegreePartSpan
section H
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {V : Submodule ℂ E}
theorem ker_span {s : Set E} (B : E →L[ℂ] E) (h : ∀ Y ∈ s, B Y = 0) : ∀ v ∈ Submodule.span ℂ s, B v = 0 :=
  fun v hv => (Submodule.span_le (p := LinearMap.ker (B : E →ₗ[ℂ] E))).2 (fun Y hY => h Y hY) hv
theorem map_span {s : Set E} (B : E →L[ℂ] E) (h : ∀ Y ∈ s, B Y ∈ Submodule.span ℂ s) :
    ∀ v ∈ Submodule.span ℂ s, B v ∈ Submodule.span ℂ s :=
  fun v hv => (Submodule.span_le (p := (Submodule.span ℂ s).comap (B : E →ₗ[ℂ] E))).2 (fun Y hY => h Y hY) hv
theorem fix_of {x₀ ψ : E} (hp : x₀ - ψ ∈ Vᗮᗮ) (B : E →L[ℂ] E) (hV : ∀ v ∈ V, B v = 0) (h0 : B x₀ = 0) : B ψ = 0 := by
  have := ClassMapInnerProduct.cl_ker B hV _ hp
  rwa [map_sub, h0, zero_sub, neg_eq_zero] at this
theorem zero_of {x₀ ψ : E} (hp : x₀ - ψ ∈ Vᗮᗮ) (B : E →L[ℂ] E) (hV : ∀ v ∈ V, B v ∈ V) (h0 : B x₀ ∈ V) (hF : B ψ ∈ Vᗮ) :
    B ψ = 0 := by
  refine ClassMapInnerProduct.perp_zero hF ?_
  have a := ClassMapInnerProduct.cl_map B hV _ hp
  have b : B x₀ ∈ Vᗮᗮ := Submodule.le_orthogonal_orthogonal V h0
  have := sub_mem b a
  rwa [map_sub, sub_sub_cancel] at this
end H
section F
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] (g : Glob G Gf)
theorem heckeActionForm_apply (t : MonoidAlgebra ℂ Gf) (c : Frm G Gf ι δ) (x : G × Gf) :
    heckeActionForm t c x = ∑ s ∈ t.coeff.support, t.coeff s • c (x.1, x.2 * s) := by
  show ArithmeticGroupCohomology.transl _ t (fun y => c (x.1, y)) x.2 = t.coeff.sum fun s a => a • c (x.1, x.2 * s)
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s u hs hu =>
    rw [map_add, LinearMap.add_apply, Pi.add_apply, hs, hu, MonoidAlgebra.coeff_add]
    exact (Finsupp.sum_add_index' (h := fun s a => a • c (x.1, x.2 * s)) (fun _ => zero_smul _ _)
      (fun _ _ _ => add_smul _ _ _)).symm
  | single h a =>
    rw [ArithmeticGroupCohomology.transl_single, MonoidAlgebra.coeff_single]
    exact (Finsupp.sum_single_index (h := fun s a => a • c (x.1, x.2 * s)) (zero_smul _ _)).symm
theorem heckeActionForm_zero (t : MonoidAlgebra ℂ Gf) : heckeActionForm t (0 : Frm G Gf ι δ) = 0 := by
  funext x
  rw [heckeActionForm_apply]
  simp
theorem isFormClass_rightTranslate {X : SquareIntegrableClasses.SquareIntegrableForms (Finset ι × δ) g} {c : Frm G Gf ι δ} (h : SquareIntegrableClasses.IsFormClass g X c) (j : g.H) :
    SquareIntegrableClasses.IsFormClass g (matOp 1 (rightTranslateL2 g j) X) fun x => c (x * g.e j) := by
  have := SquareIntegrableClasses.cls_mOp g h 1 j
  convert this using 2
  funext P
  simp [Matrix.one_apply]
def hkC (t : MonoidAlgebra ℂ Gf) : SquareIntegrableClasses.SquareIntegrableForms (Finset ι × δ) g →L[ℂ] SquareIntegrableClasses.SquareIntegrableForms (Finset ι × δ) g :=
  ∑ s ∈ t.coeff.support, t.coeff s • ClassMapInnerProduct.mCL g 1 (rightTranslateL2 g (g.j2 s))
theorem clsJ_hkC_heck {X : SquareIntegrableClasses.SquareIntegrableForms (Finset ι × δ) g} {c : Frm G Gf ι δ} (h : SquareIntegrableClasses.IsFormClass g X c) (t : MonoidAlgebra ℂ Gf) :
    SquareIntegrableClasses.IsFormClass g (hkC g t X) (heckeActionForm t c) := by
  have e : heckeActionForm t c = ∑ s ∈ t.coeff.support, t.coeff s • fun x => c (x * g.e (g.j2 s)) := by
    funext x
    rw [heckeActionForm_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [LocallySymmetricDeRham.CodifferentialOrthogonal.e_j2', Prod.mul_def]
  rw [e, hkC, ContinuousLinearMap.sum_apply]
  induction t.coeff.support using Finset.induction_on with
  | empty => simpa using SquareIntegrableClasses.cls_zero g
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact SquareIntegrableClasses.cls_add g (SquareIntegrableClasses.cls_smul g (isFormClass_rightTranslate g h _) _) ih
def dgC (k : ℕ) : SquareIntegrableClasses.SquareIntegrableForms (Finset ι × δ) g →L[ℂ] SquareIntegrableClasses.SquareIntegrableForms (Finset ι × δ) g :=
  ClassMapInnerProduct.mCL g (Matrix.diagonal fun p : Finset ι × δ => if p.1.card = k then (1 : ℂ) else 0) (rightTranslateL2 g 1)
theorem isFormClass_degreePart {X : SquareIntegrableClasses.SquareIntegrableForms (Finset ι × δ) g} {c : Frm G Gf ι δ} (h : SquareIntegrableClasses.IsFormClass g X c) (k : ℕ) :
    SquareIntegrableClasses.IsFormClass g (dgC g k X) (degreePart₂ k c) := by
  have := SquareIntegrableClasses.cls_mOp g h (Matrix.diagonal fun p : Finset ι × δ => if p.1.card = k then (1 : ℂ) else 0) 1
  convert this using 2
  all_goals first | rfl | (simp [Matrix.diagonal_apply]; rfl)
theorem degreePart₂_cpt {Γ : Subgroup (G × Gf)} {c : Frm G Gf ι δ} (h : HasCompactSupportModLattice Γ c) (k : ℕ) : HasCompactSupportModLattice Γ (degreePart₂ k c) := by
  obtain ⟨Q, hQ, hc⟩ := h
  refine ⟨Q, hQ, fun x hx => hc x fun e => hx ?_⟩
  funext p
  simp [degreePart₂, e]
theorem dpart_zero_dExt {S : Sym G A ι κ} (w : S.CoefficientSystem δ) (c : Frm G Gf ι δ) : degreePart₂ 0 (dExt w c) = 0 := by
  funext x p
  obtain ⟨P, a⟩ := p
  simp only [degreePart₂, Pi.zero_apply]
  split_ifs with h
  · rw [Finset.card_eq_zero] at h
    subst h
    have hne : ∀ (i : ι) (Q : Finset ι), ¬ (∅ = insert i Q) := fun i Q e => Finset.insert_ne_empty i Q e.symm
    simp [dExt, Matrix.mulVec, dotProduct, eps, Matrix.kroneckerMap_apply, hne]
  · rfl
end F
end DegreePartSpan
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
open LocallySymmetricDeRham.CodifferentialOrthogonal (FiniteHilbertPower QuotientL2Space rightTranslateL2 matOp mOp_apply inner_hc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace TotalProjection
theorem pTot_of (hR : HarmonicProjectionStatements.WeakHarmonicRegularity) : HarmonicProjectionStatements.HarmonicComponentOfEigenclass := by
  intro hIn0 G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w hl g hsm L hL hLc X t θ k c ht hc hd hcl hcs hev
  obtain ⟨hEP, hFlatFrameAtMovingPoint, hCalc, -⟩ := id hIn0
  obtain ⟨hC1, hC2, hC3, -, hC5⟩ := hCalc G A ι κ Gf δ S w hl (latticeImage g) L
  obtain ⟨hibp, -⟩ := hC5 g rfl hL
  have cont : ∀ b, Form w (latticeImage g) L b → Continuous b := fun b hb => hC3 hL b ⟨hb.1, fun y => (hb.2 y).cont⟩
  have ccls : ∀ b, Form w (latticeImage g) L b → HasCompactSupportModLattice (latticeImage g) b → ∃ Y, SquareIntegrableClasses.IsFormClass g Y b := fun b hb hs =>
    SquareIntegrableClasses.exists_cls g (cont b hb) hb.1.inv (ClassMapInnerProduct.cpt_bdd (cont b hb) hs hb.1.inv)
  set V : Submodule ℂ (SquareIntegrableClasses.SquareIntegrableForms (Finset ι × δ) g) := Submodule.span ℂ
    {Y | ∃ b, Form w (latticeImage g) L b ∧ HasCompactSupportModLattice (latticeImage g) b ∧ SquareIntegrableClasses.IsFormClass g Y (dExt w b)} with hV
  have gen : ∀ b Y, Form w (latticeImage g) L b → HasCompactSupportModLattice (latticeImage g) b → SquareIntegrableClasses.IsFormClass g Y (dExt w b) → Y ∈ V :=
    fun b Y hb hs hY => Submodule.subset_span ⟨b, hb, hs, hY⟩
  have perpV : ∀ f F, Form w (latticeImage g) L f → dCod w f = 0 → SquareIntegrableClasses.IsFormClass g F f → F ∈ Vᗮ := fun f F hf hf0 hF =>
    ClassMapInnerProduct.perp_span fun Y ⟨b, hb, hbs, hY⟩ => by
      rw [ClassMapInnerProduct.inner_eq_innr_of_clsJ g hF hY, ClassMapInnerProduct.innr_conj_symm, hibp b f hb hf (Or.inl hbs), hf0]
      simp [formInnerProduct]
  obtain ⟨x₀, hx₀⟩ := ccls c hc hcs
  obtain ⟨ψX, hP1, hP2⟩ := LocallySymmetricDeRham.CodifferentialOrthogonal.exists_P V x₀
  have lev : ∀ u : L.K, matOp 1 (rightTranslateL2 g (g.j2 u)) ψX = (L.χ u : ℂ) • ψX := by
    intro u
    set B := ClassMapInnerProduct.mCL g 1 (rightTranslateL2 g (g.j2 u)) - (L.χ u : ℂ) • ContinuousLinearMap.id ℂ (SquareIntegrableClasses.SquareIntegrableForms (Finset ι × δ) g) with hB0
    have hB : ∀ Y f, Form w (latticeImage g) L f → SquareIntegrableClasses.IsFormClass g Y f → B Y = 0 := fun Y f hf hY => by
      have a := DegreePartSpan.isFormClass_rightTranslate g hY (g.j2 u)
      have e : (fun x => f (x * g.e (g.j2 u))) = (L.χ u : ℂ) • f := by
        funext x
        rw [LocallySymmetricDeRham.CodifferentialOrthogonal.e_j2', show x * ((1 : G), (u : Gf)) = (x.1, x.2 * u) from Prod.ext (mul_one _) rfl]
        exact hf.1.lev u x
      rw [e] at a
      have := SquareIntegrableClasses.IsFormClass.uniq g a (SquareIntegrableClasses.cls_smul g hY _)
      simp [B, this]
    have := DegreePartSpan.fix_of hP2 B (DegreePartSpan.ker_span B fun Y ⟨b, hb, hbs, hY⟩ => hB Y _ (hC2 b hb).1 hY) (hB x₀ c hc hx₀)
    simpa [B, sub_eq_zero] using this
  have eqK : ∀ q ∈ S.K, matOp (complexify₂ (Lam (S.adp q)) ⊗ₖ w.W q) (rightTranslateL2 g (g.j1 q)) ψX = ψX := by
    intro q hq
    set B := ClassMapInnerProduct.mCL g (complexify₂ (Lam (S.adp q)) ⊗ₖ w.W q) (rightTranslateL2 g (g.j1 q)) -
      ContinuousLinearMap.id ℂ (SquareIntegrableClasses.SquareIntegrableForms (Finset ι × δ) g) with hB0
    have hB : ∀ Y f, Form w (latticeImage g) L f → SquareIntegrableClasses.IsFormClass g Y f → B Y = 0 := fun Y f hf hY => by
      have a := SquareIntegrableClasses.cls_mOp g hY (complexify₂ (Lam (S.adp q)) ⊗ₖ w.W q) (g.j1 q)
      have e : (fun x P => ∑ Q, (complexify₂ (Lam (S.adp q)) ⊗ₖ w.W q) P Q * f (x * g.e (g.j1 q)) Q) = f := by
        funext x P
        rw [LocallySymmetricDeRham.CodifferentialOrthogonal.e_j1', show x * ((q : G), (1 : Gf)) = (x.1 * q, x.2) from Prod.ext rfl (mul_one _)]
        exact congrFun (hf.1.eqK q hq x) P
      rw [e] at a
      have := SquareIntegrableClasses.IsFormClass.uniq g a hY
      simp [B, this]
    have := DegreePartSpan.fix_of hP2 B (DegreePartSpan.ker_span B fun Y ⟨b, hb, hbs, hY⟩ => hB Y _ (hC2 b hb).1 hY) (hB x₀ c hc hx₀)
    simpa [B, sub_eq_zero] using this
  have orth : ∀ b Y, Form w (latticeImage g) L b → HasCompactSupportModLattice (latticeImage g) b →
      SquareIntegrableClasses.IsFormClass g Y (dExt w b) ∨ SquareIntegrableClasses.IsFormClass g Y (dCod w b) → ⟪Y, ψX⟫_ℂ = 0 := by
    rintro b Y hb hbs (hY | hY)
    · exact (Submodule.mem_orthogonal V ψX).1 hP1 Y (gen b Y hb hbs hY)
    · have h1 : ⟪Y, x₀⟫_ℂ = 0 := by
        rw [ClassMapInnerProduct.inner_eq_innr_of_clsJ g hx₀ hY, ← hibp c b hc hb (Or.inr hbs), hcl]
        simp [formInnerProduct]
      have hYp := perpV _ Y (hC2 b hb).2.1 (hC2 b hb).2.2.2.1 hY
      have h2 : ⟪Y, x₀ - ψX⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).1 hP2 Y hYp
      rw [inner_sub_right, h1, zero_sub, neg_eq_zero] at h2
      exact h2
  obtain ⟨ψ, hψ, hψf, hψd, hψc, hψΦ⟩ := hR hIn0 G A ι κ Gf δ S w hl g hsm L hL hLc ψX lev eqK orth
  have deg : HasFormDegree k ψ := by
    set B := DegreePartSpan.dgC g k - ContinuousLinearMap.id ℂ (SquareIntegrableClasses.SquareIntegrableForms (Finset ι × δ) g) with hB0
    have dk : ∀ b, Form w (latticeImage g) L b → HasCompactSupportModLattice (latticeImage g) b → ∀ Y, SquareIntegrableClasses.IsFormClass g Y (dExt w b) → DegreePartSpan.dgC g k Y ∈ V := by
      intro b hb hbs Y hY
      have a := DegreePartSpan.isFormClass_degreePart g hY k
      rcases k with _ | j
      · rw [DegreePartSpan.dpart_zero_dExt] at a
        rw [SquareIntegrableClasses.IsFormClass.uniq g a (SquareIntegrableClasses.cls_zero g)]
        exact V.zero_mem
      · rw [← ((hC2 b hb).2.2.2.2.2.2.1 j).2.1] at a
        exact gen _ _ ((hC2 b hb).2.2.2.2.2.2.1 j).1 (DegreePartSpan.degreePart₂_cpt hbs j) a
    have hBV : ∀ v ∈ V, B v ∈ V := DegreePartSpan.map_span B fun Y ⟨b, hb, hbs, hY⟩ => by
      have : B Y = DegreePartSpan.dgC g k Y - Y := rfl
      rw [this]
      exact sub_mem (dk b hb hbs Y hY) (gen b Y hb hbs hY)
    have h0 : B x₀ = 0 := by
      have a := DegreePartSpan.isFormClass_degreePart g hx₀ k
      have e : degreePart₂ k c = c := by
        funext x p
        simp only [degreePart₂]
        split_ifs with h
        · rfl
        · exact (hd x p h).symm
      rw [e] at a
      have : B x₀ = DegreePartSpan.dgC g k x₀ - x₀ := rfl
      rw [this, SquareIntegrableClasses.IsFormClass.uniq g a hx₀, sub_self]
    have hdk : Form w (latticeImage g) L (degreePart₂ k ψ) ∧ dCod w (degreePart₂ k ψ) = 0 := by
      refine ⟨((hC2 ψ hψf).2.2.2.2.2.2.1 k).1, ?_⟩
      rcases k with _ | j
      · have : HasFormDegree 0 (degreePart₂ 0 ψ) := fun x p hp => by simp [degreePart₂, hp]
        exact (((hC2 _ ((hC2 ψ hψf).2.2.2.2.2.2.1 0).1).2.2.2.2.2.1 0) this).2.2 rfl
      · rw [((hC2 ψ hψf).2.2.2.2.2.2.1 j).2.2, hψc]
        funext x p
        simp [degreePart₂]
    have hF : B ψX ∈ Vᗮ := by
      obtain ⟨hf', -, hdC⟩ := hC1 ψ (degreePart₂ k ψ) (-1) hψf hdk.1
      have e : B ψX = (-1 : ℂ) • ψX + DegreePartSpan.dgC g k ψX := by
        show DegreePartSpan.dgC g k ψX - ψX = _
        rw [neg_one_smul, neg_add_eq_sub]
      rw [e]
      refine perpV _ _ hf' ?_ (SquareIntegrableClasses.cls_add g (SquareIntegrableClasses.cls_smul g hψ (-1)) (DegreePartSpan.isFormClass_degreePart g hψ k))
      rw [hdC, hψc, hdk.2, smul_zero, add_zero]
    have hz := DegreePartSpan.zero_of hP2 B hBV (by rw [h0]; exact V.zero_mem) hF
    have e1 : DegreePartSpan.dgC g k ψX = ψX := sub_eq_zero.1 hz
    have a := DegreePartSpan.isFormClass_degreePart g hψ k
    rw [e1] at a
    have e2 := SquareIntegrableClasses.IsFormClass.inj g a hψ
    intro x p hp
    rw [← e2]
    simp [degreePart₂, hp]
  have hk : ∀ x, heckeActionForm (t x) ψ = θ x • ψ := by
    intro x
    set B := DegreePartSpan.hkC g (t x) - θ x • ContinuousLinearMap.id ℂ (SquareIntegrableClasses.SquareIntegrableForms (Finset ι × δ) g) with hB0
    have hT := fun b (hb : Form w (latticeImage g) L b) => (hC2 b hb).2.2.2.2.2.2.2.1 (t x) (ht x)
    have hBV : ∀ v ∈ V, B v ∈ V := DegreePartSpan.map_span B fun Y ⟨b, hb, hbs, hY⟩ => by
      have a := DegreePartSpan.clsJ_hkC_heck g hY (t x)
      rw [← (hT b hb).2.1] at a
      have m := gen _ _ (hT b hb).1 ((hT b hb).2.2.2 hbs) a
      have : B Y = DegreePartSpan.hkC g (t x) Y - θ x • Y := rfl
      rw [this]
      exact sub_mem m (V.smul_mem _ (gen b Y hb hbs hY))
    have h0 : B x₀ ∈ V := by
      obtain ⟨b, hb, hbs, e⟩ := hev x
      have a := SquareIntegrableClasses.cls_add g (DegreePartSpan.clsJ_hkC_heck g hx₀ (t x)) (SquareIntegrableClasses.cls_smul g hx₀ (-θ x))
      have e' : heckeActionForm (t x) c + (-θ x) • c = dExt w b := by rw [← e, neg_smul, ← sub_eq_add_neg]
      rw [e'] at a
      have : B x₀ = DegreePartSpan.hkC g (t x) x₀ + (-θ x) • x₀ := by
        show DegreePartSpan.hkC g (t x) x₀ - θ x • x₀ = _
        rw [neg_smul, ← sub_eq_add_neg]
      rw [this]
      exact gen b _ hb hbs a
    have hF : B ψX ∈ Vᗮ := by
      obtain ⟨hhf, -, hhc, -⟩ := hT ψ hψf
      obtain ⟨hf', -, hdC⟩ := hC1 ψ (heckeActionForm (t x) ψ) (-θ x) hψf hhf
      have : B ψX = (-θ x) • ψX + DegreePartSpan.hkC g (t x) ψX := by
        show DegreePartSpan.hkC g (t x) ψX - θ x • ψX = _
        rw [neg_smul, neg_add_eq_sub]
      rw [this]
      refine perpV _ _ hf' ?_ (SquareIntegrableClasses.cls_add g (SquareIntegrableClasses.cls_smul g hψ _) (DegreePartSpan.clsJ_hkC_heck g hψ (t x)))
      rw [hdC, hhc, hψc, DegreePartSpan.heckeActionForm_zero, smul_zero, add_zero]
    have hz := DegreePartSpan.zero_of hP2 B hBV h0 hF
    have e1 : DegreePartSpan.hkC g (t x) ψX = θ x • ψX := sub_eq_zero.1 hz
    have a := DegreePartSpan.clsJ_hkC_heck g hψ (t x)
    rw [e1] at a
    exact SquareIntegrableClasses.IsFormClass.inj g a (SquareIntegrableClasses.cls_smul g hψ _)
  have sq : SqI g ψ := by
    refine MeasureTheory.memLp_pi_iff.2 fun p => ?_
    obtain ⟨φ, -, e⟩ := hψ p
    have := φ.2.2.2.1
    convert this using 1
    funext x
    exact (e x).symm
  refine ⟨ψ, hψf, deg, hψd, hψc, sq, hk, hψΦ, fun c' hc' hcs' hcc' => ?_⟩
  obtain ⟨X', hX'⟩ := ccls c' hc' hcs'
  have hXp := perpV c' X' hc' hcc' hX'
  have h2 : ⟪X', x₀ - ψX⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).1 hP2 X' hXp
  rw [inner_sub_right, sub_eq_zero] at h2
  rw [← ClassMapInnerProduct.inner_eq_innr_of_clsJ g hψ hX', ← ClassMapInnerProduct.inner_eq_innr_of_clsJ g hx₀ hX', h2]
end TotalProjection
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
namespace HarmonicProjection
theorem harmonicProjection_of_component (hT : HarmonicProjectionStatements.HarmonicComponentOfEigenclass) (hP : HarmonicProjectionStatements.CuspidalPartHarmonic) : HarmonicProjection₂ := by
  intro hIn0 G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w hl g M i hsm hH h hh L hL hLc X t θ k c ht hc hd hcl hcs hev
  obtain ⟨hEP, hFlatFrameAtMovingPoint, hCalc, hFlow, hSmoo, hCut, hDecC, hDual, hHR, hHodge⟩ := id hIn0
  obtain ⟨ψt, hf, hdg, hd1, hd2, hsq, hek, hΦ, hinn⟩ :=
    hT hIn0 G A ι κ Gf δ S w hl g hsm L hL hLc X t θ k c ht hc hd hcl hcs hev
  obtain ⟨h₀, hrep, -, -, ⟨V, hVo, hKV, hV⟩, -, hIso, hHk, -⟩ := hHR hEP hCalc hSmoo G A ι κ Gf δ S w hl g M i hsm hH
  have eh : h₀ = h := by
    ext y : 1
    funext x p
    exact congrFun (LocallySymmetricDeRham.ArchimedeanCentralAction.reprUniq (hrep.rep y p) (hh.rep y p)) x
  subst eh
  obtain ⟨Φ, hEPΦ, hΦV, hΦψ⟩ := hΦ V hVo hKV
  obtain ⟨y, hiso, hdy, hsqy, hperp, hey⟩ :=
    hP hIn0 G A ι κ Gf δ S w hl g M i hsm hH h₀ hrep L hL hLc X t θ k ψt ht hf hdg hd1 hd2 hsq hek ⟨Φ, hEPΦ, hΦψ⟩
  have hfy : Form w (latticeImage g) L (h₀ y) := (hIso L y).1 hiso
  obtain ⟨hf', hdE, hdC⟩ := (hCalc G A ι κ Gf δ S w hl (latticeImage g) L).1 (h₀ y) ψt (-1) hfy hf
  have e1 : (-1 : ℂ) • h₀ y + ψt = ψt - h₀ y := by rw [neg_one_smul, neg_add_eq_sub]
  rw [e1] at hf' hdE hdC
  have form0 : ∀ c, Form w (latticeImage g) L c → IsContinuousEquivariantForm w (latticeImage g) L c := fun c hc => ⟨hc.1, fun y => (hc.2 y).cont⟩
  refine ⟨y, ψt - h₀ y, hiso, hdy, hf', ?_, ?_, ?_, ?_, hperp, fun x => ⟨?_, hey x⟩, ⟨Φ, hEPΦ, ?_⟩,
    fun c' hc' hcs' hcc' => ?_⟩
  · intro x p hp
    simp [hdg x p hp, hdy x p hp]
  · rw [hdE, hd1, (hrep.cl y).1, smul_zero, add_zero]
  · rw [hdC, hd2, (hrep.cl y).2, smul_zero, add_zero]
  · exact hsq.sub hsqy
  · have e2 : heckeActionForm (t x) (h₀ y) = θ x • h₀ y := by rw [← hHk, hey x, map_smul]
    have lin : ∀ a b : Frm G Gf ι δ, heckeActionForm (t x) (a - b) = heckeActionForm (t x) a - heckeActionForm (t x) b := fun a b => by
      funext z
      exact congrFun (map_sub (ArithmeticGroupCohomology.transl _ (t x)) (fun y => a (z.1, y)) (fun y => b (z.1, y))) z.2
    rw [lin, hek x, e2, smul_sub]
  · have hs1 := ((@hSmoo G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w hl g.μG g.hG).1 Φ hEPΦ (latticeImage g) L).1
    have e3 := (hs1 (h₀ y) (form0 _ hfy)).2.2.2.2 ψt (-1) (form0 _ hf)
    rw [e1] at e3
    rw [e3, hΦψ, hV Φ hEPΦ hΦV y, e1]
  · rw [show h₀ y + (ψt - h₀ y) = ψt by abel]
    exact hinn c' hc' hcs' hcc'
theorem harmonicProjection_of_regularity (hR : HarmonicProjectionStatements.WeakHarmonicRegularity) (hP : HarmonicProjectionStatements.CuspidalPartHarmonic) : HarmonicProjection₂ := harmonicProjection_of_component (TotalProjection.pTot_of hR) hP
end HarmonicProjection
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker InnerProductSpace Pointwise
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
open LocallySymmetricDeRham.CodifferentialOrthogonal LocallySymmetricDeRham.CasimirKillsHarmonicCochain
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AutomorphicCohomology
namespace ConvolutionKernelAdjoint
section B
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {g : Glob G Gf}
  {J : Type} [Fintype J] [DecidableEq J]
variable (g) in
def KernelCochainOperator (K : J → J → G → ℂ) (Y : J → QuotientL2Space g) : J → QuotientL2Space g := fun p => ∑ q, smoothingOp g (K p q) (Y q)
def cvK (μ : Measure G) (K : J → J → G → ℂ) (c : G × Gf → J → ℂ) : G × Gf → J → ℂ :=
  fun x p => ∑ q, ∫ z, K p q z * c (x.1 * z, x.2) q ∂μ
variable (g) in
def IsFunctionClass (Y : J → QuotientL2Space g) (c : G × Gf → J → ℂ) : Prop :=
  ∀ P, ∃ φ : C2S g.Γ g.μ g.D ∅, jH (hSig0 g) φ = Y P ∧ ∀ x, φ.1 x = c (g.e x) P
variable (S) in
structure IsSmoothCompactKernel (K : J → J → G → ℂ) : Prop where
  sm : ∀ p q, IsLocallySmoothRestriction S.toLG (K p q)
  cs : ∀ p q, HasCompactSupport (K p q)
theorem IsSmoothCompactKernel.cont {K : J → J → G → ℂ} (h : IsSmoothCompactKernel S K) (p q) : Continuous (K p q) := (h.sm p q).cont
theorem isFunctionClass_kernelCochainOperator {K : J → J → G → ℂ} (hc : ∀ p q, Continuous (K p q)) (hs : ∀ p q, HasCompactSupport (K p q))
    {Y : J → QuotientL2Space g} {c : G × Gf → J → ℂ} (h : IsFunctionClass g Y c) : IsFunctionClass g (KernelCochainOperator g K Y) (cvK g.μG K c) := by
  have := g.hG
  intro P
  choose φ a b using h
  choose m e using fun Q => integral_smul_rep_jH_eq_jH_conv (hSig0 g) g.hD g.μG (j1_cont g) (hc P Q) (hs P Q) (φ Q)
  refine ⟨∑ Q, ⟨_, m Q⟩, ?_, fun x => ?_⟩
  · simp only [map_sum, KernelCochainOperator, ← e, ← a]
    rfl
  · rw [Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun Q _ => ?_
    show ∫ z, K P Q z * (φ Q).1 (x * g.j1 z) ∂g.μG = _
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [b, e_j1]
theorem smooth_kernelConvolution {K : J → J → G → ℂ} (hk : IsSmoothCompactKernel S K) {c : G × Gf → J → ℂ} (hγ : ∀ y, Continuous fun x => c (x, y)) (y : Gf) :
    IsLocallySmoothRestriction S.toLG fun x => cvK g.μG K c (x, y) := by
  have := g.hG
  exact IsLocallySmoothRestriction.pi fun p => IsLocallySmoothRestriction.sum _ fun q => smooth_integral_mul_translate (μ := g.μG) (hk.sm p q) (hk.cs p q) (f := fun z => c (z, y) q)
    ((continuous_apply q).comp (hγ y))
theorem rightDerivative_kernelConvolution {K : Finset ι × δ → Finset ι × δ → G → ℂ} (hk : IsSmoothCompactKernel S K) {c : Frm G Gf ι δ} (hγ : ∀ y, Continuous fun x => c (x, y))
    (Z : S.g) (x : G × Gf) (p) :
    rightDerivative S Z (cvK g.μG K c) x p = ∑ q, -∫ z, dL S.toLG Z (K p q) z * c (x.1 * z, x.2) q ∂g.μG := by
  have := g.hG
  have h := (smooth_kernelConvolution (g := g) hk hγ x.2).hR Z x.1
  have hs : ∀ q, HasDerivAt (fun t => ∫ z, K p q z * c (x.1 * S.ex Z t * z, x.2) q ∂g.μG)
      (-∫ z, dL S.toLG Z (K p q) z * c (x.1 * z, x.2) q ∂g.μG) 0 := fun q => by
    have cc : Continuous fun z => c (z, x.2) q := (continuous_apply q).comp (hγ x.2)
    have := (smooth_integral_mul_translate (μ := g.μG) (hk.sm p q) (hk.cs p q) cc).hR Z x.1
    rwa [rightDeriv_integral_mul_translate (μ := g.μG) (hk.sm p q) (hk.cs p q) cc] at this
  have e : rightDerivative S Z (cvK g.μG K c) x = _ := h.deriv
  rw [e]
  exact (hasDerivAt_pi.1 h p).unique (HasDerivAt.fun_sum fun q _ => hs q)
variable (S) in
def dK (B₁ B₂ : ι → Matrix J J ℂ) (K : J → J → G → ℂ) (p q : J) (z : G) : ℂ :=
  ∑ i, ∑ r, (B₁ i p r * -dL S.toLG (S.Y i) (K r q) z + B₂ i p r * K r q z)
theorem Kr_dK {K : J → J → G → ℂ} (hk : IsSmoothCompactKernel S K) (B₁ B₂ : ι → Matrix J J ℂ) : IsSmoothCompactKernel S (dK S B₁ B₂ K) where
  sm p q := IsLocallySmoothRestriction.sum _ fun i => IsLocallySmoothRestriction.sum _ fun r => (((smooth_const_lieGroup _).mul (((hk.sm r q).dL _).comp (contDiff_id.neg))).add ((smooth_const_lieGroup _).mul (hk.sm r q)))
  cs p q := by
    refine HasCompactSupport.intro (K := ⋃ r, tsupport (K r q)) (isCompact_iUnion fun r => hk.cs r q) fun z hz => ?_
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => ?_
    have h1 : z ∉ tsupport (K r q) := fun h => hz (Set.mem_iUnion.2 ⟨r, h⟩)
    have h2 : K r q z = 0 := image_eq_zero_of_notMem_tsupport h1
    have h3 : dL S.toLG (S.Y i) (K r q) z = 0 := by
      by_contra h
      exact h1 (mem_tsupport_of_leftDeriv_ne_zero _ h)
    simp [h2, h3]
def FirstOrderFormOperator (B₁ B₂ : ι → Matrix (Finset ι × δ) (Finset ι × δ) ℂ) (c : Frm G Gf ι δ) : Frm G Gf ι δ := fun x =>
  ∑ i, (B₁ i *ᵥ rightDerivative S (S.Y i) c x + B₂ i *ᵥ c x)
theorem Df_E (w : S.CoefficientSystem δ) (c : Frm G Gf ι δ) :
    FirstOrderFormOperator (S := S) (fun i => eps ℂ i ⊗ₖ (1 : Matrix δ δ ℂ)) (fun i => eps ℂ i ⊗ₖ w.dW (S.Y i)) c = dExt w c := rfl
theorem Df_C (w : S.CoefficientSystem δ) (c : Frm G Gf ι δ) :
    FirstOrderFormOperator (S := S) (fun i => -((eps ℂ i)ᵀ ⊗ₖ (1 : Matrix δ δ ℂ))) (fun i => (eps ℂ i)ᵀ ⊗ₖ w.dW (S.Y i)) c = dCod w c := by
  funext x
  simp only [FirstOrderFormOperator, dCod, Matrix.neg_mulVec]
theorem int_lin {K : J → J → G → ℂ} (hk : IsSmoothCompactKernel S K) (B₁ B₂ : ι → Matrix J J ℂ) {f : G → ℂ} (hf : Continuous f) (p q : J) :
    ∫ z, dK S B₁ B₂ K p q z * f z ∂g.μG = ∑ i, ∑ r, (B₁ i p r * -∫ z, dL S.toLG (S.Y i) (K r q) z * f z ∂g.μG +
      B₂ i p r * ∫ z, K r q z * f z ∂g.μG) := by
  have := g.hG
  have i1 : ∀ i r, Integrable (fun z => dL S.toLG (S.Y i) (K r q) z * f z) g.μG := fun i r =>
    (((hk.sm r q).dL _).cont.mul hf).integrable_of_hasCompactSupport (hasCompactSupport_leftDeriv₂ (hk.cs r q) _).mul_right
  have i2 : ∀ r, Integrable (fun z => K r q z * f z) g.μG := fun r =>
    ((hk.cont r q).mul hf).integrable_of_hasCompactSupport (hk.cs r q).mul_right
  have e : ∀ z, dK S B₁ B₂ K p q z * f z = ∑ i, ∑ r, (B₁ i p r * -(dL S.toLG (S.Y i) (K r q) z * f z) + B₂ i p r * (K r q z * f z)) := fun z => by
    simp only [dK, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
  simp only [e]
  have i3 : ∀ i r, Integrable (fun z => B₁ i p r * -(dL S.toLG (S.Y i) (K r q) z * f z) + B₂ i p r * (K r q z * f z)) g.μG := fun i r =>
    ((i1 i r).neg.const_mul _).add ((i2 r).const_mul _)
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun r _ => i3 i r]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun r _ => i3 i r]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine (integral_add ((i1 i r).neg.const_mul _) ((i2 r).const_mul _)).trans ?_
  rw [integral_const_mul, integral_const_mul]
  simp only [Pi.neg_apply, integral_neg]
theorem firstOrderFormOperator_kernelConvolution {K : Finset ι × δ → Finset ι × δ → G → ℂ} (hk : IsSmoothCompactKernel S K) (B₁ B₂ : ι → Matrix (Finset ι × δ) (Finset ι × δ) ℂ)
    {c : Frm G Gf ι δ} (hγ : ∀ y, Continuous fun x => c (x, y)) :
    FirstOrderFormOperator (S := S) B₁ B₂ (cvK g.μG K c) = cvK g.μG (dK S B₁ B₂ K) c := by
  funext x p
  have hf : ∀ q, Continuous fun z => c (x.1 * z, x.2) q := fun q =>
    (continuous_apply q).comp ((hγ x.2).comp (continuous_const.mul continuous_id))
  show (∑ i, (B₁ i *ᵥ rightDerivative S (S.Y i) (cvK g.μG K c) x + B₂ i *ᵥ cvK g.μG K c x)) p = ∑ q, ∫ z, dK S B₁ B₂ K p q z * c (x.1 * z, x.2) q ∂g.μG
  simp only [int_lin (g := g) hk B₁ B₂ (hf _)]
  rw [Finset.sum_comm, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, rightDerivative_kernelConvolution (g := g) hk hγ, cvK, ← Finset.sum_add_distrib, Finset.mul_sum]
theorem lieDerivative_finset_sum {s : Finset J} {v : J → QuotientL2Space g} (h : ∀ q, v q ∈ SmoothVectorEstimates.SmoothVectors₄ S (piL g)) (Z : S.g) :
    S.DL (piL g) Z (∑ q ∈ s, v q) = ∑ q ∈ s, S.DL (piL g) Z (v q) := by
  have hs : ∑ q ∈ s, v q ∈ SmoothVectorEstimates.SmoothVectors₄ S (piL g) := Submodule.sum_mem _ fun q _ => h q
  exact (SmoothVectorEstimates.hD0 hs Z).unique (by
    simpa using HasDerivAt.fun_sum (u := s) fun q _ => SmoothVectorEstimates.hD0 (h q) Z)
variable (S) in
def FirstOrderCochainOperator (B₁ B₂ : ι → Matrix J J ℂ) (c : J → QuotientL2Space g) : J → QuotientL2Space g :=
  ∑ i, (matrixTensorOperator (B₁ i) 1 (fun p => S.DL (piL g) (S.Y i) (c p)) + matrixTensorOperator (B₂ i) 1 c)
theorem op_lin {K : J → J → G → ℂ} (hk : IsSmoothCompactKernel S K) (B₁ B₂ : ι → Matrix J J ℂ) (p q : J) (v : QuotientL2Space g) :
    smoothingOp g (dK S B₁ B₂ K p q) v = ∑ i, ∑ r, (B₁ i p r • smoothingOp g (fun z => -dL S.toLG (S.Y i) (K r q) z) v + B₂ i p r • smoothingOp g (K r q) v) := by
  have := g.hG
  have dk := Kr_dK hk B₁ B₂
  refine ext_inner_left ℂ fun u => ?_
  have fc : Continuous fun z => ⟪u, (piL g).ρ z v⟫_ℂ := continuous_const.inner ((piL g).cont v)
  rw [inner_smoothingOp_eq_integral (dk.cont p q) (dk.cs p q), int_lin (g := g) hk B₁ B₂ fc, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [inner_add_right, inner_smul_right, inner_smul_right, inner_smoothingOp_eq_integral (hk.cont r q) (hk.cs r q),
    inner_smoothingOp_eq_integral (α := fun z => -dL S.toLG (S.Y i) (K r q) z) ((hk.sm r q).dL _).cont.neg (hasCompactSupport_leftDeriv₂ (hk.cs r q) _).neg]
  simp only [neg_mul, integral_neg]
theorem TK_mem_Sm {K : J → J → G → ℂ} (hk : IsSmoothCompactKernel S K) (Y : J → QuotientL2Space g) (p) : KernelCochainOperator g K Y p ∈ SmoothVectorEstimates.SmoothVectors₄ S (piL g) :=
  Submodule.sum_mem _ fun q _ => smoothingOp_mem_smoothVectors (hk.sm p q) (hk.cs p q) _
theorem Dv_TK_eq_TK_dK {K : J → J → G → ℂ} (hk : IsSmoothCompactKernel S K) (B₁ B₂ : ι → Matrix J J ℂ) (Y : J → QuotientL2Space g) :
    FirstOrderCochainOperator S B₁ B₂ (KernelCochainOperator g K Y) = KernelCochainOperator g (dK S B₁ B₂ K) Y := by
  funext p
  simp only [KernelCochainOperator, op_lin hk B₁ B₂]
  rw [Finset.sum_comm]
  simp only [FirstOrderCochainOperator, Finset.sum_apply, Pi.add_apply, matrixTensorOperator, LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [KernelCochainOperator]
  rw [lieDerivative_finset_sum (s := Finset.univ) (S := S) (g := g) (v := fun q => smoothingOp g (K r q) (Y q)) (fun q => smoothingOp_mem_smoothVectors (hk.sm r q) (hk.cs r q) (Y q))]
  simp only [deriv_smoothingOp (hk.sm _ _) (hk.cs _ _), Finset.smul_sum, ← Finset.sum_add_distrib]
def dg (a : G → ℂ) : J → J → G → ℂ := fun p q => if p = q then a else 0
theorem Kr_dg_of_hasCompactSupport {a : G → ℂ} (ha : IsLocallySmoothRestriction S.toLG a) (ca : HasCompactSupport a) : IsSmoothCompactKernel S (dg (J := J) a) where
  sm p q := by
    by_cases h : p = q
    · simpa [dg, h] using ha
    · simp only [dg, if_neg h]
      exact smooth_const_lieGroup (0 : ℂ)
  cs p q := by
    by_cases h : p = q
    · simpa [dg, h] using ca
    · simpa [dg, h] using HasCompactSupport.zero
theorem TK_dg_eq_smoothingOp (a : G → ℂ) (Y : J → QuotientL2Space g) (p) : KernelCochainOperator g (dg a) Y p = smoothingOp g a (Y p) := by
  rw [KernelCochainOperator, Finset.sum_eq_single p (fun q _ hq => ?_) (by simp)]
  · simp [dg]
  · simp [dg, hq.symm, smoothingOp]
theorem kernelConvolution_diagonal (a : G → ℂ) (c : G × Gf → J → ℂ) (x p) : cvK g.μG (dg a) c x p = ∫ z, a z * c (x.1 * z, x.2) p ∂g.μG := by
  rw [cvK, Finset.sum_eq_single p (fun q _ hq => ?_) (by simp)]
  · simp [dg]
  · simp [dg, hq.symm]
def adjointKernel₂ (K : J → J → G → ℂ) : J → J → G → ℂ := fun p q => LocallySymmetricDeRham.CodifferentialOrthogonal.adjointDensity (K q p)
theorem ip_TK_eq_ip_TK_adjK {K : J → J → G → ℂ} (hc : ∀ p q, Continuous (K p q)) (hs : ∀ p q, HasCompactSupport (K p q)) (ψ Y : J → QuotientL2Space g) :
    SmoothVectorEstimates.ip ψ (KernelCochainOperator g K Y) = SmoothVectorEstimates.ip (KernelCochainOperator g (adjointKernel₂ K) ψ) Y := by
  simp only [SmoothVectorEstimates.ip_eq_sum_inner, KernelCochainOperator, inner_sum, sum_inner, adjointKernel₂]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  rw [inner_smoothingOp_left (aS_cont (hc p q)) (aS_cs (hs p q))]
  congr 2
  funext z
  simp [LocallySymmetricDeRham.CodifferentialOrthogonal.adjointDensity]
end B
end ConvolutionKernelAdjoint
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker InnerProductSpace Pointwise
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
open LocallySymmetricDeRham.CodifferentialOrthogonal LocallySymmetricDeRham.CasimirKillsHarmonicCochain AutomorphicCohomology.ConvolutionKernelAdjoint
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AutomorphicCohomology
namespace ClassInnerProductCutoff
section C
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {g : Glob G Gf}
  (w : S.CoefficientSystem δ) {J : Type} [Fintype J] [DecidableEq J]
theorem ClsF.toJ {Y : J → QuotientL2Space g} {c : G × Gf → J → ℂ} (h : IsFunctionClass g Y c) : SquareIntegrableClasses.IsFormClass g (WithLp.toLp 2 Y) c := h
theorem ClsF.ofJ {X : SquareIntegrableClasses.SquareIntegrableForms J g} {c : G × Gf → J → ℂ} (h : SquareIntegrableClasses.IsFormClass g X c) : IsFunctionClass g (fun p => X p) c := h
theorem inner_eq_integral_of_isFunctionClass {Y Y' : J → QuotientL2Space g} {c c' : G × Gf → J → ℂ} (h : IsFunctionClass g Y c) (h' : IsFunctionClass g Y' c') :
    SmoothVectorEstimates.ip Y' Y = ∫ x in g.D, ∑ p, c (g.e x) p * conj (c' (g.e x) p) ∂g.μ := by
  have := SquareIntegrableClasses.inner_cls g (ClsF.toJ h) (ClsF.toJ h')
  rw [← this, inner_hc]
  rfl
theorem int_cls {Y Y' : J → QuotientL2Space g} {c c' : G × Gf → J → ℂ} (h : IsFunctionClass g Y c) (h' : IsFunctionClass g Y' c') :
    Integrable (fun x => ∑ p, c (g.e x) p * conj (c' (g.e x) p)) (g.μ.restrict g.D) := by
  refine integrable_finsetSum _ fun P _ => ?_
  obtain ⟨φ, a, b⟩ := h P
  obtain ⟨φ', a', b'⟩ := h' P
  refine ((φ.2.2.2.1).integrable_mul (φ'.2.2.2.1).star).congr (.of_forall fun x => ?_)
  show φ.1 x * conj (φ'.1 x) = _
  rw [b, b']
theorem rep_of {Y : J → QuotientL2Space g} (h : ∀ P, ∃ φ : C2S g.Γ g.μ g.D ∅, jH (hSig0 g) φ = Y P) :
    ∃ f : G × Gf → J → ℂ, Continuous f ∧ IsFunctionClass g Y f ∧ ∀ γ ∈ latticeImage g, ∀ x, f (γ * x) = f x := by
  choose φ hφ using h
  refine ⟨fun x P => (φ P).1 (g.e.symm x), continuous_pi fun P => (φ P).2.1.comp g.e.symm.continuous,
    fun P => ⟨φ P, hφ P, fun x => by simp⟩, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩ x
  funext P
  have := (φ P).2.2.1 γ hγ (g.e.symm x)
  show (φ P).1 (g.e.symm (g.e γ * x)) = (φ P).1 (g.e.symm x)
  rw [map_mul, g.e.symm_apply_apply]
  exact this
def CochainRightAction (k : G) (Y : Finset ι × δ → QuotientL2Space g) : Finset ι × δ → QuotientL2Space g :=
  fun p => ∑ q, (SmoothVectorEstimates.LC S k ⊗ₖ w.W k) p q • rightTranslateL2 g (g.j1 k) (Y q)
theorem Rk_eq (k : G) (Y : Finset ι × δ → QuotientL2Space g) : matrixTensorOperator (SmoothVectorEstimates.LC S k ⊗ₖ w.W k) (SmoothVectorEstimates.rE (piL g) k) Y = CochainRightAction w k Y := rfl
theorem mem_Co' {Y : Finset ι × δ → QuotientL2Space g} : Y ∈ w.RelativeLieCochains (piL g) ↔ ∀ k ∈ S.K, CochainRightAction w k Y = Y := SmoothVectorEstimates.mem_Co w
theorem eq_of_cls {L : ArithmeticGroupCohomology.Level ℂ Gf} {Y : Finset ι × δ → QuotientL2Space g} {f : Frm G Gf ι δ} (hR : IsFunctionClass g Y f) (hY : Y ∈ w.RelativeLieCochains (piL g))
    (hl : ∀ (u : L.K) p, rightTranslateL2 g (g.j2 u) (Y p) = (L.χ u : ℂ) • Y p) (hi : ∀ γ ∈ latticeImage g, ∀ x, f (γ * x) = f x) : IsEquivariantForm w (latticeImage g) L f := by
  refine ⟨fun k hK x => ?_, hi, fun u x => ?_⟩
  · have h1 := SquareIntegrableClasses.cls_mOp g (ClsF.toJ hR) (SmoothVectorEstimates.LC S k ⊗ₖ w.W k) (g.j1 k)
    have e : matOp (SmoothVectorEstimates.LC S k ⊗ₖ w.W k) (rightTranslateL2 g (g.j1 k)) (WithLp.toLp 2 Y) = WithLp.toLp 2 Y := by
      ext P
      rw [mOp_apply]
      exact congrFun ((mem_Co' w).1 hY k hK) P
    rw [e] at h1
    have h2 := congrFun (SquareIntegrableClasses.IsFormClass.inj g h1 (ClsF.toJ hR)) x
    rw [← h2]
    funext P
    simp only [Matrix.mulVec, dotProduct, e_j1']
    exact Finset.sum_congr rfl fun Q _ => by rw [show x * (k, (1 : Gf)) = (x.1 * k, x.2) from Prod.ext rfl (by simp)]; rfl
  · have h1 := SquareIntegrableClasses.cls_mOp g (ClsF.toJ hR) 1 (g.j2 u)
    have e : matOp 1 (rightTranslateL2 g (g.j2 u)) (WithLp.toLp 2 Y) = (L.χ u : ℂ) • WithLp.toLp 2 Y := by
      ext P
      rw [mOp_apply]
      simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      exact hl u P
    rw [e] at h1
    have h2 := congrFun (SquareIntegrableClasses.IsFormClass.inj g h1 (SquareIntegrableClasses.cls_smul g (ClsF.toJ hR) _)) x
    have h3 : (fun P => ∑ Q, (1 : Matrix _ _ ℂ) P Q * f (x * g.e (g.j2 u)) Q) = f (x.1, x.2 * u) := by
      funext P
      rw [e_j2', show x * ((1 : G), (u : Gf)) = (x.1, x.2 * u) from Prod.ext (by simp) rfl]
      simp [Matrix.one_apply]
    rw [← h3, h2]
    rfl
theorem bdd_c {c : Frm G Gf ι δ} {Γ : Subgroup (G × Gf)} (hc : Continuous c) (hi : ∀ γ ∈ Γ, ∀ x, c (γ * x) = c x) (hs : HasCompactSupportModLattice Γ c) :
    ∃ C, ∀ x, ‖c x‖ ≤ C := by
  obtain ⟨Q, hQ, h⟩ := hs
  obtain ⟨C, hC'⟩ := hQ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, fun x => ?_⟩
  by_cases e : c x = 0
  · rw [e, norm_zero]; exact le_max_right _ _
  · obtain ⟨γ, hγ, q, hq, rfl⟩ := h x e
    rw [hi γ hγ q]
    exact (hC' q hq).trans (le_max_left _ _)
theorem cut_zero {L : ArithmeticGroupCohomology.Level ℂ Gf} (hL : IsCompact (L.K : Set Gf)) {Y : Finset ι × δ → QuotientL2Space g} {f : Frm G Gf ι δ}
    (hR : IsFunctionClass g Y f) (fc : Continuous f) (he : IsEquivariantForm w (latticeImage g) L f)
    (ho : ∀ (b : Frm G Gf ι δ) Yb, Continuous b → IsEquivariantForm w (latticeImage g) L b → HasCompactSupportModLattice (latticeImage g) b → IsFunctionClass g Yb b → SmoothVectorEstimates.ip Yb Y = 0) : f = 0 := by
  have key : ∀ h₀ : g.H, ∀ P, f (g.e h₀) P = 0 := fun h₀ => by
    have cpK : IsCompact (((S.K.prod L.K).comap g.e.toMulEquiv.toMonoidHom : Subgroup g.H) : Set g.H) := by
      have : (((S.K.prod L.K).comap g.e.toMulEquiv.toMonoidHom : Subgroup g.H) : Set g.H) = g.e.symm '' ((S.K : Set G) ×ˢ (L.K : Set Gf)) := by
        ext x
        simp only [Subgroup.coe_comap, Set.mem_preimage, Subgroup.coe_prod]
        constructor
        · exact fun h => ⟨_, h, g.e.symm_apply_apply x⟩
        · rintro ⟨p, hproj, rfl⟩
          show g.e (g.e.symm p) ∈ _
          rwa [g.e.apply_symm_apply]
      rw [this]
      exact (S.cpt.prod hL).image g.e.symm.continuous
    obtain ⟨χ, c1, c2, c3, c4, c5, Q, hQ, c6⟩ := cut_gen g.disc cpK h₀
    have := g.hG
    set φc : Frm G Gf ι δ := fun x => (χ (g.e.symm x) : ℂ) • f x with hc'
    have χK : ∀ k ∈ S.K, ∀ x : G × Gf, χ (g.e.symm (x.1 * k, x.2)) = χ (g.e.symm x) := fun k hK x => by
      have := c4 (g.j1 k) (by
        show g.e (g.j1 k) ∈ S.K.prod L.K
        rw [e_j1']; exact ⟨hK, L.K.one_mem⟩) (g.e.symm x)
      rw [← this]
      congr 1
      apply g.e.injective
      rw [map_mul, e_j1', g.e.apply_symm_apply, g.e.apply_symm_apply]
      exact Prod.ext rfl (by simp)
    have χJ : ∀ u ∈ L.K, ∀ x : G × Gf, χ (g.e.symm (x.1, x.2 * u)) = χ (g.e.symm x) := fun u hU x => by
      have := c4 (g.j2 u) (by
        show g.e (g.j2 u) ∈ S.K.prod L.K
        rw [e_j2']; exact ⟨S.K.one_mem, hU⟩) (g.e.symm x)
      rw [← this]
      congr 1
      apply g.e.injective
      rw [map_mul, e_j2', g.e.apply_symm_apply, g.e.apply_symm_apply]
      exact Prod.ext (by simp) rfl
    have χΓ : ∀ γ ∈ latticeImage g, ∀ x : G × Gf, χ (g.e.symm (γ * x)) = χ (g.e.symm x) := by
      rintro _ ⟨γ, hγ, rfl⟩ x
      show χ (g.e.symm (g.e γ * x)) = _
      rw [map_mul, g.e.symm_apply_apply]
      exact c3 γ hγ _
    have hcc : Continuous φc := ((Complex.continuous_ofReal.comp (c1.comp g.e.symm.continuous))).smul fc
    have hci : ∀ γ ∈ latticeImage g, ∀ x, φc (γ * x) = φc x := fun γ hγ x => by
      simp only [hc', χΓ γ hγ, he.inv γ hγ]
    have hee : IsEquivariantForm w (latticeImage g) L φc := ⟨fun k hK x => by
      simp only [hc', Matrix.mulVec_smul, χK k hK, he.eqK k hK], hci, fun u x => by
      simp only [hc', χJ u.1 u.2, he.lev u x]
      exact smul_comm _ _ _⟩
    have hs : HasCompactSupportModLattice (latticeImage g) φc := by
      refine ⟨g.e '' Q, hQ.image g.e.continuous, fun x hx => ?_⟩
      have n : χ (g.e.symm x) ≠ 0 := fun e => hx (by simp [hc', e])
      obtain ⟨γ, hγ, q, hq, e⟩ := c6 _ n
      refine ⟨g.e γ, e_mem g hγ, g.e q, ⟨q, hq, rfl⟩, ?_⟩
      rw [← map_mul, ← e, g.e.apply_symm_apply]
    obtain ⟨Xc, hX⟩ := SquareIntegrableClasses.exists_cls g hcc hci (bdd_c hcc hci hs)
    have hX' := ClsF.ofJ hX
    have h0 := ho _ _ hcc hee hs hX'
    rw [inner_eq_integral_of_isFunctionClass hR hX'] at h0
    set N : g.H → ℝ := fun h => ∑ P, χ h * ‖f (g.e h) P‖ ^ 2 with hN
    have eN : ∀ h, ∑ P, f (g.e h) P * conj (φc (g.e h) P) = ((N h : ℝ) : ℂ) := fun h => by
      simp only [hN, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun P _ => ?_
      simp only [hc', g.e.symm_apply_apply, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
      rw [mul_left_comm, Complex.mul_conj']
    have I := int_cls hR hX'
    simp only [eN] at I h0
    have N0 : ∀ h, 0 ≤ N h := fun h => Finset.sum_nonneg fun P _ => mul_nonneg (c2 h) (by positivity)
    have hNi : Integrable N (g.μ.restrict g.D) := by simpa using I.re
    have z : ∫ x in g.D, N x ∂g.μ = 0 := by
      rw [integral_complex_ofReal] at h0
      exact_mod_cast h0
    have ae := (integral_eq_zero_iff_of_nonneg N0 hNi).1 z
    have Nc : Continuous N := continuous_finsetSum _ fun P _ => c1.mul
      (((continuous_apply P).comp (fc.comp g.e.continuous)).norm.pow 2)
    have Fz := SymplecticTransfer.WhittakerL2Bounds.zero_of_norm g.hD (f := fun h => ((Real.sqrt (N h) : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp Nc.sqrt) (fun γ hγ h => by
        have : N (γ * h) = N h := by
          simp only [hN, c3 γ hγ, map_mul, he.inv _ (e_mem g hγ)]
        simp only [this]) (by
        refine (lintegral_congr_ae (ae.mono fun h hh => ?_)).trans lintegral_zero
        simp [show N h = 0 from hh])
    have z1 := congrFun Fz h₀
    simp only [Pi.zero_apply, Complex.ofReal_eq_zero] at z1
    have z2 := (Real.sqrt_eq_zero (N0 h₀)).1 z1
    have z3 := (Finset.sum_eq_zero_iff_of_nonneg fun P _ => mul_nonneg (c2 h₀) (by positivity)).1 z2
    intro P
    have z4 := z3 P (Finset.mem_univ _)
    simpa [c5.ne'] using z4
  funext x
  ext P
  have := key (g.e.symm x) P
  simpa using this
end C
end ClassInnerProductCutoff
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker InnerProductSpace Pointwise
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
open SymplecticTransfer hiding dg LocalDataObligation
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
open LocallySymmetricDeRham.CodifferentialOrthogonal LocallySymmetricDeRham.CasimirKillsHarmonicCochain AutomorphicCohomology.ConvolutionKernelAdjoint AutomorphicCohomology.ClassInnerProductCutoff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AutomorphicCohomology
namespace KernelOperatorOnForms
section D
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {g : Glob G Gf}
  (w : S.CoefficientSystem δ)
theorem ip_Rk_eq_ip_Rk_inv {k : G} (hk : k ∈ S.K) (z x : Finset ι × δ → QuotientL2Space g) : SmoothVectorEstimates.ip z (CochainRightAction w k x) = SmoothVectorEstimates.ip (CochainRightAction w k⁻¹ z) x := by
  have h := SmoothVectorEstimates.ip_tenC_adjoint (SmoothVectorEstimates.LC S k ⊗ₖ w.W k) (M := SmoothVectorEstimates.rE (piL g) k) (M' := SmoothVectorEstimates.rE (piL g) k⁻¹) (fun u v => by
    show ⟪u, (piL g).ρ k v⟫_ℂ = ⟪(piL g).ρ k⁻¹ u, v⟫_ℂ
    rw [(piL g).adj, inv_inv]) z x
  rw [Matrix.conjTranspose_kronecker, SmoothVectorEstimates.LC_conjTranspose hk, SmoothVectorEstimates.W_inv w hk] at h
  exact h
theorem Rk_op {a : G → ℂ} (ha : Continuous a) (ca : HasCompactSupport a) (hc : ∀ k ∈ S.K, ∀ x, a (k * x * k⁻¹) = a x) {k : G} (hk : k ∈ S.K)
    (Y : Finset ι × δ → QuotientL2Space g) : KernelCochainOperator g (dg a) (CochainRightAction w k Y) = CochainRightAction w k (KernelCochainOperator g (dg a) Y) := by
  funext p
  simp only [TK_dg_eq_smoothingOp, CochainRightAction]
  rw [smoothingOp_sum_smul ha ca]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  have e : (fun z => a (k⁻¹ * z * k)) = a := funext fun z => by
    have := hc k⁻¹ (inv_mem hk) z
    rwa [inv_inv] at this
  rw [rightTranslateL2_j1_smoothingOp ha ca, e]
def xa {K : Finset ι × δ → Finset ι × δ → G → ℂ} (hk : IsSmoothCompactKernel S K) (Y : Finset ι × δ → QuotientL2Space g) : Finset ι × δ → SmoothVectorEstimates.SmoothVectors₄ S (piL g) :=
  fun p => ⟨KernelCochainOperator g K Y p, TK_mem_Sm hk Y p⟩
theorem val_xa {K : Finset ι × δ → Finset ι × δ → G → ℂ} (hk : IsSmoothCompactKernel S K) (Y : Finset ι × δ → QuotientL2Space g) : SmoothVectorEstimates.val (xa hk Y) = KernelCochainOperator g K Y := rfl
theorem val_groupAction (k : G) (x : Finset ι × δ → SmoothVectorEstimates.SmoothVectors₄ S (piL g)) : SmoothVectorEstimates.val (SmoothVectorEstimates.SmoothCochainAction (piL g) w k x) = CochainRightAction w k (SmoothVectorEstimates.val x) :=
  SmoothVectorEstimates.val_matrixTensorOperator (M := SmoothVectorEstimates.rE (piL g) k) _ (fun _ => rfl) x
structure IsFirstOrderOperator (B₁ B₂ : ι → Matrix (Finset ι × δ) (Finset ι × δ) ℂ) (D : Module.End ℂ (Finset ι × δ → SmoothVectorEstimates.SmoothVectors₄ S (piL g))) : Prop where
  val : ∀ x, SmoothVectorEstimates.val (D x) = FirstOrderCochainOperator S B₁ B₂ (SmoothVectorEstimates.val x)
  comm : ∀ k ∈ S.K, ∀ x, D (SmoothVectorEstimates.SmoothCochainAction (piL g) w k x) = SmoothVectorEstimates.SmoothCochainAction (piL g) w k (D x)
theorem Pr_eps_kronecker_dd : IsFirstOrderOperator w (fun i => eps ℂ i ⊗ₖ (1 : Matrix δ δ ℂ)) (fun i => eps ℂ i ⊗ₖ w.dW (S.Y i)) (SmoothVectorEstimates.dd (piL g) w) :=
  ⟨fun x => (SmoothVectorEstimates.d_val w x).symm, fun k hk x => (LinearMap.congr_fun (SmoothVectorEstimates.RV_mul_dd_comm w hk) x).symm⟩
theorem ds_RV_comm {k : G} (hk : k ∈ S.K) (x : Finset ι × δ → SmoothVectorEstimates.SmoothVectors₄ S (piL g)) :
    SmoothVectorEstimates.ds (piL g) w (SmoothVectorEstimates.SmoothCochainAction (piL g) w k x) = SmoothVectorEstimates.SmoothCochainAction (piL g) w k (SmoothVectorEstimates.ds (piL g) w x) := by
  have h : ∀ y, SmoothVectorEstimates.ip (SmoothVectorEstimates.ds (piL g) w (SmoothVectorEstimates.SmoothCochainAction (piL g) w k x)) y = SmoothVectorEstimates.ip (SmoothVectorEstimates.SmoothCochainAction (piL g) w k (SmoothVectorEstimates.ds (piL g) w x)) y := fun y => by
    have a1 := SmoothVectorEstimates.ip_RV_eq_ip_RV_inv (π := piL g) w (inv_mem hk) (SmoothVectorEstimates.ds (piL g) w x) y
    rw [inv_inv] at a1
    have a2 := SmoothVectorEstimates.ip_RV_eq_ip_RV_inv (π := piL g) w (inv_mem hk) x (SmoothVectorEstimates.dd (piL g) w y)
    rw [inv_inv] at a2
    rw [← a1, ← SmoothVectorEstimates.ip_dd_eq_ip_ds, ← SmoothVectorEstimates.ip_dd_eq_ip_ds, ← a2]
    exact congrArg (SmoothVectorEstimates.ip x) (LinearMap.congr_fun (SmoothVectorEstimates.RV_mul_dd_comm (π := piL g) w (inv_mem hk)) y)
  exact SmoothVectorEstimates.eq_of_ip_sub_eq (h _)
theorem Pr_eps_transpose_kronecker_ds : IsFirstOrderOperator w (fun i => -((eps ℂ i)ᵀ ⊗ₖ (1 : Matrix δ δ ℂ))) (fun i => (eps ℂ i)ᵀ ⊗ₖ w.dW (S.Y i)) (SmoothVectorEstimates.ds (piL g) w) :=
  ⟨fun x => by
    rw [← SmoothCochainCodifferential.dS_val_eq_val_ds w x]
    refine Eq.trans ?_ (Eq.refl _)
    simp only [SmoothCochainCodifferential.dS, FirstOrderCochainOperator]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    funext p
    simp [matrixTensorOperator, Matrix.neg_apply, Finset.sum_neg_distrib], fun k hk x => ds_RV_comm w hk x⟩
theorem form_kernelConvolution_diagonal {a : G → ℂ} (ha : IsLocallySmoothRestriction S.toLG a) (ca : HasCompactSupport a) (hk : ∀ k ∈ S.K, ∀ x, a (k * x * k⁻¹) = a x)
    {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf} {φ : Frm G Gf ι δ} (hφ : ∀ y, Continuous fun x => φ (x, y))
    (he : IsEquivariantForm w Γ L φ) (hs : HasCompactSupportModLattice Γ φ) : Form w Γ L (cvK g.μG (dg a) φ) ∧ HasCompactSupportModLattice Γ (cvK g.μG (dg a) φ) := by
  have := g.hG
  have ii : ∀ (y : Gf) (u : G) (Q : Finset ι × δ), Integrable (fun z => a z * φ (u * z, y) Q) g.μG := fun y u Q =>
    (ha.cont.mul ((continuous_apply Q).comp ((hφ y).comp (continuous_const.mul continuous_id)))).integrable_of_hasCompactSupport ca.mul_right
  refine ⟨⟨⟨fun k hk' x => ?_, fun γ hγ x => ?_, fun u x => ?_⟩, smooth_kernelConvolution (Kr_dg_of_hasCompactSupport ha ca) hφ⟩, ?_⟩
  · funext P
    simp only [Matrix.mulVec, dotProduct, kernelConvolution_diagonal]
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun Q _ => (ii _ _ Q).const_mul _]
    have e : ∀ z, ∑ Q, (complexify₂ (Lam (S.adp k)) ⊗ₖ w.W k) P Q * (a z * φ (x.1 * k * z, x.2) Q) =
        (fun u => a u * φ (x.1 * u, x.2) P) (k * (z * k⁻¹)) := fun z => by
      have h := congrFun (he.eqK k hk' (x.1 * (k * z * k⁻¹), x.2)) P
      simp only [Matrix.mulVec, dotProduct] at h
      have e1 : x.1 * (k * z * k⁻¹) * k = x.1 * k * z := by group
      rw [e1] at h
      show _ = a (k * (z * k⁻¹)) * φ (x.1 * (k * (z * k⁻¹)), x.2) P
      rw [show k * (z * k⁻¹) = k * z * k⁻¹ by group, hk k hk' z, ← h, Finset.mul_sum]
      exact Finset.sum_congr rfl fun Q _ => by ring
    simp only [e]
    rw [integral_mul_right_eq_self (fun z => (fun u => a u * φ (x.1 * u, x.2) P) (k * z)) k⁻¹,
      integral_mul_left_eq_self (fun u => a u * φ (x.1 * u, x.2) P) k]
  · funext P
    simp only [kernelConvolution_diagonal]
    refine integral_congr_ae (.of_forall fun z => ?_)
    have := congrFun (he.inv γ hγ (x.1 * z, x.2)) P
    have e : ((γ * x).1 * z, (γ * x).2) = γ * (x.1 * z, x.2) := Prod.ext (by simp [mul_assoc]) (by simp)
    show a z * φ ((γ * x).1 * z, (γ * x).2) P = _
    rw [e, this]
  · funext P
    simp only [Pi.smul_apply, kernelConvolution_diagonal, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    have : φ (x.1 * z, x.2 * u.1) = (L.χ u : ℂ) • φ (x.1 * z, x.2) := he.lev u (x.1 * z, x.2)
    simp only [this, Pi.smul_apply, smul_eq_mul]
    ring
  · obtain ⟨Q, hQ, h⟩ := hs
    refine ⟨(fun p : (G × Gf) × G => (p.1.1 * p.2⁻¹, p.1.2)) '' (Q ×ˢ tsupport a), (hQ.prod ca.isCompact).image (by fun_prop), fun x hx => ?_⟩
    have : ∃ P, cvK g.μG (dg a) φ x P ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hx (funext hh)
    obtain ⟨P, hP⟩ := this
    have : ∃ z, a z * φ (x.1 * z, x.2) P ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hP (by simp [kernelConvolution_diagonal, hh])
    obtain ⟨z, hz⟩ := this
    have n1 : φ (x.1 * z, x.2) ≠ 0 := fun e => hz (by rw [e]; simp)
    obtain ⟨γ, hγ, q, hq, e⟩ := h _ n1
    refine ⟨γ, hγ, _, ⟨(q, z), ⟨hq, subset_tsupport _ (left_ne_zero_of_mul hz)⟩, rfl⟩, ?_⟩
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [Prod.fst_mul, Prod.snd_mul] at e1 e2
    exact Prod.ext (by simp only [Prod.fst_mul]; rw [← mul_assoc, ← e1]; simp) (by simpa using e2)
end D
end KernelOperatorOnForms
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker InnerProductSpace Pointwise
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
open SymplecticTransfer hiding dg LocalDataObligation
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
open LocallySymmetricDeRham.CodifferentialOrthogonal LocallySymmetricDeRham.CasimirKillsHarmonicCochain AutomorphicCohomology.ConvolutionKernelAdjoint AutomorphicCohomology.ClassInnerProductCutoff AutomorphicCohomology.KernelOperatorOnForms
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AutomorphicCohomology
namespace WeakHarmonicCasimirEigenspace
section E
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {g : Glob G Gf}
  (w : S.CoefficientSystem δ)
abbrev FormFibreMatrix (ι δ : Type) [Fintype ι] [LinearOrder ι] [Fintype δ] [DecidableEq δ] := Matrix (Finset ι × δ) (Finset ι × δ) ℂ
theorem vanishing_of_orthogonal_test_forms {L : ArithmeticGroupCohomology.Level ℂ Gf} (hO : OpenLev L) (hL : IsCompact (L.K : Set Gf)) {ψ : Finset ι × δ → QuotientL2Space g} (hψ : ψ ∈ w.RelativeLieCochains (piL g))
    (hl : ∀ (u : L.K) p, rightTranslateL2 g (g.j2 u) (ψ p) = (L.χ u : ℂ) • ψ p) {B₁ B₂ : ι → FormFibreMatrix ι δ} {D : Module.End ℂ (Finset ι × δ → SmoothVectorEstimates.SmoothVectors₄ S (piL g))}
    (hD : IsFirstOrderOperator w B₁ B₂ D)
    (ho : ∀ (b : Frm G Gf ι δ) Yb, Form w (latticeImage g) L b → HasCompactSupportModLattice (latticeImage g) b → IsFunctionClass g Yb (FirstOrderFormOperator (S := S) B₁ B₂ b) → SmoothVectorEstimates.ip Yb ψ = 0)
    {a : G → ℂ} (ha : IsLocallySmoothRestriction S.toLG a) (ca : HasCompactSupport a) (hc : ∀ k ∈ S.K, ∀ x, a (k * x * k⁻¹) = a x) (Y : Finset ι × δ → QuotientL2Space g) :
    SmoothVectorEstimates.ip ψ (FirstOrderCochainOperator S B₁ B₂ (KernelCochainOperator g (dg a) Y)) = 0 := by
  have := g.hG
  have hk := Kr_dg_of_hasCompactSupport (J := Finset ι × δ) ha ca
  have hk' := Kr_dK hk B₁ B₂
  set K' := dK S B₁ B₂ (dg (J := Finset ι × δ) a) with hK'
  set Q := KernelCochainOperator g (adjointKernel₂ K') ψ with hQ
  have adj : ∀ Y, SmoothVectorEstimates.ip ψ (KernelCochainOperator g K' Y) = SmoothVectorEstimates.ip Q Y := ip_TK_eq_ip_TK_adjK hk'.cont hk'.cs ψ
  have dv : ∀ Y : Finset ι × δ → QuotientL2Space g, FirstOrderCochainOperator S B₁ B₂ (KernelCochainOperator g (dg a) Y) = KernelCochainOperator g K' Y := Dv_TK_eq_TK_dK hk B₁ B₂
  have e1 : ∀ k ∈ S.K, ∀ Y : Finset ι × δ → QuotientL2Space g, FirstOrderCochainOperator S B₁ B₂ (KernelCochainOperator g (dg a) (CochainRightAction w k Y)) = CochainRightAction w k (FirstOrderCochainOperator S B₁ B₂ (KernelCochainOperator g (dg a) Y)) := fun k hK Y => by
    have hx : SmoothVectorEstimates.SmoothCochainAction (piL g) w k (xa hk Y) = xa hk (CochainRightAction w k Y) := SmoothVectorEstimates.val_inj (by
      rw [val_groupAction, val_xa, val_xa, Rk_op w ha.cont ca hc hK])
    rw [← val_xa hk, ← val_xa hk, ← hD.val, ← hD.val, ← hx, hD.comm k hK, val_groupAction]
  have hinv : ∀ k ∈ S.K, ∀ Y, SmoothVectorEstimates.ip Q (CochainRightAction w k Y) = SmoothVectorEstimates.ip Q Y := fun k hK Y => by
    rw [← adj, ← adj, ← dv, ← dv, e1 k hK, ip_Rk_eq_ip_Rk_inv w hK, (mem_Co' w).1 hψ _ (inv_mem hK)]
  have hQK : Q ∈ w.RelativeLieCochains (piL g) := (mem_Co' w).2 fun k hK => by
    have h : ∀ Y, SmoothVectorEstimates.ip (CochainRightAction w k Q) Y = SmoothVectorEstimates.ip Q Y := fun Y => by
      have h2 := ip_Rk_eq_ip_Rk_inv w (inv_mem hK) Q Y
      rw [inv_inv] at h2
      rw [← h2, hinv _ (inv_mem hK)]
    exact SmoothVectorEstimates.eq_of_ip_sub_eq (h _)
  have cA : ∀ p q, Continuous (adjointKernel₂ K' p q) := fun p q => aS_cont (hk'.cont q p)
  have sA : ∀ p q, HasCompactSupport (adjointKernel₂ K' p q) := fun p q => aS_cs (hk'.cs q p)
  have hlQ : ∀ (u : L.K) p, rightTranslateL2 g (g.j2 u) (Q p) = (L.χ u : ℂ) • Q p := fun u p => by
    simp only [hQ, KernelCochainOperator, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [rightTranslateL2_j2_smoothingOp (cA p q) (sA p q), hl, smoothingOp_smul]
  obtain ⟨J₀, Jo, Jc, hJ, χ1⟩ := hO.2
  have fix : ∀ q, ∀ k ∈ J₀, rightTranslateL2 g (g.j2 k) (ψ q) = ψ q := fun q k hk0 => by
    have := hl ⟨k, hJ hk0⟩ q
    rw [χ1 k hk0] at this
    simpa using this
  have hrep : ∀ P, ∃ φ : C2S g.Γ g.μ g.D ∅, jH (hSig0 g) φ = Q P := fun P => by
    choose f hf using fun q => exists_continuous_eq_smoothingOp (cA P q) (sA P q) Jo Jc (fix q)
    exact ⟨∑ q, f q, by simp only [map_sum, hf]; rfl⟩
  obtain ⟨f, fc, fR, fi⟩ := rep_of hrep
  have fe := eq_of_cls w fR hQK hlQ fi
  have f0 : f = 0 := cut_zero w hL fR fc fe fun b Yb bc be bs bR => by
    have hγ : ∀ y, Continuous fun x => b (x, y) := fun y => bc.comp (continuous_id.prodMk continuous_const)
    obtain ⟨F1, F2⟩ := form_kernelConvolution_diagonal (g := g) w ha ca hc hγ be bs
    have cl := isFunctionClass_kernelCochainOperator hk'.cont hk'.cs bR
    rw [← firstOrderFormOperator_kernelConvolution hk B₁ B₂ hγ] at cl
    have h0 := ho _ _ F1 F2 cl
    rw [SmoothVectorEstimates.ip_conj_symm₂, ← adj, SmoothVectorEstimates.ip_conj_symm₂, h0]
    simp
  have Q0 : Q = 0 := funext fun P => by
    obtain ⟨φ, a1, a2⟩ := fR P
    rw [← a1, show φ = 0 from Subtype.ext (funext fun x => ?_), map_zero]
    · rfl
    · rw [a2, f0]
      rfl
  rw [dv, adj, Q0]
  simp
theorem inner_firstOrderOperator_eq_zero (hB : Bump S g.μG) {B₁ B₂ : ι → FormFibreMatrix ι δ} {ψ : Finset ι × δ → QuotientL2Space g}
    (hz : ∀ a : G → ℝ, IsLocallySmoothRestriction S.toLG a → HasCompactSupport a → (∀ k ∈ S.K, ∀ x, a (k * x * k⁻¹) = a x) → ∀ Y : Finset ι × δ → QuotientL2Space g,
      SmoothVectorEstimates.ip ψ (FirstOrderCochainOperator S B₁ B₂ (KernelCochainOperator g (dg fun x => (a x : ℂ)) Y)) = 0)
    {u : Finset ι × δ → QuotientL2Space g} (hu : ∀ P, u P ∈ SmoothVectorEstimates.SmoothVectors₄ S (piL g)) : SmoothVectorEstimates.ip ψ (FirstOrderCochainOperator S B₁ B₂ u) = 0 := by
  have := g.hG
  set Gc : Finset ι × δ → Finset ι × δ → G → ℂ := fun P Q z => ⟪ψ P, (piL g).ρ z (u Q)⟫_ℂ with hG
  have gs : ∀ P Q, IsLocallySmoothRestriction S.toLG (Gc P Q) := fun P Q => smooth_matrixCoefficient_of_smoothVector (hu Q) _
  set Hc : G → ℂ := fun z => ∑ P, ∑ i, ∑ Q, (B₁ i P Q * dL S.toLG (S.Y i) (Gc P Q) z + B₂ i P Q * Gc P Q z) with hH
  have hc : Continuous Hc := continuous_finsetSum _ fun P _ => continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun Q _ =>
    (continuous_const.mul ((gs P Q).dL _).cont).add (continuous_const.mul (gs P Q).cont)
  have ev : ∀ (v : Finset ι × δ → QuotientL2Space g) P, FirstOrderCochainOperator S B₁ B₂ v P = ∑ i, ∑ Q, (B₁ i P Q • S.DL (piL g) (S.Y i) (v Q) + B₂ i P Q • v Q) := fun v P => by
    simp only [FirstOrderCochainOperator, Finset.sum_apply, Pi.add_apply, matrixTensorOperator, LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply, Finset.sum_add_distrib]
  have e0 : SmoothVectorEstimates.ip ψ (FirstOrderCochainOperator S B₁ B₂ u) = Hc 1 := by
    simp only [SmoothVectorEstimates.ip_eq_sum_inner, ev, hH, inner_sum, inner_add_right, inner_smul_right, hG, deriv_matrixCoefficient_one (hu _), (piL g).one]
  have key : ∀ a : G → ℝ, IsLocallySmoothRestriction S.toLG a → HasCompactSupport a → (∀ k ∈ S.K, ∀ x, a (k * x * k⁻¹) = a x) →
      ∫ z, (a z : ℂ) * Hc z ∂g.μG = 0 := fun a a1 a2 a3 => by
    have ac : IsLocallySmoothRestriction S.toLG fun x => (a x : ℂ) := a1.comp (f := fun t : ℝ => (t : ℂ)) Complex.ofRealCLM.contDiff
    have cc := hasCompactSupport_ofReal_comp a2
    have h := hz a a1 a2 a3 u
    have e1 : ∀ P i Q, ⟪ψ P, smoothingOp g (fun z => -dL S.toLG (S.Y i) (fun x => (a x : ℂ)) z) (u Q)⟫_ℂ =
        ∫ z, (a z : ℂ) * dL S.toLG (S.Y i) (Gc P Q) z ∂g.μG := fun P i Q => by
      rw [inner_smoothingOp_eq_integral (α := fun z => -dL S.toLG (S.Y i) (fun x => (a x : ℂ)) z) (ac.dL _).cont.neg (hasCompactSupport_leftDeriv₂ cc _).neg]
      simp only [neg_mul, integral_neg]
      rw [integration_by_parts_left_derivative ac cc (smooth_matrixCoefficient_of_smoothVector (hu Q) _), neg_neg]
    have e2 : ∀ P Q, ⟪ψ P, smoothingOp g (fun x => (a x : ℂ)) (u Q)⟫_ℂ = ∫ z, (a z : ℂ) * Gc P Q z ∂g.μG := fun P Q =>
      inner_smoothingOp_eq_integral ac.cont cc _ _
    have i1 : ∀ P i Q, Integrable (fun z => (a z : ℂ) * (B₁ i P Q * dL S.toLG (S.Y i) (Gc P Q) z)) g.μG := fun P i Q =>
      ((continuous_ofReal_comp a1.cont).mul (continuous_const.mul ((gs P Q).dL _).cont)).integrable_of_hasCompactSupport cc.mul_right
    have i2 : ∀ P i Q, Integrable (fun z => (a z : ℂ) * (B₂ i P Q * Gc P Q z)) g.μG := fun P i Q =>
      ((continuous_ofReal_comp a1.cont).mul (continuous_const.mul (gs P Q).cont)).integrable_of_hasCompactSupport cc.mul_right
    have i3 : ∀ P i Q, Integrable (fun z => (a z : ℂ) * (B₁ i P Q * dL S.toLG (S.Y i) (Gc P Q) z) + (a z : ℂ) * (B₂ i P Q * Gc P Q z)) g.μG :=
      fun P i Q => (i1 P i Q).add (i2 P i Q)
    simp only [SmoothVectorEstimates.ip_eq_sum_inner, ev, inner_sum, inner_add_right, inner_smul_right, TK_dg_eq_smoothingOp, deriv_smoothingOp ac cc, e1, e2] at h
    refine Eq.trans ?_ h
    simp only [hH, Finset.mul_sum, mul_add]
    rw [integral_finsetSum _ fun P _ => integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun Q _ => i3 P i Q]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun Q _ => i3 P i Q]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun Q _ => i3 P i Q]
    refine Finset.sum_congr rfl fun Q _ => ?_
    refine (integral_add (i1 P i Q) (i2 P i Q)).trans ?_
    simp only [mul_left_comm (a _ : ℂ) (B₁ i P Q), mul_left_comm (a _ : ℂ) (B₂ i P Q)]
    rw [integral_const_mul, integral_const_mul]
  rw [e0]
  by_contra hne
  have pos : 0 < ‖Hc 1‖ := norm_pos_iff.2 hne
  have tt : Tendsto (fun z => ‖Hc z - Hc 1‖) (𝓝 1) (𝓝 0) := by simpa using ((hc.tendsto 1).sub_const (Hc 1)).norm
  have near1 : ∀ᶠ z in 𝓝 (1 : G), ‖Hc z - Hc 1‖ ≤ ‖Hc 1‖ / 2 := tt.eventually (eventually_le_nhds (half_pos pos))
  obtain ⟨a, a1, a2, a3, a4, a5, a6⟩ := hB _ near1
  have n := near (a1.cont.integrable_of_hasCompactSupport a2) a3 a4
    ((continuous_ofReal_comp a1.cont).smul hc |>.integrable_of_hasCompactSupport (hasCompactSupport_ofReal_comp a2).smul_right) fun x hx => a5 x hx
  simp only [smul_eq_mul, key a a1 a2 a6, zero_sub, norm_neg] at n
  linarith
theorem zcW {v : Finset ι × δ → QuotientL2Space g} (hCo : v ∈ w.RelativeLieCochains (piL g))
    (oo : ∀ x' ∈ SmoothVectorEstimates.SmoothInvariantCochains (piL g) w, SmoothVectorEstimates.ip v (SmoothVectorEstimates.val (S := S) (π := piL g) (SmoothVectorEstimates.dd (piL g) w x')) = 0 ∧
      SmoothVectorEstimates.ip v (SmoothVectorEstimates.val (S := S) (π := piL g) (SmoothVectorEstimates.ds (piL g) w x')) = 0) (p) : v p ∈ SmoothVectorEstimates.WeakCasimirEigenspace S (piL g) w.cas := by
  have := g.hG
  have cz : ∀ x ∈ SmoothVectorEstimates.SmoothInvariantCochains (piL g) w, SmoothVectorEstimates.ip v (SmoothVectorEstimates.val (S := S) (π := piL g) (SmoothVectorEstimates.PP _ _ (SmoothVectorEstimates.CasimirOnSmoothVectors S (piL g)) x)) =
      (w.cas : ℂ) * SmoothVectorEstimates.ip v (SmoothVectorEstimates.val (S := S) (π := piL g) x) := fun x hx => by
    have e := congrArg (fun y => SmoothVectorEstimates.ip v (SmoothVectorEstimates.val (S := S) (π := piL g) y)) (LocallySymmetricDeRham.ContinuousRepresentative.kuga_identity_casimir_operator w hx)
    simp only [map_add, map_sub, map_smul, (oo _ (SmoothVectorEstimates.ds_mem_smoothInvariantCochains w hx)).1, (oo _ (SmoothVectorEstimates.dd_mem_smoothInvariantCochains w hx)).2, add_zero, smul_eq_mul] at e
    exact (sub_eq_zero.1 e.symm).symm
  intro u
  obtain ⟨x, hx, e, e'⟩ := SmoothCochainCodifferential.exists_ip_casimir_eq_inner w g.μG u p hCo
  have h1 : ⟪v p, (SmoothVectorEstimates.CasimirOnSmoothVectors S (piL g) u).1⟫_ℂ = (w.cas : ℂ) * ⟪v p, u.1⟫_ℂ := by rw [← e, ← e', cz x hx]
  rw [← inner_conj_symm, h1, inner_smul_right, map_mul, Complex.conj_ofReal, inner_conj_symm]
end E
end WeakHarmonicCasimirEigenspace
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker InnerProductSpace Pointwise
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
open SymplecticTransfer hiding dg LocalDataObligation eps
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
open LocallySymmetricDeRham.CodifferentialOrthogonal LocallySymmetricDeRham.CasimirKillsHarmonicCochain AutomorphicCohomology.ConvolutionKernelAdjoint AutomorphicCohomology.ClassInnerProductCutoff AutomorphicCohomology.KernelOperatorOnForms AutomorphicCohomology.WeakHarmonicCasimirEigenspace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AutomorphicCohomology
namespace KernelRepresentative
section F
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {g : Glob G Gf}
  (w : S.CoefficientSystem δ)
theorem continuous_inner_cochain (z : Finset ι × δ → QuotientL2Space g) : Continuous fun x : Finset ι × δ → QuotientL2Space g => SmoothVectorEstimates.ip z x :=
  continuous_finsetSum _ fun p _ => continuous_const.inner (continuous_apply p)
theorem continuous_ip_left {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (z : Finset ι × δ → E) :
    Continuous fun x : Finset ι × δ → E => SmoothVectorEstimates.ip x z :=
  continuous_finsetSum _ fun p _ => (continuous_apply p).inner continuous_const
theorem reproducingOperator_eq_self {π : UnitaryContinuousRep G} (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {Φ : G → Matrix (Finset ι) (Finset ι) ℝ}
    (hΦ : EulerPoincareKernel S μ Φ) (V3 : ∀ b : G → Matrix (Finset ι) (Finset ι) ℂ,
    (∀ P Q x, ∃ F : A → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ᶠ y in 𝓝 x, b y P Q = F (S.r y)) →
    (∀ k ∈ S.K, ∀ x, b (k * x) = b x * (Lam (S.adp k⁻¹)).map Complex.ofReal ∧ b (x * k) = (Lam (S.adp k⁻¹)).map Complex.ofReal * b x) →
    (∀ x, ∑ i, eps ℂ i * (Matrix.of fun P Q => deriv (fun t => b (x * S.ex (S.Y i) t) P Q) 0) = 0) →
    (∀ x, ∑ i, (Matrix.of fun P Q => deriv (fun t => b (S.ex (S.Y i) t * x) P Q) 0) * eps ℂ i = 0) →
    ∫ x, ((Φ x).map Complex.ofReal * b x).trace ∂μ = (b 1).trace) (hc : S.CasimirActsByScalar π w.cas)
    {X} (hX : X ∈ w.RelativeLieCochains π) : SmoothVectorEstimates.TT π w hΦ X = X := by
  have tc : Continuous (SmoothVectorEstimates.TT π w hΦ) := continuous_pi fun p => by
    have : (fun x => SmoothVectorEstimates.TT π w hΦ x p) = fun x => ∑ q, π.op μ (SmoothVectorEstimates.ker_int w hΦ p q) (x q) := funext fun x => by
      simp only [SmoothVectorEstimates.TT, LinearMap.pi_apply, LinearMap.sum_apply]
      rfl
    rw [this]
    exact continuous_finsetSum _ fun q _ => (π.op μ (SmoothVectorEstimates.ker_int w hΦ p q)).continuous.comp (continuous_apply q)
  have fix : ∀ y ∈ SmoothVectorEstimates.SmoothInvariantCochains π w, ∀ x ∈ SmoothVectorEstimates.SmoothInvariantCochains π w, SmoothVectorEstimates.ip (SmoothVectorEstimates.val y) (SmoothVectorEstimates.TT π w hΦ (SmoothVectorEstimates.val x) - SmoothVectorEstimates.val x) = 0 := fun y hy x hx => by
    rw [map_sub, SmoothVectorEstimates.ip_TT_eq_integral_ta w hΦ, SmoothVectorEstimates.integral_ta_eq_ip w V3 hx hy (LocallySymmetricDeRham.ContinuousRepresentative.z0 w μ hc hx).1 (LocallySymmetricDeRham.ContinuousRepresentative.z0 w μ hc hy).2]
    exact sub_self _
  have s1 : ∀ y ∈ SmoothVectorEstimates.SmoothInvariantCochains π w, ∀ X ∈ w.RelativeLieCochains π, SmoothVectorEstimates.ip (SmoothVectorEstimates.val y) (SmoothVectorEstimates.TT π w hΦ X - X) = 0 := fun y hy X hX => by
    have cl : IsClosed {X : Finset ι × δ → π.E | SmoothVectorEstimates.ip (SmoothVectorEstimates.val y) (SmoothVectorEstimates.TT π w hΦ X - X) = 0} :=
      isClosed_eq (Continuous.comp (g := fun x => SmoothVectorEstimates.ip (SmoothVectorEstimates.val y) x) (continuous_finsetSum _ fun p _ => continuous_const.inner (continuous_apply p)) (tc.sub continuous_id)) continuous_const
    refine closure_minimal ?_ cl (SmoothVectorEstimates.Co_dense w μ hX)
    rintro _ ⟨x, hx, rfl⟩
    exact fix y hy x hx
  have hD : SmoothVectorEstimates.TT π w hΦ X - X ∈ w.RelativeLieCochains π := sub_mem (SmoothVectorEstimates.TT_mem w hΦ X) hX
  have s2 : SmoothVectorEstimates.ip (SmoothVectorEstimates.TT π w hΦ X - X) (SmoothVectorEstimates.TT π w hΦ X - X) = 0 := by
    have cl : IsClosed {u : Finset ι × δ → π.E | SmoothVectorEstimates.ip u (SmoothVectorEstimates.TT π w hΦ X - X) = 0} :=
      isClosed_eq (continuous_ip_left _) continuous_const
    refine closure_minimal ?_ cl (SmoothVectorEstimates.Co_dense w μ hD)
    rintro _ ⟨y, hy, rfl⟩
    exact s1 y hy X hX
  exact sub_eq_zero.1 (SmoothVectorEstimates.eq_zero_of_ip_self_eq_zero s2)
theorem subrepresentation_op_apply {W : Submodule ℂ (piL g).E} (hW : (piL g).IsClosedInvariant W) {a : G → ℂ} (ha : Integrable a g.μG) (v : W) :
    (((piL g).sub hW).op g.μG ha v : (piL g).E) = (piL g).op g.μG ha v := by
  haveI := hW.1.completeSpace_coe
  have := g.hG
  exact (W.subtypeL.integral_comp_comm (((piL g).sub hW).op_int ha v)).symm
theorem Kr_cK_of_eulerPoincareKernel {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} (hΦ : EulerPoincareKernel S g.μG Φ) : IsSmoothCompactKernel S (CoefficientReproducingKernel.cK w Φ) :=
  ⟨fun p q x => (CoefficientReproducingKernel.kn_cK_of_eulerPoincareKernel g w hΦ).sm p q x, (CoefficientReproducingKernel.kn_cK_of_eulerPoincareKernel g w hΦ).cs⟩
theorem reproducingKernel_fixes_cochain {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} (hΦ : EulerPoincareKernel S g.μG Φ) (V3 : ∀ b : G → Matrix (Finset ι) (Finset ι) ℂ,
    (∀ P Q x, ∃ F : A → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ᶠ y in 𝓝 x, b y P Q = F (S.r y)) →
    (∀ k ∈ S.K, ∀ x, b (k * x) = b x * (Lam (S.adp k⁻¹)).map Complex.ofReal ∧ b (x * k) = (Lam (S.adp k⁻¹)).map Complex.ofReal * b x) →
    (∀ x, ∑ i, eps ℂ i * (Matrix.of fun P Q => deriv (fun t => b (x * S.ex (S.Y i) t) P Q) 0) = 0) →
    (∀ x, ∑ i, (Matrix.of fun P Q => deriv (fun t => b (S.ex (S.Y i) t * x) P Q) 0) * eps ℂ i = 0) →
    ∫ x, ((Φ x).map Complex.ofReal * b x).trace ∂g.μG = (b 1).trace)
    {ψ : Finset ι × δ → QuotientL2Space g} (hZ : ∀ p, ψ p ∈ SmoothVectorEstimates.WeakCasimirEigenspace S (piL g) w.cas) (hψ : ψ ∈ w.RelativeLieCochains (piL g)) : KernelCochainOperator g (CoefficientReproducingKernel.cK w Φ) ψ = ψ := by
  have := g.hG
  have hci := SmoothVectorEstimates.CI_Zc (S := S) (π := piL g) w.cas
  have cs := SmoothVectorEstimates.casimirActsByScalar_Zc (S := S) (π := piL g) g.μG w.cas
  let X : Finset ι × δ → ((piL g).sub hci).E := fun p => ⟨ψ p, hZ p⟩
  have hX : X ∈ w.RelativeLieCochains ((piL g).sub hci) := (SmoothVectorEstimates.mem_Co w).2 fun k hk => funext fun p => Subtype.ext (by
    have := congrFun ((SmoothVectorEstimates.mem_Co w).1 hψ k hk) p
    refine Eq.trans ?_ this
    show ((∑ q, _ • _ : SmoothVectorEstimates.WeakCasimirEigenspace S (piL g) w.cas) : (piL g).E) = ∑ q, _ • _
    push_cast
    rfl)
  funext p
  have e := congrArg Subtype.val (congrFun (reproducingOperator_eq_self w g.μG hΦ V3 cs hX) p)
  refine Eq.trans ?_ e
  simp only [SmoothVectorEstimates.TT, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.coe_sum,
    ContinuousLinearMap.coe_coe, KernelCochainOperator]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [subrepresentation_op_apply hci]
  rfl
theorem smoo_eq_cvK_cK {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} (hΦ : EulerPoincareKernel S g.μG Φ) {c : Frm G Gf ι δ} (hc : ∀ y, Continuous fun x => c (x, y)) :
    formSmoothing w g.μG Φ c = cvK g.μG (CoefficientReproducingKernel.cK w Φ) c := by
  have := g.hG
  have hk := Kr_cK_of_eulerPoincareKernel (g := g) w hΦ
  have h1 : Continuous Φ := continuous_matrix fun P Q => hΦ.cont P Q
  funext x p
  rw [formSmoothing, CoefficientSmoothing.ent_int (CoefficientSmoothing.ig w h1 hΦ.cs' (CoefficientSmoothing.cx hc x))]
  simp only [cvK, Matrix.mulVec, dotProduct]
  have ii : ∀ q, Integrable (fun z => CoefficientReproducingKernel.cK w Φ p q z * c (x.1 * z, x.2) q) g.μG := fun q =>
    ((hk.cont p q).mul ((continuous_apply q).comp (CoefficientSmoothing.cx hc x))).integrable_of_hasCompactSupport (hk.cs p q).mul_right
  exact integral_finsetSum _ fun q _ => ii q
theorem exists_continuous_rep_kernelOperator {K : Finset ι × δ → Finset ι × δ → G → ℂ} (hc : ∀ p q, Continuous (K p q)) (hs : ∀ p q, HasCompactSupport (K p q))
    {J₀ : Subgroup Gf} (Jo : IsOpen (J₀ : Set Gf)) (Jc : IsCompact (J₀ : Set Gf)) {ψ : Finset ι × δ → QuotientL2Space g}
    (fix : ∀ q, ∀ k ∈ J₀, rightTranslateL2 g (g.j2 k) (ψ q) = ψ q) (P) : ∃ φ : C2S g.Γ g.μ g.D ∅, jH (hSig0 g) φ = KernelCochainOperator g K ψ P := by
  choose f hf using fun q => exists_continuous_eq_smoothingOp (hc P q) (hs P q) Jo Jc (fix q)
  exact ⟨∑ q, f q, by simp only [map_sum, hf]; rfl⟩
theorem df_zero {B₁ B₂ : ι → FormFibreMatrix ι δ} {D : Module.End ℂ (Finset ι × δ → SmoothVectorEstimates.SmoothVectors₄ S (piL g))} (hD : IsFirstOrderOperator w B₁ B₂ D)
    {K : Finset ι × δ → Finset ι × δ → G → ℂ} (hk : IsSmoothCompactKernel S K) {ψ : Finset ι × δ → QuotientL2Space g} {c : Frm G Gf ι δ} (hT : KernelCochainOperator g K ψ = ψ)
    (cR : IsFunctionClass g ψ c) (cc : ∀ y, Continuous fun x => c (x, y)) (e : cvK g.μG K c = c) (h0 : D (xa hk ψ) = 0) :
    FirstOrderFormOperator (S := S) B₁ B₂ c = 0 := by
  have hk' := Kr_dK hk B₁ B₂
  have cl := isFunctionClass_kernelCochainOperator hk'.cont hk'.cs cR
  rw [← firstOrderFormOperator_kernelConvolution hk B₁ B₂ cc, e, ← Dv_TK_eq_TK_dK hk B₁ B₂, hT] at cl
  have hv : FirstOrderCochainOperator S B₁ B₂ ψ = 0 := by
    have := hD.val (xa hk ψ)
    rw [h0, map_zero, val_xa, hT] at this
    exact this.symm
  rw [hv] at cl
  exact SquareIntegrableClasses.IsFormClass.inj g (ClsF.toJ cl) (SquareIntegrableClasses.cls_zero g)
end F
end KernelRepresentative
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker InnerProductSpace Pointwise
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
open SymplecticTransfer hiding dg LocalDataObligation eps
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
open LocallySymmetricDeRham.CodifferentialOrthogonal LocallySymmetricDeRham.CasimirKillsHarmonicCochain AutomorphicCohomology.ConvolutionKernelAdjoint AutomorphicCohomology.ClassInnerProductCutoff AutomorphicCohomology.KernelOperatorOnForms AutomorphicCohomology.WeakHarmonicCasimirEigenspace AutomorphicCohomology.KernelRepresentative
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AutomorphicCohomology
namespace RegularityProof
theorem pReg_holds : HarmonicProjectionStatements.WeakHarmonicRegularity := by
  rintro ⟨⟨hEx, hId, hSp, hDec⟩, -⟩ G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w lg g hSmt L hO hLc X hlev hK ho
  have := g.hG
  set ψ : Finset ι × δ → QuotientL2Space g := fun p => X p with hψd
  have hB := SmallBumpFunction.bump_all S g.μG
  have hψ : ψ ∈ w.RelativeLieCochains (piL g) := (mem_Co' w).2 fun k hk => funext fun P => by
    have := congrArg (fun Y : SquareIntegrableClasses.SquareIntegrableForms _ g => Y P) (hK k hk)
    simp only [mOp_apply] at this
    exact this
  have hl : ∀ (u : L.K) p, rightTranslateL2 g (g.j2 u) (ψ p) = (L.χ u : ℂ) • ψ p := fun u p => by
    have := congrArg (fun Y : SquareIntegrableClasses.SquareIntegrableForms _ g => Y p) (hlev u)
    simp only [mOp_apply, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    exact this
  have hoE : ∀ (b : Frm G Gf ι δ) Yb, Form w (latticeImage g) L b → HasCompactSupportModLattice (latticeImage g) b →
      IsFunctionClass g Yb (FirstOrderFormOperator (S := S) (fun i => eps ℂ i ⊗ₖ (1 : Matrix δ δ ℂ)) (fun i => eps ℂ i ⊗ₖ w.dW (S.Y i)) b) → SmoothVectorEstimates.ip Yb ψ = 0 := fun b Yb h1 h2 h3 => by
    rw [ConvolutionKernelAdjoint.Df_E] at h3
    have := ho b _ h1 h2 (Or.inl (ClsF.toJ h3))
    rw [inner_hc] at this
    exact this
  have hoC : ∀ (b : Frm G Gf ι δ) Yb, Form w (latticeImage g) L b → HasCompactSupportModLattice (latticeImage g) b →
      IsFunctionClass g Yb (FirstOrderFormOperator (S := S) (fun i => -((eps ℂ i)ᵀ ⊗ₖ (1 : Matrix δ δ ℂ))) (fun i => (eps ℂ i)ᵀ ⊗ₖ w.dW (S.Y i)) b) → SmoothVectorEstimates.ip Yb ψ = 0 := fun b Yb h1 h2 h3 => by
    rw [ConvolutionKernelAdjoint.Df_C] at h3
    have := ho b _ h1 h2 (Or.inr (ClsF.toJ h3))
    rw [inner_hc] at this
    exact this
  have wk : ∀ (B₁ B₂ : ι → FormFibreMatrix ι δ) (D : Module.End ℂ (Finset ι × δ → SmoothVectorEstimates.SmoothVectors₄ S (piL g))), IsFirstOrderOperator w B₁ B₂ D →
      (∀ (b : Frm G Gf ι δ) Yb, Form w (latticeImage g) L b → HasCompactSupportModLattice (latticeImage g) b → IsFunctionClass g Yb (FirstOrderFormOperator (S := S) B₁ B₂ b) → SmoothVectorEstimates.ip Yb ψ = 0) →
      ∀ x, SmoothVectorEstimates.ip ψ (SmoothVectorEstimates.val (D x)) = 0 := fun B₁ B₂ D hD ho' x => by
    rw [hD.val]
    exact inner_firstOrderOperator_eq_zero hB (fun a a1 a2 a3 Y => vanishing_of_orthogonal_test_forms w hO hLc hψ hl hD ho'
      (a1.comp (f := fun t : ℝ => (t : ℂ)) Complex.ofRealCLM.contDiff) (hasCompactSupport_ofReal_comp a2) (fun k hk x => by simp only [a3 k hk x]) Y) fun P => (x P).2
  have wd := wk _ _ _ (Pr_eps_kronecker_dd w) hoE
  have ws := wk _ _ _ (Pr_eps_transpose_kronecker_ds w) hoC
  have hZ := zcW w hψ fun x' _ => ⟨wd x', ws x'⟩
  obtain ⟨V, V1, V2, V3⟩ := hId G A ι κ S g.μG inferInstance inferInstance
  have hT : ∀ Φ, EulerPoincareKernel S g.μG Φ → (∀ x ∉ V, Φ x = 0) → KernelCochainOperator g (CoefficientReproducingKernel.cK w Φ) ψ = ψ := fun Φ hΦ hV => reproducingKernel_fixes_cochain w hΦ (V3 Φ hΦ hV) hZ hψ
  have hEx' := (hEx G A ι κ S g.μG inferInstance inferInstance).1
  obtain ⟨Φ₀, h₀, z₀⟩ := hEx' V V1 V2
  have hk₀ := Kr_cK_of_eulerPoincareKernel (g := g) w h₀
  have hT₀ := hT Φ₀ h₀ z₀
  obtain ⟨J₀, Jo, Jc, hJ, χ1⟩ := hO.2
  have fix : ∀ q, ∀ k ∈ J₀, rightTranslateL2 g (g.j2 k) (ψ q) = ψ q := fun q k hk0 => by
    have := hl ⟨k, hJ hk0⟩ q
    rw [χ1 k hk0] at this
    simpa using this
  obtain ⟨c, cc, cR, ci⟩ := rep_of (Y := ψ) fun P => by
    have := exists_continuous_rep_kernelOperator hk₀.cont hk₀.cs Jo Jc fix P
    rwa [hT₀] at this
  have cy : ∀ y, Continuous fun x => c (x, y) := fun y => cc.comp (continuous_id.prodMk continuous_const)
  have uq : ∀ Φ, EulerPoincareKernel S g.μG Φ → (∀ x ∉ V, Φ x = 0) → formSmoothing w g.μG Φ c = c := fun Φ hΦ hV => by
    have hk := Kr_cK_of_eulerPoincareKernel (g := g) w hΦ
    have cl := isFunctionClass_kernelCochainOperator hk.cont hk.cs cR
    rw [hT Φ hΦ hV] at cl
    rw [smoo_eq_cvK_cK w hΦ cy]
    exact SquareIntegrableClasses.IsFormClass.inj g (ClsF.toJ cl) (ClsF.toJ cR)
  have e₀ : cvK g.μG (CoefficientReproducingKernel.cK w Φ₀) c = c := by rw [← smoo_eq_cvK_cK w h₀ cy]; exact uq Φ₀ h₀ z₀
  have sm : IsSmoothForm S c := fun y => by
    have := smooth_kernelConvolution (g := g) hk₀ cy y
    rwa [e₀] at this
  have hform : Form w (latticeImage g) L c := ⟨eq_of_cls w cR hψ hl ci, sm⟩
  set x := xa hk₀ ψ with hx
  have vx : SmoothVectorEstimates.val x = ψ := by rw [hx, val_xa, hT₀]
  have d0 : SmoothVectorEstimates.dd (piL g) w x = 0 := by
    have h1 := SmoothVectorEstimates.ip_dd_eq_ip_ds (π := piL g) w (SmoothVectorEstimates.dd (piL g) w x) x
    have h2 : SmoothVectorEstimates.ip x (SmoothVectorEstimates.ds (piL g) w (SmoothVectorEstimates.dd (piL g) w x)) = 0 := by
      have := ws (SmoothVectorEstimates.dd (piL g) w x)
      rw [← vx] at this
      exact this
    refine SmoothVectorEstimates.eq_zero_of_ip_self_eq_zero ?_
    rw [h1, SmoothVectorEstimates.ip_conj_symm₂ x, h2, map_zero]
  have s0 : SmoothVectorEstimates.ds (piL g) w x = 0 := by
    have h1 := SmoothVectorEstimates.ip_dd_eq_ip_ds (π := piL g) w x (SmoothVectorEstimates.ds (piL g) w x)
    have h2 : SmoothVectorEstimates.ip x (SmoothVectorEstimates.dd (piL g) w (SmoothVectorEstimates.ds (piL g) w x)) = 0 := by
      have := wd (SmoothVectorEstimates.ds (piL g) w x)
      rw [← vx] at this
      exact this
    refine SmoothVectorEstimates.eq_zero_of_ip_self_eq_zero ?_
    rw [← h1, h2]
  refine ⟨c, cR, hform, ?_, ?_, fun V' V'o V's => ?_⟩
  · rw [← ConvolutionKernelAdjoint.Df_E w c]
    exact df_zero w (Pr_eps_kronecker_dd w) hk₀ hT₀ cR cy e₀ d0
  · rw [← ConvolutionKernelAdjoint.Df_C w c]
    exact df_zero w (Pr_eps_transpose_kronecker_ds w) hk₀ hT₀ cR cy e₀ s0
  · obtain ⟨Φ, h1, h2⟩ := hEx' (V ∩ V') (V1.inter V'o) (Set.subset_inter V2 V's)
    exact ⟨Φ, h1, fun x hx => h2 x fun e => hx e.2, uq Φ h1 fun x hx => h2 x fun e => hx e.1⟩
end RegularityProof
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
open LocallySymmetricDeRham.CodifferentialOrthogonal LocallySymmetricDeRham.SmoothParametricIntegrals LocallySymmetricDeRham.CasimirKillsHarmonicCochain
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CuspidalProjectionClass
section A
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (g : Glob G Gf)
def cuspFormInclusionL2 : g.π.E →L[ℂ] QuotientL2Space g := ⟨inclL2LinearMap, incl_cont g⟩
def prj : QuotientL2Space g →L[ℂ] g.π.E := ContinuousLinearMap.adjoint (cuspFormInclusionL2 g)
theorem prj_inner (x : QuotientL2Space g) (u : g.π.E) : ⟪prj g x, u⟫_ℂ = ⟪x, incl g u⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left (cuspFormInclusionL2 g) u x
theorem cuspProjection_rightTranslateL2 (j : g.H) (x : QuotientL2Space g) : prj g (rightTranslateL2 g j x) = g.π.ρ j (prj g x) := by
  refine ext_inner_right ℂ fun u => ?_
  rw [prj_inner, r0_adj, ← incl_rho, ← prj_inner]
  have h := (g.π.ρ j).inner_map_map (prj g x) (g.π.ρ j⁻¹ u)
  rw [← h]
  congr 1
  rw [← UnitaryContinuousRep.mul, mul_inv_cancel, UnitaryContinuousRep.one]
variable {J : Type} [Fintype J]
def IsSquareIntegrableClass (X : J → QuotientL2Space g) (c : G × Gf → J → ℂ) : Prop :=
  ∀ p, ∃ φ : C2S g.Γ g.μ g.D ∅, jH (hSig0 g) φ = X p ∧ ∀ x, φ.1 x = c (g.e x) p
variable {g}
theorem exists_cl {c : G × Gf → J → ℂ} (hc : Continuous c) (hi : ∀ γ ∈ latticeImage g, ∀ x, c (γ * x) = c x)
    (hs : MemLp (fun x => c (g.e x)) 2 (g.μ.restrict g.D)) : ∃ X : J → QuotientL2Space g, IsSquareIntegrableClass g X c := by
  have m : ∀ P, (fun x => c (g.e x) P) ∈ C2S g.Γ g.μ g.D ∅ := fun P => by
    have ct : Continuous fun x => c (g.e x) P := (continuous_apply P).comp (hc.comp g.e.continuous)
    refine ⟨ct, fun γ hγ x => ?_, (memLp_pi_iff.1 hs) P, fun U hU => hU.elim⟩
    show c (g.e (γ * x)) P = c (g.e x) P
    rw [map_mul, hi _ (e_mem g hγ)]
  exact ⟨fun P => jH (hSig0 g) ⟨_, m P⟩, fun P => ⟨⟨_, m P⟩, rfl, fun _ => rfl⟩⟩
theorem IsSquareIntegrableClass.uniq {X X' : J → QuotientL2Space g} {c : G × Gf → J → ℂ} (h : IsSquareIntegrableClass g X c) (h' : IsSquareIntegrableClass g X' c) : X = X' := by
  funext p
  obtain ⟨φ, a, b⟩ := h p
  obtain ⟨φ', a', b'⟩ := h' p
  have e : φ = φ' := Subtype.ext (funext fun x => (b x).trans (b' x).symm)
  rw [← a, ← a', e]
theorem IsSquareIntegrableClass.zero_of {X : J → QuotientL2Space g} {c : G × Gf → J → ℂ} (h : IsSquareIntegrableClass g X c) {p : J} (hp : ∀ x, c x p = 0) : X p = 0 := by
  obtain ⟨φ, a, b⟩ := h p
  have e : φ = 0 := Subtype.ext (funext fun x => (b x).trans (hp _))
  rw [← a, e, map_zero]
theorem IsSquareIntegrableClass.mat [DecidableEq J] {X : J → QuotientL2Space g} {c : G × Gf → J → ℂ} (h : IsSquareIntegrableClass g X c) (B : Matrix J J ℂ) :
    IsSquareIntegrableClass g (fun p => ∑ q, B p q • X q) (fun x => B *ᵥ c x) := by
  choose φ a b using h
  intro p
  refine ⟨∑ q, B p q • φ q, ?_, fun x => ?_⟩
  · simp only [map_sum, map_smul, a]
  · simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, b,
      smul_eq_mul]
theorem IsSquareIntegrableClass.rt {X : J → QuotientL2Space g} {c : G × Gf → J → ℂ} (h : IsSquareIntegrableClass g X c) (j : g.H) :
    IsSquareIntegrableClass g (fun p => rightTranslateL2 g j (X p)) (fun x => c (x * g.e j)) := by
  intro p
  obtain ⟨φ, a, b⟩ := h p
  refine ⟨rtL (hSig0 g) j φ, ?_, fun x => ?_⟩
  · show _ = rightTranslateL2 g j (X p)
    rw [← a]
    exact (π0_j (hSig0 g) g.hD j φ).symm
  · show φ.1 (x * j) = _
    rw [b, map_mul]
theorem IsSquareIntegrableClass.add {X X' : J → QuotientL2Space g} {c c' : G × Gf → J → ℂ} (h : IsSquareIntegrableClass g X c) (h' : IsSquareIntegrableClass g X' c') :
    IsSquareIntegrableClass g (X + X') (c + c') := fun p => by
  obtain ⟨φ, a, b⟩ := h p
  obtain ⟨φ', a', b'⟩ := h' p
  exact ⟨φ + φ', by rw [map_add, a, a']; rfl, fun x => by simp [b, b']⟩
theorem IsSquareIntegrableClass.zero : IsSquareIntegrableClass g (0 : J → QuotientL2Space g) 0 := fun p => ⟨0, map_zero _, fun _ => rfl⟩
end A
end CuspidalProjectionClass
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
open LocallySymmetricDeRham.CodifferentialOrthogonal LocallySymmetricDeRham.SmoothParametricIntegrals LocallySymmetricDeRham.CasimirKillsHarmonicCochain
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace SmoothFixedVectors
open CuspidalProjectionClass
section B
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} (w : S.CoefficientSystem δ)
  {g : Glob G Gf}
def bK (Φ : G → Matrix (Finset ι) (Finset ι) ℝ) (p q : Finset ι × δ) (z : G) : ℂ := (complexify₂ (Φ z) ⊗ₖ w.W z) p q
theorem Sm_bK_of_eulerPoincareKernel {μ : Measure G} {Φ} (h : EulerPoincareKernel S μ Φ) (p q : Finset ι × δ) : IsLocallySmoothRestriction S.toLG (bK w Φ p q) := by
  have h1 : IsLocallySmoothRestriction S.toLG fun x => Φ x p.1 q.1 := fun x => h.sm p.1 q.1 x
  have h2 : IsLocallySmoothRestriction S.toLG fun x => ((Φ x p.1 q.1 : ℝ) : ℂ) := h1.comp (f := fun t : ℝ => (t : ℂ)) Complex.ofRealCLM.contDiff
  have h3 : IsLocallySmoothRestriction S.toLG fun x => w.W x p.2 q.2 := fun x => w.sm p.2 q.2 x
  exact h2.mul h3
theorem hasCompactSupport_bK {μ : Measure G} {Φ} (h : EulerPoincareKernel S μ Φ) (p q : Finset ι × δ) : HasCompactSupport (bK w Φ p q) :=
  (hasCompactSupport_ofReal_comp (h.cs p.1 q.1)).mul_right
theorem class_sum_smoothingOp {X : Finset ι × δ → QuotientL2Space g} {c : G × Gf → Finset ι × δ → ℂ} (h : IsSquareIntegrableClass g X c)
    (a : Finset ι × δ → Finset ι × δ → G → ℂ) (ac : ∀ p q, Continuous (a p q)) (as : ∀ p q, HasCompactSupport (a p q)) :
    IsSquareIntegrableClass g (fun p => ∑ q, smoothingOp g (a p q) (X q)) (fun x p => ∑ q, ∫ z, a p q z * c (x.1 * z, x.2) q ∂g.μG) := by
  have := g.hG
  choose φ a' b using h
  choose m e using fun p q => integral_smul_rep_jH_eq_jH_conv (hSig0 g) g.hD g.μG (j1_cont g) (ac p q) (as p q) (φ q)
  intro p
  refine ⟨∑ q, ⟨_, m p q⟩, ?_, fun x => ?_⟩
  · simp only [map_sum, ← e, ← a']
    rfl
  · rw [Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    show ∫ z, a p q z * (φ q).1 (x * g.j1 z) ∂g.μG = _
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [b, e_j1]
variable {μ : Measure G} [IsTwoSidedHaarMeasure μ] {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} {c : Frm G Gf ι δ}
theorem smoo_apply_eq_sum_integral_bK (hΦ : EulerPoincareKernel S μ Φ) (hc : ∀ y, Continuous fun x => c (x, y)) (x : G × Gf) (p : Finset ι × δ) :
    formSmoothing w μ Φ c x p = ∑ q, ∫ z, bK w Φ p q z * c (x.1 * z, x.2) q ∂μ := by
  have ct : ∀ p q, Continuous fun z => bK w Φ p q z * c (x.1 * z, x.2) q := fun p q =>
    (Sm_bK_of_eulerPoincareKernel w hΦ p q).cont.mul ((continuous_apply q).comp ((hc x.2).comp (continuous_const.mul continuous_id)))
  have it : ∀ p q, Integrable (fun z => bK w Φ p q z * c (x.1 * z, x.2) q) μ := fun p q =>
    (ct p q).integrable_of_hasCompactSupport (hasCompactSupport_bK w hΦ p q).mul_right
  have ev : ∀ r z, ((complexify₂ (Φ z) ⊗ₖ w.W z) *ᵥ c (x.1 * z, x.2)) r = ∑ q, bK w Φ r q z * c (x.1 * z, x.2) q := fun r z => rfl
  rw [formSmoothing, eval_integral]
  · simp only [ev]
    exact integral_finsetSum _ fun q _ => it p q
  · intro r
    simp only [ev]
    exact integrable_finsetSum _ fun q _ => it r q
theorem rightDerivative_of_formSmoothing_eq (hΦ : EulerPoincareKernel S μ Φ) (hs : IsSmoothForm S c) (hfix : formSmoothing w μ Φ c = c) (Z : S.g) (x : G × Gf) (p : Finset ι × δ) :
    rightDerivative S Z c x p = ∑ q, ∫ z, -dL S.toLG Z (bK w Φ p q) z * c (x.1 * z, x.2) q ∂μ := by
  have hc : ∀ y, Continuous fun x => c (x, y) := fun y => (hs y).cont
  have fc : ∀ q, Continuous fun z => c (z, x.2) q := fun q => (continuous_apply q).comp (hc x.2)
  have sm : ∀ q, IsLocallySmoothRestriction S.toLG fun z' => ∫ z, bK w Φ p q z * c (z' * z, x.2) q ∂μ := fun q =>
    smooth_integral_mul_translate (μ := μ) (Sm_bK_of_eulerPoincareKernel w hΦ p q) (hasCompactSupport_bK w hΦ p q) (f := fun z => c (z, x.2) q) (fc q)
  have h1 := (hasDerivAt_pi.1 ((hs x.2).hR Z x.1) p).deriv
  have h2 : ∀ t : ℝ, c (x.1 * S.toLG.ex Z t, x.2) p = ∑ q, ∫ z, bK w Φ p q z * c (x.1 * S.toLG.ex Z t * z, x.2) q ∂μ := fun t => by
    conv_lhs => rw [← hfix]
    exact smoo_apply_eq_sum_integral_bK w hΦ hc _ p
  have h3 := HasDerivAt.fun_sum (u := Finset.univ) fun q _ => (sm q).hR Z x.1
  simp only [← h2] at h3
  have e := h3.unique (hasDerivAt_pi.1 ((hs x.2).hR Z x.1) p)
  have e' : rightDerivative S Z c x p = rightLieDerivative₂ S.toLG Z (fun z => c (z, x.2)) x.1 p := rfl
  rw [e', ← e]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [rightDeriv_integral_mul_translate (μ := μ) (Sm_bK_of_eulerPoincareKernel w hΦ p q) (hasCompactSupport_bK w hΦ p q) (f := fun z => c (z, x.2) q) (fc q) Z x.1, ← integral_neg]
  simp only [neg_mul]
theorem DL_finset_sum {π : UnitaryContinuousRep G} {T : Type} (s : Finset T) {v : T → π.E} (h : ∀ q, v q ∈ SmoothVectorEstimates.SmoothVectors₄ S π) (Z : S.g) :
    S.DL π Z (∑ q ∈ s, v q) = ∑ q ∈ s, S.DL π Z (v q) := by
  have h3 := HasDerivAt.fun_sum (u := s) fun q _ => SmoothVectorEstimates.hD0 (h q) Z
  simp only [← map_sum] at h3
  exact h3.deriv
variable {X : Finset ι × δ → QuotientL2Space g}
theorem fix_eq {Φ} (hΦ : EulerPoincareKernel S g.μG Φ) {c : Frm G Gf ι δ} (hc : ∀ y, Continuous fun x => c (x, y)) (hfix : formSmoothing w g.μG Φ c = c)
    (hX : IsSquareIntegrableClass g X c) (p) : X p = ∑ q, smoothingOp g (bK w Φ p q) (X q) := by
  have := g.hG
  have h1 := class_sum_smoothingOp hX (bK w Φ) (fun p q => (Sm_bK_of_eulerPoincareKernel w hΦ p q).cont) (hasCompactSupport_bK w hΦ)
  have e : (fun (x : G × Gf) p => ∑ q, ∫ z, bK w Φ p q z * c (x.1 * z, x.2) q ∂g.μG) = c := by
    funext x p
    rw [← smoo_apply_eq_sum_integral_bK w hΦ hc x p, hfix]
  rw [e] at h1
  exact congrFun (hX.uniq h1) p
theorem mem_smooth_of_formSmoothing_eq {Φ} (hΦ : EulerPoincareKernel S g.μG Φ) {c : Frm G Gf ι δ} (hc : ∀ y, Continuous fun x => c (x, y)) (hfix : formSmoothing w g.μG Φ c = c)
    (hX : IsSquareIntegrableClass g X c) (p) : X p ∈ SmoothVectorEstimates.SmoothVectors₄ S (piL g) := by
  rw [fix_eq w hΦ hc hfix hX p]
  exact Submodule.sum_mem _ fun q _ => smoothingOp_mem_smoothVectors (Sm_bK_of_eulerPoincareKernel w hΦ p q) (hasCompactSupport_bK w hΦ p q) _
theorem class_rightDerivative_of_formSmoothing_eq {Φ} (hΦ : EulerPoincareKernel S g.μG Φ) {c : Frm G Gf ι δ} (hs : IsSmoothForm S c) (hfix : formSmoothing w g.μG Φ c = c)
    (hX : IsSquareIntegrableClass g X c) (Z : S.g) : IsSquareIntegrableClass g (fun p => S.DL (piL g) Z (X p)) (rightDerivative S Z c) := by
  have := g.hG
  have hc : ∀ y, Continuous fun x => c (x, y) := fun y => (hs y).cont
  have h1 := class_sum_smoothingOp hX (fun p q z => -dL S.toLG Z (bK w Φ p q) z) (fun p q => ((Sm_bK_of_eulerPoincareKernel w hΦ p q).dL Z).cont.neg)
    (fun p q => (hasCompactSupport_leftDeriv₂ (hasCompactSupport_bK w hΦ p q) Z).neg)
  have e : (fun (x : G × Gf) p => ∑ q, ∫ z, -dL S.toLG Z (bK w Φ p q) z * c (x.1 * z, x.2) q ∂g.μG) = rightDerivative S Z c := by
    funext x p
    rw [rightDerivative_of_formSmoothing_eq w hΦ hs hfix Z x p]
  rw [e] at h1
  have e2 : (fun p => S.DL (piL g) Z (X p)) = fun p => ∑ q, smoothingOp g (fun z => -dL S.toLG Z (bK w Φ p q) z) (X q) := by
    funext p
    conv_lhs => rw [fix_eq w hΦ hc hfix hX p]
    rw [DL_finset_sum _ (fun q => smoothingOp_mem_smoothVectors (Sm_bK_of_eulerPoincareKernel w hΦ p q) (hasCompactSupport_bK w hΦ p q) _)]
    exact Finset.sum_congr rfl fun q _ => deriv_smoothingOp (Sm_bK_of_eulerPoincareKernel w hΦ p q) (hasCompactSupport_bK w hΦ p q) Z _
  rw [e2]
  exact h1
end B
end SmoothFixedVectors
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
open LocallySymmetricDeRham.CodifferentialOrthogonal LocallySymmetricDeRham.SmoothParametricIntegrals LocallySymmetricDeRham.CasimirKillsHarmonicCochain
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace WeakAdjointness
open CuspidalProjectionClass SmoothFixedVectors
section C
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} (w : S.CoefficientSystem δ)
  {g : Glob G Gf}
theorem skew {x : QuotientL2Space g} (hx : x ∈ SmoothVectorEstimates.SmoothVectors₄ S (piL g)) {u : g.π.E} (hu : S.SmV g.π1 u) (Z : S.g) :
    ⟪x, incl g (S.DL g.π1 Z u)⟫_ℂ = -⟪S.DL (piL g) Z x, incl g u⟫_ℂ := by
  have h1 := SmoothVectorEstimates.hD0 hx Z
  have h2 : HasDerivAt (fun t => cuspFormInclusionL2 g (g.π1.ρ (S.ex Z t) u)) (cuspFormInclusionL2 g (S.DL g.π1 Z u)) 0 :=
    SmoothVectorEstimates.cL (π := g.π1) (cuspFormInclusionL2 g) (SmoothVectorEstimates.hD0 (S := S) (π := g.π1) (v := u) hu Z)
  have h3 := HasDerivAt.inner ℂ h1 h2
  have e : ∀ t, ⟪(piL g).ρ (S.ex Z t) x, cuspFormInclusionL2 g (g.π1.ρ (S.ex Z t) u)⟫_ℂ = ⟪x, incl g u⟫_ℂ := fun t => by
    have e1 : cuspFormInclusionL2 g (g.π1.ρ (S.ex Z t) u) = (piL g).ρ (S.ex Z t) (incl g u) := incl_rho g _ u
    rw [e1]
    exact ((piL g).ρ (S.ex Z t)).inner_map_map _ _
  simp only [e] at h3
  have h4 := h3.unique (hasDerivAt_const (0 : ℝ) _)
  have z : S.ex Z 0 = 1 := S.toLG.ex_zero Z
  simp only [z, map_one] at h4
  have h5 : ⟪x, incl g (S.DL g.π1 Z u)⟫_ℂ + ⟪S.DL (piL g) Z x, incl g u⟫_ℂ = 0 := h4
  exact eq_neg_of_add_eq_zero_left h5
variable {J : Type} [Fintype J] [DecidableEq J]
theorem IsSquareIntegrableClass₂.sum {T : Type} (s : Finset T) {X : T → J → QuotientL2Space g} {c : T → G × Gf → J → ℂ} (h : ∀ i, IsSquareIntegrableClass g (X i) (c i)) :
    IsSquareIntegrableClass g (fun p => ∑ i ∈ s, X i p) (fun x p => ∑ i ∈ s, c i x p) := by
  choose φ a b using h
  intro p
  refine ⟨∑ i ∈ s, φ i p, ?_, fun x => ?_⟩
  · simp only [map_sum, a]
  · simp only [Submodule.coe_sum, Finset.sum_apply, b]
theorem sum_comm_outer_three {P I Q : Type} [Fintype P] [Fintype I] [Fintype Q] (f : Q → I → P → ℂ) :
    ∑ q, ∑ i, ∑ p, f q i p = ∑ p, ∑ i, ∑ q, f q i p := by
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Q)) (t := (Finset.univ : Finset P))]
  rw [Finset.sum_comm]
theorem weak_adj {X : J → QuotientL2Space g} (hX : ∀ p, X p ∈ SmoothVectorEstimates.SmoothVectors₄ S (piL g)) (M N : ι → Matrix J J ℂ) {u : J → g.π.E}
    (hu : ∀ p, S.SmV g.π1 (u p)) :
    ∑ p, ⟪prj g (X p), (∑ i, (matrixTensorOperator (M i) 1 (fun q => S.DL g.π1 (S.Y i) (u q)) + matrixTensorOperator (N i) 1 u)) p⟫_ℂ =
    ∑ q, ⟪∑ i, (∑ p, (-(M i)ᴴ) q p • S.DL (piL g) (S.Y i) (X p) + ∑ p, (N i)ᴴ q p • X p), incl g (u q)⟫_ℂ := by
  have ev : ∀ (i : ι) p, (matrixTensorOperator (M i) 1 (fun q => S.DL g.π1 (S.Y i) (u q)) + matrixTensorOperator (N i) 1 u) p =
      ∑ q, M i p q • S.DL g.π1 (S.Y i) (u q) + ∑ q, N i p q • u q := fun i p => rfl
  have key : ∀ p i q, ⟪prj g (X p), S.DL g.π1 (S.Y i) (u q)⟫_ℂ = -⟪S.DL (piL g) (S.Y i) (X p), incl g (u q)⟫_ℂ :=
    fun p i q => by rw [prj_inner, skew (hX p) (hu q)]
  simp only [Finset.sum_apply, ev, inner_sum, inner_add_right, inner_smul_right, key, sum_inner, inner_add_left,
    inner_smul_left, Matrix.neg_apply, Matrix.conjTranspose_apply, map_neg, Finset.sum_add_distrib]
  have e2 : ∀ p q, ⟪prj g (X p), u q⟫_ℂ = ⟪X p, incl g (u q)⟫_ℂ := fun p q => prj_inner g _ _
  simp only [e2, starRingEnd_apply, star_star]
  refine congrArg₂ (· + ·) (Eq.trans ?_ (sum_comm_outer_three _).symm) (Eq.trans ?_ (sum_comm_outer_three _).symm)
  · simp only [neg_mul, mul_neg]
  · rfl
theorem weak_cl {Φ} (hΦ : EulerPoincareKernel S g.μG Φ) {c : Frm G Gf ι δ} (hs : IsSmoothForm S c) (hfix : formSmoothing w g.μG Φ c = c)
    {X : Finset ι × δ → QuotientL2Space g} (hX : IsSquareIntegrableClass g X c) (M N : ι → Matrix (Finset ι × δ) (Finset ι × δ) ℂ)
    (hz : (fun x p => ∑ i, (((-(M i)ᴴ) *ᵥ rightDerivative S (S.Y i) c x) p + ((N i)ᴴ *ᵥ c x) p)) = (0 : G × Gf → Finset ι × δ → ℂ))
    {u : Finset ι × δ → g.π.E} (hu : ∀ p, S.SmV g.π1 (u p)) :
    ∑ p, ⟪prj g (X p), (∑ i, (matrixTensorOperator (M i) 1 (fun q => S.DL g.π1 (S.Y i) (u q)) + matrixTensorOperator (N i) 1 u)) p⟫_ℂ = 0 := by
  have hc : ∀ y, Continuous fun x => c (x, y) := fun y => (hs y).cont
  rw [weak_adj (fun p => mem_smooth_of_formSmoothing_eq w hΦ hc hfix hX p) M N hu]
  have h3 := IsSquareIntegrableClass₂.sum Finset.univ fun i => ((class_rightDerivative_of_formSmoothing_eq w hΦ hs hfix hX (S.Y i)).mat (-(M i)ᴴ)).add (hX.mat (N i)ᴴ)
  have h4 : IsSquareIntegrableClass g (fun q => ∑ i, (∑ p, (-(M i)ᴴ) q p • S.DL (piL g) (S.Y i) (X p) + ∑ p, (N i)ᴴ q p • X p)) 0 := by
    rw [← hz]
    exact h3
  have h5 := CuspidalProjectionClass.IsSquareIntegrableClass.uniq h4 CuspidalProjectionClass.IsSquareIntegrableClass.zero
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [congrFun h5 q]
  exact inner_zero_left _
end C
end WeakAdjointness
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
open LocallySymmetricDeRham.CodifferentialOrthogonal LocallySymmetricDeRham.SmoothParametricIntegrals LocallySymmetricDeRham.CasimirKillsHarmonicCochain
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CuspidalClassHecke
open CuspidalProjectionClass SmoothFixedVectors WeakAdjointness
section D
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} (w : S.CoefficientSystem δ)
  {g : Glob G Gf} {X : Finset ι × δ → QuotientL2Space g} {c : Frm G Gf ι δ}
theorem Cl_smul {J : Type} [Fintype J] {X : J → QuotientL2Space g} {c : G × Gf → J → ℂ} (h : IsSquareIntegrableClass g X c) (s : ℂ) :
    IsSquareIntegrableClass g (fun p => s • X p) (fun x => s • c x) := fun p => by
  obtain ⟨φ, a, b⟩ := h p
  exact ⟨s • φ, by rw [map_smul, a], fun x => by simp [b]⟩
theorem co_mem (hk : ∀ k ∈ S.K, ∀ x : G × Gf, (complexify₂ (Lam (S.adp k)) ⊗ₖ w.W k) *ᵥ c (x.1 * k, x.2) = c x) (hX : IsSquareIntegrableClass g X c) :
    (fun p => prj g (X p)) ∈ w.RelativeLieCochains g.π1 := by
  simp only [Sym.CoefficientSystem.RelativeLieCochains, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  intro k hK
  funext p
  have h1 := (hX.rt (g.j1 k)).mat (complexify₂ (Lam (S.adp k)) ⊗ₖ w.W k)
  have e : (fun x => (complexify₂ (Lam (S.adp k)) ⊗ₖ w.W k) *ᵥ c (x * g.e (g.j1 k))) = c := by
    funext x
    rw [e_j1', ← hk k hK x]
    congr 2
    exact Prod.ext rfl (mul_one _)
  rw [e] at h1
  have e2 := congrFun (hX.uniq h1) p
  show ∑ q, (complexify₂ (Lam (S.adp k)) ⊗ₖ w.W k) p q • g.π.ρ (g.j1 k) (prj g (X q)) = prj g (X p)
  rw [e2]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [cuspProjection_rightTranslateL2]
variable {L : ArithmeticGroupCohomology.Level ℂ Gf}
theorem lev_eq (hl : ∀ (u : L.K) (x : G × Gf), c (x.1, x.2 * u) = (L.χ u : ℂ) • c x) (hX : IsSquareIntegrableClass g X c) (u : L.K) (p) :
    g.π.ρ (g.j2 u) (prj g (X p)) = (L.χ u : ℂ) • prj g (X p) := by
  have h1 := hX.rt (g.j2 u)
  have e : (fun x => c (x * g.e (g.j2 u))) = fun x => (L.χ u : ℂ) • c x := by
    funext x
    rw [e_j2', ← hl u x]
    congr 1
    exact Prod.ext (mul_one _) rfl
  rw [e] at h1
  have e2 := congrFun (h1.uniq (Cl_smul hX _)) p
  rw [← cuspProjection_rightTranslateL2, e2, map_smul]
theorem cuspProjection_mem_smooth (hL : OpenLev L) (hl : ∀ (u : L.K) (x : G × Gf), c (x.1, x.2 * u) = (L.χ u : ℂ) • c x) (hX : IsSquareIntegrableClass g X c) (p) :
    prj g (X p) ∈ OpenFixedVectors g.π g.j2 := by
  obtain ⟨-, J, Jo, -, hJ, h1⟩ := hL
  show ∀ᶠ h in 𝓝 (1 : Gf), g.π.ρ (g.j2 h) (prj g (X p)) = prj g (X p)
  filter_upwards [Jo.mem_nhds J.one_mem] with u hu
  have e := lev_eq hl hX ⟨u, hJ hu⟩ p
  rw [h1 u hu] at e
  simpa using e
theorem transl_pi {N : Type} (t : MonoidAlgebra ℂ Gf) (f : Gf → N → ℂ) (y : Gf) (p : N) :
    ArithmeticGroupCohomology.transl (N → ℂ) t f y p = ArithmeticGroupCohomology.transl ℂ t (fun z => f z p) y := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single s a => simp [ArithmeticGroupCohomology.transl_single]
theorem Cl_hkL0_heck (hX : IsSquareIntegrableClass g X c) (t : MonoidAlgebra ℂ Gf) : IsSquareIntegrableClass g (fun p => l2HeckeAlgebraHom t (X p)) (heckeActionForm t c) := fun p => by
  obtain ⟨φ, a, b⟩ := hX p
  obtain ⟨φ', a', b'⟩ := hl0_rep φ t
  refine ⟨φ', a'.trans (by rw [a]), fun x => ?_⟩
  have e := b' (g.e x)
  rw [g.e.symm_apply_apply] at e
  rw [e]
  show _ = ArithmeticGroupCohomology.transl _ t (fun y => c ((g.e x).1, y)) (g.e x).2 p
  rw [transl_pi]
  have e6 : (fun y => φ.1 (g.e.symm ((g.e x).1, y))) = fun z => c ((g.e x).1, z) p :=
    funext fun y => by rw [b, g.e.apply_symm_apply]
  rw [e6]
theorem perp_eq {p : Finset ι × δ} {f : G × Gf → ℂ} {v : g.π.E} (hX : IsSquareIntegrableClass g X c) (hv : v = prj g (X p)) (hf : Repr g v f)
    {φ : g.H → ℂ} (hφ : φ ∈ SymplecticTransfer.C2 g.Γ g.𝒩 g.μ g.D) :
    ∫ x in g.D, c (g.e x) p * conj (φ x) ∂g.μ = ∫ x in g.D, f (g.e x) * conj (φ x) ∂g.μ := by
  obtain ⟨φc, a, b⟩ := hX p
  obtain ⟨φy, a', b'⟩ := hf
  let φk : C2S g.Γ g.μ g.D g.𝒩 := ⟨φ, hφ⟩
  have e1 : ⟪jH (hSig g) φk, v⟫_ℂ = ⟪incl g (jH (hSig g) φk), X p⟫_ℂ := by
    rw [hv, ← inner_conj_symm, prj_inner, inner_conj_symm]
  have e2 := e1
  rw [← a', inclusion_classMap_eq, ← a] at e2
  have e3 : ⟪jH (hSig g) φk, jH (hSig g) φy⟫_ℂ = _ := inner_toL2_eq_setIntegral (g := g) φk φy
  have e4 := inner_toL2_eq_setIntegral (g := g) (𝒩' := ∅) ⟨φ, hφ.1, hφ.2.1, hφ.2.2.1, fun _ h => h.elim⟩ φc
  have e5 := e3.symm.trans (e2.trans e4)
  simp only [b, b'] at e5
  exact e5.symm
end D
end CuspidalClassHecke
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
open LocallySymmetricDeRham.CodifferentialOrthogonal LocallySymmetricDeRham.SmoothParametricIntegrals LocallySymmetricDeRham.CasimirKillsHarmonicCochain
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace TensorSignIdentities
section M
variable {J E : Type} [Fintype J] [AddCommGroup E] [Module ℂ E]
theorem neg_tenC_eq_tenC_neg (B : Matrix J J ℂ) (T : E →ₗ[ℂ] E) (f : J → E) : -matrixTensorOperator B T f = matrixTensorOperator (-B) T f := by
  funext p
  show -∑ q, B p q • T (f q) = ∑ q, (-B) p q • T (f q)
  simp [Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib]
end M
theorem eps_T {ι : Type} [Fintype ι] [LinearOrder ι] (i : ι) : ((eps ℂ i)ᵀ)ᴴ = eps ℂ i := by
  rw [← eps_H, Matrix.conjTranspose_conjTranspose]
end TensorSignIdentities
namespace CuspidalPartProof
open CuspidalProjectionClass SmoothFixedVectors WeakAdjointness CuspidalClassHecke TensorSignIdentities
theorem cuspidalPartHarmonic_holds : HarmonicProjectionStatements.CuspidalPartHarmonic := by
  intro hIn0 G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w hl g M i hsm hH h hh L hL hLc X t θ k ψ ht hf hdg hd1 hd2 hsq hek hΦ
  obtain ⟨Φ, hEP, hfix⟩ := hΦ
  obtain ⟨hEa, hFlatFrameAtMovingPoint, hCalc, hFlow, hSmoo, hCut, hDecC, hDual, hHR, hHodge⟩ := id hIn0
  obtain ⟨h₀, hrep, -, -, -, -, hIso, hHk, hLast⟩ := hHR hEa hCalc hSmoo G A ι κ Gf δ S w hl g M i hsm hH
  have eh : h₀ = h := by
    ext y : 1
    funext x p
    exact congrFun (LocallySymmetricDeRham.ArchimedeanCentralAction.reprUniq (hrep.rep y p) (hh.rep y p)) x
  subst eh
  have hcont : Continuous ψ := (hCalc G A ι κ Gf δ S w hl (latticeImage g) L).2.2.1 hL ψ ⟨hf.1, fun y => (hf.2 y).cont⟩
  obtain ⟨Xc, hX⟩ := exists_cl (g := g) (J := Finset ι × δ) hcont hf.1.inv hsq
  obtain ⟨y, hy⟩ := hLast (fun p => prj g (Xc p)) (fun p => cuspProjection_mem_smooth hL hf.1.lev hX p) (co_mem w hf.1.eqK hX) fun u _ hu => by
    constructor
    · refine weak_cl w hEP hf.2 hfix hX (fun i => eps ℂ i ⊗ₖ (1 : Matrix δ δ ℂ)) (fun i => eps ℂ i ⊗ₖ w.dW (S.Y i)) ?_ hu
      funext x p
      have e := congrFun (congrFun hd2 x) p
      simp only [dCod, Finset.sum_apply, Pi.add_apply, Pi.neg_apply] at e
      simp only [Matrix.conjTranspose_kronecker, eps_H, Matrix.conjTranspose_one, w.herm, Matrix.neg_mulVec, Pi.neg_apply]
      exact e
    · have e0 : ∀ j, (-matrixTensorOperator ((eps ℂ j)ᵀ ⊗ₖ (1 : Matrix δ δ ℂ)) 1 (fun q => S.DL g.π1 (S.Y j) (u q)) +
          matrixTensorOperator ((eps ℂ j)ᵀ ⊗ₖ w.dW (S.Y j)) 1 u) = matrixTensorOperator (-((eps ℂ j)ᵀ ⊗ₖ (1 : Matrix δ δ ℂ))) 1 (fun q => S.DL g.π1 (S.Y j) (u q)) +
          matrixTensorOperator ((eps ℂ j)ᵀ ⊗ₖ w.dW (S.Y j)) 1 u := fun j => by rw [neg_tenC_eq_tenC_neg]
      simp only [e0]
      refine weak_cl w hEP hf.2 hfix hX (fun i => -((eps ℂ i)ᵀ ⊗ₖ (1 : Matrix δ δ ℂ))) (fun i => (eps ℂ i)ᵀ ⊗ₖ w.dW (S.Y i)) ?_ hu
      funext x p
      have e := congrFun (congrFun hd1 x) p
      simp only [dExt, Finset.sum_apply, Pi.add_apply] at e
      simp only [Matrix.conjTranspose_neg, neg_neg, Matrix.conjTranspose_kronecker, eps_T, Matrix.conjTranspose_one, w.herm]
      exact e
  have hyp : ∀ p, i y p = prj g (Xc p) := fun p => congrFun hy p
  have hdeg : HasFormDegree k (h₀ y) := fun x p hp => by
    have e : Xc p = 0 := hX.zero_of fun x => hdg x p hp
    have e2 : i y p = 0 := by rw [hyp, e, map_zero]
    have r : Repr g (i y p) fun _ => 0 := ⟨0, by rw [e2, map_zero], fun _ => rfl⟩
    exact congrFun (LocallySymmetricDeRham.ArchimedeanCentralAction.reprUniq (hrep.rep y p) r) x
  have hiso : IsIsotypicVector L M y := fun u => hH.inj (by
    funext p
    rw [map_smul, Pi.smul_apply, hH.eqv, hyp, lev_eq hf.1.lev hX u p])
  have hsq' : SqI g (h₀ y) := memLp_pi_iff.2 fun p => by
    obtain ⟨φ, -, b⟩ := hrep.rep y p
    have e : (fun x => h₀ y (g.e x) p) = φ.1 := funext fun x => (b x).symm
    rw [e]
    exact φ.2.2.2.1
  have hall : ∀ (s : MonoidAlgebra ℂ Gf) p, i (M.π.asAlgebraHom s y) p = prj g (l2HeckeAlgebraHom s (Xc p)) := fun s p => by
    induction s using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single s a =>
      rw [Representation.asAlgebraHom_single, hl0_single]
      simp only [LinearMap.smul_apply, map_smul, Pi.smul_apply]
      rw [hH.eqv, hyp, cuspProjection_rightTranslateL2]
  refine ⟨y, hiso, hdeg, hsq', fun p φ hφ => ?_, fun x => hH.inj ?_⟩
  · have e := perp_eq hX (hyp p) (hrep.rep y p) hφ
    have i1 : Integrable (fun x => ψ (g.e x) p * conj (φ x)) (g.μ.restrict g.D) := by
      obtain ⟨f, -, b⟩ := hX p
      refine (f.2.2.2.1.integrable_mul hφ.2.2.1.star).congr (.of_forall fun x => ?_)
      simp only [Pi.star_apply, Pi.mul_apply, b]
      rfl
    have i2 : Integrable (fun x => h₀ y (g.e x) p * conj (φ x)) (g.μ.restrict g.D) := by
      obtain ⟨f, -, b⟩ := hrep.rep y p
      refine (f.2.2.2.1.integrable_mul hφ.2.2.1.star).congr (.of_forall fun x => ?_)
      simp only [Pi.star_apply, Pi.mul_apply, b]
      rfl
    have e2 : ∀ x, (ψ - h₀ y) (g.e x) p * conj (φ x) = ψ (g.e x) p * conj (φ x) - h₀ y (g.e x) p * conj (φ x) := fun x => by
      simp [sub_mul]
    simp only [e2]
    rw [integral_sub i1 i2, e, sub_self]
  · funext p
    have e1 := Cl_hkL0_heck hX (t x)
    rw [hek x] at e1
    have e2 : l2HeckeAlgebraHom (t x) (Xc p) = θ x • Xc p := congrFun (CuspidalProjectionClass.IsSquareIntegrableClass.uniq e1 (Cl_smul hX (θ x))) p
    rw [hall, e2, map_smul, map_smul, Pi.smul_apply, hyp]
end CuspidalPartProof
end AutomorphicCohomology
end
end
section
namespace AutomorphicCohomology
theorem harmonicProjection_holds : HarmonicProjection₂ := HarmonicProjection.harmonicProjection_of_regularity RegularityProof.pReg_holds CuspidalPartProof.cuspidalPartHarmonic_holds
end AutomorphicCohomology
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker InnerProductSpace Pointwise
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
open SymplecticTransfer hiding dg LocalDataObligation eps
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
open LocallySymmetricDeRham.CodifferentialOrthogonal LocallySymmetricDeRham.CasimirKillsHarmonicCochain AutomorphicCohomology.ConvolutionKernelAdjoint AutomorphicCohomology.ClassInnerProductCutoff AutomorphicCohomology.KernelOperatorOnForms AutomorphicCohomology.KernelRepresentative
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AutomorphicCohomology
namespace RegularClassVectors
section A
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {g : Glob G Gf}
  (w : S.CoefficientSystem δ)
variable (S g) in
def RegularClass (X : Finset ι × δ → QuotientL2Space g) (c : Frm G Gf ι δ) (Y : Finset ι × δ → QuotientL2Space g) (f : Frm G Gf ι δ) : Prop :=
  ∃ K, IsSmoothCompactKernel S K ∧ Y = KernelCochainOperator g K X ∧ f = cvK g.μG K c
variable {X Y : Finset ι × δ → QuotientL2Space g} {c f : Frm G Gf ι δ}
theorem RegularClass.cls (h : RegularClass S g X c Y f) (hX : IsFunctionClass g X c) : IsFunctionClass g Y f := by
  obtain ⟨K, hk, rfl, rfl⟩ := h
  exact isFunctionClass_kernelCochainOperator hk.cont hk.cs hX
theorem RegularClass.sm (h : RegularClass S g X c Y f) (p) : Y p ∈ SmoothVectorEstimates.SmoothVectors₄ S (piL g) := by
  obtain ⟨K, hk, rfl, rfl⟩ := h
  exact TK_mem_Sm hk X p
theorem RegularClass.der (h : RegularClass S g X c Y f) (hc : ∀ y, Continuous fun x => c (x, y)) (Z : S.g) :
    RegularClass S g X c (fun p => S.DL (piL g) Z (Y p)) (rightDerivative S Z f) := by
  obtain ⟨K, hk, rfl, rfl⟩ := h
  refine ⟨fun p q z => -dL S.toLG Z (K p q) z, ⟨fun p q => ((hk.sm p q).dL Z).comp contDiff_id.neg,
    fun p q => (hasCompactSupport_leftDeriv₂ (hk.cs p q) Z).neg⟩, funext fun p => ?_, funext fun x => funext fun p => ?_⟩
  · simp only [KernelCochainOperator]
    rw [lieDerivative_finset_sum (s := Finset.univ) (S := S) (g := g) (v := fun q => smoothingOp g (K p q) (X q)) (fun q => smoothingOp_mem_smoothVectors (hk.sm p q) (hk.cs p q) (X q))]
    simp only [deriv_smoothingOp (hk.sm _ _) (hk.cs _ _)]
  · rw [rightDerivative_kernelConvolution (g := g) hk hc]
    simp only [cvK, neg_mul, integral_neg]
theorem cls_inj {J : Type} [Fintype J] [DecidableEq J] {Y : J → QuotientL2Space g} {c c' : G × Gf → J → ℂ} (h : IsFunctionClass g Y c) (h' : IsFunctionClass g Y c') :
    c = c' := SquareIntegrableClasses.IsFormClass.inj g (ClsF.toJ h) (ClsF.toJ h')
theorem cls_uniq {J : Type} [Fintype J] [DecidableEq J] {Y Y' : J → QuotientL2Space g} {c : G × Gf → J → ℂ} (h : IsFunctionClass g Y c) (h' : IsFunctionClass g Y' c) :
    Y = Y' := CuspidalProjectionClass.IsSquareIntegrableClass.uniq h h'
theorem cls_comb {J T T' : Type} [Fintype J] [DecidableEq J] [Fintype T] [Fintype T'] {Y : T → J → QuotientL2Space g} {c : T → G × Gf → J → ℂ}
    {Y' : T' → J → QuotientL2Space g} {c' : T' → G × Gf → J → ℂ} (h : ∀ t, IsFunctionClass g (Y t) (c t)) (h' : ∀ t, IsFunctionClass g (Y' t) (c' t)) :
    IsFunctionClass g (fun p => ∑ t, Y t p - ∑ t, Y' t p) (fun x p => ∑ t, c t x p - ∑ t, c' t x p) := by
  choose φ a b using h
  choose φ' a' b' using h'
  intro p
  refine ⟨∑ t, φ t p - ∑ t, φ' t p, ?_, fun x => ?_⟩
  · simp only [map_sub, map_sum, a, a']
  · simp only [Submodule.coe_sub, Submodule.coe_sum, Pi.sub_apply, Finset.sum_apply, b, b']
theorem cls_smul {J : Type} [Fintype J] [DecidableEq J] {Y : J → QuotientL2Space g} {c : G × Gf → J → ℂ} (h : IsFunctionClass g Y c) (s : ℂ) :
    IsFunctionClass g (fun p => s • Y p) (fun x p => s * c x p) := fun p => by
  obtain ⟨φ, a, b⟩ := h p
  exact ⟨s • φ, by rw [map_smul, a], fun x => by simp [b]⟩
theorem co_cls (hk : ∀ k ∈ S.K, ∀ x : G × Gf, (complexify₂ (Lam (S.adp k)) ⊗ₖ w.W k) *ᵥ c (x.1 * k, x.2) = c x) (hX : IsFunctionClass g X c) :
    X ∈ w.RelativeLieCochains (piL g) := (mem_Co' w).2 fun k hK => by
  have hX' : CuspidalProjectionClass.IsSquareIntegrableClass g X c := hX
  have h1 := (hX'.rt (g.j1 k)).mat (complexify₂ (Lam (S.adp k)) ⊗ₖ w.W k)
  have e : (fun x => (complexify₂ (Lam (S.adp k)) ⊗ₖ w.W k) *ᵥ c (x * g.e (g.j1 k))) = c := by
    funext x
    rw [show g.e (g.j1 k) = (k, 1) from g.e.apply_symm_apply _, ← hk k hK x]
    congr 2
    exact Prod.ext rfl (mul_one _)
  rw [e] at h1
  exact (hX'.uniq h1).symm
theorem firstOrderOperator_class_eq_zero {B₁ B₂ : ι → WeakHarmonicCasimirEigenspace.FormFibreMatrix ι δ} {D : Module.End ℂ (Finset ι × δ → SmoothVectorEstimates.SmoothVectors₄ S (piL g))} (hD : IsFirstOrderOperator w B₁ B₂ D)
    {K : Finset ι × δ → Finset ι × δ → G → ℂ} (hk : IsSmoothCompactKernel S K) (hT : KernelCochainOperator g K X = X)
    (cR : IsFunctionClass g X c) (cc : ∀ y, Continuous fun x => c (x, y)) (e : cvK g.μG K c = c) (h0 : FirstOrderFormOperator (S := S) B₁ B₂ c = 0) :
    D (xa hk X) = 0 := by
  have hk' := Kr_dK hk B₁ B₂
  have cl := isFunctionClass_kernelCochainOperator hk'.cont hk'.cs cR
  rw [← firstOrderFormOperator_kernelConvolution hk B₁ B₂ cc, e, ← Dv_TK_eq_TK_dK hk B₁ B₂, hT, h0] at cl
  have hv : FirstOrderCochainOperator S B₁ B₂ X = 0 := cls_uniq cl CuspidalProjectionClass.IsSquareIntegrableClass.zero
  refine SmoothVectorEstimates.val_inj ?_
  rw [hD.val, val_xa, hT, hv, map_zero]
theorem exists_x {L : ArithmeticGroupCohomology.Level ℂ Gf} (hf : Form w (latticeImage g) L c) (cc : Continuous c) (h1 : dExt w c = 0) (h2 : dCod w c = 0)
    (hsq : SqI g c) (hΦ : ∃ Φ, EulerPoincareKernel S g.μG Φ ∧ formSmoothing w g.μG Φ c = c) :
    ∃ x : Finset ι × δ → SmoothVectorEstimates.SmoothVectors₄ S (piL g), x ∈ SmoothVectorEstimates.SmoothInvariantCochains (piL g) w ∧ SmoothVectorEstimates.dd (piL g) w x = 0 ∧ SmoothVectorEstimates.ds (piL g) w x = 0 ∧
      IsFunctionClass g (SmoothVectorEstimates.val x) c ∧ RegularClass S g (SmoothVectorEstimates.val x) c (SmoothVectorEstimates.val x) c := by
  obtain ⟨Φ, hΦ, hfix⟩ := hΦ
  obtain ⟨X, hX'⟩ := CuspidalProjectionClass.exists_cl (g := g) (J := Finset ι × δ) cc hf.1.inv hsq
  have hX : IsFunctionClass g X c := hX'
  have cy : ∀ y, Continuous fun x => c (x, y) := fun y => (hf.2 y).cont
  have hk := Kr_cK_of_eulerPoincareKernel (g := g) w hΦ
  have e₀ : cvK g.μG (CoefficientReproducingKernel.cK w Φ) c = c := by rw [← smoo_eq_cvK_cK w hΦ cy]; exact hfix
  have hT : KernelCochainOperator g (CoefficientReproducingKernel.cK w Φ) X = X := by
    have cl := isFunctionClass_kernelCochainOperator hk.cont hk.cs hX
    rw [e₀] at cl
    exact cls_uniq cl hX
  have vx : SmoothVectorEstimates.val (xa hk X) = X := by rw [val_xa, hT]
  refine ⟨xa hk X, ?_, firstOrderOperator_class_eq_zero w (Pr_eps_kronecker_dd w) hk hT hX cy e₀ ((Df_E w c).trans h1),
    firstOrderOperator_class_eq_zero w (Pr_eps_transpose_kronecker_ds w) hk hT hX cy e₀ ((Df_C w c).trans h2), ?_, ?_⟩
  · show SmoothVectorEstimates.val (xa hk X) ∈ w.RelativeLieCochains (piL g)
    rw [vx]
    exact co_cls w hf.1.eqK hX
  · rw [vx]; exact hX
  · rw [vx]; exact ⟨_, hk, hT.symm, e₀.symm⟩
theorem second {T T' : Type} [Fintype T] [Fintype T'] (Z : T → S.g) (Z' : T' → S.g) (s : ℂ) (hX : IsFunctionClass g X c) (hR : RegularClass S g X c X c)
    (cy : ∀ y, Continuous fun x => c (x, y))
    (h : ∀ p, ∑ t, S.DL (piL g) (Z t) (S.DL (piL g) (Z t) (X p)) - ∑ t, S.DL (piL g) (Z' t) (S.DL (piL g) (Z' t) (X p)) = s • X p)
    (x p) : ∑ t, rightDerivative S (Z t) (rightDerivative S (Z t) c) x p - ∑ t, rightDerivative S (Z' t) (rightDerivative S (Z' t) c) x p = s * c x p := by
  have h1 := cls_comb (fun t => ((hR.der cy (Z t)).der cy (Z t)).cls hX) (fun t => ((hR.der cy (Z' t)).der cy (Z' t)).cls hX)
  simp only [h] at h1
  exact congrFun (congrFun (cls_inj h1 (cls_smul hX s)) x) p
end A
end RegularClassVectors
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
namespace AutomorphicCohomology
namespace CasimirOnForms
open RegularClassVectors ConvolutionKernelAdjoint LocallySymmetricDeRham.CasimirKillsHarmonicCochain
variable {N : ℕ} {I Gf : Type} [Fintype I] [LinearOrder I] [MeasurableSpace (I → GL (Fin N) ℂ)] [LG (I → GL (Fin N) ℂ)]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {δ : I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
  (w : ∀ i, (complexGLSymmetricSpace N).CoefficientSystem (δ i)) {g : Glob (I → GL (Fin N) ℂ) Gf}
abbrev wP : (symP N I).CoefficientSystem (∀ i, δ i) := Sym.CoefficientSystem.pi (fun _ => complexGLSymmetricSpace N) (-1) (Or.inr rfl) (generalLinearSymmetricSpace_sign N I) w
theorem casimir_eigenvalue_at_place {x : Finset (Σₗ _ : I, Sy.ιP N) × (∀ i, δ i) → SmoothVectorEstimates.SmoothVectors₄ (symP N I) (piL g)} (hx : x ∈ SmoothVectorEstimates.SmoothInvariantCochains (piL g) (wP w))
    (d0 : SmoothVectorEstimates.dd (piL g) (wP w) x = 0) (s0 : SmoothVectorEstimates.ds (piL g) (wP w) x = 0) (i : I) (q) :
    ∑ a, (symP N I).DL (piL g) ((symP N I).Y (toLex ⟨i, a⟩)) ((symP N I).DL (piL g) ((symP N I).Y (toLex ⟨i, a⟩)) (x q).1) -
    ∑ b, (symP N I).DL (piL g) ((symP N I).X ⟨i, b⟩) ((symP N I).DL (piL g) ((symP N I).X ⟨i, b⟩) (x q).1) =
      ((w i).cas : ℂ) • (x q).1 := by
  have h := LaplacianCasimirEntries.casimir_entry_of_harmonic hx d0 s0 i q
  rw [SmoothVectorEstimates.Cas_coe] at h
  simp only [Sym.pi_lieDerivative_noncompactBasis, Sym.pi_lieDerivative_compactBasis]
  exact h
theorem casimir_eigenvalue_form {L : ArithmeticGroupCohomology.Level ℂ Gf} {c : Frm (I → GL (Fin N) ℂ) Gf (Σₗ _ : I, Sy.ιP N) (∀ i, δ i)} (hf : Form (wP w) (latticeImage g) L c)
    (cc : Continuous c) (h1 : dExt (wP w) c = 0) (h2 : dCod (wP w) c = 0) (hsq : SqI g c)
    (hΦ : ∃ Φ, EulerPoincareKernel (symP N I) g.μG Φ ∧ formSmoothing (wP w) g.μG Φ c = c) (i : I) (y p) :
    ∑ a, rightDerivative (symP N I) ((symP N I).Y (toLex ⟨i, a⟩)) (rightDerivative (symP N I) ((symP N I).Y (toLex ⟨i, a⟩)) c) y p -
    ∑ b, rightDerivative (symP N I) ((symP N I).X ⟨i, b⟩) (rightDerivative (symP N I) ((symP N I).X ⟨i, b⟩) c) y p = ((w i).cas : ℂ) * c y p := by
  obtain ⟨x, hx, d0, s0, hX, hR⟩ := exists_x (wP w) hf cc h1 h2 hsq hΦ
  exact second (S := symP N I) (fun a => (symP N I).Y (toLex ⟨i, a⟩)) (fun b => (symP N I).X ⟨i, b⟩) _ hX hR
    (fun y => (hf.2 y).cont) (casimir_eigenvalue_at_place w hx d0 s0 i) y p
end CasimirOnForms
end AutomorphicCohomology
end
end
