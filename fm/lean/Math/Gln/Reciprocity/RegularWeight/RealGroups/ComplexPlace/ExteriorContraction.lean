import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Functoriality.SmallRank.RealGroups.RelativeLieCohomology.FockSpaceCalculus
import Gln.Reciprocity.RegularWeight.AutomorphicForms.HarmonicForms.LevelsAndTwists
import Gln.Functoriality.SmallRank.TraceFormula.GeneralisedEigenfunctions.PointwiseOperators
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.AutomorphicFunctions
section
open scoped Matrix Topology Classical Kronecker
open Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.ExteriorContractionOperators
section alg
variable {ι : Type} [Fintype ι] [LinearOrder ι]
abbrev Mx (ι : Type) [Fintype ι] [LinearOrder ι] := Matrix (Finset ι) (Finset ι) ℝ
def ez (z : ι → ℝ) : Mx ι := ∑ i, z i • eps ℝ i
theorem ezT (z : ι → ℝ) : (ez z)ᵀ = ∑ i, z i • (eps ℝ i)ᵀ := by
  simp [ez, Matrix.transpose_sum, Matrix.transpose_smul]
theorem comm_of (a : Matrix ι ι ℝ) (z : ι → ℝ) (hz : a *ᵥ z = z) (e : ι → Mx ι) (L : Mx ι)
    (h : ∀ j, L * e j = (∑ i, a i j • e i) * L) : L * (∑ i, z i • e i) = (∑ i, z i • e i) * L := by
  have e1 : L * (∑ j, z j • e j) = (∑ i, (a *ᵥ z) i • e i) * L := by
    rw [Finset.mul_sum]
    simp only [Matrix.mul_smul, h, Finset.sum_mul, Matrix.smul_mul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
  rw [e1, hz]
theorem exteriorPower_commute_exteriorMul (a : Matrix ι ι ℝ) (z : ι → ℝ) (hz : a *ᵥ z = z) : Lam a * ez z = ez z * Lam a :=
  comm_of a z hz _ _ fun j => Lam_eps a j
theorem exteriorPower_commute_contraction (a : Matrix ι ι ℝ) (ha : aᵀ * a = 1) (z : ι → ℝ) (hz : a *ᵥ z = z) :
    Lam a * (ez z)ᵀ = (ez z)ᵀ * Lam a := by
  rw [ezT]
  exact comm_of a z hz _ _ fun j => LocallySymmetricDeRham.CliffordFockStar.exteriorMap_mul_contraction_of_orthogonal a ha j
theorem ez_clifford_relation (z : ι → ℝ) : ez z * (ez z)ᵀ + (ez z)ᵀ * ez z = (∑ i, z i ^ 2) • (1 : Mx ι) := by
  rw [ezT, ez, Finset.sum_mul, Finset.mul_sum, Finset.sum_smul]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  have e : ∀ j, (z j * z i) • (eps ℝ i * (eps ℝ j)ᵀ) + (z i * z j) • ((eps ℝ j)ᵀ * eps ℝ i) =
      (z i * z j) • (if i = j then (1 : Mx ι) else 0) := fun j => by
    rw [← eps_iota, smul_add, mul_comm (z j)]
  simp only [e]
  simp [sq]
theorem card_eq_succ_of_ez_ne_zero (z : ι → ℝ) (P Q : Finset ι) (h : ez z P Q ≠ 0) : P.card = Q.card + 1 := by
  by_contra hc
  apply h
  simp only [ez, Matrix.sum_apply, Matrix.smul_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : eps ℝ i P Q = 0 := by
    by_contra h'
    exact hc (eps_deg i P Q h')
  rw [this, smul_zero]
end alg
section coch
variable {J E : Type} [Fintype J] [AddCommGroup E] [Module ℂ E]
theorem tenC_tenC_eq_tenC_mul_comp (B B' : Matrix J J ℂ) (M M' : E →ₗ[ℂ] E) (c : J → E) :
    matrixTensorOperator B M (matrixTensorOperator B' M' c) = matrixTensorOperator (B * B') (M ∘ₗ M') c := by
  ext p
  simp only [matrixTensorOperator, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, Finset.smul_sum, smul_smul, Matrix.mul_apply,
    Finset.sum_smul, LinearMap.comp_apply]
  exact Finset.sum_comm
variable {G A ι κ δ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ}
def op (P : Mx ι) {F : Type} [AddCommGroup F] [Module ℂ F] : (Finset ι × δ → F) →ₗ[ℂ] (Finset ι × δ → F) :=
  matrixTensorOperator (LocallySymmetricDeRham.complexify₂ P ⊗ₖ (1 : Matrix δ δ ℂ)) 1
theorem complexify_mul (P Q : Mx ι) : LocallySymmetricDeRham.complexify₂ (P * Q) = LocallySymmetricDeRham.complexify₂ P * LocallySymmetricDeRham.complexify₂ Q := Matrix.map_mul (f := Complex.ofRealHom)
theorem op_Co (w : S.CoefficientSystem δ) (π : UnitaryContinuousRep G) (P : Mx ι) (hP : ∀ k ∈ S.K, Lam (S.adp k) * P = P * Lam (S.adp k))
    {c : Finset ι × δ → π.E} (hc : c ∈ w.RelativeLieCochains π) : op P c ∈ w.RelativeLieCochains π := by
  have mem : ∀ c : Finset ι × δ → π.E, c ∈ w.RelativeLieCochains π ↔ ∀ k ∈ S.K,
      matrixTensorOperator (LocallySymmetricDeRham.complexify₂ (Lam (S.adp k)) ⊗ₖ w.W k) (π.ρ k).toLinearEquiv.toLinearMap c = c := fun c => by
    simp [Sym.CoefficientSystem.RelativeLieCochains, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]
  rw [mem] at hc ⊢
  intro k hk
  have e := hc k hk
  have h1 : LocallySymmetricDeRham.complexify₂ (Lam (S.adp k)) * LocallySymmetricDeRham.complexify₂ P = LocallySymmetricDeRham.complexify₂ P * LocallySymmetricDeRham.complexify₂ (Lam (S.adp k)) := by
    rw [← complexify_mul, ← complexify_mul, hP k hk]
  show matrixTensorOperator _ _ (matrixTensorOperator _ _ c) = matrixTensorOperator _ _ c
  conv_rhs => rw [← e]
  rw [tenC_tenC_eq_tenC_mul_comp, tenC_tenC_eq_tenC_mul_comp, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h1, Matrix.mul_one, Matrix.one_mul]
  rfl
theorem op_op {F : Type} [AddCommGroup F] [Module ℂ F] (P Q : Mx ι) (c : Finset ι × δ → F) : op P (op Q c) = op (P * Q) c := by
  show matrixTensorOperator _ _ (matrixTensorOperator _ _ c) = matrixTensorOperator _ _ c
  rw [tenC_tenC_eq_tenC_mul_comp, ← Matrix.mul_kronecker_mul, ← complexify_mul, Matrix.mul_one]
  rfl
theorem op_add {F : Type} [AddCommGroup F] [Module ℂ F] (P Q : Mx ι) (c : Finset ι × δ → F) : op (P + Q) c = op P c + op Q c := by
  ext p
  have e : LocallySymmetricDeRham.complexify₂ (P + Q) = LocallySymmetricDeRham.complexify₂ P + LocallySymmetricDeRham.complexify₂ Q := Matrix.map_add _ (map_add Complex.ofRealHom) _ _
  simp only [op, matrixTensorOperator, LinearMap.coe_mk, AddHom.coe_mk, e, Matrix.add_kronecker, Matrix.add_apply, add_smul, Finset.sum_add_distrib, Pi.add_apply]
theorem op_scal {F : Type} [AddCommGroup F] [Module ℂ F] (s : ℝ) (c : Finset ι × δ → F) : op (s • (1 : Mx ι)) c = (s : ℂ) • c := by
  ext p
  have e : LocallySymmetricDeRham.complexify₂ (s • (1 : Mx ι)) ⊗ₖ (1 : Matrix δ δ ℂ) = (s : ℂ) • 1 := by
    ext a b
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> simp [h1, h2]
  simp only [op, matrixTensorOperator, LinearMap.coe_mk, AddHom.coe_mk, e, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Module.End.one_apply]
  simp [ite_smul, Pi.smul_apply]
theorem op_supp {F : Type} [AddCommGroup F] [Module ℂ F] (P : Mx ι) (c : Finset ι × δ → F) (p : Finset ι × δ)
    (h : ∀ q : Finset ι × δ, P p.1 q.1 ≠ 0 → c q = 0) : op P c p = 0 := by
  show ∑ q, _ • _ = 0
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases e : P p.1 q.1 = 0
  · have : (LocallySymmetricDeRham.complexify₂ P ⊗ₖ (1 : Matrix δ δ ℂ)) p q = 0 := by simp [Matrix.kroneckerMap_apply, e]
    rw [this, zero_smul]
  · simp [h q e]
theorem op_mem {F : Type} [AddCommGroup F] [Module ℂ F] (P : Mx ι) (c : Finset ι × δ → F) (Z : Submodule ℂ F) (h : ∀ p, c p ∈ Z)
    (p : Finset ι × δ) : op P c p ∈ Z :=
  Z.sum_mem fun q _ => Z.smul_mem _ (h q)
end coch
end AutomorphicCohomology.ExteriorContractionOperators
end
end
section
open scoped Matrix Topology Classical Kronecker
open Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open AutomorphicCohomology.ExteriorContractionOperators
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.CochainDegreeShift
section step
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} (w : S.CoefficientSystem δ)
  (g : Glob G Gf)
theorem step {M : AutomorphicComparison.Rp Gf} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} (h : Harm w g M i) (z : ι → ℝ) (hz0 : z ≠ 0)
    (hK : ∀ k ∈ S.K, S.adp k *ᵥ z = z) (Zs : Submodule ℂ g.π.E) (hZ : g.π.IrrSub Zs) (y : M.Y) (hy : y ≠ 0)
    (hyZ : ∀ p, i y p ∈ Zs) (k : ℕ) (hk : ∀ p, p.1.card ≠ k → i y p = 0) :
    ∃ y', y' ≠ 0 ∧ (∀ p, i y' p ∈ Zs) ∧
      ((∀ p, p.1.card ≠ k + 1 → i y' p = 0) ∨ (0 < k ∧ ∀ p, p.1.card ≠ k - 1 → i y' p = 0)) := by
  obtain ⟨hco, hsm⟩ := (h.range (i y)).1 ⟨y, rfl⟩
  have mk : ∀ P : Mx ι, (∀ k ∈ S.K, Lam (S.adp k) * P = P * Lam (S.adp k)) → ∃ y', i y' = op P (i y) ∧ ∀ p, i y' p ∈ Zs := fun P hP => by
    obtain ⟨y', e⟩ := (h.closed Zs hZ ⟨y, hy, hyZ⟩ (op P (i y)) (op_Co w g.π1 P hP hco)
      fun p => ⟨op_mem P _ Zs hyZ p, op_mem P _ _ (fun q => (hsm q).1) p⟩).1
    exact ⟨y', e, fun p => by rw [e]; exact op_mem P _ Zs hyZ p⟩
  obtain ⟨y₁, e₁, m₁⟩ := mk (ez z) fun k hk => exteriorPower_commute_exteriorMul _ z (hK k hk)
  obtain ⟨y₂, e₂, m₂⟩ := mk (ez z)ᵀ fun k hk => exteriorPower_commute_contraction _ (S.adjointP_orthogonal k hk) z (hK k hk)
  have s₁ : ∀ p, p.1.card ≠ k + 1 → op (ez z) (i y) p = 0 := fun p hp => op_supp _ _ _ fun q hq => hk q fun e => hp (by
    rw [card_eq_succ_of_ez_ne_zero z _ _ hq, e])
  have t₂ : ∀ (p : Finset ι × δ) (q : Finset ι × δ), (ez z)ᵀ p.1 q.1 ≠ 0 → q.1.card = p.1.card + 1 := fun p q hq => card_eq_succ_of_ez_ne_zero z _ _ hq
  have s₂ : ∀ p, p.1.card + 1 ≠ k → op (ez z)ᵀ (i y) p = 0 := fun p hp => op_supp _ _ _ fun q hq => hk q fun e => hp (by
    rw [← t₂ p q hq, e])
  have hc : i y ≠ 0 := fun e => hy (h.inj (e.trans (map_zero i).symm))
  have hn : (∑ j, z j ^ 2) ≠ 0 := fun e => hz0 (funext fun j => by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (z j))).1 e j (Finset.mem_univ j)
    simpa using this)
  by_cases h₁ : y₁ = 0
  · have o₁ : op (ez z) (i y) = 0 := by rw [← e₁, h₁, map_zero]
    have h₂ : y₂ ≠ 0 := fun h₂ => by
      have o₂ : op (ez z)ᵀ (i y) = 0 := by rw [← e₂, h₂, map_zero]
      have e := op_add (ez z * (ez z)ᵀ) ((ez z)ᵀ * ez z) (δ := δ) (i y)
      rw [ez_clifford_relation, op_scal, ← op_op, ← op_op, o₁, o₂, map_zero, map_zero, add_zero] at e
      exact hc ((smul_eq_zero.1 e).resolve_left (by exact_mod_cast hn))
    refine ⟨y₂, h₂, m₂, Or.inr ⟨?_, fun p hp => ?_⟩⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hp
      · refine absurd ?_ h₂
        apply h.inj
        rw [e₂, map_zero]
        ext1 p
        exact s₂ p (by omega)
      · exact hp
    · rw [e₂]
      refine s₂ p fun e => hp (by omega)
  · exact ⟨y₁, h₁, m₁, Or.inl fun p hp => by rw [e₁]; exact s₁ p hp⟩
end step
end AutomorphicCohomology.CochainDegreeShift
end
end
section
open scoped Matrix Matrix.Norms.Operator
open Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.CentralInvariantVector
theorem adjoint_fixes_identity_coords {N : ℕ} (k : GL (Fin N) ℂ) (i : Sy.ιP N) :
    ∑ j, Sy.adp k i j * Sy.ip (Sy.HermitianBasisMatrix₂ j) 1 = Sy.ip (Sy.HermitianBasisMatrix₂ i) 1 := by
  have e := Sy.sum_ip_smul_Yv_of_hermitian (n := N) (Z := 1) (by simp)
  have e' : (k.val * (∑ j, Sy.ip (Sy.HermitianBasisMatrix₂ j) 1 • Sy.HermitianBasisMatrix₂ j) * (k⁻¹).val) = 1 := by
    rw [e, Matrix.mul_one]
    exact congrArg Units.val (mul_inv_cancel k)
  conv_rhs => rw [← e']
  rw [Finset.mul_sum, Finset.sum_mul, Sy.realTraceInner_sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Sy.realTraceInner_smul_right, mul_comm]
  rfl
variable {I : Type} [Fintype I] [LinearOrder I]
def zv (N : ℕ) (I : Type) [Fintype I] [LinearOrder I] : (Σₗ _ : I, Sy.ιP N) → ℝ := fun x => Sy.ip (Sy.HermitianBasisMatrix₂ (ofLex x).2) 1
theorem adp_mulVec_zv {N : ℕ} (k : I → GL (Fin N) ℂ) : (symP N I).adp k *ᵥ zv N I = zv N I := by
  funext x
  obtain ⟨a, i⟩ := x
  have e : ((symP N I).adp k *ᵥ zv N I) ⟨a, i⟩ = ∑ b, ∑ j : Sy.ιP N, (blockDiagonal' fun b => Sy.adp (k b) : Matrix (Σ _ : I, Sy.ιP N) (Σ _ : I, Sy.ιP N) ℝ) ⟨a, i⟩ ⟨b, j⟩ * Sy.ip (Sy.HermitianBasisMatrix₂ j) 1 :=
    Fintype.sum_sigma _
  rw [e, Finset.sum_eq_single a]
  · show _ = Sy.ip (Sy.HermitianBasisMatrix₂ i) 1
    simpa [Matrix.blockDiagonal'_apply_eq] using adjoint_fixes_identity_coords (k a) i
  · intro b _ hb
    exact Finset.sum_eq_zero fun j _ => by rw [Matrix.blockDiagonal'_apply_ne _ _ _ hb.symm, zero_mul]
  · simp
theorem zv_ne_zero {N : ℕ} [Nonempty I] : zv (N + 1) I ≠ 0 := fun h => by
  obtain ⟨a⟩ := ‹Nonempty I›
  have e := Sy.sum_ip_smul_Yv_of_hermitian (n := N + 1) (Z := 1) (by simp)
  have z : ∀ j, Sy.ip (Sy.HermitianBasisMatrix₂ j) (1 : Sy.M (N + 1)) = 0 := fun j => congrFun h (toLex ⟨a, j⟩)
  simp only [z, zero_smul, Finset.sum_const_zero] at e
  exact zero_ne_one e
end AutomorphicCohomology.CentralInvariantVector
namespace AutomorphicCohomology.CochainDegreeShiftProof
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
theorem zStep_holds : AutomorphicCohomology.CentralDirectionStep.CentralDirectionWedgeContraction := by
  intro E _ _ n _ _ l u Zs Pi y k hc hy hyZ hk
  have : Nonempty (UnitaryTraceFormula.A0 E n).I := by
    obtain ⟨w⟩ : Nonempty (NumberField.InfinitePlace E) := inferInstance
    exact ⟨⟨w, NumberField.IsTotallyComplex.isComplex w⟩⟩
  exact AutomorphicCohomology.CochainDegreeShift.step _ _ u.harm (AutomorphicCohomology.CentralInvariantVector.zv (n + 1) (UnitaryTraceFormula.A0 E n).I) AutomorphicCohomology.CentralInvariantVector.zv_ne_zero
    (fun k _ => AutomorphicCohomology.CentralInvariantVector.adp_mulVec_zv k) Zs (u.comparisonCondition.irr Zs Pi hc).1 y hy hyZ k hk
end AutomorphicCohomology.CochainDegreeShiftProof
end
end
section
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev Repr)
open AutomorphicCohomology.CharacterTwistCohomology (twist twist_single twist_coeff twist_ideal)
open AutomorphicCohomology.GroupAlgebraIdealTwist AutomorphicCohomology.TwistCharacterVanishing AutomorphicCohomology.HeckeLevelKilling AutomorphicCohomology.TranslationOperatorMap AutomorphicCohomology.LocalComponentTwistIso
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.DegreeRangeArithmetic
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} [LG (GiN E n)] [LG (GfN E n)] {l : GeneralLinearWeight E (n + 1)}
theorem repr_uniq {G Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf]
    {g : Glob G Gf} {v v' : g.π.E} {f : G × Gf → ℂ} (h : Repr g v f) (h' : Repr g v' f) : v = v' := by
  obtain ⟨φ, rfl, e⟩ := h
  obtain ⟨φ', rfl, e'⟩ := h'
  have : φ = φ' := Subtype.ext (funext fun x => (e x).trans (e' x).symm)
  rw [this]
theorem q_arith (hq : 0 < cohomologyBottomDegree E (n + 1)) : 1 ≤ lz E (n + 1) := by
  unfold cohomologyBottomDegree at hq
  unfold lz
  have hc : 0 < Fintype.card (AutomorphicRepresentationsGL.CP E) := Nat.pos_of_ne_zero fun e => by simp [e] at hq
  have hn : 0 < n := Nat.pos_of_ne_zero fun e => by subst e; simp at hq
  have : 2 ≤ Fintype.card (AutomorphicRepresentationsGL.CP E) * (n + 1) := by nlinarith
  omega
theorem rng (u : GeneralLinearDatum l) {Zs : Submodule ℂ u.d.g.π.E} (hwt : ∀ y : u.M.Y, y ≠ 0 → (∀ p, u.i y p ∈ Zs) → ∀ p, u.i y p ≠ 0 →
      cohomologyBottomDegree E (n + 1) ≤ p.1.card ∧ p.1.card ≤ cohomologyBottomDegree E (n + 1) + lz E (n + 1) + 1) (y : u.M.Y) (q : ℕ) (y0 : y ≠ 0) (yZ : ∀ p, u.i y p ∈ Zs)
    (yq : ∀ p : Finset (ιN E n) × l.δN, p.1.card ≠ q → u.i y p = 0) : cohomologyBottomDegree E (n + 1) ≤ q ∧ q ≤ cohomologyBottomDegree E (n + 1) + lz E (n + 1) + 1 := by
  obtain ⟨p, hp⟩ : ∃ p, u.i y p ≠ 0 := by
    by_contra hh
    push Not at hh
    exact y0 (u.harm.inj (by rw [map_zero]; exact funext hh))
  have e2 : p.1.card = q := by
    by_contra hne
    exact hp (yq p hne)
  have := hwt y y0 yZ p hp
  rw [e2] at this
  exact this
theorem pick {Y : Type} (A B : ℕ) (hAB : 0 < A → 1 ≤ B) (P : Y → ℕ → Prop) (hR : ∀ y q, P y q → A ≤ q ∧ q ≤ A + B + 1)
    (hZ : ∀ y q, P y q → ∃ y', P y' (q + 1) ∨ (0 < q ∧ P y' (q - 1))) {y : Y} {q : ℕ} (h : P y q) :
    ∃ y' q', P y' q' ∧ ((q' = 0 ∧ A = 0) ∨ (A + 1 ≤ q' ∧ q' ≤ A + B)) := by
  obtain ⟨r1, r2⟩ := hR y q h
  by_cases m : A + 1 ≤ q ∧ q ≤ A + B
  · exact ⟨y, q, h, .inr m⟩
  by_cases z0 : q = 0 ∧ A = 0
  · exact ⟨y, q, h, .inl z0⟩
  obtain ⟨y', hd⟩ := hZ y q h
  rcases hd with hd | ⟨hq, hd⟩
  · obtain ⟨s1, s2⟩ := hR y' _ hd
    refine ⟨y', q + 1, hd, .inr ?_⟩
    have := hAB (by omega)
    omega
  · obtain ⟨s1, s2⟩ := hR y' _ hd
    by_cases l0 : 1 ≤ B
    · exact ⟨y', q - 1, hd, .inr (by omega)⟩
    · have z : A = 0 := by
        by_contra h
        exact l0 (hAB (Nat.pos_of_ne_zero h))
      exact ⟨y', q - 1, hd, .inl ⟨by omega, z⟩⟩
end AutomorphicCohomology.DegreeRangeArithmetic
end
end
section
open scoped Matrix ComplexConjugate Kronecker Matrix.Norms.Operator Classical
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.PolynomialEntryFamilies
open UnitaryBaseChange TwistedTraceFormula.S TwistedTraceFormula.S.PolynomialDegreeBounds
variable {T σ : Type} {c : T → σ → ℂ} {N : ℕ}
theorem exteriorPower_polynomial_degree {ι : Type} [Fintype ι] [LinearOrder ι] (A : T → Matrix ι ι ℝ)
    (h : ∀ i j, IsPolynomialOfDegreeLE c 2 fun t => ((A t i j : ℝ) : ℂ)) (S S' : Finset ι) :
    IsPolynomialOfDegreeLE c (Fintype.card ι * 2) fun t => (Lam (A t)).map Complex.ofReal S S' := by
  by_cases hc : S'.card = S.card
  · have h1 := IsPolynomialOfDegreeLE.det (c := c) (M := fun t => ((A t).submatrix (S.orderEmbOfFin rfl) (S'.orderEmbOfFin hc)).map
      Complex.ofRealHom) (e := 2) fun a b => h _ _
    refine (h1.mono ?_ |> fun ⟨P, a, b⟩ => ⟨P, a, fun t => ?_⟩)
    · simpa using Nat.mul_le_mul_right 2 (Finset.card_le_univ S)
    · rw [← b t]
      simp only [Matrix.map_apply, Lam, of_apply, dif_pos hc]
      exact Complex.ofRealHom.map_det _
  · refine ⟨0, by simp, fun t => ?_⟩
    simp [Matrix.map_apply, Lam, of_apply, dif_neg hc]
theorem polynomial_entries_conj {Z : T → TwistedTraceFormula.GC N} (h : IsLinearCompactParametrisation c Z) :
    IsLinearCompactParametrisation c fun t => Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (Z t) := by
  have hi : ∀ t a b, ((Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (Z t))⁻¹).val a b = conj (((Z t)⁻¹).val a b) :=
    fun t a b => by rw [← map_inv]; rfl
  refine ⟨fun t => ?_, fun a b => h.e2 a b, fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
  · have hm := h.mem t
    show _ ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N)
    have hm' : Z t ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N) := hm
    rw [AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact] at hm' ⊢
    set M := (Z t).val with hM
    show (M.map (starRingEnd ℂ))ᴴ * M.map (starRingEnd ℂ) = 1
    have e : (M.map (starRingEnd ℂ))ᴴ = Mᴴ.map (starRingEnd ℂ) := by
      ext a b; simp [Matrix.conjTranspose_apply]
    rw [e, ← Matrix.map_mul, hm', Matrix.map_one _ (map_zero _) (map_one _)]
  · simpa only [show ∀ t, conj ((Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (Z t)).val a b) = (Z t).val a b from
      fun t => Complex.conj_conj _] using h.e1 a b
  · simpa only [hi] using h.e4 a b
  · simpa only [hi, Complex.conj_conj] using h.e3 a b
theorem normDet {g : TwistedTraceFormula.GC N} (h : g ∈ (TwistedTraceFormula.SymmetricComplexGL N).K) : ‖g.val.det‖ = 1 := by
  have h' : g ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N) := h
  rw [AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact] at h'
  have e := congrArg Matrix.det h'
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at e
  have e2 := congrArg norm e
  rw [norm_mul, norm_star, norm_one] at e2
  nlinarith [norm_nonneg g.val.det, sq_nonneg (‖g.val.det‖ - 1), sq_nonneg (‖g.val.det‖ + 1)]
end AutomorphicCohomology.PolynomialEntryFamilies
end
end
section
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator ComplexConjugate
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
namespace AutomorphicCohomology.CompactTranslatePolynomial
open TwistedTraceFormula.S.PolynomialDegreeBounds FormFunctionStatements PolynomialEntryFamilies
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} [LG (GiN E n)] [LG (GfN E n)] {l : GeneralLinearWeight E (n + 1)}
def yK (k : TwistedTraceFormula.S.CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1)) : GiN E n := fun i => kc k i
theorem inv_mem_symmetricSpace_compact (k : TwistedTraceFormula.S.CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1)) : (yK k)⁻¹ ∈ (SymmetricSpaceGL E n).K :=
  (Sym.pi_mem_K _ _ _ _).2 fun i => inv_mem (compactComponent_mem k i)
theorem adjoint_inv_polynomial_degree (p q : ιN E n) : IsPolynomialOfDegreeLE (cK E n) 2 fun k => (((SymmetricSpaceGL E n).adp (yK k)⁻¹ p q : ℝ) : ℂ) := by
  obtain ⟨i, a⟩ := p
  obtain ⟨j, b⟩ := q
  by_cases h : i = j
  · subst h
    have e : ∀ k : TwistedTraceFormula.S.CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1), (SymmetricSpaceGL E n).adp (yK k)⁻¹ ⟨i, a⟩ ⟨i, b⟩ = Sy.adp (kc k i)⁻¹ a b := fun k =>
      (show (SymmetricSpaceGL E n).adp (yK k)⁻¹ ⟨i, a⟩ ⟨i, b⟩ = Matrix.blockDiagonal' (fun i : (A0 E n).I => Sy.adp (kc k i)⁻¹) ⟨i, a⟩ ⟨i, b⟩ from rfl).trans
        (Matrix.blockDiagonal'_apply_eq _ _ _ _)
    simp only [e]
    exact PD_two_adp (cd i) a b
  · have e : ∀ k : TwistedTraceFormula.S.CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1), (SymmetricSpaceGL E n).adp (yK k)⁻¹ ⟨i, a⟩ ⟨j, b⟩ = 0 := fun k =>
      (show (SymmetricSpaceGL E n).adp (yK k)⁻¹ ⟨i, a⟩ ⟨j, b⟩ = Matrix.blockDiagonal' (fun i : (A0 E n).I => Sy.adp (kc k i)⁻¹) ⟨i, a⟩ ⟨j, b⟩ from rfl).trans
        (Matrix.blockDiagonal'_apply_ne _ _ _ h)
    simp only [e]
    simpa using IsPolynomialOfDegreeLE.const (c := cK E n) 0 2
theorem coefficient_inv_polynomial_degree (l : GeneralLinearWeight E (n + 1)) (i : (A0 E n).I) : ∃ D : ℕ, ∀ P Q : l.f i, IsPolynomialOfDegreeLE (cK E n) D fun k =>
    (l.ξ i (kc k i)⁻¹ ⊗ₖ l.ξ' i (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (kc k i)⁻¹)) P Q := by
  obtain ⟨D, hD⟩ := exists_isPolynomialOfDegreeLE_highestWeight_entries (l.hw i)
  obtain ⟨D', hD'⟩ := exists_isPolynomialOfDegreeLE_highestWeight_entries (l.hw' i)
  exact ⟨D + D', fun P Q => (hD _ _ _ _ (cd i) P.1 Q.1).mul (hD' _ _ _ _ (polynomial_entries_conj (cd i)) P.2 Q.2)⟩
theorem wPd (u : GeneralLinearDatum l) : ∃ D : ℕ, ∀ p q : l.δN, IsPolynomialOfDegreeLE (cK E n) D fun k => u.w.W (yK k)⁻¹ p q := by
  choose Di hDi using fun i => coefficient_inv_polynomial_degree (n := n) l i
  refine ⟨∑ i, Di i, fun p q => ?_⟩
  refine IsPolynomialOfDegreeLE.prod (c := cK E n) Finset.univ (D := Di) (f := fun i k => (u.c i).W (kc k i)⁻¹ (p i) (q i)) fun i _ => ?_
  have e : ∀ k : TwistedTraceFormula.S.CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1), (u.c i).W (kc k i)⁻¹ (p i) (q i) =
      (l.ξ i (kc k i)⁻¹ ⊗ₖ l.ξ' i (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (kc k i)⁻¹)) (p i) (q i) := fun k => by
    rw [u.cW, normDet (inv_mem (compactComponent_mem k i))]
    simp
  simp only [e]
  exact hDi i _ _
def mK (u : GeneralLinearDatum l) (k : TwistedTraceFormula.S.CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1)) : Matrix (Finset (ιN E n) × l.δN) (Finset (ιN E n) × l.δN) ℂ :=
  (Lam ((SymmetricSpaceGL E n).adp (yK k)⁻¹)).map Complex.ofReal ⊗ₖ u.w.W (yK k)⁻¹
theorem mPd (u : GeneralLinearDatum l) : ∃ D : ℕ, ∀ P Q : Finset (ιN E n) × l.δN, IsPolynomialOfDegreeLE (cK E n) D fun k => mK u k P Q := by
  obtain ⟨D, hD⟩ := wPd u
  exact ⟨_, fun P Q => (exteriorPower_polynomial_degree (fun k => (SymmetricSpaceGL E n).adp (yK k)⁻¹) adjoint_inv_polynomial_degree P.1 Q.1).mul (hD P.2 Q.2)⟩
theorem transl (u : GeneralLinearDatum l) {L : Level ℂ (GfN E n)} {ψ} (h : IsEquivariantForm u.w u.Γ L ψ) (x : GiN E n × GfN E n)
    (k : TwistedTraceFormula.S.CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1)) : ψ (x.1 * yK k, x.2) = mK u k *ᵥ ψ x := by
  have e := h.eqK _ (inv_mem_symmetricSpace_compact k) (x.1 * yK k, x.2)
  simp only [mul_inv_cancel_right, Prod.mk.eta] at e
  exact e.symm
theorem eMul (u : GeneralLinearDatum l) (a : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) (k : TwistedTraceFormula.S.CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1)) :
    u.d.g.e (a * k.1) = ((u.d.g.e a).1 * yK k, (u.d.g.e a).2) := by
  have h := j1_univ u.d k
  have e : yS Finset.univ k = yK k := funext fun i => by simp [yS, yK]
  rw [e] at h
  have e2 : u.d.g.e (u.d.g.j1 (yK k)) = (yK k, 1) := u.d.g.e.apply_symm_apply _
  rw [← h, map_mul, e2]
  exact Prod.ext rfl (mul_one _)
end AutomorphicCohomology.CompactTranslatePolynomial
namespace AutomorphicCohomology
open TwistedTraceFormula.S.PolynomialDegreeBounds FormFunctionStatements PolynomialEntryFamilies CompactTranslatePolynomial
theorem zKt_holds : ZKt := by
  intro E _ _ n _ _ l u
  obtain ⟨D, hD⟩ := mPd u
  refine ⟨D, fun L ψ h p => ?_⟩
  have hP : TwistedTraceFormula.S.KTd D (FormEntryFunction u ψ p) := fun a => by
    have h1 : IsPolynomialOfDegreeLE (cK E n) D fun k => ∑ q, mK u k p q * ψ (u.d.g.e a) q :=
      IsPolynomialOfDegreeLE.sum _ fun q _ => (hD p q).mul (IsPolynomialOfDegreeLE.const (ψ (u.d.g.e a) q) 0)
    obtain ⟨P, p1, p2⟩ := h1
    refine ⟨P, p1, fun k hk => ?_⟩
    refine Eq.trans ?_ (p2 ⟨k, hk⟩)
    show ψ (u.d.g.e (a * k)) p = _
    rw [eMul u a ⟨k, hk⟩, transl u h]
    rfl
  refine ⟨hP, ?_⟩
  obtain ⟨s, e, -, h2⟩ := TwistedTraceFormula.S.CasimirFiniteness.exists_finset_kType_interpolation E (n + 1) D
  have hf : Set.Finite ((fun x : TwistedTraceFormula.S.CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1) => SymplecticTransfer.rt x.1 (FormEntryFunction u ψ p)) '' (s : Set (TwistedTraceFormula.S.CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1)))) :=
    s.finite_toSet.image _
  have := FiniteDimensional.span_of_finite ℂ hf
  unfold AutomorphicRepresentationsGL.IsRightTranslationFinite
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun x : TwistedTraceFormula.S.CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1) => SymplecticTransfer.rt x.1 (FormEntryFunction u ψ p)) '' (s : Set (TwistedTraceFormula.S.CasimirFiniteness.ArchimedeanMaximalCompact₃ E (n + 1))))) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  have e1 : SymplecticTransfer.rt k (FormEntryFunction u ψ p) = ∑ x ∈ s, e x ⟨k, hk⟩ • SymplecticTransfer.rt x.1 (FormEntryFunction u ψ p) := by
    funext a
    have t := h2 (FormEntryFunction u ψ p) hP a ⟨k, hk⟩
    simpa [SymplecticTransfer.rt, Finset.sum_apply] using t
  show SymplecticTransfer.rt k (FormEntryFunction u ψ p) ∈ _
  rw [e1]
  exact Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev Repr)
open AutomorphicCohomology.CharacterTwistCohomology (twist twist_single twist_coeff twist_ideal)
open AutomorphicCohomology.GroupAlgebraIdealTwist AutomorphicCohomology.TwistCharacterVanishing AutomorphicCohomology.HeckeLevelKilling AutomorphicCohomology.TranslationOperatorMap AutomorphicCohomology.LocalComponentTwistIso AutomorphicCohomology.DegreeRangeArithmetic
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.PureEigenvector
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
theorem fin_alg {T : Type} [CommRing T] [Algebra ℂ T] (X C D : ℕ → Type) [∀ j, AddCommGroup (X j)] [∀ j, Module T (X j)]
    [∀ j, AddCommGroup (C j)] [∀ j, Module T (C j)] [∀ j, AddCommGroup (D j)] [∀ j, Module T (D j)] (A B q : ℕ) (Q : T → ℂ → Prop)
    (c : X q) (hc : c ≠ 0) (hE : ∀ t s, Q t s → t • c = algebraMap ℂ T s • c) (tr : ∀ j, Nonempty (C j ≃ₗ[T] D j))
    (e0 : Nonempty (X 0 ≃ₗ[T] C 0)) (e1 : ∀ k, Nonempty (X (k + 1) ≃ₗ[T] C (k + 1) × C k))
    (hq : (q = 0 ∧ A = 0) ∨ (A + 1 ≤ q ∧ q ≤ A + B)) :
    ∃ (k : ℕ) (x : D k), A ≤ k ∧ k ≤ A + B ∧ x ≠ 0 ∧ ∀ t s, Q t s → t • x = algebraMap ℂ T s • x := by
  rcases hq with ⟨rfl, hA⟩ | ⟨g1, g2⟩
  · obtain ⟨f⟩ := e0
    obtain ⟨f'⟩ := tr 0
    refine ⟨0, f' (f c), by omega, by omega, fun e => hc (by simpa using e), fun t s hs => ?_⟩
    rw [← map_smul, ← map_smul, hE t s hs, map_smul, map_smul]
  · obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    obtain ⟨f⟩ := e1 k
    obtain ⟨f1⟩ := tr (k + 1)
    obtain ⟨f2⟩ := tr k
    have hs : ∀ t s, Q t s → t • f c = algebraMap ℂ T s • f c := fun t s h => by
      rw [← map_smul, hE t s h, map_smul]
    by_cases hne : (f c).1 = 0
    · have h2 : (f c).2 ≠ 0 := fun e2 => hc (by
        have : f c = 0 := Prod.ext hne e2
        simpa using this)
      refine ⟨k, f2 (f c).2, by omega, by omega, fun e => h2 (by simpa using e), fun t s h => ?_⟩
      rw [← map_smul, ← map_smul]
      exact congrArg f2 (congrArg Prod.snd (hs t s h))
    · refine ⟨k + 1, f1 (f c).1, by omega, by omega, fun e => hne (by simpa using e), fun t s h => ?_⟩
      rw [← map_smul, ← map_smul]
      exact congrArg f1 (congrArg Prod.fst (hs t s h))
theorem pure_vec {G Gf ι δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [Group Gf] [TopologicalSpace Gf]
    [MeasurableSpace Gf] [LG Gf] {g : Glob G Gf} {Y : Type} [AddCommGroup Y] [Module ℂ Y] (i : Y →ₗ[ℂ] (Finset ι × δ → g.π.E))
    (h : Y →ₗ[ℂ] (G × Gf → Finset ι × δ → ℂ)) (hinj : Function.Injective h) (hrep : ∀ y p, Repr g (i y p) fun x => h y x p)
    (hpure : ∀ y k, ∃ y', ∀ x p, h y' x p = if p.1.card = k then h y x p else 0) (Zs : Submodule ℂ g.π.E) {y₀ : Y} (y₀0 : y₀ ≠ 0)
    (hZ₀ : ∀ p, i y₀ p ∈ Zs) : ∃ (y₁ : Y) (q₁ : ℕ), y₁ ≠ 0 ∧ (∀ p, i y₁ p ∈ Zs) ∧ ∀ p : Finset ι × δ, p.1.card ≠ q₁ → i y₁ p = 0 := by
  obtain ⟨z, p, hzp⟩ : ∃ z p, h y₀ z p ≠ 0 := by
    by_contra hh
    apply y₀0
    apply hinj
    rw [map_zero]
    funext z p
    by_contra hne
    exact hh ⟨z, p, hne⟩
  obtain ⟨y₁, ent⟩ := hpure y₀ p.1.card
  refine ⟨y₁, p.1.card, ?_, fun p' => ?_, fun p' hp' => ?_⟩
  · rintro rfl
    have := ent z p
    rw [if_pos rfl, map_zero] at this
    exact hzp this.symm
  · by_cases hq : p'.1.card = p.1.card
    · have e3 : (fun z => h y₁ z p') = fun z => h y₀ z p' := funext fun z => by rw [ent, if_pos hq]
      have r1 := hrep y₁ p'
      rw [e3] at r1
      rw [repr_uniq r1 (hrep y₀ p')]
      exact hZ₀ p'
    · rw [repr_zero (hrep y₁ p') fun z => by rw [ent, if_neg hq]]
      exact zero_mem _
  · exact repr_zero (hrep y₁ p') fun z => by rw [ent, if_neg hp']
theorem good_vec {Y K V : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V] (i : Y →ₗ[ℂ] (K → V))
    (hinj : Function.Injective i) (c : K → ℕ) (Zs : Submodule ℂ V) (A B : ℕ) (hAB : 0 < A → 1 ≤ B)
    (hWt : ∀ y, y ≠ 0 → (∀ p, i y p ∈ Zs) → ∀ p, i y p ≠ 0 → A ≤ c p ∧ c p ≤ A + B + 1)
    (hZ : ∀ y (k : ℕ), y ≠ 0 → (∀ p, i y p ∈ Zs) → (∀ p, c p ≠ k → i y p = 0) → ∃ y', y' ≠ 0 ∧ (∀ p, i y' p ∈ Zs) ∧
      ((∀ p, c p ≠ k + 1 → i y' p = 0) ∨ (0 < k ∧ ∀ p, c p ≠ k - 1 → i y' p = 0)))
    {y₁ : Y} {q₁ : ℕ} (y₁0 : y₁ ≠ 0) (y₁Z : ∀ p, i y₁ p ∈ Zs) (y₁q : ∀ p, c p ≠ q₁ → i y₁ p = 0) :
    ∃ (y' : Y) (q : ℕ), (y' ≠ 0 ∧ (∀ p, i y' p ∈ Zs) ∧ ∀ p, c p ≠ q → i y' p = 0) ∧ ((q = 0 ∧ A = 0) ∨ (A + 1 ≤ q ∧ q ≤ A + B)) := by
  have hR : ∀ (y : Y) q, (y ≠ 0 ∧ (∀ p, i y p ∈ Zs) ∧ ∀ p, c p ≠ q → i y p = 0) → A ≤ q ∧ q ≤ A + B + 1 := by
    intro y q hy
    obtain ⟨y0, yZ, yq⟩ := hy
    obtain ⟨p, hp⟩ : ∃ p, i y p ≠ 0 := by
      by_contra hh
      apply y0
      apply hinj
      rw [map_zero]
      funext p
      by_contra hne
      exact hh ⟨p, hne⟩
    have e2 : c p = q := by
      by_contra hne
      exact hp (yq p hne)
    have := hWt y y0 yZ p hp
    rwa [e2] at this
  have hS : ∀ (y : Y) q, (y ≠ 0 ∧ (∀ p, i y p ∈ Zs) ∧ ∀ p, c p ≠ q → i y p = 0) →
      ∃ y' : Y, (y' ≠ 0 ∧ (∀ p, i y' p ∈ Zs) ∧ ∀ p, c p ≠ q + 1 → i y' p = 0) ∨
        (0 < q ∧ (y' ≠ 0 ∧ (∀ p, i y' p ∈ Zs) ∧ ∀ p, c p ≠ q - 1 → i y' p = 0)) := by
    intro y q hy
    obtain ⟨y0, yZ, yq⟩ := hy
    obtain ⟨y', a1, a2, a3⟩ := hZ y q y0 yZ yq
    rcases a3 with a3 | ⟨a3, a4⟩
    · exact ⟨y', .inl ⟨a1, a2, a3⟩⟩
    · exact ⟨y', .inr ⟨a3, a1, a2, a4⟩⟩
  exact pick A B hAB _ hR hS ⟨y₁0, y₁Z, y₁q⟩
end AutomorphicCohomology.PureEigenvector
end
end
section
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev Repr)
open AutomorphicCohomology.CharacterTwistCohomology (twist twist_single twist_coeff twist_ideal)
open AutomorphicCohomology.GroupAlgebraIdealTwist AutomorphicCohomology.TwistCharacterVanishing AutomorphicCohomology.HeckeLevelKilling AutomorphicCohomology.TranslationOperatorMap AutomorphicCohomology.LocalComponentTwistIso AutomorphicCohomology.DegreeRangeArithmetic
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.ClassEigenvalue
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
theorem cl_eig {T F X : Type} [CommRing T] [Algebra ℂ T] [AddCommGroup F] [Module ℂ F] [AddCommGroup X] [Module T X]
    (cl : F → X) (c : F) (H : F) (t : T) (s : ℂ) (hk : cl H = t • cl c)
    (lin : cl ((s - 1) • c + c) = algebraMap ℂ T (s - 1) • cl c + cl c) (e1 : H = s • c) :
    t • cl c = algebraMap ℂ T s • cl c := by
  rw [← hk, e1]
  have e4 : (s - 1) • c + c = s • c := by rw [sub_smul, one_smul, sub_add_cancel]
  rw [e4, map_sub, map_one, sub_smul, one_smul, sub_add_cancel] at lin
  exact lin
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} [LG (GiN E n)] [LG (GfN E n)] {l : GeneralLinearWeight E (n + 1)}
theorem eig_Y (u : GeneralLinearDatum l) {L : Level ℂ (GLa E (n + 1))} {S : Finset (Pl E)} (hLS : IsProductLevelGL L S) {T : Type} [CommRing T] [Algebra ℂ T]
    {a : L.Act T} {a' : (pulledBackGeneralLinearLevel L).Act T} {x : ℝ} (hc' : OperatorCoefficientsRelated (-x) a a') {Pi : Cusp E (Fin (n + 1))} (y : ∀ w, (Pi.loc w).Y)
    (eW : ∀ w, (Pi.loc w).Y ≃ₗ[ℂ] ((Pi.twAbs (x : ℂ)).loc w).Y)
    (eW1 : ∀ w r z, ((Pi.twAbs (x : ℂ)).loc w).π.asAlgebraHom r (eW w z) =
      eW w ((Pi.loc w).π.asAlgebraHom (twist ((nuH E (n + 1) x).comp (localToAdelicGL w)) r) z)) {Y : u.M.Y}
    (YE : ∀ t w r (s : ℂ), MonoidAlgebra.mapDomain (eN E n) t - MonoidAlgebra.mapDomain (localToAdelicGL w) r ∈ L.ideal →
      ((Pi.twAbs (x : ℂ)).loc w).π.asAlgebraHom r (eW w (y w)) = s • eW w (y w) → u.M.π.asAlgebraHom t Y = s • Y)
    (t : T) (w : Pl E) (r : MonoidAlgebra ℂ (GLv (Fin (n + 1)) w)) (s : ℂ) (hr : a.op t - MonoidAlgebra.mapDomain (localToAdelicGL w) r ∈ L.ideal)
    (hs : (Pi.loc w).π.asAlgebraHom r (y w) = s • y w) : u.M.π.asAlgebraHom (a'.op t) Y = s • Y := by
  refine YE (a'.op t) w (twist ((nuH E (n + 1) (-x)).comp (localToAdelicGL w)) r) s ?_ ?_
  · rw [map_op hc', ← twist_map, ← map_sub]
    exact twist_ideal L _ (nu_lev hLS _) hr
  · have hinv : (nuH E (n + 1) (-x)).comp (localToAdelicGL w) = ((nuH E (n + 1) x).comp (localToAdelicGL w))⁻¹ := by
      ext g
      rw [nu_neg]; rfl
    rw [eW1, hinv, AutomorphicCohomology.CharacterTwistCohomology.twist_inv, hs, map_smul]
end AutomorphicCohomology.ClassEigenvalue
end
end
section
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev Repr)
open AutomorphicCohomology.CharacterTwistCohomology (twist twist_single twist_coeff twist_ideal)
open AutomorphicCohomology.GroupAlgebraIdealTwist AutomorphicCohomology.TwistCharacterVanishing AutomorphicCohomology.HeckeLevelKilling AutomorphicCohomology.TranslationOperatorMap AutomorphicCohomology.LocalComponentTwistIso AutomorphicCohomology.DegreeRangeArithmetic
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.InteriorCohomologyReduction
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
set_option maxHeartbeats 1000000 in
theorem parabolicStepImplication_holds₂ : CohomologyStatementOfInputs := by
  intro hG E _ _ N wt V _ _ ρ L S T _ _ a hN hw hLS Pi y hW hy
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨hIn, hDeRh, hKM, hKP, hFin, hInjC, hCharacterProjectionTrace, hCoh, hZ, hNil, hTw, hRes, hSph, hHWD, hGN, hGraysonHeightProperties, hCusp, hCohN, hWig, hPsi, hPur, hLoc, hWtN,
    hArch, hVec, hCore, hD1, hD2, hEig, hDat⟩ := hG
  obtain ⟨hEP, hFl, hCalc, hFlow, hSmoo, hCut, hDec, hDual, hHR, hHo⟩ := id hIn
  obtain ⟨l, W, hU, hla, hWa, hWe, e, he⟩ := wt_red hHWD hw
  obtain ⟨groupStructure₂, lgf, hex⟩ := hGN E n
  obtain ⟨u⟩ := hex l hU
  obtain ⟨h, hH, -, -, -, hpure, hIso, hHk, -⟩ := hHR hEP hCalc hSmoo _ _ _ _ _ _ (SymmetricSpaceGL E n) u.w u.finiteAdelicGLGroupData u.d.g u.M u.i u.smoothSymmetricSpaceGL u.harm
  obtain ⟨oL, cL, kL, hL⟩ := comparison_identity hCoh hZ hTw hCohN u L S hLS
  obtain ⟨a', hc, hcoh⟩ := hL T a
  have hΔ : ∀ x, x ∈ u.Γ ↔ x ∈ u.Γ ∧ ∀ i, x.1 i ∈ standardParabolic ℂ (n + 1) ∅ := fun x => by simp [standardParabolic]
  obtain ⟨disc, e0', e1'⟩ := hcoh ∅ u.Γ W hWe hΔ
  obtain ⟨C, F, hCu⟩ := hCusp hGraysonHeightProperties hD1 hD2 E n u.d u.lie
  subst hla
  obtain ⟨Zs, y₀, hcor, y₀0, hZ₀⟩ := hArch hPur hLoc E n l u Pi hW
  have hz : ((l.ex : ℂ) / 2) = ((l.ex / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hz] at hcor
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = l.ex / 2 := ⟨_, rfl⟩
  rw [← hx] at hcor
  have hc' : OperatorCoefficientsRelated (-x) a a' := by
    have : -x = -l.ex / 2 := by rw [hx]; ring
    rw [this]; exact hc
  obtain ⟨y₁, q₁, y₁0, y₁Z, y₁q⟩ := AutomorphicCohomology.PureEigenvector.pure_vec u.i h hH.inj hH.rep (fun y k => by
    obtain ⟨y', e⟩ := hpure y k
    exact ⟨y', fun z p => by rw [e]; rfl⟩) Zs y₀0 hZ₀
  obtain ⟨y', q, ⟨y'0, y'Z, y'q⟩, hgood⟩ := AutomorphicCohomology.PureEigenvector.good_vec u.i u.harm.inj (fun p => p.1.card) Zs (cohomologyBottomDegree E (n + 1)) (lz E (n + 1))
    q_arith (fun y y0 yZ => (hWtN hPur hLoc E n l u Zs _ y hcor y0 yZ).2)
    (fun y k y0 yZ yq => AutomorphicCohomology.CochainDegreeShiftProof.zStep_holds E n l u Zs _ y k hcor y0 yZ yq) y₁0 y₁Z y₁q
  choose eW eW1 eW2 using fun w => tw_iso Pi w x
  obtain ⟨Y, Y0, YZ, YI, Yq, YE⟩ := (hVec E n l u L S hLS).2 Zs _ y' (fun w => eW w (y w)) hcor y'0 y'Z (fun w => ⟨fun e0 => (hy w).1 (by simpa using e0), fun g hg => by
    rw [eW2, nu_lev hLS x _ hg, (hy w).2 g hg, map_smul]; simp⟩)
  have YD : HasFormDegree q (h Y) := fun z p hp => by
    have r := hH.rep Y p
    rw [Yq q y'q p hp] at r
    exact repr_ev r z
  have hF : Form u.w u.Γ (pulledBackGeneralLinearLevel L) (h Y) := (hIso (pulledBackGeneralLinearLevel L) Y).1 YI
  have hd := (hH.cl Y).1
  obtain ⟨cl, hcl⟩ := hDeRh hFl hCalc _ _ _ _ _ _ (SymmetricSpaceGL E n) u.w u.finiteAdelicGLGroupData u.lie.star u.Γ T (pulledBackGeneralLinearLevel L) a' disc oL cL q
  have hx0 : cl (h Y) ≠ 0 := fun e0 => Y0 ((hInjC hIn _ _ _ _ _ _ (SymmetricSpaceGL E n) u.w u.finiteAdelicGLGroupData u.d.g u.M u.i u.smoothSymmetricSpaceGL u.harm h hH (pulledBackGeneralLinearLevel L) (KfN E n) n C hCu.dec oL kL Y YI).1
    ((hcl.ker _ hF YD hd).1 e0))
  have hE : ∀ t w r (s : ℂ), a.op t - MonoidAlgebra.mapDomain (localToAdelicGL w) r ∈ L.ideal → (Pi.loc w).π.asAlgebraHom r (y w) = s • y w →
      t • cl (h Y) = algebraMap ℂ T s • cl (h Y) := fun t w r s hr hs =>
    AutomorphicCohomology.ClassEigenvalue.cl_eig cl (h Y) _ t s (hcl.hk _ t hF YD hd) (hcl.lin (h Y) (h Y) (s - 1) hF YD hd hF YD hd)
      (by rw [← hHk, AutomorphicCohomology.ClassEigenvalue.eig_Y u hLS hc' y eW eW1 YE t w r s hr hs, map_smul])
  have tr : ∀ j, Nonempty (coefficientCohomology a (matRep (W.comp (standardParabolic E _ ∅).subtype)) ((rationalToAdelicGL₅ E _).comp (standardParabolic E _ ∅).subtype) j ≃ₗ[T]
      coefficientCohomology a ρ (rationalToAdelicGL₅ E (n + 1)) j) := fun j => by
    obtain ⟨f⟩ := coh_top hCoh a W j
    obtain ⟨f'⟩ := coh_tr hCoh a ρ (matRep W) (rationalToAdelicGL₅ E (n + 1)) e he j
    exact ⟨f.trans f'.symm⟩
  obtain ⟨k, X, k1, k2, X0, XE⟩ := AutomorphicCohomology.PureEigenvector.fin_alg (fun j => latticeCoefficientCohomology u.w u.Γ a' j)
    (fun j => coefficientCohomology a (matRep (W.comp (standardParabolic E _ ∅).subtype)) ((rationalToAdelicGL₅ E _).comp (standardParabolic E _ ∅).subtype) j)
    (fun j => coefficientCohomology a ρ (rationalToAdelicGL₅ E (n + 1)) j) (cohomologyBottomDegree E (n + 1)) (lz E (n + 1)) q
    (fun t s => ∃ w r, a.op t - MonoidAlgebra.mapDomain (localToAdelicGL w) r ∈ L.ideal ∧ (Pi.loc w).π.asAlgebraHom r (y w) = s • y w)
    (cl (h Y)) hx0 (fun t s hts => by
      obtain ⟨w, r, hr, hs⟩ := hts
      exact hE t w r s hr hs) tr e0' e1' hgood
  exact ⟨k, X, k1, k2, X0, fun t w r s hr hs => XE t s ⟨w, r, hr, hs⟩⟩
end AutomorphicCohomology.InteriorCohomologyReduction
end
end
section
namespace AutomorphicCohomology
theorem InteriorCohomologyAssembly.parabolicStepImplication_holds : CohomologyStatementOfInputs := InteriorCohomologyReduction.parabolicStepImplication_holds₂
end AutomorphicCohomology
end
