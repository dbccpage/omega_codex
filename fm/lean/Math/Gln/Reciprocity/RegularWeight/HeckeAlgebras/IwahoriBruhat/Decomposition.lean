import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriBruhat.Idealizer
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.RefinedPointTransport
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.WeylInvariantProducts
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.RayRelation
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.InertHeckeOperators
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.ParahoricOrders
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
section

open scoped Classical WithZero
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace IwahoriBruhatFiniteness
open EichlerShimuraIwahori.IwahoriHeckeStatements EichlerShimuraIwahori.DiagonalConjugationEntries DoubleCosetElementConvolution LocalDataIwahori OrbitElementInduction DoubleCosetIndicator DoubleCosetConvolution MonomialMatrixDichotomy QuadraticRelationInverse
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] (v : Pl L) (N : ℕ)

theorem doubleCoset_finite_iwahori_local : HasFiniteDoubleCosets (AutomorphicRepresentationsGL.Iw v N) := fun g => UnitaryBaseChange.InertHeckeOperators.doubleCoset_cosets_finite SimpleTraceFormula.Iw.I_open SimpleTraceFormula.Iw.I_cpt g

theorem iwahori_doubleCoset_finite₂ : HasFiniteDoubleCosets (iwahoriSubgroup (ld v) N) := by rw [iwahoriSubgroup_eq]; exact doubleCoset_finite_iwahori_local v N

theorem lam_eq' (j : ℕ) : uniformizerCocharacter (ld v) N j = UnitaryTraceFormula.tk v N j := by
  ext a b
  simp [uniformizerCocharacter, diagonalUnitGL, UnitaryTraceFormula.tk, SymplecticTransfer.tμ, SymplecticTransfer.dg, Matrix.diagonal_apply, ld]

variable {v N}

theorem mono_of (n' : GL (Fin N) (Fv L v)) (h : TameTaylorWilesSystems.ParahoricHeckeTheory.IsMonomialMatrix₃ n') : ∃ π d, n' = permutationElementGL N π * diagonalUnitGL N d := by
  obtain ⟨π, hπ⟩ := h
  have hne : ∀ j, (n' : Matrix (Fin N) (Fin N) (Fv L v)) (π j) j ≠ 0 := fun j h0 => by
    have e := congrArg (fun M : Matrix (Fin N) (Fin N) (Fv L v) => M j j) n'.inv_mul
    simp only [Matrix.one_apply_eq] at e
    rw [Matrix.mul_apply, Finset.sum_eq_single (π j) (fun c _ hc => by rw [hπ c j hc, mul_zero])
      (fun h' => absurd (Finset.mem_univ _) h'), h0, mul_zero] at e
    exact zero_ne_one e
  refine ⟨π, fun j => Units.mk0 _ (hne j), Units.ext (Matrix.ext fun a b => ?_)⟩
  rw [Units.val_mul, permMatrixGL_mul_apply, diagonalUnitGL_val, Matrix.diagonal_apply]
  by_cases hab : π⁻¹ a = b
  · subst hab; simp
  · rw [if_neg hab]
    exact hπ a b fun e => hab (by rw [e]; simp)

theorem bruhatI (g : GL (Fin N) (Fv L v)) : ∃ u ∈ iwahoriSubgroup (ld v) N, ∃ π d, ∃ w ∈ iwahoriSubgroup (ld v) N,
    g = u * (permutationElementGL N π * diagonalUnitGL N d) * w := by
  obtain ⟨u, hu, n', hn, w, hw, e⟩ := TameTaylorWilesSystems.ParahoricHeckeTheory.bruhat (w := (Valued.v : Valuation (Fv L v) ℤᵐ⁰)) g
  have key : ∀ x ∈ TameTaylorWilesSystems.ParahoricHeckeTheory.ParahoricUnitGroup (Valued.v : Valuation (Fv L v) ℤᵐ⁰) (fun i : Fin N => i.val), x ∈ iwahoriSubgroup (ld v) N :=
    fun x hx => by
      rw [iwahoriSubgroup_eq]; apply TameTaylorWilesSystems.A2.iwahoriSubgroup_le_iwahoriSubgroup; rw [TameTaylorWilesSystems.IwahoriSubgroup₃, TameTaylorWilesSystems.ParahoricHeckeTheory.par_eq]; exact hx
  obtain ⟨π, d, rfl⟩ := mono_of n' hn
  exact ⟨u, key u hu, π, d, w, key w hw, e⟩

theorem fin_mem {k : GL (Fin N) (Fv L v)} (hk : k ∈ integralGL₂ (ld v) N) :
    RationalDoubleCosetSum (AutomorphicRepresentationsGL.Iw v N) k ∈ HeckeFiniteGenerationBernstein.finPart L v N := by
  rw [kmax_eq_integralGL] at hk
  exact ⟨doubleCosetSum_mem_hecke (doubleCoset_finite_iwahori_local v N) k, fun g hg => supp_K (doubleCoset_finite_iwahori_local v N) SimpleTraceFormula.Iw.I_le hk hg⟩

end IwahoriBruhatFiniteness
end Classicality

open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace PermutationMaximalCompact
open EichlerShimuraIwahori.IwahoriHeckeStatements EichlerShimuraIwahori.DiagonalConjugationEntries EichlerShimuraIwahori.ElementaryUnipotentIwahori EichlerShimuraIwahori.SimpleReflectionDoubleCoset DoubleCosetElementConvolution LocalDataIwahori OrbitElementInduction DoubleCosetIndicator DoubleCosetConvolution MonomialMatrixDichotomy MonomialConjugationNormalizer IwahoriHeckeGeneratorSums QuadraticRelationInverse
  IwahoriBruhatFiniteness
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] {v : Pl L} {N : ℕ}

theorem q_ne : (Ideal.absNorm v.asIdeal : ℚ) ≠ 0 := by
  obtain ⟨r, ⟨hr, -⟩, -⟩ := (ld v).rep_uniq 0 (ld v).O.zero_mem
  rw [← q_eq]
  refine Nat.cast_ne_zero.2 ?_
  rw [← (ld v).rep_card]
  exact Finset.card_ne_zero.2 ⟨r, hr⟩

theorem permMatrix_mem_kmax {m : ℕ} {K : Type} [Field K] (Ld : DiscretelyValuedFieldData K) (σ : Equiv.Perm (Fin m)) : permutationElementGL (K := K) m σ ∈ integralGL₂ Ld m := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · rw [MonomialMatrixDichotomy.permMatrixGL_val_apply]; split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  · rw [permMatrixGL_inv, MonomialMatrixDichotomy.permMatrixGL_val_apply]; split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _

variable (a : (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).Act (MvPolynomial (Fin N ⊕ Fin N) ℚ)) (hA : SphericalHeckeProperties.ThetaUnitRelations L v N a)
  {S : Subalgebra ℚ (MonoidAlgebra ℚ (GL (Fin N) (Fv L v)))} (hX : ∀ s, a.op (MvPolynomial.X s) ∈ S)
include hA hX

theorem memModIdeal_lambda_and_leftInverse {j : ℕ} (hj : j ≤ N) : Gd (AutomorphicRepresentationsGL.Iw v N) S (RationalDoubleCosetSum (AutomorphicRepresentationsGL.Iw v N) (uniformizerCocharacter (ld v) N j)) ∧
    ∃ E, Gd (AutomorphicRepresentationsGL.Iw v N) S E ∧ E ∈ (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).hecke ∧
      E * RationalDoubleCosetSum (AutomorphicRepresentationsGL.Iw v N) (uniformizerCocharacter (ld v) N j) - 1 ∈ (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).ideal := by
  rw [lam_eq']
  refine doubleCosetSum_exists_leftInverse_mod_ideal a hX (pow_ne_zero _ q_ne) (hA.2 j hj)
    (Q := ∏ b : Fin N, if b.val < j then (MvPolynomial.X (Sum.inr b) : MvPolynomial (Fin N ⊕ Fin N) ℚ) else 1) ?_
  rw [← Finset.prod_mul_distrib]
  refine op_prod_sub_one_mem_ideal a _ _ fun b _ => ?_
  split_ifs
  · rw [mul_comm]; exact hA.1 b
  · rw [mul_one]; exact op_one_sub_one_mem_ideal a

end PermutationMaximalCompact
end Classicality

open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace IwahoriHeckeGeneration
open EichlerShimuraIwahori.IwahoriHeckeStatements EichlerShimuraIwahori.DiagonalConjugationEntries EichlerShimuraIwahori.ElementaryUnipotentIwahori EichlerShimuraIwahori.SimpleReflectionDoubleCoset DoubleCosetElementConvolution LocalDataIwahori OrbitElementInduction DoubleCosetIndicator DoubleCosetConvolution MonomialMatrixDichotomy MonomialConjugationNormalizer IwahoriHeckeGeneratorSums DiagonalDecomposition
  QuadraticRelationInverse IwahoriBruhatFiniteness PermutationMaximalCompact
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] {v : Pl L} {N : ℕ}

theorem hc_A (hR : IwahoriHeckeKernelRelations) : ∀ f g : GL (Fin N) (Fv L v) → ℚ, GoodK (AutomorphicRepresentationsGL.Iw v N) f → GoodK (AutomorphicRepresentationsGL.Iw v N) g →
    GoodK (AutomorphicRepresentationsGL.Iw v N) (cosetKernelConvolution₂ (AutomorphicRepresentationsGL.Iw v N) f g) := by
  have h := (hR (Fv L v) (ld v) N ℚ).1
  rw [iwahoriSubgroup_eq] at h; exact h

variable {S : Subalgebra ℚ (MonoidAlgebra ℚ (GL (Fin N) (Fv L v)))}

theorem memModIdeal_doubleCosetSum_one : Gd (AutomorphicRepresentationsGL.Iw v N) S (RationalDoubleCosetSum (AutomorphicRepresentationsGL.Iw v N) 1) :=
  memModIdeal_congr (memModIdeal_of_mem S.one_mem) (by rw [doubleCosetSum_eq_cosetSumElement]; exact cosetSumElement_indicator_one (doubleCoset_finite_iwahori_local v N))

theorem simpleReflection_exists_rightInverse_mod_ideal (hR : IwahoriHeckeKernelRelations) (hF : ∀ t ∈ HeckeFiniteGenerationBernstein.finPart L v N, t ∈ S) {i : ℕ} (hi : i + 1 < N) :
    Gd (AutomorphicRepresentationsGL.Iw v N) S (RationalDoubleCosetSum (AutomorphicRepresentationsGL.Iw v N) (simpleReflectionGL N i)) ∧ ∃ E, Gd (AutomorphicRepresentationsGL.Iw v N) S E ∧ E ∈ (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).hecke ∧
      RationalDoubleCosetSum (AutomorphicRepresentationsGL.Iw v N) (simpleReflectionGL N i) * E - 1 ∈ (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).ideal := by
  have hk : simpleReflectionGL (K := Fv L v) N i ∈ integralGL₂ (ld v) N := ⟨s_int hi, by rw [s_inv hi]; exact s_int hi⟩
  have hs1 : Gd (AutomorphicRepresentationsGL.Iw v N) S (RationalDoubleCosetSum (AutomorphicRepresentationsGL.Iw v N) (simpleReflectionGL N i)) := memModIdeal_of_mem (hF _ (fin_mem hk))
  have hr := ((hR (Fv L v) (ld v) N ℚ).2.2.2 i hi).1
  rw [iwahoriSubgroup_eq] at hr
  exact ⟨hs1, quad_inv (doubleCoset_finite_iwahori_local v N) (by rw [q_eq]; exact q_ne) hr hs1⟩

variable {n : ℕ} (a : (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v (n + 1))).Act (MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℚ))
  (hA : SphericalHeckeProperties.ThetaUnitRelations L v (n + 1) a) {S : Subalgebra ℚ (MonoidAlgebra ℚ (GL (Fin (n + 1)) (Fv L v)))}
  (hX : ∀ s, a.op (MvPolynomial.X s) ∈ S) (hF : ∀ t ∈ HeckeFiniteGenerationBernstein.finPart L v (n + 1), t ∈ S) (hR : IwahoriHeckeKernelRelations)
include hA hX hF hR

theorem memModIdeal_doubleCosetSum_tau_inv : Gd (AutomorphicRepresentationsGL.Iw v (n + 1)) S (RationalDoubleCosetSum (AutomorphicRepresentationsGL.Iw v (n + 1)) (tau (ld v) n)⁻¹) := by
  obtain ⟨-, E, hE, hEm, hEh⟩ := memModIdeal_lambda_and_leftInverse a hA hX (j := 1) (by omega)
  refine st_inv (doubleCoset_finite_iwahori_local v (n + 1)) (hc_A hR) (k := permutationElementGL (n + 1) (rho n)⁻¹) (fun x hx => ?_)
    (memModIdeal_of_mem (hF _ (fin_mem (permMatrix_mem_kmax _ _)))) hE hEm (by rw [← lam_one]; exact hEh)
  have := tau_nrm (ld v) (n := n) (g := x) (by rw [iwahoriSubgroup_eq]; exact hx)
  rwa [iwahoriSubgroup_eq] at this

theorem memModIdeal_doubleCosetSum_tau : Gd (AutomorphicRepresentationsGL.Iw v (n + 1)) S (RationalDoubleCosetSum (AutomorphicRepresentationsGL.Iw v (n + 1)) (tau (ld v) n)) := by
  set Z := uniformizerCocharacter (ld v) (n + 1) (n + 1) with hZ
  have descentField1 : ∀ y, Z * y = y * Z := fun y => by rw [hZ, lam_top]; exact cen _ y
  obtain ⟨-, E, hE, hEm, hEh⟩ := memModIdeal_lambda_and_leftInverse a hA hX (j := n) (by omega)
  have h2 := st_inv (doubleCoset_finite_iwahori_local v (n + 1)) (hc_A hR) (k := permutationElementGL (n + 1) (rho n)) (ρ := Z * (tau (ld v) n)⁻¹)
    (fun x hx => ?_) (memModIdeal_of_mem (hF _ (fin_mem (permMatrix_mem_kmax _ _)))) hE hEm (by rw [← lam_n]; exact hEh)
  · have h3 := st_rho (doubleCoset_finite_iwahori_local v (n + 1)) (hc_A hR) (x := (Z * (tau (ld v) n)⁻¹)⁻¹) (ρ := Z)
      (fun x hx => by
        rw [show Z⁻¹ * x * Z = x by rw [mul_assoc, ← descentField1 x]; group]; exact hx) h2
      (memModIdeal_lambda_and_leftInverse a hA hX (j := n + 1) le_rfl).1
    rwa [show (Z * (tau (ld v) n)⁻¹)⁻¹ * Z = tau (ld v) n by group] at h3
  · have := tau_nrm' (ld v) (n := n) (g := x) (by rw [iwahoriSubgroup_eq]; exact hx)
    rw [iwahoriSubgroup_eq] at this
    rwa [show Z * (tau (ld v) n)⁻¹ * x * (Z * (tau (ld v) n)⁻¹)⁻¹ = (tau (ld v) n)⁻¹ * x * tau (ld v) n by
      rw [show Z * (tau (ld v) n)⁻¹ * x * (Z * (tau (ld v) n)⁻¹)⁻¹ =
        Z * ((tau (ld v) n)⁻¹ * x * tau (ld v) n) * Z⁻¹ by group, descentField1]; group]

theorem memModIdeal_iwahori_doubleCosetSum (g : GL (Fin (n + 1)) (Fv L v)) : Gd (AutomorphicRepresentationsGL.Iw v (n + 1)) S (RationalDoubleCosetSum (AutomorphicRepresentationsGL.Iw v (n + 1)) g) := by
  have hm : ∀ π d, Gd (iwahoriSubgroup (ld v) (n + 1)) S (RationalDoubleCosetSum (iwahoriSubgroup (ld v) (n + 1)) (permutationElementGL (n + 1) π * diagonalUnitGL (n + 1) d)) :=
    memModIdeal_doubleCosetSum_monomial (iwahori_doubleCoset_finite₂ v (n + 1)) (by rw [iwahoriSubgroup_eq]; exact hc_A hR)
      (fun i hi => by rw [iwahoriSubgroup_eq]; exact simpleReflection_exists_rightInverse_mod_ideal hR hF hi)
      (by rw [iwahoriSubgroup_eq]; exact memModIdeal_doubleCosetSum_tau a hA hX hF hR) (by rw [iwahoriSubgroup_eq]; exact memModIdeal_doubleCosetSum_tau_inv a hA hX hF hR)
      (by rw [iwahoriSubgroup_eq]; exact memModIdeal_doubleCosetSum_one)
  obtain ⟨u, hu, π, d, w, hw, rfl⟩ := bruhatI g
  rw [iwahoriSubgroup_eq] at hu hw
  have := hm π d
  rw [iwahoriSubgroup_eq] at this
  rw [doubleCosetSum_mul_right _ hw, doubleCosetSum_mul_left _ hu]; exact this

end IwahoriHeckeGeneration
end Classicality
end
end
end
end
section

open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace HeckeFiniteGenerationBernstein
open EichlerShimuraIwahori.IwahoriHeckeStatements OrbitElementInduction DoubleCosetIndicator IwahoriHeckeGeneration IwahoriBruhatFiniteness

theorem iwahoriHeckeGenerationModIdeal_holds (hR : EichlerShimuraIwahori.IwahoriHeckeStatements.IwahoriHeckeKernelRelations) : IwahoriHeckeGenerationModIdeal := by
  intro L _ v N a hA y hy
  let S := Algebra.adjoin ℚ (Set.range (fun s => a.op (MvPolynomial.X s : MvPolynomial (Fin N ⊕ Fin N) ℚ)) ∪
    finPart L v N)
  have hX : ∀ s, a.op (MvPolynomial.X s) ∈ S := fun s => Algebra.subset_adjoin (Or.inl ⟨s, rfl⟩)
  have hF : ∀ t ∈ finPart L v N, t ∈ S := fun t ht => Algebra.subset_adjoin (Or.inr ht)
  have hD : ∀ g, Gd (AutomorphicRepresentationsGL.Iw v N) S (RationalDoubleCosetSum (AutomorphicRepresentationsGL.Iw v N) g) := by
    obtain _ | n := N
    · intro g
      have : g = 1 := Units.ext (Matrix.ext fun i => Fin.elim0 i)
      rw [this]; exact memModIdeal_doubleCosetSum_one
    · exact memModIdeal_iwahori_doubleCosetSum a hA hX hF hR
  exact memModIdeal_of_mem_hecke (doubleCoset_finite_iwahori_local v N) hD hy

end HeckeFiniteGenerationBernstein
end Classicality

end
end
