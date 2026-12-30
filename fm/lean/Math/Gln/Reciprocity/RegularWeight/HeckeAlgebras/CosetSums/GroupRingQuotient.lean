import Gln.Reciprocity.RegularWeight.PadicGroups.Parahorics.TaylorWilesParahoric
import Gln.Reciprocity.RegularWeight.Algebra.Patching.Ultrapatching
section
open scoped Classical
open ArithmeticGroupCohomology (Level dbl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace GroupRingQuotientModule
variable {R 𝒢 H : Type} [CommRing R] [Group 𝒢] [Group H]
abbrev LevelIdealSubmodule (R : Type) [CommRing R] (K : Subgroup 𝒢) : Submodule R (MonoidAlgebra R 𝒢) :=
  (Level.triv R K).ideal.restrictScalars R
abbrev GroupRingLevelQuotient (R : Type) [CommRing R] (K : Subgroup 𝒢) : Type := MonoidAlgebra R 𝒢 ⧸ LevelIdealSubmodule R K
def rq (K : Subgroup 𝒢) (g : 𝒢) : GroupRingLevelQuotient R K →ₗ[R] GroupRingLevelQuotient R K :=
  (LevelIdealSubmodule R K).mapQ (LevelIdealSubmodule R K) (LinearMap.mulLeft R (MonoidAlgebra.single g (1 : R)))
    fun y hy => Submodule.mem_comap.2 ((Submodule.restrictScalars_mem R _ _).2
      ((Level.triv R K).ideal.mul_mem_left _ ((Submodule.restrictScalars_mem R _ _).1 hy)))
theorem rq_mk_eq_mk_single_mul (K : Subgroup 𝒢) (g : 𝒢) (y : MonoidAlgebra R 𝒢) :
    rq K g (Submodule.Quotient.mk y) = Submodule.Quotient.mk (MonoidAlgebra.single g (1 : R) * y) := by
  rw [rq, Submodule.mapQ_apply, LinearMap.mulLeft_apply]
def levelQuotientRep₂ (K : Subgroup 𝒢) (j : H →* 𝒢) : Representation R H (GroupRingLevelQuotient R K) where
  toFun h := rq K (j h)
  map_one' := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun y => ?_)
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, Module.End.one_apply]
    rw [rq_mk_eq_mk_single_mul, map_one, ← MonoidAlgebra.one_def, one_mul]
  map_mul' a b := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun y => ?_)
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, Module.End.mul_apply]
    rw [rq_mk_eq_mk_single_mul, rq_mk_eq_mk_single_mul, rq_mk_eq_mk_single_mul, map_mul, ← mul_assoc, MonoidAlgebra.single_mul_single, one_mul]
theorem rho_mk (K : Subgroup 𝒢) (j : H →* 𝒢) (h : H) (y : MonoidAlgebra R 𝒢) :
    levelQuotientRep₂ K j h (Submodule.Quotient.mk y) = Submodule.Quotient.mk (MonoidAlgebra.single (j h) (1 : R) * y) :=
  rq_mk_eq_mk_single_mul K (j h) y
theorem hecke_of_fix (K : Subgroup 𝒢) (t : MonoidAlgebra R 𝒢) (h : ∀ k ∈ K, MonoidAlgebra.single k (1 : R) * t - t ∈ (Level.triv R K).ideal) :
    t ∈ (Level.triv R K).hecke := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have hχ : (((Level.triv R K).χ k : Rˣ) : R) = 1 := rfl
    have e : (MonoidAlgebra.single k.1 (1 : R) - MonoidAlgebra.single 1 ((Level.triv R K).χ k).val) * t =
        MonoidAlgebra.single k.1 (1 : R) * t - t := by
      rw [hχ, sub_mul, ← MonoidAlgebra.one_def, one_mul]
    rw [e]; exact h k.1 k.2
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hx
theorem fix_mem (K : Subgroup 𝒢) (KH : Subgroup H) (j : H →* 𝒢) (hs : ∀ k ∈ K, ∃ k' ∈ KH, j k' = k)
    (t : MonoidAlgebra R 𝒢) (hf : (Submodule.Quotient.mk t : GroupRingLevelQuotient R K) ∈ NormFunctor.fixedVectors₂ (levelQuotientRep₂ K j) KH) :
    t ∈ (Level.triv R K).hecke := by
  refine hecke_of_fix K t fun k hk => ?_
  obtain ⟨k', hk', rfl⟩ := hs k hk
  have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hf k') hk'
  rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero, rho_mk] at this
  exact (Submodule.Quotient.eq _).1 this
end GroupRingQuotientModule
end WeightedShifting
end
end
section
open scoped Classical
open ArithmeticGroupCohomology (Level dbl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace QuotientModuleHeckeSum
open GroupRingQuotientModule
variable {R 𝒢 H : Type} [CommRing R] [Group 𝒢] [Group H]
theorem heckeOperator_quotient_mk (K : Subgroup 𝒢) (KH : Subgroup H) (j : H →* 𝒢) (g : H) [Finite (KH ⧸ TameTaylorWilesSystems.cap KH KH g)]
    (y : MonoidAlgebra R 𝒢) :
    NormFunctor.hkG (levelQuotientRep₂ K j) KH KH g (Submodule.Quotient.mk y) = Submodule.Quotient.mk
      ((∑ᶠ c : KH ⧸ TameTaylorWilesSystems.cap KH KH g, MonoidAlgebra.single (j ((c.out : KH) * g)) (1 : R)) * y) := by
  have : Fintype (KH ⧸ TameTaylorWilesSystems.cap KH KH g) := Fintype.ofFinite _
  rw [NormFunctor.hkG, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_mul]
  exact (Finset.sum_congr rfl fun c _ => rho_mk K j _ y).trans (map_sum (Submodule.mkQ (LevelIdealSubmodule R K)) _ _).symm
theorem cap_mem (KH : Subgroup H) (g : H) (x : KH) : x ∈ TameTaylorWilesSystems.cap KH KH g ↔ g⁻¹ * x.1 * g ∈ KH := by
  simp only [TameTaylorWilesSystems.cap, Subgroup.mem_subgroupOf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨y, hy, e⟩
    have : g⁻¹ * x.1 * g = y := by rw [← e]; group
    rw [this]; exact hy
  · intro h
    exact ⟨_, h, by group⟩
theorem finsum_single_sub_doubleCoset_mem_ideal (K : Subgroup 𝒢) (KH : Subgroup H) (j : H →* 𝒢) (hK : ∀ h, j h ∈ K ↔ h ∈ KH)
    (hs : ∀ k ∈ K, ∃ k' ∈ KH, j k' = k) (g : H) [Finite (KH ⧸ TameTaylorWilesSystems.cap KH KH g)]
    (hf : (MulAction.orbit K ((j g : 𝒢) : 𝒢 ⧸ K)).Finite) :
    (∑ᶠ c : KH ⧸ TameTaylorWilesSystems.cap KH KH g, MonoidAlgebra.single (j ((c.out : KH) * g)) (1 : R)) -
      dbl R (MonoidHom.id 𝒢) K (j g) ∈ (Level.triv R K).ideal := by
  have : Fintype (KH ⧸ TameTaylorWilesSystems.cap KH KH g) := Fintype.ofFinite _
  let φ : KH ⧸ TameTaylorWilesSystems.cap KH KH g → 𝒢 ⧸ K := fun c => ((j ((c.out : KH) * g) : 𝒢) : 𝒢 ⧸ K)
  have inj : Function.Injective φ := by
    intro c c' e
    have e2 := QuotientGroup.eq.1 e
    rw [← map_inv, ← map_mul, hK] at e2
    rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c']
    refine QuotientGroup.eq.2 ((cap_mem KH g _).2 ?_)
    have : g⁻¹ * ((c.out)⁻¹ * c'.out : KH).1 * g = ((c.out : KH).1 * g)⁻¹ * ((c'.out : KH).1 * g) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
    rw [this]; exact e2
  have img : ∀ c, φ c ∈ MulAction.orbit K ((j g : 𝒢) : 𝒢 ⧸ K) := fun c =>
    ⟨⟨j (c.out : KH), (hK _).2 (c.out).2⟩, by
      show ((j (c.out : KH) : 𝒢) • ((j g : 𝒢) : 𝒢 ⧸ K)) = _
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, ← map_mul]⟩
  have surj : ∀ h ∈ MulAction.orbit K ((j g : 𝒢) : 𝒢 ⧸ K), ∃ c, φ c = h := by
    rintro _ ⟨k, rfl⟩
    obtain ⟨k', hk', hk'e⟩ := hs k.1 k.2
    refine ⟨((⟨k', hk'⟩ : KH) : KH ⧸ TameTaylorWilesSystems.cap KH KH g), ?_⟩
    obtain ⟨z, hze⟩ := QuotientGroup.mk_out_eq_mul (TameTaylorWilesSystems.cap KH KH g) (⟨k', hk'⟩ : KH)
    show ((j ((((⟨k', hk'⟩ : KH) : KH ⧸ TameTaylorWilesSystems.cap KH KH g).out : KH) * g) : 𝒢) : 𝒢 ⧸ K) = (k.1 : 𝒢) • ((j g : 𝒢) : 𝒢 ⧸ K)
    rw [hze, MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq, ← hk'e, ← map_mul, ← map_inv, ← map_mul, hK]
    have : ((⟨k', hk'⟩ * z.1 : KH).1 * g)⁻¹ * (k' * g) = (g⁻¹ * (z.1 : KH).1 * g)⁻¹ := by
      simp only [Subgroup.coe_mul]; group
    rw [this]; exact inv_mem ((cap_mem KH g z.1).1 z.2)
  rw [dbl, finsum_mem_eq_finite_toFinset_sum _ hf, finsum_eq_sum_of_fintype]
  have key : ∑ c : KH ⧸ TameTaylorWilesSystems.cap KH KH g, MonoidAlgebra.single (j ((c.out : KH) * g)) (1 : R) -
      ∑ c : KH ⧸ TameTaylorWilesSystems.cap KH KH g, MonoidAlgebra.single ((φ c).out) (1 : R) ∈ (Level.triv R K).ideal := by
    rw [← Finset.sum_sub_distrib]
    exact sum_mem fun c _ => ParahoricLeviProjection.single_sub_single_mem_ideal_of_inv_mul_mem K (QuotientGroup.eq.1 (QuotientGroup.out_eq' (φ c)))
  have e2 : ∑ c : KH ⧸ TameTaylorWilesSystems.cap KH KH g, MonoidAlgebra.single ((φ c).out) (1 : R) =
      ∑ h ∈ hf.toFinset, MonoidAlgebra.single ((MonoidHom.id 𝒢) h.out) (1 : R) :=
    Finset.sum_bij (fun c _ => φ c) (fun c _ => hf.mem_toFinset.2 (img c)) (fun c _ c' _ e => inj e)
      (fun h hh => by obtain ⟨c, hc⟩ := surj h (hf.mem_toFinset.1 hh); exact ⟨c, Finset.mem_univ _, hc⟩)
      (fun c _ => rfl)
  rw [← e2]; exact key
end QuotientModuleHeckeSum
end WeightedShifting
end
end
section
open scoped Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SiegelParabolicDecomposition
open ParahoricBlockLemmas OnePlusSmallMatrixUnit LowerBlockUnipotentMatrices UnitaryTraceFormula.ParabolicDescentClasses
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {m M : ℕ}

def HasIntegralEntries₅ {ι κ : Type} (X : Matrix ι κ (Fv F w)) : Prop := ∀ i j, Valued.v (X i j) ≤ 1
def EntriesValuationLtOne₂ {ι κ : Type} (X : Matrix ι κ (Fv F w)) : Prop := ∀ i j, Valued.v (X i j) < 1

theorem entriesValuationLtOne_add {ι κ : Type} {X Y : Matrix ι κ (Fv F w)} (hX : EntriesValuationLtOne₂ X) (hY : EntriesValuationLtOne₂ Y) : EntriesValuationLtOne₂ (X + Y) := fun i j =>
  (Valuation.map_add _ _ _).trans_lt (max_lt (hX i j) (hY i j))
theorem entriesValuationLtOne_neg {ι κ : Type} {X : Matrix ι κ (Fv F w)} (hX : EntriesValuationLtOne₂ X) : EntriesValuationLtOne₂ (-X) := fun i j => by
  rw [Matrix.neg_apply, Valuation.map_neg]; exact hX i j
theorem hasIntegralEntries_add {ι κ : Type} {X Y : Matrix ι κ (Fv F w)} (hX : HasIntegralEntries₅ X) (hY : HasIntegralEntries₅ Y) : HasIntegralEntries₅ (X + Y) := fun i j =>
  (Valuation.map_add _ _ _).trans (max_le (hX i j) (hY i j))
theorem hasIntegralEntries_neg {ι κ : Type} {X : Matrix ι κ (Fv F w)} (hX : HasIntegralEntries₅ X) : HasIntegralEntries₅ (-X) := fun i j => by
  rw [Matrix.neg_apply, Valuation.map_neg]; exact hX i j
theorem hasIntegralEntries_one : HasIntegralEntries₅ (1 : Matrix (Fin m) (Fin m) (Fv F w)) := fun i j => IntegralBlockConjugation.vOne i j
theorem hasIntegralEntries_zero {ι κ : Type} : HasIntegralEntries₅ (0 : Matrix ι κ (Fv F w)) := fun i j => by simp

theorem inv_int_r (t : GL (Fin m) (Fv F w)) (Y Z : Matrix (Fin m) (Fin m) (Fv F w)) (hY : HasIntegralEntries₅ Y) (hZ : EntriesValuationLtOne₂ Z)
    (h : t.val * Y = 1 + Z) : HasIntegralEntries₅ (t⁻¹).val := by
  obtain ⟨U, hU, hUv⟩ := one_add_mem_iwahoriPowerSubgroup 0 Z hZ
  have hUi := (valuation_entries_le_one_of_mem_integralGL (iwahoriPowerSubgroup_le₃ 0 hU)).2
  have e : (t⁻¹).val = Y * (U⁻¹).val := by
    calc (t⁻¹).val = (t⁻¹).val * (t.val * Y) * (U⁻¹).val := by
            rw [h, ← hUv, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = Y * (U⁻¹).val := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  rw [e]; exact mulInt _ _ hY hUi

theorem inv_int_l (t : GL (Fin m) (Fv F w)) (Y Z : Matrix (Fin m) (Fin m) (Fv F w)) (hY : HasIntegralEntries₅ Y) (hZ : EntriesValuationLtOne₂ Z)
    (h : Y * t.val = 1 + Z) : HasIntegralEntries₅ (t⁻¹).val := by
  obtain ⟨U, hU, hUv⟩ := one_add_mem_iwahoriPowerSubgroup 0 Z hZ
  have hUi := (valuation_entries_le_one_of_mem_integralGL (iwahoriPowerSubgroup_le₃ 0 hU)).2
  have e : (t⁻¹).val = (U⁻¹).val * Y := by
    calc (t⁻¹).val = (U⁻¹).val * (Y * t.val) * (t⁻¹).val := by
            rw [h, ← hUv, Units.inv_mul, Matrix.one_mul]
      _ = (U⁻¹).val * Y := by rw [Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [e]; exact mulInt _ _ hUi hY

abbrev b11 (g : Matrix (Fin (m + m)) (Fin (m + m)) (Fv F w)) : Matrix (Fin m) (Fin m) (Fv F w) :=
  g.submatrix (Fin.castAdd m) (Fin.castAdd m)
abbrev b12 (g : Matrix (Fin (m + m)) (Fin (m + m)) (Fv F w)) : Matrix (Fin m) (Fin m) (Fv F w) :=
  g.submatrix (Fin.castAdd m) (Fin.natAdd m)
abbrev b21 (g : Matrix (Fin (m + m)) (Fin (m + m)) (Fv F w)) : Matrix (Fin m) (Fin m) (Fv F w) :=
  g.submatrix (Fin.natAdd m) (Fin.castAdd m)
abbrev b22 (g : Matrix (Fin (m + m)) (Fin (m + m)) (Fv F w)) : Matrix (Fin m) (Fin m) (Fv F w) :=
  g.submatrix (Fin.natAdd m) (Fin.natAdd m)

theorem blockDiag_eq_blockUpper_zero (x y : GL (Fin m) (Fv F w)) : AutomorphicCohomology.blockDiagonalGL m m (x, y) = gB x y 0 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [AutomorphicCohomology.BlockMatrixDecomposition.blockDiagonalGL_val, val_blockTriangularGL]
  refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i <;> refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
  · rw [reindex_fromBlocks_castAdd_castAdd, blockTriangular_castAdd_castAdd₃]
  · rw [reindex_fromBlocks_castAdd_natAdd, blockTriangular_castAdd_natAdd]; try rfl
  · rw [reindex_fromBlocks_natAdd_castAdd, blockTriangular_natAdd_castAdd₂]; try rfl
  · rw [reindex_fromBlocks_natAdd_natAdd, blockTriangular_natAdd_natAdd₃]

theorem eq_blockUpper_of_lowerLeft_eq_zero (g : Matrix (Fin (m + m)) (Fin (m + m)) (Fv F w)) (h : b21 g = 0) : g = bm (b11 g) (b22 g) (b12 g) := by
  refine Matrix.ext fun i j => ?_
  refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i <;> refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
  · rw [blockTriangular_castAdd_castAdd₃]; rfl
  · rw [blockTriangular_castAdd_natAdd]; rfl
  · rw [blockTriangular_natAdd_castAdd₂]; exact congrFun (congrFun h i') j'
  · rw [blockTriangular_natAdd_natAdd₃]; rfl

theorem lowerLeft_eq_zero_of_parabolic (g : AutomorphicCohomology.parJ (Fv F w) (m + m) m) : b21 g.1.val = 0 := by
  refine Matrix.ext fun i j => g.2.1 ?_
  simp [not_le.2 j.isLt]

theorem par_dec (g : AutomorphicCohomology.parJ (Fv F w) (m + m) m) :
    ∃ (s t : GL (Fin m) (Fv F w)), s.val = b11 g.1.val ∧ t.val = b22 g.1.val ∧ g.1 = gB s t (b12 g.1.val) :=
  exists_blockTriangularGL_of_val_eq g.1 (eq_blockUpper_of_lowerLeft_eq_zero _ (lowerLeft_eq_zero_of_parabolic g))

end SiegelParabolicDecomposition
end WeightedShifting
end
end
section
open scoped Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ParabolicHeckeMonoid
open ParahoricBlockLemmas OnePlusSmallMatrixUnit LowerBlockUnipotentMatrices BlockTriangularMembership UnitaryTraceFormula.ParabolicDescentClasses SiegelParabolicDecomposition
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {m M : ℕ}

def MemParabolicHeckeMonoid (g : AutomorphicCohomology.parJ (Fv F w) (m + m) m) : Prop :=
  ∃ (s t : GL (Fin m) (Fv F w)) (X : Matrix (Fin m) (Fin m) (Fv F w)),
    g.1 = gB s t (X * t.val) ∧ HasIntegralEntries₅ s.val ∧ HasIntegralEntries₅ (t⁻¹).val ∧ HasIntegralEntries₅ X

theorem memParabolicHeckeMonoid_mul {g g' : AutomorphicCohomology.parJ (Fv F w) (m + m) m} (hg : MemParabolicHeckeMonoid g) (hg' : MemParabolicHeckeMonoid g') : MemParabolicHeckeMonoid (g * g') := by
  obtain ⟨s, t, X, e, hs, ht, hX⟩ := hg
  obtain ⟨s', t', X', e', hs', ht', hX'⟩ := hg'
  refine ⟨s * s', t * t', s.val * X' * (t⁻¹).val + X, ?_, ?_, ?_, ?_⟩
  · show g.1 * g'.1 = _
    rw [e, e', blockTriangularGL_mul]
    congr 1
    calc s.val * (X' * t'.val) + X * t.val * t'.val
        = s.val * X' * ((t⁻¹).val * t.val) * t'.val + X * t.val * t'.val := by
          rw [Units.inv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (s.val * X' * (t⁻¹).val + X) * (t * t').val := by
          rw [Units.val_mul, Matrix.add_mul]; simp only [Matrix.mul_assoc]
  · rw [Units.val_mul]; exact mulInt _ _ hs hs'
  · rw [mul_inv_rev, Units.val_mul]; exact mulInt _ _ ht' ht
  · exact hasIntegralEntries_add (mulInt _ _ (mulInt _ _ hs hX') ht) hX

theorem dl_of_mem_parahoric {K : Subgroup (GL (Fin (m + m)) (Fv F w))} (hK : ∀ g, g ∈ K ↔ InParQ w m M g)
    {k : AutomorphicCohomology.parJ (Fv F w) (m + m) m} (hk : k.1 ∈ K) : MemParabolicHeckeMonoid k := by
  obtain ⟨s, t, hs, ht, e⟩ := par_dec k
  have hI := valuation_entries_le_one_of_mem_integralGL ((hK _).1 hk).1
  have hti : HasIntegralEntries₅ (t⁻¹).val := fun i j => by
    have := hI.2 (Fin.natAdd m i) (Fin.natAdd m j)
    rwa [e, blockTriangularGL_inv, val_blockTriangularGL, blockTriangular_natAdd_natAdd₃] at this
  have hB : HasIntegralEntries₅ (b12 k.1.val) := fun i j => hI.1 _ _
  refine ⟨s, t, b12 k.1.val * (t⁻¹).val, ?_, ?_, hti, mulInt _ _ hB hti⟩
  · rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]; exact e
  · rw [hs]; exact fun i j => hI.1 _ _

theorem memParabolicHeckeMonoid_mul_right_iff {K : Subgroup (GL (Fin (m + m)) (Fv F w))} (hK : ∀ g, g ∈ K ↔ InParQ w m M g)
    (g k : AutomorphicCohomology.parJ (Fv F w) (m + m) m) (hk : k ∈ K.comap (AutomorphicCohomology.parJ (Fv F w) (m + m) m).subtype) : MemParabolicHeckeMonoid (g * k) ↔ MemParabolicHeckeMonoid g := by
  refine ⟨fun h => ?_, fun h => memParabolicHeckeMonoid_mul h (dl_of_mem_parahoric hK hk)⟩
  have : g = g * k * k⁻¹ := by group
  rw [this]
  exact memParabolicHeckeMonoid_mul h (dl_of_mem_parahoric hK (inv_mem hk))

theorem leviProjection_eq_of_eq_blockUpper {p : AutomorphicCohomology.parJ (Fv F w) (m + m) m →* GL (Fin m) (Fv F w) × GL (Fin m) (Fv F w)} (hp : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection m m p)
    {g : AutomorphicCohomology.parJ (Fv F w) (m + m) m} {s t : GL (Fin m) (Fv F w)} {n : Matrix (Fin m) (Fin m) (Fv F w)}
    (e : g.1 = gB s t n) : p g = (s, t) := by
  have eg : g = ⟨gB s t n, blockTriangular_mem_parabolic s t n⟩ := Subtype.ext e
  rw [eg, leviProj_blockTriangular hp]

theorem parabolicHeckeMonoid_rel_of_iwahoriPower_coset {K : Subgroup (GL (Fin (m + m)) (Fv F w))} (hK : ∀ g, g ∈ K ↔ InParQ w m M g)
    {p : AutomorphicCohomology.parJ (Fv F w) (m + m) m →* GL (Fin m) (Fv F w) × GL (Fin m) (Fv F w)} (hp : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection m m p)
    (g g' : AutomorphicCohomology.parJ (Fv F w) (m + m) m) (hg : MemParabolicHeckeMonoid g) (hg' : MemParabolicHeckeMonoid g')
    (h : (p g)⁻¹ * p g' ∈ (NormFunctor.IwahoriPowerSubgroup (v := w) m M).prod (SymplecticTransfer.IntegralGLSubgroup w (Fin m))) :
    ∃ u ∈ p.ker ⊓ K.comap (AutomorphicCohomology.parJ (Fv F w) (m + m) m).subtype,
      (u * g)⁻¹ * g' ∈ K.comap (AutomorphicCohomology.parJ (Fv F w) (m + m) m).subtype := by
  obtain ⟨s, t, X, e, hs, ht, hX⟩ := hg
  obtain ⟨s', t', X', e', hs', ht', hX'⟩ := hg'
  rw [leviProjection_eq_of_eq_blockUpper hp e, leviProjection_eq_of_eq_blockUpper hp e', Prod.inv_mk, Prod.mk_mul_mk, Subgroup.mem_prod] at h
  have hN : HasIntegralEntries₅ (X' - X) := by rw [sub_eq_add_neg]; exact hasIntegralEntries_add hX' (hasIntegralEntries_neg hX)
  refine ⟨⟨gB 1 1 (X' - X), blockTriangular_mem_parabolic _ _ _⟩, Subgroup.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · rw [MonoidHom.mem_ker, leviProj_blockTriangular hp]; rfl
  · exact gBinK hK (one_mem _) (one_mem _) hN
  · have e1 : gB 1 1 (X' - X) * gB s t (X * t.val) = gB s t (X' * t.val) := by
      rw [blockTriangularGL_mul]; congr 1
      · rw [one_mul]
      · rw [one_mul]
      · rw [Units.val_one, Matrix.one_mul, Matrix.sub_mul]; abel
    have e2 : (gB s t (X' * t.val))⁻¹ * gB s' t' (X' * t'.val) = gB (s⁻¹ * s') (t⁻¹ * t') 0 := by
      rw [blockTriangularGL_inv, blockTriangularGL_mul]; congr 1
      have : (s⁻¹).val * (X' * t.val) * (t⁻¹).val = (s⁻¹).val * X' := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      rw [this, Matrix.neg_mul, Matrix.mul_assoc, add_neg_cancel]
    show ((gB 1 1 (X' - X) * g.1)⁻¹ * g'.1) ∈ K
    rw [e, e', e1, e2]
    exact gBinK hK h.1 h.2 hasIntegralEntries_zero

end ParabolicHeckeMonoid
end WeightedShifting
end
end
section
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace WeightedShifting
namespace DoubleCosetParabolicStatements
def UpperDoubleCosetSubsetMonoid : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (m M k : ℕ) (K : Subgroup (GL (Fin (m + m)) (Fv F w)))
  (ϖ : (Fv F w)ˣ), (∀ g, g ∈ K ↔ InParQ w m M g) → TameTaylorWilesSystems.Unif ϖ → k ≤ m → ∀ g : AutomorphicCohomology.parJ (Fv F w) (m + m) m,
  (∃ a ∈ K, (a * AutomorphicCohomology.blockDiagonalGL m m (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k), 1))⁻¹ * g.1 ∈ K) → ParabolicHeckeMonoid.MemParabolicHeckeMonoid g
def LowerDoubleCosetSubsetMonoid : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (m M k : ℕ) (K : Subgroup (GL (Fin (m + m)) (Fv F w))),
  (∀ g, g ∈ K ↔ InParQ w m M g) → k ≤ m → ∀ g : AutomorphicCohomology.parJ (Fv F w) (m + m) m,
  (∃ a ∈ K, (a * AutomorphicCohomology.blockDiagonalGL m m (1, (UnitaryTraceFormula.tk w m k)⁻¹))⁻¹ * g.1 ∈ K) → ParabolicHeckeMonoid.MemParabolicHeckeMonoid g
end DoubleCosetParabolicStatements
end WeightedShifting
end
end
section
open scoped Matrix Topology
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ParahoricOrbitFiniteness
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {m : ℕ}
theorem parOpen (M : ℕ) : IsOpen (ParahoricSubgroupBlocks.taylorWilesParahoric w m M : Set (GL (Fin (m + m)) (Fv F w))) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (IwahoriPowerSubgroupOpenCompact.smallOpen.mem_nhds ?_) fun g hg => ?_)
  · intro i j; simp
  · have hs : ∀ i j, Valued.v ((g.val - 1) i j) < 1 := fun i j => (Valued.toNormedField.norm_lt_one_iff).1 (hg i j)
    obtain ⟨U, hU, hUv⟩ := OnePlusSmallMatrixUnit.one_add_mem_iwahoriPowerSubgroup (m := m + m) M (g.val - 1) hs
    have e : U = g := Units.ext (by rw [hUv]; abel)
    show InParQ w m M g
    refine ⟨e ▸ ParahoricBlockLemmas.iwahoriPowerSubgroup_le₃ M hU, fun i j => ?_, ?_⟩
    · have := hs (Fin.natAdd m i) (Fin.castAdd m j)
      rwa [Matrix.sub_apply, Matrix.one_apply_ne (ParahoricSubgroupBlocks.natAdd_ne_castAdd₄ i j), sub_zero] at this
    · obtain ⟨A, hA, hAv⟩ := OnePlusSmallMatrixUnit.one_add_mem_iwahoriPowerSubgroup (m := m) M (fun i j => (g.val - 1) (Fin.castAdd m i) (Fin.castAdd m j))
        fun i j => hs _ _
      refine ⟨A, hA, fun i j => ?_⟩
      rw [hAv]
      show (1 : Matrix (Fin m) (Fin m) (Fv F w)) i j + (g.val - 1) (Fin.castAdd m i) (Fin.castAdd m j) = _
      rw [Matrix.sub_apply]
      by_cases h : i = j
      · subst h; simp
      · have h' : Fin.castAdd m i ≠ Fin.castAdd m j := fun e => h (Fin.castAdd_injective _ _ e)
        rw [Matrix.one_apply_ne h, Matrix.one_apply_ne h']; ring
theorem parCompact (M : ℕ) : IsCompact (ParahoricSubgroupBlocks.taylorWilesParahoric w m M : Set (GL (Fin (m + m)) (Fv F w))) :=
  (SymplecticTransfer.integralGLSubgroup_compact (v := w) (ι := Fin (m + m))).of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (parOpen M))
    fun g hg => hg.1
theorem capFin (M : ℕ) (g : GL (Fin (m + m)) (Fv F w)) :
    Finite (ParahoricSubgroupBlocks.taylorWilesParahoric w m M ⧸ TameTaylorWilesSystems.cap (ParahoricSubgroupBlocks.taylorWilesParahoric w m M) (ParahoricSubgroupBlocks.taylorWilesParahoric w m M) g) := by
  have : CompactSpace (ParahoricSubgroupBlocks.taylorWilesParahoric w m M) := isCompact_iff_compactSpace.1 (parCompact M)
  have hcont : Continuous fun x : GL (Fin (m + m)) (Fv F w) => g⁻¹ * x * g :=
    (continuous_const.mul continuous_id).mul continuous_const
  have e : (TameTaylorWilesSystems.cap (ParahoricSubgroupBlocks.taylorWilesParahoric w m M) (ParahoricSubgroupBlocks.taylorWilesParahoric w m M) g : Set (ParahoricSubgroupBlocks.taylorWilesParahoric w m M)) =
      Subtype.val ⁻¹' ((fun x => g⁻¹ * x * g) ⁻¹' (ParahoricSubgroupBlocks.taylorWilesParahoric w m M : Set _)) := by
    ext k
    simp only [TameTaylorWilesSystems.cap, SetLike.mem_coe, Subgroup.mem_subgroupOf, Subgroup.mem_map, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, e⟩
      have : g⁻¹ * k.1 * g = x := by rw [← e]; simp [mul_assoc]
      rw [this]; exact hx
    · intro h
      exact ⟨_, h, by simp [mul_assoc]⟩
  have hLo : IsOpen (TameTaylorWilesSystems.cap (ParahoricSubgroupBlocks.taylorWilesParahoric w m M) (ParahoricSubgroupBlocks.taylorWilesParahoric w m M) g : Set (ParahoricSubgroupBlocks.taylorWilesParahoric w m M)) := by
    rw [e]; exact ((parOpen M).preimage hcont).preimage continuous_subtype_val
  exact Subgroup.quotient_finite_of_isOpen _ hLo
theorem orbFin (M : ℕ) (y : GL (Fin (m + m)) (Fv F w)) :
    (MulAction.orbit (ParahoricSubgroupBlocks.taylorWilesParahoric w m M) (y : GL (Fin (m + m)) (Fv F w) ⧸ ParahoricSubgroupBlocks.taylorWilesParahoric w m M)).Finite :=
  (UnitarySimilitudeShimura.B1.finite_doubleCoset_of_isOpen_isCompact _ (parOpen M) (parCompact M) y).subset (by rintro _ ⟨a, rfl⟩; exact ⟨a.1, a.2, rfl⟩)
end ParahoricOrbitFiniteness
end WeightedShifting
end
end
section
open scoped Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace UpperDoubleCosetInclusion
open ParahoricBlockLemmas SiegelParabolicDecomposition UnitaryTraceFormula.ParabolicDescentClasses
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {m : ℕ}

theorem sub_one_nat : b22 (1 : Matrix (Fin (m + m)) (Fin (m + m)) (Fv F w)) = 1 :=
  Matrix.submatrix_one _ (fun _ _ h => by simpa using h)

theorem lowerRight_mul (x y : Matrix (Fin (m + m)) (Fin (m + m)) (Fv F w)) :
    b22 (x * y) = b21 x * b12 y + b22 x * b22 y := subMul x y (Fin.natAdd m) (Fin.natAdd m)

theorem lowerRight_inv_mul (a : GL (Fin (m + m)) (Fv F w)) :
    b22 (a⁻¹).val * b22 a.val = 1 - b21 (a⁻¹).val * b12 a.val := by
  have h := lowerRight_mul (a⁻¹).val a.val
  rw [Units.inv_mul, sub_one_nat] at h
  rw [h]; abel

theorem lowerRight_mul_inv (a : GL (Fin (m + m)) (Fv F w)) :
    b22 a.val * b22 (a⁻¹).val = 1 - b21 a.val * b12 (a⁻¹).val := by
  have h := lowerRight_mul a.val (a⁻¹).val
  rw [Units.mul_inv, sub_one_nat] at h
  rw [h]; abel

theorem integral_diagonalPowerOnSet (ϖ : (Fv F w)ˣ) (hϖ : TameTaylorWilesSystems.Unif ϖ) (S : Finset (Fin m)) : HasIntegralEntries₅ (TameTaylorWilesSystems.diagonalPowerOnSet ϖ S).val := fun i j => by
  show Valued.v ((Matrix.diagonal fun i => (((ϖ ^ (if i ∈ S then (1 : ℤ) else 0)) : (Fv F w)ˣ) : Fv F w)) i j) ≤ 1
  rw [Matrix.diagonal_apply]
  split_ifs with h1 h2
  · rw [zpow_one]; rw [hϖ]; exact (WithZero.exp_le_exp.2 (by norm_num : (-1 : ℤ) ≤ 0)).trans_eq WithZero.exp_zero
  · simp
  · simp

theorem del_int (x : GL (Fin m) (Fv F w)) (hx : HasIntegralEntries₅ x.val) : HasIntegralEntries₅ (gB x (1 : GL (Fin m) (Fv F w)) 0).val := fun i j => by
  rw [val_blockTriangularGL]
  refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i <;> refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
  · rw [blockTriangular_castAdd_castAdd₃]; exact hx _ _
  · rw [blockTriangular_castAdd_natAdd]; simp
  · rw [blockTriangular_natAdd_castAdd₂]; simp
  · rw [blockTriangular_natAdd_natAdd₃, Units.val_one]; exact hasIntegralEntries_one _ _

theorem lowerLeft_blockMatrix_one_zero_eq_zero (x : GL (Fin m) (Fv F w)) : b21 (gB x (1 : GL (Fin m) (Fv F w)) 0).val = 0 := by
  ext i j; simp only [Matrix.submatrix_apply, val_blockTriangularGL, blockTriangular_natAdd_castAdd₂, Matrix.zero_apply]

theorem lowerRight_blockMatrix_one_zero_eq_one (x : GL (Fin m) (Fv F w)) : b22 (gB x (1 : GL (Fin m) (Fv F w)) 0).val = 1 := by
  ext i j; simp only [Matrix.submatrix_apply, val_blockTriangularGL, blockTriangular_natAdd_natAdd₃, Units.val_one]

theorem main_le {M : ℕ} {K : Subgroup (GL (Fin (m + m)) (Fv F w))} (hK : ∀ g, g ∈ K ↔ InParQ w m M g)
    (x : GL (Fin m) (Fv F w)) (hx : HasIntegralEntries₅ x.val) (g : AutomorphicCohomology.parJ (Fv F w) (m + m) m) (a : GL (Fin (m + m)) (Fv F w))
    (ha : a ∈ K) (hc : (a * gB x (1 : GL (Fin m) (Fv F w)) 0)⁻¹ * g.1 ∈ K) : ParabolicHeckeMonoid.MemParabolicHeckeMonoid g := by
  set c := (a * gB x (1 : GL (Fin m) (Fv F w)) 0)⁻¹ * g.1 with hcd
  have hg : g.1 = a * gB x (1 : GL (Fin m) (Fv F w)) 0 * c := (mul_inv_cancel_left _ _).symm
  have hG : g.1.val = a.val * ((gB x (1 : GL (Fin m) (Fv F w)) 0).val * c.val) := by
    rw [hg, Units.val_mul, Units.val_mul, Matrix.mul_assoc]
  have qa := (hK _).1 ha
  have qai := (hK _).1 (K.inv_mem ha)
  have qc := (hK _).1 hc
  have qci := (hK _).1 (K.inv_mem hc)
  have Ia := valuation_entries_le_one_of_mem_integralGL qa.1
  have Ic := valuation_entries_le_one_of_mem_integralGL qc.1
  have IE : HasIntegralEntries₅ ((gB x (1 : GL (Fin m) (Fv F w)) 0).val * c.val) := mulInt _ _ (del_int x hx) Ic.1
  have IG : HasIntegralEntries₅ g.1.val := by rw [hG]; exact mulInt _ _ Ia.1 IE
  obtain ⟨s, t, hs, ht, e⟩ := par_dec g
  have hE22 : b22 ((gB x (1 : GL (Fin m) (Fv F w)) 0).val * c.val) = b22 c.val := by
    rw [lowerRight_mul, lowerLeft_blockMatrix_one_zero_eq_zero, lowerRight_blockMatrix_one_zero_eq_one, Matrix.zero_mul, Matrix.one_mul, zero_add]
  have ht' : t.val = b21 a.val * b12 ((gB x (1 : GL (Fin m) (Fv F w)) 0).val * c.val) + b22 a.val * b22 c.val := by
    rw [ht, hG, lowerRight_mul, hE22]
  have heq : b22 (c⁻¹).val * b22 (a⁻¹).val * t.val = 1 + (b22 (c⁻¹).val * b22 (a⁻¹).val * b21 a.val *
      b12 ((gB x (1 : GL (Fin m) (Fv F w)) 0).val * c.val) + (-(b22 (c⁻¹).val * b21 (a⁻¹).val * b12 a.val * b22 c.val) +
      -(b21 (c⁻¹).val * b12 c.val))) := by
    rw [ht']
    calc _ = b22 (c⁻¹).val * b22 (a⁻¹).val * b21 a.val * b12 ((gB x (1 : GL (Fin m) (Fv F w)) 0).val * c.val) +
          b22 (c⁻¹).val * (b22 (a⁻¹).val * b22 a.val) * b22 c.val := by noncomm_ring
      _ = b22 (c⁻¹).val * b22 (a⁻¹).val * b21 a.val * b12 ((gB x (1 : GL (Fin m) (Fv F w)) 0).val * c.val) +
          b22 (c⁻¹).val * (1 - b21 (a⁻¹).val * b12 a.val) * b22 c.val := by rw [lowerRight_inv_mul a]
      _ = b22 (c⁻¹).val * b22 (a⁻¹).val * b21 a.val * b12 ((gB x (1 : GL (Fin m) (Fv F w)) 0).val * c.val) -
          b22 (c⁻¹).val * b21 (a⁻¹).val * b12 a.val * b22 c.val + b22 (c⁻¹).val * b22 c.val := by noncomm_ring
      _ = b22 (c⁻¹).val * b22 (a⁻¹).val * b21 a.val * b12 ((gB x (1 : GL (Fin m) (Fv F w)) 0).val * c.val) -
          b22 (c⁻¹).val * b21 (a⁻¹).val * b12 a.val * b22 c.val + (1 - b21 (c⁻¹).val * b12 c.val) := by
          rw [lowerRight_inv_mul c]
      _ = _ := by noncomm_ring
  have hY : HasIntegralEntries₅ (b22 (c⁻¹).val * b22 (a⁻¹).val) :=
    mulInt _ _ (fun i j => Ic.2 _ _) (fun i j => Ia.2 _ _)
  have hZ : EntriesValuationLtOne₂ (b22 (c⁻¹).val * b22 (a⁻¹).val * b21 a.val * b12 ((gB x (1 : GL (Fin m) (Fv F w)) 0).val * c.val) +
      (-(b22 (c⁻¹).val * b21 (a⁻¹).val * b12 a.val * b22 c.val) + -(b21 (c⁻¹).val * b12 c.val))) :=
    entriesValuationLtOne_add (mulSmall' _ _ (mulSmall _ _ hY qa.2.1) fun i j => IE _ _)
      (entriesValuationLtOne_add (entriesValuationLtOne_neg (mulSmall' _ _ (mulSmall' _ _ (mulSmall _ _ (fun i j => Ic.2 _ _) qai.2.1)
        fun i j => Ia.1 _ _) fun i j => Ic.1 _ _))
        (entriesValuationLtOne_neg (mulSmall' _ _ qci.2.1 fun i j => Ic.1 _ _)))
  have hti := inv_int_l t _ _ hY hZ heq
  refine ⟨s, t, b12 g.1.val * (t⁻¹).val, ?_, ?_, hti, mulInt _ _ (fun i j => IG _ _) hti⟩
  · rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]; exact e
  · rw [hs]; exact fun i j => IG _ _

end UpperDoubleCosetInclusion

theorem upperDoubleCosetSubsetMonoid_holds : DoubleCosetParabolicStatements.UpperDoubleCosetSubsetMonoid := by
  intro F _ _ w m M k K ϖ hK hϖ hk g ⟨a, ha, hc⟩
  rw [SiegelParabolicDecomposition.blockDiag_eq_blockUpper_zero] at hc
  exact UpperDoubleCosetInclusion.main_le hK _ (UpperDoubleCosetInclusion.integral_diagonalPowerOnSet ϖ hϖ _) g a ha hc

end WeightedShifting

end
end
section
open scoped Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace UpperBlockIntegrality
open ParahoricBlockLemmas OnePlusSmallMatrixUnit UnitaryTraceFormula.ParabolicDescentClasses SiegelParabolicDecomposition
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {m M : ℕ}

theorem integral_heckeElement (k : ℕ) : HasIntegralEntries₅ (UnitaryTraceFormula.tk w m k).val := by
  intro i j
  have et : UnitaryTraceFormula.tk w m k = SymplecticTransfer.dg (fun i : Fin m => SymplecticTransfer.unif w ^ (if (i : ℕ) < k then (1 : ℤ) else 0)) := rfl
  rw [et, SymplecticTransfer.diagonalGL_val, ← norm_le_one_iff_valued_le_one]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, SymplecticTransfer.norm_unif_zpow]
    exact zpow_le_one_of_nonpos₀ (SymplecticTransfer.one_lt_residueCard₇ w).le (by split_ifs <;> norm_num)
  · rw [Matrix.diagonal_apply_ne _ hij, norm_zero]; exact zero_le_one

theorem integral_blockMatrix_of_integral {x y n : Matrix (Fin m) (Fin m) (Fv F w)} (hx : HasIntegralEntries₅ x) (hy : HasIntegralEntries₅ y) (hn : HasIntegralEntries₅ n) : HasIntegralEntries₅ (bm x y n) := by
  intro i j
  refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i <;> refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
  · rw [blockTriangular_castAdd_castAdd₃]; exact hx _ _
  · rw [blockTriangular_castAdd_natAdd]; exact hn _ _
  · rw [blockTriangular_natAdd_castAdd₂, map_zero]; exact zero_le_one
  · rw [blockTriangular_natAdd_natAdd₃]; exact hy _ _

theorem sub_one_zero (τ : Matrix (Fin m) (Fin m) (Fv F w)) :
    (bm (1 : Matrix (Fin m) (Fin m) (Fv F w)) τ (0 : Matrix (Fin m) (Fin m) (Fv F w))).submatrix (Fin.castAdd m) (Fin.castAdd m) = 1 ∧
    (bm (1 : Matrix (Fin m) (Fin m) (Fv F w)) τ (0 : Matrix (Fin m) (Fin m) (Fv F w))).submatrix (Fin.natAdd m) (Fin.castAdd m) = 0 := by
  constructor
  · ext i j; rw [Matrix.submatrix_apply, blockTriangular_castAdd_castAdd₃]
  · ext i j; rw [Matrix.submatrix_apply, blockTriangular_natAdd_castAdd₂]; rfl

theorem upperLeft_block_exists_iwahori_decomp {K : Subgroup (GL (Fin (m + m)) (Fv F w))} (hK : ∀ g, g ∈ K ↔ InParQ w m M g)
    {a c : GL (Fin (m + m)) (Fv F w)} (ha : a ∈ K) (hc : c ∈ K) {τ : Matrix (Fin m) (Fin m) (Fv F w)} (hτ : HasIntegralEntries₅ τ) :
    ∃ U ∈ NormFunctor.IwahoriPowerSubgroup (v := w) m M, ∃ V ∈ NormFunctor.IwahoriPowerSubgroup (v := w) m M, ∃ Z, EntriesValuationLtOne₂ Z ∧
      b11 (c.val * bm (1 : Matrix (Fin m) (Fin m) (Fv F w)) τ 0 * a.val) = U.val * V.val + Z := by
  obtain ⟨hcK, -, U, hU, hUe⟩ := (hK _).1 hc
  obtain ⟨haK, ha21, V, hV, hVe⟩ := (hK _).1 ha
  have hx : HasIntegralEntries₅ (c.val * bm (1 : Matrix (Fin m) (Fin m) (Fv F w)) τ (0 : Matrix (Fin m) (Fin m) (Fv F w))) := mulInt _ _ (valuation_entries_le_one_of_mem_integralGL hcK).1 (integral_blockMatrix_of_integral hasIntegralEntries_one hτ hasIntegralEntries_zero)
  refine ⟨U, hU, V, hV, (c.val * bm (1 : Matrix (Fin m) (Fin m) (Fv F w)) τ (0 : Matrix (Fin m) (Fin m) (Fv F w))).submatrix (Fin.castAdd m) (Fin.natAdd m) * b21 a.val,
    mulSmall _ _ (fun i j => hx _ _) (fun i j => ha21 i j), ?_⟩
  rw [b11, subMul, subMul, (sub_one_zero τ).1, (sub_one_zero τ).2, Matrix.mul_one, Matrix.mul_zero, add_zero]
  congr 2
  · exact Matrix.ext fun i j => (hUe i j).symm
  · exact Matrix.ext fun i j => (hVe i j).symm

end UpperBlockIntegrality
end WeightedShifting
end
end
section
open scoped Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace DoubleCosetParabolicInclusion
open ParahoricBlockLemmas UnitaryTraceFormula.ParabolicDescentClasses SiegelParabolicDecomposition UpperBlockIntegrality
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {m M : ℕ}

theorem inv_of_dec (σ : GL (Fin m) (Fv F w)) {U V : GL (Fin m) (Fv F w)} (hU : U ∈ NormFunctor.IwahoriPowerSubgroup (v := w) m M)
    (hV : V ∈ NormFunctor.IwahoriPowerSubgroup (v := w) m M) {Z : Matrix (Fin m) (Fin m) (Fv F w)} (hZ : EntriesValuationLtOne₂ Z)
    (e : σ.val = U.val * V.val + Z) : HasIntegralEntries₅ (σ⁻¹).val := by
  have hUi := (valuation_entries_le_one_of_mem_integralGL (iwahoriPowerSubgroup_le₃ M hU)).2
  have hVi := (valuation_entries_le_one_of_mem_integralGL (iwahoriPowerSubgroup_le₃ M hV)).2
  refine inv_int_r σ ((V⁻¹).val * (U⁻¹).val) (Z * ((V⁻¹).val * (U⁻¹).val)) (mulInt _ _ hVi hUi)
    (mulSmall' _ _ hZ (mulInt _ _ hVi hUi)) ?_
  rw [e, Matrix.add_mul]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc V.val, Units.mul_inv, Matrix.one_mul, Units.mul_inv]

theorem lowerDoubleCosetSubsetMonoid_aux {K : Subgroup (GL (Fin (m + m)) (Fv F w))} (hK : ∀ g, g ∈ K ↔ InParQ w m M g) (k : ℕ)
    (g : AutomorphicCohomology.parJ (Fv F w) (m + m) m) (a : GL (Fin (m + m)) (Fv F w)) (ha : a ∈ K)
    (hc : (a * AutomorphicCohomology.blockDiagonalGL m m (1, (UnitaryTraceFormula.tk w m k)⁻¹))⁻¹ * g.1 ∈ K) : ParabolicHeckeMonoid.MemParabolicHeckeMonoid g := by
  have hδ : (AutomorphicCohomology.blockDiagonalGL m m (1, (UnitaryTraceFormula.tk w m k)⁻¹))⁻¹ = gB 1 (UnitaryTraceFormula.tk w m k) 0 := by
    rw [blockDiag_eq_blockUpper_zero, blockTriangularGL_inv, inv_one, inv_inv, Matrix.mul_zero, Matrix.zero_mul, neg_zero]
  have hg : g.1⁻¹ = ((a * AutomorphicCohomology.blockDiagonalGL m m (1, (UnitaryTraceFormula.tk w m k)⁻¹))⁻¹ * g.1)⁻¹ * gB 1 (UnitaryTraceFormula.tk w m k) 0 * a⁻¹ := by
    rw [← hδ]; group
  have hci := inv_mem hc
  have hai := inv_mem ha
  have hval : (g.1⁻¹).val = (((a * AutomorphicCohomology.blockDiagonalGL m m (1, (UnitaryTraceFormula.tk w m k)⁻¹))⁻¹ * g.1)⁻¹).val *
      bm (1 : Matrix (Fin m) (Fin m) (Fv F w)) (UnitaryTraceFormula.tk w m k).val (0 : Matrix (Fin m) (Fin m) (Fv F w)) * (a⁻¹).val := by
    rw [hg, Units.val_mul, Units.val_mul, val_blockTriangularGL, Units.val_one]
  have hI : HasIntegralEntries₅ (g.1⁻¹).val := by
    rw [hval]
    exact mulInt _ _ (mulInt _ _ (valuation_entries_le_one_of_mem_integralGL ((hK _).1 hci).1).1 (integral_blockMatrix_of_integral hasIntegralEntries_one (integral_heckeElement k) hasIntegralEntries_zero)) (valuation_entries_le_one_of_mem_integralGL ((hK _).1 hai).1).1
  obtain ⟨s, t, hs, ht, e⟩ := par_dec g
  generalize b12 g.1.val = n at e
  have eg : g.1⁻¹ = gB s⁻¹ t⁻¹ (-((s⁻¹).val * n * (t⁻¹).val)) := by rw [e, blockTriangularGL_inv]
  have ht' : HasIntegralEntries₅ (t⁻¹).val := fun i j => by
    have := hI (Fin.natAdd m i) (Fin.natAdd m j)
    rwa [eg, val_blockTriangularGL, blockTriangular_natAdd_natAdd₃] at this
  have hX0 : HasIntegralEntries₅ ((s⁻¹).val * n * (t⁻¹).val) := fun i j => by
    have := hI (Fin.castAdd m i) (Fin.natAdd m j)
    rwa [eg, val_blockTriangularGL, blockTriangular_castAdd_natAdd, Matrix.neg_apply, Valuation.map_neg] at this
  obtain ⟨U, hU, V, hV, Z, hZ, hd⟩ := upperLeft_block_exists_iwahori_decomp hK hai hci (integral_heckeElement (w := w) (m := m) k)
  have hb : (s⁻¹).val = b11 (g.1⁻¹).val := by
    rw [eg, val_blockTriangularGL]; exact Matrix.ext fun i j => (blockTriangular_castAdd_castAdd₃ _ _ _ i j).symm
  have hs' : HasIntegralEntries₅ s.val := by
    have := inv_of_dec (s⁻¹) hU hV hZ (hb.trans ((congrArg b11 hval).trans hd))
    rwa [inv_inv] at this
  refine ⟨s, t, n * (t⁻¹).val, by rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]; exact e, hs', ht', ?_⟩
  have h2 : n * (t⁻¹).val = s.val * ((s⁻¹).val * n * (t⁻¹).val) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  rw [h2]; exact mulInt _ _ hs' hX0

end DoubleCosetParabolicInclusion

theorem lowerDoubleCosetSubsetMonoid_holds : DoubleCosetParabolicStatements.LowerDoubleCosetSubsetMonoid := by
  intro F _ _ w m M k K hK hk g hg
  obtain ⟨a, ha, hc⟩ := hg
  exact DoubleCosetParabolicInclusion.lowerDoubleCosetSubsetMonoid_aux hK k g a ha hc

end WeightedShifting

end
end
