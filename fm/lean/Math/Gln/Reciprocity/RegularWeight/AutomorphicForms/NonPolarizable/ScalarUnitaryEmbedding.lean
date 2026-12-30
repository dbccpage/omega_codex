import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.SplitPlaceLevels
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.GeneralisedEigenspaceDimension
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.PositiveForms
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FrobeniusElements
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryTraceFormula.SplitPlaceFrame
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
noncomputable section
namespace NonPolarizableAndCovers.UnitaryScalarEmbedding
section ring
variable (n : ℕ) (R : Type) [CommRing R]
def scR : Matrix (Fin 1) (Fin 1) R →+* Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  (algebraMap R _).comp Matrix.uniqueRingEquiv.toRingHom
theorem scR_eq_scalar (m : Matrix (Fin 1) (Fin 1) R) : scR n R m = Matrix.scalar (Fin (n + 1)) (m 0 0) := rfl
def scG : GL (Fin 1) R →* GL (Fin (n + 1)) R := Units.map (scR n R).toMonoidHom
theorem scG_val_eq_scalar (g : GL (Fin 1) R) : (scG n R g).val = Matrix.scalar (Fin (n + 1)) (g.val 0 0) := rfl
theorem generalLinearGroup_map_scG {S : Type} [CommRing S] (f : R →+* S) (g : GL (Fin 1) R) :
    Matrix.GeneralLinearGroup.map f (scG n R g) = scG n S (Matrix.GeneralLinearGroup.map f g) := by
  ext i j
  simp [scG_val_eq_scalar, Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs <;> simp
end ring
section alg
variable (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ)
def phE : StandardMatrixAlgebra E (0 + 1) →ₐ[E] StandardMatrixAlgebra E (n + 1) where
  toRingHom := scR n E
  commutes' c := by
    ext i j
    simp [scR_eq_scalar, Matrix.algebraMap_matrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
theorem phE_eq_algebraMap (m : StandardMatrixAlgebra E (0 + 1)) : phE E n m = algebraMap E (StandardMatrixAlgebra E (n + 1)) (m 0 0) := rfl
theorem star_tmul_adelic {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] (a : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (m : 𝔅) :
    star (a ⊗ₜ[E] m : FiniteAdelicAlgebra E 𝔅) = star a ⊗ₜ star m := rfl
theorem star_phE (m : StandardMatrixAlgebra E (0 + 1)) : star (phE E n m) = phE E n (star m) := by
  ext i j
  simp only [phE_eq_algebraMap, Matrix.algebraMap_matrix_apply, Matrix.star_apply]
  split_ifs with h h' h'
  · subst h; rfl
  · exact absurd h.symm h'
  · exact absurd h'.symm h
  · simp
def scalarEmbeddingAdelic : FiniteAdelicAlgebra E (StandardMatrixAlgebra E (0 + 1)) →ₐ[AutomorphicRepresentationsGL.FiniteAdeles₄ E] FiniteAdelicAlgebra E (StandardMatrixAlgebra E (n + 1)) :=
  Algebra.TensorProduct.map (AlgHom.id (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (phE E n)
theorem scalarEmbeddingAdelic_tmul (a : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (m : StandardMatrixAlgebra E (0 + 1)) : scalarEmbeddingAdelic E n (a ⊗ₜ m) = a ⊗ₜ phE E n m := rfl
theorem star_scalarEmbeddingAdelic (x : FiniteAdelicAlgebra E (StandardMatrixAlgebra E (0 + 1))) : star (scalarEmbeddingAdelic E n x) = scalarEmbeddingAdelic E n (star x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => rw [scalarEmbeddingAdelic_tmul, star_tmul_adelic, star_tmul_adelic, scalarEmbeddingAdelic_tmul, star_phE]
  | add x y hx hy => rw [map_add, star_add, hx, hy, star_add, map_add]
theorem commute_scalarEmbeddingAdelic (x : FiniteAdelicAlgebra E (StandardMatrixAlgebra E (0 + 1))) (y : FiniteAdelicAlgebra E (StandardMatrixAlgebra E (n + 1))) : Commute (scalarEmbeddingAdelic E n x) y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b d =>
      rw [scalarEmbeddingAdelic_tmul]
      show _ * _ = _ * _
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_comm a b, phE_eq_algebraMap,
        Algebra.commutes]
    | add y z hy hz => exact hy.add_right hz
  | add x z hx hz => rw [map_add]; exact hx.add_left hz
end alg
section grp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable (E n) in
def cH : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (0 + 1)) →* FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) := Units.map (scalarEmbeddingAdelic E n).toMonoidHom
theorem cH_val_eq_scalarEmbeddingAdelic (x : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (0 + 1))) : (cH E n x).val = scalarEmbeddingAdelic E n x.val := rfl
theorem cH_mem_unitary (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (0 + 1))) : cH E n g.1 ∈ UnitarySubgroupOfUnits (FiniteAdelicAlgebra E (StandardMatrixAlgebra E (n + 1))) := by
  have h : star g.1 * g.1 = 1 := g.2
  show star (cH E n g.1) * cH E n g.1 = 1
  apply Units.ext
  show star (scalarEmbeddingAdelic E n g.1.val) * scalarEmbeddingAdelic E n g.1.val = 1
  rw [star_scalarEmbeddingAdelic, ← map_mul, ← Units.coe_star, ← Units.val_mul, h, Units.val_one, map_one]
variable (E n) in
def cU : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (0 + 1)) →* UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)) := ((cH E n).comp (UnitarySubgroupOfUnits _).subtype).codRestrict _ cH_mem_unitary
theorem cU_coe_eq_cH (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (0 + 1))) : (cU E n g).1 = cH E n g.1 := rfl
theorem cU_mul_comm (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (0 + 1))) (h : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1))) : cU E n g * h = h * cU E n g :=
  Subtype.ext (Units.ext (commute_scalarEmbeddingAdelic E n g.1.val h.1.val))
theorem uP_mem (g : UnitarySubgroupOfUnits (StandardMatrixAlgebra E (0 + 1))) : Units.map (phE E n).toMonoidHom g.1 ∈ UnitarySubgroupOfUnits (StandardMatrixAlgebra E (n + 1)) := by
  have h : star g.1 * g.1 = 1 := g.2
  show star (Units.map (phE E n).toMonoidHom g.1) * Units.map (phE E n).toMonoidHom g.1 = 1
  apply Units.ext
  show star (phE E n g.1.val) * phE E n g.1.val = 1
  rw [star_phE, ← map_mul, ← Units.coe_star, ← Units.val_mul, h, Units.val_one, map_one]
variable (E n) in
def uP : UnitarySubgroupOfUnits (StandardMatrixAlgebra E (0 + 1)) →* UnitarySubgroupOfUnits (StandardMatrixAlgebra E (n + 1)) := ((Units.map (phE E n).toMonoidHom).comp (UnitarySubgroupOfUnits _).subtype).codRestrict _ uP_mem
theorem cU_ratU_eq_ratU_uP (γ : UnitarySubgroupOfUnits (StandardMatrixAlgebra E (0 + 1))) : cU E n (rationalUnitaryInclusion γ) = rationalUnitaryInclusion (uP E n γ) := Subtype.ext (Units.ext rfl)
theorem continuous_cU₂ : Continuous (cU E n) := by
  have := IsModuleTopology.toContinuousAdd (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (FiniteAdelicAlgebra E (StandardMatrixAlgebra E (0 + 1)))
  have := IsModuleTopology.toContinuousAdd (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (FiniteAdelicAlgebra E (StandardMatrixAlgebra E (n + 1)))
  have c1 : Continuous (scalarEmbeddingAdelic E n) := IsModuleTopology.continuous_of_linearMap (scalarEmbeddingAdelic E n).toLinearMap
  have c2 : Continuous (cH E n) := Continuous.units_map _ c1
  exact (c2.comp continuous_subtype_val).subtype_mk _
theorem MT0_scalarEmbeddingAdelic_eq_scR (y : FiniteAdelicAlgebra E (StandardMatrixAlgebra E (0 + 1))) : TensorMatrixEquiv E (n + 1) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (scalarEmbeddingAdelic E n y) = scR n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (TensorMatrixEquiv E 1 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    rw [scalarEmbeddingAdelic_tmul]
    show (matrixEquivTensor _ E _).symm (a ⊗ₜ phE E n m) = scR n _ ((matrixEquivTensor _ E _).symm (a ⊗ₜ m))
    rw [matrixEquivTensor_apply_symm, matrixEquivTensor_apply_symm]
    ext i j
    simp [phE_eq_algebraMap, scR_eq_scalar, Matrix.algebraMap_matrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  | add x z hx hz => rw [map_add, map_add, hx, hz, map_add, map_add]
theorem e0_cH_eq_scG (x : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (0 + 1))) : e0 E (n + 1) (cH E n x) = scG n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (e0 E 1 x) :=
  Units.ext (MT0_scalarEmbeddingAdelic_eq_scR x.val)
theorem cp_cH_eq_scG (u : Pl E) (x : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (0 + 1))) : cp u (e0 E (n + 1) (cH E n x)) = scG n _ (cp u (e0 E 1 x)) := by
  rw [e0_cH_eq_scG]; exact generalLinearGroup_map_scG n _ _ _
end grp
section df
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem ev_top (w : Pl E) {N : ℕ} {s : Multiset ℂ} (h : s.card = N) : ev w N N s = s.prod := by
  subst h
  rw [ev, Nat.sub_self, mul_zero, Nat.cast_zero, zero_div, Complex.cpow_zero, one_mul, Multiset.esymm,
    Multiset.powersetCard_self]
  simp
theorem scG_tk_one (w : Pl E) : scG n (Fv E w) (tk w 1 1) = tk w (n + 1) (n + 1) := by
  ext i j
  simp [scG_val_eq_scalar, tk, SymplecticTransfer.tμ, SymplecticTransfer.dg, Matrix.scalar_apply, Matrix.diagonal_apply, Fin.is_le]
theorem scG_mem_Kw {w : Pl E} {a : GLv (Fin 1) w} (h : a ∈ Kw w 1) : scG n (Fv E w) a ∈ Kw w (n + 1) := by
  induction h using Subgroup.closure_induction with
  | mem g hg =>
    refine Subgroup.subset_closure ⟨fun i j => ?_, fun i j => ?_⟩
    · rw [scG_val_eq_scalar, Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs
      · exact hg.1 0 0
      · simp
    · rw [← map_inv, scG_val_eq_scalar, Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs
      · exact hg.2 0 0
      · simp
  | one => rw [map_one]; exact one_mem _
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  | inv x _ hx => rw [map_inv]; exact inv_mem hx
end df
section dfk
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
variable {l : AlgebraicWeight₂ (A0 E n)} (D : DefiniteUnitaryForms₂ l) {l1 : AlgebraicWeight₂ (A0 E 0)} (D1 : DefiniteUnitaryForms₂ l1)
theorem cp_cU_eq_scG (u : Pl E) (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (0 + 1))) : cp u (D.q.e (cU E n g).1) = scG n _ (cp u (D1.q.e g.1)) := by
  rw [D.qe, D1.qe]; exact cp_cH_eq_scG u g.1
theorem cU_jG_eq_jG_scG {w : Pl E} (hw : cP w ≠ w) (a : GLv (Fin (0 + 1)) w) : cU E n (jG D1.q hw a) = jG D.q hw (scG n _ a) := by
  have hs : ∀ u, u ≠ w → u ≠ cP w → cp u (D.q.e (cU E n (jG D1.q hw a)).1) = 1 := fun u h1 h2 => by
    rw [cp_cU_eq_scG D D1, frame_splitPlaceSection, component_localEmbedding_of_ne₂ h1 h2, map_one]
  rw [← splitPlaceSection_projection D.q hw hs, pG_eq_cp, cp_cU_eq_scG D D1, frame_splitPlaceSection, cp_jF_self₃ hw]
end dfk
end NonPolarizableAndCovers.UnitaryScalarEmbedding
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula NonPolarizableAndCovers.UnitaryScalarEmbedding
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.ScalarHighestWeightAction
theorem prod_zpow_eq_zpow_sum_complex {ι : Type} (s : Finset ι) (f : ι → ℤ) {z : ℂ} (hz : z ≠ 0) : ∏ i ∈ s, z ^ f i = z ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ hz]
theorem highestWeight_apply_scalar {m d : ℕ} {a : Fin m → ℤ} {ξ : GL (Fin m) ℂ →* WeilDeligneTheory.Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (g : GL (Fin m) ℂ) (z : ℂ)
    (hg : g.val = Matrix.scalar (Fin m) z) : ξ g = (∏ i, z ^ a i) • 1 := by
  obtain ⟨-, ⟨-, irr⟩, v, v0, hv⟩ := h
  have bt : g.val.BlockTriangular id := fun i j hij => by
    rw [hg, Matrix.scalar_apply]
    exact Matrix.diagonal_apply_ne _ (ne_of_gt hij)
  have e1 : ξ g *ᵥ v = (∏ i, z ^ a i) • v := by
    rw [hv g bt]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hg, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
  have cm : ∀ h' : GL (Fin m) ℂ, ξ g * ξ h' = ξ h' * ξ g := fun h' => by
    rw [← map_mul, ← map_mul]
    congr 1
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, hg]
    exact (Matrix.scalar_commute z (fun _ => Commute.all _ _) _)
  let V : Submodule ℂ (Fin d → ℂ) := LinearMap.ker ((ξ g).mulVecLin - (∏ i, z ^ a i) • LinearMap.id)
  have mV : ∀ u, u ∈ V ↔ ξ g *ᵥ u = (∏ i, z ^ a i) • u := fun u => by
    simp [V, sub_eq_zero]
  rcases irr V (fun h' u hu => by
    rw [mV] at hu ⊢
    rw [Matrix.mulVec_mulVec, cm, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_smul]) with e | e
  · exact absurd ((Submodule.eq_bot_iff _).1 e v ((mV v).2 e1)) v0
  · ext i j
    have := (mV (Pi.single j 1)).1 (e ▸ Submodule.mem_top)
    have := congrFun this i
    rw [Matrix.mulVec_single_one] at this
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this
theorem pi_scal {Γ J : Type} [Group Γ] [Fintype J] [DecidableEq J] {d : J → ℕ} (τ : ∀ j, Γ →* WeilDeligneTheory.Mat (d j) ℂ) (g : Γ)
    (s : J → ℂ) (h : ∀ j, τ j g = s j • 1) : DefiniteUnitaryGroup.piHom τ g = (∏ j, s j) • 1 := by
  ext a b
  show ∏ j, τ j g (a j) (b j) = _
  simp only [h, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases e : a = b
  · subst e; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 e
    rw [if_neg e, mul_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
section wt
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def sF {N : ℕ} (a : (E →+* ℂ) → Fin N → ℤ) (c : E) : ℂ := ∏ i : AutomorphicRepresentationsGL.CP E, ∏ j, AutomorphicRepresentationsGL.coE i c ^ a (AutomorphicRepresentationsGL.coE i) j
theorem rho_scal {n : ℕ} (l : AlgebraicWeight₂ (A0 E n)) (γ : UnitarySubgroupOfUnits (StandardMatrixAlgebra E (n + 1))) (c : E) (h : γ.1.val = algebraMap E _ c) :
    l.ρ γ = sF l.a c • 1 := by
  refine pi_scal _ γ _ fun i => highestWeight_apply_scalar (l.hw i) _ (AutomorphicRepresentationsGL.coE i c) ?_
  show (A0 E n).ψ i γ.1.val = _
  rw [h]; exact (A0 E n).scal i c
theorem rho_one (l : AlgebraicWeight₂ (A0 E 0)) (γ : UnitarySubgroupOfUnits (StandardMatrixAlgebra E (0 + 1))) : l.ρ γ = sF l.a (γ.1.val 0 0) • 1 :=
  rho_scal l γ _ (by ext i j; fin_cases i; fin_cases j; simp [Matrix.algebraMap_matrix_apply])
theorem rho_uP {n : ℕ} (l : AlgebraicWeight₂ (A0 E n)) (γ : UnitarySubgroupOfUnits (StandardMatrixAlgebra E (0 + 1))) : l.ρ (uP E n γ) = sF l.a (γ.1.val 0 0) • 1 :=
  rho_scal l _ _ rfl
theorem sF_eq_of_eq_sum {n : ℕ} {a : (E →+* ℂ) → Fin (n + 1) → ℤ} {a1 : (E →+* ℂ) → Fin 1 → ℤ} (h : ∀ τ, a1 τ 0 = ∑ j, a τ j)
    {c : E} (hc : c ≠ 0) : sF a1 c = sF a c := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_one, h, prod_zpow_eq_zpow_sum_complex _ _ ((map_ne_zero _).2 hc)]
theorem ne0 (γ : UnitarySubgroupOfUnits (StandardMatrixAlgebra E (0 + 1))) : γ.1.val 0 0 ≠ 0 := fun e => by
  have := congrFun (congrFun γ.1.mul_inv 0) 0
  simp [Matrix.mul_apply, e] at this
end wt
end NonPolarizableAndCovers.ScalarHighestWeightAction
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula NonPolarizableAndCovers.UnitaryScalarEmbedding NonPolarizableAndCovers.ScalarHighestWeightAction
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.CentralCharacterConstruction
section sub
variable {G : Type} [Group G] [TopologicalSpace G] {M : Rp G} {Y : Submodule ℂ M.Y}
theorem sub_irr (hY : IsIrreducibleSubrepresentation M Y) : SymplecticTransfer.Irred (GenEigenspaceDimension.subrepOfInvariant M Y hY.2.1).π := by
  obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 hY.1
  have t := GenEigenspaceDimension.irr_top hY
  exact ⟨⟨⟨y, hy⟩, 0, fun e => y0 (congrArg Subtype.val e)⟩, fun W hW => (t.2.2 W le_top hW)⟩
theorem sub_adm (hM : IsSmoothAdmissibleUnitarisable M) (hY : IsIrreducibleSubrepresentation M Y) : SymplecticTransfer.Admis (GenEigenspaceDimension.subrepOfInvariant M Y hY.2.1).π := by
  refine ⟨fun ξ => ?_, fun J hJ => ?_⟩
  · have : {h | (GenEigenspaceDimension.subrepOfInvariant M Y hY.2.1).π h ξ = ξ} = {h | M.π h ξ.1 = ξ.1} := Set.ext fun h => Subtype.ext_iff
    rw [this]; exact hM.1 ξ.1
  · obtain ⟨W, fW, hW⟩ := hM.2.1.2 J hJ
    refine ⟨W.comap Y.subtype, ?_, fun ξ hξ => hW ξ.1 fun j hj => congrArg Subtype.val (hξ j hj)⟩
    exact Module.Finite.of_injective (Y.subtype.restrict (p := W.comap Y.subtype) (q := W) fun x hx => hx)
      fun x z e => by
        have h := congrArg Subtype.val e
        exact Subtype.ext (Subtype.ext h)
theorem sub_schur (hM : IsSmoothAdmissibleUnitarisable M) (hY : IsIrreducibleSubrepresentation M Y) (T : G) (hT : ∀ h, T * h = h * T) : ∃ c : ℂ, ∀ y ∈ Y, M.π T y = c • y := by
  obtain ⟨c, hc⟩ := LocalHarmonicAnalysis.schur_adm (sub_adm hM hY) (sub_irr hY) ((GenEigenspaceDimension.subrepOfInvariant M Y hY.2.1).π T) fun h x =>
    Subtype.ext (by
      show M.π T (M.π h x.1) = M.π h (M.π T x.1)
      rw [← Module.End.mul_apply, ← map_mul, hT, map_mul, Module.End.mul_apply])
  exact ⟨c, fun y hy => congrArg Subtype.val (hc ⟨y, hy⟩)⟩
end sub
section om
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} {l : AlgebraicWeight₂ (A0 E n)} (D : DefiniteUnitaryForms₂ l) {Y : Submodule ℂ D.M.Y}
  (hY : IsIrreducibleSubrepresentation D.M Y)
include hY
theorem exists_central_scalar (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (0 + 1))) : ∃ c : ℂ, ∀ y ∈ Y, D.M.π (cU E n g) y = c • y :=
  sub_schur D.tr.1 hY _ fun h => cU_mul_comm g h
def om (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (0 + 1))) : ℂ := Classical.choose (exists_central_scalar D hY g)
theorem pi_cU_eq_om_smul (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (0 + 1))) {y : D.M.Y} (hy : y ∈ Y) : D.M.π (cU E n g) y = om D hY g • y :=
  Classical.choose_spec (exists_central_scalar D hY g) y hy
theorem om_eq_of_pi_cU_eq_smul {g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (0 + 1))} {c : ℂ} {y : D.M.Y} (hy : y ∈ Y) (y0 : y ≠ 0) (h : D.M.π (cU E n g) y = c • y) :
    om D hY g = c := by
  rw [pi_cU_eq_om_smul D hY g hy] at h
  exact smul_left_injective ℂ y0 h
theorem om_map_mul (g h : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (0 + 1))) : om D hY (g * h) = om D hY g * om D hY h := by
  obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 hY.1
  refine om_eq_of_pi_cU_eq_smul D hY hy y0 ?_
  rw [map_mul, map_mul, Module.End.mul_apply, pi_cU_eq_om_smul D hY h hy, map_smul, pi_cU_eq_om_smul D hY g hy, smul_smul, mul_comm]
theorem om_ratU_eq_sF (γ : UnitarySubgroupOfUnits (StandardMatrixAlgebra E (0 + 1))) : om D hY (rationalUnitaryInclusion γ) = sF l.a (γ.1.val 0 0) := by
  obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 hY.1
  have iy : D.i y ≠ 0 := fun e => y0 (D.af.1 (by rw [e, map_zero]))
  obtain ⟨g0, hg0⟩ := Function.ne_iff.1 iy
  have e1 := D.af.2.2 (cU E n (rationalUnitaryInclusion γ)) y g0
  have e2 := ((D.af.2.1 (D.i y)).1 ⟨y, rfl⟩).1 (uP E n γ) g0
  rw [pi_cU_eq_om_smul D hY _ hy, map_smul, ← cU_mul_comm, cU_ratU_eq_ratU_uP, e2, rho_uP, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply] at e1
  exact smul_left_injective ℂ hg0 e1
end om
end NonPolarizableAndCovers.CentralCharacterConstruction
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula NonPolarizableAndCovers.UnitaryScalarEmbedding NonPolarizableAndCovers.ScalarHighestWeightAction NonPolarizableAndCovers.CentralCharacterConstruction
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.CentralCharacterLine
theorem line_irr {G : Type} [Group G] {M : Rp G} {y1 : M.Y} (y0 : y1 ≠ 0) (χ : G → ℂ) (h : ∀ g, M.π g y1 = χ g • y1) :
    IsIrreducibleSubrepresentation M (ℂ ∙ y1) := by
  refine ⟨fun e => y0 (Submodule.span_singleton_eq_bot.1 e), fun g y hy => ?_, fun N' hN' hinv => ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [map_smul, h, smul_smul]
    exact Submodule.mem_span_singleton.2 ⟨_, rfl⟩
  · by_cases e : N' = ⊥
    · exact .inl e
    · right
      obtain ⟨z, hz, z0⟩ := (Submodule.ne_bot_iff _).1 e
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hN' hz)
      have c0 : c ≠ 0 := fun q => z0 (by rw [q, zero_smul])
      refine le_antisymm hN' ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
      have := N'.smul_mem c⁻¹ hz
      rwa [smul_smul, inv_mul_cancel₀ c0, one_smul] at this
section om
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} {l : AlgebraicWeight₂ (A0 E n)} (D : DefiniteUnitaryForms₂ l) {Y : Submodule ℂ D.M.Y}
  (hY : IsIrreducibleSubrepresentation D.M Y)
def stU (y : D.M.Y) : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (0 + 1))) where
  carrier := {g | D.M.π (cU E n g) y = y}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_mul, map_mul, Module.End.mul_apply, hb, ha]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    conv_lhs => rw [← ha]
    rw [← Module.End.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, Module.End.one_apply]
theorem isOpen_stU (y : D.M.Y) : IsOpen (stU D y : Set (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (0 + 1)))) := (D.tr.1.1 y).preimage continuous_cU₂
include hY
theorem om_eq_one_of_mem_stU {y : D.M.Y} (hy : y ∈ Y) (y0 : y ≠ 0) {g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (0 + 1))} (hg : g ∈ stU D y) : om D hY g = 1 :=
  om_eq_of_pi_cU_eq_smul D hY hy y0 (by rw [one_smul]; exact hg)
theorem om_map_one : om D hY 1 = 1 := by
  obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 hY.1
  exact om_eq_one_of_mem_stU D hY hy y0 (one_mem _)
variable {l1 : AlgebraicWeight₂ (A0 E 0)} (D1 : DefiniteUnitaryForms₂ l1)
theorem om_eq_one_of_spherical (sph : IsSphericalAtInertPlaces D.q D.M Y) (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (0 + 1)))
    (hg : ∀ w, if cP w = w then cp w (D1.q.e g.1) ∈ Kw w (0 + 1) else cp w (D1.q.e g.1) = 1) : om D hY g = 1 := by
  obtain ⟨y, hy, y0, hfix⟩ := sph
  refine om_eq_of_pi_cU_eq_smul D hY hy y0 ?_
  rw [one_smul]
  refine hfix _ fun w => ?_
  have := hg w
  by_cases h : cP w = w
  · rw [if_pos h] at this ⊢
    rw [cp_cU_eq_scG D D1]; exact scG_mem_Kw this
  · rw [if_neg h] at this ⊢
    rw [cp_cU_eq_scG D D1, this, map_one]
theorem ex_y1 (hl1 : ∀ τ, l1.a τ 0 = ∑ j, l.a τ j) :
    ∃ y1 : D1.M.Y, y1 ≠ 0 ∧ ∀ g, D1.M.π g y1 = om D hY g • y1 := by
  let F : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (0 + 1)) → (∀ i, Fin (l1.d i)) → ℂ := fun g _ => om D hY g
  obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 hY.1
  have h1 : ∀ (γ : UnitarySubgroupOfUnits (StandardMatrixAlgebra E (0 + 1))) (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (0 + 1))), F (rationalUnitaryInclusion γ * g) = l1.ρ γ *ᵥ F g := fun γ g => by
    funext k
    show om D hY (rationalUnitaryInclusion γ * g) = (l1.ρ γ *ᵥ fun _ => om D hY g) k
    rw [om_map_mul D hY, om_ratU_eq_sF D hY, rho_one, Matrix.smul_mulVec, Matrix.one_mulVec, sF_eq_of_eq_sum hl1 (ne0 γ)]
    rfl
  have h2 : ∀ u ∈ stU D y, ∀ g, F (g * u) = F g := fun u hu g => by
    funext k
    show om D hY (g * u) = om D hY g
    rw [om_map_mul D hY, om_eq_one_of_mem_stU D hY hy y0 hu, mul_one]
  have hF : F ∈ LinearMap.range D1.i := (D1.af.2.1 F).2 ⟨h1, stU D y, isOpen_stU D y, h2⟩
  obtain ⟨y1, hy1⟩ := hF
  refine ⟨y1, fun e => ?_, fun g => D1.af.1 ?_⟩
  · have := congrFun (congrFun hy1 1) fun i => ⟨0, (l1.hw i).2.1.1⟩
    rw [e, map_zero] at this
    simp [F, om_map_one D hY] at this
  · funext h k
    rw [D1.af.2.2, map_smul, hy1]
    simp only [F, Pi.smul_apply, smul_eq_mul, om_map_mul D hY, mul_comm]
end om
end NonPolarizableAndCovers.CentralCharacterLine
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.SplitPlaceFrame NonPolarizableAndCovers.UnitaryScalarEmbedding NonPolarizableAndCovers.ScalarHighestWeightAction NonPolarizableAndCovers.CentralCharacterConstruction NonPolarizableAndCovers.CentralCharacterLine
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.CentralCharacterHeckeAction
section loc
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {m : ℕ} {w : Pl E}
theorem hk_scG_apply_of_mem_fx (ρ : Rp (GLv (Fin (m + 1)) w)) (t1 : GLv (Fin 1) w) {v : ρ.Y} (hv : v ∈ fx ρ (Kw w (m + 1))) :
    hk ρ (Kw w (m + 1)) (scG m _ t1) v = ρ.π (scG m _ t1) v := by
  have cm : ∀ u : GLv (Fin (m + 1)) w, u * scG m _ t1 = scG m _ t1 * u := fun u => Units.ext (by
    rw [Units.val_mul, Units.val_mul, scG_val_eq_scalar]
    exact (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).symm)
  have hd : UnitaryTraceComparison.dc (Kw w (m + 1)) (scG m _ t1) = {((scG m _ t1 : GLv (Fin (m + 1)) w) : GLv (Fin (m + 1)) w ⧸ Kw w (m + 1))} := by
    ext c
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [Set.mem_singleton_iff, cm, QuotientGroup.eq]
      simpa [mul_assoc] using inv_mem hu
    · intro h
      rw [Set.mem_singleton_iff] at h
      exact ⟨1, one_mem _, by rw [h, one_mul]⟩
  rw [hk, hd, finsum_mem_singleton]
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul (Kw w (m + 1)) (scG m _ t1)
  rw [e, map_mul, Module.End.mul_apply]
  congr 1
  exact (Representation.mem_invariants _ _).1 hv k
theorem hk_c {N : ℕ} (ρ : Rp (GLv (Fin N) w)) (t : GLv (Fin N) w) (ht : ∀ u, u * t = t * u) {v : ρ.Y}
    (hv : v ∈ fx ρ (Kw w N)) : hk ρ (Kw w N) t v = ρ.π t v := by
  have hd : UnitaryTraceComparison.dc (Kw w N) t = {((t : GLv (Fin N) w) : GLv (Fin N) w ⧸ Kw w N)} := by
    ext c
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [Set.mem_singleton_iff, ht, QuotientGroup.eq]
      simpa [mul_assoc] using inv_mem hu
    · intro h
      rw [Set.mem_singleton_iff] at h
      exact ⟨1, one_mem _, by rw [h, one_mul]⟩
  rw [hk, hd, finsum_mem_singleton]
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul (Kw w N) t
  rw [e, map_mul, Module.End.mul_apply]
  congr 1
  exact (Representation.mem_invariants _ _).1 hv k
theorem mul_tk_top_comm (N : ℕ) (u : GLv (Fin (N + 1)) w) : u * tk w (N + 1) (N + 1) = tk w (N + 1) (N + 1) * u := by
  rw [← scG_tk_one (n := N) w]
  exact Units.ext (by
    rw [Units.val_mul, Units.val_mul, scG_val_eq_scalar]
    exact (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).symm)
variable {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
  {A : Arc (E := E) 𝔅 (m + 1)} (q : HermitianMatrixFrame A) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)} {Y : Submodule ℂ M.Y}
theorem loc_inj (hw : cP w ≠ w) {ρ : Rp (GLv (Fin (m + 1)) w)} (h : ρ.Good) {j : ρ.Y →ₗ[ℂ] M.Y} (j0 : j ≠ 0)
    (hj : ∀ g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅, (∀ u, u ≠ w → u ≠ cP w → cp u (q.e g.1) = 1) → ∀ y, j (ρ.π (cp w (q.e g.1)) y) = M.π g (j y)) :
    Function.Injective j ∧ ∀ a y, j (ρ.π a y) = M.π (jG q hw a) (j y) := by
  have e : ∀ a y, j (ρ.π a y) = M.π (jG q hw a) (j y) := fun a y => by
    have := hj (jG q hw a) (fun u h1 h2 => by rw [frame_splitPlaceSection, component_localEmbedding_of_ne₂ h1 h2]) y
    rwa [frame_splitPlaceSection, cp_jF_self₃ hw] at this
  exact ⟨LocalHarmonicAnalysis.inj_of h.2.2 j0 e, e⟩
end loc
section glob
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} {w : Pl E} {l : AlgebraicWeight₂ (A0 E n)} (D : DefiniteUnitaryForms₂ l)
  {Y : Submodule ℂ D.M.Y} (hY : IsIrreducibleSubrepresentation D.M Y) {l1 : AlgebraicWeight₂ (A0 E 0)} (D1 : DefiniteUnitaryForms₂ l1)
theorem scG_tk_zero_add_one (w : Pl E) : scG n (Fv E w) (tk w (0 + 1) (0 + 1)) = tk w (n + 1) (n + 1) := scG_tk_one w
include hY
set_option maxHeartbeats 1600000 in
theorem om_local_unramified_and_eq_prod_satake (os : LocalOrbitalIntegralBasics) (hl : HeckePreservesSpherical) (lr : LocalTraceProperties) (hw : cP w ≠ w) {ρ : Rp (GLv (Fin (n + 1)) w)}
    (loc : IsSplitLocalComponent D.q D.M Y w ρ) (sp : ρ.Sph) :
    (∀ a ∈ Kw w (0 + 1), om D hY (jG D1.q hw a) = 1) ∧
      ∀ t1, scG n _ t1 = tk w (n + 1) (n + 1) → om D hY (jG D1.q hw t1) = (AutomorphicTensorProduct.sat ρ).prod := by
  obtain ⟨g, j, j0, jY, hj⟩ := loc
  obtain ⟨v, v0, hv⟩ := sp
  obtain ⟨ji, je⟩ := loc_inj D.q hw g j0 hj
  have jv0 : j v ≠ 0 := fun e => v0 (ji (by rw [e, map_zero]))
  have key : ∀ a : GLv (Fin (0 + 1)) w, D.M.π (cU E n (jG D1.q hw a)) (j v) = j (ρ.π (scG n _ a) v) := fun a => by
    rw [cU_jG_eq_jG_scG D D1, je]
  refine ⟨fun a ha => om_eq_of_pi_cU_eq_smul D hY (jY v) jv0 ?_, fun t1 ht1 => om_eq_of_pi_cU_eq_smul D hY (jY v) jv0 ?_⟩
  · rw [key, hv _ (scG_mem_Kw ha), one_smul]
  · obtain ⟨-, -, -, -, -, -, -, h⟩ := lr os hl E (n + 1) w n.succ_pos ρ g
    obtain ⟨c, -, -, -, h, -⟩ := h ⟨v, v0, hv⟩
    have fv : v ∈ fx ρ (Kw w (n + 1)) := (Representation.mem_invariants _ _).2 fun k => hv k.1 k.2
    have := h v fv (n + 1) le_rfl
    rw [hk_c ρ _ (mul_tk_top_comm n) fv, ev_top w c] at this
    rw [key, ht1, this, map_smul]
theorem sig_loc (os : LocalOrbitalIntegralBasics) (hl : HeckePreservesSpherical) (lr : LocalTraceProperties) (hw : cP w ≠ w) {σ : Rp (GLv (Fin (0 + 1)) w)} {y1 : D1.M.Y}
    (hy1 : ∀ g, D1.M.π g y1 = om D hY g • y1) (loc : IsSplitLocalComponent D1.q D1.M (ℂ ∙ y1) w σ)
    (hK : ∀ a ∈ Kw w (0 + 1), om D hY (jG D1.q hw a) = 1) :
    σ.Sph ∧ AutomorphicTensorProduct.sat σ = {om D hY (jG D1.q hw (tk w (0 + 1) (0 + 1)))} := by
  obtain ⟨g, j, j0, jY, hj⟩ := loc
  obtain ⟨ji, je⟩ := loc_inj D1.q hw g j0 hj
  have act : ∀ a u, σ.π a u = om D hY (jG D1.q hw a) • u := fun a u => ji (by
    rw [je, map_smul]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (jY u)
    rw [← hc, map_smul, hy1, smul_comm])
  obtain ⟨u, hu⟩ : ∃ u, j u ≠ 0 := by
    by_contra h
    push Not at h
    exact j0 (LinearMap.ext h)
  have u0 : u ≠ 0 := fun e => hu (by rw [e, map_zero])
  have sp : σ.Sph := ⟨u, u0, fun k hk => by rw [act, hK k hk, one_smul]⟩
  refine ⟨sp, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, h⟩ := lr os hl E (0 + 1) w (Nat.succ_pos 0) σ g
  obtain ⟨c, -, -, -, h, -⟩ := h sp
  have fu : u ∈ fx σ (Kw w (0 + 1)) := (Representation.mem_invariants _ _).2 fun k => by
    show σ.π k.1 u = u
    rw [act, hK k.1 k.2, one_smul]
  have := h u fu (0 + 1) le_rfl
  rw [hk_c σ _ (mul_tk_top_comm 0) fu, ev_top w c, act] at this
  obtain ⟨x, hx⟩ := Multiset.card_eq_one.1 c
  rw [hx, Multiset.prod_singleton] at this
  rw [hx, smul_left_injective ℂ u0 this]
end glob
end NonPolarizableAndCovers.CentralCharacterHeckeAction
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula NonPolarizableAndCovers.UnitaryScalarEmbedding NonPolarizableAndCovers.ScalarHighestWeightAction NonPolarizableAndCovers.CentralCharacterConstruction NonPolarizableAndCovers.CentralCharacterLine NonPolarizableAndCovers.CentralCharacterHeckeAction
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace CentralCharacterWeightSum
theorem auxProperty_one {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] : ∀ n : ℕ, IsLargeCMField E (n + 1) → IsLargeCMField E (0 + 1)
  | 0, h => h
  | n + 1, h => auxProperty_one n (UnitaryTraceFormula.AttachedGaloisRepresentation.baseFieldCondition_pred h)
theorem sum_weight_conjugate_eq_neg {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (l : AlgebraicWeight₂ (A0 E n)) (τ : E →+* ℂ) :
    ∑ j, l.a (ComplexEmbedding.conjugate τ) j = -∑ j, l.a τ j := by
  simp only [l.cj, Finset.sum_neg_distrib, neg_inj]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl
end CentralCharacterWeightSum
open CentralCharacterWeightSum in
theorem centralCharacterImplication_holds : CentralCharacterImplication := by
  intro I hU E _ _ n hB l D Y hY sph
  obtain ⟨l1, hl1⟩ := UnitaryTraceFormula.AttachedGaloisRepresentation.exists_algebraicWeight_of_antitone I (k := E) (n := 0) (fun i _ => ∑ j, l.a (AutomorphicRepresentationsGL.coE i) j) fun i _ _ _ => le_rfl
  have ha : l1.a = fun τ _ => ∑ j, l.a τ j :=
    UnitaryTraceFormula.AttachedGaloisRepresentation.a_eq l1.cj (fun τ i => sum_weight_conjugate_eq_neg l τ) fun i => congrFun hl1 i
  obtain ⟨D1⟩ := UnitaryTraceFormula.AttachedGaloisRepresentation.ex_df I l1
  have hl1' : ∀ τ, l1.a τ 0 = ∑ j, l.a τ j := fun τ => by rw [ha]
  obtain ⟨y1, y10, hy1⟩ := ex_y1 D hY D1 hl1'
  have irr1 : IsIrreducibleSubrepresentation D1.M (ℂ ∙ y1) := line_irr y10 _ hy1
  have sph1 : IsSphericalAtInertPlaces D1.q D1.M (ℂ ∙ y1) := ⟨y1, Submodule.mem_span_singleton_self _, y10, fun g hg => by
    rw [hy1, om_eq_one_of_spherical D hY D1 sph g hg, one_smul]⟩
  obtain ⟨W⟩ := UnitaryTraceComparison.Loc.half_ex (E := E)
  rcases (hU E 0 (auxProperty_one n hB) l1 D1 _ irr1 sph1).1 W with ⟨P1, bc⟩ | ⟨lam, -, B, hc, hi⟩
  · refine ⟨P1, ha ▸ bc.1, fun w hw ρ loc sp => ?_⟩
    obtain ⟨hK, ht⟩ := om_local_unramified_and_eq_prod_satake D hY D1 (UnitaryTraceFormula.AttachedGaloisRepresentation.localOrbitalIntegralBasics_holds I) (UnitaryTraceFormula.AttachedGaloisRepresentation.heckePreservesSpherical_holds I) (UnitaryTraceFormula.AttachedGaloisRepresentation.i_lr I) hw loc sp
    obtain ⟨s1, s2⟩ := sig_loc D hY D1 (UnitaryTraceFormula.AttachedGaloisRepresentation.localOrbitalIntegralBasics_holds I) (UnitaryTraceFormula.AttachedGaloisRepresentation.heckePreservesSpherical_holds I) (UnitaryTraceFormula.AttachedGaloisRepresentation.i_lr I) hw hy1 (bc.2.2 w hw) hK
    exact ⟨s1, by rw [s2, ht _ (scG_tk_zero_add_one w)]⟩
  · have := UnitaryTraceFormula.AttachedGaloisRepresentation.card_le B
    rw [hi.1] at this
    omega
end NonPolarizableAndCovers
end
end
