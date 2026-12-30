import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SphericalRelations.OrbitSumsSubspaceCount
import Gln.ForMathlib.Compatibility.MemLp
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf DegOne)
namespace CommutingElementsPolynomialMap

open scoped IsMulCommutative in
theorem exists_alg {Q I : Type} [Ring Q] [Algebra ℤ Q] (d : I → Q) (hd : ∀ i j, d i * d j = d j * d i) :
    ∃ f : MvPolynomial I ℤ →ₐ[ℤ] Q, ∀ i, f (MvPolynomial.X i) = d i := by
  have hc : ∀ a ∈ Set.range d, ∀ b ∈ Set.range d, a * b = b * a := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hd i j
  have := CompatibilityTheory.Algebra.isMulCommutative_adjoin ℤ hc
  let e : I → Algebra.adjoin ℤ (Set.range d) := fun i => ⟨d i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  exact ⟨(Algebra.adjoin ℤ (Set.range d)).val.comp (MvPolynomial.aeval e), fun i => by simp [e]⟩

end CommutingElementsPolynomialMap
variable [Rank]

theorem spherical_commutative (h : LevelDoubleCosetDecomposition) (hc : UOperatorsCommute) (hn : IwahoriHeckeGenerationCounts) : SphericalAlgebraCommutative := by
  intro E _ _ ι _ _ v l hl hd A _
  have finU : ∀ a (j : ℕ), (MulAction.orbit (IwH (v a) l hl)
      ((lam (v a) l hl j : LocalGL₃ (v a)) : LocalGL₃ (v a) ⧸ IwH (v a) l hl)).Finite :=
    fun a j => (h E (v a) l hl (hd a) sAll).2.1 sAll _
  have finT : ∀ a (j : ℕ), (MulAction.orbit (MxH (v a) l hl)
      ((lam (v a) l hl j : LocalGL₃ (v a)) : LocalGL₃ (v a) ⧸ MxH (v a) l hl)).Finite :=
    fun a j => (h E (v a) l hl (hd a) ∅).2.1 ∅ _
  have finP : (MulAction.orbit (prL v l hl ∅) ((1 : GG v) : GG v ⧸ prL v l hl sAll)).Finite :=
    ProductLevelLocalOperators.fin_prod v l hl fun a => (h E (v a) l hl (hd a) ∅).2.1 sAll 1
  have hJK := ProductLevelLocalOperators.parahoricProduct_le_empty v l hl sAll
  have pU : ∀ g : UOperatorIndex ι, DoubleCosetOperatorAction.Pres (prL v l hl sAll) (ProductLevelLocalOperators.localDoubleCosetElement g.1 (finU g.1 g.2.val)) := fun g =>
    ProductLevelLocalOperators.pres_loc l hl g.1 (finU g.1 g.2.val) fun B _ F hF =>
      (hc E (v g.1) l hl (hd g.1) sAll (Or.inl rfl) B F g.2.val g.2.val (by omega) (by omega) hF).1
  have pT : ∀ t : ι × ℕ, DoubleCosetOperatorAction.Pres (prL v l hl ∅)
      (ProductLevelLocalOperators.localDoubleCosetElement t.1 (finT t.1 (min t.2 (2 * Rank.r)))) := fun t =>
    ProductLevelLocalOperators.pres_loc l hl t.1 (finT t.1 _) fun B _ F hF =>
      (((hn E (v t.1) l hl (hd t.1) B F).2.2 hF).2 _ (min_le_right _ _)).1
  have pP := fun {m} (hm : DoubleCosetOperatorAction.Pres (prL v l hl sAll) m) => ProductLevelLocalOperators.pres_tr hJK finP hm
  refine ⟨?_, fun M r t => ?_⟩
  · let dU : UOperatorIndex ι → Module.End ℤ (RightInvariantFunctions₄ (prL v l hl sAll) A) := fun g => DoubleCosetOperatorAction.Emk _ _ (pU g)
    let dT : ι × ℕ → Module.End ℤ (RightInvariantFunctions₄ (prL v l hl ∅) A) := fun t => DoubleCosetOperatorAction.Emk _ _ (pT t)
    have cU : ∀ g g', dU g * dU g' = dU g' * dU g := by
      rintro ⟨a, j⟩ ⟨b, j'⟩
      refine LinearMap.ext fun f => Subtype.ext ?_
      show DoubleCosetOperatorAction.act _ (DoubleCosetOperatorAction.act _ f.1) = DoubleCosetOperatorAction.act _ (DoubleCosetOperatorAction.act _ f.1)
      by_cases hab : a = b
      · subst hab
        funext x
        rw [ProductLevelLocalOperators.act_same, ProductLevelLocalOperators.act_same]
        exact congrFun ((hc E (v a) l hl (hd a) sAll (Or.inl rfl) A _ j.val j'.val (by omega) (by omega)
          (ProductLevelLocalOperators.loc_inv v l hl f.2 a x)).2) 1
      · exact ProductLevelLocalOperators.act_diff hab _ _ f.1
    have cT : ∀ t t', dT t * dT t' = dT t' * dT t := fun t t' =>
      LinearMap.ext fun f => Subtype.ext (ProductLevelLocalOperators.comm_K v l hl (pT t) (pT t') f.2)
    obtain ⟨φU, hφU⟩ := CommutingElementsPolynomialMap.exists_alg dU cU
    obtain ⟨φT, hφT⟩ := CommutingElementsPolynomialMap.exists_alg dT cT
    have hle : RightInvariantFunctions₄ (prL v l hl ∅) A ≤ RightInvariantFunctions₄ (prL v l hl sAll) A := fun f hf x k hk => hf x k (hJK hk)
    have hUf : ∀ (g : UOperatorIndex ι) (f : RightInvariantFunctions₄ (prL v l hl sAll) A),
        (φU.toRingHom (.X g) f).1 = atP v g.1 (opU (v g.1) l hl g.2.val) f.1 := fun g f => by
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφU]
      exact (ProductLevelLocalOperators.doubleCosetOperator_atPlace_eq_act g.1 (finU g.1 g.2.val) f.1).symm
    have hTf : ∀ (a : ι) (j : ℕ) (f : RightInvariantFunctions₄ (prL v l hl ∅) A),
        (φT.toRingHom (.X (a, j)) f).1 = atP v a (opT (v a) l hl (min j (2 * Rank.r))) f.1 := fun a j f => by
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφT]
      exact (ProductLevelLocalOperators.doubleCosetOperator_atPlace_eq_act a (finT a _) f.1).symm
    have hpf : ∀ f : RightInvariantFunctions₄ (prL v l hl sAll) A,
        (ProductLevelLocalOperators.puL (A := A) finP f).1 = doubleCosetOperator₄ (prL v l hl ∅) (prL v l hl sAll) 1 f.1 := fun f =>
      (DoubleCosetOperatorAction.dcOp_eq_act_mdc finP f.1).symm
    have hpl : ∀ f : RightInvariantFunctions₄ (prL v l hl ∅) A, (Submodule.inclusion hle f).1 = f.1 := fun f =>
      Submodule.coe_inclusion hle f
    exact ⟨⟨φU.toRingHom, φT.toRingHom, ProductLevelLocalOperators.puL finP, Submodule.inclusion hle, hUf, hTf, hpf, hpl⟩⟩
  · obtain ⟨mr, hmr, er⟩ := DoubleCosetOperatorAction.rep_poly M.ρU (fun g => ⟨_, pU g, fun f => by
      rw [M.hU]; exact ProductLevelLocalOperators.doubleCosetOperator_atPlace_eq_act g.1 (finU g.1 g.2.val) f.1⟩) r
    obtain ⟨mt, hmt, et⟩ := DoubleCosetOperatorAction.rep_poly M.ρT (fun t => ⟨_, pT t, fun f => by
      rw [M.hT]; exact ProductLevelLocalOperators.doubleCosetOperator_atPlace_eq_act t.1 (finT t.1 _) f.1⟩) t
    refine LinearMap.ext fun f => Subtype.ext ?_
    simp only [LinearMap.comp_apply]
    rw [et, M.hpu, er, M.hpl, M.hpu, er, M.hpl, et, DoubleCosetOperatorAction.dcOp_eq_act_mdc finP, DoubleCosetOperatorAction.dcOp_eq_act_mdc finP,
      ← DoubleCosetOperatorAction.act_cmp (DoubleCosetOperatorAction.doubleCosetElement finP) mr, ← DoubleCosetOperatorAction.act_cmp (DoubleCosetOperatorAction.doubleCosetElement finP) mr]
    exact ProductLevelLocalOperators.comm_K v l hl hmt (pP hmr) f.2

end UnitaryVanishing
