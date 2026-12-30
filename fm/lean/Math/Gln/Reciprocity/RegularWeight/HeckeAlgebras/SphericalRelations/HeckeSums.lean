import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.LocalHeckeOperators
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GlobalData
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.VandermondeInterpolationDigits
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.TwistedDatum
section

open ArithmeticGroupCohomology (Level dbl localToAdelicGL localComponentGL)
open NormFunctor (opS)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace HeckeSumVanishing
section gen
variable {ℋ Z N : Type} [Group ℋ] [MulAction ℋ Z] [AddCommGroup N]

def trH : ℋ →* Module.End ℤ (Z → N) where
  toFun h := { toFun := fun f z => f (h⁻¹ • z), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun f => funext fun z => by simp
  map_mul' a b := LinearMap.ext fun f => funext fun z => by
    show f ((a * b)⁻¹ • z) = f (b⁻¹ • a⁻¹ • z)
    rw [mul_inv_rev, mul_smul]

def hs (Z N : Type) [MulAction ℋ Z] [AddCommGroup N] : MonoidAlgebra ℤ ℋ →ₐ[ℤ] Module.End ℤ (Z → N) :=
  MonoidAlgebra.lift ℤ (Module.End ℤ (Z → N)) ℋ trH

theorem hs_single (h : ℋ) (c : ℤ) (f : Z → N) (z : Z) :
    hs Z N (MonoidAlgebra.single h c) f z = c • f (h⁻¹ • z) := by
  simp only [hs, MonoidAlgebra.lift_single]
  rfl

theorem heckeAction_multisetSum (X : Multiset ℋ) (f : Z → N) (z : Z) : hs Z N (opS ℤ X) f z = (X.map fun h => f (h⁻¹ • z)).sum := by
  induction X using Multiset.induction_on with
  | empty => simp [opS]
  | cons a X ih =>
    simp only [opS, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    rw [map_add, LinearMap.add_apply, Pi.add_apply, ih, hs_single, one_smul]

theorem hs_ideal {K : Subgroup ℋ} {f : Z → N} (hf : ∀ k ∈ K, ∀ z, f (k • z) = f z) {t : MonoidAlgebra ℤ ℋ}
    (ht : t ∈ (Level.triv ℤ K).ideal) : hs Z N t f = 0 := by
  induction ht using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    funext z
    rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, hs_single, hs_single, hf _ (K.inv_mem k.2), inv_one, one_smul]
    rw [one_smul]
    show f z - ((1 : ℤˣ) : ℤ) • f z = 0
    simp
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_eq_mul, map_mul, Module.End.mul_apply, hx, map_zero]

theorem hs_congr {K : Subgroup ℋ} {f : Z → N} (hf : ∀ k ∈ K, ∀ z, f (k • z) = f z) {t t' : MonoidAlgebra ℤ ℋ}
    (h : t - t' ∈ (Level.triv ℤ K).ideal) : hs Z N t f = hs Z N t' f := by
  have := hs_ideal hf h
  rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at this
end gen

section loc
variable {F : Type} [Field F] [NumberField F] (w : AdelicSymplecticBasics.Pl F)

theorem tk_self_eq_zS_inv (n : ℕ) : UnitaryTraceFormula.tk w n n = (WeightedShifting.HeckeGeneratorInverse.centralInvUniformizer w n)⁻¹ := by
  rw [UnitaryTraceFormula.tk, WeightedShifting.HeckeGeneratorInverse.centralInvUniformizer, ← SymplecticTransfer.tμ_neg]
  congr 1
  funext i
  simp [i.isLt]

theorem zS_inv_mul_comm (n : ℕ) (g : GL (Fin n) (AdelicSymplecticBasics.Fv F w)) : (WeightedShifting.HeckeGeneratorInverse.centralInvUniformizer w n)⁻¹ * g = g * (WeightedShifting.HeckeGeneratorInverse.centralInvUniformizer w n)⁻¹ := by
  have h := congrArg Inv.inv (WeightedShifting.HeckeGeneratorInverse.zS_mul_comm w n g⁻¹)
  simp only [mul_inv_rev, inv_inv] at h
  exact h.symm

theorem loc_rel (n k : ℕ) (hk : k ≤ n) :
    dbl ℤ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin n)) (UnitaryTraceFormula.tk w n k)⁻¹ * dbl ℤ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin n)) (UnitaryTraceFormula.tk w n n) -
      dbl ℤ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin n)) (UnitaryTraceFormula.tk w n (n - k)) ∈ (Level.triv ℤ (SymplecticTransfer.IntegralGLSubgroup w (Fin n))).ideal := by
  set K := SymplecticTransfer.IntegralGLSubgroup w (Fin n)
  set z := (WeightedShifting.HeckeGeneratorInverse.centralInvUniformizer w n)⁻¹ with hzdef
  have hz : ∀ g, z * g = g * z := zS_inv_mul_comm w n
  have hB : dbl ℤ (MonoidHom.id _) K z - MonoidAlgebra.single z 1 ∈ (Level.triv ℤ K).ideal := by
    have h1 := WeightedShifting.LocalHeckeDoubleCosetCentral.dbl_central (R := ℤ) K z 1 hz
    have h2 := WeightedShifting.ParabolicSatakeGenerator.dbl_one (R := ℤ) (MonoidHom.id _) K K (fun k hk => hk) (one_mem K)
    rw [mul_one z] at h1
    have := sub_mem (Ideal.mul_mem_left _ (MonoidAlgebra.single z (1 : ℤ)) h2) h1
    convert this using 1
    rw [mul_sub, mul_one]
    abel
  have hc : ∀ A : MonoidAlgebra ℤ (GL (Fin n) (AdelicSymplecticBasics.Fv F w)), A * MonoidAlgebra.single z 1 = MonoidAlgebra.single z 1 * A := by
    intro A
    induction A using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [add_mul, mul_add, hx, hy]
    | single g c => rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, hz g, mul_one, one_mul]
  have hδ : z * (UnitaryTraceFormula.tk w n k)⁻¹ = (WeightedShifting.HeckeGeneratorInverse.rv w n)⁻¹ * UnitaryTraceFormula.tk w n (n - k) * WeightedShifting.HeckeGeneratorInverse.rv w n := by
    rw [WeightedShifting.HeckeGeneratorInverse.minusculeDiagonal_inv_eq w n k hk, hzdef, ← mul_assoc, inv_mul_cancel, one_mul]
  have hC : dbl ℤ (MonoidHom.id _) K (z * (UnitaryTraceFormula.tk w n k)⁻¹) = dbl ℤ (MonoidHom.id _) K (UnitaryTraceFormula.tk w n (n - k)) := by
    rw [hδ]
    exact WeightedShifting.HeckeGeneratorInverse.doubleCoset_mul_mul_of_mem _ K _ (K.inv_mem (WeightedShifting.HeckeGeneratorInverse.reversal_mem_integralGL w n)) (WeightedShifting.HeckeGeneratorInverse.reversal_mem_integralGL w n)
  have h3 := WeightedShifting.LocalHeckeDoubleCosetCentral.dbl_central (R := ℤ) K z (UnitaryTraceFormula.tk w n k)⁻¹ hz
  rw [hC] at h3
  rw [tk_self_eq_zS_inv]
  have := add_mem (Ideal.mul_mem_left _ (dbl ℤ (MonoidHom.id _) K (UnitaryTraceFormula.tk w n k)⁻¹) hB) h3
  convert this using 1
  rw [mul_sub, hc]
  abel

theorem glob_rel {G : Type} [Group G] (j : GL (Fin n) (AdelicSymplecticBasics.Fv F w) →* G) (K' : Subgroup G)
    (hj : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n), j k ∈ K') {k : ℕ} (hk : k ≤ n) :
    dbl ℤ j (SymplecticTransfer.IntegralGLSubgroup w (Fin n)) (UnitaryTraceFormula.tk w n k)⁻¹ * dbl ℤ j (SymplecticTransfer.IntegralGLSubgroup w (Fin n)) (UnitaryTraceFormula.tk w n n) -
      dbl ℤ j (SymplecticTransfer.IntegralGLSubgroup w (Fin n)) (UnitaryTraceFormula.tk w n (n - k)) ∈ (Level.triv ℤ K').ideal := by
  have h := WeightedShifting.LocalParabolicEmbedding.mapDomain_mem_trivialLevel_ideal j _ K' hj (loc_rel w n k hk)
  have e : ∀ δ, MonoidAlgebra.mapDomain j (dbl ℤ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin n)) δ) =
      dbl ℤ j (SymplecticTransfer.IntegralGLSubgroup w (Fin n)) δ := fun δ => by
    rw [WeightedShifting.LocalParabolicEmbedding.map_dbl, MonoidHom.comp_id]
  have e2 : ∀ x y c : MonoidAlgebra ℤ (GL (Fin n) (AdelicSymplecticBasics.Fv F w)), MonoidAlgebra.mapDomain j (x * y - c) =
      MonoidAlgebra.mapDomain j x * MonoidAlgebra.mapDomain j y - MonoidAlgebra.mapDomain j c := fun x y c => by
    show MonoidAlgebra.mapDomainRingHom ℤ j (x * y - c) = _
    rw [map_sub, map_mul]
    rfl
  rw [e2, e, e, e] at h
  exact h

theorem glob_zero {G : Type} [Group G] (j : GL (Fin n) (AdelicSymplecticBasics.Fv F w) →* G) (K' : Subgroup G)
    (hj : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n), j k ∈ K') (b : Bool) :
    dbl ℤ j (SymplecticTransfer.IntegralGLSubgroup w (Fin n)) (if b then UnitaryTraceFormula.tk w n 0 else (UnitaryTraceFormula.tk w n 0)⁻¹) - 1 ∈ (Level.triv ℤ K').ideal := by
  have h1 : (if b then UnitaryTraceFormula.tk w n 0 else (UnitaryTraceFormula.tk w n 0)⁻¹) = 1 := by
    have h0 : UnitaryTraceFormula.tk w n 0 = 1 := by
      unfold UnitaryTraceFormula.tk
      convert SymplecticTransfer.tμ_zero (n := n) (v := w) using 2
      funext i; simp
    rw [h0]; cases b <;> simp
  rw [h1]
  exact WeightedShifting.ParabolicSatakeGenerator.dbl_one j _ K' hj (one_mem _)
end loc
end HeckeSumVanishing
end NonPolarizableAndCovers
end
end
section

open Polynomial
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)

noncomputable section
namespace NonPolarizableAndCovers
namespace LocalEmbeddingIndexing
variable {l : ℕ} [Fact l.Prime] {E : Cf l} (Lc : Classicality.LocalDataAtPrime l (OE E) E)

def embeddingToAlgClosure (e : Lc.Emb) : Lc.K (Lc.pl e) →ₐ[ℚ_[l]] Ql l := (IntermediateField.val E).comp (Lc.τ e)

theorem embeddingToAlgClosure_apply (e : Lc.Emb) (y : Lc.K (Lc.pl e)) : embeddingToAlgClosure Lc e y = ((Lc.τ e y : E) : Ql l) := rfl

theorem eval_left (v : Lc.V) (x : ∀ u, Lc.K u) (t : ℚ_[l]) :
    (∏ e : {e // Lc.pl e = v}, (X + C (embeddingToAlgClosure Lc e.1 (x (Lc.pl e.1))))).eval (algebraMap ℚ_[l] (Ql l) t) =
      algebraMap ℚ_[l] (Ql l) (Algebra.norm ℚ_[l] (x v + algebraMap ℚ_[l] _ t)) := by
  have := Lc.nrm v (x + fun u => algebraMap ℚ_[l] (Lc.K u) t)
  simp only [Pi.add_apply] at this
  have h2 := congrArg (IntermediateField.val E) this
  rw [AlgHom.commutes] at h2
  rw [h2, map_prod, Polynomial.eval_prod,
    Finset.prod_subtype (Finset.univ.filter (Lc.pl · = v)) (p := fun e => Lc.pl e = v) (by simp)]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [eval_add, eval_X, eval_C, map_add, map_add, AlgHom.commutes, AlgHom.commutes, add_comm]
  rfl

theorem all_match (v : Lc.V) : ∃ μ : {e // Lc.pl e = v} ≃ (Lc.K v →ₐ[ℚ_[l]] Ql l),
    ∀ e (y : ∀ u, Lc.K u), μ e (y v) = embeddingToAlgClosure Lc e.1 (y (Lc.pl e.1)) := by
  have : FiniteDimensional ℚ_[l] (Lc.K v) := Module.Finite.of_basis (Lc.bs v)
  obtain ⟨pb⟩ : Nonempty (PowerBasis ℚ_[l] (Lc.K v)) := ⟨Field.powerBasisOfFiniteOfSeparable ℚ_[l] (Lc.K v)⟩
  obtain ⟨x, hx⟩ : ∃ x : ∀ u, Lc.K u, x v = pb.gen := ⟨Function.update 0 v pb.gen, Function.update_self _ _ _⟩
  have hpoly : (∏ e : {e // Lc.pl e = v}, (X + C (embeddingToAlgClosure Lc e.1 (x (Lc.pl e.1))))) =
      ∏ σ : (Lc.K v →ₐ[ℚ_[l]] Ql l), (X + C (σ pb.gen)) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (algebraMap ℚ_[l] (Ql l)).injective)
    rintro _ ⟨t, rfl⟩
    show Polynomial.eval _ _ = Polynomial.eval _ _
    rw [eval_left, hx, Algebra.norm_eq_prod_embeddings, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [eval_add, eval_X, eval_C, map_add, AlgHom.commutes, add_comm]
  have hm := congrArg (fun p => Multiset.map Neg.neg (Polynomial.roots p)) hpoly
  simp only [Classicality.EmbeddingMatching.prod_roots, Multiset.map_map, Function.comp_def, neg_neg] at hm
  obtain ⟨μ, hμ⟩ := Classicality.EmbeddingMatching.equiv_of_map _ _ hm
  refine ⟨μ, fun e y => ?_⟩
  have h1 := hμ e
  obtain ⟨e, he⟩ := e
  simp only at h1 ⊢
  subst he
  rw [hx] at h1
  have : μ ⟨e, rfl⟩ = embeddingToAlgClosure Lc e := pb.algHom_ext h1
  rw [this]

theorem exists_emb (v : Lc.V) (σ : Lc.K v →ₐ[ℚ_[l]] Ql l) :
    ∃ e, Lc.pl e = v ∧ ∀ y : ∀ u, Lc.K u, embeddingToAlgClosure Lc e (y (Lc.pl e)) = σ (y v) := by
  obtain ⟨μ, hμ⟩ := all_match Lc v
  refine ⟨(μ.symm σ).1, (μ.symm σ).2, fun y => ?_⟩
  rw [← hμ, Equiv.apply_symm_apply]

theorem emb_eq {e e' : Lc.Emb} (h : Lc.pl e = Lc.pl e')
    (hτ : ∀ y : ∀ u, Lc.K u, embeddingToAlgClosure Lc e (y (Lc.pl e)) = embeddingToAlgClosure Lc e' (y (Lc.pl e'))) : e = e' := by
  obtain ⟨μ, hμ⟩ := all_match Lc (Lc.pl e')
  have : μ ⟨e, h⟩ = μ ⟨e', rfl⟩ := by
    ext z
    obtain ⟨y, hy⟩ : ∃ y : ∀ u, Lc.K u, y (Lc.pl e') = z := ⟨Function.update 0 _ z, Function.update_self _ _ _⟩
    rw [← hy, hμ, hμ]
    exact hτ y
  exact congrArg Subtype.val (μ.injective this)

end LocalEmbeddingIndexing
end NonPolarizableAndCovers
end
end
